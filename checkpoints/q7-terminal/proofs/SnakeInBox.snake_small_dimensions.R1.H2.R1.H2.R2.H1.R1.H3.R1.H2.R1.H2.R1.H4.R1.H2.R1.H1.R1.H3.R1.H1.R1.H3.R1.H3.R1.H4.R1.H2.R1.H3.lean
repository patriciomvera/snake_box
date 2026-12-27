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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 1275109379) (.fork (leaf 1275125763) (leaf 2348867587)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (.fork (leaf 9866092675) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))))) (.fork (.fork (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))) (.fork (.fork (leaf 1089541) (leaf 37933755179011)) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 90719709601923))) (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39033669476355) (leaf 39034206347267))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313)))) (.fork (.fork (leaf 22541666164741) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (.fork (leaf 40134926082057) (leaf 79791760533807327459983364)) (.fork (leaf 7379454317793297612932) (leaf 1138699))))) (.fork (.fork (.fork (leaf 41232558546947) (.fork (leaf 41232692764675) (leaf 41233498071043))) (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003)))) (.fork (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 24740152582149))) (.fork (.fork (leaf 24740957888517) (leaf 42334217674757)) (.fork (leaf 81000833945388945089052676) (leaf 95118293082253))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95118293049477) (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044522893318))) (.fork (leaf 96217938927759) (.fork (leaf 44532435656717) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 6493974569610265067656) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252833928) (leaf 14844816416771)) (.fork (leaf 14844950634499) (leaf 82814444134824463330082835))))) (.fork (.fork (.fork (leaf 83023128322179) (.fork (leaf 116008611373187) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 46730922074131)) (.fork (leaf 46731190542357) (leaf 46730922074117)))) (.fork (.fork (leaf 46731190509573) (.fork (leaf 83417800140907063963435012) (leaf 99516071190675))) (.fork (.fork (leaf 99516339626131) (leaf 117108525670547)) (.fork (leaf 117110136283283) (leaf 99516339658901))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117110136316053))) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136348821)))) (.fork (.fork (leaf 117110136283269) (.fork (leaf 1237015) (leaf 17044108140563))) (.fork (.fork (leaf 47830836387863) (leaf 100615582834835)) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 118209782161559) (.fork (leaf 100615985488019) (leaf 118209782210711))) (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)) (.fork (leaf 7969822190145161576596) (leaf 1269787))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 32437673631771) (.fork (leaf 32437673615379) (leaf 50031738740763))) (.fork (leaf 50031738707987) (.fork (leaf 85232590831888008332066826) (leaf 87421711769747)))) (.fork (.fork (leaf 120407060603027) (.fork (leaf 85837127663780156267462668) (leaf 121506572181645))) (.fork (.fork (leaf 6936696433977169445004) (leaf 8117414157133615939724)) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572))))) (.fork (.fork (.fork (leaf 1302559) (.fork (leaf 52229017165851) (leaf 52228882915351))) (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 105014166282391) (leaf 105014032031895)))) (.fork (.fork (leaf 105014031999119) (.fork (leaf 122608365592727) (leaf 7010483411371519295630))) (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8191210140077751713934) (.fork (leaf 1318945) (leaf 35736342749213))) (.fork (leaf 18144022437905) (.fork (leaf 35736342749209) (leaf 53328528793625)))) (.fork (.fork (leaf 35736342749201) (.fork (leaf 53330676293663) (leaf 35736342732825))) (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53330676293657) (leaf 53330676293649))))) (.fork (.fork (.fork (leaf 88521357631633) (.fork (leaf 123705863954589) (leaf 88521357598865))) (.fork (.fork (leaf 123705863954577) (leaf 88521223381137)) (.fork (leaf 123705863938201) (leaf 123705863938193)))) (.fork (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 23641983311875))) (.fork (.fork (leaf 23642117529603) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 124805644050563))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1351717) (.fork (leaf 55528088969251) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 55528088969221) (leaf 99517413499043)))) (.fork (.fork (leaf 125906229436579) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 8412490009117514285188) (leaf 1368103))))) (.fork (.fork (.fork (leaf 56628003282983) (.fork (leaf 88859811120685952352403462) (leaf 100617059360931))) (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 22542605918217) (leaf 26940786647049)))) (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 32438747504683)) (.fork (leaf 32438613270563) (leaf 58827831877675))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 58827831861283) (.fork (leaf 90068884478223274941366282) (leaf 8633913990596238000266))) (.fork (leaf 1417261) (.fork (leaf 24741897609229) (leaf 59926403964965)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 130303739076749)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))))) (.fork (.fork (.fork (leaf 1433647) (.fork (leaf 61026049810471) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 91277957943849737030778894) (leaf 105015240155303)))) (.fork (.fork (leaf 8781442908838841073806) (.fork (leaf 8781505959783715651726) (leaf 8781505959233624260750))) (.fork (.fork (leaf 1450033) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 62125695688749))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35737416622121) (.fork (leaf 62126769446959) (leaf 35737416605737))) (.fork (leaf 62125695672361) (.fork (leaf 35737416605713) (leaf 62126769446957)))) (.fork (.fork (leaf 35737416572945) (.fork (leaf 62126769446953) (leaf 62125695639569))) (.fork (.fork (leaf 62126769446929) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 132503030849681))))) (.fork (.fork (.fork (leaf 132503030833297) (.fork (leaf 8855301943827497320616) (leaf 1466419))) (.fork (.fork (leaf 63225878470707) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133602945179827)))) (.fork (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133602945163427))) (.fork (.fork (leaf 133602945163411) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002839869819446395028) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))) (.fork (leaf 1499191) (.fork (leaf 93696104730989123407855638) (leaf 101717107859607)))) (.fork (.fork (leaf 7010591510958326464662) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))) (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (leaf 101717107974297))))) (.fork (.fork (.fork (leaf 136901614297269) (.fork (leaf 136901614297241) (leaf 136901614280857))) (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)))) (.fork (.fork (leaf 94905178115550791936065562) (.fork (leaf 94905178124557991190806554) (leaf 35738222026797))) (.fork (.fork (leaf 35738222026781) (leaf 68723839311931)) (.fork (leaf 68723570860077) (leaf 68723570860061))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 1564735))) (.fork (leaf 35738356244527) (.fork (leaf 35738356244511) (leaf 69823350956091)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 69823216705591) (leaf 69823216705583)) (.fork (leaf 69823216705567) (leaf 69823216607263))))) (.fork (.fork (.fork (leaf 105015642808479) (.fork (leaf 140200551833775) (leaf 140200551833759))) (.fork (.fork (leaf 140200551768223) (leaf 9371810785588751483038)) (.fork (leaf 35738221944865) (leaf 70922862567473)))) (.fork (.fork (leaf 96716463925156082222497824) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))) (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)) (.fork (leaf 96718788228420168508112928) (leaf 55531042021381))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125908377215173) (.fork (leaf 125908377182341) (leaf 70))) (.fork (leaf 198) (.fork (leaf 6912811079) (leaf 4899528711)))) (.fork (.fork (leaf 5839052807) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 13490512007))))) (.fork (.fork (.fork (leaf 14430101703) (.fork (leaf 15503843527) (leaf 15503909063))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 44535120453701)))) (.fork (.fork (leaf 57729259987013) (.fork (leaf 48933703852103) (leaf 57729796874311))) (.fork (.fork (leaf 44535120453641) (leaf 57730333745223)) (.fork (leaf 57729259986953) (leaf 128106595147973))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128106595147913))) (.fork (leaf 74) (.fork (leaf 202) (leaf 817072465783336024931681452042)))) (.fork (.fork (leaf 14698520779) (.fork (leaf 13758980235) (leaf 15772278987))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))))) (.fork (.fork (.fork (leaf 51132727140427) (.fork (leaf 44535388921869) (leaf 51132458688581))) (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 51132458688525) (leaf 130306155323595)))) (.fork (.fork (leaf 130306960629963) (.fork (leaf 130305886871693) (leaf 1695823))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114912858300615) (.fork (leaf 122609439695047) (leaf 131405532717255))) (.fork (leaf 113813078204559) (.fork (leaf 1712209) (leaf 62128917192781)))) (.fork (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000))) (.fork (.fork (leaf 123709085524113) (leaf 132506252353681)) (.fork (leaf 63228026200147) (leaf 63227623530515))))) (.fork (.fork (.fork (leaf 133605092925651) (.fork (leaf 133604958691475) (leaf 8043744303020015894674))) (.fork (.fork (leaf 1744981) (leaf 102762974726248130400632900)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 9003002018649834406084) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9002984002601856041108) (leaf 1761367)) (.fork (leaf 119311441748167) (leaf 122610110881991))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 118211661586583))) (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 53332287332425)))) (.fork (.fork (leaf 53332287332377) (.fork (leaf 103972048137830297584074776) (leaf 136903762043093))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 136903762026697) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 8265118743802991411352) (leaf 52233044189259)))) (.fork (.fork (leaf 51133398212635) (.fork (leaf 52232909840411) (leaf 104576584825608357357961242))) (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 122610245001371) (leaf 1810525))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332555817045) (.fork (leaf 68725987057755) (leaf 68725718605909))) (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 68725987057741) (leaf 68725987057693)))) (.fork (.fork (leaf 68725718556749) (.fork (leaf 68725718556701) (leaf 105180088500219139439820828))) (.fork (.fork (leaf 105181121517887267174711324) (leaf 139103322218715)) (.fork (leaf 139103053766813) (leaf 139103322218709))))) (.fork (.fork (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 139103322218653))) (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 1826911) (leaf 69825498701915)))) (.fork (.fork (leaf 53332690034719) (.fork (leaf 69825498701911) (leaf 69825498701855))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (leaf 140202833862875))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 140202699612375))) (.fork (leaf 140202699579551) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)))) (.fork (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051153))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 9445746397716005191888))))) (.fork (.fork (.fork (leaf 8302034753247350751392) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))) (.fork (.fork (leaf 9445746396616225063072) (leaf 63229100073059)) (.fork (leaf 63228697403427) (leaf 133606435234019)))) (.fork (.fork (leaf 8634112179769926238370) (.fork (leaf 1876069) (leaf 107598678076773038304280612))) (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076773038304034852) (leaf 130307766132901))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003056068993060733092) (.fork (leaf 1892455) (leaf 61029942616135))) (.fork (leaf 61029808136231) (.fork (leaf 128108608643271) (leaf 131407277777095)))) (.fork (.fork (leaf 128108608413863) (.fork (leaf 131407143526599) (leaf 135805726941383))) (.fork (.fork (leaf 135805189808295) (leaf 1908841)) (.fork (leaf 57731273498665) (leaf 62129454227529))))) (.fork (.fork (.fork (leaf 62129454227497) (.fork (leaf 57731139051561) (leaf 62129453998121))) (.fork (.fork (leaf 136904835916005) (leaf 136905372803303)) (.fork (leaf 136905372803301) (leaf 136904835899593)))) (.fork (.fork (leaf 136905372803273) (.fork (leaf 8855486620552901755048) (leaf 59930564976683))) (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 131407411962059))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1941613) (.fork (leaf 68727060930667) (leaf 62129722712109))) (.fork (leaf 59930565189677) (.fork (leaf 68726792478765) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (leaf 59930162339885))))) (.fork (.fork (.fork (leaf 68726792233005) (.fork (leaf 139104396091627) (leaf 139104127639781))) (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 139104396091597) (leaf 139104396091565)))) (.fork (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 139104127393965))) (.fork (.fork (leaf 9298240007368016167116) (leaf 8855504637150434525356)) (.fork (leaf 1957999) (leaf 69826572574827))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69826572574823) (.fork (leaf 69826572574767) (leaf 69826438324271))) (.fork (leaf 110620845065368920025317422) (.fork (leaf 110621361574202983892762670) (leaf 140203907735783)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 8855513644349823500462) (leaf 1974385))) (.fork (.fork (leaf 62129856946281) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 9445818464107210014928) (leaf 9445818464107209818288))) (.fork (.fork (leaf 9445818464106941382832) (leaf 114)) (.fork (leaf 242) (leaf 7986913395)))) (.fork (.fork (leaf 8255348851) (.fork (leaf 7852679267) (leaf 7852679219))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255332451) (.fork (leaf 8255332403) (leaf 7718330451))) (.fork (leaf 7718330419) (.fork (leaf 7718199347) (leaf 16577896691)))) (.fork (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))))) (.fork (.fork (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727329415269) (leaf 68727329415253))) (.fork (.fork (leaf 64329148571733) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136905641320629) (.fork (leaf 139104664576229) (leaf 139104664576213))) (.fork (leaf 139104664576181) (.fork (leaf 134706483732661) (leaf 134706483601589)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (.fork (leaf 69826975260727) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))))) (.fork (.fork (.fork (leaf 136905775538359) (.fork (leaf 140204310421687) (leaf 135805995245751))) (.fork (.fork (leaf 2039929) (leaf 136905775456473)) (.fork (leaf 136905641238745) (leaf 136904835801273)))) (.fork (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69827377979507) (.fork (leaf 68727732068411) (leaf 69827243696235))) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 67627683504187)))) (.fork (.fork (leaf 140204713140467) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (.fork (leaf 140204578857179) (leaf 2072701)) (.fork (leaf 68727732019293) (leaf 114852675792889672658419772))))) (.fork (.fork (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228)) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)))) (.fork (.fork (leaf 9445872513899808129212) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))) (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)))) (.fork (.fork (leaf 70927023841393) (.fork (leaf 70927023841377) (leaf 70927023841345))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (leaf 70926889525345))))) (.fork (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926084087873))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3227907) (leaf 3252619)))) (.fork (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3482023) (leaf 3514795))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3547567) (.fork (leaf 3211529) (leaf 3178765))) (.fork (leaf 3195149) (.fork (leaf 3211535) (leaf 3326223)))) (.fork (.fork (leaf 3457297) (.fork (leaf 3358995) (leaf 3195157))) (.fork (.fork (leaf 3375385) (leaf 3408153)) (.fork (leaf 3424537) (leaf 3473689))))) (.fork (.fork (.fork (leaf 3490073) (.fork (leaf 3277083) (leaf 3326235))) (.fork (.fork (leaf 3522845) (leaf 3359007)) (.fork (leaf 3408159) (leaf 3440927)))) (.fork (.fork (leaf 3490079) (.fork (leaf 3522847) (leaf 3211559))) (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3506473) (leaf 3244331))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375405) (.fork (leaf 3391789) (leaf 3457325))) (.fork (leaf 3522861) (.fork (leaf 3359023) (leaf 3408175)))) (.fork (.fork (leaf 3440943) (.fork (leaf 3457327) (leaf 3359031))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3522875) (leaf 3350935))))) (.fork (.fork (.fork (leaf 3375425) (.fork (leaf 3408193) (leaf 3440961))) (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3547567)))) (.fork (.fork (leaf 3211591) (.fork (leaf 3260743) (leaf 3342663))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3342667) (.fork (leaf 3211601) (leaf 3391829))) (.fork (leaf 3424597) (.fork (leaf 3277145) (leaf 3359067)))) (.fork (.fork (leaf 3178845) (.fork (leaf 3211615) (leaf 3375457))) (.fork (.fork (leaf 3408225) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3539297))))) (.fork (.fork (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3539301))) (.fork (.fork (leaf 3391851) (leaf 3211631)) (.fork (leaf 3285391) (leaf 3375473)))) (.fork (.fork (leaf 3408241) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3506545) (leaf 3252619)) (.fork (leaf 3449251) (leaf 3187075))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869))) (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789)))) (.fork (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707))) (.fork (.fork (leaf 3408255) (leaf 3473791)) (.fork (leaf 3506559) (leaf 3539327))))) (.fork (.fork (.fork (leaf 67) (.fork (leaf 195) (leaf 1138695))) (.fork (.fork (leaf 1105931) (leaf 9664782352)) (.fork (leaf 10200743943) (leaf 10201653272)))) (.fork (.fork (leaf 10603446279) (.fork (leaf 10604306462) (leaf 11543085063))) (.fork (.fork (leaf 11543830572) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 1695751))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1105999) (.fork (leaf 1695879) (leaf 14227767303))) (.fork (leaf 14228185172) (.fork (leaf 15033171975) (leaf 15033491552)))) (.fork (.fork (leaf 15301927012) (.fork (leaf 16107044871) (leaf 16107233392))) (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (leaf 17046757502))))) (.fork (.fork (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 10200743947))) (.fork (.fork (leaf 10201686040) (leaf 10603446283)) (.fork (leaf 10604339230) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (.fork (leaf 1695755) (leaf 1138767)) (.fork (leaf 1695883) (leaf 14227767307))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14228217940) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (leaf 15301640203) (.fork (leaf 15301959780) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (.fork (leaf 16912449547) (leaf 16912572540))) (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 94567664025616) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 9664323600) (.fork (leaf 13892714512) (leaf 131951059927056))) (.fork (.fork (leaf 138548129792016) (leaf 86871619387416)) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 10201194520) (.fork (leaf 13892780056) (leaf 116558433779736))) (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (leaf 138548666662936))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139648178307096) (.fork (leaf 94568603549726) (leaf 95668115193886))) (.fork (leaf 10603847710) (.fork (leaf 13892829214) (leaf 116558836432926)))) (.fork (.fork (leaf 123155906297886) (.fork (leaf 125354929586206) (leaf 131951999451166))) (.fork (.fork (leaf 138549069316126) (leaf 139648580960286)) (.fork (leaf 95669054717996) (leaf 11543371820))))) (.fork (.fork (.fork (leaf 13892943916) (.fork (leaf 116559775957036) (leaf 123156845821996))) (.fork (.fork (leaf 125355869110316) (leaf 131952938975276)) (.fork (leaf 138550008840236) (leaf 139649520484396)))) (.fork (.fork (leaf 11677589550) (.fork (leaf 13892960302) (leaf 116559910174766))) (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 131953073193006) (leaf 138550143057966))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139649654702126) (.fork (leaf 14227767375) (leaf 14228774996))) (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15301640271) (leaf 15302516836)))) (.fork (.fork (leaf 16107044943) (.fork (leaf 16107823216) (leaf 16912449615))) (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 123159530176596))))) (.fork (.fork (.fork (leaf 125358553464916) (.fork (leaf 131955623329876) (leaf 138552693194836))) (.fork (.fork (leaf 139652204838996) (leaf 125359358771296)) (.fork (leaf 131956428636256) (leaf 138553498501216)))) (.fork (.fork (leaf 139653010145376) (.fork (leaf 131956697071716) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138554572243056)) (.fork (leaf 139654083887216) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨(m.upC 0 0 [1, 8] (by decide)),⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),⟨(m.upC 3 0 [1, 19, 35] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [1, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)),⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.upC 7 0 [5, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [13, 1, 25] (by decide)),⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩,⟨(m.upC 12 0 [8, 28, 44] (by decide)),⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [13, 8, 44] (by decide)),⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.upC 13 1 [9, 5, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 30] (by decide)),(m.upC 14 1 [12, 10, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [10, 6, 30] (by decide)),⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩,⟨(m.upC 15 0 [14, 11, 7] (by decide)),⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.sepC 16 (by decide)),⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)),⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.upC 19 0 [18, 17, 3] (by decide)),(m.upC 19 0 [17, 23, 3] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 20 0 [16, 28, 52] (by decide)),⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩,⟨(m.sepC 21 (by decide)),⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 22 (by decide)),⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)),⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩⟩,⟨(m.upC 23 0 [21, 19, 55] (by decide)),⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [19, 31, 7] (by decide)),⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨(m.sepC 26 (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨(m.upC 30 0 [31, 28, 22] (by decide)),⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩,⟨(m.upC 31 0 [29, 23, 15] (by decide)),(m.upC 31 0 [29, 23, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 50] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 0 [42, 2] (by decide)),⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [38, 42] (by decide)),⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 45] (by decide)),⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),⟨(m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 45 0 [44, 47, 41] (by decide)),⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩,⟨⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩,⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [51, 53, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩,⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨(m.sepC 57 (by decide)),⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩,⟨⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.upC 59 1 [58, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [57, 51, 43] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.upC 61 0 [60, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 3 1 (by decide)),(m.bitC 5 0 (by decide))⟩⟩,⟨(m.bitC 5 1 (by decide)),⟨(m.bitC 6 1 (by decide)),(m.bitC 6 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),⟨(m.bitC 8 0 (by decide)),(m.bitC 9 1 (by decide))⟩⟩,⟨⟨(m.bitC 11 0 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),(m.bitC 11 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩⟩,⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 1 (by decide)),(m.bitC 14 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 14 4 (by decide)),⟨(m.bitC 14 5 (by decide)),(m.bitC 18 1 (by decide))⟩⟩,⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 19 4 (by decide)),(m.bitC 20 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 21 0 (by decide)),⟨(m.bitC 21 1 (by decide)),(m.bitC 21 3 (by decide))⟩⟩,⟨(m.bitC 21 5 (by decide)),⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 22 2 (by decide)),⟨(m.bitC 22 3 (by decide)),(m.bitC 26 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 0 (by decide)),⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 3 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 39 1 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 43 3 (by decide)),(m.bitC 44 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 45 0 (by decide)),⟨(m.bitC 46 1 (by decide)),(m.bitC 47 0 (by decide))⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 1 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 49 5 (by decide))⟩⟩,⟨⟨(m.bitC 52 1 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 1 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.bitC 55 4 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩,⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 14 0 (by decide)),⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 1 38 0 (by decide)),⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩,⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 7 0 (by decide)),⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 21 0 (by decide)),⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 4 1 41 0 (by decide)),⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩,⟨(m.pairC 4 0 49 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 38 0 (by decide)),⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩,⟨(m.pairC 14 0 38 0 (by decide)),⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 38 1 (by decide)),⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 38 0 (by decide)),⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 22 0 62 0 (by decide)),⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 55 0 (by decide)),⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 62 0 (by decide)),⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,36243148804,37316890629,39464374278,39464439815,43759407112,39464570889,43759538186,43759800331,151735020720141,46182978195470,81367350284303,151736094461968,81369497767953,362878838411282,59379265671189,59379802542102,332092513292311,464034445496344,85771840229401,94567933251610,94568470122523,367281180872732,376077273894941,499222576205854,27651248159,19596021792,23354118177,27649085474,55572729892,57720213541,62015180838,53959954471,57720410152,62015377449,62015639594,57718050859,62013018156,178140481753134,230917039886383,195734815412272,230919187501105,178140479787058,230921334984755,230917037920308,512426380529717,512430675628086,477242006474807,512426378563640,398961164933269543421546554,58794086459,55033827388,63089119293,63089512510,63086891071,34536232497912903700545,204530908565570,178141553659971,204529834561604,169343313154117,239718501879878,204529832726599,521224621297736,521227842523209,521223545458762,21745864780,25503961166,29798928464,21206896722,56109797460,59867893846,64162861144,55570829402,32174977212080062009435,477245766996060,490440443531357,543217001664606,477245765029983,472846644777056,208932176760929,204533591281762,208931637792867,490441517404260,486042933760101,490440978436198,34536448719079703908455,244119770468456,244119231500393,512434434576490,525629111111787,512434432610412,525628574109805,543222907768942,543220758188143,239722258862192,244120305373297,525630184984690,525629647851635,31947657332,33021399157,31410196598,31408623735,33021464696,31947067513,31946543226,31945494651,33020809340,33019236477,26577834110,26576785535,22281818240,66311590017,67385331842,65774129283,65773604996,65772556421,67385397382,66310475912,67384742026,67384217739,67383169164,60940718221,56645750926,302267762492004626020765839,274909317206160,274909316681873,257312835670162,556419732115603,547622564827284,547622564302997,547622563254422,556418657849495,556418657325208,556418656276633,538822175264922,538817880297627,279307900653724,279307900129437,560817778692255,547623101763744,547623101239457,547623100190882,560817239724195,543216463745188,279309511921829,274910926442662,279308974526631,279308974002344,279308972953769,270508584964266,560818852565163,556420268658860,556420268134573,560818314645678,218839483159155665702949041,379611858025047785011482803,25962752060549764298613802255945909,35421892403824187412664,2416686261896018120986900336825,25962752021863252519119547878772923,218841106616742743149580478,309522645737434884140306623,295005647204103767823323330,311907879299243541086212292,23909610725211147210949,2416152775,4026765513,6174249162,10469216459,36780085453,38390698191,40538181841,44833149139,3490025685,4026896599,7248122073,11543089371,37853958365,38390829279,41612054753,45907022051,129757137703140,129756063437029,129756062912742,402469848453351,398071264547048,398071264022761,402469311058154,402469310533867,394124871286943072905269484,33945864629959086248173,200133935993070,186939257491695,472847183614192,468448598135025,235322603573490,222127925072115,516831944216820,25962752060549764190503219527389430,25962752060549764262585005237047544,110874169593,86178107642,26714110299565811962108,379619974628471217820340478,257527913381994995692802304,276870726549865660946780418,111947911428,110876397830,20203726429766389912307142815322380,114094936333,29856974723800339790458176694391054,461828554846805744978694416,473913975381508598435877137,494455678061052546466844947,2060145022143449308805405741332,116241895701,116243075354,301056917940763964056211740,3793203039553154290014651683101,36750364204313750999328,461828554846805749273661730,102284235044,110874038565,2436495720376259463441191375142,309521760167592166357209383,28042366043830084112681,102284431661,3773395991840173693419877044526,696981374102783336584288512231770890441007,110337495344,3119763651097492908273139454257,696979375635865440794415236090395668844850,478750269027835068952154419,484784271504135513069195573,102285480247,37783490022612003590458,308304126367774272855937339,113022505276,27747218134252147839294,2535609513438380717716632736063,37783417958417406103873,309521760131528172886528322,470287788290532664729211210,20771653705709708188292620749050190,8600633083084023788327799076557136,67797605706495997883648211980384342356,664302963572076130396118206641637491347800,3070244840157428127491185906009,309522645683402684265075034,24015492190628864552925920927945051,170161387157184808187556202357419348323,111948763492,28883300220580992939598538756723045,301056475002715806500065639,20771653702081897369456455469699440,37783526058004213338482,102286004596,111950074235,3783299521305122734857978089854,20771653668229170118764887961440639,301050276302176920407773568,114095001985,1881880445346907620353327534466,309522645665377284733538691,2079960525695456527984223687044,2466266734841771506305476989320,165507466301828424719526007485348647305,25475914766627096899847912269386122,3169281252668854067275066937739,2436495720376259463441191571854,2466273982050450724810612576655,37634654943360616010130,114094805395,309522645683349892941975956,696981374102783336584288512231770889916824,37192671561568915329434,37192960000856571285917,37488324078818037895586,29856974740725743986936139547644325,30830530399284500837764638853992870,3109780340941191454815375233447,37783526084399740719528,99062550953,301058836456188620449812907,3773395991840173693417729036716,313127431740630872017408431,70456386216624323759461067773664432560,309521760131547963826409905,115170382258,37783526090996810486198,461828554846790351815905720,37783526090985535410617,30830520495764186554687255288385980,116242420157,479948568225676996370371007,37783273852023007089089,309515561052550556100366789,250273620792726850219020743,70452816175774495827795735522111001034,70457359891139638563532955323616924109,110873776590,301055737186998253744067026,2050240292608198742399634641364,20771693325833823206743144270959064,2535607095438771179502602064345,115168023002,4612246824929923551,309522350517465511801360864,16949922194029230934797035384572769425703178725,696982703006230821012279327862065770959334,2535602258554594675168554422764,25475914766627096899847914417197549,4248764971648702732978275488238,3783299521304960605267365433840,2416735828444972180940004954609,295005647204108173386584562,114097164787,2436488466673677722497690833396,2416686261896054156380989067766,2535602259293131190784249074167,195868269128859846537515512,30830530399284500837703066202313210,116242878971,30830530399284500837764638585557500,309522350535497500080345597,11419190362871489203424657657406105919750672895]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 88270646937561967595260932368971265782695504100832343067618165022667604272259167160282008955892122029425173776023299500350734222577965643571310291812889812366460834612847839945632497056528507817069206411319637064121229826890260290872846818530331959398467460943660187230880109334199998773295919749299354110475602296326308725140837085728980642502700387084008978294589251183353205049101223422797073485226830575307152623141975881215662545381531410057480300244071921191478593458240604266990604303469623685727191443825645590997308133043373591950650152451639212106784384002422038141539815697510417028648067909820776244365104461505804945465485407663950019731350631431223047600636426765870671875193702600945279729786151849347939996683536478411269802044382570859660177001224097422451259198293060610473408201898146143502181215095066628285680147774626331294871547365842155833915002868935801626993833285693930752236129276055865962654596577649959757623901252078638306778414918828548307225964345019874738325483995431035458144772830630207943877631297447399015337665924437398123161297458948766344217610554970716333129625421561677189618396330617682581048047064494155785091702507226370474457774968154262762016418304188612934463719871407138273916748354023574320701198999851810909644099068083991971410212906319829947687323666123293526719291420850855957849847351720692908172352231574493376458444225688009696927716775738824904497600360790205064632943050152970147582672571339658561576639941619919488576541370494604439189757019230099432709954811997081559414197761481765032791409777125849909788436852145045564985114973452320984954629221798639102636475664793911446766460396758669960518217415298838535097982760544205130044358443059363521834082895001467042432743774960334207815789301252913620491909578685791177597134805047191403572583418842519096577376772220020496073554681789314529522707055273383659672703949527854831713582296508432830645429863575250228349598488556762241245404074211178758844107062915034862928833949872226677176284393608516310101264737379579574345532277699227474575667254910918215036716295010469016241783066266153344871695239264474947790861924740712047821173546985168313605480840848408011284810007846760448190844058913639220775017394329439200644315670085249218667817826738851364850989402262339937883114247350442284070098937214096706172864887916098464777426169593089470328883398256282723828297052242620742770290370746265900139699258269595749409313283673860397807235111018093658944387841854201481337661393727747434700802712489527599621143796707589422480229543202837779028235141405725514318460357243027491363904394769327591450573540694954649553316999125311911354297143964678389242484936255232577572573532849811906572032916954695794146587972159481379184679075838734561858849518871227384075385041499896275780383304255213954224493698747869781498761396363596492281161332073570965476307514045594840562203481639729659472323544776127773043276898220637937447644592051287107499120437033646633790716652380587295211770023662132910820948931206058675236308930757843497478953230247909924604527961709638806142106821927769716800094604971898804370678114126551474414203608175482000828537575462591331373524776557508093055939525763926883883481154932415702808775694391016394326968269949269458609801768085321312803568385752871375939167880365007729459135961381695942788324999828451506604588309030599741939564930936862419357706278933858552797610946463836119368768910721031921930645143526528066039247851078317542420941415165936146065701968531400780522947205422422437409069648448284841036158115735187006848452801553760300012060430191901328545843165318118537995164043644628171465575605739222907237711766700032500532546778633330584490529506092813491754397980992855514864483065940121679069612921193060507648626508523177330000216595111435973479380628570715669000340249232166376898921450605095742924396498708642745551642128509125717889251573445475164253680919308239287644621553367191017498255761662039884238533186550615384605173013250767381192410838597020835603162874294190156237094431182351627100642178183488080408556220356745450025685945222619220042587876943314724167398877573663873254810224949439471373120778319807079281482422855472411609008464326411298013186)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [838177046122932769648548347928219967801052871741084172,3763492480676610742045980365325,2416716485631858346873209131537,2416716485631858351272060949010,2436495720376259463445486866963,19797682029174297879332136699007515,85080734083956028483959120700346536479,25962752021863695313052498836361766,2535607095586705459660727423527,2436488466673677724694029636143,3783299521305122734857977958960,102821302833,696979375635865440794415236090395400507955,2080014525801965732134944946546010033033781,3763492480381408725488492253750,3763492480381300654491941311032,111947452985,113021063830,86177518231,3763492480381408776077034001061,36749337333016075899613,3109852885197285618142229107422,162181069680248262223133679407543292652,93547345720580386363866325529095095471987892720504,766338758143400481076255490331380006403824121525080956,305885979580639835958940541,114094019454,309522350517430315079471999,305894981663805400258057088,113020539777,86176994178,93547479525051577547605174743404731362156928603011,110873252740,295005647186089369313842064,6277847106710736740976686275274990483549629602171410748381,2080014525801965717620751525415156205392863,461828554846790343225611232,29856974723799011120428926998320098,139579116047406914187358916927346906491881717666788,696967412583903376551116235834102146798566,1043088257780247062329647930410387935532358803051080327878296768247331948799560638625150702591]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 889292020379067815587924649245702968750024551793063585331897137506282865032354867214346211820099741411287092208401490068202989206729937579637683994054811250056680660206296355050587059955896138153374104435003742815335068724168911066036998301729766567799856946274851063606414646304645933439351921955999378444215132134389259111521703680316126377541717134118123201655879002774370020926667292635076220573782704820404158145233579906476105356848626324706722195548875971819900149181773511811343817909368604120623421068254431656303683672672363847270855496430647796811985414087583694064326718775241114289809903108675076148998341032319917485214672196099457241893767373591742558060198476416686191226726254142068888400008646693149565846842091872123580201985430836755756108090291051962226975306555826339149850563888566641623681035860881028302807378261942931952589776317574666783683578666012673812272787917489485906250495427356868465645677012050672845426585816167890344353783449394407777903842142363635140565350316569820191001564769667393958119050672654002533119201309441228882921079858142531020543541276087700744599695259592600008886491094011151295973050886550872853936898012724004988651795853919668132635611530554232369508127886776775164239633632413028648828018016444501038719560845121712085033428137011242192314105941374217106009237395577504192830522024329941776359274056207423043034693015432116009959087341012577334848403915713168812988519858310279075527585107505111445689992447723826656137519487305309122891231611995346747028978699989664144241710445663888573499806802163373913754300280045826243191509889977056888941380522147602060349490816105136331887491505426622079384099310315711523343364860290907561356559874901919647882776513091255966360803383337160350290487473745500539250845400294083600191381557950947803319705852063940046192119135935661511974835143804435628721277246980084937263736081261205155981941595667541110649049622168422903989892490132032683149687390629780807259936038755337557603271488109702837756678699237357913964859819142227876975857876253571706600397178245565198820837234072748920397976884451515166557140671103649071132211100938637998481384472527405229217027037102940243169877171066578473157443929819720295916593671033271044143874629876031911051101837870339962763929822002824259199878203359806736759998827700025939270368793655687350572671462772627080339524148389410445083472810388230684217363471396696385067026164424537308852219588020489771653342817600597613163941366897348388450961937045738202920100739979399501271930427661203013621407377162046184844951111863138770279040733881106174657738467129112076600873606588451932709238636792596012026974415374654218738394842020114517837653378927544705755924094743479183754169191701072994739869728062462264107164704551334375334141224223837813108956255363348262490501147932179835641782812842155346871394425281549937629795538381226267431880321080098611364166079897050916171490604207768815099739680274867055841816213639398621)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [6032453256304777015249171479592212731305688902617535747317,2466199027616526871086307972406,6277847106710915174164187755329985005571969323336790742345,2535607095586795566837647447370,85080896313544063617944993504364598604,309522350535497500080346445,111949288783,2466271563903663596975080740176,696981374102783355927101626065837685216594,2377056458551455663814051927383,99063207256,30992789678531565876407676504610137,379620269776376397172643163,37192743583977506772319,37192743713720954688866,26043881735241000870702729293337961,85080896283817780883480220993607144810,696981374102783361978372380764608531010924,116241962349,23909826915584906827119,297423793991242611088889200,33649779844097590302068,35420667275173707650422,20284846164662158320711406885868921,23909718829193849738619,696981373615926245292694270235690526578044,34684040540910610683262,33059484033738884519296,32321614270791040505223,3783299521305050712447506158984,696981373615698460698393135481845781009802,3763492480381300700669818606987,25962752079892577412450068075025804,37191554706249824998798,102822352272,3773395996563116707419159270801,3763492480676610709047746139538,32026394321216353146260,37486702611429177890198,3763492480381246595901639005591,459410703171527897864082841,25962752021863695313052498836493724,24015412928616427339378711030011293,25962752094399687247816819125556641,3451282950234845045740258004949155096224963550341353045964171020375458,28272909944783316297500684400540369212723949550702900648099979459669824932,421299188677877386597106545252240121100897115920815042384245331365,3451282950234771509901000859170113888352523959810871853073956991178150,28272909918452029111906120798190171601061121791263273079695435696946058663,3451282950837741117332104971376004147003027533602033212706726241146280,28272977359456511911402914822508107057290838869334140707656538928817935785,28272909900345251360769679858423720834522745554036897691608162235193791914,28272909944782110603455175715734781231196425671421677036590363596268279211,231611678119347365397524112675668513754777613784191958460578078981493414466988,28272909951363928235203682702966659733081515349574572850918627483493635501,421299188530832643557812557079250835157902507984022470400819893678,3451282950234845108597982014133274383264732160890004667871369828275632,3763492480381408751883483223474,33945143970446965806515,29517817271173190391220,31583672463447323907509,309522645737445879256585654,31436639013189729228215,340930363327552033328272824,442485446296811935570007481,442483380261475680100226490,319167042135229309839873467,324003335781555780356019644,355439244482743809409619389,423138205676134613663028670,28272909956299839011161559861827572794318156259973668936007047044564030912,2505817944724565500779637282241,406213243949297436000261570,257528946796054668970464707,297422908529495076428682692,3763491271455481050856539723205,3109856503562975099229216085446,493256788495342665231177159,493257378863210619048629704,4090253029095270880087980479946,4090301392622498481251604567500,115168220621,4129915476241102157048018441679,113023030736,105503954385,105504216530,475112864947218479671547348,475123491568991181428037078,484794307758040261008233944,484794898125908214825686490,109799380443,109798987228,3451282951038338623717732826842786574657429030474614499294955756099037,3451282951038338623717732826842786574657429030473433907674238344795614,3451282951038338623717732826842786574657429030471367872337982875014623,3451282951038338623717732826842786574657429037728464564887910157161952,3451282951038338623717732826842786574657429030461332735468892724762081,3451282951038338623717732826842786574657429030472548463958700286318050,3451282951038338623717732826842786574657429030472843611863879639143907,3451282951038338623717732826842786574657458754334036512087653609674212,3451282951038338623717732826842786574657429030461332735468892724631013,3451282951038338623717732826842786574657429030463398878898140348716518,28272909934906070005495667317496107619594145504419670927067145738764195303,28272909934908079021365911535129540261177528602341961299124882836743820776,28272909934906070201691015874159782406160787542659124556800457181251278313,28272977359458520461316683077698452020183726141895951124227887972211791338,28272909934906070005495667317496107619593658617634743794208516632996222443,28272909934907275552343782039991769280131358021040699607332181081620518380,28272909944782311568826342030766011828090887504190269916059130187578906093,28272909934906070005495667317496107619593983245142841713703754160217036270,28272909934906070005495667317496107619593658617644415200765433666394133999,30255578934535570724336,34682797512225863112177,4863988760683451892,4863953572553266679,32470161148247404025337,35420883269812655396347,28272909865788852138953385607735680290304922578465670030578022371720205823]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1434555319568454757435454626989180982183844410346569889470532160757217666306799752396423407343564711630267667545398129499537052829911320084682974392646080944151577824884852836807511742567701752458934225364495333586100765992079526549080571480417427503957596986911574163961377395381968647653972562227538781873763816142503531384181819092420177537517055155434708952382301761714521692017941243322551449022005650478749502072769439186914708964722957432683751526856154124574373067164845778827717761676101099228994362241521753199785058572055106919715232441937043350032808722805097368034041433607347401602541383564759570363140277853887828639899062837262090536710237026598678446610109183003001057335012530865136195671532361010548982605054941186103194674401604365027915535757598715005678865011669041993456481026718633443709075547621282435400883014687714493428421215192666998465465114614751888253730719864748937883400369772444827034135700009793162570200137331668984661231133887663491877798710544416660787399385854660339068926942999906683040256616831101260183763054570041886213348797218043854872715417499655811106364382824812147111011330093116356666857991063096353054868404537376224053457836814953102629863536592955352928418686099248553202757462398627253664809132053719899118202425727543546803843136144796816590238486352216973917710297986686469874123177295772098169256798673658423786585471929042456824110411043852764326368808884208241923013744085042824048906368592049000645773966400059996140936486485954688566886234687892302127082542011687902434220908072579510258847021598690694195976119046236657298592462987620965049918889219752939929328947788030045841994866316052472965543241969343971031891078505664489907400721740888435332434082270857015995839612347359987672289660970230190617239224159605690152415499514335829331890320997656323087536154383820276415806968814918789888802839733388914926358749141356184013381296742855505497897247610661586068410769600221014654070113755421466524901138814242571195377310773801210155289213193535439658530915306243632571482466927090491857982288615020515333054048043603221331735496363474697836879246558124859476051814463370690419364521040596628923315043782667612033989256087039158111819144860258772671046943664209045577224715756334213420249551598815887403614405461154065511039919928945827000357033599341645501641286625481977044233043704487291732054084662800352749397872787566205039496379721963229601299154328423202254059636970098881402535360521727536390789515283014614831127574540206808104795394935468258636668794613426206828318422769177991292962425860344483388004141012029751959304977116280111755772632134240187704498499452858089524506635206410051277286044802016984338140557976770468024599520127132627321820079362380921140003636373448541335363911636022268679215967948991886181303550887530814183386264550329641936503845656552663316425618957511335010306071107394914808493191120676179269712964088075514070466863267384765123897649479625866189099339424131186485395007398196165927967595705987094522400847738773341826778114839967746684308783270353138698224230207824365492126895007283499954301730055740473809299435737081245933451811873567668041634809922014983002073377597389749046538120585830335813567087252875407721152060242859948744862771313516229515403139665305980618025021455992305)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3451282950234771509901000859170113888352523971903524250129811295737347,28272909898699746803448473450804068555725539393667670381390708078242207237,25962752096817538851023880478266886,5709671416650001251793502589716905819424724487,3179136414621700494063995328008,15543196612244861463754831709758168527427903648295493153292357760129633196110216959497,1897362867705914247706096599533642580315767600610877447629621044412109734607623691,3644748160043960782833118090764,302267467019820483630142990,231611678213736803037524114326701138721681289492809595981485303169534750135825,28272909865788852138953385607646477309510800085899527157487428925159413269,3451282950235041279999834260921900957608793550077298363500408721413656,290175256011325970941253146,696981374102783355927101626065837685741083,3763492480676610673863373526556,28272909918452029111915100264249932668590565230875481922568201746490103328,29856974723800044570495395517994532,28272909918452029185465906759752836802261779094478113893394913561758963237,37783490024808610928169,3109852882245806566348700849706,3109858921414632362678089487915,4040787420632753455921579234861,309522645611320897482626607,2535609513438380746312258524720,309522645467177110828193330,35569087794527936714299,3109856503562993133419739551292,2228552017806835285577062618685,1862070986719092325309359887938,7356864646146765486852375785961847528991180199388343572038,29856974740725743986936139279144519,231611678348552996039263281249478036250132817090909220878263618072673336464978,34093618750726335108692,28272909951365735231333855137584285378428509116537710022711758005648791127,461828407020607583086941784,25962752060549764298607203038565977,388084079850297963568535130,3773395991840137655824617051739,3423140386208716386,25962742176372263129399068762052198,3451282952444777241305710663804901173553927755911987805793338826987112,94767126121,304676020545159103629891180,23204334450932379557535878146889326,3763492480381408725489834432116,3525804365175551058874964514423,85080895838114635599865756829499790969,270826097397773511752160891,3109856504005751019983640270463,631635859755516942799583184777927449515650,36749337333015270102659,28272977359456511911390934162657670128000873326041566815871967854951962244,2505891689789857803518000010885,3763492480381156539303864473222,24015403015424706445376282373133960,36306507388855183971980,2535592584787124941598610724494,1897362867705860311357716725036005783144760328421608530251440611131822395452855952,2466271568626570575564973414035,25962742176372263129407868882032279,37488107906035924113055,309522350373304133230171808,4486124022847379106,85080490189924980418096507144166086307,170161387176995477069626962895728023207,295005647204103770776639144,36749301299813494134442,16414045439516299805913073099222574590314288819,25962128094038823589387852846208692,2535602259293131190783443769013,3644650234838800546445638768311,2535602256193681843239114413753,4090301392622498481252409874106,28189921856644709291707,253908023169185270478725872963636598461,24339961188000683932649102191531710,3451282942601178239618333204058407874696142592227672019644115020191424,33797822254624552359618,276871759909884328860096195,295005647150023189973276357,304676020346983128644851399,307093871986212386994329289,37191897052389272590027,227305210955813388692920014,35422018535405181605584,3927605124642084563,3451282950837765646240224885358805409998901550760322742492755221845717,35421856282648058959574,37783417916627104863959,37783417958408547636952,28272963879485789757524502232886227465692830089277734261582775408297023193,459410703171512495842432730,421299187844175865661646120145306553467504609699714372265582040795,459410555597559907776632540,3451282950636481477090390156953156533254041624464486346599982939018973,3451282952444286776881754216937863887137849552301964714605624878733026,3525804362961725590651708675811,3451282953449309612545931057354688886165714474112268629352675194214117,1109328479248702872074074789606,1267792054142494204109090363113,4090256657200985375872209491692,10304553583165017636569135665092333,20608176124192823071773857920718574,9087618921352024811390322480584431,231611678159808683586727696791657512796549673757749500566279229441840378058480,85080734083947566003203784101304637170,83085512698250258351621328679371314931,696981374102783355927101626057038639699700,60664682252001687756168255950697324383790985523155014730847998,1897362868810301494752937923095247144395644623595424779763516505387493241128261375,2436534410725430145565474985728,2535602256193645803446979041025,2535607095586705494857716995842,85075865770822369042751486915555170051,696982703574187846202461666431055875577606,691534862065506381993547226121776928298760,37488323869906533652234,37488324114002409985805,2080014525801965732132583763304575209903887,461847149182795861154797330,35420847241015636301587,307104350925728376260302613,307092543171918399801235223,3451289536472071370380525263119931990409886045130767254671191522449177,28272963879486592319219474682389305330476608915740234432024619529612334874,309521759915322405422929691,430393531643407235837728541,28272963882779208666157262955478482865437786481714872127725244839379867423,34536502762275232356130,231611678213736803037524114326701138721681289736248033662580041926414429361956,296213834703536110908839718,231611678321553552240810344913916148616762935914675308443684485844072372934443,374785747035486605189781293,461828554846755158048347951,2535607095586795531661597349680,3451282950837446812337379358277390880852998566328534034707251461396273,3783299521305050719057461843763,37783489987422799664950,24421288964529243791253746905585470,3763492480381246611295070230335,379621450331966117467985728,2436525943521749829174854391617,276871169560024181851690818,2505885649293406934004113479491,309522350283243135798515524,309522645737445878182713158,305885979580635433348994887,37272306354354142867972021413906551431710042625865,25962752096817538851017276697384778,270826097595949486737200972,309522645737434879845341005,163513705120849009428325977458597369678,28272963879485789487727463539714335829454713566661400030505733671007590224,28272963879485186959556571705753573711569046626538576240422547594927183698,32322569069099636365139,3179155757435102593695609919317,3179184780067605682460779091798,3179184777706134175465432160087,23319422911065019684697,35420883269812655265627,696967412583903371714232239643079863736159,2179039251643496560531780015968,2535609513290770771524779251560,2971186667866800910915966474091,84416120086088964778120943507185506157,85080734143406172115689785660422920048,85080896432393562271902303833058973555,3496097430124663032834954893172,10385851605610567035968202602878838,3793203037191682791815397775223,2535609513438434796092506740601,2505817944576991548189960869754,2436547711122496689609221281659,28272963879483378443130956701793609024865281880536660397230921038878250883,309522350085040771729627013,28272963882779209254671469973809705391741754357218406257897642101459687303,276871759909884336914470795,301050276284162521898817420,231612340970130409392316403428126785811639992037346099544638206089767335270292,127330231016539010713591683523282044842549349899143920417614429312110088742156535277590427,3842681952546502449131768649629,28272963882779209401791041896935035794143068963648082720100164200256870302,28272990846016885446357971437742164658588168008475164621638164038797334491,28272963879485186959556571705753573711569046626538571665521924322804209628,28272909954646901752369478884073058881612198239804180112514770423603632105,1393966071762472687780312526587237726492650,28272909944773874408442242631143232893908391017329761256130330238501885951]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 13005482913776588912091428188364557304229658122267544428029071553118125518425118503184267849016218252009605146565836517786449262255251661692078814683108698491050322201676096473508350133130287213601968958667186184742388767395198478873972719220691893977973115588086885634564380730972986743431833409380556984863538511745986088937752637968508658925987152947067679982161592028968203398007168913286519228706382156870169908331802279697355977882481989275996954882451552668603258978276363363378544997743619219559335556803691453898016786304660378932463743569497953304517925058750820290850573866245243631883860217042784831117150049841705123528681743741210543635962875950144975927850384042788650775048748765776954757367233899659049639698322786008386200848661488775828786313595121937913435649998098740252815353246812577428254304387653984202275960513393500477460885703736638673993020626109144064202598247646461836904235714546966065021207634133563255904902766073972330888484018569806359209464332421170762232322246356261786936011775495355810186070176675602348006015617758671211557528108303712839179604829677148339530894700155847641179315146051190010927319283387955679831416916516471602802270486383808533880566789572541892728252995171293212425221275581932412995054806715929607272813066659187016687030762101057575075878145639882151178633050932251352538799350648848210337729095892811829297649546563259897241757481886075639171415394644420531325782159203417792965853033695752729387625909687607354193051787623129980029121580700491607571538054852859980419478045386900710126107623897614090181006437014731769248998641140303534713208010691092228530273134051816215463165178684062329709473910159644539248221803946180798307442183196268094528973334241271247021106573568236924218380837606149503925106816900539438669130695983625336163505882429568796189972816844668855984307634208993209661807381905530190977308168325203700393171941047308620861665798211725206975025957660497673743575909388172951864840266775591772926249450435457139115507714900149799838083337696094153196482412730993870520114703036673301832701587762276612192710392087911500605820107905690581115044655876208083970152693240038452268768370321726740405221742052538747537895628913783837950063012037123174663395010639948767678688224185959920501619880849189563802828717654142238356878552244320066337898439658811094262458380470115608675715076133634292997219441840608191528847308337989153496202056178179319948573553453608667152691832189981243326531701255126680434720610783023706014716107158529491934964424943177891656544423697738176025350826983268812028169863201887292931554468176097083450348843531363563380002137756102322094266842369559429458104467100003032398968949671170970423514747747330059707443517658904111961097843737862618400763334229436880033985613025297512516145964345302569839405534134808084049560151317031536997881010397151003706869008122809782962831438224246784299471722186259136755609217077947500643578558016330621276523437618277226947565041376280805053184506736234065236788333905552778562085278963256472833822564138921734034327064516505392438610911296184848593551912072013653608004120032444938585421629944351590390714118571394970495132487202018779438208915160379486874478615707753799338303042131830069263245282127541909809958024122866262391815417922341495810655404466699584616834555639922329014630445632300776906049495856681060751764461864336844514814210307882380322861472336967393850826021374731036227355532029550723709702762568128229491615563905301394543235223174825267909007148170932629314020749512017759389189790260281582284812173069500579194003140653100840959299854275183892756668543780955252277925896394016764792807437304051379144735963123136445044646)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [20771713132875189750676890151983105,3763492480380958365525756188812,309522350535468915193944205,421299188530733867969564328689846021630843123960909499003835816086,2535602259293131190792571590808,309522350427345129734838512,3451282950837446812338110198315372675105874937310386251181923505576180,231612120100754173318808051374962870817647986159173336140496366825369284942070,1897362869031346130390814354128888907870350110726070210512420366286412914042902778,1747775317402283200554601264791981019764997,309521759915375181712627975,2179039251643928925887216883976,2535607095586795531653274835209,307093872184388361979369739,309522350283243135798515980,855683115125493138998285067226197809935904513470556559992276384694846662730439490184166306904814500649238,301049538324314381729175832,29856974723800339592247008747100442,29856974723799454220641849069541660,15543196574248815254807608173126681909676804973361141913801832848606468512260957542685,24015403058946036005546125238114591,1812555803146926324958976579872,3783299521305122741461758974242,28272963879483378958061431785029919663496187418640527077814017604474673444,2466271568626570575566047320357,3451289536070140663967221030559654900195670381001557286340675901888806,15543196592341770936869341887017950635045312136375134458058761237899818052020751964459,25962128094038823589385652212341041,2080014525801965701904715870424972638722356,2436495720228649482054496196920,284124281611710407660214586,15543196574248815254807608173126681908216240070785052191313363134183600682686319040829,43401632311561666273629363195201972667497161897137278082623688713846266174,44285055843950858438421011945573431925410903845575087561684491814492576063,45058051434791401582613704602148458776088754672668901006264929059440204096,43732916136207613335426231476591269889218141750012186787673724408470739265,44285055843950858438421011945573431925414230467785817712086726346374682946,42959920545367070191233538820016243038543617545129103493495521695405218115,43401632311561666273629363195201972667500488519348008233025923245728373060,45168479376340050603212660695944891183324645794012897040745294915138885957,369115557353811161764771468100800174293731707810752303336691382414795257190727,15543196574248815254807608173126681909677920114080201810493750084391872503354860116296,1897362863067482330909131857071128163070203778544760357288353084115268561276279113,231611677620542276722306134896377949593530733387307955664268237633957668297034,15543196574248815254807608173126681909678455397305828189101935087547872628629295012171,1043086265026529645096009123055646950949756113046348398998981886828565934990084726676412045644,165508845783010271029999256279255357774,11107110622448441762810362592906628391737497935,56377825827973983312230,15543196614052787668866128528937534275266071566235244723831458868982377482505311000984,290168910709783553533024666,1897362867705509799137336788994654990874374603760050561943543136448097105371208091,3451289536069969111269610886221151464217570456147143064892654723832221,15543196574248815254807608173126681908216240070780399406520556745125024039492592540071,421299992196047126992669892511106717875885680162216659764511021481,28558900526089675608296524681812395,2109703727635435256167126374829,25962752096824622490822376517245359,127329866336246294567383926154253778266946189099212558941095583701143194233387150183963057,696973396706349789276969820066295390443956,85080896283817785163665322033730820533,2466273990020326920764349258166,2179005401720583399504190249400,31732093114755835894201,309522645737393088470423994,27156904261108635736508,365111831775401148487539134,296219591114641966700992960,227305210955793597484276161,696981374102753636903678039636835883293124,28272990839430849871962499793433438468975660849945573974681301563754191302,290176585582277488735951303,29856974723800044570495393638947272,309521760167576760308505033,696981374102545643634264981916586035648970,2535609513438434760912161184203,696981374102753636903678039636835883817420,28272909951355892637727067165227765497124573732936156292799675698632759761,3179184781838457049551477840338,231612340956642204719476616398439052475586973940348717894678854150773741492695,1881890116605854540605524744666,3763492480381408787072150280667,5351970712616731244631980904588342565485111434491721716066856758024669,167502930630754756902391708598337935845,231612340956635624910787142430382016856669871792727911850390235315496574818813,696967412583883564673603673563082477541886,36749301304219057396223]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 227053901683358747547026189833613461192198327789793865544786553521454364222464959367805612463098227911029190843691624799525423179158869472064589004382204986018338536681015984702492979217704601853795965185844501611222055170872193455088528173748290370366167346169057577996726924679306768567151478460416348032125919905623242763573760900331097521313159839849152460566025602265356810516404031832171573121175443888974168813622825497139959193448255894893435071491355430408546336908597195527245211786517196195329956612144181968343032776284998119114748014358657081425792926104063110245176208512449404583298546575154961238269235993088077097064557542799298779526501104502843211706053195969790235449566889648596841689332853410635947152062383323368899523785018252772732774294513683709534722343960394123085182380701396788080913206744117533806347163921800444772414438561560653048001363004761436596847132115939504031666250982757251920365840592382988953431798230461652070658358670337175220401156615824745586728780635905991109448277657878655838330569267299108937728900456507028434106678315778565814309784819200395130414877959639212161786816460889587233846564138417940551567037234749625265732563931690033996457880765206394767505030573488681711787118805560145504306993668658006063093589216206818051130762239464739099388362894578075061514222137552739108082960050804616003479933687110932831468518643633557308607975954546975500339841970836690112059639462576886648544155235987808333273887988025605589687111880138004167680014912153952186749109716492867687498634423334910421961888491882452635880553261911298440743861580213788222498837941188659967243716809713300746313313850201091089921176586737174896011048756721226981197640261400653793981963233719143859534916546639456545613093023820566749083378534554581342829393572442478696714408349982558574476855307683072052297474490998510254332323485810649179933690371423453119525284071931921604642824479173460103973681471360510545752873165380984388600577390154893115457601347798133184155652670972507648748533916035568932871013979190556594114574429946939266517985057880209046840414753681036639394753897808394974240723671855569181997938505455670269723586803440627797008208390452791709358373687115133860685757240754360802565264776053996397255197933042416455638399822545958352700287282514778277756955158013260710153851885495692684363492955187701776099951461122314881851474118106000475908913276189527560206505546572003735820763474480375124208905458039732056605297889963772303561412979069940287154194189077773187334514894408411804411827757115513813891347380656129035822792361208789777837548584539180410990806395931782501695940112166097924047898062406610430199576680650952115940692827033074133261264777116583458080982959035082334759427631865450399528916511664928094669918726961676604595366477447525295916433631560719339126599957531339349267330234848715089330904179592652287629058522499399393157594446801814164941519979318233280493051890570898023142664998601487527463402328947433034088306708158047925230277323687204373284541578904973808223082897519411382769595437245849637545087171983079467530466985415229056432357364169646653339595390911092521609807393460519702219646231426756827452150304980810371270504814345523564125)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [26043574675326189664545827891845637,3451292827078862987520843672955726126211254913023862147917877964216844,85080734143402544896157597950016789006,3525793483219698919139366246928,2773165826211092256276739267089,36749301304219057396242,301050276248096335847004718,301050276284162521898293838,297422908529473087269968502,30992789678531565876379096182626955,37486918606071883733657,4107749086650342043,309521760167611957566511790,24015472387221949565587707439225521,36306507388855989279465,31436548886215157979889,297423793973223808626891511,2228552017807249618943146269432,6277847101230194831192507689573600740012817406181019785977,421299992195954339176719028146635802333226188785864743919222561530,421299992196062092769436160956989123608572694900337936513751096059,421299992196026174905197116686871349850123859528846872315574917884,421299992196044133837316638821930236729348277214592404414663006973,309522350517430324744297215,305885979562621032960137984,309522645665370691153435393,305885979580635435764914946,499298908349729660140624643,305890112173789270858406660,301054999191141112865397511,1257880076069948437562737531656,10385802025136883935279261779663625,10385831759876785952599403114961674,10304702158946406058651975116921611,10142413171556249846133802480868108,20203696703488673520364641367890701,1897362863067482330909131857071128162624052743015185474428778899551394536070880014,84416120105873029470470410794578516751,257528946796050270118877968,253908023169185266345754480522927446801,83086648671663730686843616574586755858,83086648671663730686843616574586231571,51428123599955156684303290659088236713611144751136675869268756,421299992196014202283784101930165425214443346507179353102531992344,85079029856433517054833878403169950489,9168609895973645505203130618911515,1897368297116732064518182750988584176459022540354271572113543136859716212749540125,28272909951365736040503474067026644440435399157502410329286633125433350947,309519988901836724865342245,37488107697127642143527,696981374102753636903678039636833735809836,301058835699517911549025069,309522645665335493895428910,51428270743460265068738373905185998168682428865415913693027165,127329866336246294567383926154253778225039456124420282100901682491313368640968908976888674,10385831787687245000189298854501221,309522350427358332196887400,51428123453277025217091041863916104917578229171762043578260392,276871759909884330202274729,24339961226686310358480019850042285,309521760131525973862292399,301049538378357577257622449,36159672096968040815540,15543196574248815254807608173126681903831378335975478420469211681687557431123249339318,301050276302181319259102139,231611678132848734509096430822543521731385703914995885071979060424227656342462,165507384894864844945265952432606911425,1257898212318335824243342089154,28272909926673324277908976167438566441260314051853551839876305685585370052,2080014525801965721247528984259043729513413,824296065455731882819483475592369395024471635387415558797073549822847331293336120850304328046309472934857,3783299521305122776650426031055,24339961177118580614634365438303184,33507798548936882687172607150037975,696982702600533162112558927979952510999513,309522350157131355680283610,28272909865788852138953385607468038677491368255382857943019672854413712351,127330170300702813563013790794625852660573096482326653333376430411982894836942675325000672,252572792570564106801779753887656188897,309522350535479910310222818,25475964284228668315058909844970467,824296065455731882819483475592369395024471632575200415570837369189092792172315764013055137812428114566117,309522349724715409822096359,309522350373271147880815593,28272977364398046504547249132592685961982661257287707804724638654351580138,3763492480381246631096749005803,297423793991242609478179820,51428270743460265068738373905186067504204961223242970616339437,207956492793932798521285614,270822702007711314342681583,2535609513880724191750686415856,379619974628471217819818993,388082455365773622042762226,213349856354515998466567698872810675193,85080734143383199721626390246577937403,3525789855851890149130914536445,29856974723799454148540266781776895]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 87864985939868587315675689285134537192117540387522648406960707944535274107878186935357573326932228535111775278893608332452328907788934913999333264548064757028730210973844710827334735224042970658871871710451775950723166518471572146505137441334436342111094718537131324910497064573715338612504171633187818539061499038213463638459480115716679960516681876011792471278199365466293080848105992181819076059314046036923430034162703486866428794419628846320833346517400547628153928943217033967396592754349465885704338276404727127570920384261417714840246524078998956186606523807960713761362385789132616815796383242627251365635137218250310529019371548083856171522378354549966352578759099142302445226423266312497176032291992444144525330696994266429810853434768730689093913314510669192723957200339782625695353336102009417632279339717669542688781419374218755823321746834148293774938420476943885614722469046950073115927552898246179576949688144434301652989119468040316929861345004981507132186065973642361819503486719139213183761628410724040257895965805700696277144957967684556996975853356849008468017444224605048875945503409227840854213686878340175088567340785998446813914002142018284889708153583499208852177499077570875253893907419249728046023990732091792925287770781251957627450468820477377842060003878668211691184798022006200524143991460175318394211144270083695405702917778013878063336792101791510009220229232073663783717204514720282604854240714670921182253270314534506878071815642788692363840750753434211413570481878302681713702443458075062180113780979099098084020808549013491971264206007928949889885410367983652093440085499069139660837767287406154667065559242338922684659334771375969171817928330835207933333537105165321387313590465588351338800005723923498418001289867387293533690926950059269467470643180095972166831752860815716723194926569172858376764946156194135600372227046681478890639609699286289606473411214869473380676653943997746743955235164217834408263391670910657964111791242453260855756663671970863166256199730921980512204402780898878156972242358743568327949722945973409454287272624896040713749340977883068719172788441092924572868541689828267655561545852813395917539254557128698795978534414744796869603988766447103402383112929004289147337904124542068139997187679349828624439655566315819561731900180286907267182053492581635584593721286103285602641398235162381715995387702288024508676934714002257981940294089348137598511554114551726545866434889228060272560716351914568519948930204092029022950108261557654199285915761278224232709667426588979384146370462159298687946504252685455722206067553252478367739217976426374015806145323709384368941763944165240578885498230785016525907709975946532187071794212922811670365974485330858490745126056727649834791330059426557023048215138762541049570805255991115222155711124918598856302384518462942663811145447256138086626883800592694409776782851209109437895359356139134131347776213810343562218966669434282633404860302835435613620245051524901370810914664835547579668963280710881081176515986753114053009152456584606394432399513233353775012148646857399801111482404764913582324240219563770328161956647571584152333980567096496747647069317778070665222653200231261326864134002606386056781010219495535001174058368859509056163338927808313684878999296389441367984660961986377285931650382589497086348860136546823588726)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [51428270743460265068738373905186067504204961223242970616339456,1742394604990721202857968245374876093258755,1897362869031197845745220137410392697966791949940723311739994138957799768106245127,28272909925034247570850508108769251788065000693780796734662544235313798159,15543196574248815254807608173126681916620989691500324616348005752888176666327295237138,28272909865788852138953385607468016899417207690592826566234305707908209687,3109856503562993133414639049763,28272909943136606315928015211398449995701116299703088906092385680594607239,28272990846016885765215819526095275586528757425663236826359292876949855382,37783417923224175549602,208698694095027766174269825507474250918,573442738585053874951916283346130335384308984699281683752018334125169958209706459342365708083024883817662,309522645737428285191494847,573444380959084261746394966648554700848570478052187007430924623452002019346108171959669216007190377438508,26043881735236867899202532417641775,51428123453277025217091041863834975276732193939105754645830974,1355848463355920025909220346250006740278592,85080734143383199721572292067951680833,15543218857894055296740575952273060157198449647950395710633041490512455286128237485379,379621450331966111025306952,1897366488086341905775530900734270992832677920605019403369275657658778961900248394,421299992196026174905197116686871349800592946196504169157110308171,3109858921119466405711731137868,212686865177167964631703080961911332315,51428123453277025217091041863510367591390938664942805888310751,25962722369331634563323470496046561,6277847101230105617320683821229290487442413231997167312378,3451282942601178239618333204036625815123458024472234021384715712634366,26043881732821378343980818417229311]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 939545592175955845247799938872593939749415319384508653850738432567135150576699348500073144087233801071512850460276367875486793010242358188820175908356540485951087960935315462075869253981341405625976183115100386720504995472049397495563437920107943964087143704615180324725236213697374243011294328788756830740755917612784363957743695296242786570026435169277014943047783843394273607821303591217479744720257404169526039204194541795401419965916075853397066352915331732551002464714639675235203405382852747991154860385347825361196470549518839406198538771322833856672053082589940473796194652700861878209415028122870918265280263710971261433252694742188088655857671747889761192444633462487687664444665484960796708075088247268848697268971291567376420559805780442064632182694192025869421133235043717870705694724474054897973987958882337850140836351723333848962533824447482054366552899267146348711804435342850242370380732189557611537936662331692458581399959557936609890600106327389512631917598224253404839631558416242219166685604407430752918394151588156940923531624879916276027337119247676259386727287267799773943042282768537426815950183202804836331760898325052031526192466729762062216146058275442435971150527823622710989358446287544787137658148424352306756117889369163087400042544307340588730204179472654234781515954603216368934476635897799270454930557517207220774842819519915248566152912555926285728375616056237094013686872166704031049195925831378429617924471081195966753159852398538178455899898381701788292116893359022962855400217901945071234191785186766024080810475769422639944688388618474957233265456449535922876959803829153897601940726239653007251887317526353633400952758669149425061314602666053799003164728213090780244173040481657773795102214310872245406133432235302499262907172580864357257565327931200829070798121275757606195337998730066977303044753260970017693556307871093017466660057068004271241104266028861571775614232767765979940682813852781628497964275390124765551017493482134085317778125305347460029968420167212249267071331440115384742420471430262308243682791133380827186269759293446162500387974528898854803463849608376807210643019503461832419698313898125182429457759225287805463904481872242099145530313556912889531444068383834388219642381121703984612459753691335219992170422147480443824933508974410016965574333973911323661584550098329113223048766705916376132030101834996962659292520757367442951414604344722526262842233696701549920042021299225873594328784111139281057837116457164308544298163868074696591069117180749071692399435549068603635002912703925085124268345376511249324341602035489662956078138520262239741677341228860179447078916567173197388910850209281364789874735834925362581272890431412067444685280716455691340851452389535320440736980339442464187671944591700160986483694826605200450591868081000365876799664652828457805754066084631812109448416005823242028877764167306085513148145588245641411513571468742257638)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [421299992196047126992669892511106717826354766829873956606046412301,6277847101230105617320683821229290487442485296192302652951,421299188236494724123313667885043392497216748740943561975806598680,421299187329245390578409814945877418086587265024533220477562560025,290170534095339431124180506,421299187329245390578409814945877418146037401129902224772913471004,3451282951640302824277175842856237563678362300087260441985540378893854,421299992195954339176719028146635802283695275453522040760757952031,421299992196062092769436160956989123559041781567995233355286486560,421299992196044133837316638821930236679817363882249701256198397473,5298050819282429965042646874414303304137837145646640390945274501144100,5405890605951032524221314934762381826832385723336802680869688942140965,35421856179289668886054,307085753671212168977489449,35422018535405177445930,3451282950033364780018185611926663545176682870876652945026693945663019,3451289536068939175489829920658299004620263406377984731634243411942956,28272977359450083300932583678075645861418034164560071211689196401338916397,1897362863067482330909131857071128162802344357099748768774637798902156800813047342,28272909944773874408442242631143205669325195526837467108081170063729925679,28272909951355892637727067165227765493801179155507311594987019372607086128,653316737379972075760739856517131660825819266905727748543317417521,165507384894864844945265943636241456690,35418919665189675900467,252572792570507286845427869371210309172,28272909925034247570850508108769251788064676066282357382682255449369386552,1355848463355920025909220346241205811977785,3169277630613869799247730155202,275668146175924032565714811,231612120127727280607673952686938620032375327796702092435170901635260344475516,2466273990020272877568820813693,696969406425897053925368457537443566362495,24339485793635942417332294083846017,25962752094399687247816815367069613,421300193063170959069320316286022154332709274660387600171447656366,231611677620542276722306134896377949539068937869568052621341709086908930465711,5284570845948854645145313366870793488801385036330357322503065387179952,5405890605951032524221314934762381826832752186231789898668031633301426,5500250419286059763502649487566950534190521810628232608789566445625267,5338490739283155924734647397044832750148698944092989173902944784129972,5405890605951032524221314934762381826832791805149340605105703809753013,5244130925948128685453312844240264042790968938614097170219082148257718,5298050819282429965042646874414303304138243227459178315181289368756151,231611677620542276722306134896377949560849668133018237773170218359818677264312,231611677620542276722306134896377949560857644637015879553601677920090287546297,15543196574248815254807608173126681908216418520305442426137082228111239671583464366011,231611677620542276722306134896377949539068937301601158968218044709877290672060,12282968542810259503416470819597980305917138388565414529995226112348546554046979067209673893781438,231611677620542276722306134896377949473728076712802049404476059022806055264191,1897362863067482330909131857071128163114778043693606288744534290963358394625597376,12282968542810259503416470819597980305917138346660143369001706975535940991603896616001791849701313,8544962683097330852626506736071859827403858076025272663712766085245781275664185484755432796463043,25962752079892577412447866098556869,421299791328659894321751430795499069042023576258823193459892199369,30830530399284500837718460707807178,29856974723800044138097054733082571,24015492190628864552934718363148236,421300193063170959069320316286022154332676624661138804221315653581,1897362863067482330909131857071128162802513159753376266674642915184356042449231822,24339961217017412576773608484184015,162184314865784846490311425783475118042,208713946784002256839533280177427554295,3451282949230386168435119811626760120749564863964059209266420923015160,3109834742898240070094595465210,20527898292507181855806442261192699,127330109592299933717593078719166851363711366119489314573757308108112209256192867099254783]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 260341146172304734128366811108948757124931514583077870779790996436093275398615076065789257242225751659039979356012985940447103833818874976826980031988163783411524404342979396659824392614183613014875634215878868207402488445599261638726483008128809527580133074329568795333322033653662563821478642374580636462046818481398134320387304561955677629591090548155606159692083353562118145922551250276585030767944022885399926464914154385686847635772659419259381423108596004050634594142312032952158433256036129441670567442738367481772373225630394917560387362588360810340360159293115296338280016416322665295536403968755871283981241823951333635078357545256894528445563305531144122732201819532346169914588574407607177211846408114713997521408806625599616733848950005318577557467760339338843243156974998691491457961820152106359034530586095847688973018582590407804799252622590789900402253645264740054780547036791243042422377032210664308002385892921643117733631922824996592134687366602423643873068940233580279500720457472277663580865622645783071207131684911013821835401285536311489104329756402188683030893277016988320713433114844369465999653004225591990503329719036045391393794761984605011395084664404668703736634232644036058745066986464044767717227019794642150200846860015818441092610735099615963348257941781233059103405970092885680515737171419384843294571419174233437864890606395043050155767987762356884707942895951997702707530461469314687701666037168220142583125456249452772283071902290684957381500625709828930926702750159109630678187679351727267630138169718601533905314642960631068045805199174743291100542415554193542377095087421710645130505671596931967712458962320687016360459822448179651029997022018891528763088100670539804868886319733391115316449826491275984625730953942448137025643406916873978660634770487007278194723371960116413793448152158016023105815249331093544764081043897448784975498722766218967295432168037583123116226144988812085222082549718859806438596949018096814249032729918089300834519860868102445026608841861075260814796834359086016400108304507691391328795845582432495454774442458081134687650476486333912112304553281649537294036250915393088037867971736642450305636399790491100313678272021840031306763988186385217186226392546884987921246585083194548726688073957868080348652512876029284818096810466852299680050979382393784009817699791615824371416446725014372034273664605818003297436876955307276588332067442697646910447146604137052989641565227275071234668360207116808875508129999759523804522494710865760638368260487462139514874837971474715149087429507929868867670514336403391094617077955611279887002578377364315475812986727806549367568571804817872382179563922486334839992358377988982064323548411403281662711765926814038655789397793219938276534568541795157275536146392732388919382371941925666230384610323125846889832541756609217743584846801635064723190643474447487888814623340248344580621046535512933935806373527241167946852819814744065656043488424202015732097655475271665574744617921596673898426767402927627551621038842484684918551974296451115524258984929944707452968142216020523633607758784260215063024094095245537408534291072159069601359980184839469771520111004070303108616)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [421299187819655937007791898411573001033064596534348092580757282825,1897366487865418634331703969373090589013781712856858299605717891955608956492357648,127329866336246294567383926154253778266943630802352101147208471152921291545651767749255185,301050276248127121098678293,309522350427393520863944726,3451291182378363313398063057361104600648103562404032124855852310241306,77103905656923706592079835640368341021,231611677620542276722306134896377949560840362644562296050509500563405609771039,4576211408288325665,4947571512609471647711975678283048105380960349966150872926942435516456,25962128096456822802563102191657001,51428123599943099117378458092022219437358778537377768228036652,1206052627856352009365487231464506125120730248563251659672954494860683002639718722870652837936,3783299521305050683868794789937,19797889998264751588655474400469042,3451282953046373613003792378567842467505016848858145326200544495444019,24339961177118580614623372737945652,15543241093599986824708530806962200052669973357439018106900729573912416926744490319932,85080734083975371739830841334800851005,28272963879487196122582304249160524379091069284788339085439233939782017088,3451282950234771509901000859170113888352523959812790314457622784548929,3451282950234771509901000859170113888352523959810724279121367314767938,3451282950234771509901000859170113888352523967067820971671294596915267,36749337333016076427340,37487819466751489384525,309522645737445873887748174,309522645737445874961621071,276871169560024179972153425,4090307440055771812398194139218,28272963882779209058512040742975931521873334881982465943873175961038266451,3486192698523052831414101712980,20203538195173783657722684865159253,253908023169185268706937721962045546582,165507384894864844945265943631678054487,85079273245348761317871070309357363288,1499385808448518005788143410595456580312147683927094564789170224430075337241493345990436233305,28272963879483981829547244098779686970349892133070879038123949977349955674,153552027870888401300791387,3451282942601178239618333204036623821281256350200168005680741907472480,1556484487813718956661145541927189799525410425690434698169524073168346600248162721392380289149,10304583255039596334212659381969265,3451282942601178239618333204036625815285826256957687392332546141626774,10142323978210678118726260724507032,83085918386032233683047832667863654809,3451282950033364780018185611926663545176682870889639560947576817885600,5174360963117194438887455758878790776087781796,1897362863067482330909131857071128163739149899284434725313903665803260799998730685,127330170300722717757927938140429173269997638396154148110861440050362056908773215209562560,28272909865788852138953385607468038677491855053020395066221180359569351164,231612340956591187449482140740774978311871013003495661812908032285688340980223]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3357357819551163863658354525541461635982996362918090216843331882082023776871939762149411848917033403466189964226133044689609916786272382627371945117539329731918676600061571351816866278899966828132389231126927600566956555830643288539273027213564974499155491162517326476583883423038099499727154180657150453897408611648963195407937298482304216554768076793023642049334226871547530436836990432672480991047231890076404233893686626105849591823771987378452532657143519794008871937810502011967663042900422840795149434957717536255221277883537775698038747375485850270493561947414366026970559570885016520231710987365761845536022065020983455422837585331589892909205570932858424723728772586526424351747537207284824451013382911495373269658964415494264605615280448211013721877875233306385040487081441053991846032146984366524086737612391325948445618724468701700435851715801119477156007231334224674399353750014367882242900811094726419895769792010505210276193345100520572504149948622366019704901226608581148934070246395360921948889198043977520360407963988187565452469757000443096663498486874358201793647673547222560884453373208741727291116205773251112296161604188093671998172803441918741650325402906926512068969867626321563578100708715767875269359655819488382407464940456022108668782944167678005646342472298222263782894690988282702410158084906086839239516835440156056367746700934862586070984109787741007138012031425473087234468397357127382211837538548939625850008046132802599393260410005088704669164622388678577806882619873228166569254792289401653095299435889257465833056917684821922653079432166744831114298779930749994302114930790856394685699426319231992670626331181127094209984137314219103546211076405500845579254865650115371177624649118399818072686571128095780433449470477044211805087084053789842230305878044446837121986676759121001437426788255766393008105981864857850832075136883078856149885861285682511977346181247743038110613086662189320598526481076630381874207531213702314806926420101467404422357395224296161805839574754899574513633784095792401258781304619913174479543086470208265816341332258721085541660704604363247686133416146811800413957367860054033430629962668386480026166940483474977231300564498127092202107995670124253863852522661498852640718343159329925277131118120019060674692573860201011944129453582539786628131891609549729230817016457812175053461563826172074464857707542740207703819448566917631801920154309567735146481194275345532642304443439572708962887178856413587816440802455502239028439012279608768563304592238751309547174878243980031970322871485210329742073249495861354576635994172488759613900875539423632785028228722651410552288947411887171289399514106982462636432359022573329054992281322210666920249854848342096575266181371630379873316780636401779294167267643898495022450840453787708041984055094445029342140914534396669791469184676362370407584467971114113490369751066632037698921919710875643805567578521898537544264568520550546615955426686735460593042563331311781394398623927769511449364331663601063171393268688709317121349311926529772)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1897362863067482330909131857071128163739149897290592711829489227755334231004946978,2080014540567569833150925644613477519565419,421299187329245390578409814945877174697687747127706039789485859439,13203641920893782702312004390577990345501221492,3783299521305122719464814518902,51428123453277025217091041863510397301964277834179927633863288,37192960009647294947965,421299188236494724123313667885043392497216760694541814730943931007,51428123617904954418592107574736342907824353727795925378966145,109625200910156179237421476558472503722410695107204,24339961197672090489566136931361417,2931576218994883743416842461835,421299187329245390578409814945877418086602981060188210656833741459,1043088257841014756192679630031180104191386728216798089800310108202750253801079377778693153430,421299992196023181749843862997694868654055548414076347437284631224,3169280050826692269940902634170,421299992195915426695535873540760611766616948600436972470976946887,28272909926677542588360858039295350772745868878015551325826131954486256332,51428123453277025217091041864078364194407442535153621588550349,29856974723799011426673701659517655,12750215706917958583940381817822569830986480002834221148169043950144544175468518097130675739337432,421299992196071090139069396180697305830669586628829757819074159323,421299187329245390578409814945876931308779746975015723697045250803,421299188530856596839076008765246725287344696765357067257282601717,15543226269498687289327823667336534119310827482864001622376165962734195279363763905271,421299992195993250196311326105930057188681513772637360308782146317,3451289536069748345108759363011915163356729810209224781772726966985492,421300394028676834548070618386585547489784603311157274258307326858,3451282950235041280007872698344073541649750693042498704054466400002955,3451289536070214322528770841453245505666500655216211387968258678498189,421299992195915426695535873540760611687382741457074561730753602463,3451282953047280862337337237813839408604835055903518281581926603334561,3644650234838872560057064104869,42969679798861466390808258511383065642446992632509870208256884427500213429241028976928203841477686165603020796140877016624699434191739067996398894632714219473675212,421299188261089490795652101334628220613370625107400141241417245646,36749301304219056874447,3451282942601178239618333204036623821281276171754990064957985400333282,7009756066531114271365488139518770060469327076887748458562922900171313319273507207154623807683591583374287846,421299188334685194986829220138672381225955509471661438218389464040,3451282950837741126319244093149911534757873367567897355271919480644585,3451291181573496496695872031015093488455853267726523554367541364433900,10013482317144292540871760256792831184554210365684670294322120361760149366946988609025262135878645,51428270743460265068738373905185998168682428865415913693029366,6277847114749174179484153805450251585511525931444419732473,4817527259872215459177427962882503084426273790,5709682299703567664075648844406100538466542591]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1156989569483007052276468771462429592852436606691011844344645490603967851460326821569913109273579377547319054525962696700488891308962828664920144171980473360341491827211808500533119237502994185901170633696908247667717565047886375815653200122599194669121887242386486054807243023865167502714305256721663542948346675962778572748042209046058120307786783549043373190152580053321140618144421009001878182426838327976653064972051388933217796122687282041749135079701274781838770514764887413865706313559286836996606600569860492536594590649528997173315467798327338808741208001691063761354031546947318134132255524155674519164968319410381117401522220314655289507759100604344543794446721537232674190585416602436723565330114467129894621146422764658992739014187758934619069551633821968266329833371637293714938386198511499502323670657262233748083971158001337540417756087552631119411371006449930499158997033141327094762475563214335331205133788259271696501229788535119250351707644664987869065907619269710577884306565650227936704574470618972811525315880664595302697899116528446624348217399121610488479040920801933828272882300389250685243982902832417123473042620792409487247086572311552823313163994623244384006405676083375822591054989703736444912083392402416006235675355107921862890743519126215687651096960505653282330903739835209889107481783926302500005829650982515549957036215236538140204578396596834482380978493680896257702053483143273478844096274471277925325906084481507544370070909164126821003440722447620432748620187787651572515413698826527893169557306613133477935666385335116857414011858316585003847094069105609951106065923834694264281801380075532277510603076752710614710010307815751999733115961860298210598977626797372741551740140458178537800119876706675481834516777259393443834488691954554855210599193715621589578854341189074261029493238056548194929613063155338371362233646622224681574821848325367400933448496837083628393923516455784917463678601132682386103632482265397874426287366974620264654008498673244844255301391523522457827764566188344709093629780673087103791339457754101363168045580661487590252934848394698571272614791174343207116242035385457468762264085477954102723714499057514622614063257972823138024685567507395160652329894782357805358633211907465083722147860544796189985475724461645814325845564784947933861914350124799965980041543036194356126750591361365513448451946625291910767230059084270334035833023033509943511494671457903050494420887298681717828329489409553359274834201880628643629496691669117272445223534507523751782297157326902671135865307995303412782192771316006342775076067601312214550427577969154499178686353048087026067985895174180705785297576442998790938844381149059907800181313635148470099165720094995433464302956939600156200269516590122784768113421374150507153582283594880447878683480695068686394387095414973858536750750215337048715575776319166363412291953095986615756539817367114376848329077625756602686564558399831338186677177256627325148623704200188160751832248627182322390)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [51428123453277025217091041863510367591398022322760101704016956,3451282942601178239618333204036627809371208858040306287626932299539518,304684727138066730312475716,275668145761621463546242118,3451282953449015436259808815878004035352656153650479164862595889144915,421299188261113437499979768178942987989354681404677203696133907545,1897362868368077448429230912588391553429803691562591567969423422379940774803317877,15543241093599986743828690002041258539173790325399079915407995045189202592037241922723,51428123453277025217091041863510347779514606820399890803500207,24015403015424706445376279420249326,231611678119362180563436174613619448081009538785601988719780904118983865967857,10013482317144292540871760256792831184151225284370817290412868107027531426144144901061601326376241,51428123596949943764124768915541072899949780381066241647093168,421300193063170959069320316286022154332676624661138804222121518517,3451291181573496496695872031015093488455853268928365716164874991871436,3451282946819488691500205016230351286411485586958125535383327922759117,51428123453277025217091041863510347779521542904264596942792142,231612230528682553913902370391974467533020867633170968089829494147613673694715,92815345532011744882763347868055957717585252099583]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2705336199105310097920671438468275254827556370364404143642900573332202317415307958355597683607841817089972889641517383683628957019705360026260357748726068836699784034924806090367148870771124429308933984785647693977717998446778109662015473713619624896489512024594854933249953169700010858205907106260439372846598470529333838629740263208772425695928206585453626738870903346999553494625131294609117667163489533923754912076413810225998504187290574409354851460338415557268621115574008691693550234566346039953984898817927550844550406411784647307963130003376917409530871382856401429735604934816214149395735216507554849592446161174294278337566899868291747068326314641101415779808313036203174725219839681508110251725931176111622942641671406847508353245789836223322297875574542665878588224809380412882941541362829839320318679095201362038599657033632244378922816975801921825145867888661127194624307872328492399049850361005399512664974709731747121085907835529396160059727947802502161832611905976003844269258669728947019367856294556825833523638886402959876373825788708859770415573347559398128048953914810410430322021725460765680074300283415663118579840941872366675464670589967148806612704349363761452834472674476214836047690268761994891624502962855985853864236903057880098504026816873441450493044818708676249540798868783517869383332471298798765685823733155354230107725671728968352126071717954533427442961618630564842418642640189369422218415876193053737477433775442438361066359550017540641287278713792765488579833151900451475359485406185458294202698633659488537115774372303434981839618420233288753832483368727687074032741857466886113038524502279520049885859290423142740169890954086570366204083022417281376085035115298198172279394863497099701066193747730456712718133743507942062984022831167512536563451309260847526974326631527415965890653556321442917269745086739704674308700175988429603243915469712955888441253478310066472440687569636581699167302151237824231934244530653093393285446721166601145898013069451980482179150318378401343121828194322561258347961520589912798177743658855712722606689313055750561555483320444865781340569549407527103386413494411880258119632682540677603167024230559119513281915702447363152114720250753088556968191353715879759488777548960750251406435864129804869902643074689479108511969713302040294665812577562749585150401745806226291354174001009496074073371291449436597515468118661455634997909529709615044749013775050266456837126189191982241642994329942856168484225452579405529094343564622738309160505660617705737791090916072169102512038603648397112885797677321170042061185253677226006668370069836486404789480186130437526010461593526095607237255990796535826302779577775815358474955208905492078477388446531949631401940991528792498856312736350731041315975336071919035827226601473230206749906456994818570601241722075594382909548953184549135307737155118199821017198144473072795844)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3763492480381408793662777599514,421299187844175865661646120145306553517027049188017330623392032285,15543196606817990704288024241443070253895806261566435676099844583167981265501436225057,1393966072005861603024132571674604741928483,421299188211974795469459446151310407999993696421215693641411241510,421299188236494724123313667885043960434398643359115519596348876330,190000547828823114826799992911033911074879202354789391866396981586723565896999417846638200,10013482317144292540871760256792831184151225293350283350173935636470971038352987773827650870421116,421299187329245390578409814945876850179108691371204432920323237540,281713662087026933195384486,421299188334691173259098305344441302561887346919942437887525824167,421299992195915426695535873540760611687334384424289976564571219624,51428123552052613465319431268323874838905566017235993926870697,37487819466748268160682,3451292827078961067235459089842661060420992530387121280125903926765227,3451282953449015373402084806699329931690026658026101355978176521873068,16677027686300771460781,288967659726609860668204725,421299188653333511238835437358513783802867855403781671805642909369,51428270743460265068738373905185998168682428865415913693030074,51428221703602957360294906438081129356364060598668210029766331,297422760919493896913397437,6277847101230105617320683821229290487442413231997973735104,15543241093599986797748583336342460305007045046873171817180936747345088439258942056136,573444380959084261746394914770080219742215886290734638162898291332506456463364495287731678328314202990287,421299188211974795469459446151309839983543749901928549294582048478,10385851542738455350479259406706413,51428221703615014927219739005147146632622477344483294403929839,421300393930525267031352987420688510505093964956755593456195512054,8544962683097330852626506736071859827403858076026003280786863334784845386816856043297525342381861,824308095568573995529633580709211141221826114239524270444192310167045787722014196934676899484862199179048,3451282949229895757888690429543294424517264284457797651915318219810611,3109858921414632362676747085622,3451282949229895757888690429543294424516670065984942957764834287888267,28272950399510044867811059368286065508402912349980363869590725181861832588,1279385923186941160130664536345950317646826804657848871258655705415651514138755855474244954111]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2536537813787364399197229313027830855009718326675514873340809806910770079299546022108300687388428654868946227689226211516602682075326019677019654271124711482479500545316860574422414344229930836019020722073493867984553571686295522231292522655391532564120568334193928838587358307774196640999233972521680900157564276180414251627504991791841559438685796139977881061865956830310316542306628720390626273899047114711246947119777415760496489760838500736621557384898076317197415863169380723517332502798976243524944081626062014370629585081528431030005707490586197371604808317991197399892348018890125089968600104409919638413478059920012310457558737478480647425976675695641395204263571330886088757997810880131126031033519527487339354284340092990314203488893565190241694930045420548043995366825020423776007515052983126764368695685526097689439771303076986917049234683764682208518948813701443971789336698359042143792297244015015576614354163909098458857794945199451499936773783199125606705712493479185956446911717815289250602439430273999729469294316270058515127253470617165760083409375492449798024265826069632568873956769009197843967232558049500726873946015123259584665107937901560423771495470753753726220785234411254382542843568387511534042093807697915048542005760394021093421877083993570561862287347606819301402956456162880218355090426373727892526750808241858038779134975708273533493559124262727846498210840668345327019553879282236780481943175011304067625762402130266183717781636739275525551998902764431621790565121148735905942350437151802548940360898276361829786597286419042996713860316941603561280939315066633379080934603211589269444637841903663069679330365329863778963251444937169831918048030383805876215947106959847092494672418888171668194176259675736374751393051568664322448568440725848175669001370747068929788687304388638425299156163219654596472570814900256590124844949850646460489098093246746021957568816473308373109266916999160868062735173739553256334890027630425664889285924211420643117307115812962072652739561753310969571228976144406520774451552152915828063604843926442365434704553843197595986183250568797668488477026386336352083162185897113970763178515355304306062005462282990675420468115809293882614082849414133872712030605646069377677752757617886277560888819582583293552725958301719746935228738316806165451526100040965350965943370408587496279574346997400876879652518356136562609452669576752590830786697475393475363481891522288020749450998468967569731194443992354534264406031367283910103351434406961884004501190636647847085289455342347605129991629035995883941490020067962707574950411047154915526445757543451324417579797698271949897941369851131422826877583962092158140689382956376640378398943228637966520588501072880059199538328450431339143648093677373541447419463221382021385558471371869914079433945523640896197606748936864722630431143299145196146602634179203895777884602912261792267325297597502505337606135598193301531655979273594491763427280782312116155255231922949032156035516145656476367928940900566454351430456)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [6277847101230105617320683821229290487442413232000121219530]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 459 s12 10240 (Replay.Compact.unpack 459 10240 35678189062348177202941460329636553237298282900420933694905556347996942876587434330325273024994123550219086848765162536593067191406766014174368463600127717513972816393460230994770296227946547920972246841233173908396879441567932819125620122279674848982392212316618341401017885234204686444217268072807602320147033333199482993244891680211229524394234089185198347191442708033905575034832034295161702119976020651281605051193170290187934103586756667937065148673515401093409632347227226958815792084247422799582433717362377337150784807909457292798703600709790424719451742748616552130020874549846612647927909430649136296545791462192932885714731914342581369184551615767076468237346549190468309183539948834924130291977739556589012554341887973408531504665736728618529630816487481262541811234468681749645617296805673739289847714745120369386709490387930689196553525731452446025381638482547120874313559907878567566140707430475166558759823380013891488315695240206156374144696065929564372740534828403350600813945788392239636861397829983308871272929094763048317577177202562278368630054904189874222701994192490136646077025464062828138372565715184212044246477539828905542235243380734806358827408493035379155148746149975461026441102894001422454720181552562015568672025896992634593949861748890381822602685743054199140336437596684664252950360830323048442446188283541668448511276959699979472148396639443964509004470619335557690299062283288159515217318085312299412162933782604560398247928993352962324435669948265689237408959074448828206265447515509697498038755727575278834509022440543854486882534551906049826719069952654022044088496480196039906315501618380157151389611416849766359006140869830743836111713064974778802737226314069026047137034344943721713831586793426507736609246885582331802073120819771916681841714734783937628617685402373625688004988408756521725088753554433123158558214053386501135147430163873372205231449036553404806607084786504259153681363567173076757542986830423491802001817904941470072060060303421820023532055525966843934150586599285642764571869963266824145901608807515110448342941227966481251695524243609776245600883017821200436103224495252927426123411660452118129552637090807965294640860830798272407922063711100570830243669539562149311427648283640762231306095814363268162609677225345398344017575249946968637245098988160653175615967109587572622600174735733692662076597613568371058532502135802279765646332503919997168922447181934669011809686669562164186804437104641392537844082208912411810318244380925058380015639313126074852351180)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116696714934482728207100458967267813081845210287926927172207920659427707846656 := by
  have h := step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))) 10698
  rw [show get s13 10698 = 116696714934482728207100458967267813081845210287926927172207920659427707846656 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have bit12 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h12.mpr trivial)
  have bit13 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h13.mp (eq.mp u))
  have choices : ∀ i : Nat, (116696714934482728207100458967267813081845210287926927172207920659427707846656 : Nat).testBit i → i=41 ∨ i=52 ∨ i=56 ∨ i=59 ∨ i=65 ∨ i=157 ∨ i=168 ∨ i=181 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=249 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116696714934482728207100458967267813081845210287926927172207920659427707846656 : Nat) < 2^k := lt_of_lt_of_le (show (116696714934482728207100458967267813081845210287926927172207920659427707846656 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116696714934482728207100458967267813081845210287926927172207920659427707846656 : Nat).testBit i.val → i.val=41 ∨ i.val=52 ∨ i.val=56 ∨ i.val=59 ∨ i.val=65 ∨ i.val=157 ∨ i.val=168 ∨ i.val=181 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=249 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
