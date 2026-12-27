import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059)))) (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))))) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 37934560485379)) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (.fork (leaf 81922811273347) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 7231862348606289805445))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 13745036271621) (leaf 40133852209157)) (.fork (leaf 40133852274697) (leaf 79791760605864921497911300)))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 92919001325701))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 7379382255801213173892)))))) (.fork (.fork (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (.fork (leaf 24740957921293) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 24740957888517) (leaf 42334217805837)) (.fork (leaf 95117487743109) (leaf 112709673787525))) (.fork (.fork (leaf 112711552868493) (leaf 6346382602072256233604)) (.fork (leaf 7527046286980976582794) (.fork (leaf 7527046286980775231620) (leaf 1171471)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 81605370723237347941498886)) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759))) (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (leaf 1187857)))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 12645793161219) (leaf 14844950634499))) (.fork (.fork (leaf 82814444134824463330082835) (leaf 83023128322179)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008611373187))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (.fork (leaf 15944596496403) (leaf 46730922074131)) (.fork (leaf 46731190509587) (.fork (leaf 15944596496389) (leaf 46731190542357)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46731190509573) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 117110136283283))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117110136283269)))) (.fork (.fork (.fork (leaf 7822122132367603810436) (leaf 1237015)) (.fork (leaf 17044108140563) (leaf 30238247673875))) (.fork (.fork (leaf 30238650343447) (leaf 47832447000599)) (.fork (leaf 30238650327059) (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)))))) (.fork (.fork (.fork (.fork (leaf 87421443301523) (leaf 118207768879251)) (.fork (leaf 118208171548823) (leaf 7896026202252887867526))) (.fork (.fork (leaf 7896026205551422750854) (leaf 1253401)) (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 48930482233367))))) (.fork (.fork (.fork (leaf 48929945346057) (leaf 48932092846103)) (.fork (leaf 48932092846101) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 84122774184073) (.fork (leaf 119307280507029) (leaf 101715631349911)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 101715094462601)) (.fork (leaf 88520954912905) (leaf 119307280490633))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))) (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 17044376608787))) (.fork (.fork (leaf 32437673631771) (leaf 32437539397651)) (.fork (leaf 50031738724379) (.fork (leaf 32437673615379) (leaf 50031738740763)))))) (.fork (.fork (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (leaf 6862900449933387776138))) (.fork (.fork (leaf 8043492070650799079562) (leaf 8043618172539944263818)) (.fork (leaf 8043618171440365453450) (leaf 51129505521691)))) (.fork (.fork (.fork (leaf 51129237069845) (leaf 51129505521677)) (.fork (leaf 51129237020685) (leaf 51131384569877))) (.fork (.fork (leaf 51131384569869) (leaf 85835946946058649289785356)) (.fork (leaf 85837127537679366701088780) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 52228882915351) (leaf 86440483642843358226989070))) (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (leaf 105014166282395)))) (.fork (.fork (.fork (leaf 105014166282383) (leaf 122608365609119)) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (.fork (leaf 105014031999119) (leaf 122608365592727)) (.fork (leaf 7010483411371519295630) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)))))) (.fork (.fork (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (leaf 1318945))) (.fork (.fork (leaf 18144022470681) (leaf 18144022470673)) (.fork (leaf 53328528793629) (.fork (leaf 18144022437905) (leaf 53328528793625))))) (.fork (.fork (.fork (leaf 53328528793617) (leaf 18143888220177)) (.fork (leaf 53328528777241) (leaf 53328528777233))) (.fork (.fork (leaf 53328528744465) (leaf 88521357598865)) (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 123705863905425)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7084274890716363292816) (leaf 8265006124671624773784)) (.fork (leaf 8265006124671624773776) (leaf 8265006124671490523280))) (.fork (.fork (leaf 1335331) (leaf 21442960056323)) (.fork (leaf 23641983311875) (leaf 23642117529603)))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 87650737709102135901454371)) (.fork (leaf 91820295217283) (leaf 94019318472835))) (.fork (.fork (leaf 94019452690563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 8338730055520019054755) (leaf 1351717)))))) (.fork (.fork (.fork (.fork (leaf 55528357404707) (leaf 55528357404677)) (.fork (leaf 88253503491431971867082756) (leaf 88255274414891845003001860))) (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 99517413499043) (.fork (leaf 125906229436579) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (.fork (leaf 125906229436549) (leaf 8412490009117514285188)) (.fork (leaf 1368103) (.fork (leaf 30239724199971) (leaf 56628540137507)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 88859811084653856798556166)) (.fork (leaf 96218610196643) (leaf 127004935774371))) (.fork (.fork (leaf 127005338443943) (leaf 127005338427555)) (.fork (leaf 8486322024707295297670) (leaf 92919941079177)))) (.fork (.fork (.fork (leaf 101716705222821) (leaf 97318121808009)) (.fork (leaf 128105521160357) (leaf 128104447385737))) (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)))))) (.fork (.fork (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 25841543503907) (leaf 32438747504683))) (.fork (.fork (leaf 32438613270563) (leaf 58827831877675)) (.fork (leaf 32438747488291) (.fork (leaf 58827831894059) (leaf 96218878664867))))) (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 102815948431523) (leaf 102816082649251))) (.fork (.fork (leaf 129204361715875) (leaf 129205167055019)) (.fork (leaf 6862972516324592599178) (.fork (leaf 8633859947400709554314) (leaf 8633913991695816810634)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (leaf 26941055131685))) (.fork (.fork (leaf 26941055131661) (leaf 59926672416811)) (.fork (leaf 24741897609229) (leaf 59926403964941)))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 130303739125925) (.fork (leaf 6936768500368374268044) (leaf 8707709974640019669132)))))) (.fork (.fork (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 61026184060967) (leaf 61026049810471))) (.fork (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)))) (.fork (.fork (.fork (leaf 105015240155307) (leaf 105015240155303)) (.fork (leaf 97318524477583) (leaf 131403519221927))) (.fork (.fork (leaf 105015240155279) (leaf 131403384971431)) (.fork (leaf 105015105904783) (.fork (leaf 131404458746027) (leaf 105015105872015)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131404458746023) (leaf 131403384938639)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))) (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)))) (.fork (.fork (.fork (leaf 1450033) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 62125695688721))) (.fork (.fork (leaf 62125695672337) (leaf 91882494649641645491159056)) (.fork (leaf 97318524526761) (.fork (leaf 97318524526737) (leaf 97318524493969)))))) (.fork (.fork (.fork (.fork (leaf 132503030849705) (leaf 132503030849681)) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 132503030800529) (leaf 8855301943827497320592)) (.fork (leaf 1466419) (.fork (leaf 63225610018867) (leaf 63225878470707))))) (.fork (.fork (.fork (leaf 63225610002467) (leaf 63225610002451)) (.fork (leaf 63225878437923) (leaf 63225878437907))) (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (.fork (leaf 133603213598883) (leaf 1482805)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103915996995749) (leaf 103915996995733)) (.fork (leaf 103916265447573) (leaf 101716973625493))) (.fork (.fork (leaf 103915996881045) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)))) (.fork (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 31339772698647) (leaf 65424767508519))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))))) (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 1515577)) (.fork (leaf 66524279136281) (leaf 101716973658265))) (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 136901614182553) (.fork (leaf 9150449853405433495704) (leaf 1531963))))) (.fork (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218))) (.fork (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)) (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 1548349))) (.fork (.fork (leaf 33539064438813) (leaf 68723570860061)) (.fork (leaf 103916399665325) (leaf 139100906021045)))) (.fork (.fork (.fork (leaf 139100906021037) (leaf 139100905971885)) (.fork (leaf 1564735) (leaf 34638576148527))) (.fork (.fork (leaf 34638576148511) (leaf 69823216705591)) (.fork (leaf 34638576082975) (.fork (leaf 69823216705583) (leaf 69823216705567)))))) (.fork (.fork (.fork (.fork (leaf 34638307647519) (leaf 69823216672815)) (.fork (leaf 69823216672799) (leaf 69823216607263))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (.fork (leaf 140200551768223) (leaf 7084410014100092207262))))) (.fork (.fork (.fork (leaf 9371810785588751548590) (leaf 9371810785588751548574)) (.fork (leaf 9371810785588483047582) (leaf 1613893))) (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 55530236715013) (leaf 55531042086981)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (leaf 125907840344261))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (leaf 125908377247941)))) (.fork (.fork (.fork (leaf 125908377182341) (leaf 8412670172896167502018)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 8412670172895966150788) (leaf 70)) (.fork (leaf 198) (.fork (leaf 6912811079) (leaf 6912925767)))))) (.fork (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 13490512007))) (.fork (.fork (leaf 15503909063) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 57729259987013)))) (.fork (.fork (.fork (leaf 40136939708425) (leaf 57729796874311)) (.fork (leaf 44535120453641) (leaf 57730333745223))) (.fork (.fork (leaf 57729259986953) (leaf 99135754527527676485861384)) (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (leaf 114912455614601))) (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 8560262142083443753096)))) (.fork (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 7181279307) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (.fork (leaf 15772377291) (leaf 14698504331)))))) (.fork (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 51132727140427))) (.fork (.fork (leaf 51132458688581) (leaf 42336231399437)) (.fork (leaf 59929625469003) (.fork (leaf 100344827939109294114897932) (leaf 114912724082885))))) (.fork (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 114912724082829) (leaf 121509793849541))) (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 130305886871693)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 1712209) (leaf 62127843418185)) (.fork (leaf 62128917192781) (leaf 53331750395921)))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 53331750363153) (leaf 62128917192721))) (.fork (.fork (leaf 101553310987325458780586000) (leaf 132505178579145)) (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089)))))) (.fork (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)) (.fork (leaf 8855378520966094717072) (.fork (leaf 1728595) (leaf 63227757764691))))) (.fork (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 102157552558725185994768402) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (.fork (leaf 133605092909203) (leaf 133605361344659)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 51133264076883) (leaf 48933972369429))) (.fork (.fork (leaf 51132995624981) (leaf 51133264076821)) (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 119311307530389)) (.fork (leaf 121510330785989) (.fork (leaf 121510330671253) (leaf 9003002018649834406084)))))) (.fork (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 48934106488855) (.fork (leaf 52232641470535) (leaf 52232641372183))))) (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)) (.fork (leaf 122610110881991) (leaf 135804250415303))) (.fork (.fork (leaf 119311441649815) (leaf 122609976631495)) (.fork (leaf 118211661586583) (.fork (leaf 122609976533143) (leaf 135804116066455)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526426882133) (leaf 53332287348761))) (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737)))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 123709622509781)) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136904298930391)))))) (.fork (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (leaf 123709622493337))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088))) (.fork (.fork (leaf 9150562459341049888920) (leaf 9150593986187708924056)) (.fork (leaf 1794139) (.fork (leaf 52233044189259) (leaf 51133398278219)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52232909905995) (leaf 52232909840411)) (.fork (leaf 104576584825608357357961242) (leaf 122610379350219))) (.fork (.fork (leaf 121510733439179) (leaf 121510733373595)) (.fork (leaf 122610245066955) (leaf 122610245001371)))) (.fork (.fork (.fork (leaf 120410684874907) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 53332555816989))) (.fork (.fork (leaf 51133398294557) (leaf 53332555767837)) (.fork (leaf 53332555702301) (.fork (leaf 51132995575837) (leaf 105181121531399715726983244)))))) (.fork (.fork (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 139103053766869) (leaf 123709890928845))) (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 139103053717709) (.fork (leaf 8265136760400524181660) (leaf 1826911))))) (.fork (.fork (.fork (leaf 53332690034775) (leaf 69825498701915)) (.fork (leaf 53332690034719) (leaf 69825498701911))) (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 140202699612375)) (.fork (leaf 122610245099679) (leaf 140202699612319)))) (.fork (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 1843297))) (.fork (.fork (leaf 53332690051161) (leaf 70925010329693)) (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471083827036192)))))) (.fork (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025212121)) (.fork (leaf 123710025179345) (leaf 123710025179297))) (.fork (.fork (leaf 9445746397716005191888) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072))))) (.fork (.fork (.fork (leaf 1859683) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (.fork (leaf 133606435250403) (leaf 133606435217571)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (.fork (leaf 59930162520101) (leaf 59930430971941)) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)))) (.fork (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596)) (.fork (leaf 107598678076773038304034852) (leaf 130307497681093))) (.fork (.fork (leaf 130307497681061) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)))))) (.fork (.fork (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (leaf 57731273252903))) (.fork (.fork (leaf 61029808365639) (leaf 56631493189671)) (.fork (leaf 61029808136231) (.fork (leaf 65427854647335) (leaf 128108608643271))))) (.fork (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 62129454243941)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66527500755045) (leaf 66528037642343)) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 108807456308923179341512744) (leaf 132506789404901)))) (.fork (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273)))))) (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 9150634525732254580904))) (.fork (.fork (leaf 1925227) (leaf 61030076801099)) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)))) (.fork (.fork (.fork (leaf 131407546245323) (leaf 130307900334283)) (.fork (leaf 138004616011979) (leaf 130307900137643))) (.fork (.fork (leaf 131407411962059) (leaf 131407411765419)) (.fork (leaf 129207851638955) (.fork (leaf 9224444023324234498218) (leaf 1941613)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722712165) (leaf 62129722712109)) (.fork (leaf 59930565189677) (leaf 62129722662989))) (.fork (.fork (leaf 62129722662957) (leaf 62129722466349)) (.fork (leaf 59930162339885) (leaf 132507057873125)))) (.fork (.fork (.fork (leaf 139104396091627) (leaf 139104127639781)) (.fork (leaf 139104127639725) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 139104127590605)))))) (.fork (.fork (.fork (.fork (leaf 139104127590573) (leaf 139104127393965)) (.fork (leaf 8855504637150434525356) (leaf 1957999))) (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (.fork (leaf 69826572574767) (leaf 69826438324271))))) (.fork (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 110621361578709332299202606) (leaf 110621361574202983892762670))) (.fork (.fork (leaf 132507192090855) (leaf 140203907735787)) (.fork (leaf 132507192090799) (.fork (leaf 140203907735783) (leaf 132507192058031)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 140203773485287)) (.fork (leaf 140203773485231) (leaf 140203773452463))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710)) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (.fork (leaf 62129856946225) (leaf 70926084202601)) (.fork (leaf 62129856913457) (leaf 62129856716849))) (.fork (.fork (leaf 70926084186217) (leaf 70926084186193)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104)) (.fork (leaf 132507192107217) (leaf 132507192107185))) (.fork (.fork (leaf 132507192074449) (leaf 132507192074417)) (.fork (leaf 132507191877809) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))))) (.fork (.fork (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435)))) (.fork (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16846348531)) (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243)))))) (.fork (.fork (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (.fork (leaf 66528306159717) (leaf 66528306159701))))) (.fork (.fork (.fork (leaf 64329148571733) (leaf 2023543)) (.fork (leaf 69827109511283) (leaf 66528440377447))) (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 69826975260775) (.fork (leaf 69826975260759) (leaf 69826975260727)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 65428660215863) (leaf 65428660084791)) (.fork (leaf 140204444672243) (leaf 136905775538407))) (.fork (.fork (leaf 136905775538391) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 9372063017957162926262)))) (.fork (.fork (.fork (leaf 2039929) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 9445854497302812360920)))))) (.fork (.fork (.fork (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)) (.fork (leaf 9445854496202495295672) (leaf 68727732068411))) (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 67627683504187)))) (.fork (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 138005018534075)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 139105067180221)) (.fork (leaf 139105067049149) (leaf 139104127525053))) (.fork (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (leaf 9335178535360133824700)))) (.fork (.fork (.fork (leaf 9445872510601273245884) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 115457101795695841518534718) (leaf 140204310388927)))))) (.fork (.fork (.fork (.fork (leaf 140204310257855) (leaf 140203773386943)) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))) (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (.fork (leaf 70927023808625) (leaf 70927023808609))))) (.fork (.fork (.fork (leaf 70927023743073) (leaf 70926621089889)) (.fork (leaf 3162371) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3260675)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3490053)))) (.fork (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3178761))) (.fork (.fork (leaf 3326217) (leaf 3162383)) (.fork (leaf 3211535) (.fork (leaf 3244303) (leaf 3326223)))))) (.fork (.fork (.fork (.fork (leaf 3375377) (leaf 3457297)) (.fork (leaf 3522833) (leaf 3358995))) (.fork (.fork (leaf 3490067) (leaf 3227927)) (.fork (leaf 3277079) (.fork (leaf 3326231) (leaf 3375385))))) (.fork (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3490073) (leaf 3522841))) (.fork (.fork (leaf 3375389) (leaf 3391773)) (.fork (leaf 3440925) (.fork (leaf 3473693) (leaf 3490077)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522845) (leaf 3408159)) (.fork (leaf 3440927) (leaf 3490079))) (.fork (.fork (leaf 3522847) (leaf 3359011)) (.fork (leaf 3457315) (leaf 3195173)))) (.fork (.fork (.fork (leaf 3309861) (leaf 3211559)) (.fork (leaf 3260711) (leaf 3309863))) (.fork (.fork (leaf 3326247) (leaf 3375405)) (.fork (leaf 3391789) (.fork (leaf 3440941) (leaf 3457325)))))) (.fork (.fork (.fork (.fork (leaf 3506477) (leaf 3522861)) (.fork (leaf 3359023) (leaf 3408175))) (.fork (.fork (leaf 3457327) (leaf 3522863)) (.fork (leaf 3178801) (.fork (leaf 3211569) (leaf 3359031))))) (.fork (.fork (.fork (leaf 3408183) (leaf 3424567)) (.fork (leaf 3506487) (leaf 3522871))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (.fork (leaf 3473723) (leaf 3506491)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3547567) (leaf 3195205))) (.fork (.fork (leaf 3227973) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975)))) (.fork (.fork (.fork (leaf 3260743) (leaf 3293511)) (.fork (leaf 3342663) (leaf 3457353))) (.fork (.fork (leaf 3490121) (leaf 3195211)) (.fork (leaf 3244363) (.fork (leaf 3260747) (leaf 3342667)))))) (.fork (.fork (.fork (.fork (leaf 3375437) (leaf 3440973)) (.fork (leaf 3457357) (leaf 3244369))) (.fork (.fork (leaf 3195219) (leaf 3277139)) (.fork (leaf 3375445) (.fork (leaf 3391829) (leaf 3424597))))) (.fork (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3490135) (leaf 3539287))) (.fork (.fork (leaf 3539291) (leaf 3195229)) (.fork (leaf 3277149) (.fork (leaf 3211615) (leaf 3244383)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3277151) (leaf 3293535)) (.fork (leaf 3318163) (leaf 3342687))) (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3440993) (leaf 3473761)))) (.fork (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (leaf 3375461))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (.fork (leaf 3539301) (leaf 3309929)))))) (.fork (.fork (.fork (.fork (leaf 3457387) (leaf 3539307)) (.fork (leaf 3162479) (leaf 3211631))) (.fork (.fork (leaf 3244399) (leaf 3260783)) (.fork (leaf 3285391) (.fork (leaf 3342703) (leaf 3375473))))) (.fork (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3506545) (leaf 3539313)) (.fork (leaf 3391859) (.fork (leaf 3424627) (leaf 3539315)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633))) (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (leaf 3539321)))) (.fork (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3416479) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (.fork (leaf 3473791) (leaf 3506559)))))) (.fork (.fork (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (leaf 1138823))) (.fork (.fork (leaf 11275395112) (leaf 11678048302)) (.fork (leaf 12214919222) (.fork (leaf 12483354682) (leaf 12885426183))))) (.fork (.fork (.fork (leaf 12886007872) (leaf 14228185172)) (.fork (leaf 11275427880) (leaf 12483387450))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 14228217940) (.fork (leaf 83572547584016) (leaf 105562780467216)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123154966773776) (leaf 131951059927056)) (.fork (leaf 92369177608216) (leaf 105563317338136))) (.fork (.fork (leaf 123155503644696) (leaf 136349643374616)) (.fork (leaf 100066161770526) (leaf 102265185058846)))) (.fork (.fork (.fork (leaf 105563719991326) (leaf 131951999451166)) (.fork (leaf 139648580960286) (leaf 105564391079976))) (.fork (.fork (leaf 13892911144) (leaf 123156577386536)) (.fork (leaf 105564659515436) (.fork (leaf 100067235512366) (leaf 105564793733166)))))) (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 102266795671606)) (.fork (leaf 105565330604086) (leaf 131953610063926))) (.fork (.fork (leaf 136351656640566) (leaf 139650191573046)) (.fork (leaf 105565599039546) (.fork (leaf 12885549120) (leaf 13893107776))))) (.fork (.fork (.fork (leaf 116561118134336) (leaf 123158187999296)) (.fork (leaf 125357211287616) (leaf 131954281152576))) (.fork (.fork (leaf 136352327729216) (leaf 139650862661696)) (.fork (leaf 136354475212896) (.fork (leaf 136355548954736) (leaf 139654620758136)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 9] (by decide)),⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 7, 11] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)),⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 13] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 41] (by decide)),⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 0 [8, 14, 26] (by decide)),⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 9, 3] (by decide)),⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.upC 11 0 [10, 15, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [10, 3, 43] (by decide)),(m.upC 11 0 [10, 27, 43] (by decide))⟩,⟨(m.upC 11 0 [9, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 3] (by decide)),⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩,⟨(m.upC 11 1 [9, 15, 3] (by decide)),(m.upC 11 1 [9, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 28, 44] (by decide)),⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 15, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.upC 13 0 [15, 5, 45] (by decide))⟩,⟨(m.upC 13 0 [9, 5, 45] (by decide)),(m.upC 13 0 [9, 29, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [5, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [15, 6, 30] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 30] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 6, 30] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 47] (by decide)),⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))⟩⟩,⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [18, 0, 48] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [16, 26, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩,⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [17, 23, 27] (by decide)),(m.upC 19 1 [17, 23, 3] (by decide))⟩,⟨(m.upC 19 1 [17, 27, 51] (by decide)),(m.upC 19 1 [17, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 23, 5] (by decide)),(m.upC 21 0 [20, 23, 53] (by decide))⟩,⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [23, 18, 54] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [18, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 20, 30] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 6] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 30, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 6] (by decide)),⟨(m.upC 22 1 [20, 30, 54] (by decide)),(m.upC 22 1 [18, 30, 6] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 22 1 [18, 30, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 19] (by decide)),⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 25 1 [24, 29, 17] (by decide)),(m.upC 25 1 [24, 29, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.upC 26 0 [27, 18, 10] (by decide)),(m.upC 26 0 [27, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),⟨(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)),(m.upC 33 0 [35, 37, 1] (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),⟨(m.upC 33 0 [35, 49, 1] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 50] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [40, 43, 45] (by decide)),(m.upC 41 0 [40, 43, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [40, 45, 9] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩,⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 45, 33] (by decide)),⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),⟨(m.upC 42 0 [40, 46, 34] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 40, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 44 0 [46, 40, 36] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 44, 42] (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 63] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 1 [46, 43, 39] (by decide)),(m.upC 47 1 [46, 43, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [48, 51, 33] (by decide)),(m.upC 49 0 [48, 51, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 0 [48, 53, 17] (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.upC 50 0 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),⟨(m.upC 50 0 [58, 34, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 63] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 39, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [53, 51, 63] (by decide)),(m.upC 55 0 [53, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.upC 55 1 [54, 51, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 59 (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 61 (by decide)),(m.upC 61 1 [60, 53, 29] (by decide))⟩,⟨(m.upC 61 1 [60, 45, 29] (by decide)),(m.upC 61 1 [53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [58, 54, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 62 1 [58, 46, 30] (by decide)),(m.upC 62 1 [54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 3 0 (by decide))⟩⟩,⟨⟨(m.bitC 3 5 (by decide)),(m.bitC 6 0 (by decide))⟩,⟨(m.bitC 6 1 (by decide)),⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 7 0 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 7 5 (by decide)),(m.bitC 8 0 (by decide))⟩⟩,⟨⟨(m.bitC 8 4 (by decide)),(m.bitC 10 2 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),⟨(m.bitC 10 5 (by decide)),(m.bitC 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩,⟨⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),⟨(m.bitC 13 3 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 1 (by decide))⟩,⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩⟩,⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 16 0 (by decide))⟩,⟨(m.bitC 16 3 (by decide)),(m.bitC 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 17 4 (by decide)),(m.bitC 18 1 (by decide))⟩,⟨(m.bitC 18 3 (by decide)),(m.bitC 18 4 (by decide))⟩⟩,⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 21 4 (by decide)),(m.bitC 21 5 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 22 5 (by decide))⟩,⟨(m.bitC 23 0 (by decide)),⟨(m.bitC 23 1 (by decide)),(m.bitC 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩,⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 1 (by decide))⟩⟩,⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 35 3 (by decide))⟩⟩,⟨⟨(m.bitC 35 4 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 37 0 (by decide)),(m.bitC 37 2 (by decide))⟩,⟨(m.bitC 37 3 (by decide)),(m.bitC 39 2 (by decide))⟩⟩,⟨⟨(m.bitC 40 1 (by decide)),(m.bitC 40 3 (by decide))⟩,⟨(m.bitC 41 0 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 42 4 (by decide)),(m.bitC 42 5 (by decide))⟩⟩,⟨⟨(m.bitC 44 5 (by decide)),(m.bitC 45 1 (by decide))⟩,⟨(m.bitC 45 3 (by decide)),⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 46 3 (by decide)),(m.bitC 46 4 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩⟩,⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 47 5 (by decide)),(m.bitC 49 0 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 49 5 (by decide)),(m.bitC 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 52 3 (by decide)),(m.bitC 52 5 (by decide))⟩,⟨(m.bitC 54 0 (by decide)),(m.bitC 54 1 (by decide))⟩⟩,⟨⟨(m.bitC 54 2 (by decide)),(m.bitC 54 3 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.bitC 55 4 (by decide)),(m.bitC 55 5 (by decide))⟩,⟨(m.bitC 56 1 (by decide)),⟨(m.bitC 56 2 (by decide)),(m.bitC 56 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 1 26 0 (by decide)),⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩,⟨(m.pairC 21 0 31 0 (by decide)),⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩,⟨(m.pairC 26 0 31 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 31 0 (by decide)),⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 47 0 (by decide))⟩,⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,46181904453642,81366276542475,151735020720140,151736094461965,151738241945614,151742536912911,327691245096976,433244361363473,327692318838802,362876690927635,362878838411284,433247582588949,433251877556246,50583172648985,59379802542106,332092513292315,340888606314524,340889143185437,464034445496350,393666775060511,464035519238176,85771840229409,94567933251618,94568470122531,217713772433444,367281180872741,376077273894950,376077810765863,499223113076776,499224186818601,27651248170,27651706923,57720213549,62015180846,53959954479,62015639600,230917039886386,160547220000819,230919187501108,178140479787061,230921334984758,230917037920311,459649822396472,477242008440889,442056560644155,477244156055612,512428528144445,459649820430398,512430675628095,477242006474816,512426378563649,28725121090,398961164933269543421546564,58794086469,63089053766,55033827399,63089512520,63086891081,34536232497912903700555,204530908565580,204529834561613,169343313154126,239718501879887,459650896138320,486040249208913,521224621297746,459650894303315,486039175204948,521223547293781,450852653797462,521227842523223,486039173369944,521223545458777,21745864795,25503961181,29798928479,21206896737,408630210234900743977504866,32174977212080062009443,208931102888036,195736424386661,208930565886054,208930563919975,477245766996072,490440443531369,543217001664618,477245765029995,490439906529388,472846644777069,490439904563310,543216462696559,208932176760944,204533593116785,208931639627890,208931637792883,490441517404276,486042933760117,486042931925110,490440980271223,490440978436216,481642737930361,34536448719079703908474,244119770468475,230925091967100,244119233466493,226525971714174,244119231500415,261711417544832,512434434576513,525629111111810,543221297156227,512434432610436,525628574109829,543222907768966,525628572143751,244120307208328,244120305373321,525630184984714,521231601340555,552018464051340,521231599505549,525629647851662,525629646016655,516831405510800,31947657361,33021399186,31410196627,31409672340,31408623765,33021464726,31946543256,31945494681,33020809370,33020285083,33019236508,26577834141,26576785566,22281818271,3664450022650534889795930886304,67385397409,66311000226,66310475939,66309427364,67384742053,67384217766,67383169191,60941766824,60940718249,56645750954,302267762492004626020765867,266113224183980,266113223659693,257312835670190,279308438048943,266113761120432,266113760596145,266113759547570,279307900653747,279307900129460,279307899080885,261711418069174,261707123101879,560817778692280,547623101763769,547623101239482,560817241297083,560817240772796,274910926442685,279308974526654,279308974002367,279308972953792,270508584964289,270504289996994,560818852565187,556420268658884,556420268134597,556420267086022,560818315169991,560818314645704,560818313597129,552013630640330,379611858025047785011482828,3723878398533908715133967536334,2416744297419774144179768430799,295012731564574974149791953,295005647204103767823323348,311907879299243541086212310,23909610725211147210967,2416152793,4026765531,6174249180,10469216477,36780085471,38390698209,40538181859,44833149157,3490025703,4026896617,37853958379,38390829293,41612054767,45907022065,120960507810034,129757137703155,120959970414836,120959969890549,129756063437046,129756062912759,411265941475576,398071264547065,398071264022778,411265404080379,391704363136410020340699388,391706724319651455163306237,33650680691584670011646,31289353326164871090431,33650536567599693697280,33650680691583862575361,394124871286943072905269506,33945864629959086248195,191337842970884,200133935993093,186939257491718,472847183614215,481643276636424,468448598135049,481643813507338,472846644646155,481642737668364,226526510551309,235322603573518,222127925072143,508035851194640,516831944216849,503637265715474,516832481087763,516831405248788,2525699939344351588937154498837,110874169622,2476177510334501902959153615127,2476177510334501902959958921496,37635807919851809476890,379619974628471217820340508,257527913381994995692802334,2079954478262363281442927644959,276870726549865660946780449,116241502498,3733723879634402301873123234084,111947911461,102821105958,110876397863,114094936360,29856974723800339790458176694391081,461828554846805744978694443,473913975381508598435877164,2476177510334555939557612818733,494455678061052546466844975,2535607095586705494856107430192,23041778044314926414897535674814770,2367220645020199975997378335027,295012731600610359648588085,2060145022143449308805405741366,2476152119350389026202514690359,2139382855178826834701491671352,2436553755900015486631912182073,116241895738,102822875451,2416744296976998214624686018880,2060145021258005580073207730497,36750364204313750999364,20771653705709708026163038458679621,461828554846805749273661767,295010370147117758516138313,278084965896596592349352267,2228553225847193157073919119693,33650536567599694778702,31288614639056880046416,291386101679666085457367378,102823137620,84567363926,116242747735,113023684952,110874038617,101210362202,308311653576219430940381532,1709784646780773366659653855012440492937566,113021522271,478750269027835068952154464,484784271504135513069195618,3723878398533872666537954611555,3819501137640591717,3070237586602510439716137668966,112486027623,309522350427380325113794921,2535609512110016986025940717933,2198811231504886504404969623918,113022505327,2535609513438380717716632736112,3783299521305122794240196153714,170161387127468202615645079795671437686,20771653705709708188292620749050234,1938474340153056681989179226570437772317052,470277161668759962972721533,67797605706495997883648211980384342401,84567036291,3119739471842978618173023195524,664302963572076130396118206641637491347845,3070244840157428127491185906054,2535602259293131225968621687175,309522645683402684265075080,85080896402656397139494066357909393804,105505788301,3723877189608053071708579172751,2535602258997929222622722920849,2535602258997929189632809669010,170161387157184808187556202357419348375,111948763544,301056475002715806500065690,309522645611327497235796380,37783526058004213338528,3783299521305122734857978089890,2535592586410618522293267632547,2139382855178826834700954407332,2535602259293131203978389131685,284130628156466261864092070,25151445801896717317554086385226151,3525797111177821447951515521448,4169529558678970041954773569962,114095002027,102820975021,3080149578991026791500423827886,3723878399419406515654096589231,2357267556681259363553881133488,1881880445346907620353327534513,101211345331,2535609513438380752900200042935,34536232493505190302137,297430878405763610013012410,2535609513438380695726400180667,10304078169458791172989369094705596,1733320387077744297390018793917,20771713137710892578834817741558210,302266581756288516842918339,309522645611314291016176068,16815420743458435572145318164672261282710884812,24339961175909654795021939850645966,23204007592449161808782309384982992,25475914766626949163754738743677394,101212262867,25151356598886822673028004585443796,3070237586602492414317411733974,23041728504950476403144989771960792,696982703330798953933988280747377105998301,3109780340941191454815375233502,25151356598886822673028006196384223,99062551008,2981114373781908800883807228385,70456386216624323759461067773664432613,23041728506159402222755218484400614,111946928615,2535602259293131199580342620648,115170382313,461828554846790351815905771,3367340786149004507199608328684,30992789678531565930422283925426669,3783298311641415349487571767790,116242420207,101210493424,479948568225676996370371058,2060145021257879461690650006003,479958604479581744309408245,70457359891139638563532955323616924152,110873776633,1709726168700643943845543476688374083588604,115168023037,4248716608564269051576838656510,696982703006230821012279327862065770959359]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2179090473221043249187887476835304639690234309021080753493825220412185784062550025727077014348513606257613352832310300953512172975344804268608965220388218849786997008329299464992887451149184234711646075033510747826545343273780302380556405038093538903679716159408360002257564240398313894715229309709421985051740037103174502888732005897103128608136315260539001565136813064489083090866202452543257586151537335475261968619459289284937879900604430653360497335901997784782426657989283480244062032295774988675203407329367063096008333069458762306039593890179580275305265000444063507346961659892165953433218424620568291711647705374575660962587785984841127405610381893761683425689359722363228236869012297440969153425506065251443253996973674332289597957211460607868153663847583637590857824671149589157722591097026366081345108584373531319675336204302557762354321727780273711030507648745455279661751389695955543930107084877894268814561911438815515000711628842078117410932251350702557985401832185935367407860873270841780192185049314054533646125321107934914616852037093677180957078064562083872856187463460951381377314377794546633089049959658497253137782477856978605463656272447204715006963069363237994933324801775830119557638561819828082425498178982372850803496551114679497061451038252221555850943568922277929808067653790014927735385561276072120654002563584997535007599870610321150690681185099794455798684757210001921371996437469663476913070826936807606541575080856708385848056301437949204377609483329054940806316667853362442256658585500211283005659413833388009301218331819293046980024897384200424915641244613089512390640407977148269744144983697546134947445698163364927634651182250136638212733522799183964794183358067063477741925605069105913296991885849734664315236501254828414195537696672089080635719923074166739440534719008017485067765535942698755879335119332006740732330427894825678172748682182213728154367214215528322421617854487634576771479767654105454409274624968852100556707434183540754999105511682316743485301607863527590505331318619726152114547014282992323324102500442019270964286156857217419874781218884224068742886219426524332182009180103603543928430058501357282731895799593340310986100042778706628218303316090944277155062511673061411530763604933101330902838719203547449913634167160147875346263505950067134172915180742846192668886777490170472455687378068303847470583164861034009549852109642294906016876533229063872131241398747932505406798038668063112566968964674468973433787532588497926021134380917386370527750419221898984044689297348983799932666578154584984286007794741632162135080261651164517805329040404735654234702379717382129048779359643488582506425670115891748761872301626351129059700152424617690315986355266029371701999310847259436970562507486150591020797388789351136852180664539936159013989923996772957003289134942260662668816365315189187899355881008844011867921239962810529272760612721781458496061427358051479678163267014115066269539205381964046980693338173803413070679854059144608491113664399367422086160470072846094031480042908105732756044023269961855999686014073924713310649098912865321242157006328033444594442338906048103346405391908793048377351097561973119689862532675005138038119697492977665563069192097697552383379769963887790110728781479966255025941489151432761772313696003166833145794336845815106314591473288128244841198424526320012494530873662317111394148278715213765928314475612457145971428822935586425068232311350817383528317805717895750031570642288023862995360316221551755705773189878737866567806286863198593669748327252975387708260717678462656948847026860578529271677110686940175495116814771162154495549100452899195602959384969426347551362803492998544657989236394530653595450150393174528794862498457851112139099319913716206509201951562898563572690779161124366364855942911958518789390123137735402776503821086311690293379237805777978380319997264727245085370828470800181458558366896525601074955818564034464257890953071453758468336746503341471266951937342826860766634371875978059820341972815278015556354905976788690010245275690570423162948951079690125962367285669933130651271694840743934242481712691036743532918173870288083236132034339619972377878685299727459009919391355965929140610900215265089610127018939803413288779502502827472447511374173910668417051580622187401010332334237364344733923908845723109806288445592771094828646818910583906215974875685909199032659863933028354)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [24339961175909507221069350174233088,25475914766627096899847914417197569,84567101955,73112570400034631188710822307286553094,461828407164757958756635147,101209510412,114097164813,115168154126,3119720129029576518541408604688,2416686261896018090199500362258,3723877189608053071699988222483,101209379348,276870283918123871910334997,3723878398533908688737902826007,116242879000,25475914766626949163759140548284953,3080101211478870072072065389082,3783299521305122741453168022050,115169989155,3733773447659456241663342318116,25475914764209097614608468057952806,375985080566203897487364652,3367345621852282965716307153453,301058540497565136473854514,3109780340941191465814249509430,22717170333585490824875045145940535,111947452984,162184964378319173067663356096038965817,2535602259293131225967816380986,374776154674522877107835452,257527470516024240295744065,2476177510334501825987165655618,3723878398533818651929728488005,114094019142,113020539463,302259497341767517918794312,241814238730091270764696137,109799772746,2080014525801965717620751525415156205392460,461828554846790343225610829,30506011840789780320504639868670542,2416716485041508486718147039823,4169536812676645655884194386513,29856974723799011120428926998319699,37339633152170875228757,3109852876785534289526578057822,25151356598887265412911167240442463,295005647150053973879329376,116241764961,295005647150034184015811170,23041728506159402222755220095013475,105504739940,2505885652983098064117668385381,1328621887211119427156409920999575716369001,111949288042,1328619227943772039965092543113991909184109,374784861591768861665694319,3624823851101936661010415194736,297428516934256594264887926,374784271350003903954096760,691534197289090753966468613826046449029757,3733733552221550857218802979454,489630011036498777707057792,3783299521305122770042350178947,232141207274246138462376580,454574999821002989960434310,29856974723800339718409370964759175,379620269776376397172642440,25475786020863011220288324153807497,116241961610,114096771723,232140618113349487755760268,28337117550869238256270,302267467254038449236808336,4576057476125528722,295011108088938300936131219,29856974733472189105270564448539284,127895220419994674564521869248765150071068923040405,20284846164662158320711406885868184,288967363785980987213877915,23041728536384761322409794609124003,23909772878986988360356,32321614270791040504486,232139437269527187454071463,34805526075068445249034395517850280,307094610216265481500693163,224887063195659512342090412,3109852876342722328979213030062,3793203037191682791817545257649,17607211490448207439172836396733106,470287197922664710911759028,276872350151616307126080184,31289136979638443053753,696978715322154376894088127588318923494075,2416724951802412891149093475006,232141208409159846461412031,374785156793719442012574401,3783299521305122770040470344386,2466254643221995685269370573507,2377097571032919215550838608581,2515783127635229254868411617990,2377133843235266664079709704903,301058983453634264909746888,308312538371322039957983945,278084522940520851268702922,2377115705658155273135950140107,2218658173032152683010557219532,2515764992124405432545580159693,170161387157173928150219507070226404046,2218641246004390540363750707919,2278072040624667082946726859472,1393962083348219515827364241484561250259665,170161387157173929478240947597052220114,2387030107042468368978693591765,253900693057175954452615894,2466254643222374073399976661720,188758245818256041771140290495912907482,32174472690159777059547,30108185147923100734172,32173968282603196322525,32174472685761461818078,27451601799733551108831,34535655966782998516448,33945288098829181194977,34535439789602838221538,27451890065298370400996,34535655962384952005349,31584104809011551474406,25385530408289024742119,30108185147923906335464,31584104822205691007721,295009336624982708357534442,2416744296976998188239629357803,442485446296811935570006764,442483380261475680100225773,336094069753274360757031662,319167042423477278177628911,319167042423459685991584496,442485446314837329195766513,355439244338615427194229490,423142632894712303955415795,423138205676134613663027956,406213243949297436000260853,3070244848864345375677988147958,1257819624170995367112986006263,3723878398533872686328894493432,3723878398533908730530352501497,236630168396478300677392952305434891002,454574852247050402700890876,493256788495342665231176445,493257378863210619048628990,4159609109565641063085958894335,4080380947051376725492414944000,483583611051007752809288449,4278463442890525758129441542914,4278468278593876283036271448835,4278468280955347790035913347844,4278468282136083506145896502021,4090253029095270880087980479239,4090272371908672979719595070217,4209114615680069486109910995723,4209121874843481996410426233613,4209126711137056274081923863311,4209143638755366494641562391313,115168219922,4248692427096181505826641580820,4248709354123799555275068379926,4248735956100614165207198208792,4248752881947676631531862561562,4129915477421837873158001595164,113023030045,104430277406,104433423135,105506575136,475112864947218479671546658,475123491568991181428036388,475121130313705348586345254,106578023207,106579530536,107652289321,107654648618,484794307758040261008233260,484794898125908214825685806,108727866159,489619974782594029768020785,109799248690,109798986548,282920816586847326348251957,282920816586847324200768310,282920816586847320442671927,282920816586847328495735608,282920816586847322590155577,282920816586847323127026490,282920816586847330643219259,282920816586847320979542844,2317687329479453365614562579262,34536232493511633539903,30255578934535570723648,34682797512225863111489,4863988760683451204,4863988756925354823,28337333750042583896906,28337045488880106607437,28337333719256258319184,2535609513881066581883486081873,295010370147117766032331602,20284796639806441709977091107197782,423138205676125801732084567,1267804147680352996499180032857,3723869934872273547237672063835,2505885652097600298778958631772,2416677798529620899475105157982,19797969280834683930549271726265184,494465713594297782285439841,2505885652983044014309769352039,2416750342639167961710428558184,2505885652983043948339071685481,443690829170483356947780462,295012731618624756815860591,3723878398533530386369204687728,3070237586602510439716138193777,232140618563834795087663987,2416744297419774115597834654580,2099778444294981667034041946998,302264663006639271734514553,9991942659529028068114634182123417767868633979,3819512132756706174,2416735833167861145145346495359,2525695107773648276458404778880,2416739461273719756116578145154,162184964378319168934655794120283394952,34240472021809630516106,37488252071820866032524,2317670402747001198388252251021,1225164080801683048971092456887859493737359,276877515438073544204882836,11329987371441514642271735287383783419580715926,2525699944067294602927847084951,3070293205454462146271476519832,2436538038388332704991057580954,155537688445777277531608459808732091292,302267467019820483630142366,302267467019816075650634656,4169536812676645629494037222305,26861594155954623845283,47812145168510238981632190802081214406579765821177461871743908,1377629194593401295419422526826369738511272,696973397598874853089400212283006481109930,664272391165903886098524722651838063973292,3070244848421623515705372251054,2416739461273719753907621893043,696978715322273227600782983254887592301493,27156778182317086839735,478748793378407555699512248,2060145022143431263619228373945,156867889997223168684656616128699700155,2476109802223759500195002422204,169496610900009478621999877383841125309,3723878398533314149815147074494,264782796933714012697236416,166172485977601756558102564550025909187,308303831273901288814613444,34978161647371867460549,2416739461273719729718365950918,1388516236492808279495573487582208608703433,2238410805652363463629657445322,2238410805652345438235759317963,2416739461273467446775104443340,295012731564508993519981517,424343588729932424191022031,3109912123005168592740819735504,34978377824552296485841,85080896313483610685307660605617279956,2466254644403037751711425893334,85080896313483610685307660606423372759,411048357058066173695497177,504135645168392620147872730,166172485670591416561234960056685761501,10081102089498557185378438078499934931316118495,218840368692951995351569377,101209117666,85080896402689045958799755536240186342,443691420259010822885676008,25232525848965277569521101042521065,2387020430027524740010880537578,2416745504574418062178744144875,2416730997464582686614689027052,3109856503120181183861853426669,29856974723800044570495395517993966,2218658173474874540779586458607,392916535835196397548016624,549962108708018707482251286044621739856881,3921925832277013384419533460467,286549955535177423356171253,27585225980556892053241344731943926,27451601799733551272951,11419359166853939276727490160867739096764650491,84415876746691321939933853713387918333,33650626648388334130174,309522645737434884141356031]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 208386745181456194263624007541331415239280733296926665747228638769665310851903405401678803042621040227200298584897921408044992268930142269727995292932260795637647994782007335032245457243991046598835453966069339996072097496110538686318794693809145219036117166676416755676891096779559556199090730593542848783930103531431955651415826489008508387455330398180189912372208663463507348519313432465833869971846767788999758396113244646111347708279199554836760915321496526084224226823610287848992052549857802886156539752414307845035148351072651474063930297815753202455400673528848193062330095849098578992240856966850328307741235530775599858664779824395303345319163291423998669113945899997045736680882882889400676500778115228676758944743292133987593097428972109065095126919835613826794884148765426993539387406336976241041355803163354442068516280585943120463796151539400481540053211299818969853137259158922311231547762344648942583700521073878940841919822147368048584695300658151741964581806193982566831246750779827276864586664186694607972848524470150256477994285254409873587041487692157525307904333284389055620045404546259815093282695605570994436220934103926082571694262494892230265382049269211686834205908111001381527594981848537071827970175426983785183809413370843616411705241524377238723941142648752196157183838123147050889403930836346159172430660504071848824152095392023505448482848848254472424997033896967322499381312367994992225713800894666499785224174033567741912664016791580769543674750344357091032835063677794148633707361644468006738504294389113008963621516583027223181825014311028853680972815075036947311779553512508873325019488313484814950844183014861939414997947434070400206855075747577696953200539191696756212910203311098968069112145200883858793471091941248585496277559499876398041732224394242143095354627536095016725554360192932288465852845654582157114501743517121171816909522998954935406765409302730162545718760067675674953349528764126235116287478370531426582399179740764640473641745390609678617778869145049797247639349795565820070772622582155508367677171249062028126635737677620294051845853876141975994997287819470380042516401480518309709021300542655939519374522117703327927225607690948094120996219986611108192883460067549967168538251629945954091176708881994277010722091281678573099297079063615363401762284680390692596785000872839704809238841888908396636061386614505576422602453210004904456527571155188117240246357798977240779415546807163987097497568383509709789862907771683002162425970480556972124347637449113341034949818816354818531558178512134006072639336657539833275711051968193149233476346530372318268219923323423422407716931424833275801744306706153845922271653995856459421506127056068789023162669170135240034274869874094735290073236349408672390745452758441876919934586437592885595726941136748874900664070420536666903615708463131103804732620600114289641804007802116526411795750178623469100954392051399267393121698280178530886658417732442926197072820017043387949298245267716863424404570837801538125560186818264376097488517120236154968374548514819844441678775725550278390404658932596123706578657327142879500330517985956456362922097012219490393778194274545200160402465285264102515443600715403749416634213246397862844845544595723244983499945152791814896945473145141498213798028187190811964247560647056702653493686149948959401531290184064785538343755986204288911817212159477580085137564626813297182147069527816750071402524186357690838708197309628878409336032816537199812171096706270437580456613082275582647947159681228512500697504341623898608403472528425130998925877414415714124509943139777265845684782161620547929055183538502004770123125090771885774572946118708804121947738483927131750997312232596207765914660050294797891937846657417329905386272441274907105590710494258559799831836820268811596738522396368929712383322942528854713373853020977720569070198560271997497253393773441873287539643159242917928074405736913381522368416604486148245258047748201014996357526823914648790581390968485223662068621434692731380217649670103365288170414475292113008620232041993490267317638810512430773585722)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3109858921414632362678089487360,365107256982870868519883778,3724005349912121789189585638404,170161873954818712630574986958452298761,2307797108824925572868450817035,4107742508908418060,295011108088942715088802830,11419310164199423075760359088729948632012297237,2218658173031756291474678879255,1393956766192847460917691109681748976342040,309522645611320900167078937,303476393019612087006139418,170160738060645488230331901061214180381,2347405144715234071339262284830,295012731672674566862410783,29856974723800044570495395249558560,2416724951802412882353000191009,19797969280834683930478898686628898,295010370201160965587342371,2416735833905839001066553906213,3793195785555478722275456652326,1328615238961551985241418645183443440243751,309522645467177112707241000,15578742729772703643040896451089452,19554520939632389392968256608801837,295012731618624760842425390,11419293828651806578139780986464561771097101362,1252380688629317647415782936513765103899699,35126023839124121130038,32764840562511371801656,2357267556533577324573147829305,2535592586705766480249178592314,295010370201167567220511803,309522645467170511610942524,309522645467163914541175869,295010370129103360006689855,25151356650877569018342764038394944,309522645683378491520422977,28042438110221288936515,272040040677724198036313158,14929656121781454110424799922885706,3733781917667420008022474757196,10884048717309547152757962546126934284653565007,295009779833293012843762768,67797605706495997293460516603259196498,206045917742718942024021449646495732819,2416720116099134423836301366356,2416744297419774106801741632597,2297859734160186512993977930838,461828554846816746537981016,46773449817457150202080254881390281552818077963353,380830377250577804051321947,2535609511667114973284484846686,4209143638755366494642367698015,29856964820279730287453196325000290,2535573241236033231802486789219,36602375944750834127977,34093618750726335108203,170161387157184804940532860442506171504,170161387157165462127419061560082961529,2218658173032098639815028774010,1377629194593401295419422310638198220526716,80427868191265314913304215336900891779,32617194547928806298756,305892768649057679571948678,305892768721132865795921032,257529537037775644066321546,3070244848864273304883368334475,10304672454430092956116870290117772,2278081712621519810338830161044,73112570400034631188710815706995168406,1393949454384046702459657943529086190097561,9817280530721006149050888811746460,20365421138231644363140675460994206,5620305079047159135321445132250311042361595042,23203690676168195185877944975692964,170161387157184804940262644464863941798,93547479481516041509971504083210214746224601339048,23909772878988867474601,162184639830051325739316309040638858410,2535609513438380730910772794539,696982703330798934589699265315005591983276,32617663014660034663597,374785156793719442013099183,274454203490631046900323505,24339485792427016597706669793252532,20203587747838631258496190958802101,280497946802664493416682680,2377133843235320707275238151355,9817280530721006149050889617052860,1393961417436008766705761641601685162562759,631635859755516942799583184777927449515210,24339961197672090435516342991754443,3119763660248158914107237438668,422248705955023,305893801954896804196717777,229723357652873638582654167,32617194543530491057368,2515764992124333326563098498265,170161711735163212030488837863302501596,3070233959825051595825124316381,309522350427382521722148062,1901671769201714720458137408736,295005647150023188899534050,2535609513438380704522493203683,2416735833167915194939288622313,309522645521213711166444778,305895130138592277502956779,2535609513881012525482542339314,2535602259293131225964594631924,116986019511631773278714811225905173750,23041778062448813709110373809427703,232139585672315835429426424,1546370692859918862853756888927043240727803,479958309151519384916858108,2535592584787124941598610724094,2535592584787088910602568504575,20771653705703804221266155504932108,302264220284781517201020173,170161873984536520929226874082383893774,170161387157165462127148810398068643090,2535573241236087292592080786707,305893211515041631793321237,34979170576848733148438,2003805897119490486601946643012169627079961,272040631477986096472167709,307102579966384845933778208,29856974740725743968868964479964450,2466258269556732706572237542692,20771693319789193838515605217482025,302267762492004611255801130,30992779768966032055331598674662701,2515783127635283298063940064559,1393966071762413254568725784189608730301745,170161387176995477069626962895728022837,3070166259093691409269766526262,374785747035484401603122487,295005647204103770776638776,74445774203715786664649797383481398588,301058540515579529613907261,170161387157173927707353516520935265600,550804898609266247932789832295062168526313796029453639,2416730997464582618444968105288,3723878398533872664338930373962,34805427028982903952681496392340811,309522350427380325114844493,67797524626382444011397843746247808335,3367337155682124784364033807697,2505882025615091126907235734867,3070196483124643542324197758293,34978125583382422361430,19554610058014967582968714897659223,93546855033419251532023809677952822205958458447196,4129908220029492986305797821789,1328614575402279006254626475759527662720350,478752777568851908727477600,281709381649664939238495586,33507511276721658901699567054591331,1260165177169609706096111527340017896493736958324053349,3644650234838800546445638767975,10304058361208794047365393947497835,302259497323733325242537324,2268149173217337386396398392685,25475914801685945668672159140975988,22717170333585490806856248589948281,3723878398533818590357076350333,2416744297419774045223185061248,295011697808224143180666241,2416735828444972180931950581122,273244834714931881091110275,15416473566350498960768513977292166,307095494705136548119057800,305893211316826068484101514,32616690140372225660300,5709682301696517132684382637595283649372755346,35422018535405181605268,11419359164859204847098644526795036715389031838,30698553024673011176864,232137076789023220387845539,2505892904176652344478271346084,2307798318193863412611398243749,281713661888850952840025511,29518339688731844580776,51652612997558112589225,1901694739825431200302222022060,2525689065948707464516047213998,37783526058003408852399,295009336624976106724365745,309522350427347328490444210,305894244658814945802753459,1901671767873459075158502282676,442483380261466868974720437,308308554216915279507199414,454574999820961199659193783,379621155166037737070302648,295004614078322860752016825,170161711675730000886576445972147082685,2535609513881102575493447620030,272040041236183747312162239,309522645611327484350404032,309522645521233511772427713,291384329711228145885451716,170161387157184808039730048183507621320,499298908349725261288805833,454574999820965605759784394,305891440501511969968035275,3109852876490368361153159927244,4209143639198070324804252407245,170161873845860643408418250540420437457,3723869935610413561351290262994,1109328479248702872074074789332,4248756508725117450018513262037,3723878398533908750318340183510,4090256657200985369275139724760,4090256657200985375872209491419,23041778053986333224013949181924828,10385792168770284481460194453001694,20284578701906152033814639065142751,10304672454430092956103678298133984,9087618921352024811390322480584161,85080896363065285472934564519535351266,84415795379343029543531424819310106083,85080409565416877166995646704291878372,166172810535768285987940306368754324965,253907698650631607918955630976775788006,166173297363152648434486575964558792168,80425190378337409663526048580602992105,70456386216586847059251190246918002154,249922448552422045979533735536020297195,2052663664323876836022251746954880496637420,15612209523925131172426983630989572082039035373,128617809089700860333219428829049656055407378109938,1017711554404873293105251045721857102048736365873599987,37339633152170874705398,211586961295173613380834807,276871612173775768615228921,2060175245436675725923904263674,20528215209993975317429251595048446,1792741509701240247140474820095]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1747471196951346001721306529980580697087274628384630832754456257821924561651205458021828953955020975063307130513599671674371049081413325213647357416774420344744150686810304289539423067155232065721166577266280041193464605699428439560235075043372757375234956260694048924237087718771037489754998620799261710034926332966038789459257171742277975873775303841082596263109236541737921753041038800832780228810459638208174509129632843750844587747787113821814836273255192894014324036575603830522224579979270973441821628848913382078235813525981107163413153685323472879088661138476629647544074009128684333547563196035446774274623174545358239436009340521456356309788680749032760010098697372733152045821705345224963434698606341809340223860333793159711303840380625243016306242005750525896250342388826431793905538939014396389217071166420707836861383203527523708587975397754427550946598876654866675009608922626469226652322794974246061528279636482437435671443577355028611521680281862494432905637478773997293626018898194259754467915414614337682192154267257587364367128710730462819713540295583210032221170397901335238320092070327758713469697584801531160442976185006463547290933954132606120898961512907548640949883303861207075170484328845654431172971019857257993197385526040389934477623777344858109703440544922178887456466329335864365027908221948020521536637818861070878003894984782462738674151477379602959237552974151658259494784339366438126688845665434386400069566381516543814516834984601026225468658719550491896807794705398106185224885036125798056554727784455369808522797308576833217008004910330828790404202870267435162353518761741484613895098726167964206876676945283410979134507809729269638071388220728839065008622740239556477016945259768935899658802134035150837170446219552387329189239803781995803685291071623844741306317771059943104614649565622302166582124060618083335543055536149082161534253538897900654609992531780256221660498303542984136878241162381060286830976178267597779118334679434987261598878318332861421060270891898904615101141833164318339787892132155855419783301457959769341726937358254589546722751527565864710806816812812604100043793326207970927086947918980400498543583082533456104341552279543473430666859074084819579869685282419156487306927676072476014117432766793845335745114594025918108142377552818105087400732012180605519739218170977039868333970049141975202639854769538473992094708899035637441023947536931595540197550963042832123620188257940369403276406369942314841025218825603983535663935373226039029914634643500935828818409505019739816693260332739525883013983337094586990174835253095241939790223871275830565564377492883262592961409463636491274246549430609322946625678597269182001143879907472542650293541148630383233012112056723157393623932710504516560318336247556705939705918315446186349626769052537008586910261463113196391557059980548442943968495440623407504935579722197403959979208220524670140472549743479679554140920262546590103489723970359972049820056336696879774456131914310833277530801128366923653680073834908636194941917186753386304106666934977438326392203269241347269748813713897900124483069507675994536525128157153728350625811926411479609943904752582980127928410019270886433002076600934908733944983330710369649871435925975611137495482419890413620512731245677141433742781104265042975164919981635430758776597759568367467169034862724760806113365545807696212761169681657651097681326518983587135024747071029946152026118178358951146700872044802402912543572625908239632250190193599443727690242430565020025157074524364555863992832246038857392956742144326476533765056052653866853465845977005894314729152250731655616643437768425738344329921411547819752238390823522525694991079346296010531807987976176367998588483566799456731775834221568891109215100783859981275097314687649600811407007369814617869196705633669596319623538980698401531851622156093095057042388288153976288065965246786539108698538)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [19797493857452180447151076344534530,2416744297419774144188359546371,1328614575483398741148918586147556951070213,2505877188731221047675273090567,10884048715314325628384766451984207245547148808,2228535088418015971499210839566,101210035727,2505892904176598281485359748625,2535607095586705494857716995602,15578742745490510257565925365519894,2535609513881102575485661976087,13827496598470689000246365282026233744730953243,10304078168249422613473980783990322,9902576341868581983547284680124854869113706042,1355827192787280860574683349571400821118687,766336932069202422001579289289468467192685357230200560,2139382856949714265776266057458,3070244840157428127491186431731,37340497948865331533557,430393531643407235837728505,19797890041790804217986280237176572,14929596692195906993152298375091965,2476177510334213595615309436670,34536502762275232356095,374785747035486605189781253,10385851610443466391306522017339145,461828554846755158048347915,307102431815925334666123022,1328615239042711351141929650579851876243217,2535607095586705459669049939730,1822466577016127052733388953363,144236816255699510408233278015553935126,2525695107773648283055474546455,2525695110135119790055116445464,3783299521305050719057461843738,37340209683300512241436,1842265156787323341012868405021,309522350427345135909869343,1393966072005802158931327594694211350304548,309522350535486500937537319,232139437521728770345244456,379621450331966117467985705,2535592586705766480247299544875,309522645665377289028507436,2505885644570463909020183926573,295005647258153567937763118,309522645737434879845340975,299841940742280050640721712,206050461398655715811387715161016571698,1230603282409491843918266367004386586007347,2307781386147956292213910673205,2416750342639168027692938598199,2416686261453242200228716779322,309522645665377289028507451,170161387176995472346557823917351769918,19960089892662723320120210279307073,2535609513438380717723344639810,2535592584787088904016773519171,170161387157150955017583686009986488135,473913974660849086315435848,1393966071681323204843063523823002440439627,85080896313483610685433767993596614476,696982703330798950301011905231397888137038,9087618916508056544830887241520975,305885831898583260891944784,83492837201,11419359170842272013959659634659559174586767186,309518217960226082636994395,309522645521213707139389276,2535607095586705483859917182813,2535607095586705459667439327070,170161387157184804940478817246977726303,1393962083591657961968578336128633562732385,2416735827854622320786284353378,8276074915343749957855447611545444,212796772756637965832394597,2505894110002878450161994766183,2080055731869835063319260601358853244458861,28558900518836120726630940724336495,1377629194593401302673419950183742298003312,23285474029140240649479316111660916,4090275999424091667344141686646,2060163156178299435646525380472,222465965398034580274714491,29856974723799454220641849069541245,2535609513881102575481635444606,2535609513881066570887295833983,3109815400085126236027799541632,3109815400085126236027799639937,1393966072005891313579762181990035247601538,10304058361208794047365393947596675,268405146651481248755062661,8564063334952213800136677870360157295491618696,34683914569881133913993,33183923690242615170442493933328268,3783299521305122741461758973838,170161711675679225707004713174122370959,295010370147117773816502161,284459821729836256161151891792464779156,4209143639198070324807473797013,1393966071762472680524838607031066116429721,2535609513438380746310645946266,23204007592449162097017086804531099,22717170333582096569909088356571036,28042221911050895464350,3783299521305104727055732283296,1393965406418209002295562893294806182664097,1045415228786829455761797949068030960080802,3892315606715947087957032310691,3852701525458814919160260335524,3971543769230211425550576261029,4011157850487343594347348236198,4040868417629307667988055332775,3922026173857911161597739407272,3971543775429326372593704376233,3892315612915062035000160425898,4050771931744475763144120211371,3931929687973079256753804285868,32129238419872409224308235301197741,1260188561508044655911585185355918483312165798616962991,1045417887567339584087673761923824240170928,8564172228633103999424672596437389975788591026,127614975214273275823576868114226681779,15577999904083731588509743625508788,1053660842088895054864968653201357962073222691227375541,1045417888541014099398050326985730058033078,3922026176366452178438856742839,8337350466872558716764393869352979835125390728085119309752,1045415228705749342203498732358870035994553,75731663545176750036340951550789264393495943923541542739056593,8729669328988292655387088162016963122824259387315957405650,144702668009161952727261784434052576851353213507539,38569651993258405504640834922487702456101605347143647639050218,85080409446571006618140296426451834859,164844069010805937528557847453176010732,29856974723800339718409384119146478,47376175265213785755133085410894419058748863110484236117553880107501950963,8564177683784798918624673400602329491743905781,302266581756288501004998646,4169488446050004713982757443575,3723877189607782855722345994232,42188218938159933510180940274977233811022710182352122194928683585894553599]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 56952383391190655686552293110686332675708902385774131766069975230975914440580950179912411085789740815947568503486132534400298994866006964768100189344527945966137713839258499577349055935706842321843144183304079575566441851122427447989723952994280337215328039442555192023918639496071177072159627480350605895140009830332204106494077560320198094666632062460463124851106883882786511366151815532936422561856404666172205586266383581803440617242020195321334090793335168090341259291298915197303780432080716982076343110129491172549653225887429448832107869889786530735228520850082611426056875539215937021765705039998051617760844567050160322001176466047210165266711567812213316094435898268457864870046837428899551379856238099217923087797309971330790308125844544255457062591207355870062302948878283849298732185036343025123961531747786250711889964611014402419170229050649608575514288253972082783696368823814250699292048966243144165660678232531134501148027222874732512086747887198832779170914562999088078810471580678492649652964155253902899253753996840218480009075188486782394430408387260491476776666395337767432382885657751286870403937133501273698881820655982218417925042049679488957836723191785932075989161741192451891583659369372553840680411475652673456968204039005974518180540816249875037804856620382245938657243880298162806108159607427142719000087745060870334313153198255827967779226763736242003734221336219405440183218234158821929270723002082104563578263818966577469067759337723020217406709919028513196510493593689892814964473123907929419913660631726130163979992455973154298375897556080802752277093988199927415281662962280317528689767926576664985754062715426668067442790542426020176239257422963085768292008389112357215365585447152328597326775483192533407415868198108101513965406434088053771741979059290426729922000958219668944571951794656511265948490186013462418423540791105207583878066769133146277889140743468684054432029577204717438148984958963330657161254607389285098922427358094883529273925298756786584930318377342477850471985814669151656921784179286647828231408779581589249939689840441404622980944817959002386921739104743015636125840848551423098102937416176744797674966698728236370285751453614264333593081660530350726512197203766634231830872928242409257825621845961713067073316216033667408264880514068057507802274848880913882258125109586324270316106975396539176836121475602032072301216099987576585545124186605937169804029204795750174393114835553187440551427831339478987090820835602799878316673523175346349998479316156229561342031856683898104513006475834326984332465358622196750168393586790978782752807579042022891313084677782532118400111503495044845443924057453068738098447630589721152873342534540516145879916803889309608535506901498592210204750734747479355649835279742408204330500634098624595420419494804842994964398221585817960337983891319766961590586181646426859736378485491854003648289405623279060673277720516825961657613350261776682255789801912808469241209009349374346794267042202314166367383506878169000903075496042800270065184765747269732144238221210381077251651341107477711682400991314284451265942005312395824907697600266344857315994024233008513779411182246043120057384176428110149120432774007129880668826037564733483071369327651811740820116542954150323339938003483856805735492737657941012908426092905115182849433870730949084949691698276714238199733187084638217561190228006181109301912322824799465349319961304606927310719945136)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [183777976978065778931406850,290170533230531735378204676,411048357058066157857314822,3367337155829698736953710188552,11419370049907262349608370636221238329229711373,11419293828651806498887438184488104367858128912,30505942512520507732433790361704465,5709682301696517112872505862614483629014390816,2436557382677474330519436302393,8631589618392228289453823206985898254640938018862589483080,30506011840789780536712618436204617,2416686261453242209030447601738,8564177685115730676440048972730814321442101327,85080896402660023916952910240332814416,154209109150353388801793822260113709137,664292329748109851069134687919590429300818,2466271563903627561578576091219,2466271563903627561579649996884,642511599809138600658772494793726065514581,3080108465919231488580385445974,2386991416988733892787251746904,411052931922660649335396441,170161711735163218524571506509409687644,154873642097819876396275829599402727518,4040782583748739252703300098144,28558900518836120564490359022721122,20771693319791555742423152992589923,93547479481514708712251804958905701682651586369639,3549170796561995880,2535607091896906265157354625129,2535609509748563508813944887403,1393966071762472661178631184192247465711727,302264220284781517737891952,22717170333582096497840501618284657,696982703330749432706229756585634296469624,705960024374928857476863764018101280257618022950201321941610207356,3070215825937757376390993778814,513810151120622790387406975,170161387157165462127148823597308450953,309522350427382523064326286,2218658173474928583975114905746,1393964742047599974302577223626714783160467,37635321559668350359704,309522645611279106643564697,763343777206766603599601271505574038884195854503123099,30587141479201287606885084151322781,28558900518838481963915570269690015,1328619227943653189255740617620301629364384,1045469734437225426211132762612463038372005,295009336552918512686438569,144901268014102835470890397018098178218,28558900509164714169720502517012652,17526131376889907790096122354636974,3179468057269563275481636404441127399561717983435716237578097097277405634222037167,579274657343784501690655370805927760746330578144090486994442524850,1822452069758609631605758138547,295010370093004192631003317,3931929687973529689284308768951,475120244689819433395427517,3793201823100162274422406060224,162183098000445252827989659291618384069,30992789678531565876379096182626503,1252388663997292364165018034930467882408137,11419364609377968146801624444412208382555986124,2535592584787088897419703752911,295009337021345646195939536,4209118242457528329997435115729,11419370059878176119613181467311943600345979093,766340951912568522349331053919542645835210655663134935,170161873905281762045039304871274846427,1125519959678420549609092000493950363319481901222992092,162184071833435020496361457028596111581,11419370053894946277541993860207027104197384423,309522645521220304209156328,31436512846421143689449,162181394238416000578664939465803307244,1393964742047292965172834449318539800353006,1393964742047649491904148638837710748129519,1393964742047530649660377242331320432204016,1393964742047590070782262940584515590166769,305895277099960715561474290,1393964742047421710936920128867129309272307,305894243721980457644038389,295005647150034184015354102,295012731564508998083385591,272037974534283957713115384,308307963849053923833485561,308310325320560923475384570,499298908349729660140624123,305891440447448977056438524,461828407164722774384023805,295004613916182279050860798,2416744296976890128236850354431,162184477422205972824627250504228935936,2169098254481609867387779127553,1257818414802435851724675291394,152878502029946001881809438293377423619,9817528122355640828064945041873157,1208810588607004636663486899429303033796870,34724099332255402363421858569459975,33507134947786305012361049418701064,8276074915343749669611879468177673,93546855033419251532023809677805248290752177379594,927948317252201991180957397785056097395277044061608204,76739923202985178286896898831251513711099558279283220760697101,620393787762087935201043542103521454606099839816690817199146998030,20690504260254029624098135962818832,26861305925578472134930,15578693235143674171444651720743187,15578683325577255249032180760844565,4090226434055945436083524835607,155537363788559827299395370977836669209,70157743640014903665579072933351521232617992296731,1128489725920280845072747949916999341935979437905615133,2416720116099134412842527725854,166173459780906357072363864557716838687,295005499630151183516178720,10127670449136593311019204895258464452118898576031705798945,2535609513290770771511893858595,309519988901836724865341733,1017742977582198282897980161944188125007675701120407846,155536227854777356755579282400940661033,2268149173217337386396398950698,11419337388781969489485310041801683826930358573,38874814532820251518194139593651551508813246444059404472514405413935061295,298637885547795384210626871,309522645611318701143824697,2476177510334555939558418127162,19797979183146072394007623774640444,19797979183146072393871284064360765,8564101457212512303560775245461622608483260735,29856974740725743986942751649831232,155536227854777360888154419647360276802,1241477695182030952683327825397668048771396,2535607095586705446473299794245,85080409377227024261376313574648879430,309522350427358332196886856,28337477783860356847945,3109852884902137712962876283213,628653450878854580526259395225612400321327580981580624471510948174,70709982156867038979312870918037096390240020573708151253244307,51428221700628801706732479923167667481640152258569610434877845,62474424677041808762018483431950605053246380218860807743805856,3451291182378240567087988956729498311286343084171883668233823577872843,766340952447857191827911496020437281491015652462565853,3451291182378363322387394431580116648420454807085371477569551623002623]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 8749863759275109470706977955290918575747721134744862763808447990384881027235920488668688176488138198155846076194509981787598874106907864268572385141523715739724521316368542848199188335343672286221836765007738561386464766306136409464029211860463330478542677539751246432098714617460636602785693352333411304700615291167201718402280800982558923648754891213792509251126958766650357604724975719572918434247396976725800217375628483281718397157972842171799336644413708999631974656947807240986247985984548583335315815157174602888283468602303870786834511868727737511127790680165204744245554462728418298347781711963024679146289755078826957212871936294949495569179876259754035844081901609241780960392549246368211079037875486798668725673326322497110551458077459618387073152780701355621174321651131903754733995901468957061965025770468973847904015750264331384947508755148349326748718906854827577275051758326279143753781676920256537745177096426175669770932017966425795932172356227625214679112295763500841814259143257517739422040982988183145126658189964911990693901998857948206028855167027176307801097898727050180047717852687874815518873722818313559563183930289816914511111904439181250276731196598391359643097590315247641805279729473922616365502740147113123920229574069849749808084633425139124088856999982251748374701010343327215022707931821622593634653833557311601250429536788544813419792245475679139651170784171107097473523446759388867708878907708272414755918768549663095855380148140855189288810855237055376431057977327896347564865265128469775795128143965935665562192136649319782558423901844987302794850800096935110183477290179800296464108950946205893991587807921911161703052698806316456575814889955435813707297863896478816985348643790805779355245372702099716874554946301429400804433415160005220115510280327196622299102626893249426948980722840171356572384323116773793402200716051119817949214263360553103833759370833817023636732386559750307078802376712378850416395863686951734132680311817617650106485106035820976739285758397752044065148198348780317789595020610306994623368544530036389490373252264782692152094260305002300653192312616982921020906081980572450433507138184583647569209113787206204566679457327245287759715401220899554591132773499877376223503209278077387018658176682340265622130029984991992152493089472370891636178134279164496873402722162891423236974086689981622821312380803901129071769254870804761307932142792915306963690989368402217892491624059184717515449156202831803637043748941844405985810559327709017226084610122969643368941267316019625120039463822487891917346714669267793799514484611411335033791714922576141779260613642111574893302630790043890199919341666463871735549216491059221123523136486093309641779630778371165938281451150673315876028049687826658693731819896296018987595347964012773029792112852864119259149015668522303454973429275312742359678995409454039532543485865563372042087421335054827377664415376079692185839089732137841984505158035367026851837780111136944645422044079423586554563926420262789312613757589588134305748951245594790182009914481328102217174681557673243536320346942680781043046937240764965001828469450563199671839366007879252807490396876887617037518641667667643825417454199409050895080719921525271968308659952237434230944762289352153018947149182260515012935496873792355075805098291614036948316732517160821932830909887478471077995253334471754503172409942447511119652921878509843944679705915622276720870274386578674450171616417384124414676296402577609150483214024142153697987917)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [249914985616125770868377612486201547270,170161711735163218229045252780795632135,1393966071762314178257234696002224296827425,307102579389785553017772578,305891440447455566609848874,93547390294838224374671497455036467671486067284574,3723878398533872721526152501856,2486078610583428340671041903201,286547594045691218167339618,308310325320560923475483236,4209126706414113260084251728486,2416735828444972180933292759655,170161387157170297830697546474456095344,2159197151871067814095174736499,2535573241235889101223127456372,2297896001934756937470709078645,1383072382911007831883898198987164827949689,3525793483662492838916586084987,336095397918854265183115901,295005647204103772118817406,295005056854223827994548864,2971186666981141018193452112514,93547479481511388319857368944762343976343047248516,70455412472758985807693058785398692485,1546370693509470987077466575958852003043976,1546370695132143046400389236936033060919945,298640689669089370341251723,2297893584083135722607916259981,33797804220431612353166,162184396292547006478831984024659958415,3070244840157410102094338923155,264781025523790604961159829,2515764992124387369758626945686,1361291651836667374627295466815746541361816,163514354633383330987262670050824362650,1263270388984785598512645474423737105259163,19797533476369140695613594427759264,25477222188486942923629927127128738,273244834823031467629714083,380830376133557547476654756,249914985735011550138163401096981125802,288967363785965592708913836,1822459324789465032247671528110,137396319766231857243824705307110675236265627622070,10750004655425629622655087671139630085960637113,766340952314025492733464004535101300402128149393971902,24340010752750362258767647353641664,16771162286933897808627440287483635780763785921,721428273660815026622101353256679921512341006075304648,618780423534930339255693619620049917781744713348358451802019142348,1312271049821400737251371363850716199262926,290170532059437489165081295,2297896001934774965064700271312,232135009168210984311364305,19797731541939723078021076520540882,2416716485631858346870792428244,8563976214690183759764965606263517004880288470,229723357652880235920857815,24340010752750362510993420037790425,2535592586410618522291388586714,2228543553112470649139099867868,198285677884097350955342557,70156093150741985359994598246510929508542896544478,1328619227943653189255740833804078859426527,2416739461273719729719708130016,3666868704901923072204529734044151641042544093143043214626471914183397,73926506804749495293337272144682156658050912509263289814129385,85080896363065285472934575514651630314,7700155583381474121775351945533075682777320317210180393716,3451289536070214223752817128607098063211344542160722685479039158622966,305894243776030252389767939,2080014525801965721247528984259043729513220,3451289535065387547517871121958697084855177047548984237448288392878864,3451289536070214367426100872622412198662920114766126286942388609784606,168167139000267018580145671045872884511,2535602258997046413728776461088,11419370061872261640845410909256578618032659233,69453521830591311952506971400326045520570320716079172196471682666590140701113030581376210704498727868,8477980861146624975580919403747391504997212077665537445640719768447358528680061407752087908522986,85080896402679372190807408674972670959,345588220208038449806072076298202857460453756625849092992888707074986587921395,10421352848180978212683164425129429771541945167166034189302,5761837471031664928905926805827424938093028376764846861316727737463109712665820980004473849052148102475160575]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 141873312659092448573239730314323751764849509698571370878675209649588838847668781551551361288519435440696727562618618284658434947936587092806148201737196955005372889181768160537624019568500475451279600461980423638924787008209817796017562357246978342653242379849100736540165411260258381737984401384103662254269696151658276010264252435696024228507483744960748028477716820926476887212234432767949149597867565361793928479692043381696999563513758729237671217122980624455100342480592154234096384073962082156719949359989321846341986494527021541495418101636441714123687661658884864219173966326895072956169064163577398737813766597095273143603128153281853138189103974586930153876616388720615110991360736098376851174493485743398685572480343959997358097549235362207931821619923163082429066940004951599670399108189734385868247147066213196245034504627169202497354039816209715882057123196332056738391325098889882349553137435133423382055402501420936397062333200916109922606496808672890089015289497039673154440038145210786438738531620604840464719247237895243406217635575168873814133169917835453941014639779764974673703421302847200220885825885262839500688460229485472894283435496902019453186143714151625323633771488928942830228300560615475518900457200602237972333370916460483256183925125863342036497086618389671063378424365305205041947066006676508421750146966743970089694661178292191774517965728438263836749844921482668988418741279938872052502849548886723136514734057194092594070117250450373808408717276772278562901286974149643695419573275971005912883222740948443972798496343184413385341487314985371769763077277849144323396941622763644081324314754492805149567698263781674873046853756084120251431081128696268825165911855022314825978702759137853033595013461439517551781004812065941533065249441747801273111374999423274925338321613865321344482561166796803736554600022058653631829366195973795657129645528992661831303926964332876459249676938054675163195110081619202018184334858771034751139710372692417163194820218822369564961900435260965197393019052329359430320825849711942194259794912141331239154138512879481959725291427406212382872140975447977231718224339313063379567796056161187376252830645653157130992186316421842612441258802088712458364516136135789130784597187173977033396049758325254025962618826777382990989772968593949331718322188589368144152370592813981239906032200867933378456317199210898030249257379501665149914399762018349969754937275535736558918052096785363287903104430803154597042845396499657500006709270553976976480666185487121242367584900492225957942849416285481629795594980267813799387982991032945684773372752350287579546569100891746703442194683539010492667570657593856837853171609175012833267294170709569201824842773976252508244831051982769856981911005838285083689579504830650469942026460596612109815413815592734707035394480596899249761335779825744582131506039551924423210230499833642749332717663664371462674416000835175483300560087432236425247302193627584844282250475533749175003416142541515758987694942406994830987953567200359260541170989766125521354935984497625494468965154685528327524820180076415745001308971981)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [29856974723800339592255804840254531,664302963409806939165962981721224153734215,3783299521305122776650426031177,6277859094680414941514938386940052129643528086289984166986,4773916768136043664,51428221688637180326390290266068615960319159047663498478656679,421299992073315781233789225185880494139243305320538866911001091243,309522645683363088960822457,232140471224124361615351133,170161873994424329635343754962667838815,421299992073459456344544162418220394481323736516182572275910745553,28272963877841691540633415229415745816040353863444200711606488342251609599]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 54331567867424703505634547526142080921060761004299163383870918501559420158616758822152588544170008582668062624892336583311928010853710241288021677930547727229636577472949260537126504682925549866919585160333926376197829784189401216496039648575088528476598977996520749206107476010246999001137520220830056966898728802150940128380296577099074757742120004185338503073744587948062595315647643737771953101221498295924186754599160306898300922791905376322427757970819792267439871208083421164167809354345678176626844529776650089679802648300504999766713822644677652875860924654431874135563815420202109778501129847733124108546302005350288258096348620825232643059896820958605478443831870104104101409708538321388468320762565360654849559961255004138881206392907371996885288932898136782120391061496422766101613173463400710319375800335936428770030026520515703543559404256156409096885943235528614868836767799869490026461257042299235354746550239669128261074426319118045348084032940897591307817823555759790692647472554784474310790548677344068904247443432942351049606174772497421889111746792042797459711368319282104690445356377024039402895383507042792254003566952871749520089259717678024798442563334908045466775041781725052451128402540067226297063503561644309615833252050441240578762683243379148432492063659166718680799588359464148119536034109859221748856779370994694775301585487162418101097640309174131089734373990123109179769604114160136300791653859209526093718336466752219797179111520613664411465755770867486768854898192682312818814391082026299732124494300354659148387157206211244510189739625200117155359072313442017826958508336268138986046588057678693627913207311475777644958755171368674160619243523611563952288824238244930166033190963325187488103482873618233277274413870228826982096917058679742106525671897365936133715126143339307066585576925538530289983796578646756870120379043918982514650650772945066644062257826449692887153895372503885271123718872859520613544382211367953078960083002931218801417421831806269343487857492645839227882064878980696041088619093415846173046194584545391824588115341465389938668873491558535699455639887455990387517205967441082982942667435138743380168875368744070522853645820177362700394547516829219945858631065978845043277768092066813045563171707679823111025123223109269776054789574553019894898893600597345087536785598180370162649007776538554608506238753934102781415858450018444596041157335706595770160821162604645053669056060903860534268656502785152839849704473378705767370310848838779494337367330994129937339443418467945757518621851240748570265376782435324203075911039422729753004409852523147428929556909355693936361799573463403698026745152180337531819274900389676659465092221147165619709085441893264998576873315654101994798265272818892932659548220917103826368298079874076650208457295142588)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1306838495002627783661404677102453683691282,23041778061239888141703923252993869,290175256731939309749280590,766340221295576077581325375682755100328427531426242384,6277859094680414680171434370332868121666221217562791681875,231612120033273665879016352298308639141436614708756600549715127484542509555634,3451289535064602903812810069433911083095488745477289044650356244389845,11419370053895838465851050262340607684754022358,50222797467105586961163795470521729690115875815045857055612889,231612120114239074126146085573700393150051543960789199960293929989044788174814,766340951912328933654739662018899172468287707245715425,1897367392932827486421719675680607509699055054053509768738113098514147510359859182,3451289535065804485080940445766408425475382485738678242062966022217727]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 5320074843405394275777458343357093553225992636506771976468157338198307559813052783736866665754783632616038745344709593806818895285088688148243944624767794452224853896190938838913247986385744969754368232767242942750665732268652092152989828192245759901665244070192498819289713235287934702313323928143977278097281238689826209806858780844496921144214690499977463672473614399752813085153793498165513012264689108048246417368809808811698423287996405109537618551266100714533311912841131167142967120152047291030847203380754123097139519716386418656615355422663516549212431745925914720059800370907275775070670190488737448010145505499376359286763106042676227864177347944481996724115729375857576066578564051568692874006263032063654269780870217280467521917753187449754586388076239074150324816830574375285271288669127324828385824505056672162934706858583565233363364874574894609568589523732298111727914534976194186804915009016851361853807645306195615791485516776738395694227098567865124085391131771454911186917727034245582549101807969566881705092064147986906176801929818434300338984227317473380262936401956880741647063745646940056623175884892414486662747687932468858325341720404181101623763427477204740319397899230475851254218259125311592301968122229607435678354214921910750880149319780175021634852642386654034993803344782702359929438171171222168005085969764110007932546790950355563588695280319300005017311312617858632320017724282717752269625132809265104358741287165264173934415506142681306222496656693435362755452999614636664203878304633789464604080167244489154803652099487808320048312927268201985167459665480530988420043344141754608754485038815217656854722733979823456498387366210624331753399553899702632579777569694112391637606903163669193944939804020769575050604277471857110582090380071107420132455694064204417855932888173646950132050353133581383273094724193346582881676614154163425021001671448595158677602022516041183084383134537916635603813047637682493848870749956583764441282682745829214982167168363298321721657023114894522791191211887788408611594681046569626701288126637855958181305692643473404190527515627986108987577911426831341859450349194918532593508375086573758425682471539869724876923601570477325337328917929898034371677055090883119805108076844092978131999260767886455113432985394248965994853103034401765317640381985286778304633195077016888665782713096742667486614396029252809064981745567670872977279662526466474323712235608318531984025647964189758176101629396731438665508828339473634850185012328821045661757992852622083319477491342167779077098211502544949427056869468532036301798050194004502128833016617701228814715150925247099216612281843426932031649007418992966063536879271305683235707189910455877636918143323510730095441087600274377986373070915801739560)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1660195334789803255596526670231585042639238497015453363263243555168591472144982054,664272391165903886100738620193052010520675,91545837668,421299992073315784156837166678944224010679768317916779466434978089,302266581756288502347178337,421299992073414559014646775953287162200627382449315783650667569559,421299992073315781233789225189868421545272214735073202411500642780,26947006195559607372957080104345310190654608280835124279704446004565156327,573444107652847683329160353171866575068630187440232980156722868924919619819924374562740377652869009940985,4697656369637070660643525613975584683435688860872751652565173930189038157668788140597805106053587988294574591]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 10298774684882426921230764942883610348884811950294296321503737571639197314615133089235658657171657487575139327784395444447953362073371662123074646951520425729113425577435065566261540303193479198715032727615825230145816004890749567578116807720701150274354621852338678256124732944031425678844154533354924440067195831604442021203946754009584771254347665410295859483828327311028497590164497082818487205041047881594876733520166017907588330849011751476337653868059574603060509592074300496634406314438043318102786670372121541093760969064939628912110409024318632995801074156924091466174248011339549317425901965792549262962089714647766683178607450257328178592535805561910044177327486292637131459720396007628389715536620295030017628015222321251981222003906257365168578953723230167879620565624912493260109359566174595554571690221758823569064988973553890615632215385794232305722937090884595895102754428925537548657156082956982225126412553904782299728137223783243502561242648612328807205116918382205699480068850278188634110494915378391113756161654076968715172816830033710041679353797712078669842184501660940142883879322487355244710172008638155832681038858056880045755330893850251330721817253650711828095741847817393492152112016477644640744746304105817843823523990056422186286614880004713264680752083839902291786828587473049039024081131042071673350881228771483236045228755619785303303244764946816212235501644544990828720520813563553882667808541465901361159193130463344043799203557864572905363828305328489103403709634065520552838186098984243869253472218046453951038853516210800288492938353567336214533135360313752003083493968747374872014244781064639754969513487392041617037151749087110962106273587760188955825430728692400971841879662893001633135253915773695563409371001537660407990502206087811533776038274378339716533633253920367725240699691932323377009515105727653979084600333561681713068524498505560254334682007414178654457792141039694574014592692007199779129399911625141672425547718031438162426680799879143682505094598226805553481270090294701360578516978661933420179798843114747230894674744804261937616777833053569335962402759929363353068191829611425573354301328058875993137114290847194956409105119976748652894467734632791448069287047168714986906825987754628003145655915260645252436256438452580339170019809439273550273930400948470613180806755146372792901857354553830132604801022142150419735096109895761950449408686075438087477007664412529687909227539033020390571137567349174635317610383108032901745887076389484735788530891431938250605286899190943390973595974468123654003095429180196219552056466555715487214511669907135276922514034160195532510437764473543204707170098178226367544530803523069103211620305868407967466238512220834355133630700119876702292367395385)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2387028896198043255503705383543,19797741476890780271250157168894585,93547390294838224374671480529630613868852557030011,20771713134078949923535315331523198,85080409535713575534448358878604599940,162181394198801919321244505102870389408,261154690966963866065609377,170161873905285392956874875410417984170,2228553225847589487036609438379,162184396282638647066781279598116086448,27451890065298370503361,2535607095586705494856106386114,302263925118853128750179043,103771166070794990056557649614622456307705763472102,51428270755451888366950089835903766760671970417497200084820711,2060145021258005580073203573481,307100218206544118195167979,170161711675732421837358766970957013742,169497097677786767327776921869805953775,2416691097156358493951907242759,25074467757681248649040725347482448956432813998727070402974000999704724335233090724629,421299992073459456344544162424866778146317534426289991898551460666,3451292827882798031967680320331758359534511381512093258874782491780066,11419370061870314014533149122806187273616368621,85080409535702692103018822832827573232,231612341010562101066786722985607507298060592299015983668428347833622337594367]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 40001565743305632440672160884839934827889310771405361643312202266412594798261508424372635879966198180526008711986102657134310667167442498683388811559113467325968166759393107782349088160587737425722714701376048885147521514881709763318443946864739071044701946462735807039420600368084505579823958747902611838827712113779057099401859943013748497100061228078900992175701531329871453079211389859101853376815252599816847086387624892685235871787416334858176813487691945859777698722154237762716107666352308482057604329359657089788957339626785840985830386118274395222128779475086817341916909857856882915578159747852595870859715969948175344462388488293783181220424463769103284458271723670231762814852778056233652899693065018641894611241414420017181163552348023607405564480057821668825786883000205976332247691894304406587005724539520220648875960178448171779354986109667190506869052588452244525100422513156542833342659084950457558462585586955349139958039305365872376384956904221206777526563306838046974061524735769467997473934003937621769301816823568150655882722101016953436444425344377299775999790150585547061853245839360729216677777259108554115316471321276916241913148022665465047606857770424269152670458190170334097247375128274776434197033645946887249930402511361158372983571566569637823664660436772097274734630653759643888332507099342449577427966676947779506426881868730629854628569813822932184895210030484321500848151205253397407100049138939706552672926595475924384222277029150265013582106118964820401955959168959367096223700900388389471969004583689915100954355246621791105783215074876462120189393470022522197838770718180672939126727927430653352986328797577146401539374078101454905736818053766185284783314139634402635996691721709267080952154604458340612400561446645584183532502552966809625956082880010028202917913282980547629887057475906794283881471369046906682809850048403346845448547045520116009068929798208711161593376187202452001582482449873591722234037596868436984034830649722521387569890445611762292492139965917846419963454373989018086501635307534165685960919276983067730880105265680665228369315966345911760390204013160160669837843475240420194540759313917800033761852250054452804205657402767091076663209788995503448238145033798279884107812836828461049739963953606423336576758321316552547455765846356904054508105026276748843742233678359503748495832991228066107922644489800539231287104664382499133268785466676053332936501221599523832436501538722416180602610177319256839823127283187671214385941778216187155521397762538157364873885493570355806197492728381300443171756778412837864423582794510449796002671048738610549234550706177286116859156444487066287118886535108356471617425869883844708284228304575909211228731487326200072555570858142719234291734513879127537371149876104737723630075531660753683101446875648359234955253875646895152529713288950445947332197915272985570294629008921757682474101248842153586749383118568)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [25475964284228668315058909844972553,305894243776030252389245962,20528215249891921511571779759154222,20528215209993532487452098643895348,25074467756775628803840841390893375284123834351089681236511917352545217957389262562407,2505885652983044014321581729112,305893801954967178574832986,3486185447329408450459689592155,10385851610442729025953329240057181,3723877189607710771740029986142,302259497341767516307957087,1393966072005841773008600140051299075892579,20771693319785061731812100383188327,1328619227943643260343851763732818035746153,170160981320802880477821166983538058606,19797890041790804109776743609541999,379619974628471217819821424,166173459780912400963429974795583333745,2476164204180808097878546818418,175075022477889252636938457229982024753748142179850619021867158705099758026845344202794358,168167626293144642125332160143993218423,20771604184481359386284333229974907,20284846164661863190820626042627452,20284846164661863190820631143327101,1219710258334838891068355997659837873005952,28558900509164714061609924083754370,22717170333585490824870647099401604,2971186667128732985183248459142,598938176717083698697919056325898242925960,36454045257665012639113,2535592584787088871020418606474,2416686261453242204630790317451,3723878399419406447471489754508,85080896402675740247755807804422825358,4103816290599479792122311665905450514641462674,1238086328017407707915699922324,9817617254039059761327089031882136,23204007592447390921342438517286298,309518217960358054099690908,25232248552812557963737163645887901,31584104822205691110814,10973262587139491819096032550400008889999762847,18256298122621367925345027650790817,2505885652245102165184879437218,170161874024150602186683363631688590755,2416716484598732565962380060068,20771693325837365594246592393946536,27585225986601521151314490605479337,500954137036049502311660617508715479311788,10385792145795528748373012304930226,1393966072005901217106274607078599599072692,379621450331966111025309113,528174730681709599561269216942865997505983,85080409565408413800796561580231370178,2505877188731221047669367514564,1393964742047530649660376935884230262793669,3109858921119466405711731140038,766340221295314734077308867537577487635979313223738824,766340221295314734077308867537577487635979313223738826,93547390294838224374671480529630613840265254708683,1393964742047599974302576917179624613750220,11419359166850369176427514464067852126655882702,290177175950145438522713551,232141652212138812049335760,232140471296223737095267793,30107896884559181424082,15578752650219602876309153001121235,275659882268902548737271252,34535439787401395217877,27451890063096927397334,34535655960183509001687,290170534095339424681731544,23024130987472599819737,30107896891158667109850,232139881000369397924505051,232139881108508565539530204,305886569966517757754615261,1393964742047292965172834142871449630942686,232141356775963674126198239,1393964742047649491904148332390620578719200,1393964742047590070782262634137425420756449,127614163670267267549047601204593567202,20203696656335105760668918731908579,4040868417038939800034238014948,3882412092010411124847150114277,3931929693581826335843115083238,3852701531067561998249571132903,4011157856096090673436659033576,475136182460442759760324073,470300479181984243061499370,484807589017359793157973483,489643292295818309856798188,494478995574276826555622893,479971885738901276459148782,2169098254481609845396737533423,127614488228435007823202363516091770352,1045417887567339569577760021473262769186289,20771693319789193838515575957366258,127614488347291760180426065305875260915,35422018535405177447924,170161711675679225707004713144862254581,1045417887567408911149496810346698888619510,162181394238416001906920564950337725943,165508683008698395317381757370287662584,9367666406614401646349719095611757044811957797764065043961,479971885738956260898907642,19797533475160657814053705651463675,33102794095355389734019591714121212,34978377824552023926269,34978161645170424456702,34977837320018503050751]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 476621513244861130931459458944323322271858677552569150373571322678034080622961167718013535493844649539253621427473375639095391995646100479355696993229806102652513438899820536234830569678499297732330033251375270482241288223829320068770370997752505770482033726336274595419609082710268695349577858732760771305263881503367111017023039716804590126454337286104374880335397213822197591634224907840810770869839356815129593982717475401382951989370806528995099134624725631946792010110392450375193701190705460753241368444420679435250863006561233094731005579439952396911675169235117414979280881169221571090210022703029185716779639006306988639204664950700242809472639378783559288875640048581678414766825072472287685782679472170764414561551483461754140813731236945206239415206684796881206918882035814002126895847422251482062269101361176947387687989314014126970523014793146606404119362454880322820435279797458337878988928964928750134874905272134064751551885889608709680159847396008131610785576893797137896158286885629732894928550741678703732589343122848199906985626514768791524123580616921246817607065722920255015580233375644739020464559408427687379144317956396330328265021707198419240377283928155918991186664388070259045113489962370185260841887013928770832382992936403653680396786916178711138466769775706934907863336941952853865582665359122271575869615200799435851210799289987956804199876712282614150543898039246330049346127658242808539827607300901251707265708669444015641824855289398758711148255458838439583084671238278687006551652423782964958834690012175540309770036182816059145999008551166229322108546890390343395357244384902413837825026721439518029277353579014198554623501361509542635667326880645592301633056758512785425700015512604671833619270861217297349386742055818848635845524505585006101311852567430995124207979987356418367429195577180787774337628147250167997055264301654801623103822909087057693771451392247778117878549258351578051483700601861736408266994764129998994413792319047374082970176889351659411562330298092184261589731435352750442467016454607869428900228485241608101809858499345656678396664622468407217239410030364385108830519739858723058734436381019258213619466390848990652421564762451501036093856275286553168285076316775093152741891206311638046640678800560249738031946428689481246049767405866729113144504019006633484277981146372988686208742024654341311762414475662025771956271562959966759070830334508573880968931327122447693874835589512616583194521939712942032194580270211661253492103964889090788949634061940812411460486068768952756788604684600363533672191855852838461389693917905752952022658491651483122899257520568667237480181130859208706662117271727440898166574702460741350096203944939002120135218050394611123053682010159644843239060393619697042112912995621817700092617016220272993477845738341928281318906292444553546248639987351526723183547542474144508231774411320706869077355572403420231312946822180422092688281964869573896033267941535362433939282942663275273924393003875437973677703832348970201553206549637170467551864319925354206696811912623924657554151629341726992573474049245032488043642642023143242200729983993392953902728926673412039013157837346389112922455248615666643035770888849181728377223741784215181265127712788361)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [7626272543584205171144834403314282843413864772810157204994,19797741476888418943878138688873987,1306838495002627783660961901197088123168260,10973262587139491819096032550291913697477961223,1393958760278190457589279126334011709203976,27451890063097732703753,2080038451905889829185634858384307138799114,3109777922941762106782305297931,127614975154847317939380184832885925390,15577900838654786720336648629003791,473927257325489637652702737,479971886423562783526233618,470300479866645750128584211,478762960676014545556219415,475136183217170658032100889,3922026174300831204135430170138,15577940457572337426774320805455387,127614488228418078286394785477276640796,15700770051611886245980391699095934060528150046,15577940472081513693895267054528031,478762960982228530670446112,124236203236469011258548389870538270104617715115554,16815807311539066509496390073002473296994543140,1065633463011266193284556660402461023484152852896687653,17663899903462152412705524966457129198620157478,127614488228443470303939665923268060713,10519624119623435400081631005080063346591539245611714422315,9244587835104583728328996034019015050939442744123271554605,127616192158830149749253019072460203567,4040868419843187223391062992432,127614975214273275823504801724095735345,127614487970920505485937615154801190450,127613190015554162245758587489891788341,127615056294389252417695153436982519350,696982702843813119293798148591810379392571,2535607094258431808755455010367,166170051821054269872063601293450552898,4233205324113156694612283079777317688325033826695833053739838184793673,127614163769323025087539018849110140495,127614163670260012813214046738741012049,3922026174891271129682211677779,34805288373654612761776108930770516,3109834742898240070094595466838,10385851581423638838244436716856923,127614163452351130285776161856374842976,75110144357079076757814538012160075365,18174940685104464811816303836046950,305894244640820340917937767,4090256657201417730233872262760,20771653705709264943968912407668330,20771693319792293558123100946703980,309522350427393520863946349,1045414564497419437977711196818509964846703,424361298036628334422664816,127615948720404558945980304582896526962,3723878398533602470351252268659,20771653705711035759335793118684788,2535592586705766480248910161525,232140616978440181561402998,2535609513438290645730796742263,270827720638989863851304569,30992789678531565426005931521189499,309522645521207120807569024,170161387157184804940478817228186461827,3783299521305050683868794791556,2436561008569273250905637693062,1045417888459884459773189443845647444878983,2535602259293131206176607086218,128620708262804572127071368798993837780650192316044,278084522940520854758368909,33945864616762796942992,270827720116697672877876881,309522350427345136446744210,421299992073396600082393476570292032999358401153931754076011144851,379611415068972046080714388,461828406966557793710745237,2416734624242041517306731406998,3070233959382329738054484141719,1198439605763145944131210880664,170161874024150608384879459782734390937,10304672444756324963756817030620826,20528215268028023045654385540900508,253908023169185268706937721962045548189,64474454428919628852693996208845956766,21371462704820465409782526517331790131072771262188796267317768396618622806010589128351,11419359166850369176427514464067852126655882913,93547390294859492833900419698903071098398640973475,93181881081058901749394123875707219653811752674985,291380788206617160766236330,2535609513881102610678624528044,3070244840157428127490381031086,8564041554221220044535955786686625360882411184,25475914806526223793726146133698225,73112570400034631041100810131044083378,11419359170842272489374579214503609229007824565,5174360963117194438887455758878790776087783097,14929656102436279525083733486216900,2535609513880958460305370588869,7601752612737607811669547053758627838434506500152254080712,20528284597506073771256902223308489,168167139366743213669606384996032980685,2505885651211868306681233516239,2535602259293131199579537319632,127614163670274521694351237299176613586,499301269460948690666628819,3783299521305122719464814520021,31731660751601301825240,21203796048306815705320464956423078084885032465119685685798281338168452832,4103816290599479792122311665905450514641626849,455773741704693684087203554,16771870052986848982499217930693102550410667747,309522645683327904588474084,85080896194686101006411829217623582439,380830377250542619678713576,64474454428924465145944010310200108778,814208412891843381214116496118293727092057702760982255,187015879598222765048284277311987415208351270159558691938837857045863802345946784316565232,1045415228786770024967177528339893042947825,14050111999966381715236237859570050078838499064,30505942512520507678364206554195705,8337613895966822371846234241657208930435268753062252553981,309521760131561158234908414,44215688136759866504015519852659247856565772494592,162183098000445253270765571251292350211,19797741455132477205904000393684740,1881896165367455693405659703045,33059303885329165887241,34535655960184314308362,19311171596153290128352622249682701,2535602258997929216025653159695,33945864616762796943122,249914985616125778837641376060657116949,2446464529326170044689982727961,164179455290242274341624777404026201887,1045415227650875848116738128591221675927328,93547390311206340348725438267994816605039126554405,850126277130914881896612023194734628237969880559200040,2515792794171035066521210890025,276872350151616307126085419,20771693323419513666771573321017134,20771633898668046550527693212133168,36750364191117461694259,1143455502731183454441371067261949032744701708780644149,927948316315483573909057845261579352441202324832495414,232140471296223759107630903,11151418072988406517490086000481500465350059832,1350402616257228844494746285356974880499516,2525696308434317616601450882878,93547479546854244048882844978478676731348309124930,305893801954967178574833479,2535592586705766442863904204616,162183098000440417124458994789687240521,2505885652983044014312990746442,170161711675738470008826186249256576843,2416750342048872217334233081677,2535602258997929242413932226382,23041778044314926414897535674623823,93547390294838224374671480529632217165713063716688,34536232493511633545041,8564041554220570829142302652349755406967547730,2466254643222392087803586422611,19797533476369140695613616439699287,127614488258160077204052438973808289624,20771693319792145966167121294960473,19797533476369583633679352491681628,1045415228786770024964078385263516754454365,766340221295314737400460105480525547018936022243125122,2535607094701099623331908986755,11419364617353984742648821194998327464301700996,14814629076892358692970454479727413853843315998568893264823266516125860797523298265006,8544979008233289311070533199838696483982194641927291929895955430537228481661135015794789579663359]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 123840174514442794285427686074943018509223469847914643750241324631889093174127561262468799855851764275334787678979552326239767236969673447301916350684741392333145293114149533433132322445545397729828385195841362800974418815225655331897352019642085001849618519222696970486712078538712224923499871909753864035941444330436287956421679603782506668858856473711952468614863570976233514721827439399633682566142331565640296993960206423967832933507011536681574012495010985203093690383871441966533042405668348214272446987018219030392824050929766799180950225878119077768123590024731862256092236593654338058095441173818266603050408029390623613706756927533187082355871978367141897708820941707801039923420245668953733675835681338610549911810711417062571003927621287792985064101859120921220543771149619271525329274723271003017458993874356630161987580582209000212643764368114092260276151386059910073054075623303214359090353300665555569393634690919223985991821026766610879817009607791574564233225364522104434554404539868677242281020118755495357384808620516749149171017919825621271929998716383511572192612454374128416628902825259397256522708102121726724092515614088307174322906991146807983965196312675055051018993055604365608846929881283498625349049365289195642060864404971600553691360371225318446228062937833557066671510355471501788684311668209523044226693828138584986292789322718444724590459451320247873382705482419333915889994768128694040607322693499387215052801914970730489028692273553726998675838368866645019846509355352232168794559732564318227157109531449522821315571406422718764376719503717716498529564925669107987600694681980291228659110294900280061761249373505512543212669865018288977324419845141817015158290206050382550746367952241002626553027151103931989898208478570729789929086158960671994333125377106432413494208557248144367850746810772517181940598957335190589406050773759684732609047467726273614284943173802788046104281554233079096578936884933662971546367373753439673044521949774041242911983302959525101157026406523569643717349351027507334952768204570100387720793316664728207067727962512212715034070342565671967594892682058672495733990134618121263429942909041708248477022545214114883261322277561731083814515443637788811065922827596136784547525158738314958309992267004690262838545311394738619779170375373662702830482631971353131231173010789464250106477279363302973853636177640409061748520847681111755716803342038176857889576927999866172026814829520072918246693009967603034075793379188871531895564825859054651559968836135569440330838602915487929408862552766305188797094848568356868030585756007263021725390027589708191309501882715072697972519379948461944197612581968154352485755926908344240618560525750036652356035394580755044820826897200452555535873574749002492622755408603201705038427538215281014754131269691539880964753369305236347779774336142549027743936798808189968751102187308744785885963313138089976264049421238597426427406933794754727023616159548887391439657892836354435819781519414354654548106912640663134583494172578825428930166289233844505900653864416139632445552500625466110111824202522959301543689524726076958075140685200603228247984775560702334414130101907906373216612807178671314211733113475097178350928534656883573964594009044080773932538046661205723758954602905405267562687877779536863264648274140149119851280194079388813914043749285175796634692112128013630591863734187162572761892330716272378041163811377009332400361782067303631148400542432265453271619013447373576791637636908423965739566751937874084665272792279224001214310556648826869552072748243846396153467505815059320214017266)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [51428221688637180549403190755874567466091319060943444311451678,27452034149688306280481,2535607094701117602550878447650,8729669331911652763753466177307443142392027356061350504484,1393956765138023519500501265801823294072871,2387026481888719408321318103080,2278081712621916259063003359273,1219719562930948034764309080835206035482669,305895277352188717333227566,29856974723799011426673701659519023,1143455502731183454441776784789545631528675838464567344,305893211515041631793326130,766340952447829961266191959801710271881834356006725688,309522645683363088961087545,309522645683385090199988283,1344958098549119567596820428321615412996156,20284846164660239679069400882587709,51428221706615114286644031027101342555106375182041733093828671,2505873561363520493809108527168,127614975154844898021453400141305456705,2317700629729882789383269001282,2268163682245922360590442965059,28337117550850982717508,2466254644403037800105506777160,3109815400085126236027799709769,170161711735163217491265561824960981066,1393964742047491035579119803715433490819148,127613189946229520045777292095541127246,1328614574347375814909092237896666904012880,34805427035030336991898036299475025,301056475002731210129549395,28883300214535773545715045990049876,8564145017343892426934396713643203384258799701,15577940461200443051191518370637910,1822459324789465032249819310167,231612120033273667285111696877655185344593780841768212080212165400430660986997,3451289535065804437193743261583467890669244267893951944737657151465595,15543226267688883755296888296935879755538886017279793019507384422759629576861740083379,757357466723288432704361612388298419955315153907493059,2387030109404047977767654926532,10750124440136265792552397044748299214815799499,2297839181092961379203284510925,10304662541230402149902887970318555,71783180135056067456534819369097537757,272037975092747905303881952,1383035159821081902130647803398624713189602,658851136813345981480094502488827190978806,15543241093599655513848234938695725646892591823798708212858215098711406454902639995137,421299992073315781233789176183225572092034252571421499368366057731,308312538623541226846038276,170161873994443674810379488980409264389,3451289535065387547518601783568935229018248708926445091239605385570748,231612120033273667285111696878750731649747690656483668037279993925781995563502,994179996556170798687491009513419194729276181218295688916124641158975393534852708918681840127]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 466904723374238540347905096814924041328422632001377237737781170955110732575030234676012990786114027142884649697532214243889148077086706499339091125723729907982465486250163410033494285906250449257451626773400294808925312138768177375951470752151379487342940212558009280738125705580819299371571788137765820686963865715561085063235317864195613779758700416855304487286822605330388096679103077439714495950890248000361640420811339121452203997308338718902470907842427111133188690276111677306783957890752532594837148075870897157779415974190085722338984484935075009424515158908282138881274234577994573095653011240358523567166932388326331930711589156497142343732944731845300326078848319645238959804987749913841647411106575717244877173055055219248069663648078040783441201964328212049902402095208941700579374146759782085087290798323842630220368338762557453923329292641943170408751665222243751941164250624676731799563795051512523456405020825098457964642547186086053230946466527209933412747405477715487203140868392767623309073061498763842200166619899950199491354482275949604978639009606973244206335543552466044933910486833247776560259829172950423965693455000119875201851167754307060188785874222253065477533885317687174808618677544221838071752000681888219606582260779463282805154805204056504633410862091323852632325462271054703504870311166215647189223021180139651035146805312570917629183094794362173976306461552499503959269207716335401841020819375690832640358927660892687324776131787950968447237951124993465352978364624974875610479756773742331195878888698199802427340195910936031489338049997796510359177219804507358951638457110088757290156252786896241637581391113077702678863500957513992820245077581231521665274505763015622047786873687861095374230553692609027080120365347642222362461534107883261405920132687583248763863356640032167982599393261889917949877190522587264996430682501839766480792057262243585893997950481046073597931900875343396458720674534924556767946812128470345104669484983099850697915091103510571768277308438821462184978783346030400955375628776673437440778262935815686016104195171651125454213568261244579988626473109055085266851108660220650502642691218973161769169882394390077312120006317119197055238772919735388368245655162893574295527632078305207618164841604775899548859603398701914652691949006704510062840792179174052333076952392673588854299865255387428190265149657164181866075919823912222844113201435888998140847624792989670326751706313880036352010094724317067528998696345184797768971161708378665454385081024641162000027934431432718218538526405574012696187770536271065950121492794272019909984269836786952278371619940469022177967832165034925446557929058892566682423296985758203224799271861842867850348955475691915031810556711699639178658867235058330874223391276995170497732488666812182057618310787729228411508537799798788476879973628894364636628898903035333592969281433587810249175987135591840143706258188732992183586715378369312786815151249931389292759747149)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [37635411622863194139307,2535609513881012503499825982125,4090256657201417734630576597684,6277859092851218339673604925536743239841167351517247613937,1045427858481307711296718567406825912085490,162184396074655050831618298210334813171,37635807906655520173044,1328614574915491267409345690714395243457527,162185370066125327062785836501350493179,28337477783860356852732,11419364617353985178449655680463067857784155135]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 284460976173662608696182379022887551883311960544967404466167051697303463486177962792675640657960299449545337384026469909538724466268203369954140777840979644721995632294223414736460276523989418301390389704347999404128664107491702395633924545813058623429496656738101673533386397986023280009386092894979654498062893534606999662958428726533472982325023468703825447656319395408356910045769594461893368312267343433544881972451492495476714148294102252253436353477452154549507206795216642063051763235488815826851908221970040744127599110811074113846459858673493667004330654326483176635551968442252919537563061070258098266273770571799117512356180162067858638486887664558117649682655404627349905881172660173922873330030728684418985039756397669444656185796084913469181459516377051495901685609152237674563136684590662549144671999858282290907754726898530426853687025248131303429056031626425959461398894179027126410106283669564672602835489903715072277647702346348342271198672861179611640512363340567808467096797324836035419489930135263550037358620030104292890027768955539641722774727508302194327502647457702159778778853606919848003586928825243880368820787604946632467302894200542723902582540232335383294213638061876448737562931228554838234982913739045015946907937620665289692115809144170431742898137733553310935973846346754542009725412292188674345736147306230067616979094983131494802519283176926198684291200840063022698737205871665216744022602358502534129526992511681232122035780934639570328969345924000256164265100358041305549940156311397815686115511418909456137221459311348306306158910953071752926846539056369027697298736453395143290430841143018262657314563145892573043378031014696749537593903729331853245888334559662865699771230583468710883401311471501445729531198624813234629836688163449670980784254580501182120734475968965280126509696941817586334916463725700130436528797381229277837630182920991023611818590962317139800496006282517939126420059351757363681060607388630218726230811205721042956557142675527232474813456044802104935241770716370248018204411549834265070542482114666447793733871660162474851747395859975788513822767099094485547992662537403376641090129265482967084493161037068502145176842237386981869500804762771023049428262492150088153581640292673976462689524777414710480819805698899371905255491552252545424838660394511926764728780755851656768153054846107170863749927192925145685104585840106676448231865233835198823654708065997444294606151769396364965020065610747866564548722896428882336557441462405781864124358174014538600437215930918373443689022137421963547770840154450351014406975792748725604874235862697964811007897650066057231952851793197550885591830914335186896856781220233847695781440159909167603452038831086654786779361662805002181390697967587259069236473)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [21203890422930093482949691335114156016521585433644731419516522526130383909,500954137036069310561805299013702625373223,4209129131350365186308995197993,696982703330749430288230435271213846015022,85080896402675740247773828800002206769,2773112635984218767575747275827,93547390294838224374671480529630613831466208734260,20528155833606477321852210735230005,301056475002685020172201014,3783299521304600310704133352503,2535607094258197599580035001400,301056917670499597967961151,270832296386564773354941514,307103760846235939496799317,307103760558005563345087574,149556162207236700313818019885481995351,170161711675738468237722624173541436506,11419359166851910748533602184417104213885332575,2416691098189592370070018862176,2535592586705766480247299550305,291385511113582564570311778,31141382964436661775459,1393956766030548583309242237247358872071274,62478746394136387097333625545495719020,11062215086874450453636130345384943965616778351,169496124023136533399024183695038753908,17526121473371511968435389931465847,143573987278221692486536657732689767544,127614488327484718075958299018947341436,500954137036049498683407419134532070321283,301056475146855194298428550,170161873994417072833943271585253174408,170161305839356538904511919130093038729,162184964378319172772461361541666581643,278086146560290307428068492,15416493386689754228425211498802317,127614488337388239718406914531939396750,168167707422769757367352431100207049874,37635519740046482910355,2317695794469416295812518915220,10385851581424229206165167360879765,11419359166853939355964118993242548166002224280,1377625205692310888781762750324126901087388,2416734624242041517315589778589,162183098000436789904368345338230090910,20771653705706903688663286474091679,57051008714803049815518701918399736973917774396166140147936417,2515726301037292877067958856866,127614163670260012812997849763612896422,281713513864487812422708392,10385792145795528820441601459137705,10385792183277394244725372342643882,19797899911457505734579183186619565,138255290126095239829295029126491548849,19797899945311118176718737043893428,30993423575167157947656521119706294,11419370059877770491264421707034487379055357114,170161387157184809810617472643763547323,25475914766627096899858909533482172,2535592585820304750312342203581,1045471064151890058146764542398777581677760,305892768721132865795927233,1393956766030548583308651545085048317291717,11151712112845665367448994356736367393067904201,42187652779279722356860137031787287913926141520042285142401819402342018256,658863766021016652439493640068185622981842,62273557403547579319424927641579332016080014461512008640670932,162185370026511245805869840486692302037,256944620407258254342192065620479709308863135085209582902617898995761222855897,309522645737428285728435418,20771693319792293269831157240835294,15577900838656557824017485021883615,25151356591633120091309050243624161,37340732067866298297570,257529537037775644066327779,168167545163448192142594503310608575717,170161711735163219262189078873775287689,170161711735163218524589545102546709898,2535602258997713005854774832524,766340221518605340205011750204477494423305409436495247,4697654129892295108057794167943466369132540698368754471204958743108973076415693256439589592329653725841632710,13600223843580706381104276398234056526375482285597996402334993890421669026312120741339,679631951825651350890451790326660275933890756906745930646935088614,139581970548240167778537205173176538089241284914663,11329998260475308545347343552521322569711529448,332936935110038033632688051264603108737503101719607765834882479797311552597494,9991888214350968814119713547621922381224422905,53515653403617798275469001395207831759226288449171691352775506132128759024341931590443688641406775000736249720319]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 46055101079205562619574528949039663078782694152112862100233710170560185692556058462523218530330005392255200411004041825022606371937532271516974956047936875082368946187547162145339531272933645250337938711881895358903809094730304572812957837766457200071368449384489006750047543799557879855255617599461171268588419619621362588643863525191603263053129432850543902246671395125190138701156606543413200416386254501914311067745564446310565354897188410129699586574622912500957005194253457874993210792791855306322719408046211381698235455914334428947428510198909382622399581486694305381993645045225549422020316200114786348670410148151646968167568103495491908756477322912957456435565457106339060544525137389509293246133206364677125184256284399649604545225261969837560815574322736973295605920094095788755022547735729869979886616389593550864446220490667925589665788046607320223021434985534313616841710293270010243559246909029756099179865170294457660758762320203956552049996711719361871335388220148504627430682639688546928322591521947705350791147847011410382568255679647211662525623275826066098985169484573392759276706969169985730490902157472540687066000728426249731659526648273114050548336335821718295811006014908433899703650304487480780176097753567509698518827576438318814991945599080603381170066492209176152254548670693189960430886227361378816093764499958608166382610381931062413881058782298503843156295959246726154408427201864272272017749654692651501187603005477730092659727425503616741033814879158877909087047297682003590291715583419576728551142784469588163887990649813537448559730262502365411531111348306702200391438405725666588462771500155093634312752335227075460573239775871910895664413077194404815114070980309610654841696881226227954821655019799209238766501123483945982115295952954328830108506197867621119599068947712109574834238459992622138831971554284353456771679029700593371140974310988256652013779272417099788192962685363382078788010257166690534918483761125043549039492924191308868283947675821917953230661393947184055092965745724632736026669570430684145540627275071232107102203049454439117731056707306636730010697406547542593959009331402645286814105276683419449104331075249603253830685973111797073820603963229798840662162156308368870394512116748490894260399487610539938653579510425602673143906017413048817586148838448029166335435674794098407696318030527619241646636747425462486666197608012964016291687823747659244946407811679427375611837347842131266175173215082654801058449990572009210476902245546636990765236472040860055268283833756757729729513642088176429847509361065768036370720289768211010516200088503443903818104679884752349542473464680224401658962976088706161696513708941000054234219400046324947299930786875371230523596277673693163861234347917012741051762262275101107510578397873338246224089254556592097926551968652145495461378984608679212978686083649660640502197816848783988418925806172949576283811369550342511802103980548184995453412405543550242739391757647579656813644844667228155131257918689626384181184776288874783540109139601636383022035307483918242818740685414268851757467419445290599638069597235026874996099021972256638984658877361753407268949505252652)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [28558900489821015503961362915044898,10883809126617787026114881788315621924576177701,1219699624023916409071173391831347541880487,93547390322095374467543279684065331692614219378423,170161711675738470008754174835780759288,282921849910806418164821753,9367540694089609620109316555130644575476742916717775990522,1901694739825431200318865026811,2525699944805182400079638376188,354243600498979842289708799,15879176005888971586295312685904954575046323975,1017742976913154140230028409832748873466543948869807880,272039156062756743654944521,252695752418821783437717258,170161874024150607647514108777168121611,2367224277700905151633784057612,20771544752475598870049586455523086,19311191453972050033440985976942351,20771544757314843923370255388258064,20771544757311302148508103154347793,20771524945434970303965188069535506,20771544757314844211635815912058643,308311357635548745169907476,308311358410205264472977173,305893211623070826770738966,308311358338147670435049239,281713809678976314161245976,1393964742047164206106874306113662872727321,305893211514984435713847066,281713809012392991775534875,232139881108508578425089820,281709381793815301483147037,281713514026667976542924574,252695162123011424732065567,252695752581054724116066080,272039155990699149617016609,170161387157165462127364893001437687586,272039155828466208938667811,288968249373813897068293924,288967659384281298372669221,288968249680091657078320934,232139881108455801866956583,232139881000369410810064680,20690395310649797412246706624409385,170161873845864266939069920896295644970,168167139396458612234195316387071668011,11419277493768641779502618823756221705795677996,11419310162205418753475464514150652878918790957,2525681811507679480064008793902,170159439827960020023282948350639353647,20528145885351184752044725353066288,20771713111114525105770312188833585,18256070323517890667673397472800563,34979134528229899415348,170160494612300657682253632730604515125,11419277493767992544310385032617174372125257527,20771713100229321996097088110210872,170159439808144518242739642991279877945,170161873717078596493156857037253750586,75532365888374812368782895631899865622776262112719724546371387,162184964348568713439849489728708554556,170161873984536520929443082042964193085,51428270755451886181422614536094513579860275809799635062402878,305893211316826052109545279,1263255766827695813455123735332400299159360,170161711735163217490797178647220334401,20771713103856099454940975634329410,16308959019703579126715502542466883,170160332352994814249219490052401278788,170159439808130009804162217988629475141,20528215253519584936564141585772358,20771713096605939044442722176872263,20771693319791407447804433989119816,20771713129249887653122488771030857,1393964742047530683511923432979434798329674,305893211316826052109545291,168167139366744419496174810464482504524,162184639830051325887412729750126341965,168167139366744422595588153395411693390,6277865082452623075359752651700109625896469896566115675983,170161711616302834371581934843662970704,11419206705730752618904156228476586174057557841,307103759981406268281597779,170161711675719123653685288430693527380,170161874024127635990401654025718083413,757357466366253280307081752089332051116337114344599382,170160494612300657682253632730604515160,1393953442635971234255861840186426110521177,162184964348595311136460916043357892442,281711300255198967276515163,170161711487544981027399942411187662684,169495556076045085348041157577925472093,163513867845643279289289134292768665438,11419370059877040304705600118988374290326368095,1393953442635971229416911646538361355644768,20771713137711778094614534288322401,20771693319788160820847461108035426,170161711735163216163099988497472171875,766340221518605307638114547171863198090639593016569700,162184639830041654480621563963454271333,1393946130421413306309956414137721289715558,170161711735163217491301647797658333031,421300394028661863656048586612110686285679107476259571517094801344,33426609495446348273482194546896833,6253339166391936069246169331204483358473538700384485257158,21156363475812148520480314495469297284445579599629024646489499135812552322798579335108517357359391111474464645472922463285247]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 180950449010617357948702822635963884640146729357200335582494820652055330298798842394296146939700632986119804871430225532863871933691215545463402069082504030987448535788882855931841587976162970006882151446979062362144346233219347493016120411034125547575393051587247427259161884166173153880198118756975141646001121857586088863766959973988016335364166528257573994984404605496226993725276544689210654699083901964846451264952036788722321635613939513494171057539453133200228039090930432386196254068358474995458072257713507020927188535956691593786716493574083986589697292954467628648880964332862889502573827104021742535311321095618510222887044795907125882028578477234500332893044263318460598371350776389484210823410113628824385516559417137131341252588756692063175631650710384017604591563321181208840386476693236110217976297402307123816962168108128316991512384629858964788116956485168838884703571959291650438508967788882274960061852733901313606768613253524426212875885984622755230318021359624712062032518758052771299970618473713974766368480352775377965676862887409948185465719675112729824793528969742754280321718055964153976188163468434394023557087379441907540314760657164784267470221083591627111590320003961632688442925967039831295273241061824715737435269749550363817310929278061901475060612773229583339640300280311198019492821887594105989114408151158612562571454742489620774482190518981581881330524546075249487999982553124795582349474557553887944284326926088813922808161739312331313263129257386599601565578679580618009301824049826674580008360095541703520843773178637630109913152669863142801558127971961858555451687981188481359287556681117035012135230826105541248898663082696994471649084997805206232237037469717514210588713083003273251740274366423132884475584811842355759454919532214414611104703613325949258038971138882484748743337751473737543498055168089479996050479771324741390002212801572334869250608476385767066194155498574347241300493627609841959748444247704739878866120399373288243583521139224364991625891484954391940617500907031863145830644367004947284717540000329707267106890556447996767420769710470269480284217719542830853913037802625566191130268867343510819291917656816008849922792174378724047768136069909143731544280512332958884329800127652032382179154460733216043323453813244813723835437961197353589716658082072096202211931543775166688667690409638032439918783879164184384932226162190131546107012922974483445039710300665580166445416042070638090593586794057061072194192747454965400328328811864400936340616122621517029623453765087078426708871398906319399708775901021301868261637177509070342915508110503097672331420366686418543506811334323549738693346017513790732867266042531764234491473275187686994301746597441300372702336722274573039782218811274527379078823062049346176546623144584264450288904060761180544863311436340634655811845043395808931772814101696532118289841801436429155740501690059744421878178233346615938873489040953920641996736207749369029748642193136524620737227229826891629068793843130774914576644369579206718519222771572721648927744556338054300625126185698817234646252629009392275867115190863791808601120154160966440710814212641999310339277173030105629782772432555612704285076751620)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [51428270755451887653326243482923667759482312924266721922953258,6277865082452622824880690250829627756736860606686313754671,281713514260855157166190641,51428270755452619251573226478546607440212936790504376554663990,8544987157869346513080275931481940921978689126222327977233143429916152116465149281003089966182492,1393966072005901163907340401933569266561355,51428270755451886538288988873385841341853354651115961346601293,51428270755451886181422614534796310583186591797071136385053172,231612341010562100264225060939328614677344355011039182353638888201198744023543,2582563900855975161191444974353007102496361693120361953281754149166175936591717662782789272251059792091967120441950908927]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 220017206332814550940481297021330604804512498096075774672494930691695334899283713751631176315679800586050261151699519790751397087481522675763730071095539993802455945878567038035417404933394087235231942703797686997049425709329217775939992588575321682550794831352435290746655015048191855783871920111677570934964890216256524512675904728582822090114483948556829785734188943487218069130080065193935362894757071877827938534574401710269403806841997851317094025604252399708487426794842724977577436548370913178674069796071349428380206761005549221857294696879494764325562802331224167220344394585948669479698920519494844095856783342156518320396493652259127633863067975085438438090198969853090702696134258872120862588453210469327589747574426465671053110813745841993270841901581816021368815065157978593190450948904775557177679949314535890553208975885474801139215977060910146634021524766611662940805019602291369169602444409679251357479806254289580118719085401410446546438977197114815593823992937845057316392210190056901422979676502458637453068998010320807170824053730361817601166031137718097243387534882922445403395115400404583845436707280915479572073340430915025225754431429932926709195462825445075197771757124964929844632049973568713674069698147783265228807690038263238347244990010843685833969188468415984443058510432404779820345009573485277816806152480394662617047895485689913038225894047327760369339372956828033585748782094726628567025909422045107684800832031074358335457789001627925686681774822728031807852488178585431265339440713335362465076043130439712323495537974785430179069155433279423658271721757515733014592384017723335069228753740075106928097551331363336318253582916126202684776550274257195051026841754148057657744632881145405647310905298667288377563248006268692731604776397732337434682392740264518343310250859777658358739577687370144277501194814031833249935268685632641601246855503568546188010458708561743494759153771982735732141356501047034858371675854730711592810384197930970167582169964446461510854018666184376934518583795274037497772397967064751309198738156285617917662188997047909075773078924936827349897995300395769374036363275682697304308347256289138005432642263414452868754236515489786677533637395783113777435283489461014427111315902966123270729535187255675542714624361422918504048328104257224708027797293248987801274995719940779858310936993893659671338789134175902119247741040042726997298204420990431090682241557901391381981989995644505623173504137912194049613286560372756661697253877044891798547079918655848137846808024439393036902667900505983598369828254768180331676971502348150782660239064710497148211410804271724860597949536912280475137088651139685293386059444841719576864487888602509433980538204761830448806647354127304700315211118554003457054715136916157946157474732574840)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [170161711735163216900501368288514683449,1393964742534457083734110066594524107387451,232135010050949497161691777,1328616569487701233505252158358749165138624,11151712112845908795969853706225105007651336898,11419359170842272449765334398537685094067352261,305894244352561382026785689,170161711675713079762114695865428882367,93547479546854240072975907487118657635796644705278,305893210848275765781345279]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 843635989939988324155815017023652497193518951632176297628741570097683312773980337209753645238282010814276223876218578007380166872546332543203522874324767587533691504094804653502928272477024240996228802604381153873971213989734253955252693867699189468816517372938840637311800704698725676573384786750332015829939701589558583688068624774857363283262101300770784169091505937773468071544828280378457735206002250378027831472712657706990668807103554954104957709277799464274943896621106143024390861985895178189077872987627553287578438283252388551700162803483119860418898924126003891220650070737179888391692113809862419439163564627144454016859754162189053208627075106679972441872296757950176631432517843549965988572524372210351770856217200089586838534313362682918759512425343295233653906071234997652857460337925729110938218900595603734569479550303444544419892373980067047705154322538218950728866915655893815506753486461594004844407840661875439490789476143824038705034154699632355064930127105577049142531075153914743754771600402440974305739442982053778823036189382419997797710425643133893891048472140896587657891545488049639523831741750424428558868093869230704959142011206417871201470609519602166968120569400316090059509654610724135765378670510878840177120602113725130491187980862876828542359114895092118107905330013702214362793573794082829266630587865014714198658224606907614764215982368124665631797992985125728710671993755210997204674444644929862873979992083089798647437484839847173824249711827315929760760276671677637901870756883260318625123237850380417364987551449582583420994280730752538684476612289208016840368599193322739959819742025886985231763754165595287548981792708347225748077920447868347888849265192261487510295938863306591200635526401102729422388251573606180514774255307851962660781367938973870166534976623535689054979029907558836343897029877083642326877845487506166761617943547177742512632954035026933527698103562917451009575763844002369948719767384283715489705076586603117265999937865543808552660873886921490806887732110053228175295383244788913133418165876107539019558408004782706958936754365225192500590378515723741074408765825188917980697156309392267460404975659977024470756488413672601641897460428636012626749545352401844824858578732779591553217359840314661973359313360868873870475141661461392847376262192097749144060564951238542058296440683712618288480194766214026083791771919568529146566725667897046963595585755587577236255652127401981616534776997352700844253809766132763212708572084888612320363416057465396752262200009696292485388680186680405278306195362324508151981475926157730707880210339927171589474199435744452717181862765411976636343810433545553618230677400440928704481649203821097788085306860020182919702800864720217500709088389864082559053005305314362417600020292829553678523250599349615387863527753142808)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3451292827882847083797609620201393291626807884489543862430731850396685,1377629859207339766755326066867068328752147,162184964378319172034213272031303054358,162183098000440417124458964003361666075,50222846515955881046951906109259184119107172613918930361136163,1328619228187190665770298213200332681393190,1361292982525135342608057955099587144332328,1393964742047530683515761202531269945078825,51428221688637180326390286277329883842740721802383636428665899,168167139366728703460519820296217179188,2773092081736095763897082098742,4169529558383587914401835103288,29856974740725743968921741038105657,3109858921414632362676747088954,20528284597506073771228313843414081,232140471170096582067500098,92451130273292455971986576570855997440861612815428,11419359170177658016057529258074366812927997000,5675562463371910885330828743310366780869556467627722062095379329496147,679661681748712648791999447360920920907974661875215911521201304661,170161711675723961423251284781994882142,170159439808148143691330319044497650783,80427705813112384330992875984885953632,9168718792378057743943612610032737,4248712981639218249496684770403,1361291652891471547695091394976155716039780,232139437827973541248021605,18256288239655006581368133509493863,169492148096383540700931621527205459055,1393964742047600019038588654174119393244273,421300394028661864753646832580757833585880269001062734079342851190,2047266339970030251603022412074330854536314,93547390316638231365113839723824003772848683103355,23041728536384761556603573106816125,166169078225778003523379631278706930818,34977999482592853144752,1393964740506008098660226650044201711973554,618761141774405250041750976363903188747071445174472268103955526835,170161711735163217491175489832413574325,36602375751213969355958,15577940469663661874506628298224823,11285516584037741601645410654084225324525040827,1377625205692241538749464027803337894147263,421299992073315781233789225185215880131447327069803921181667931399,231612120033326324033547742065567289942072142047086126997656642173683425523005,27941558641275031874382280567314193866815553693823054828238622514226312549,6277859092851218301561314729615951065499552905498131871225,19797533475160214785915977588946427,15543241093599433956996651669153014792001070399856410637068720122759754106275168695804,49820670490514111348947014259099704854839817252307004566713855]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 15385363206777691576054268317679626816829530690058842777669371325491742934049214245469230414005088305289596541358391605908258770532710195668976444762400565138543160409824992259369961692452288455366424121754929901130036652421336809517035770707188185635316227389149440055738980738644173438248516450973268854822990978632344927693447044771869270828452071999301129768243620202899352848401117281762942978867956438783561543893859488641051482162195290296276283833854601445234165674359301033370021742798005215668725757987156750042112901921617991437389485620965005593323440578064030123850830393697812500447257688008739319891344714777960819221005070714125215807129805140297213921943602472836502322606224898776222775565643670908868194525839505631557069769976872441878477890368831355376407641157986803299325578747841206731916586275444706282363376688030201397471106838051170830978730625677608230006127828124731651480077391307134724513078655665266172360171942943066230067938105467170969531412229543916698935426675278196300565955815737205619639542904777424872038672305053092871495663498633226640110387218035384301017113295282325500703545871784430728188018770614096721450032802795017893850452622972232199292641288448278653825062662096710182196213717669340721817967387663623817400524750836150657920529022953700389492186865019883034917362542594652490259380032696710909259727029796826086180890422506221864577454566923518011313700152742534701553429539571978206236360703668462966353219142835276446311869005215024247225193762595512800017124455162716028408567819314409534226276056979149277331184112347782447535529010834817962026774152526657338378316406794173099016815034195722063058228515143101462678143209073327126640055399516970861211856044010083201881998522563284270404107271748262631753154579758506341314444914218367204238902973210662346856746671528061603365818663780020731794436601779814535307528271878729998015117087007425255412774185597921155064671387514924419411221517289920823549575477396863185339114073186970165842234253462071733499743991855317498730538685510746204010127071790738367107413083557897684511658297709650261138615463760123783910445464756822526030715480999079533181085989851279251767680874430552886840209495089178806050118525571750376669482983178197179290233673056248306453192219732107774131514644629214831597517098705519379502180745968057714874516938995370768045174783083331783419049792613695118602244935882422279036480522659742786173043222971404263175392428572156031577176104116675485665948320649283683580177942577414384150985334852875817088560703516624745458469851366808936771346613556671639699745233259472226731142554822365899323895177350877602699843840535694055636553790878332344735462424650236536591103687102669610818546983971806796184616343801545101492614692663199933843985880649768479791664188678957911959855644630170495732103886557031044470282042981274106548981414902056373109937070995703122235005240743454169367501279196105444071757404612343270564762520510028438072904279282)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3451289535065117828300851714597701163891182798032696010698059263424056,6277859092852154987305496823993004467810045003713483814461,766340221295314737400460105472057900923076999287584332,2080038451824710703395553803012014609479248,33650320221073265669717,93547390294838224780329602719790716109663683655422,170160332353023828468890241152594228992,162184396332181639475113787487749682945,26288635814416709567525318417685325856192939962848029581567102345458925527754345461532,93547390294862818581554255880931778437223764997924,3451289535065412130304614182346127218197681002946571662245215612090350,2505894113102237712526885271535,57422857567403358168200578672127989486697774510625311360266828645634499867595329630238150223327950918446062548991]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 7815304350476938854730011489165604980336609672308598337656928086493757564933376501442079613176423216939056241741858423191316942918739407336749108970460931890632266147570276341724181086178736801673236476663032856441345060669664769023351215143393976115139814718771385074899644928537527879571140537882336076732794357822397239002312839845925602334726282764146235140230834476020982445411806731296063685930242038392875169156727047801449965221312035481127408375577014022741616164371969027605363624573548025623368628427416728462815927584716337155509446937374866696553216480402357462066886407248506249845088329801814062862579947601933156641196355678796176910092999141302711488888390862249265391971453972907440095838643472941087433932988493169923697229221932745488950649589506025468715858843723822070449143686617841728396907141960409696066137337503805049043670245119870543071106916747728272442345726540001198213716642813585858215895645803882848806135568916354017655324443816289919878578110807358489404773608004588618980993007119213100245298446596127290392466123675789826306305032782644357946379067257450149398829380389867987662037359044598683852419582010261850559819555501301459281298647166880631250396058930609432074317038472914295812087101410068786463244000298338197556716142979409742216726458293234446950328784012829604572666191445395904858814202873845704563175140305799025489325276330082429790962044056140618318502369546744843513115375220811438661379130865674232174824631006596361831176959927423336263357570871524947589863274691493537204723875991130297559402529176799192065532373329321072658772864659375652307761094629498856883819336080639491019778359579887305556645065590900730885321626649561542090362655241549002125357519852846574124074593148490051093552901302706143363906871463058164106438271545487090806378667449578451718827629764380666279123457055894300454862305641321396592601369334231162797849056354274322262073606342757517130108278560970157632523572031356978388206836876382293134875255868277272098618440429649872029486789519200049814291662959193549867638454990526629664549585861265341382158281659351022539529731583854011413221691789715998656640159723231178836671891393283955362166777128142993352987749324589072192409340366117208762199976705035667970704065674445678442448409441446792953776520926117428423266007895951257109939298182802577556913004102888052702031527719621392388320763550043455386205450275901609097620357739270373432322028630376126521254857507416165429934869566684178019761522030693647041177908524551853606259425585672626779881195142443055345381797980662614082513974961200520821056106060958023138573624356900268354161883645625380702291826810871301127463295032638367840024094279024628442128179336486692609409463808481277593398836798437200703195084224786895016073309819023285061206850721)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1393964742047530683511923649163212028393630,1045411241832870181740776446698096125163715,93547390294862818581554259510809425265178559133907,6277859092851218301561313431541725555740003951498780129493,6277859092851218301561313431541688079039595897994364238223,93547390294838224374671480529630613871051580291472,341072160795654106060278288899277109733396677880948198971789846487100864510385,2786652447526810246419045959274771141258655714072940414575492386845359005806541247,6277859092851218339673604925566496110974093696892748610036,11419359166850369186361264269719298424603326965,11419359166853046840776021140055846503755823606,1043088257476549381735678121007032576407201399468890229774405514418202649702335674036035795455]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 18395950655660497120972558732579499017466592251498424375319562551524153170139652961844656928632089694757943235111251923669214501166083482667766617591825890277845968556803726219555773203115862176835288591423482011662084244229290376035659351353972747176486985848123317114945000763716725889851630424103419279051472001247768372364140968418796095168987609086904502930687851493029620184559498507439462639571845254252770839411318512740807946363549401594000723215892092769789777518200096085640093645307078117725390790627699116122015579492087570748985768809858831716273315039091565835757902500539706460157213391767916589318635207395211313309835710062286893179231751879458744857755864933136366661059649112848446680574262349450934218289193899194890614100934749133293420930856738928438402428310098639476963277157072630530160117415073446660460743481646503870030454458992525279188052692109001416665492926312294912569337472916877135250954233853729818126559624202171382982222633734926394818622452144082011099135401018631291023405707325833093053642094967862400034599895653114407643661921422657720853339280010526483795934201552191401983394908642475784282973655652338232898478762146319821604379441473736258485043288423247865620001378393170266654067078502846083810979868597518769299111135949321680401624227565686017167736805684673592314975381168146426699640127449317083226808353372593994726808518388783945438944352136388840527809607413309360897306854777179307843925274695454930312729345122658586888503763185580466108631663045267125269813396985853996574780548069935473487975939305364129631491362734211716840771972010261019631619373256834782390585367993450198619016197419146833877269228637054382603574997073846990438793288683607838499949161177406090547454798439612096938269689104307033238349046867635338686469790916653618539479481719131129642183970706209053168032305290235266264099643189971403218343364813094732777354501705035853561581316713892291741411801074438300197513140353084718709993566341360728643710426603037268063894259545850231063420385243769192876265936418671878946021856326926498206618366553524428319118866994069057355951350174444155025025597612204558332377898393395102568403332039718031725243262326235366262290226352640416346880870632599329130120034082434335557869279434100395085882536007933443832658611432333278464002915668593421810630787654676697572001165688287765548738340821960548100381667531087905921928264406546386499106973404529600558388083312065770127237711879152532902110300870952979995957670985024090389826055367109270915456497952256275748088106643372138603912776048919996100571603002974442570680829859740916971650778759840749084959405914744601460260782083384516881691007023857543676287098347876807659436026449614052223554728702834338566388018324789578965009567994291043581393112780)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [766340221295314734077308768498738268584399025602476624,170161711675723959356621464566734076499,2505885650621572507310127463014,6277859092851218301561313431541706217058960789942924393414,5298146265578678008636311124963896026971077545375404061937048811912170,6277862089297269571191513769653347150668738066627796319212,25560342481970956131072732313861165457588468534647467562168193870010449752472116673535]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 650637248393184092973415240908284661180408396204731737151748701791731361542977007709937827685232097547294384925822572741729087178714417416991954894476838261812883007533093616833225905596290689270520642480612300457326426702553734646748111886766013379084022760711724127968522806614112966181418841997242759201016470805681056747970234079315765912752748991605919140907314061631181790371431290277401670068023982797605318230567908153122996550382066089375445952115826019139174728821409380976380995499016144716997309484719171280449024795808719508093796851399309378498777732631970142101019590441977804530706610426469299313888820349985083106278502250620220237464620379444752491489434903851407182690654178341764626949328328585311086660935927304705138061634705040688302076409241145197275523750697682684074985405623784041241778885450454487022498671098715765956334441287197353392843835168059777258995926893609403001314916175973281114999253524702721322826386086760071725082644935976715161440571010728974650933817517943490194699137070260097899255930523567971117292547534115632034605701261353856251225985546594494222870986789107179080448974724389024189884512168870623534989669715164776529370918331894096339385803443452179872722477276145334602389191685597278045960804122965164386039291662465387395476044197274663823197796202051895960369208532033801255401487717400380189218700354543152116702662488995731281727123311031272917319835321394338188493832117607166043858834439876618700854350447990816966289832633760541515600200646363798737232617169648759277876406822230145980106724304041295168836024151018773679987339785898973661274531009738061387019936347126836845928741110789061734978865222885726916558859038434098435670635478596861844173190520027568657801685049060995571663664482401186365649671339411355697474543935158482446312100448509719387080969217973706158363520939301571196392861441090928164512469242394755768173811539034226842287461750628504162861138077435133179616740930264875213918750119705403482947434670148633168226834800277530117078249909205528829908103178185093152754689495101051403244684817225534927931380446260414270225208883526182881968071605736773460742739796649062148517974765385638979061450355818671305710151171971182428571334699153764051444265216066294074579121739787548445153758517134833287002418080491703873376313860680220058380683329095490594345422616147881546407304582229167331593071451316312350093976226280490565805241272680605364438097832402953804092445495187977836738921768502455203729578797403733763452999817081615966958428483271360537616858172601071528677264457255689964650697374513109781357169576521983559989145501764058444366367799937767122434675492219343435724292501810163188163471299078182204922178752251825162595751522166332648541724912465105161062892)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [231612230582620542775990726930661162523126474302420815963227384568163066625535]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 103190431942695093963340422548298780037874917355122053246458695115788612555686691056793751888021853192576948159552518159318258433038283109618532359595091301422853073113517611459593298556156247056450608072473884816856635107593790039337952159122343062813709179192225612647087510007561628625985687252010181813459827460843632608744438103099787898935585123067428199741229129496260623532377152925174194232057389603669173542873857712352684749987903687634533692902779558179211294991451553016501988699670968972147164879594882816938593420253984584969232870898093009340066541048061923138862270674749311534890103065871388781790484310481877634509785182637693116935157714031788530590464697437196055223920382057069410372123008042703429561467917470149598932118772677012401765132683513454099797778953153549765839048593317448951735008871580281993342669453730971209387988750800635361676303835122184922020456514449849299949242619864388489579383078899953702625058121663149284021449279298138379252237821513284412865593319574064550798178696187589900354722601408152259362412647444418398962027910277654869962047116108422895144681836111995450323002781642260197450823736273539791711891365718996932925272376795503145744191985977310866199472552181807640871464519755690767201182967588512554325467660648586077245849356225989614590138706036179206857568902928173816679267400381063893058363003350927478257215891724875376119093693682298063907451844036323531465675395592163577056606724741506681864419147781600203693266152631774193183016370461979221497443440602987439910217746510678207078890156166684153087064375091281987575265070915160152152154931507464824632133285657506086040699796035107780083019015108055151579694045984057766574686064534634714800826154908639046609409135093718486618425488676108255528662818313376909376906421595477485043305585598217473700872536043498134870589065066525577466251913902942875927770725944263570549063644122371791196076269062115421097531948097253812886262411870654506254677339740499332110294372596337818416858995257766620027022559083277041183188875629686082032911841764681528564062029630621793420709272134073333725074189041610016058171007276496297362094115457791844713983015829319444215613236617513814659984134987440451711058531990623640933196962869954535693174974925696020835102750056801451705480404963098501240845954985717867793295128680846626139947158153782685187966854309659830130070421854393093069385920444935777289665725926961129467523196974052369269634390175918451435031496914094131346545016733042550395722594667169011122191050904799256588291638532768978200624374825220992215182660392536080052690152770940539033437071503426688737601983962329725729218060538847697267003355541628135671549)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [757359659198811800651742100410656123921163614379064840,11419359166850369186361264713089674539973918217,11285516584037579342360115860732337792915357194,11419359166850369186361264269719298424603328011,1125496570611628649616803786381251746507487760875535891,93547390294838224374671476889276333376714339958293,62275127074130188216521869786860803079239072914136085516172823,86981799504612163702979536956606178093017943889503329830485529,766340221295314740059240625534135059207850270567349789,11419359166850369186361264268710439328829849119,766340221295456298188493733827391103147284403598573088,93547390294838224374671498663519331241165589495329,766340221295456298188169205339989068911011142755597858,766340221295314736735846107584440686362898346338598435,6277859092852645772503847271967122304182909668310771482149,93547390294838224374671476901083690746764327829030,766340221295472631742105938873637345128441128472722984,766340221295472631741781410386235310946211063158193706,510157840991274501869747157293963698825126485312692906534091275819,93547390294859492833910353446346206266362856128044,421299992073315784157104808297075582941015776173590265081422069294,421299992073387628654771110450763272281828191656999175432499543599,51428221688637180504801700358813321139493092629123877581930032,3451289536271130674800828326712676298404815827949488801891329701232177,421299992073363675373240044371219462586759058399713467302492945971,766340221295488985900780418582860542177867774345264692,231612120114242375581510557089179394732615219301841332311981808500047254306359,51428221688637180326390286277329873929542507438268092154560056,421299992073378641150006312817102192837999725070532994126083702329,51428221688637180549403190755874577326084253143646841617694291,3070218249840036750417498553940,10421496534985798134933612197788371383132596281660163636825,8729669328988292655387088811113500022273026849191076904540,3451289535064602891840188656457276637225957694485764567679597957529182,93547390294850852851937751493173898825919796002400,766340221295483540054168465613016895370516539804401249,309522350427382521453526626,51428221688649238562386483438466445117074145830226798928903780,1328589981033136986716290551832981931048550,256941970959166557822839995096591715618544365826945180178565548955294144806503,37044521275773773954664,36454928037952054378090,37340732041460302495340,36454639807575902666349,232141947360030813906288238,269622780343197370922581615,288967954225904323427057265,272041222350294582015573618,272041222278236987977645683,288961608239590436782489204,288967954225796567529438837,2535588957566403742007214227062,20771663611646397776527830770794103,20771663611648759500205618924371576,20771663611648758959769265593400953,766340221295314740058916097068491180607158340180426362,166173297472103457755415104295022902907,51428221688650334287179288641311568256428097136620085202304636,927948316984587599626554960632016094126023064203476606,766340221295314734077308738676951722950001674886758015,766340221295314734077308738753114197303791090645515904,766340221295314734077308738676951723022059268924685953,766340221295314734077308738704757164375075339465637506,766340221295314734077308738676950542088125393387896451,766340221295314734077308738676951723022076861110730372,93547390294838224374671476889276261277335907319429,766340221295314734077308738753118772600761912275156614,93547390294838224374671476889275918988371064045191,93547390294838224374671476889275918988371064307336,93547390294838224374671476889275918979574434217609,467374722500911153152337638123919698147990967890637512009897623180,63078596096258219533323573437578448142898618595694018196061837,62275127074128724395552592391407856938117202815749424516218510,3451289535064602879867200752734554526734257024712289674868843304763024,421299992073315781233789154381887081578327101762909114215787445905,3451289535064602879867200752696405015071151611804535806151126940434066,510157840991262510248366836870408539627855825479737717169811406483,76737569472459636875430251222478379850853295148451396833951381,679644810395346732590328662673815641621274205936733375549221322390,28272963871249226791872108565598333490424509459832428625875440664029216408,51428221688637180326390277634507789519661768364917647003664025,516739859220547334416986713600637941627983353910663251785526623899,7700023937531520939126412773141830289633055421580476071581,28272963871249226791872108566401470690982401521148945476489562826646109854,628634169118389345283524618014542968927279956888275187513699516063,3451289535064602879867200752734558513850010084715293151059367934344864,470665731615553565236647576489034561417236897678888361839351611041,421299992073315781233789154385877686717939689063911658980866178722,3451289535064602879867200752734554527707812685686979289167784688893605,3451289535064602879867200752734554525192467076246539743027020488818342,579269032398753164018875542537822453480654794937942376342052847271,421299992073315781233789154376572035576867346266832352526180728489,86178330482481204744239278514982294123903067592698768973741738,1682760821895891098780706886846862507948600412683138859784849074100404356441992067556229922476,421299992073315781233789154386542787335206309759715209419972066989,6277859092851218328784569184066749887632427668632736022190,467374722500911153152337638123917426478484351946875321783994072751,31364986689351386452983397838939418407142067780126441385059004345320259248,510157840991262510248366836870413164037059752391922322281903799985,170161711675719120554199914294005481139,20528215209993532487452098643902132,20771663593512510482308393150201526,11285505689019825034238516254426524452015587011,298638623057210979913842372,2297839181092961383601331027654,2535569610326035160711592689355,6277859092852868611151849803854263129235324486993564319438,421299992073315781233789154386542300438533577610016441195075256019,20771623984266956628457371830599401,421299992073414559014245357087219317262186065692123304285442981734,1045427858643557061631599189853453708050279,2416735827411846400026222411624,93547390294838224780329602719346715229600481197932,421299992073414559014245357087219317529621012861883409935427878775,766340221295314734077308738753121281249869545717284812,942937483665206928815935830758820877044788913784012754,421299992073315782695335529339400836759407323680722443453019897826,467374722500911153152337638123919698147992176816457120041197420515,1393964740505968484575574884547710387503077,170161711616294373071724388975003058154,170160494434016740286351452658073878508,28272963871255655426859377038130028475459488563907133425899578569303965685,788460149714622529219827302928139075574648933867047173371011318365862823557400161326034322334324588724223]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 80214033716882381689094049190615271714254708689573875419662990011721122611648640638911551556073603300046286627260551851826611855906606341131364953573221161474572127909862953377397392423844248908251867466553912690780457267008196542353197950174269298271765510443736901666708781070321262525023735400440839263131024949254492061731901150663266636730582181396621039843255327887627372127861940127866090130623667501889463940866310673865540338537092049608613060206725175408016778648979141770048084524673145293762589465059536826654427138229055818047184955158582847959770587521065757954115883267205477398331605692301189295861722826891942749250271979742752749122216792428723125880092535551357448738378695789737083376272654071670104648518577969124665119605162468930138112431472685511560291829232306874511351066325563209664180443114893130251765436676957528268534314919232530211564652012958457904058181678774902597293611729037551356444413043862938115331141160870221449910134093273471217465109867288431674973393459601399893800919991756158694175273620539242294860400378686719891632683254867332486579807372996152523686838146189398162983163049658161575941498132555225304690010497253166710907825617651459847535725454826679799691324888474872446113734698094921803669912536416201988508660400839527841560666599540781548372347929362538967949468888908999061690674114676731667591220249934328123634387315595157454827017991722468236412718755926120946576489398983447285185618275844851921054689059517840044417214240943368345977884803516130977296213485777273368007985799183121391340376437442771726634871704868110752920361732813040136620852625283400163048486181612071010831738724467205645509167400562875990543304109364543846451971836186283916706511423805317847747812351496108460991504477628575510191676061443775924296431887082520912169637094890898411140119372306483745451950540733161734929062903684565540681465856106709147234560467088992242600419188195728013574031631208977632759821279781298144978758748112906886472248932935120474868553004576689139288903743968467794404168096364016297817533981708731858855382959840218648905505752753631804693199118045481669344425556568144309597148482581583963488055791016893989763225197996865145474098344065123310105811361632389378426636232178906162557377261236814906120361556203707895297827725043952652237952754691902987265714888720018728295840928212831351368053900848069202460339914083367142916934973956358801716314251690125195832986875261922157693389768472925962937247691771024268532516937004535749554705007901628972816249435437722511585009090147406937822800102030811583256709642460703999533097813695455105523055088466361161408097605102144995657878911943295241093632561892235841440317027152194413811429629696941285904529584468103317197086953737305218447441453089888162851189326711735767098185705850512524832526731370285034557203657454593072802384640677540569309554261752476445477275203232984560377578814527106076721523825839143068820205678793106069434685774664568612930056251715342063093462929100605981615035986581548214601545932298070894780614773381503078848188712822631597782971915012943153960806921215515551725342963352517121134074490022601102814714071050268075883082862490874856177289529617561847926421461056662689685656921765971866162847816502367313083265626836811683858166299973274422984528747074283343987158855079911659111644337354084105824656252100931047869550271526118340069530655435801548)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [467374722500911153152337638123917426478484351946875321785335857372,421299992073315782695335529339398808528332340660483772652121407827,11419359166850369186361264269575183236527472996,16414045444833455177940176297983697602627715457,6277859092852154987308819975280465013900239245169350590852,164179455379373955841808399108128391560,51428221688653623602516362905798005255475191983432625283842537,51428221688653623602516362905798005256684117803047254458548735]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 38686291392599238173937192169115832197620633846137417786083759283803353305494912294148654055073997473298098247267162919437384626742955677647532171438397147615947339469794676641639869576292827514002387976135972108910784591392222835210287008136513483267986415668131112980532819756282622240978370214983588096342596230409219814868803280032965127836339482561380133925343234585048430866701444189273092158465000105666209986744719782497257091621765605158335348169611801517115819062071774905463648508020766454233532219042822542708368347643722574774249939380840796979847480627812887833999753638995315800355739354936138844566080665955871603501796866777600338934079414065943195317984939809864906383893455126138665157881100667871240668206086303321850579932301960998326612591955932317704334560368602271442468363211090782293711685172845198757399751226940294148065059590533029004740380471877120173227312414793098719720971376508147276510040014005616957502265816511170738082647549576861430791185504688896972583724024660394622557894886282825299323499981762311950975186299713677847027181588241086182585559956226511996093046118359853316769145202193672350411359611026798775296331032136512262477766553659825548430455211603887191293656591106427389725886339602012741593946127777945634238662484678267093414397740371796200668485359771893434606781951221212899437385131611617834311740548753423439583757818345716251224431825557990445768572295772168321626159748571217292535296678110477709643621645023445611159194321589190177724431256975585780282829942598848288502229580155894134698581549006603832167728010938208562196368122289608523370019847500972294486203298208372290004928832251398442716399730477692898862673113282049427617313411906619842803639237225099276386905240487142366299438786574648381881788726855614139007836389203278556490124536237710809349900610176739247709713594520530319791507054097553745637677486102884982450227343016121825960860967722280456668756255787437334539955869057335868160470325896035240628491790795452467366315840342634527050940635624182024362065221506348410420881557665722510144872221783882537648037485629446825186189034056508784045478669894833680923233795588701768838736661727042221853049387116482841421222699918686739526617599731397983280171619613610903487738030980860479465442483368237195964883299804480281818792237822145321149645072912502620540056675396798298277239442629975839554745351663409605435263995098265833416696755106217953662258543848304547179476892313321724396066310901073585729941457194026098626539943809530947882319544969948983338298674711411331533185341418807830718754403317383816016257412191546759974917678954870704896356970288698699561816351668065608034842639963459919153840237095598573350517390857708044771545889475786376498858772079914767769543439579665681532570695877346676899374324298480781413255888834066577540)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [766340221295314734077308827919863106500314144386761222,1393964742047600008154122693604331038458638,11419359166850369186361264269701284026093847334,11419359166852073007804386768682279703067673416,11419359166853289952379393252964766993641390921,162184964378319168934962082877288760148,93547390294838224374671476898721084352454093357999,3451289535064602885853877949911774030123147676106993899849288004846516,467374722500911153152337638123919698355970941333288753586095571893,25802968591360276801019984352105037728154605897907503656828887613972866515921080861628,618761141774462109030773214341922603204585549398455307452812280831]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1205073229662613342795130812904084119471511434309627801769925166013617974881937832366859902712944805182552224198317332784741615148993552324408523585852909454665592538631506911823554895996972727170614685447067486653678382185563738255152301226601922454298932246103198064368773145486256110525221289585682586150526262074351433882466479292196468617423878964746243875256656611746672514565672176579806901677724907980476270827866733050325422761748421505875727275984576500150971697073189187312949169184831584494812818451732313728753117585746728657335971971538289897119216682682016915662327426994351965266730251793037193556040021052606008564123073997977140493144815073881339489445472679277872565642521530740179737767384460812263029706892985982354687180554614373556555385915016364498548688662036205557662026360703304628215156276250730583303316650669928110925764755283826863278427455730155182447515081995886255450474604449183045913377860790523811969554032135947063707776213036752103845737092020578562628778968395530435940364011972727340129505945293903580012858958125435826306632584428110186733760970415729339091180984685485605711682741643364446590999534362717341909593891230168486879810052301423763800528793320636255161005572228526967279064705255108790334735936770611583086649501467280085817374800958933123127486182569185651535444445353958811848480525503721407303041914708688303485217049719924933566445801120089288226436147101830276734567759136707743470935026055012306578254143595498829681988891428074017386419437351286377780064401047567140918984007542791697628599011987802865656872903898485738298240566304589861582290532850706949780062203978060619336547234104108130556085447060839996785255734313695576910896476868001124169253241578058625200780932476804577967504763528111387273304195571881054953384763834896659377841939668858379328198539013415847879925706679475680183391632913756406944312372806290913725441626450910263617347660572201522686626953673739366799432802600669075739339428348264794335530738520830997121714796635134127137860992448795885700375589856239600993820555266489442592176715326166924208654997875928734153050793403323857249202264864954271448290197172461428155849251359675823839916655697928909795279061163900934957037333902251282716096231515269193745139688559683141015411866328321414300641300419849491146559201848474762820036643017844148504687805155109510773142117788938973989978331001398184924056447480358338977991014598190126841874228057931420156165614757579352855007981707806397114662091752580004015102598280194003440752734580462559165696042173367147059549504483227236542575451877928056620685066004469078086785821943365432016322673114176347352321477007500284473277534089594402522160176244698350848910653376430157993782712469133954813064520775178130074021507560157481133410797576864947111093544497382933399039617691092901)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [93547390294838224374671476898721588771005521642549,766340221295314734077308738736189235576980305020372189,93547390294860157447908245904283811144176040330751]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 470985533855813682307160382864663567490019459795794895555022343500995908849284640236421815462160511727586286755533585873301485058671440180498001102783478726196692079041314373909063147125152100625538264960738924175890251653761411220089915043465818375364733433990813157088917308645686024185946784107048953290277815330744180438447828922751580893583012737076226315875738762982941124086964357783062629299810848882693729702014131383280755877901673734745508869438753367914199079126884566117677293050388743545185744571543367578760833689545051189646688043342560268865946901481033125112014668604529816890402062160737377804771046255642736844751679077523065490137864770692233812354471875147438336208742674241748947162533648543484828563471191708326733674716772388756307341442051393126370166141800551052135223262748481994623698960335534434173779540411383594636242372152991149246070305287904276788277914161984970213784155005927291819790833355956985015718797396878843257900879592154423029206040968600444824712742657682435533609343683625301860361706362660363393407262053248225402939656642950983303867029610679580097924780733586961607242965912594717446299829445482772328242155675496722557059064184777722684939755254159012022292156179062224783814645588664665006307719073970714509103661380043396329138116989753416491226757345941725845325262729698594136292588796530231355661027507971191726844334247971763872300723467538106054231559522473184089339409116719713281837605940103584936004870915043942264083004618273690402637268316576252133298719169186224306586739185295089053599801533692914172196882646664062336648600396964060759021783568407365805189857638702838220710262820435517398966915344327537949579116093974894048766220762200181778547254214465887033651719092150427110294353918157601620143921521432438484451457740294350157674953877746060927873925347863589701454971939292829735618739120706584801803318597557006030594075696745166723024931962303881459593068191723011538065059265540875867856757825353926944615417896872909422314131210486101299816810771645161221804839615888868439756350031365649004289416651743908433237511672648017398838316920244284413241745744622272233776855561045162799629849291193066594178299386748025572806468104043074309373614702557985304875489515450975332514085030273643043735903798103491305880240382611278274247610203390717234092625831455645508953321363676477081533853985744439372428613658790914497184780096472167108747805827288070868800343908232564461117265171229264203565501122906330552087834676227372463328084199355492153827979075569338542955297068288670977617356122660829829030243027641295855799966092746728414968312847621968572700173241458652168753160669319921804929098276396846664874501599802078761019935739759411932718734309541056169117437155956700086158459962461884)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1393964742047164207319490267176567300867903]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 320 s27 17920 (Replay.Compact.unpack 320 17920 18669423015349370872492537279122044930635592982399843525830097282135869676528427490011479583913540656979099402558026822913179171409720058136241891098327542119521066581243523474576116164726659242041972524386335114451313009218553380944482923246296796358217538965695261923390365372796598815031600814971996618683418249628667703652260704837762847844968228835478592382320013258287236066021413178568206735411282969553831388704965602225589246259346178190795310884868970320030622968984942514320905020955155380678191111356294177959384797877899988434192404586403197484283653525005988251593484887211589983283995109707415925590084346733522883602307498142401495081337094280904043332673584956566378109464451124428372832582733404788907835709160642697158156805774334809475797565963584535516720179446814041673771342781968816300241604467929534762637985903222535720912895284839204354412688165121412293478656305219985103835979800316028399814126018436238365757484172790051961083935813204678866780175015973543531953291863736189381715482652581787705839409093937380563811483676009768132983189310248047393347724022464589014290676252949487875959704974226583983214126275767585375376435031323411666982245526847711836937310607420046811156330950596270322127688383793295835154733797543836158458240978924586409971214839640987861120433504065451655666911164302093497738727384656714334212009841604339603629594305091756951886029780128934356649349425715056245592029028003077969586456669638570176930903796622934974137115605886458720111892206282453239215938828456729215323315670222301425202108567528117171069796050773669466669423136479254688317327041270469626548477582895198280716191569575576022077412325557749124181384520757018647981858695493978621)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 130294369945017174007076987603509002980501093428953943020987010021222342721536 := by
  have h := step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))) 18239
  rw [show get s28 18239 = 130294369945017174007076987603509002980501093428953943020987010021222342721536 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012447.last (assign z) (Cert012447.linkRoots (h.model cut))
  have bit0 : assign z 91 = false := by
    have eq : assign z 91 = true ↔ Seen z 26 1 := cell (x:=26) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 122 = false := by
    have eq : assign z 122 = true ↔ Seen z 57 1 := cell (x:=57) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 126 = true := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (130294369945017174007076987603509002980501093428953943020987010021222342721536 : Nat).testBit i → i=29 ∨ i=40 ∨ i=64 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=244 ∨ i=253 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (130294369945017174007076987603509002980501093428953943020987010021222342721536 : Nat) < 2^k := lt_of_lt_of_le (show (130294369945017174007076987603509002980501093428953943020987010021222342721536 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (130294369945017174007076987603509002980501093428953943020987010021222342721536 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=64 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=244 ∨ i.val=253 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
