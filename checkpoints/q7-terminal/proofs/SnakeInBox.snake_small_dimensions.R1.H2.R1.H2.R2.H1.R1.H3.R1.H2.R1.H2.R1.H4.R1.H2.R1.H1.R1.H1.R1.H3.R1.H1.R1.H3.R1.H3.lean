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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (leaf 1089541) (.fork (leaf 77524764762243) (leaf 81923079708803))) (.fork (leaf 7231862348606289805445) (.fork (leaf 39033266823171) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13745036271621) (.fork (leaf 40133852274697) (leaf 79791760605869319544422404))) (.fork (leaf 92919001325701) (.fork (leaf 92919001391241) (leaf 110512261177481)))) (.fork (.fork (leaf 110512261243017) (.fork (leaf 7379382255801213173892) (leaf 41232558546947))) (.fork (leaf 41233498071043) (.fork (leaf 41234571812867) (leaf 111609893707907))))) (.fork (.fork (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740957921293)))) (.fork (.fork (leaf 42333143965709) (.fork (leaf 24740957888517) (leaf 42334217805837))) (.fork (.fork (leaf 95117487743109) (leaf 112711552835717)) (.fork (leaf 7526974222789667537028) (leaf 7527046286980976582794))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7527046286980775231620) (.fork (leaf 25840603766799) (leaf 96217938927759))) (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 82208726765350394861289480)))) (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 114909770817677))) (.fork (leaf 6493974569610265067656) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))))) (.fork (.fork (.fork (leaf 1204243) (.fork (leaf 14844950634499) (leaf 82814444134824463330082835))) (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 15944596496403)))) (.fork (.fork (leaf 46731190509587) (.fork (leaf 15944596496389) (leaf 46731190542357))) (.fork (leaf 46731190509573) (.fork (leaf 99516071190675) (leaf 99516071190661))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117110136316053) (.fork (leaf 1237015) (leaf 30238247673875))) (.fork (leaf 30238650343447) (.fork (leaf 47832447000599) (leaf 30238650327059)))) (.fork (.fork (leaf 47832447049751) (.fork (leaf 84023517438318590189256710) (leaf 87421443301523))) (.fork (leaf 118208171548823) (.fork (leaf 7896026205551422750854) (leaf 1253401))))) (.fork (.fork (.fork (leaf 18143619768341) (.fork (leaf 48930482233367) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 119307280490633)))) (.fork (.fork (leaf 119307817394313) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 17044376608787) (.fork (leaf 32437673631771) (leaf 50029859676187))) (.fork (leaf 32437539397651) (.fork (leaf 50031738724379) (leaf 85232590957989897410068490)))) (.fork (.fork (leaf 102815008776339) (.fork (leaf 120407194820755) (leaf 120409073901723))) (.fork (leaf 8043492070650799079562) (.fork (leaf 8043618171440365453450) (leaf 85837127663781805736280084))))) (.fork (.fork (.fork (leaf 85837127663781805736280076) (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924))) (.fork (leaf 1302559) (.fork (leaf 52229017165851) (leaf 52228882915351)))) (.fork (.fork (leaf 86441664369572614550798358) (.fork (leaf 105014166282391) (leaf 105014032031887))) (.fork (leaf 105014031999119) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (leaf 8191210140077751713934) (.fork (leaf 1318945) (leaf 18144022470681)))) (.fork (.fork (leaf 18144022470673) (.fork (leaf 53328528793629) (leaf 18143888220177))) (.fork (leaf 53328528777233) (.fork (leaf 53328528744465) (leaf 87046201075363972919787536))))) (.fork (.fork (.fork (leaf 88521357598865) (.fork (leaf 123705863954585) (leaf 123705863954577))) (.fork (leaf 123705863905425) (.fork (leaf 7084274890716363292816) (leaf 1335331)))) (.fork (.fork (leaf 21442960056323) (.fork (leaf 23641983311875) (leaf 23642117529603))) (.fork (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 94019452690563))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 55528357404707))) (.fork (leaf 55528357404677) (.fork (leaf 88253503491431971867082756) (leaf 95119098552483)))) (.fork (.fork (leaf 99517145063587) (.fork (leaf 125905424130211) (leaf 99517413499043))) (.fork (leaf 99517413531813) (.fork (leaf 125905692598437) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (.fork (leaf 99517413499013) (leaf 1368103))) (.fork (leaf 30239724199971) (.fork (leaf 56628540137507) (leaf 56628540203047)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 96218610196643) (leaf 127004935774371))) (.fork (leaf 127005338443943) (.fork (leaf 8486322024707295297670) (leaf 97318121824393))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128104447385737) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))) (.fork (leaf 8560081976655523119240) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)))) (.fork (.fork (leaf 8560118009301034107016) (.fork (leaf 1400875) (leaf 25841543503907))) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 32438613270563))))) (.fork (.fork (.fork (leaf 58826892337187) (.fork (leaf 32438747488291) (leaf 58827831894059))) (.fork (leaf 90068884478223274941366282) (.fork (leaf 96218878664867) (leaf 102816082665643)))) (.fork (.fork (leaf 129204361732267) (.fork (leaf 102815948431523) (leaf 129205167038635))) (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1417261) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 130303739125925) (.fork (leaf 130304812884139) (leaf 6936768500368374268044))) (.fork (leaf 8707709976289488486564) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))))) (.fork (.fork (.fork (leaf 8707709974640019669132) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (leaf 26941189349415) (.fork (leaf 25841409253391) (leaf 61026049810471)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 105015240155303) (leaf 131403384971407))) (.fork (leaf 131403384938639) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 1450033))) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 62125695672337)))) (.fork (.fork (leaf 91882494649641645491159056) (.fork (leaf 97318524526761) (leaf 97318524526737))) (.fork (leaf 132503030849709) (.fork (leaf 97318524493969) (leaf 132503030849705))))) (.fork (.fork (.fork (leaf 132503030849681) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (leaf 132503030833297) (.fork (leaf 132503030800529) (leaf 63225878470707)))) (.fork (.fork (leaf 63225610002467) (.fork (leaf 63225610002451) (leaf 63225878437907))) (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133603213598883))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133603213598867) (.fork (leaf 1482805) (leaf 134702859493557))) (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 6936804533563976614036)))) (.fork (.fork (leaf 31339772796967) (.fork (leaf 31339772796951) (leaf 34638441930775))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 1515577))) (.fork (leaf 66524279136309) (.fork (leaf 66524279136281) (leaf 101716973658265)))) (.fork (.fork (leaf 136901614182553) (.fork (leaf 1531963) (leaf 34638576050203))) (.fork (leaf 94902964506261946789871642) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94905178124558541550600218) (.fork (leaf 94905178115550791936065562) (leaf 7010609527555859234970))) (.fork (leaf 9224227824150620029098) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)))) (.fork (.fork (leaf 9224218816401005428890) (.fork (leaf 9224227823600260169882) (leaf 1548349))) (.fork (leaf 33539064438813) (.fork (leaf 68723570860077) (leaf 68723570860061))))) (.fork (.fork (.fork (leaf 68723570745373) (.fork (leaf 103916399665325) (leaf 9298023808194401632412))) (.fork (leaf 1564735) (.fork (leaf 34638576148527) (leaf 34638576148511)))) (.fork (.fork (leaf 69823216705591) (.fork (leaf 34638576082975) (leaf 69823216705583))) (.fork (.fork (leaf 34638307647519) (leaf 69823216672815)) (.fork (leaf 69823216672799) (leaf 69823216607263))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105015911243935) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (leaf 140200551768223) (.fork (leaf 7084410014100092207262) (leaf 9371810785588751548590)))) (.fork (.fork (leaf 9371810785588483047582) (.fork (leaf 1613893) (leaf 55531042054213))) (.fork (leaf 55531042086981) (.fork (leaf 55531042021381) (leaf 8412670172896167502018))))) (.fork (.fork (.fork (leaf 8412670172895966150788) (.fork (leaf 70) (leaf 198))) (.fork (leaf 807167736395659413314345648134) (.fork (leaf 15503794375) (leaf 15503909063)))) (.fork (.fork (leaf 69521130762156212991049862) (.fork (leaf 44535120453641) (leaf 57730333745223))) (.fork (leaf 119311039013063) (.fork (leaf 128107668906183) (leaf 128106595147913))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8560262142083443753096) (.fork (leaf 74) (leaf 202))) (.fork (leaf 7181279307) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)))) (.fork (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772377291))) (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))))) (.fork (.fork (.fork (leaf 1679437) (.fork (leaf 44535388921869) (leaf 59929625469003))) (.fork (leaf 130306155323595) (.fork (leaf 114912724082829) (leaf 121509793849541)))) (.fork (.fork (leaf 130305886871749) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (.fork (leaf 130305886871693) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 1712209))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62128917192721) (.fork (leaf 132506252353741) (leaf 132506252353737))) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 8265082710607389065360)))) (.fork (.fork (leaf 1728595) (.fork (leaf 63227757764691) (leaf 63228026200147))) (.fork (leaf 63227623530515) (.fork (leaf 102157552558725185994768402) (leaf 133605092925651))))) (.fork (.fork (.fork (leaf 133605361361107) (.fork (leaf 133605361377491) (leaf 133605092909203))) (.fork (leaf 1744981) (.fork (leaf 48933972369477) (leaf 48933972369429)))) (.fork (.fork (leaf 46734814781461) (.fork (leaf 48933972254741) (leaf 102762974726248130400632900))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1761367) (.fork (leaf 52232775721031) (leaf 48934106488855))) (.fork (leaf 52232641372183) (.fork (leaf 103367511432038939215151126) (leaf 119311441649815)))) (.fork (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 66526426882133))) (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 53332287332377))))) (.fork (.fork (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (leaf 66526963769369) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 123709622395033))) (.fork (.fork (leaf 136904298930329) (leaf 1794139)) (.fork (leaf 52233044189259) (leaf 52232909840411))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 104576584825608357357961242) (.fork (leaf 122610379350219) (leaf 120410684874907))) (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 51133398294557)))) (.fork (.fork (leaf 68725718605853) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (leaf 68725987057693) (.fork (leaf 68725718556701) (leaf 68725718491165))))) (.fork (.fork (.fork (leaf 123709890978005) (.fork (leaf 123709890928845) (leaf 9298154428528259072156))) (.fork (leaf 1826911) (.fork (leaf 53332690001951) (leaf 69825498701855)))) (.fork (.fork (leaf 52232909938719) (.fork (leaf 69825364451359) (leaf 69825364418591))) (.fork (leaf 105785658228184424664186958) (.fork (leaf 105784551419033653416149022) (leaf 140202833862875))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123710025195679) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862815) (.fork (leaf 140202699612375) (leaf 140202699612319)))) (.fork (.fork (leaf 140202699579551) (.fork (leaf 1843297) (leaf 106390194929471084095537184))) (.fork (leaf 106390194929469984315408416) (.fork (leaf 123710025179297) (leaf 9445746397716005191888))))) (.fork (.fork (.fork (leaf 8302034753247350751392) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))) (.fork (leaf 9445746397715736690848) (.fork (leaf 9445746396616225063072) (leaf 1859683)))) (.fork (.fork (leaf 63228831637603) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 133606032564387) (leaf 133606166782115)) (.fork (leaf 57731139018789) (leaf 107598678076773038304280644))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 8707908163813707907236) (leaf 61029942616135)))) (.fork (.fork (leaf 57731273252903) (.fork (leaf 61029808365639) (leaf 61029808136231))) (.fork (leaf 108203214782563847118798886) (.fork (leaf 131407277777095) (leaf 128108608413863))))) (.fork (.fork (.fork (leaf 131407143297191) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (leaf 66527500755045) (.fork (leaf 66528037642341) (leaf 66527500738633)))) (.fork (.fork (leaf 66528037642313) (.fork (leaf 108807456308923179341512744) (leaf 132506789404901))) (.fork (leaf 128108608659625) (.fork (leaf 132506789404841) (leaf 132506789388489))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506789388457) (.fork (leaf 128108474212521) (leaf 136905372803241))) (.fork (leaf 132506789159081) (.fork (leaf 9150666052579048063176) (leaf 1925227)))) (.fork (.fork (leaf 59930564976683) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002))) (.fork (leaf 131407546245323) (.fork (leaf 130307900137643) (leaf 131407411765419))))) (.fork (.fork (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68726792478821))) (.fork (leaf 59930565189677) (.fork (leaf 68726792478765) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930605))) (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 110016382146554406048989228))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132507057873069) (.fork (leaf 130307900350637) (leaf 132507057823917))) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 9298240007368016167116)))) (.fork (.fork (leaf 9298240007368016167084) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292))) (.fork (leaf 1957999) (.fork (leaf 69826572574827) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 62129856897071) (.fork (leaf 69826572574767) (leaf 69826438324327))) (.fork (leaf 61030076833839) (.fork (leaf 69826438324271) (leaf 69826438291503)))) (.fork (.fork (leaf 110620845065368920025317422) (.fork (leaf 132507192090855) (leaf 140203907735787))) (.fork (leaf 140203907735783) (.fork (leaf 140203907735727) (leaf 140203773485287))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855513644349823500462) (.fork (leaf 1974385) (leaf 111225898279995991999184944))) (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 132507192074449)))) (.fork (.fork (leaf 132507191877809) (.fork (leaf 132507057856721) (leaf 132507057856689))) (.fork (leaf 9445818464107210014928) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088))))) (.fork (.fork (.fork (leaf 9445818464107209818288) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (leaf 114) (.fork (leaf 242) (leaf 8255348851)))) (.fork (.fork (leaf 7852679267) (.fork (leaf 7852679251) (leaf 7852679219))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (leaf 7718330451) (.fork (leaf 7718330419) (leaf 7718199347)))) (.fork (.fork (leaf 916112505662633731795905560626) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515))))) (.fork (.fork (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731)))) (.fork (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 68727329415269))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727329415253) (.fork (leaf 64329148571733) (leaf 136905641320629))) (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 134706483601589)))) (.fork (.fork (leaf 69827109511283) (.fork (leaf 66528440377431) (leaf 66528440377399))) (.fork (leaf 69826975260775) (.fork (leaf 69826975260759) (leaf 69826975260727))))) (.fork (.fork (.fork (leaf 65428660215863) (.fork (leaf 65428660084791) (leaf 140204310421735))) (.fork (leaf 140204310421719) (.fork (leaf 2039929) (leaf 70926621024313)))) (.fork (.fork (leaf 70926620893241) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (leaf 9445854497302006923448))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068443))) (.fork (leaf 68727732068411) (.fork (leaf 69827243696235) (leaf 69827243696187)))) (.fork (.fork (leaf 67627683373115) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (leaf 140204578857147) (.fork (leaf 138005018665147) (leaf 138005018534075))))) (.fork (.fork (.fork (leaf 114852675792889672658419804) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (leaf 115457138711704186634616894) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445881521099733975230) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))) (.fork (leaf 9408965512754617893054) (.fork (leaf 70927023841401) (leaf 70927023841393)))) (.fork (.fork (leaf 70927023841377) (.fork (leaf 70927023808625) (leaf 70927023808609))) (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926621089889))))) (.fork (.fork (.fork (leaf 3195139) (.fork (leaf 3227907) (leaf 3252619))) (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3293443)))) (.fork (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479))) (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211529) (.fork (leaf 3440913) (leaf 3457297))) (.fork (leaf 3358995) (.fork (leaf 3490067) (leaf 3211543)))) (.fork (.fork (leaf 3227927) (.fork (leaf 3326231) (leaf 3424537))) (.fork (leaf 3490073) (.fork (leaf 3522841) (leaf 3244315))))) (.fork (.fork (.fork (leaf 3277083) (.fork (leaf 3440925) (leaf 3490077))) (.fork (leaf 3522845) (.fork (leaf 3490079) (leaf 3326241)))) (.fork (.fork (leaf 3359011) (.fork (leaf 3309861) (leaf 3227943))) (.fork (leaf 3326247) (.fork (leaf 3195179) (leaf 3244331))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3326251) (.fork (leaf 3440941) (leaf 3457325))) (.fork (leaf 3408175) (.fork (leaf 3326257) (leaf 3359031)))) (.fork (.fork (leaf 3408183) (.fork (leaf 3424567) (leaf 3506487))) (.fork (leaf 3522871) (.fork (leaf 3359035) (leaf 3391803))))) (.fork (.fork (.fork (leaf 3440955) (.fork (leaf 3473723) (leaf 3506491))) (.fork (leaf 3522875) (.fork (leaf 3350935) (leaf 3547567)))) (.fork (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3260743) (leaf 3293511)) (.fork (leaf 3342663) (leaf 3195211))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3244363) (.fork (leaf 3293515) (leaf 3342667))) (.fork (leaf 3195219) (.fork (leaf 3375445) (leaf 3391829)))) (.fork (.fork (leaf 3424597) (.fork (leaf 3473749) (leaf 3539285))) (.fork (leaf 3359063) (.fork (leaf 3424599) (leaf 3178841))))) (.fork (.fork (.fork (leaf 3359067) (.fork (leaf 3211615) (leaf 3244383))) (.fork (leaf 3277151) (.fork (leaf 3318163) (leaf 3342687)))) (.fork (.fork (leaf 3375457) (.fork (leaf 3440993) (leaf 3490145))) (.fork (leaf 3514795) (.fork (leaf 3375461) (leaf 3391845))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3457383))) (.fork (leaf 3178857) (.fork (leaf 3309929) (leaf 3359083)))) (.fork (.fork (leaf 3309933) (.fork (leaf 3211631) (leaf 3244399))) (.fork (leaf 3285391) (.fork (leaf 3375473) (leaf 3408241))))) (.fork (.fork (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023))) (.fork (leaf 3359091) (.fork (leaf 3424627) (leaf 3252619)))) (.fork (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633))) (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3539321) (leaf 3187075))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869))) (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789)))) (.fork (.fork (leaf 3506557) (.fork (leaf 3539325) (leaf 3359103))) (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3441023))))) (.fork (.fork (.fork (leaf 67) (.fork (leaf 195) (leaf 1138823))) (.fork (leaf 12214255623) (.fork (leaf 12885426183) (leaf 12886007872)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12885426187) (leaf 12886040640))) (.fork (.fork (leaf 105562780467216) (leaf 105563317338136)) (.fork (leaf 105563719991326) (leaf 105564391079976))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105564659515436) (.fork (leaf 125355869110316) (leaf 131952938975276))) (.fork (leaf 138550008840236) (.fork (leaf 105564793733166) (leaf 105565330604086)))) (.fork (.fork (leaf 139650191573046) (.fork (leaf 105565599039546) (leaf 12885549120))) (.fork (leaf 13893107776) (.fork (leaf 116561118134336) (leaf 123158187999296))))) (.fork (.fork (.fork (leaf 125357211287616) (.fork (leaf 131954281152576) (leaf 136352327729216))) (.fork (leaf 138551351017536) (.fork (leaf 139650862661696) (leaf 123159530176596)))) (.fork (.fork (leaf 125358553464916) (.fork (leaf 131956697071716) (leaf 136354743648356))) (.fork (.fork (leaf 138553766936676) (leaf 136355548954736)) (.fork (leaf 139654083887216) (leaf 139654620758136))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 1 (by decide)),⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 3 0 [1, 7, 11] (by decide)),⟨(m.upC 3 0 [7, 11, 35] (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨(m.sepC 5 (by decide)),⟨(m.upC 5 0 [7, 1, 13] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 37] (by decide)),⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [5, 15, 39] (by decide))⟩⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 8 (by decide)),⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩,⟨(m.upC 9 0 [13, 1, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩⟩,⟨(m.upC 10 0 [11, 14, 26] (by decide)),⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [10, 9, 15] (by decide)),⟨(m.upC 11 0 [10, 15, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [9, 3, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [15, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 12 0 [13, 14, 8] (by decide)),⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.upC 14 1 [15, 10, 30] (by decide)),(m.upC 14 1 [12, 6, 30] (by decide))⟩⟩,⟨(m.upC 14 1 [10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 7] (by decide)),⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩,⟨(m.upC 15 0 [13, 7, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),⟨(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide)),(m.sepC 16 (by decide))⟩⟩⟩,⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩⟩,⟨(m.upC 17 0 [21, 1, 49] (by decide)),⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨(m.upC 18 0 [16, 22, 26] (by decide)),⟨(m.upC 18 0 [16, 26, 50] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 19 1 [17, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 16, 52] (by decide)),⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩,⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 21 (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨(m.upC 22 0 [23, 20, 18] (by decide)),⟨(m.upC 22 0 [20, 18, 6] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.upC 22 1 [23, 18, 30] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩⟩,⟨(m.upC 22 1 [18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.lowC 23 0 [22, 19, 31, 7, 55] (by decide)),⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩,⟨(m.upC 23 1 [21, 7, 55] (by decide)),⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),⟨(m.sepC 25 (by decide)),(m.upC 25 1 [27, 29, 57] (by decide))⟩⟩,⟨(m.upC 25 1 [29, 9, 57] (by decide)),⟨(m.upC 25 1 [17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 26 0 [27, 24, 18] (by decide)),⟨(m.upC 26 0 [27, 24, 10] (by decide)),(m.upC 26 0 [27, 30, 10] (by decide))⟩⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨(m.upC 27 0 [26, 25, 59] (by decide)),⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),⟨(m.sepC 28 (by decide)),(m.upC 28 0 [30, 20, 12] (by decide))⟩⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨(m.upC 29 0 [28, 21, 13] (by decide)),⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩⟩,⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 62] (by decide)),⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩⟩⟩,⟨⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨(m.upC 36 0 [37, 52] (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.sepC 40 (by decide)),⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩,⟨(m.sepC 41 (by decide)),⟨(m.upC 41 0 [40, 43, 33] (by decide)),(m.upC 41 0 [40, 43, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 0 [40, 33, 9] (by decide)),⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.sepC 42 (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩,⟨(m.upC 42 0 [46, 34, 10] (by decide)),⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩,⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [44, 42, 14] (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.sepC 47 (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 47 1 [46, 43, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩⟩⟩,⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩,⟨(m.upC 49 0 [51, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩,⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.sepC 52 (by decide))⟩⟩⟩,⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩,⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 50, 22] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 50, 62] (by decide))⟩⟩,⟨(m.upC 54 0 [52, 50, 22] (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.sepC 55 (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨(m.upC 55 1 [54, 53, 51] (by decide)),⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.upC 55 1 [54, 51, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [54, 39, 23] (by decide)),⟨(m.upC 55 1 [53, 51, 39] (by decide)),(m.upC 55 1 [53, 51, 23] (by decide))⟩⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨(m.upC 56 0 [48, 40] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩,⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)),⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.sepC 59 (by decide)),(m.upC 59 0 [63, 51, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 59 0 [63, 43, 27] (by decide)),⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 1 (by decide)),⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨(m.bitC 0 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 3 1 (by decide)),⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨(m.bitC 8 0 (by decide)),⟨(m.bitC 8 4 (by decide)),(m.bitC 10 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 10 2 (by decide)),⟨(m.bitC 10 5 (by decide)),(m.bitC 11 2 (by decide))⟩⟩,⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 11 5 (by decide)),(m.bitC 12 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 12 3 (by decide)),⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩⟩,⟨(m.bitC 13 5 (by decide)),⟨(m.bitC 14 4 (by decide)),(m.bitC 15 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 16 0 (by decide)),⟨(m.bitC 17 4 (by decide)),(m.bitC 18 2 (by decide))⟩⟩,⟨(m.bitC 18 5 (by decide)),⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩,⟨(m.bitC 22 1 (by decide)),⟨(m.bitC 23 5 (by decide)),(m.bitC 26 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 26 1 (by decide)),⟨(m.bitC 26 2 (by decide)),(m.bitC 26 4 (by decide))⟩⟩,⟨(m.bitC 26 5 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 2 (by decide)),⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩⟩,⟨(m.bitC 28 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨(m.bitC 40 1 (by decide)),⟨(m.bitC 41 0 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 41 3 (by decide)),(m.bitC 41 5 (by decide))⟩⟩,⟨(m.bitC 42 0 (by decide)),⟨(m.bitC 42 2 (by decide)),(m.bitC 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 44 0 (by decide)),⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩,⟨(m.bitC 46 3 (by decide)),⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 0 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨(m.conC 10 (by decide)),⟨(m.bitC 49 0 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 50 3 (by decide))⟩⟩,⟨(m.bitC 51 0 (by decide)),⟨(m.bitC 51 4 (by decide)),(m.bitC 52 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 53 4 (by decide)),⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 2 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨(m.bitC 56 0 (by decide)),⟨(m.bitC 56 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩,⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩,⟨(m.pairC 2 0 26 0 (by decide)),⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩,⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 19 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 21 0 31 0 (by decide)),⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩,⟨(m.pairC 21 0 61 0 (by decide)),⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 26 0 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 62 0 (by decide)),⟨(m.pairC 28 0 31 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩⟩,⟨(m.pairC 31 0 38 1 (by decide)),⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 49 0 (by decide)),⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩⟩,⟨(m.pairC 31 0 61 0 (by decide)),⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,310099059052553,327692318838794,59379802542093,94567933251599,94568470122512,367281180872721,376077273894930,376077810765843,62015180821,62015639574,178140479787032,230921334984729,477244156055578,512430675628059,512426378563612,28725121053,398961164933269543421546527,58794086432,63089053729,55033827362,63089512483,63086891044,178141553659943,239718501879848,521224621297705,459650894303274,486039175204907,521223547293740,521227842523181,486039173369902,521223545458735,25503961137,29798928435,408630210234900743977504820,208931102887989,195736424386614,208930563919927,477245765029944,208932176760889,208931637792826,490441517404219,481642737930300,244119770468413,230925091967038,244119233466431,244119231500352,525629111111745,512434432610370,525628572143683,239722258862148,244120305373253,525630184984646,521231599505479,525629646016584,33021399113,31410196554,31409672267,31408623692,33021464653,31946543183,33020809297,33020285010,33019236435,26577834068,26576785493,22281818198,3664450022650534889795930886231,66311589976,67385331801,65774129242,65773604955,65772556380,66311000158,66310475871,66309427296,67384741985,67384217698,67383169123,60941766756,274910391472229,266113224183910,266113223659623,274909317206120,274909316681833,257312835670122,547622563254379,538822176313452,538822175264877,538817880297582,279308438048879,266113760596080,266113759547505,279307900653682,279307900129395,279307899080820,261711418069109,261707123101814,560817241297015,560817240772728,279309511921785,274910928015482,274910927491195,274910926442620,279308974526589,279308972953726,270504289996927,560818315169920,560818314645633,560818313597058,552017925607555,552013630640260,30507002302834934255472677865918599,379611858025047785011482761,3723878398533908715133967536267,2525699939344351588941450088589,311907879299243541086212239,23909610725211147210896,2416152722,6174249107,10469216404,36780085398,38390698136,40538181786,44833149084,3490025630,7248122016,11543089314,37853958308,38390829222,41612054696,45907021994,129757137703083,120959970414764,120959969890477,129756062912686,411265941475503,398071264546992,398071264022705,411265404080306,411265403556019,33650680691584670011572,33650680691583862575285,394124871286943072905269430,191337842970808,200133935993017,186939257491642,472847183614139,481643276636348,481643813507261,472846644646078,226526510551231,235322603573440,222127925072065,503637265715394,508035312226499,2525699939344351588937154498756,2476167837747515523381427867846,110874169543,2079954478262363281442927644875,2079965361398734984301899256012,111947911373,110876397775,114094936272,28558900489821163078034899138744530,2535592586410618575069825765587,473913975381508598435877076,494455678061052546466844886,2297839181240535331792960917719,2139382855178826834701491671256,2436553755900015486631912181977,116241895642,2060145021258005580073207730396,2079954478262345256049029517533,2228553225847193157073919119583,102823137507,84567363813,116242747623,102286266600,113023684841,102284234986,110874038507,1709784646780773366659653855012440492937454,113021522159,1862087914042038434918423728369,83086161844304760700203810415336296692,478750269027835068952154357,484784271504135513069195511,3723878398533872666537954611448,3070237586602510439716137668857,113022505211,296214573023718399950852348,2535609513438380717716632735997,309521760149577764358066430,3783299521305122794240196153599,3367337156862788469287586763011,1938474340153056681989179226570437772316932,67797605706495997883648211980384342280,3070244840157428127491185905929,102283776266,83086648552810605844948581005076336910,696981374102704108421036125896660724355344,85080896402656397139494066357909393684,102823268631,461828407236833154376339737,3535697001172510454354219766046,10304702164991478401066422056653087,111948763424,10304702166201142054406405964435748,37783526058004213338406,111950074153,3783299521305122734857978089772,2535592586410618522293267632429,3525801946881099906468214346030,3525797111177821447951515521327,4169529558678970041954773569841,284125610047548079492993331,3723878399419406515654096589108,2357267556681259363553881133365,2535609513438380752900200042809,2535592586705838537843216519482,2535592586705838537842948084028,2535609513438380695726400180542,309522645611292299977789760,1733320387077744297390018793793,555392668548685884668290331002590109765955,24339961175909654795021939850645829,5397422868257550026249611619783533401472405837,3070237586602492414317411733840,696982703330798953933988280747377105998165,25151356598886822673028006196384087,308312391481982579375968600,70456386216624323759461067773664432476,23041728506159402222755218484400477,115170382174,3367340786149004507199608328543,30992789678531565930422283925426528,3109892780192018727675566035297,30992789678531565930457468298039651,30830520495764186554687255288385893,101210493286,479948568225676996370370920,479958604479581744309408106,70457359891139638563532955323616924014,268405146651481279625531759,309520579431803470082249072,3733781919438559667073520111988,84567101816,114097164665,115168153978,3119720129029576518541408604540,37635771961429442105726,2426589782210301132398693355903,3723877189608053071699988222336,27585315141253940271372237661835650,3723878398533908688737902825861,116242878854,3763492480676610742045980365192,3080101211478870072072065388937,28558900509164714133691705498046859,3783299521305122776637540635022,102283252111,25475914764209097614608468057952658,30506011840789780536692826153062803,249905248999747463862172501622948336021,85080734083956028483959120700346536345,3367345621852282965716307153306,3763492480381408725488492253596,3109780340941191465814249509277,3763604910925408868345191469470,22717170333585490824875045145940383,3763492480381300654490599133600,3763492480381408776077034000801,374776154674522877107835299,67798417171261757632956485501488140711,296214573023718365855388073,3723878398533818651929728487852,114094018989,113020539310,302259497341767517918794159,109799772592,461828554846790343225610673,116241764786,23041728506159402222755220095013299,296221657438239394580533684,25475944477188039748974511996178869,111949287862,374784861591768861665694136,454574557099129818909020603,3624823851101936661010415194556,489630011036498777707057599,3466348180898822679940456747457,3723878399124258614864468775364,3783299521305122770042350178757,70456386216624325530816945786311741897,232141207274246138462376394,29856974723800339718409370964758987,37192743713720954687952,28337117550869238256083,4576057476125528533,3773371812585659403318149386710,3793203041324257920268679123415,16772098722737419833344466591986353492928369112,32321614270791040504282,696981373615698460698393135481845781008860,232139437269527187454071262,3763492480381300700669818606047,696982703574187872805471228394173193687520,3109852876342722328979213029858,3793203037191682791817545257445,3763492480676610709047746138598,470287197922664710911758824,459410703171527897864081898,10304702164986902995967419068748268,680637185043761743939122031412482794525165,30507259758095331026126583596061166,3773395998924588214418801168879,374785156793719442012574193,282920816586847321784848882,2377133843235266664079709704691,308312538371322039957983732,278084522940520851268702709,2218641246004390540363750707702,2387030107042468368978693591545,3763492480381408751883483222523,30108185147923100733948,32173968282603196322301,32174472685761461817854,34535655966782998516223]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 991133786914820519624714294136462747195078317538682324834302491183185935312589118364054976729433173644276387147962681494913652919285343821397092212010274769306269721284005736711820788724060778043294721156504014677070582462095036586124709774525957839018970649154820007986395159694032245053175911190343734330625838342765226816724798164501689536486898488715261565109422797834457117712123213057880915029372558269275793093680968316496841431817609111203727213563198496946280761056047940029143650281920224206128620327947387305829272045999587191757342482443140742140451515373766173757701537737083825100537999849066823378937756900305438978913057077741969346921486436515544713395047920187628080321429467157773533800598088769268952073431195307173340270455907960660784583192781214038218062861320405244602881679879276723329304427842229097198728276683894245542614727587529061573704660058185657936273972083953047426621200959157319533381922554515504757237668013002719243686021430448727958645744347620424062444763744993868736123316932518954092216730766972939789302005184954763122507731680355221442027844429842617935977059265127682818310606575298267766654360590822210443579129215896721104748157080826546904665682842653422357283367669429918414133748851791339841234672588325596625214370847596107161573539742129039186216392223205711254460118008823628905327894528814044082073775801260040897205963388947731592221097507982652529602892360787058377786947108816967234910277490294547667841951409525429667377775691115907054348460032573287647611534641969926447216389646215381467804958803212046064651659650920985956760260305043084351909554979212450053936387439980353166504233807131667061206580231697133824030182003673077149932064133312469920180109917682951746239859842692890615076400381909824474520952803266239433507811478973233319229556918271077228944367464086335753479058961476670727443023943169883004529789968441812272716421225006271719650860273474058595029116482729304148308861366544917649551167368703297184912360541405347426123155998187337716682813695560775814358890187269467032515348636910723406072425922108858138589075176786270241082357303942834224285984515308527207732519621056790901614018863169268007171407094366264962477202856868146354397465634916635072469391747465701885959006762263621975102035304865195627841993644726022703966673761148478371927456556163743123033797132984865126032621675289008312083801667013926780553861438763370895140980998087315134670261419396433368995271812163935789711730538523872945575565414023656553369702607307402095775421639299491838001139282367616538521811422643111019794511785475795991434507375111395857435007251755381522030570361550307864879148864136809044071385645701124957102676919169375718817956233806460058557519377282764026857273162020930097138057232581129160042999833980727753768632049619464803732453966060854313204247216579109376148354029151873591886004961819208092882527204704270330243981113025161141565493683988346674663916460844628074088840309456617915443371670918762302328562761267878949190361641629824440380743102334193424699413863317776495859614762871964354204544176157782598372186239049747715121424735670147043009157600675408118183317060175737449163178376198721377199051457616768191994674007094343965734453102856561365090117125757257233619498508235970689570002426328436321885375924304074389928950803349241918225903248018276977858203205501455502937102379979357266168909891327195797681433557190063932229949186315495827852123637332911182243651297389212103621922117601018208046952193844045620897967095536059036873306533658341085952574031367686261016467671201920827623582415154359425263499990611790886747593428607072289918684444839077427419672082178131251861165539144299397770405278519370604849198708125030480095923168176051269241011732083339257020540399609784630925392957925947563637817778794240775921433556046529570542276602399477039028660814099172868347162666890759031644582712728499672923408750172567900103474643635238268477192841320655598202100478431255559760609679056266413692933711082163056054731024236265889686623571226413928003884771272343869877722258175483761445238122325951399225550475275738932362799539107261020485529189816320564747245603047236438135569293983262450744237888814750790652140788681345971666331635145720011184751681354384592404084396827442841388034)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [33945288098829181194752,29517529023204852634114,30107896891158669955587,30108185147923906335236,31584104822205691007493,360275537912893099765469702,340930363831959589640278535,336094069753274360757031433,319167042423477278177628682,355439244338615427194229259,423142632912737698656752140,423138205676134613663027725,253902021312832249476518415,1257898213499540007081870234128,1257898213499503969488221245969,3763491271455481050856539722258,3723878398533908730530352501267,3109856503562975099229216084500,236630168396478300677392952305434890773,67796956609947007405797159546214552086,454574852247050402700890648,10385831787687244639828752843969055,493256788495342665231176224,493257378863210619048628769,4090253029095270880087980479011,4090296556919147956344774660647,4090301394983969988251246465579,4090301396164705704361229619757,4209138803052015969734732485167,115168219696,113023029811,4169524719433412293938318610997,105504936502,475112864947218479671546424,475123491568991181428036154,475121130313705348586345020,106578022973,484794307758040261008233024,489619974782594029768020546,489630601404366731524510276,109799576133,109799248454,109800100423,282920816586847324200768073,282920816586847320442671690,282920816586847328495735371,282920816586847322590155340,282920816586847330643219022,282920816586847320979542607,34536232493511633539665,30255578934535570723410,34682797512225863111251,28337333750042583896662,28337333719256258318937,423138205676125801732084314,1267804147680352996499180032604,3723869934872273547237672063582,3723878398533530386369204687456,3070237586602510439716138193505,232140618563834795087663715,2525695107773648276458404778596,18662045397050226498220725339427430,2317670402747001198388252250727,3763566225299181169420174004841,232141208373131048906035821,155537688445777277531608459808732090991,27156778182317086839411,287752387290192760381084276,1049896470536797712518548263544,222468326869541567297983102,308312391481982578569745023,3733781919438559667073521160835,264782796933714012697236101,308303831273901288814613126,2238410805652363463629657444999,411048357058066173695496841,82961168328381060406225802022406666109332215435674762870919824,3367337156862788462685952021137,304684285551311819914482326,3763492480676610673863373525655,236611995357477056886497665548647240345,10304702164988673919436088834691740,3842681951956134581177951195805,309520579431733082278367908,2535592584787124932813792481957,28337567983399742739111,32616654085183168975531,3109858921414632362678089487022,3724005349912121789189585638064,309522645611320897482625714,1334063745814388184119415677890513950741175,18662045389798590186104371927847609,1393956766192847460917691109681748976341693,36159455873592551543487,291386101481450518387626689,1709738798962930625829701332552613388423877,18661936420845493481562829450384070,2535592584787124932802786136775,309520579431865057765003976,696981373615698460698393135481845244039881,286549217611371284277498571,15578742729772703643040896451089103,32764840562511371801298,309522645611320887280112343,11240887867063642683024573263847597223783633631,309522645467170511610942176,309522645467163914541175521,158197361104602996403881832455363662567,309522645683378491520422632,3109856503562993133419739550441,3783299521305176813237878625002,28042438110221288936172,1361289658887129440048280389664088835232498,2535592586705766480255890494195,11419370053896001051979111204696532886497530616,287750321236831137860653817,14929656121781454110424799922885372,67797605706495997293460516603259196158,37192905966481298559744,206045917742718942024021449646495732481,19230042004891513066336222298772226,2297859734160186512993977930499,309518217906306064357266181,461828554846816746537980679,304684728399169200084914955,9367738265731277411833979673708073549715410738048250155790,2287990063768852693607158780688,10304702164990592849198520632840982,3892234614885201898028365320984,37634727000958949561115,3763488853161210035830299431709,555407955725550533873889756378362844353311,10304672454430092956116870290117408,2278081712621519810338830160680,73112570400034631188710815706995168042,2426592200652344295793959736108,1393949454384046702459657943529086190097197,309520579431849648767406895,2387033729982806295956517425969,696982703330798934589699265315005591982899,374785156793719442013098805,24339485792427016597706669793252151,309520579431796873013662521,85080734054267234995057582657896977211,36602754167931341017920,2337456890013122232409830593346,276871169560019785146929989,33507352820396630084758815147397958,422248705954633,3070233959825051595825124315978,2535609513438380704522493203275,2535609513438380717724418380621,2535609513438380717715827430222,2535592584787124941598610723665,2535592584787088910602568504146,302264220284781517201019733,91545703255,2079970197102013431823213237081,493671858133208324219337674613453370904007656660679965088390714206,285334093019179959473771359,3070166259093691409269766525796,374785747035484401603122021,74445774203715786664649797383481398122,284125314881608709078586219,3723878398533872664338930373486,34805427028982903952681496392340335,67797524626382444011397843746247807857,3367337155682124784364033807219,3070196483124643542324197757813,34978125583382422360950,93546855033419251532023809677952822205958458446715,33507511276721658901699567054590844,33060384707474399073150,30831481242412103922122629107848063,287758586387072645086876545,1260165177169609706096111527340017896493736958324052867,2268149173217337386396398392202,243021246520722781740602255,308312391481989175639511952,4090301392622498481252409873299,3109856503120181183866148918165,10304702158946406833337084407157654,22717170333585490806856248589947804,34156845574283226654767691946824606,1372183347169914212205417025366889337885611,273244834714931881091109815,2426639348759201153548678730680,37192960029470452224954,304685908918776304995668925,307104350277216629134726079,307104351286161486278300608,680645826161727554313344410589044968657858,281713661888850952840025028,1901671767873459075158502282181,442483380261466868974719942,459410703171512495842431943,308303831273890294772241352,454574999820961199659193289,379621155166037737070302154,309522645611327484350403531,309522645521233511772427212,291384329711228145885451215,499298908349725261288805328,264782796915679820830970833,3109852876490368361153159926738,170161873845860643408418250540420436950,3723869935610413561351290262487,1109328479248702872074074788824,3367348035571725408464978875353,3783298311641415384663353431002,3723878398533908750318340183003,3723874771756359772857562862556,3763488853161210071018967536605,8600633083084024112648552952435678,10142403270453049909069244167623647,10304702164991478743359784409109472,10304672454430092956103678298133473,9087618921352024811390322480583650,1388518230010332960713868485348841427571683,80427868161551126159978609706995717092,85080896432395979681468193672747455461,252582202588480234453816423091140695014,85080734083947566003203784101304636391,70456386216586847059251190246918001640,249922448552422045979533735536020296681,169496854308714830139764693340192052202,10928388838943364837103449994811411420678886379,23041728506159402204740819974919148,211586961295173613380834285,226095842306254599969641454,2436534410725430145565474984943,284121477454383237738664948,696982703574088819461061451322748981089269,19960119602011345662320643168801782,3070244840157428127491186430967,927965128758554053046877837863546392833130854178591737,3109858921414632362679431140346,430393531643407235837727740,156867889997223168684656622728185385982,3070244839714706269722156667903]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 77071913268709634511311463475760153490471003412624080809693803505085782555263402102715210560912986839271490877001007600198867369125486366519518323475919992176069874794859664568815938991105118738908467563354705202578775704249020344183618551575133416846804985241720418523751111721921320155819667534739639220326672211021657973580068182560124993686844296112919117490691276411232095162117346817514879384634065867886862453906055737820710030765004018280658850003281500749870574602529375455987592590495707439386156154338719795928123624404879821417645789699375841414689260477780512762465459952513686983901190235536031370237745983876606131625929017594043203073186349684961736342278759631739870639701213941183820735122216785820507322495904033168256031997738961775201243229026054569533586686166217131332614188550322016288662409639059558615139674806666613121368113060011484730482912682504133584140565851119972626435746892323025914665302142751645760856743371995896361845905401447149214256106144302280655598874444011859397666314134512101548805034422729724176069293013157453317817137807502774337859582550386399564173669192691221511750153663919264277699487904567947434159933992043504738763782039022297380908419076953121750778546061515436644927859557100940114695063285496681589968716179480758856397117376584457639922526323114392109080695625892310011246914736803405443438463785366923504643136305136623111498416620265671358699261875300645220008128073497339303019019598724230443199418214681849695736443683272319237050156892649472232755865386275656153963447028285737491905015868518459881862011055015406599353215378349140168923853981930356611619950490785597662656619108724055874763920576992195750696591654708059043171686524931632915192596321984513162769631131335580858709466114657569927731405545240417090322179764060662131442860906909607356703016405896458705892027235994093436276113793996043445272627214757742784958034428456514336411795517427291091364083154231236139651508559725063677031837554353262472237838775766936243890923843129851595401616107068746805254839838313587577811147721478629826576806346120763890856618481101334098452075062731295030532139334658581880743456076183395444373778263153448753842598195324357125612691086743296777855015194891828339065110619599677373242050122162548171530397527443970624911974881246942578030607211544431177391659023021428303526623192129838434693265844123160149127734149727295423108054251797073525637766368694578562358098427844573729242409467321819035559985530202486024763735475631608690731440415870460128119274025080698139015401111687145205155423532054781638582900816241165157585139585601966849964262811672772213381380105329876729543341887123790358974013383390245508337231035504297629876637160185797111878972086794555101999288488395647330487522340798400787212782400767901320809584914891726491453913446117565620406032513464327413225432393257760473054774534826213024587497595834609142753067736240046321551557662311872668796722675177775470007956591417882119912308066004385158467938525889272144027431583125729844192498908542634531200918336255270418150554682626113533375365682981851842718795060155662250151581880120840455485712053659919316909593120192496230285408423447667088414775070894204941301567326710896132705141358957487593150011809839130017366972661140469576592742664178559265271580883444723005716172607053204426887378549451646566773311165205504965663114780188538149408824069591116481677062482326065788112366543455185237041113622526102513267465272256497504671148047110203907392010398772620124245777050631516792963539181318019498822763387607653177779317372037931331118521696923946224398453906765070078499474344943884576304283263498783821963471727925400255323992883037520474116848718977607951435631449233883115800368199018137969907377597908550438240145357377131968045776432174703774442355990719674196392764498191314084160947516581492794940664131924438516177781608163141590825582339141905272063415037108870282507592125632671515927415642024886584278930307897886642)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [374785747035486605189780480,461828554846755158048347138,144236816255699510408233278015553934341,2525695107773648283055474545670,3783299521305050719057461842952,1842265156787323341012868404233,36602663981590121452555,309522645611292308568740876,232139437521728770345243661,15578683297769009288208008463946767,379621450331966117467984912,2387025266911683102404143879185,299841940742280050640720914,206050461398655715811387715161016570900,19960089892662723320120210279306266,2030447760270347919835995935775,2426589782210301152194198115360,2535602259145503194995017684002,309522645521213707139388451,3763488853161210035821708481572,2535592584787124807454432334885,93547479481516705231840501352927433424030717187111,459410260377623521054331945,76740610311775209225770364081886170601430213737395414565131308,2347411190672353560825658610733,28558900518836120726630940724335663,2693850619857224027070871639089,4090275999424091667344141685811,253902021709162212166833204,222465965398034580274713655,1916655063575693999298098441904903649039417,10304583310648117730904779124872251,3109815400085126236027799639102,374793864827864733374977088,16632625756962519112487580998898754,3525789855851890215112350798917,8564063334952213800136677870360157295491617864,33183923690242615170442493933327435,19148912316906225125729595191333966,2535592586705838537842411213903,272036646512856604085064787,1109328481019049873395005068372,30107896902154591835221,1045415228786829455761797949068030960079958,1045415228137732917650324074786775141323863,82962884726381081770431831518869366339717467523895843103052889,3892315606715947087957032309850,3971543769230211425550576260187,4040868417629307667988055331933,3922026173857911161597739406430,4011157856686458541390476350559,3892315612915062035000160425056,4050771931744475763144120210529,3931929687973079256753804285026,1260188561508044655911585185355918483312165798616962148,31885849523972140216861078991049829,8564041564191484836883591034997231456145347686,1045417887567339584087673761923824240170087,15577999904083731588509743625507945,1045417888541014099398050326985730058032234,1045415228705749342203498732358870035993707,4044307957438538487271718864055841860886604652910387913690598044996716,8564166793420803048093654938728425091928101997,8564177683784798918624673400602329491743904879,3723877189607782855722345993328,3367337155829698736953710187634,2426589781767363101847550334068,127620654982296980731440499066540954745,11419293828651806498887438184488104367858127999,156864482255269084122517870610877518980,160190229562411927566091950120687899781,1045435833118917572008785179323318269056134,5082265909347024374152627209138324537634472522453344726145255182898324,229719372759788563813340309,253898125888145605391393394132514772119,664292329748109851069134687919590429299864,642511599809138600658772494793726065513625,411052931922660649335395482,232140618005263095088977053,4040782583748739252703300097184,28558900518836120564490359022720162,93547479530518696188907138783968601657202651960484,2535609509748563508813944886438,2085376634133427448864734889298414429508781,3070215825937757376390993777839,274490611761449387114373338842778408115,1017742977359174497359061725482584700300035361186452662,296219591114641966700991672,85080734143412214383964900943617299642,309522645611279106643563707,276870284008211258962711743,302264663042668083249222848,85080734143412216745436372754591618244,3763492480381300654490329715960,2278081712621898198469436249337,1822452069906183584194627409148,2047301565404532707468162248500297974125862,25561298513921141591226034499226345599519724564224961752010604247433493861637636166989,1045469734842942948971585672382090871575915,296213539555630932898190704,1252388663997292365373943818516300038149489,11374425522979302758621437750757338604854318451,18661797771559617779476930309920116,7700020933047210713162950327509996708991007496193613305208,2297839180797813474023931680123,252580904543996712395385896879654737280,20689959498928633422456391489885569,1822452069758609631605758137730,3763488853161210035821440046467,504140220032987095787771268,3763492480381408787072150279557,16771679490208831863001073639995902739199497629,927965128758548607199779097153650015034580146392372700,127621060630484219685172311939134526942,2248670961509874850176664857702510758204903,9220421119245622115292469123201756593450967826067097196011,754364676700858919409836456986455880963106928465974766,1901694739825431200315106924015,10437957563500938634875379638372744106080212466,296220033836499735730230771,86239034538308701467591607020203508237276247234037,2367200094757294265972471895542,127614975214273276266298725883255920119,3783299521305122723869572929017,1140480255590389073546155089457212529582425949920302591]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 65398638014877554281021529490643792300550394488133673846553997671715911302964453120480346809392439868810448114274361717659738515268767365192727234845799109213981635399821835372833994006927969854295107256437556630900364512794810774259051850996423755765318389743295630445266600911113729531020932697778682492682403218905633052338984759675482513910998071252854892006029708538082299030657996186330369484721441915039490850114725894132950326788945642621047580131828635300722711208545921591271706078269917192089972434178701490086410138626098939260732318120039713576254751995923363539913982980548759992773575643085774293007882346921914737326650294633072455879544962174216717082549764840369834507114203301714351236508322579660481653498405582247568292324991287785338427655020877665257206029692411121238757909143358507587101799221156718005394498552382249887958352384816370184236023161504024538806609612302029676458170812126451479502007643960507824238000167896118129889060744915375826500412311009251490854890513891570249635164071419256349045672021182366801654982925967491337815239123625153711312376008769603684745527641709493636397466749859944474484853993992374301904192569547140259534806677947006492152912096152641065333140933204589075751193463474662335075659292804078878773492708682772274738314646624368648223622133865068304523867137131258980759897445583276146453295411634158542474137910430448132409554969000540484262923429176163510399727593273165133591231251847109020658041979780046474861354587018011072783881027366250841456733451231050986785505175159696795237796205460861061369681954688670717214693054923805964171658623027003999154184906845673662261967200401178614013905812451782738456108560056632899213148275826568728025425122687215917457126989598571940871070371123953453317386654187453765613204952212817795051341243646941769277562001261946766363901378500145928649044915665813729947619568863516860162873242372747678618437656744954607549548182658618202738425459886921656685980299614512757536088611666508727705989124834244813140854970903194781934069027671529791248533344697043948728870507932163855745695225699208958391005154854921341498925460168054666646175045764293232745857469797273221421103093999952468304278745361477135034728820616213751871006071930573458345388439154807424100124030273629473196061611583884878994698305134469771994784180630091921267305548093689091594623036959225284904051047755906379833501830458410263672922444741924539474397550425430290104751470485821422292825447544931378450232643719542763488371453578564223266925891123761726976581562303201993013491143286478953396370240217143258561866906067412160346002043525985806768347535260248945945855348455875229259716927024607750483670456232845630054334839128804500557477175935261148312899599167661762907709072440121407865854685946178981852997135212273768431799481038434093042463990218643261452604820541206703148678994500924142967885527747825487125566250309762632974140427036703369039821604994686822220400580454205173789800101008764100954410226446970154302572543503085412681217750655052411135399595708234392365393263000715790528692576410495926021190244632228975442041979986927091922923245356410725174369872599973477634112355644649454865437936219071686004096237810313169909075439180376884313174831815207461114803706974576736367794753638487467136255298362190605252147105895364514702288251445855674012832739560272446124)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4708200486886075263484637953751858980217136806171339068932,50624556483133211751828826430977257389178448825054163649861131,75534719861399286664325301128532514162532606309011980127082003,459410260377588336681719339,10526997207429467880465131249464035163890521646,2763314297086795224292159133231,1125519959678420549609092317427154372919569816514991665,28272802080310663561822628491806139598426405405803500574846003713978996284,766335836433770508550339048881789520015656650054571592,16530282385046878000715,25475944474770040463735069931804236,11419370059878176119613181467311943600345978445,85080896432356078045114555475004659281,11419370053895838891744743116588074535072306774,170161873905281762045039304871274845786,1125519959678420549609092000493950363319481901222991451,8544987157371901800583698620239566815884494839993652592607815950334356024672555716380173913724541,75532341383414858417908736125475374394119820787880729468769924,41524357315117503939968749747685561731320307809095003773670662471001347738,421300393734392788257023668698137987524478991180165883603059742374,231612340848789254014415481583295811959074197812633929800798054728092377683694,1897365583129306997988856911365187203187113158432732870342113336920628091065112321,280455170012048092291210907096286087656578205277628030794159781891156004247339,618772793472571689475932015966715171001461451925697775195465652019,1897365582797901781180104474217820995483838994592928603851385202823559360289871797,2069079636887472777594069253579283742234552,9220256516530133904532998347753951057823971447935562946508,4697625008561904424631613565348657348404152905898439981818560479113141032343419856346452522529562400792680418,38182404011500055482049446356744055875941514590364903678572466510536333091528235430582085168940935443580697090047]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2449287384786169941805113332701830846040311876597678517531425385072628409711744794327810973604016639427907634121050161038104223348791210053178335527855559014848214773947239207755414288939903193217044196566722785295402163470176061458347822234347628845040655932260273559411565141667470773649061750262028838247108274462575409871266056848306754096997672561492309451738944392805080862666339365602693749301282788176926520674732758293974579699030806758527055265493799140548694875768191104229110744784894827155909483365118398019961477934775823245768775523445658881236075546230726902636782610365421851672519679293880793114125001617036754083248990468062204666607910885461912294299066819266798224283514830596539929084193844964660777244963874511525091132619569773934389549161034953117898880179232706907842976638838783032080853189166835462556186717807162861416279486596297787989392848072781615191917094725859039070643630581775973840570657502302990929665828271405946348239823333382868727108486482519375913232254489292935664258893728888569291376813811928327420781874267737059161702718542974026760288815709086829843022772150758724182838756868390744247080094831899000802596024891533344007293939537791080819794294545727089193340954823938765704772519350751280320669704499548309206524194808224388196584716093485971771114300617795451348902722831065243875282737370180965572315493269800186444276626356009468880902548207274634726641666031820005137678571264934930686676245908574179268425550983075686223487586163378857233657224696082525745644323309299816480141068380753881372319242106392308837219553863216251646000188073839759898250371091637169702689841962327122100861435957337283190316893095170804234762915518263648263686550987447528443041884306502911600786484784599573071408365155748511967626908955080312411966770910263766618614064473444503907399634235411651756920425988523323711092347754780309132679441822021513337025313087022034132362437786984711179238599426977997735224548761828099409392898983557002793764438711630351593143176745167664110456354607056847052233240012077898170976981780129832937144382840093331457777028347032940712952515811803182728184300137560012917146602946096767422236674533696912661149946363148885547524142501932433250355908605680623136323392154588815732916508859684243286848870740957902647768026800576288195039298689576197925962542525485584602621033385969796491093999472705056035573266163386971769951659415592503890674679768517867516159319688786056833484333843181996797245477693549332041729103515013003243851751825819445515108158272028500915857860757420373474914760511964728780083963990065807276896570423188241354092004465151081637508606486358298026658169739293202187645027128975002375151471823225337126860697944178596485218192299935404479142250749646246940087195015685781926452313015416527456219889943907226413500139823338732723478983283336281573976457660)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2535609512109836822241314642022,421300393734398774566971918071969070173232985295347105730773653613,309522645521220304209156266,766340952314036385091951242582590073594833752561817838,170161630585714130017548000212505598192,315962589128772857163445345097434573428203766727994342968079358199,162846008236308458515116842995943479546,296214572969648813190060335,247857392611126455057881392,1372178694709917307612052948517188137326897,3109856503267827205044978915634,10385831759876785952599403114961203,10142413177600879592720896649566517,1388479678098059412730778509784441472162102,85080896432375420562882314982115383607,124236203214690940100156617822187967494631274518840,15578693235143674171444651720743225,15578683325577255249032180760844605,11419370059877770530872453464821889592436201790,6277856100063202977228178481151034226131193754920411896128,309519988901836724865341763,37488107697127642929477,46773717464514481059191273753346394406285044619653,1017742977582198282897980161944188125007675701120407944,2268149173217337386396398950793,3763492480381300689674701805963,37192960029470453766541,3773396000990839734438347643278,1045472392893256610124430724168982758168979,297428516988302005459687829,303466651949645713753872889,51428246232530442349356524351628125243054860046583383255325178,76734430544409790058003468433990717315016251138179983305021948,1125555036386766078460650792080301184755764626193291774,296219147762157102926764543]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 46200594515285114941670724689555395379491254572640697685362515478833006598368213588195524207609963350753192849917310811255119066674869478109008866790059270661943614176087080826355403079538070831586244538115230428684157302128632592575292630550460163236506526107168322329202260911435697382670367081330925720200121259401093325468476101821299632101976116966029499640328693761078050514150525848861079139829239605937246934154831030784461561964629203373285577768076314192543970564190562213421728424955057606119930367141507813880200635936335804941723214555219351188286572063498411936338040163601900242769434934595317716655769446561271688677280734157110786815715020708266180849943029246910935266121645094442947237259179223668120039639394266129299441621488150199603916726504571002514084417096232020837002779994505139836083262843131461141163715962268787618628041744776588886620160622808768824671918212543517297550555744238387404171247955405133511777554871188402830617062659957787616985593102065085233864058748630960351875186623835072516932321030394840388481838013749214172832115410624701693474846927537656816907456453945659995134486721259860877361565865961022737678993678437298259902888838093877996828968207705270310695379903677365821867434522231582148773485696318919874573281276628757503578497873195607583721097868810516029319241699019605944294159470177719551025973078986933347420659246785586457378361299630193802015786728833719364804799222894458153792406153723383566549976239439638561954571455675697928140876245752539189397349451659576258641866232309897729291209598676686559128898315956129936681331779091261932179366055349135646749861122074316175394912862801302583657628780030086970296878376234690799394529415134676050261707699793793912275287222156285554404615498839075678991207944598186667042214024275257283225272105181669968676049429193586999330490461982930032949140325879094626094035622026372574139980252837158261088873309121438896297868051221627542596248420487925985807841710714066980757128584774916978294786488400604985720251743939824065827836037735065445854957083478940816826733861101419294348930969203500526425337640155430321142544382721898930281407194979678334581676378547126364167406796769967842504577295726701007749627357641081883025001874249435078541462367771693973476631611005719194267198124422177452092304163869476758859087032720591500964011709844192064951933659130322660711688584003961546516933001660381999290406940932989724113282008023023499296732624497967151796794958713752918334012654688332222042883742573777437421133781883061303134599199849243790844465334183911290573357760904756427594342416524652005555120948985876413942655064188302854761679660112807440965081140086287453232567887976687417967486020477112391976391566107877159724361778732573642087020793757676461168674460704955814286483587843487409083946965139531557359620636180698590413778110775033448334702811603852461089243661497632618106416902193648)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4468072241212070401,30507200387757775583611032619194885,2060145019782139935793348877055,290170533230540537913678594,93547345698792345184160229799013916093671346707445,249914985616125770868377612486201547767,1393966071762314178257234696002224296827896,8564488064509750691521599591375366813428751353,208704374031399218901544734068095491066,34978125583383227964411,3773392364177145011212079504382,766339855964768265161098282519488691649347952915160063]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 21810875396581246307653059080071499187314392883444351471695709226874342800979033453857736101079237466614216664025950064497359933723867818132418953561234943241529402359757634469369016627386725766193574458413275466333764196809020619473620823516021480394703861144543060405945576971912724430293594909330038763469664494967028346053061845282820740216444369450667595737112758269754375403685725507004271641548685575956125604703995300819155395829475498861498041265101881863853980298437756425155848227848654849657039528181497414427858374950752405248330040130622899909319155332349542613275162208555750481723229673206037563140079898917084887521941204106609235531265733580875011203134383875535249349589487236976815258811693310469488085484345119758798316096706655265333584441943444564895310884562262873978843318636562334048880944656547678820817012636094478051860056164490082403655756025140439970216462349303142015844471970118420691390612395176497184866699623841759752496309598642694817532777306696143821973236629213934097086683663736487403483773165865265353978155078640007896903424193888614793867590486603251450198391722139544032730405751539987063505151550264300086273209637664901097594833564487237546459715043929831925836336578791570443179727478553169619947780729234829904073491932233201273639142002540520820298593825247594021820330692279786193467289249979048510104520064489572708544140991559150199813462109668608290171057578207461430013054525426929201576246355948005861862107977443973391198705393920788984616946811700912342804212881312053201999373886092247953983036745040430448832831213196578048153150901505865423245664174332871064581405531550125199684720874895895387225056634674440563655629442478027455308147483887126222597710254907933158278674229717911808054403262624970229591825715679715252581330320014184786349424742267595421652095455551838832568264260587780128651229347507680313942533704992832805361952477405243358966815130041290849866415291259335399436206882484915036311370944240784790245549143811273769670061465956905571643072364874349188634952071372530254772350943556825864421844812895813712911747446006419283575643264654636080066729475236880257171606522882604303465520083677331009485087720115689118285438125847795935587397449620811416968132394146768465899195237079233100307269501721751305421466202930748241877638139568434536065405049670385586368636690623669581571196275258631691028005444075115756734241848360727634703216900272260790735745456136787934582179275501116028550377884994924101582458019321318626000184876694710352374193869320846881967028233114280460384028185268903393040103831801791890599477472632011058470607964909439189870636628849619371592448848045832367135811485524324293800898073074764734084132400700245141059752108185525706475655142402475732470002642492831722163027827851655497865341426661873267211466448498182076287234830979246554123411560703497735678)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3525793483662492838916586085390,4044307961255114455027606929605663479953927654720903976010629800664092,93547479481511388319857368944762343976343047249003,16772011690213524925641199232271284586276330822,1393964077920498819859670083280964516060501,56650059098886318151846170444944745255230461067795890562473312,6277856100063247578718575542258664381814426192984987835846,696982703574227486887171208517129172655559,10214906555372179884173631266926971568894516681,379621155166037741365796301,3070244840157410102094338923982,1224324775683973564120889090415627766287932721528511951,1263270388984785598512645474423737105259984,1263270388984785598512645420380541576814033,208704374071082225164718702680987835859,1383048452912940287660317415220340008590808,41524208931732596742440694915540717370432368496036039396813973205375000042,273244834823031467629714923,1034939616308727912744000562207379280528119686000915294759252111156540660631825597823013789183]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 30423076703395946273961239313811863114896198457106662401602243818118468543069926922026433684914665587662926725761748838890010475693997476175253400474167058229050505110572695264259780501093253832989803022513256389079311137335752599685330361602231651550230774874015498938589012656468296641177953353057911078323486084183635449840493975120602619502088513526268901394712832808735283947984835614986524047416101424441309226311490256286773938417030173566071806060904093724657637670192111443971953700546928858911054543436032179849058008157503797680132549934791191824091070860718969416588457263823199285987581208739292822361811887620483999760199769172284240017240264927424169854460434983297304172494284729944841043302986320880107263384411961634633586577180535850910651887915864007837805788490363254405037918462352049467241658585909671365999532302253698010123060565584659021948248208132255737143419302432273080865510905961009599702418396972393103183570603645250420937674502284014910276244011890043655571993294345013291764714410654108701799258168277366053001855970143262978654613251593265903970299277209228422282243307862149959049218380245586009839721696540045253754285336839139365966392119185793076880616153505062635224522653955929529624270076055084634572522150711153676086897345699854439461203096105169899063826462348161641703431025907199676762398774156473258855613984009583285705425361339124197564375300761107578431378734964631599424256129873144878751797478916062253858528707107185266479248756952499808278976574365634946856164062738402081649048166627940056993061762726329714223068114595156433592157632603114313356347054581102676810971943941542289097627304864708207940938610060571348876972593259200127957347444860700889844742468954356726781981750072897524477748466965486642813566569669737627711501986834705780475980626168227209294866390642306706734163495220749810211756943694659435706532075600272262169235597280283421657979982053495654889413647398334413832664612114866453727511814311495506196401791197091645125612954816244121935506279019768134162808333971902823917968749493981604549850862810188121437240263894372993727627824584563858454427007499301157638820161118615575613144330878421781390784061658147755660647286440561832937833120785214575816521553102162174062300136707102057786022772827458775234403751392270138798809785840807764847980065700662319319755278446835140277128240328171322146694890501046199051195470161330022458875859587146226643315879968494693474773891334878487792435982911685296644748179783750935503706581250674748995731785926524111125794555927051385967921324832931864201735798888637633083707745162412036598888292744813140701977081320562526904926794891437114473665219234700862625684157535799080743254678839858203890034175704507958290785171626033409026615048356519132127500648321827509494994589517858389199808507586712497511789112008690673143190)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1267801730861713412171815624227,1393966071032097905252058160389597572374484,1312271049821400737251371363850716199264245,232135009168210984311365622,2535592586410618522291388588023,3783299521305122776650426032123,93547345698792345184160212873608062291037836451836,473909547334149812540022781,299849024472097779043278846,81121905392587423609219356100911192838284937011199]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 268871880415041244237747161466668275433584246441471567716156638909841220921390125393118685080310418674789096723144254024075406306286973468637814087080713149778862797433916281506488892184622295703149713841240744919696378309027717089852941593254533037879580047551178925275870808058039996162502077554082206694364684918643718494028872163035868668432695767825040903041472469452360162163548020995821784877516103660745970993232096928435881743463422203333350141767721745839795225098885329756378633628241911943908209491200760637165835885189980912396517589317655817110855443356546478455125803728614348247590051656012552212933498118673883528288901714959729422847646504911532032934073832027328424805162501946403280879355493032061230429562503099678523891830373880533073958225958274380233850439180415222869239835453541707803502916961640888199398950299916236109729707578571300286643033811518528810889060407609000145118166042459139017530761535908401653450930715582057126524196813204476403378643577172417828686728071298072718479254671448753271689506300022023049524622639296613922580067363751998350033979892139349489682785142954619461002769145546004584403719065368598127675149040665341427814658244293436979105104675063103004994778486678731813924629330322818035474579416122699063867367364485075785629322759804806177931720179620068386700772609744925455830976003197238172337088647685708055230325498999317263354759551744644423336486703590856387241474318015607136736155487757976932907849365274811880341035900854759213442678281827663532704115459949285458440084556585435190647127668654634136732349558872392978661857471552507173587318241599837389761182938989242396669205396069723544450555742903722531372319792759610245261902040317441349738396670665997248735131406238114608921956155748354920731243089341073030376629791896540191720370177848114782515505313871598846392952057522359498398201913000129545135660615777030983718585500237870023885268127603234849054962138890458832341855245511505231386960118810612541500488538961308450498631934078960980326540639285477357409596873444823327556334812801899782456421048284941552053851232618448206691634192734500122132212727830267716101232782342179196083039517021791416644305235127066489765169606812421976838296288213451038840991486094380907918530875627137775389466300101821939386545899045802802823792210910519841264160005209680163389094991416018700476039151623544037093083808269121169767334608088905213366129171757304659821603127577737557420629755082029141730636308143454884877102542897429420883163989217257640605528587002448027178032119286861527587510045211283886684549036562452931476586582092483159920742160841722428362966751685303719623787365593928166005269276070140522490773209091684249437214391939883084202941924205376112740321911924644797280095159998264293386265416462292)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [6277856100061240457204863491272218583945389044490994360578,766339855964506891748640463860610380496074224983515398,304677644092602646525288711,2971186667128732985183248457993,1238086328017407707915699921166,309518217960358054099689744,1267801728500530170732697526549,473917517336552123994415383,766339855964506891748640562899440745110521122252562713,93547345698792345184160212873608062262450534129946,2525629821499131894841713500443,232141652212138812049334556,232140471296223737095266589,19148496369050663838468216095908126,19148496369051549390322921769410847,15578752650219602876309153001120032,232139881000369397924503841,232140471224161745010827554,232138700336730668893872419,291379459914943037265289508,232139881108508565539528997,291379459914956231404822822,291386101247263308504244519,291386101787695263788704040,232141356848038860350169385,232141356775963674126197034,232139585888532598009241899,19148496367843361548555433010405677,475136182460442759760322867,494478995574276826555621684,166172810664572085596799311810810749237,1372183347169914212205416664885400001487161,19067366730638566166198817048109371,16633477576990554415985973850939710,4050771934844069234673156006208,18580588888059896830336919777190209,86604008479782674370668352692182930051038663057732,162846008226408566749270116942721982789,3119760032732722245079463240007,127614975154847317939380184832885924170,15577900838654786720336648629002571,127614163531601055678312773031934697804,1236243318414406206763265006525355989836213385880019278,493270070439323704448000335,473927257325489637652701520,479971886423562783526232401,493270070511390095652692307,475136183217170658032099669,18778272889674375294321554681001848232334664022,1045415230003843352996321075293932646801751,15577940457572337426774320805454168,15577940472081513693895267054526810,15577900837447484358381668963328348,60264884791352428306217771393523777694173481585029325556687197,127616029879760787607634872989960806750,127614488228443470303939665923268059487,127616192158830149749253019072460202337,4040868419843187223391062991202,127614975214273275823504801724095734115,60264884848223842010313375735204991476347883262073214295220581,34156746505225290970786595963871590,304677641894839427003228519,1383075042016412920180415109650096919060844,4090275999424091673941211455854,127614163769315770942289491918337089903,127614163670260012813214046738741010801,127614975194466234899862878536487805299,680645826161727554313344698854611398041973,6277856101159730618639929220881692578435395535571979772390,232140616978440181561401831,2535592584787070889605378646505,270827720638989863851303403,278084522940520854758367724,278084522940520851000271341,278084522940520859053335022,278084522940520852074013167,379611415068972046080713200,1862087913304042560185091039729,304677642777650522117644786,3070244840157428127490381029876,2694010198065413158121932988917,73112570400034631041100810131044082166,680645824214160630532299243144686900748792,2535592586705640326683054875129,499301269460948690666627578,3783299521305122719464814518780,850126277130898547013771822363572513353010495867199999]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1838095474148330523993930123382898787430972985827772689575539109354414232008077679786982397052518811966157747970479960150688612773860069025613518657683911576472921285218168207100793149179690266307857710112445648660296458916168689114306126775185867000515238194984183543265509000323242564803395069961113803857136072334171135099980574001620329358598793804590490698483522520864545305159201974588288525084401123599996760449903949827575556381707149745112289593224520659624297560005829666584082523420818573849645511177207307801508862483114676103009553020589364107337860813444283223000839013454391469770180513415769120931309626629683394342178747783465053656635578487537833010809999200741510810679091307788168691566597211680236876039686334505452997554352589820180045606850678775379951950191298492794904016479523286465492870928734144638060163373384618004023981386986132237247282695007973338381957148309270845901131423108706735303331301021864688145160141783572716164028891663547944818383705920201412399398717227836516247190337211373858084310004962587823984916645800305402892933337499836031772312377015215381505693718892455208023959022328803696236377372593097650924068013876835492002144243369293377154723248603691329749056461983042222501732187087210769821947926203388624638144007567969078897692978249987478643643036394317444968490226750741215702035657289331286171620738427862804610328986825808090594998483270806640638319102440320081645262346316222125901946570979778292934191607622571493352761959760268389777743458128835589150680963501693819060934108337865595038539622525802683141832644479415381752858167147239539430054862570148042288459553162191902555561474715623233737085038137385308594633637234060254111558970767282727907427600925952955304366999423887594546092840652295640406416017948980428365543691048916325555644438400684090979610702807136176823430251618841137384447403545254880028812768046189901138599331186134465501648835057370595681213169458832181701047719429787466749341903745536574231071920872908746895963420309710393953198504594788268856790992294359559505324779752269798400204971715197985116682188315671730081104270408358258616218661187189802209194595206350602409252883522778096136081271734591453717473373450318416682435235260817620459107538434618593146848488259477069707048623761028230953312799640308704955623857346976229084949758361733044790431029681368430018147862533856235533016328542706378907609163706023161041626502392899132728028427396944621903713286717913108124963927394317475214741162110653773794587192841350060895598824797714801720615728206576880938691632357998186070443320601472111533134156149945212506917738504773463684726144308741907508556550005874903125182424671938315836415026029820751252287581487318245170294482795660865084302758332972899571119158145461678119916835142199248367582812539989486745063159395044544336369043988566587703473287379973851151417121866486718815484503140651975384595346450102897380113048696747257894835600608636013170518314908139896521908608826684512506458243506318908813620221231458515993122845570330954794556995135380947935152067938454251930530121065782713255076906678635862322654631708839033142781607130953540590488954523727465983046946812571457589134894195131905333645435241105759623135260804104390426672737439859392007769440)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [33945864616762796941832,249914985616125778837641376060657115657,232140471296223759107629580,81091264709727376477944521111415104015,93547345698792345184160212873609665587898343137810,5123008615041826321730677933183291747375577938262663531604259395346964,34536232493511633543701,1045427857994480340233488604118344894915097,2525695108216388159634749989402,34805427035030336991898036299473435,1938474340558704874062212580968800921461278,1938474340558704874062212580944608443408929,2816385694547809645503260809494965861001834542748819378861636239664526190474863141,6277856100061240495317154173941127045072613851081382732685,93547345698792345184160212873608062253651488154510,1143455502731183456435861761287048111644763196685427633,2693845784153945568554172949427,127614163670260012812997849763612894132,68302468633620555693655387490267070788376840359877465552331705,680643165433878291637018535608583059186621,696982703574187849833224090367023396135872,1238086333625290016694536676290,139587412920971526744002568364074438639161967616968,34156746505225290970793193033638857,8564509849893042432369527083070680216254620623,10304702158946406833266715662984145,153831611800803835656563929246693462784666524197843,1901694739825431200318865023956,236630168525242201011784164345737683926,272039156062756743654941655,20771544752475598870049586455520216,19311191453972050033440985976939481,20771544757314843923370255388255194,20771544757311302148508103154344923,20771524945434970303965188069532636,20771544757314844211635815912055773,232139881000296830157071326,232139881108383221213963231,308311357635548745169904608,308311358410205264472974305,308311358338147670435046370,232139881108508578425086948,272039155990699149617013734,272039155828466208938664935,299847992139194518105269224,288968250112437221305885673,232139881000369410810061802,1372183344898086254096457799273800088331243,18256070323517890667673397472797676,37192905966481296630765,1165254445154485343018005248556871310124014,20771713103856099454940975634326511,170159439798244623377047276845304652784,170160494651914738939493887918433379313,286547593829342485469864946,20771515041914656020911993760261107,304685908342177009932182516,1393953442635971234255861840186426110518261,170159439788338685211413163183260967926,281711300255198967276512247,154206026194367353669737671591531521016,93547345698792345184160212873609233242334115570682,281713514260855157166187516,36159077547039965324285,138857821387205276956492786870780408986061832496127]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 3752806673045606468877139228024470962070489512264691316916381328659660484557740034085937440447497690549042203393307556357679429290493556959547604881088702427159517330694065678784569919165688433313821836726349100026965681724415507412210148684372767308956350847947650719119778802097103208075111361875470422828833155466250684417968264756648315828002167265082264656469288026772944079084006112461018735699155962087848639537130796323686827437234460074235597425650360316056878536869733826801265091508505504222009349847508952989186757338316904554919880685844243889404322143545427732219098697101315996366851753883152726933558567869543683238725803136157492248542947544206078726530112911577827084764290669659126726791771462507350780450462460379874322498344393516581427664413361724999643476986279967314062043863059043411239621118118874688686525364763435043528575446316060929304160145192423525352204211282364700734633776861879159241844401416662791927463549774977380574150511614399876302553525916650512263683120537509870428821227208750652424809802990285507700219141453212411400988428496354502530348936311045062015161102364675792768284786456527617140210146152778392370208303028515719673355191877277149473665173236817085106187256177717806230699873357152530022435909283963770983645292419020388352038561867477235682245305280510837509134291262599149887200935586657845868342647784125898376362590532894929713115079087262519367106372982161317005252119694506777396268066106521886503251440440929709901978629428200068825532725832069556725130118717248123467086406625327425184962258145687374532733043250512296551672765876160527196377111789138918703046362162443128396935909443301190779786668646847125364421158095677411808050721935428040524917992093762839120057615129702806146423944594627099753681620674444163216355728603892341959070946607308751873592877791463378568701091343753937946165754412918409759047567135106176685959251287950502174624168859619784297432680948827573939266876965656278663816168031954399740154811262561070948542705290192355022500556862645472857719315333076124030901704295021991235489301281369649339075637189154428507501703786825762581984656607553733778286480913279413810036891983506430089026198355401923521778921185811547387092360882515277579462338014744475566859684329473767366379154235700162642386331409334645026017507443381813418138888171963258548739951769021159477407245768841496158859148376478305653743763315426515535511626606409585059869239306627007552418823639967664186457396939546722716054326027446737752122913070105874873918508268256748035586026787243258030115657405953812153557072017629469564982549927963086797059714179692782190658164863524297315628112447554816019259101218760807925778621897817019078158925967226857713184574325076046333662591000752103421284915357656144869656955010697785226354648577086900122197769473446086323512671379507717048757738939080190249160869322856624849606853239071825028409238475609050230960953953733836023358737148289279162102752369764202750779265460655741945618571529832918859626788345059426721153005450242711621009655023213759924700151287730816591365661701994813782227511347397480)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [232139437827973541248017484,156864482255283591675075141295144313934,23041728536384761556603573106811986,170160332353023828468890241152594224239,36159077547039965324413,93547345698792345184160209233253781798899619374226,1901701996184650253465426470035,766339855964506897730572320895998316682392079596168342,11419353722997112449238306791168623950678631576,93547345698792345184160231007496779663350868911257,766339855964648455859500900701852326385552951784416410,766339855964626677788017960640190080114866959913231516,93547345698813613643399085790323654688548135543966,3451287889761893641273433495997696369294165201480170740384121152775348,28885518618802798897955009057825986,236630168445999530354504638092465022147,37044521275773773948102,37045295905904797951175,37045007675528646239433,36454639807575902659786,232141947360030813906281675,272041222350294582015567054,288961608239590436782482640,20284846157406093997267266570298578,20771663611646397776527830770787539,20771663611648759500205618924365012,170159439837829687019821323638917178583,766339855964506891748640434038814980424543483915576538,766339855964506891748640434038814980496601077953504475,766339855964506891748640434114977454778350491860378844,93547345698792345184160209233253709699521186735325,766339855964506891748640434114982030075303721303975134,470665731591036629738146608444477490129369350884437451862706955487,93547345698792345184160209233253367410556343461088,766339855964506891748640434038812618971046482857665761,421299791230580177513858933357730370722142178051351659175502554338,63078596093265429555479216986826852526703997688225756278072548,7700023937166190131284084104837265898103612413489890370790,467374722476394217653836670079362626860124632826181549434497180903,628634169093872409785023649969985897639412412897999616908609889515,51428197171701681825422233077761287640719980447405869632496877,169108721881586477880513142553915351585102564742913676788126922498847674661086748958401774,231612009618812090563571034317200826669587412156010391923927583573167597069552,86178330479488414766394922064230698507708299039198333108856049,766339855964506891748640434098052493231688089376564467,421299791230580177513858933373018115266441840640375196500412212469,5675490073226440256954920534751000623023786005994802520819276945728758,510157840966745574749865868825856092749192208401646751676814173431,170160332352983931555767761564621350145,170159439530814513534167307791238178050,127611729563191437644693633708683568394,20771663593512510482167651903743244,11419342834629636315949236020390793994990658831,421299791230678955294538148980170926974860534594820144615314597150,18256298154056833310127556474709283,303474916703537449356240164,6277856100061240457204862436279875001334913227287287473632,84571122536404084144043170025617659602288992999746317742417380,421299791230580177513858933373020468233935836496474235408051119591,11419342827983333998528127409755981861376501232,28272950401159567579502338168896636280223733707636446531316412115397289460,2297888751922082545584111920630,15543218854280411930631284905983532196048664068771596524423548455732530314647706215935]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 30104377191855790152160414840590947386244459307020222937210687074593251095150994167780771451697192045734886617079965721780537125075932323537213335120764912201556434178217178302071352095541476435794213440898674631598605095757838767188743568623541272877020835530393754821748377007364606540922964336683429430426119518569829662698686530431766243673440999839361936890951032629882197803679187964073774896492438634541149402865325206524160577498455983965809604291253259555691767878495101618617081512513293250737014562335388285575441128117182813691191017609271920912087280449034087451533491500917460283332331965650792178269265906284025748005775190632877505595293031965346695967018910952057987342684309596522459917551124707155524444551469411663242345181779527609587695136544880587229214471024671155939435766148855883207905352371672815339744688181459179541865920938284580438298052291455376330371877404770744338602438375376419877734747454291800214046843769126242427415757550751352286567462579465747598336523939028506654449244327817283710348975163507110228135243744181712820112293169509898391459436181950472742772130885673560093401624055797006813826916226752729319447171983148944826313446408176951698948905469516775410940417144225595697812192647870547661290374390150417970968153021565740961543899638997943817144807512995044606234492854122118458738282457828394598505073682717927841689910077735504363054695933117098497705715908390714369478005201821514763463734943086534535567166098272286007333736500675296636419567642182214648155497391725486026976630261120987800548321263870081046266320385570766009510013419291100014973630181292372709634938133749785451097599534388799166393783081178466978181139953963933355189326582766926983239814804691391298272748163630314764049706392154065872554804757616012010742284838635773182420112584249225573659483369213023581970323178394389748903665551282232966478644485993284977833380996833191685348925464020155615431901488632995321569636513375836411084129213799365773078881612389086138018883213294877453477157043814239820756669487287635767709882896178145497776599856810145114448998588898335561206087663538181280376205115876320221397330221310500924466773898428964343310680462762777462935720912155771604979108183622462784517868725479372476498877916147221729801275533565921207170089076713984169491720276833777131437910655599261010847235035641258847514361442220215974965623347208430863709713647667512241485881392196442351161174917382253004398653991464909775446744278806159585367921698799435265473242705359540165761807542736255065228853143868927212851575249686396183686935707595516647152406637424834746366126002280431951919307142501071196376995624958553941377521321047295353388252638378011969825522636078578739111608687951155519184617984915573634270234658665021463008662365154951048886998551035773082260181417492454942390684704400973978153255249394910594175475316170364321439062666533461612949890723624851625406153192058755218291580097234564465497188326314824831332673106993566186310655934934822063642058820662983761865194958067674598442956525676646234607470340602313352751573567884724855894268322395511365197225103126629615814551775015448006010561643684)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [11419353722997112449238306792033367858376255436,93547345698792345184160226171793212974458018375669,1897365582797793941393234906320398163427145451280787181493698855600010142206044155,11419353722997112488853600665126599560650467324,118397629352445021404028178641140225413639815091833417013401394003623508216720133136577457662964180991]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 244553503343416462544680448707157843987656291543626337815658322357962689605670458469951400505269277231702386228000851382882782592311326309064801449332853115093456366849434458072700362559612257429888397854136566649048422985643858145747557755402118973773719571145748066782017567135461476278812441716734327262811919248784004378090137940207810362376997572339709070553824455108908955962441898470733693862314070049173736029202690713979934859538144094876648782789697776753804867765577723944568442252174884345312178302121991693826759406297524913494096508080604377363436795828845188206055261091694435700548564646524589105285177885227191020494039795056363989288565677547735480283886215306360261492033243895647213544474389768441562634300932189359841433009066893837853210079386938563697019212648901128724836452644339867302905989857651795187637631115986920322859105050178687983585177190747337466035884884113941971796939003872508062069388801493800814649935272022408367606765255595106137546740936870263639553806640553720325465375637940517339303154170800264420237340121792344340958690445933424683125623368361288102146818569903144331221936358560217776626201662866738456268774467920058718259267937527594941462131161194430911561264305988807101405499339130937809256652718530486304503400902068232320842881053698511002710181534789916031431871472008325063842437965261173638156424355662096302691591415223837338351314384354064881477269647457694609014708530243494928376462437990688465316196640212305530474968839100095842311783714127807455024612814524073999462707143154536725047913470024048183711038380260693290696257170438848459654264792272894171980065058986679956057800976252554455836480348004558497978131155839086922681924540800556304254074715096349638303677626405318246708688673114056782371895471123786471064781810559328038234473325574504841007594975660718454549177541084419030361343409865182042108813999249233664057723756766633786610739729425625571716810429829804524998586880197216824160224488552069772535042401407567457035703255094322602375677557514542174896103196769374064853751698080614425241406323419234166186157683316728185770108734171473727398521365129625984256639524682565623288647256355204021359996114438107266997241151114127756773742835458668141406193979244827085944508559411896173596983570258870700371492527905184748903873979054712932474974676416882202169790053503145086406521493430944810283996504249126557712896688545308793278642726324486941105113723901440233487883361156995939211508006701805240104397926321863369871214319570995001547243055062341961815349313224677377115622167057804769369651744958503528287586452646957052963630278353435401099222678136995634842274038423778255156482880211311621972311213841861507223930301731435858538347221497488220797804776755692370820840568039746194438936283088348588295976)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1393964077514295953276160496968826165831766]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 87 s12 10240 (Replay.Compact.unpack 87 10240 183826297034892169477502521451229294945249115152352525725998271542747726069326136848554203482105364546481164406227228415841508975301387708446809854557587560571556534545433498336685992520507885766100248087381873606616294756410393776896375149019895069255811662741334233545047614231143788973552172535798062009419006505711612350102893776754699516038235811801692460573834994637015687290126297185778203463250525706770914505017943984615532259353513762060421149246628)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 123085633920721365942377133800477895435924959129701417671850856719948454035456 := by
  have h := step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))) 10326
  rw [show get s13 10326 = 123085633920721365942377133800477895435924959129701417671850856719948454035456 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have bit8 : assign z 122 = true := by
    have eq : assign z 122 = true ↔ Seen z 57 1 := cell (x:=57) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 126 = false := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (123085633920721365942377133800477895435924959129701417671850856719948454035456 : Nat).testBit i → i=29 ∨ i=40 ∨ i=64 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=245 ∨ i=252 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (123085633920721365942377133800477895435924959129701417671850856719948454035456 : Nat) < 2^k := lt_of_lt_of_le (show (123085633920721365942377133800477895435924959129701417671850856719948454035456 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (123085633920721365942377133800477895435924959129701417671850856719948454035456 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=64 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=245 ∨ i.val=252 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
