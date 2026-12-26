import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 9866109059)))) (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 20342374440963) (leaf 37935634227203))))) (.fork (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1122313) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110512261111941) (leaf 92919001391241)))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 7379382255801213173892))) (.fork (.fork (leaf 7379454313395251101828) (leaf 41232692764675)) (.fork (leaf 41234571812867) (leaf 111609893707907))))) (.fork (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 95117487743109))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 7526974222789667537028) (leaf 25840603766799)))) (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842271574514024582))) (.fork (.fork (leaf 44532435656719) (leaf 114908697059465)) (.fork (leaf 6493974569610265067656) (leaf 7674638247921714299016))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (.fork (leaf 1204243) (leaf 12645793161219)) (.fork (leaf 14844816416771) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (.fork (leaf 29138736029715) (leaf 46732801122323)) (.fork (leaf 29138736029701) (leaf 46732801155093))))) (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 99516071190675) (leaf 117108257235091))) (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136283269)))) (.fork (.fork (.fork (leaf 7822122132367603810436) (leaf 7822230220957683957892)) (.fork (leaf 1237015) (leaf 84023517546408279781031942))) (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 100615985504407) (leaf 118209782161559))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 100615985488019) (leaf 118209782145171)) (.fork (leaf 118209782210711) (leaf 7895918115861830975622))) (.fork (.fork (leaf 1253401) (leaf 48930482233365)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107194376)))) (.fork (.fork (.fork (leaf 88520954929301) (leaf 101715094462613)) (.fork (leaf 101715631349911) (leaf 119307280507017))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))))) (.fork (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 102815008776339))) (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 8043492070650799079562) (leaf 1302559)))) (.fork (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550765582)) (.fork (leaf 105014166282395) (leaf 122606352326811))) (.fork (.fork (leaf 88521357582479) (leaf 122606218076311)) (.fork (leaf 122606218076303) (leaf 122606218043535))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7010483411371519295630) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342749201) (leaf 53328528793617)))) (.fork (.fork (.fork (leaf 53330676293663) (leaf 35736342700049)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 123705863954577) (leaf 123705863905425)) (.fork (leaf 1335331) (leaf 23642117529603))))) (.fork (.fork (.fork (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 94019452690563))) (.fork (.fork (leaf 98417499201667) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (leaf 1351717)))) (.fork (.fork (.fork (leaf 55528894275619) (leaf 55528894275589)) (.fork (leaf 88253503491431971867082756) (leaf 95119098552483))) (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 99517413499043) (leaf 125905692565667))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 6641602578041397330052) (leaf 1368103))) (.fork (.fork (leaf 56628003266595) (leaf 96218610196643)) (.fork (leaf 100616656707747) (leaf 100617059377319))))) (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (.fork (leaf 8486285992611741450374) (leaf 101716168335525)) (.fork (leaf 128104447402149) (leaf 101716705222823)))) (.fork (.fork (.fork (leaf 128104984289447) (leaf 128105521160359)) (.fork (leaf 128104447402121) (leaf 128105521225897))) (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 90068884532266470469812234))) (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 102815948431523) (leaf 129205167038635)))) (.fork (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 129205167022243) (leaf 8633859947400709554314))) (.fork (.fork (leaf 130304007577771) (leaf 95119232770189)) (.fork (leaf 130303739125925) (leaf 130304007577765))))) (.fork (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 34637904994347)))) (.fork (.fork (.fork (leaf 34637904994343) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 97318524510375))) (.fork (.fork (leaf 96218744414351) (leaf 131403384971431)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (leaf 1450033))) (.fork (.fork (leaf 35737416622097) (leaf 62126769446959)) (.fork (leaf 62125695688721) (leaf 62126769446929)))) (.fork (.fork (.fork (leaf 97318524526761) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 97318524493969))) (.fork (.fork (leaf 132503030849705) (leaf 132503030849681)) (.fork (leaf 97318390276241) (leaf 132503030833321))))) (.fork (.fork (.fork (.fork (leaf 132503030833297) (leaf 132503030800529)) (.fork (leaf 63225475784739) (leaf 63225475784723))) (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945699) (leaf 133602810945683)))) (.fork (.fork (.fork (leaf 133603213631667) (leaf 133602945163427)) (.fork (leaf 133602945163411) (leaf 133603213598883))) (.fork (.fork (leaf 133603213598867) (leaf 1482805)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (.fork (leaf 101716973625493) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)))) (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 1499191))) (.fork (.fork (leaf 135802102669463) (leaf 105015642742935)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))))) (.fork (.fork (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (.fork (leaf 1515577) (leaf 35737953542169)) (.fork (leaf 66524816023605) (leaf 66524279119897)))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 101717107974313)) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (leaf 101716973658265))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136901614280873) (.fork (leaf 136901614182553) (leaf 9150449853405299277976))) (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)))) (.fork (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 35738222026805) (leaf 68723839311925))) (.fork (.fork (leaf 1564735) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))))) (.fork (.fork (.fork (.fork (leaf 69823216705583) (leaf 69823216607263)) (.fork (leaf 105015911309487) (leaf 105015911309471))) (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527)))) (.fork (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 140200551768223))) (.fork (.fork (leaf 35738221944865) (leaf 35737953509409)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))) (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 55531042086981) (leaf 125907840344261)))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))))) (.fork (.fork (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (leaf 6912925767))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 15503909063)))) (.fork (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 44535120453701))) (.fork (.fork (leaf 48933166964805) (leaf 57729796874311)) (.fork (leaf 57730333745223) (leaf 57729259986953))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (.fork (leaf 119311039013063) (leaf 114912455614601)) (.fork (leaf 128107668906183) (leaf 119310502125705)))) (.fork (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202))) (.fork (.fork (leaf 6107537483) (leaf 817072465783336024931681452042)) (.fork (leaf 14698520779) (leaf 15772262603))))) (.fork (.fork (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 59928820162635)) (.fork (leaf 59929625469003) (leaf 114912724082885)))) (.fork (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 114912724082829) (leaf 121509793849541))) (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130305886871693) (.fork (leaf 8707854109071898083468) (leaf 44535523139655))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 1712209)))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 62128917192721)) (.fork (leaf 101553310987325458780586000) (leaf 101553901283135817486237712))) (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132506252353741) (leaf 132505178579089))))) (.fork (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132506252353681) (leaf 8265082710607389065360))) (.fork (.fork (leaf 63227757764691) (leaf 63227623530515)) (.fork (leaf 133605092925651) (leaf 133605361361107)))) (.fork (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (leaf 1744981))) (.fork (.fork (leaf 51133264076821) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 119311307415701) (leaf 134705007206597))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))) (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (leaf 52232775721031))) (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 119311441649815) (leaf 122609976533143))))) (.fork (.fork (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526426882133) (leaf 66526963769431))) (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865689)))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 66526963769369)) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781))) (.fork (.fork (leaf 136903762043093) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709622493385) (.fork (leaf 123709622493337) (leaf 136903762026697))) (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (leaf 136904298930329)))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 9150593986187843240136)) (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088))) (.fork (.fork (leaf 9150593986187708924056) (leaf 1794139)) (.fork (leaf 52233044189259) (leaf 67626341195851))))) (.fork (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (leaf 122610245001371))) (.fork (.fork (leaf 120410684874907) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 68725987057755)))) (.fork (.fork (.fork (leaf 68725718605909) (leaf 68725987057749)) (.fork (leaf 68725987057741) (leaf 68725718556749))) (.fork (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726917660)) (.fork (leaf 123709890978005) (leaf 139103322218715))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103053766869) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 139103322218701))) (.fork (.fork (leaf 139103053717709) (leaf 8265136760400524181660)) (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)))) (.fork (.fork (.fork (leaf 9298154428528259072156) (leaf 9298167940976408625308)) (.fork (leaf 1826911) (leaf 69825498701855))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982))))) (.fork (.fork (.fork (.fork (leaf 140202833862875) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (.fork (leaf 140202699612375) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 8265145767599913156766)))) (.fork (.fork (.fork (leaf 9371954918371161129118) (leaf 1843297)) (.fork (leaf 53332690051161) (leaf 53332690051105))) (.fork (.fork (leaf 53332690018337) (leaf 53332689952801)) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 123710025212121) (leaf 123710025212113)) (.fork (leaf 123709890961569) (leaf 9445746397716005191888)))) (.fork (.fork (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848))) (.fork (.fork (leaf 9445746396616225063072) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))))) (.fork (.fork (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 59930430971941) (leaf 59930162274341)) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)))) (.fork (.fork (.fork (leaf 107598678058756990325784612) (leaf 125909316706469)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 61029942616135) (.fork (leaf 108203214782563847118798886) (leaf 131407277777095))) (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143297191) (leaf 135805189808295)))) (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66527500755045) (leaf 66528037642343))) (.fork (.fork (leaf 66528037642341) (leaf 66527500738633)) (.fork (leaf 66528037642313) (leaf 108807456308923179341512744))))) (.fork (.fork (.fork (.fork (leaf 132506789404901) (leaf 128108608659625)) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (.fork (leaf 9150666052579048063176) (leaf 1925227)) (.fork (leaf 61030211084363) (leaf 131407546245323))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130307900334283) (.fork (leaf 138004616011979) (leaf 130307900137643))) (.fork (.fork (leaf 138004750229707) (leaf 131407411765419)) (.fork (leaf 129207851638955) (leaf 9224444023324234498218)))) (.fork (.fork (.fork (leaf 1941613) (leaf 62129722712165)) (.fork (leaf 68727060930667) (leaf 68726792478821))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 68727060930637) (leaf 68726792429645))))) (.fork (.fork (.fork (.fork (leaf 110016382146554406048989228) (leaf 110016824868412175078228012)) (.fork (leaf 132507057873125) (leaf 132507057873069))) (.fork (.fork (leaf 130307900350637) (leaf 139104127639725)) (.fork (leaf 132507057823949) (leaf 132507057823917)))) (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 9298240007368016167116)) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 69826572574767) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 140203907735787) (leaf 132507192090799)))) (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 9372026984762366017742))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)) (.fork (leaf 9372022478413690945710) (leaf 1974385))))) (.fork (.fork (.fork (.fork (leaf 62129856946281) (leaf 62129856946225)) (.fork (leaf 62129856913457) (leaf 70926084202545))) (.fork (.fork (leaf 62129856716849) (leaf 62129722695729)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 132507057856721)) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))) (.fork (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395))) (.fork (.fork (leaf 8255348851) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235)))) (.fork (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718199347) (leaf 16577896691))))) (.fork (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))) (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243)))) (.fork (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309313715) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (leaf 68727597867123))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 68727329415269))) (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (leaf 64329148571701)))) (.fork (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))))) (.fork (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 9298276040562678857908))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431)))) (.fork (.fork (.fork (leaf 69826975260759) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 140204310421687))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315))))) (.fork (.fork (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 69827243696235))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 140204713140467) (leaf 139105067229419)))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 2072701))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)))) (.fork (.fork (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)) (.fork (leaf 2089087) (leaf 115457138711704186634747998))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))) (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70927023841401) (leaf 70927023841393)))) (.fork (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023808625) (leaf 70927023808609))) (.fork (.fork (leaf 70927023808577) (leaf 70927023743073)) (.fork (leaf 70927023743041) (leaf 70927023611969))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (leaf 70926621089857)))) (.fork (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 3162371) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3326211))))) (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023))) (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3326223) (leaf 3178773)))) (.fork (.fork (.fork (leaf 3326231) (leaf 3490073)) (.fork (leaf 3522841) (leaf 3359007))) (.fork (.fork (leaf 3522847) (leaf 3359011)) (.fork (leaf 3227941) (leaf 3309867))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3457327) (.fork (leaf 3375413) (leaf 3391797))) (.fork (.fork (leaf 3424565) (leaf 3506485)) (.fork (leaf 3522869) (leaf 3350935)))) (.fork (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (leaf 3506497))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3162439) (leaf 3211591))))) (.fork (.fork (.fork (.fork (leaf 3227975) (leaf 3293511)) (.fork (leaf 3342663) (leaf 3162443))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3293515)))) (.fork (.fork (.fork (leaf 3342667) (leaf 3211601)) (.fork (leaf 3244369) (leaf 3391829))) (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3227993) (leaf 3178845))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211615) (.fork (leaf 3244383) (leaf 3277151))) (.fork (.fork (leaf 3318163) (leaf 3408225)) (.fork (leaf 3440993) (leaf 3490145)))) (.fork (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3359079))) (.fork (.fork (leaf 3178857) (leaf 3228009)) (.fork (leaf 3309929) (leaf 3244397))))) (.fork (.fork (.fork (.fork (leaf 3309933) (leaf 3244399)) (.fork (leaf 3285391) (leaf 3375473))) (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (leaf 3252619)))) (.fork (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))) (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103)))) (.fork (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 3473791))) (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (leaf 90119))))) (.fork (.fork (.fork (.fork (leaf 9664782352) (leaf 10201653272)) (.fork (leaf 10469212167) (leaf 10470088732))) (.fork (.fork (leaf 10604306462) (leaf 11275395112)) (.fork (leaf 11543085063) (leaf 11543830572)))) (.fork (.fork (.fork (leaf 11678048302) (leaf 12080701492)) (.fork (leaf 14227767303) (leaf 15033171975))) (.fork (.fork (leaf 15033491552) (leaf 15301927012)) (.fork (leaf 16107044871) (leaf 16107233392))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16644104312) (.fork (leaf 16912449543) (leaf 16912539772))) (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9664815120) (leaf 10201686040)))) (.fork (.fork (.fork (leaf 10469212171) (leaf 10470121500)) (.fork (leaf 10603446283) (leaf 10604339230))) (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (leaf 11678081070))))) (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 14227767307)) (.fork (leaf 15033171979) (leaf 15301959780))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16644137080) (leaf 16912572540)))) (.fork (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 85771570872336))) (.fork (.fork (leaf 86871082516496) (leaf 95667175669776)) (.fork (leaf 123154966773776) (leaf 125353990062096))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131951059927056) (leaf 138548129792016)) (.fork (leaf 139647641436176) (leaf 85772107743256))) (.fork (.fork (leaf 86871619387416) (leaf 92369177608216)) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (leaf 131951596797976))) (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 86871887822876))))) (.fork (.fork (.fork (.fork (leaf 92369446043676) (leaf 94568469331996)) (.fork (leaf 95667980976156) (leaf 98966515908636))) (.fork (.fork (leaf 10469629980) (leaf 13892812828)) (.fork (leaf 116558702215196) (leaf 123155772080156)))) (.fork (.fork (.fork (leaf 125354795368476) (leaf 131951865233436)) (.fork (leaf 136349911810076) (leaf 138548935098396))) (.fork (.fork (leaf 139648446742556) (leaf 92369580261406)) (.fork (leaf 94568603549726) (leaf 95668115193886))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 10603847710) (.fork (leaf 116558836432926) (leaf 123155906297886))) (.fork (.fork (leaf 125354929586206) (leaf 131951999451166)) (.fork (leaf 138549069316126) (leaf 139648580960286)))) (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (leaf 13892911144))) (.fork (.fork (leaf 125355600674856) (leaf 131952670539816)) (.fork (leaf 136350717116456) (leaf 138549740404776))))) (.fork (.fork (.fork (.fork (leaf 139649252048936) (leaf 95669054717996)) (.fork (leaf 11543371820) (leaf 116559775957036))) (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 131952938975276) (leaf 138550008840236)))) (.fork (.fork (.fork (leaf 139649520484396) (leaf 98967723868206)) (.fork (leaf 116559910174766) (leaf 123156980039726))) (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 136351119769646) (leaf 138550143057966))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139649654702126) (leaf 116560312827956)) (.fork (leaf 123157382692916) (leaf 125356405981236))) (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (leaf 139650057355316)))) (.fork (.fork (.fork (leaf 14227767375) (leaf 15033172047)) (.fork (leaf 16107044943) (leaf 16912449615))) (.fork (.fork (leaf 17046683727) (leaf 123159530176596)) (.fork (leaf 131955623329876) (leaf 136353669906516))))) (.fork (.fork (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.sepC 3 (by decide)),⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.upC 7 0 [6, 15, 39] (by decide)),(m.upC 7 1 [6, 3, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [9, 15, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 9, 15] (by decide)),(m.upC 11 1 [10, 9, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.upC 18 0 [16, 22, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 23, 51] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [23, 18, 30] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩,⟨⟨(m.upC 26 1 [27, 10, 58] (by decide)),(m.upC 26 1 [30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)),⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 31 0 [29, 23, 15] (by decide)),(m.upC 31 0 [27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨⟨(m.upC 36 0 [37, 44] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 35, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [46, 36, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [46, 39, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 45, 43] (by decide)),(m.upC 47 1 [46, 45, 39] (by decide))⟩,⟨(m.upC 47 1 [45, 43, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.upC 49 0 [53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 63, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 39, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [53, 51, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),(m.bitC 9 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 10 5 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩,⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 16 0 (by decide))⟩,⟨(m.bitC 17 2 (by decide)),(m.bitC 20 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 22 3 (by decide)),⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),(m.bitC 31 4 (by decide))⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 1 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 43 2 (by decide)),(m.bitC 45 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 46 1 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 50 0 (by decide))⟩⟩,⟨⟨(m.bitC 51 0 (by decide)),(m.bitC 51 2 (by decide))⟩,⟨(m.bitC 51 4 (by decide)),(m.bitC 53 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 53 4 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩⟩,⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩,⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 13 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩,⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 1 59 0 (by decide)),⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 13 0 19 0 (by decide)),(m.pairC 13 0 21 0 (by decide))⟩,⟨(m.pairC 13 0 22 0 (by decide)),(m.pairC 13 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 38 0 (by decide)),(m.pairC 13 0 38 1 (by decide))⟩,⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 55 0 (by decide))⟩,⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩,⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 14 0 38 0 (by decide)),⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩,⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩,⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩,⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,39464439811,43759407108,39464570885,43759538182,43759800327,81369497767945,151742536912906,310099059052555,327691245096972,362875617185805,433244361363470,327692318838799,362876690927632,433245435105297,362878838411282,433251877556243,50583172648981,59379265671190,340888606314519,340889143185432,464035519238169,94568470122522,367281180872731,376077273894940,376077810765853,393669996810270,499224186818591,27651706912,57720213538,62015180835,62015639588,57718050853,62013018150,178140481753128,195732667797545,230919187501098,230921334984747,230917037920300,459649822396461,477242008440878,442056560644144,477244156055601,459649820430386,512430675628083,477242006474804,512426378563637,24430153782,398961164933269543421546552,58794086457,63089053754,55033827387,63089512508,63086891069,34536232497912903700543,239715280654400,239718501879873,459650896138306,486040249208899,521224621297732,459650894303301,486039175204934,521223547293767,450852653797448,521227842523209,486039173369930,521223545458763,21745864781,25503961167,29798928465,21206896723,208931102888020,477245766996053,490440443531350,477245765029975,490439904563288,208932176760921,270505364787290,490441517404251,486042933760092,486042931925085,490440978436190,481642737930335,34536448719079703908448,244119770468449,525629111111778,543221297156195,512434432610404,525628572143717,543220758188134,244120844341351,525630184984680,521231601340521,552018464051306,521231599505515,552019000922220,525629646016621,516831405510766,31947657327,33021399152,31409672305,33021464691,31947067508,31946543221,31945494646,33020809335,33020285048,33019236473,22281818234,66311590011,67385331836,65774129277,65773604990,65772556415,67385397376,66311000193,66310475906,66309427331,67384742020,67384217733,67383169158,60941766791,60940718216,302267762492004626020765833,274910391472266,266113224183947,266113223659660,266113222611085,274909317206158,274909316681871,274909315633296,257312835670161,257312834621586,257308539654291,556419732115604,547622564827285,547622564302998,547622563254423,556418657849496,556418657325209,556418656276634,538822176313499,538822175264924,538817880297629,279308438048926,266113761120415,266113760596128,279307900129441,560817778692258,547623101763747,547623101239460,547623100190885,560817241297062,560817240772775,560817239724200,543220758712489,543216463745194,279309511921835,274910928015532,274910927491245,279308974526638,279308974002351,279308972953776,560818852565169,556420268658866,556420268134579,556420267086004,560818315169973,560818314645686,560818313597111,552017925607608,552013630640313,3723878398533908715133967536315,290175846595386507745562813,295012731564574974149791935,2525699939344351588941450088641,309522645737434884140306626,295005647204103767823323333,3367337155829698736959615799494,33588581533914097254983533853282506,30506011840789485172599468301488331,25962752021863695240977312612389068,23909610725211147210959,4026765521,6174249170,36780085460,38390698198,40538181848,44833149146,4026896604,11543089374,37853958368,38390829282,41612054756,45907022054,116561923903719,116561923379432,402469848453353,411265941475562,398071264547051,398071264022764,411266478346477,402469311058158,402469310533871,411265404080368,411265403556081,31289353326164871090418,33650536567599693697267,394124871286943072905269492,33945864629959086248181,191337842970870,186939257491703,472847183614200,481643276636409,468448598135034,481643813507323,472846644646140,508035851194621,516831944216830,503637265715455,508035312226560,516831405248769,25962752060549764190503219527389443,2525699939344351588937154498820,101210296582,37635807919851809476872,257527913381994995692802314,2079965361398734984301899256076,111947714829,110876397840,295010370093067964573847825,473913975381508598435877138,494455678061052546466844948,2297839181240535331792960917781,2535592586705838546639310328086,295012731600610359648588056,2060145022143449308805405741337,2139382855178826834701491671322,113021456667,116243075357,2416744296976998214624686018847,291385511383846930658562339,20771653705709708026163038458679590,85080409585223917500413821525277937959,291386101679666085457367337,102823137580,30830500685095895032031022117589295,2416750342639168027681126224176,102286266673,113023684914,2436495720376259463441191375155,297423793991242605182685492,308311653576219430940381494,28042366043830084112696,229723062631056051436032313,301057360662582140735721789,102284431678,3773395991840173693419877044543,696981374102783336584288512231770890441024,110337495361,1862087914042038434918423728451,478750269027835068952154436,696981374102783342633197795423551758405960,696981373615926277934134157719443315626316,19960198799949534277078951780454734,301050571450086497807700303,308304126367774272855937360,2525627403204806843238224007505,162185370026511246986551563982979010898,27747218134252147839316,2535609513438380717716632736085,37783417958417406103895,3783299521305122794240196153688,170161387127468202615645079795671437662,470287788290532664729211232,470277161668759962972721506,67797605706495997883648211980384342374,309522645683378482124132711,301055294375075096216506730,309522645683402684265075051,1881890119114936044387171766636,27009186215327559356781,2535602258555153365631918969198,3723877189608053071708579172720,309521760077484981921517937,102823268722,461828407236833154376339828,3763492480381354750471275680119,309522645521242297663721852,10304702164991478401066422056653181,111948763518,301056475002715806500065665,309522645683343297752043906,309522645665370692764242309,10304702166201142054406405964435849,37783526058004213338507,37192671763905632932237,111950074254,4129922732009881355041239863695,3793203041324257920268678074768,102284038545,309522645737421677652578706,2139382855178826834700954407315,2535602259293131203978389131668,284130628156466261864092053,3525797111177821447951515521430,37634727005355653271959,114095002008,112487010713,284125610047548079492993435,295012731672674566863458716,3723878399419406515654096589213,2357267556681259363553881133470,2139382855178826834700954800543,2079960525695456527984223687072,302259054529800367040696739,2535609513438380752900200042917,34536232493505190302119,297430878405763610013012392,3050428136091370625695795515817,2535609513438380695726400180651,2535609513438380695724521132460,2436495720376259463441191571885,36749283289814641971633,302259202175839138057359795,309522645611292299977789877,308303240906033336071000502,2535609513438380711117683921335,696981374102783336584288512231770889916857,2495908376090808459675139051964,3763492480381408740881655828927,302266581756288516842918336,37192960000856571285955,37488324078818037895624,37193104116044647141837,3733781915305984538622387294670,691534197451538212190534726467527252087249,101212262866,29856974740725743986936144111047124,3793203039553154298817187156437,308312391481982579375968726,2535592586705766442864978727383,4120019211105230444888229417432,301058836456188620449812954,2357267557714295065874019062235,24989077542822864908519858592584156,70456386216624323759461067773664432608,372358007887384040822149602,2535602259293131199580342620643,115170382308,2436495720376259463445487063525,297423351269384840449135079,461828554846790351815905769,30992789678531565876414272769593834,30992789678531565930457468298039787,30506011840789780536677421177147885,479948568225676996370371055,301058541254246842370396658,3733781910583041524623105069556,30506011848043778176238361639555573,297423793991242607867564535,101210690040,479958604479581744309408250,70457359891139638563532955323616924157,696975387951878086046353748768250269405694,115168023039]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1649662110923459157854878279054981396932092084983150441861901888414072236260617637727670019151481085019819133445636567901731954075989456711055827635565722518679849509387963279054643591279631902292181704393334799925928014237203856642433391585300005013525063688481114410617718978643476799572900680879491692167474868013292924483085304319823331228353470021562936953078876923290050825084516694761263764695297073293934372875807396179354887914025209410323835400564522326084521880362875326875980797968258120124281207280313891655819745532800686948871032920507755653870756708824024884256357446936100137487698034364836607374409595916438767918967196932564380177066210458125325184289898759119342554143786797581604682395541689563512874907207132476872754167841637234051634651270729040113448483932997656576274801298551181508640708227969816800827739106417728396613561963883982020563724260135081857601869098474819085755743727414614239861827033717499303483537980816090004228481357980520866612450437200143209897806872534708076639324343085884561756560683229201945020749650687347523400503907033371789521253675447294893737156951967012063938363282204610960691661769460085218056142143297080195400763241701903562203965843116198999819019186911027655230474279945468057118111621839883660554095427306520949828088449777244034461318887242069299610926041436329902712444295311344070021092898437496766259930888333579574896136743596836051555761882673952474794900304630373631474993013893680561673535962228557671813866005329923292928821153982677841436244310641189171666973249693207333051636731697336435638697556620645550934318180287202140920176090677423266896003421414486510876721094313226853896590233570381699452587688071171847554856374078685272281825254559952385073765595801511227943242203151332734682635733251061544567745807317152178920388595235346694776349268822522370784427426200743418359749971780599661346123212227388212323634617818156772631280372635775943868875456846896226030669146115872075576722966016152193367628771712615098280480450635424626146743868002827652904549411319660171600896979327896293689034243598866084026161753821453600929571821144669186161206064347206639410122399439084989303872998405238118946436731181243281316921392795611504028962888660623381866238058769012750619417659509215464712849153982565503888936600657526806359726916689473008214753828646598451883976557266407925563572654751090961114954322142811847071635683105725766248387325181458235956029940139194029126236002411918870647091484127010478006531098138439557612104314515843918553612526071367674726048451631936645187519785946832813397475253150972588720533570998930204857451980073462346518038165365663792921140145487987703699697135125172973614087667431013177845131205067980108524220734421910528226598570662917015121027314810277554025910654637280318483570268506446972146240009355334468709799560501817992028772968682196456309150628721719900768426445675307229269152176897137984357569146131411292861037602142331855332090564170856535688884750459407024925505762849813557852990635364588522918887745533668350878934806340953573463131158871643409630513837921413455060374691583843840598237070251314443275216006004303910402805386000332121955577921938369796676768572767616563525163062128680418419841455460307141703451002225324995798323489590835177993782191787452187727892687125355277434463590778242531247318405967024392615234955975096838395506601691132275362124643824203277437054795488729904404897121985669987645402331174457681815935829778005869906593899804346176002136672358606929904184731737227367945297398875056669748248227470828332533776453371157743537601046742391697234130110856296773474396933600687642555986221172633443374341199615118293623146595797290399831364085453331049179037275825078948849750093726612726984496183850457030995063826130476349865336716771431961507671704040391650917031104006656982747371805910670946616392355347053902539764964291615643907087610032476393296172165902979712790285380699238879104046916444770548202690010090408229461182946982477773261376208802034208524657550218870799306290363365289459012496541092672168967634937865984955104988985885410099677255090522232445290844339545165455742478782822355421917648417076632670962166165587698819015277132660263568424055831922841119258736704619511890885084267456883509771254785033226305738974033835276559712943416663274039523590276098)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [116242682371,3773381483992360453135567294980,696982703574227489305465605738508566008326,461828407164757958756635148,302259497341767518455140877,3783299521304960605267365433871,455783925748717205942374929,2416735828444972180940004954642,114097164819,4209150892753042071183292895764,2436488466673677722497690833436,227305210955793596409877025,303466651661380148934578722,3723877189608053071699988222499,276871759909884336914338341,3723878398533908688737902826023,3763492480676610742045980365354,13470989573612521290281505942024016437256327725,2436495720376259463445486866990,3773381488715303467134850044465,25962752021863695313052498836361782,301050571432061101766021687,25962752060549764298616000473764409,102821302842,696982703330828645146361929322973008728638,301050276356220114594730562,30506011840789780536712618435154508,162184964378319173067609205144074097230,3763492480381408776077034000975,257527470516024240295744080,110873252433,295005647186089369313841746,302259497341767517918794323,2476107384224474260752938898004,305885979634683029876970070,461828554846790343225610840,1822468994867658184605565194841,372366714822651027402134107,116241764958,29856974740725743914863152077509215,30506011840787714231125196656087648,295005647150034184015811169,5397335743342004957008384139956039195459457634,36749283289818937463397,305895129976429694563029608,163514598081719703039442565708676731499,34831632655246777520749,3050424501049698372594478256751,111949288048,2466271563903663596975080739441,285340734711801393967174259,696981374102783355927101626065837685215861,83086648750900355681845256572353122935,696981372074324490308988527741520248083072,23204334447303388507430738125689474,489630011036498777707057796,84415795448678549124482310457865507462,3723878399124258614864468775561,2377056458551455663814051926669,32470161148251430589071,9220223581589710578770566136371729792775702976441353769621,30992789678531565876407676504609430,84415795448678549124518348053125010071,454574999821002989960434329,304682956502802060767793821,3783299521304906568672933286558,85080896283817780883480220993607144095,3793203040733890052314860622497,116241961634,2436495720376259463439580762788,2436495720228595412469614744229,23909826915584906826407,188614860271684261275112104,33649779844097590301354,35420667275173707649708,36601258895891119215278,23909718829193849737907,696982703574168056086794538922665426522805,288967363785980987213877943,23909772878986988360381,32321614270791040504511,85080896432399606458278514808098427585,256314707179050564649095874,83086648750900355681845256565642007236,270822406301289403860783813,15416493386690639906371913330037449,297431911243254763545629386,2436488466673677744489534001867,37191554706249824998093,34240472037204135482063,37486702611429177889489,470287197922664710911759059,459410703171527897864082133,33060384698677232177879,3773396000105323967916474634968,2466254643221347166923028042457,2515764992124405309390612992731,2515784337298990773598057009884,2515784337298990650452754698973,2515783127635229215281160000222,2377133843235266624492458087135,308312538371242875119604448,278084522940441686430323425,2218658173032152608243228480226,2387030109256473946003744887523,170161387157173928150219427905388024548,2218641246004390461198912328421,1393962083348219515827363953210204632257254,2387030107042054009225672004329,2466254643222373994235138282219,3763492480381408751883483222765,32173968282603196322543,33945143970446965805808,34535439789602838221553,31583672463447323906802,29517529023204852634355,29517817253581004346100,30107896891158669955829,309522645737445879256584950,36750039967126250623735,31436639013189729227512,308303831273912288226480891,406215605132538870822867708,360275538129065881879253757,442483380261475680100225790,336094070185633119124132607,423142632894712303955415808,423138205676134613663027969,285340291935918021595534082,308303831273901293110203139,253902021312832249476518660,406213243949297436000260869,295005647186089374683271942,297422908529495076428681991,308303240906033340366492424,279289906697023172663087881,19554540751508868847430991642235669,1257898213499540007081870234390,1257898213499503969488221246231,3763491271455336935668464653080,3723878398533908715125376586521,3783298311641415378067088446234,30911660032861337989466484223644443,35049271596843900279592537636475676,84415795567524424396280674722102874909,696981374102595161235098419262847787504414,493256788495342665231176479,493257378863210619048629024,4090272371908672979719595070242,4090296559280619463344416559908,113023030053,475123491568991181428036391,106578481960,106580185897,106580710186,484794898125908214825685804,489630601404366731524510510,109799248687,109798986544,282920816586768161509872433,282920816586768159362388786,282920816586768155604292403,282920816586783554941096756,282920816586768157751776053,282920816586768158288646966,282920816586801147127141175,2317687329479129040465861415736,2515777080644479486748745667385,2317687329478804754899579441978,2317687329479237126858528920379,2377127796244516895956285657916,2456355958758781233551977091901,2495970040015913402349822808894,2317687329479093011668305580863,34536232493501968683840,30255578934535570723649,34682797512225863111490,4863953572553265989,25680714368654209061704,23319495072034088424267,37783417951811477476173,20284796639806441709928708836299601,1198451700629332496592531133269,19797969280834683930549271726265175,18661797760679285456988463264830296,1328619227943653173536310671630975066051417,1723408403692193909041206793053,24795342688717003559779,291385954105665107338072932,285340734711818994744169317,3819512132756706153,2525695107773648276458404778862,2317670402008627025684533744496,26043881732822558899625518589285233,308312981777792936201655154,34240327906621554660212,270825064199759061132022646,249913038346299138246847887147439756153,167502525477800362327216208234809529212,155537688445777277235920120474265064318,696981374102832883205835612903788915725186,27156778182317086839684,2476164203885642158507327034247,2020532149517150972446897214344,2525624985795799388758018593675,1703601363063627824642283934607,210376116185319447156626320,188613679680063543058404241,308313128739110827594748819,308312391481982578569745300,308312981921943310526550933,1328619228024931396194343736806645947044758,2476167837747515523384649094039,2337458099824385558176601314200,264782796933714012697236378,308303831273901288814613403,2238410805652363463629657445276,11151717557364347468128461730841824816100414366,2436488466673677744489534296991,1980915648342037964773268788128,2466254644403037672546587513762,411048357058066173695497125,290175256011325970941252519,160190797717480926928280161294508757931,696981374102783355927101626065837685740460,5709671416650001142840272022768066078205318062,218840368692951995351569328,3763492480381300689674970960817,309522645611320888086336434,277153449070441320806481346283101098933,91546620856,85080409565402373451361176314947867585,20771544701697615231096797038842820,31583672470044662272965,2387020430027524740010880537542,508966625503837137563947975,5709682307679990462751960078178052320597382089,279289906678997778231399371,17363723546047939931266652725711820,14604939473534092629258219501261775,1812561850579875405708351378386,37191933081186291553236,32173968282603196486613,34535493832798366831574,36306615475246240863192,286549955535098258517791706,37783490024808610927580,20771693310117934783423174822204386,309522350535433726526886883,2387020434897429170862703907812,33650626648388334130149,1377619889186025468461773416197887034790887,304672329250560599309292520,37783526057994817868777,2535605884888971500864774476778,26043881727984345999176293940335600,2535588952401153232199535170546,2535588952401153197015162557427,2535591377779136125314677609460,19148892559436573398894741836927989,317309547632615659758158690172641915485339541842367482,593522905270037535316515603550956085777403,31560479239759029987970100188419069,2535588958451757370159563674622,2535588957861461559800857891839]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 73846479437032825464697953400010079717535492380326393901014414687883663254919496073816034670262046262025242119764031481573851247875574204360362034126610697190724069684087664731115295342038160568260100600571200079255933104108165267411530178606811536420413332309849268754996404146419907018191072153103086674192655592696728058016938247815622212265977137026700999256018901657791040516937972393665483060095865848877180436018957786033578834774737291159876207903976032540393707891556582112718191184523561614153660389246166285985479787482771587557048449137873244900634911928282295694027689627570732888917966458169327761886338950246139251286019449821521206789769346524362817129949301616568394463115116611641212460471809995905861758541538119456236711763601267635457621149824687799348132238538033772134216787156601229348857457765827494869084108446542755350926455800662250622570348827777699543209235952677357539641281278605643003215295721706144041860586820803066278256357209919158805970928216937243674892086809450935245131384155945203990212452173388919528502235616412549652415613850163023288733819973210441070496065024885947385806271571507205360970247959214212452020082688374763258441654824107675994624512271455668423827810706455680009153038843239448070302074881409103419842100665192124755545797731556789881053835278320860144123638840208424842421195183598667444292927917398528958665777014529132040475397114499780909098568446837595739474520667858192163219014155785720479890001155820672359339339597618804630387327739360756833027547467034787827601446262919792807960704413824861311806084556220015321208055057205429284532644833150242274988213424706676296416112249434387808535780083007935242283888876002338164544238598867357851163939043761286060268756052050112491187456635579089871364520978262856203048953603981838735919464264738159412050415435844562306260368243891631879443709485930169229439995594813674425540032416055762856358675342772126412915573932329858298438647692036346422491390077812094398651542053131753513901772544939709840718116448893130061471538656860439084256186703699341375701404188004239645411437898203772488145810559723766019283056244386052656561121906379379794334823294675864233232542891702085220902583078490494898260550255036265818509597609145442312545563325934149856957576195806593867750824761933288952122348528416948199726972186162338662338526483495609253430244523622997485058931189191223083585395551998598634270632983327350697387734773113501348629846146164520613550960890456627322278930938913231948677656486218805758117206507014313625760548152053961475651844465904839640652813561615274193776760569860075957252149990287333827672985435533654392146068393635626661235649725074793217461362983793543929446204010963159478758094340643571285543488939103229990129818242606673164429919511391137618902999074960538430562314895434617266663077441197958685212163650714834831372461120511749702095053890768142693396817271407633392566891746979951527009406068949417870158266712041975283422068606621803584032420409711796594836106576772957549678229760977608432456403725295936320185896616827522009742476450249677842483528800135123955904285185646435825864240339306932610331306000331071925500914905153642033696579107547847131395620158129375575760594772606247770539279764695398020641043320053912855306511666846722416154420716417939195954208057638080085293613014828028033211936948487736899543184662721039822116446251561687283758255363800754843864851591206031550505191948720465561558844933093226929851537297871926165986310809163796092862546784991857996754731793073809244419961720811755059709858896941062978221951473866622487826730467379046699928640858601949969506881698013271701208756221126166084950873182123418379797203252666914005129169878514917247085675224438589525155874816678654355591165580166732774852112276430713100157839705060511404194165380274817832825342309687157707381664015771970167657864959033911522009155732285643412105299810062299492199502974028842)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2832520458062155433599218324481,26043881727981984815934859117728776,19148892559436573344743789872059403,11419293828651806548417124881668424205404607508,1125473186273193690495435806302118689965776031868654616,20447055915424219487674521726358557,3733781917667456045622029194270,4090308651047897095822404162599,287759176754973586400646184,2307797108824511213115429229614,4107742508908418095,2436553755900015493231129433136,86238945400686715514073671397255415805476565029943,957876584279633307006795259034133265513687082907604033,3451264850890285955358113297411000767350486562868496319046421658342478,4549820300882864026704266680005937071204209748,1393956766192847479056300644272277463897179,6277823172796689522793899864803910531071997638319354549340,421296978868443109784925939606091930761863509352531169173455115358,2297837972314715717163786212447,159526183382859106899611762777817355361,11419277493768641373424431439905209921667863650,7847143503973658290392822614669109103690948312717610423395,1747774652626075496879013650460163879867551,85080896432399607344587011642351162529,2218658173031143797527308801243,1393956766192847460915329800310937283859677,290413121552115512347650630915497905099067364311776087242543662614128773436670,64484666840084582499340775370086029506998229332128105930036497,3451264850889182420861252852950115915324765751029220231362192845182226,51427853853799740301964676389654504367458397504640611181794588,116925840668779913446737727902890488277306396611892,28272761660136315666585747066131712239318899122604642306691013793782043969,1393956766192807800893858451092503752316228,526612886196505027718009146480427117646064047526349391488661460301,22828256851948549891852262043716807464056069788627911664616276095551927637940546049380,760349523363117327867562914303956915827920377867670890,17363723546047054487551114667234667,421297581519249559462233887819140725104809621778327726802912941429,2371653599589760208604086623049350439045585406451892608732889973560216809162806660,3451264847675306332343272301866191730642440545984814243796607174579695,14052093551021289584175625259157530748029154061106281233337994954011518163624631169016248809690623]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 27326141319147426256726460123701803507765042715298333428282226667835240611425710549850378028556637565258627102222515191666993751710841063420758184813932975356482598903161420554403057930154579705137134882859145403043898802802816873371027521382186373345186011494628789307691706914258646616309920991938985941173848058270129288605508215515162806559080204404478471372986761530187359453404596689752695190552247093836828922503143354828765319141554070724068489389711105441809715698216041748458401468147776810132266316716009861735343752558000646580285145855492871212118030720281468283552624957128614671966793263701834848449708023119384997011646406682267487766502210504404571711435808786581307794045264700234418193304404837343530415790270823088351032508998378384877081983954237142694039851550172691189976027795217928508178521861018574619945914184799540223140961906696223212912973289667656101673971031331145271191969366923151549650579393644191963583744176851334276009649284874137747347521784245311531893856258063990465870413108914906716428282723564427175627737422483201250375451348432590121507060306212498581469250911925542657201172825228944872012937299947697447644464060624049620341381870675896313157128517148687097142195523203413167916793159103727614004642235054847506762701873708785044270539182480260692943069883606606682452513948137308026019280677930511277722964300019056061209837283099462419191313152594820780343506479882622232811788639748225649357251135671034517765678765492789989908856811690220031111010547062771585631850510014804250281776259620456858770129232373592879463035363074671526899315291708093644894262211753263157654931201799190242082067688762768764490167709171973851476988472519107696364091549456816009543459070563755664758690055988673657207713126072376142982164597570100829660047524593787939672921139434859650125661362650073738274431929964693142527392159943709183729337386001075734357266871703119323317752126789244305366906856756289495003709164551063521513196154465732541269978178038605207202313040939244210796410924350582548034616927684029714949517824249145413658844988833771855492677116784975788842595958583880901200340317708891884100472196004791597607254783508759805373120221172058653092369068843965408902047431295623435296510793659877760369687151147732784463708368759848379937693353604588891044557266887252554196034703772605384191811634033280093168870582218861548416075382741299222412748242962371878410343765476470470207941934935178493587358924608722919363322929698545641705350905532621608820130153720328239285091720985664104562500663219879759114787040749335600720837041471130886341424011954961061095458684577385090987101884150126329989852446910431285658701357754036596310581461470694421277991818095619701185288886037561152683727118077076639607118743174485048181711785782085529113882311608476875177513903843228637326500153020229347235272131660595725036375298533768090113537259807452407565564240670168107553133491590950497994026381553471062498)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [766335836523033389012521076312666238072528769613960727,2238416850724183394544560215577,696982703249649489134168797521465664575004,37045314008291889780254,2357267558304572857436169508384,2238421686427551918456736683561,93546855044315598919847161296110470506455239628334,295012731672674566862411313,2228558065830944903022669633082,2069121502376488532262019579972065099388476,2387020430027524740010343667496,51428197150747767520108678808870239938716554243526694519314217,2337507670653596706381431478059,86238811568962358919158547779710742123394771064630,85080409585200949090504828480282990399,297428516934256610371114816,309522645467177110828193602,1388516896887678726222996641882120607733574,1312271051200812572689651131611051885205319,5709682307679990442941291343284903423822796627,1350403942564537833399225782042702287705940,5709682307680071592390374684877676746204813149,1043088754435653943520345222985584274470847411807052194427852611745493667922418955171029456758,127330170219196042665103284115955108782147707009715372553810515778899464985489296317093763,6228780282137381445522970502033270752124913022263361017752,2169124849521133493968584677273,593522905270057345984512122461195089156015,70000501361351699796523437183015362887832911949419525601777550789231067677173895334132780924356401091,164178806342230369147424784305559050181,2159163297520647770226830481351,748358267982670674033218837170824957018774923304114131,144902403591351316127886677234905126868,15172846946064592977805315045988311,48213928716432927122270042861261363109179630482040098944587746,36455018197933184128996,20771683409009863266485343301343210,298634195532309352269354988,34831632655242214119406,46773717464512487866581382519306392751995056822255,46773717464514481870864056954678517897794464258032,5709682307679990442941285587846704831793698802,1393954772188525127665787012375683636598773,2436495720228595419067758450678,3451264850890285958352730375353028975021948323784654902556308829771767,766340952135586864037994589494818189977729139425023999]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 22341036631459201203281511530755804158820240407200051156899723057385506230888655460026720906635448080225087546153774965140374208246688773522796539270775227156116984568053077843844381904920296532056623066717334942616025264483072236276833793945672040882623117711133743528940559145873216995063904054513756174516377259799604667389709186993548625482952205681283858991690627159109892831705474880734126856280236362490642285829749734049661833142589724958178263314633674843575821010057899677736192051970263274525858396123513134375631469719540065806687164614811723898997410799088549549887692087677240075796686079945728992588875155695469802940418089471113843055058427323905672432107162514056675996678735292267415898743728188873023862527392434398157331001714332967512006732227127074447663169103753378674502527813060738886394002921412613979401622408977667978801247333876548931946084969142894226501955111415060783577675209867176368618447182037625417261728359169664650388513336879509405336887338677257332854101848931050317954381618785434486634497762840616174092585897375042706181324112406460757049866019619381157082497040255726185788660876801814185970686258332520273394667313836180887304554652097433545770841573169380835111161489479660739031843235224389962185754820270836315018759494082831602361343058730089020556625070346390719550017605441789835941489763913605510422343502452645583740730033917795839579007774992360172819101035998056522965812376310759384034094629831484364656093114508009037510445813047047062732412524620370045321165000178723736842452471708318556164445754132859372427034184854670360463635393013551786520248321822870459246126861856448926076327890262914325502482138813033520407002753434156882767048489697037845420217618471948748482278142952751217443034301911188685071656350243920135154275420681246021107209195269500591717086918671344224952726704958411036021482272790795127640290492200682672412902661686137308821486410151387396706505705665496684440548697896159920472304997545536150968940559549108030070776737828129570930148985086874713663909983158615781521866274914325512405457065311941588249994434055223662545583143536098182384890013754588842326815410919804166868168454313800108279653550461545321911970728940512161989149789943420776797232395528345417671722391495246661930656636791526756016120754412746378224531200483842467651736944358089431697798315537756235809733431940656750030662021298212997118142194290624285869443581081705866119755326307638231628947039548277743541432403603597762354198896092721584690520399487809530211933386138242751116396679512773882115839700174414394829380445051535350256864616168860441469285927329748778482080136202707019279065116043609603709393177510489481607452731048301063966437607768509027133984484942343939099358508650443246596262976548405985242916692943672125150803314482768719943120119035520468110947249006923973481700623219834245763798556979425320664634952149548744497023285919641529180047802989)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [11419370051901996838595464715186368535549843457,766335836523033363089573451031658126267892672236492807,277154422952952319775224271699652515849,2535588952401153197015162558474,27009258248725089687564,19310735832795505179639968688543757,127329198869922205029309953547636702377019815605928980155784818187960905873121085657847861,69999967356441091669131908549783983385535311233428926822550873917471635059109551077770288835922368632,1344952781555551184056441846957677208279184,10705512034115008403044516337956453098408548498,5709682307679990442941285587846704831793731735,2357267558304716977023365716133,86969696039657153885121584999677923820174651300006,1339506269842891821955375832548627236919463,634615806128251206841987725763265886415280387403487400,35126023839124121131179,5709682307679990442941285587846704831793764526,70000234362972209683104046906334761991536189864898395560106011870373741898379762968637855046531160262,19148862793258991468654534812244170,27831049879125549850744866204260004205864541843812937907129736191437379804,3451264850890187749915625001707094502869584692873777637772302966790377,158193547981883322464627896496181090577,159526670230027536989824402081044633877,6277823172796689544548706856110261016361975491975703304479,47811997908247223259213321121438996723144646232332534769719590,15543115096425939990675390446093285309423375428153861895867638822472413341363458677065,20771544757314843635095898770250063,8544974928192972048984303073063926915740928465066953818926218303009213495995258241857413708650910,573439732583965424445741174742329273917110825370482199334291199471868832279829106606240795141543551703516,11176465336591960035162696620786318445854971084729741145417287876792962807343854146356199456054545477266764571184130772752266419810212331,48102849744856593106389466465258833466442039579474167785521085549847938760351046329319558352501591009181047855607,470418572424489431304456209421345128656790181090033399985925556281262812034075916731107091336476558824967705988045311]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 695256233940323057381890077511906990955921121094152123828500433702030683134553734455541942269098510942584094833157748756830470799944279069677651933593769003618708538577724697149069975490318539382235223636731174814261751013404872667890609479170869313705336734401167774204714012410590857725442040555302216402346448059274014141914116170524505862604277110298576812414914282645648542058620847338135944588843394159949960924642165468326821046787071528456633982547823410494588485201928840840859576095546536907810517323704271040101393708860698963893878597153337193972339552627750104288667106331860900610840153529787865273296065361552295200971444013929855221259783606033278390025317219030809990356062407178737603802224456190357165155167841601327399171818772528617685277896563670803668210537858454561115770676431561747124770073962151963987124349214363030295464852238546698260800298660482307464863111392070705832137386857074073823264205971998057952529469628033439991543116374700374463877677188489170450447434105989810545438082167365441630278724785391108469768337034710801322886364512360913365432738112274880439471425880674427486932466857919561849910853240399594035169736002738771792307710615838689472445535075523982498297298836770026140076031489140228460792915423265033538547826562939770504609773473329821103927487780946231804688922770526709962031263415014112393272114662512125814095012060396620123736538217238299283835600220797287944127076760424505383826015669986011794361785517682035092738360679573612496529842315391257837496864994536331712627231393156086605998622224617443489345639859491543151833642041014516803143955331327925123563054109067331968119437335195523091769574564498154148509251533477909208317616692536955752379301416768018462971031126548407321439187423949708176679544735957811464744079348806422505327149286619026539706593239219687086287487276273224958874666121587824058909456387546436594445158173214255559213830206218655773350567290444626945878882717157892554299129596595124878031928227180993276076120627474363612105037148638543239003979992524377773149317772332907481116881275957558556871202276607853452481435027323376864273165716905311189112411852908011181146371486670027494622434288754763008563835676401163555602724790833016030553429638639650305682828939621898559333986204523441986492703811185058030071340446337211789347726246298848791019143847300689203993925446093923925585508819064584470357028516479421598012186144816544597715255233045315221550522992972774114663517223820819532283712450894078894803797293812919290281191237411372593442991042676783431661221870897651811058213543517127563265521462249827515109661174607390972557014593495114614673056507284483328339798947217256223970554745435612020866829732304499463975576279124437729937323236661504895249232441273761506058930069957151313345022909528319151051975095260061072424293623461997859046367217652226528029735305754065206812763997509999571267504569876881315202504)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [85080409565393908461938744081897003604,297428959638095568348846686,696982703574217583366856150860193460918880,10304662541236600580203819610643133,309522645611320887280114369,51428197150765671093675395114968473212826388431286255645236034,24989077512599129068293971209984835,286550102514643874622708554,231612009524526326138973982899354128776033832805393587982294413538555650251652,32322082735325394738057,2535588952401153197015162559373,231612009524526326138973982903739927142139755076917729497588642447550472657852,19310706122233529006329957979200448,15543218847948142424480629769632384943350161374528217240867396148568572918198881360864,842214023493466140494311374987058902846284377550268541317139659396757992932157199267826175861413200665599]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 884758494320945110448931989856160583908747915717101178161395261308182141657298514937504982109303931142371758935536294312406189458431396302248372417504200437335417102274689578231183847295278094065810615617360489710671683744309584471421450724257749367707597835156311908791935271792533061599786138344844049271157519697220866281884542751817657056842513578349221117207890369675020815511690687606936205336714140208263321826158926461256344414369671414359608889170908518410498881953352452604058402358569348412325287163279192379362645650632972651102163549726156591559638073810490480700696291433364846137119881873876152955389798136283096421916476648983006144383094326368334596096945607281795520270321983803939749756917573590696102826440840124387273993009528770405576135781877000257428580794739951814868788941765364427835405336949540758472581071969956535383886954040998911571154835283704058299052596555660885265258530858109712057592965037389887687154139691247808078508496640759691844985061945886970388642673786408010986885942550569816175015116089172172057704496286148364364615059090915337764095024675607783844785831845871615113047027154438250249495985089593075816443382912462541718414105734146360235012677207997954711307501482743115724136627686809979409933493634674847390143440399272532823397888079922296993073002557663476806798137478241696473359280533785538617043235968757964081458701598187316522396846039103020268621085191358576340765484094008196443532782475990773147498182779637331625690776930215683220488202749902943289105660140143037691376220042030280590015230677410981250310445405555579185738745236537691544336801884369461943375899717998754126790123289067645590718336389289778802071177044460527984889220697028862181647196300651008728518917810064534201472342733484390736731456193508484315545206787341797602447956674197287827314246104038081086238766355803616192208435588630414823306185586513159960297686441644396705493009994399895653210592164154474992466130295659621966089887682233712909681961881592463443941438964477863167927072436529364208449646594248832041362165520398666108863368257733585900157377796832698796756374737974824584043894454574323244251781590869848568951251524291012104079574902610974656936043899284869743205774043855535845186346430535770156125541075131108962603318000700194084893429441786922457783004299820859543968965683864776648941374220152659294330772002816641213666400212248630266161645861550295685016482962414592021941448395921306919443465977584566558479563416901223701158966040232205476499780301741405462736048209000104389371158365809676116807221162233979041301169047428471341796254460219727405771725581710924995744650827771322830121859941794038141919635650533193194749569703188757212503091441536300553699871390361273540238120163015069256351336427102141103249296701418761220456280473588701899811856828478849876910245750785197091760248077853296743104972516203694350000423259097257)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [51428197150748133074027424279950028994833793035050384454720555,10527198652596599713235415390472201395166387246,28042438110221288938544,3549179592655150130,1361287663909043520254777381361671472127028,227305653569584767202827318,20284756967689808503898857316719671,290166990302589735440489528,1361289658887129437629985866436475190385724,1285060426603059688532028570113119282404413,337305357765055501694082110,85080734133492979066594167933251492935,19230042004891512724025267222092872,285340734711810198651149385,85080734113695610434880810926969330764,259947093583189105867267150,461828554846816746537983056,256315296249730074923408467,10348711021246370510237513185334371796296539222,691536856231969060364920366684918390987865,229723062631075845329591386,36602375944750834130012,34093618750726335110238,1782829525577892162237975370847,4143813095423581282,461828407020607583086943331,273244834714925284021345380,4050661917871631396599383661670,3050424501049698372587767831655,18243686561005654557808087485114705637470837868,388084079850297963568536685,308303831273907890179972206,309392423440785209928720216438474108678311500626874612605015432341,3423140386208717975,3763488853161210035830299434137,85080571794990405781694210867874372766,17525824341162468728607610947968165,3723877189608053051911195860137,2377133843235320667687986535594,299849025120701881922100395,270822407868612443466767532,374183153098463745821511475211967241250153042697919664,301058836456188616423283889,2337458099824385562577063779506,37634781048553328581811,3783433712218764044866279120053,2466267935355065087440246283447,2386957559833669985630512487612,3423138174298004672,1604558906218305766707298180290,10304682343441378528099473394310344,10304702164991035805212681543064783,23909790886787887799504,305892768721132856131067090,2387032521352242679496432884948,2416735833167915194939288624341,2535609513438380717724418383062,2505873560773170629250093292759,309521760131583148199025882,297423351269384836153547996,3050387024349290319090063023325,305891440483358999166459102,20771713134087214659384079620971746,203121970107112593835695331,36306507388855183973609,155537363828188413600327572470822214891,297423794045288006176939244,2466202654393805274084086127855,25680714304861597834481,2466258269556318346819215957235,285334240503053958726720758,2387033729982914386746694343928,35049241881443712377145271124761849,84415795567531677508404396564602952955,2337458099824475636768634412284,20609305291146395414755872863034622,25533266393684369480963,2228552016921805903403476589829,256318840042486368486104326,30830500685096632955841576960924935,36158428903343928515849,295005647204103770776640778,295010370201167567222086923,74445774203715786664649797383481400591,284125314881608709078588688,33797732162838648167701,3723878398533872664338930375959,67797524626382444011397843746247810329,281709381649664939238497564,270822407382285270320553247,81853547887129930875219642709465898562784730422571,10385851600772502340019491095223599,2060175245436675758910058470706,36601078573765005843764,243021246520722781740604726,308312391481989175639514423,89892877894509108081998732162947393482430710947128,276871759855834540557344057,37634654943364911504698,27585225980556892053241351174397243,19148456740462739556785849406528830,30698553024673011178816,290177469963009358474124611,11062509097488693951017125307846814380531064133,33945143977044304174420,170161873984468820345710939664747961707,304682365846738904432778623,37634745028553745440130,4017553956854799828,170161873380352871657843452785860681182,37488324131594596031970,221259843537527143557635556,4594082886394813925,281713661888771788001648103,2387032527107626828289685724650,1604558904890050121407663054315,37634745028553745964524,19960278086147424687326398017052141,308303831273890294772243950,272039746358481350119562735,20041358196073042856597324762586608,291385954105702490733387251,309522645611327484350406132,308312390563164690628419061,259946208121428378947198456,279289021235282238562311673,291384329711228145885453820,264782796915679820830973437,1881896165367509754192568360446,1881896165367509749794790809087]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 27417246876832581371265523100130974869095080287724204659666062186453821665119355918775815804867311208676271556700015076480671677111090773968223138368653565927189765456821241663026760738719299270994832654991870098019845383124853592792419366507367341619626705601216298849836286334289147032990342950122532406085009605596125619205603616687416011172915858846810834011804194115453153053155708967601783110647776085835741829769832210032772361395561017693584025471913556351562895389510376843713722541961787496029872302538644899224359469552090333465444630506174179378958441464318944805048884387073721273379620972867196793015784176766185806828860420856496438577582525522152155903744143509403410694111326964805057278667747976765028914219028075138510517025838532879689089006955012771358459779818372873641171927068199280038921993062347303488031795059753538538861546124894667483061024572187885850432690669022825969218364445861358639981495414197215362042658820202362615918868812345575288264327739919191285908489802226101447323051947563257707994402275255093705552043081591405683432156068948528875453167018000677588402184932312278195556492093990930273818682012464218225206014345816322650591072749909084633422716649660463780089141476315493222982480734381699132255809263674059057193701340145973056065981907990179638000256933123028364697411529922351614369984558983397310050941641502301405111206362474436425277661404619037906259067382910395248020324612470643011054866548133029774303038318281696799473535029190360521692157042603204676234683270824029914291408512831575125279363593247764283101902262650553407484852049520266341481691932870077788949814385857736496142424993211322225721920839713668096016642334739470740720775182531896479278647865865510816018757048764332437102513453794637549013054802362037643304541619067394084525207117565569945452110702062251149335769802752329588125203160970633214260389902559295388624866195538075024247208100575589067957423249345372828936245091625644323604482626258882476434629726750469150994550511359725539566835356408461512422721417614699200875706537848193387731886271181193224891510607964159946152445935178935873804982418111148419989236094804616715827220056276394536040474973609114952543847626443033039646111313560412080506879883623712551143427647395717169897843677295072821378269901046619032623348274152710974330887861223582586184766571785181412819596441114328339502876158326833385531376481419594674208039035755034148365159624015096550063885769820429733992740574619792880406201507502332573530393555192704200956468589003570283356148540355703236460810475804358789879934641757166417537734475807020658092609534265690291476794428277025987715279156522183379005528757619165867392080276152866302732898714539881989717741964625944635988767191112355856206661168091122982055485851903931125940177685137124989176523505797836167771616523742849751035271728947492220793718753234778193628373990047555916090384160855634511724569512040153518151254799953242393095365918668698024406646579564315304487025270985490394113280691194829522489639778134679200142052294787524873596356557362975383494475245913054787042694560277755737441624248323137110353082234771414121460253842472123036945089864253241698093546526702165648430517386610323017350001105436836607155674610723753595432139520064126420828879187756867756378123583547938938186696702046692611039667178782650443299082443016270303075112378986845650388402238063406376)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2535609513437822187798076268032,132938216022349793812399602693749743107,3783298311641415384663353433604,3763488853161210071018967539205,10304553583165017636569135665094150,10304702164990592434862950156377607,10385792154261403704605976006794760,33831970449157917228006705197620745,10304702164991478743359784409112074,33832327020622881016240913838644747,1263270388335738587675477683756637178699276,10385831800987052239343518724791821,84415876746671973370733302711711669774,169496691514600756586147933799960256017,84416120006802767036113277992681086482,305890702577699229794442772,276871612173775768615230998,11107099728096437515142092564748812680227069472,2387032521352242677289356566050,1881890118967272017599482240548,1743228743095197694121862143528,37488324114002409987629,1355827192138164516632391992363336887836206,2268180609716298261414101786159,307104350925728376260304433,2228535090779487476296339365426,10304702164991035156725125017771571,1263261083739698764995389952987931854806582,35420883443539787685436,274453169950472785764130367,1822460533715320677875035840064,156867889997223168094144632985731604034,296213834703536110908841540,1851340786573205404646491160354512563904070,307102431437614166920011337,1822466577016127052733388955210,144236167139355567821764193569286790733,2525695107773648283055474548302,308311653576219420471172688,309522645611314299606605393,3783299521305050719057461845587,36601583168240442187350,2535609513438380704520614157911,14037101340155854333073827189104217,285340734711847580704874074,36602663981590121455196,309522645611292308568743519,309522350535486500937539169,309522645737445878182714981,305885979580635433348996710,301050276284162520556805735,37634727007558166060648,25962752096817538851017276697386601,2386996251363792715008245800554,309522645737434879845342827,299838396859524362634796652,299840169602456078488182381,37486918810581583502960,290167877601823504884571761,23319422911065019686515,163512407106055497606972960848680132212,308312981777786339131891317,309522645665377289028509302,170161387176995471165695958634994736761,10526975420052253046024065542776621261952786044,30993898929631296775510596485258878,309521760077484977357627007,170161387157173929478655217190117973633,696982702843971547809843369277776825294470,165507790493521178977739732640456384135,2466199027616472814692344635016,165508845664166816708965192033545100938,1355845140529606680952472286009100484779661,279289021235262444668558991,2535609513438434796092506742417,20771713132869729046109493878726295,74445774203719413442108641271005519514,276871759909884336914472603,301050276284162521898819228,2238421687165529787589800861342,1388511583788788598091681290216610053627553,85080734143383198392956350007671037602,296214573077765996479422117,3842681952546502449131768651430,6032620893468080045755205312399306940441433649414415457962,1388518230497150359338124037827282993127083,309521760077504764539870893,2535602258554919064100206845614,4278471909355921905637561999024,10973186357906720902171249620041992130758844081,13783254489453086831756966835369917469020561091,276871169560024183193870020,233954512971094263882655052930997034693,2495904748870627799805664829126,1377623208685944369151736880240795543543501,2347411190672011249870581931726,305885979634683029877071567,305892768649057669907095248,163513705180270131314024237252435713745,10973219025011673613057445697631738572217097938,1393966072005812017716664023347488868933339,10304583293725960377582953639681758,302259202175839142352953055,309521759915375181712629473,14686178061553964918808936002232035,291385953727318742602653413,30587141411496276097637285905604326,299838398426794626219515624,3723878398533872686337485446890,2188925848915108681549890494187,309522350517454505678577389,3525789855851890215112350801648,488421675008216574398111474,11419337386788614432134642272214211835917639417,191033303629931729860304635,2218579583702166693220635778812,84415795567535306647334745246839348991,1377619889186025468461773470260873772539650,28042221911050895466244,2436495720228649482054496198405,284124281611710407660216071,1350402613011954167763103355039852359065355,4040824896299801541337764732684,3921982652528405034947448807181,4011114335356952414740185751310,3852658010328423739553097850639,3892272091585555908349869825808,4050728405987642972412481511185,33183567182852490835319899040194322,18243686587591431824131793075525755283320282900,466977911762006476343781212309861290228713744289111829,103690088353566879465025050175261777686,849415245194553544443146553105021904559895,6958524029490594052434101684971610074817699610,295005647258153567938289435,218841106670827722264289053,227304768017763045266857758,2337458097758224101335254605610,308303093241988962637881135,2337458099824367543779434045233,996465749962644021962737251069021739818805,1388477019642038119039463061381837851860793,19959772942531243344146863953223497,64482214517930086880052348843776479902779123682686322541272994,308312980876996044913450917,10225277223280415423052563871327168271781453755225259319214,4071208670963846450259012411274864033094623002414260471453184355246005,766340220938481036152568245560913285791075294329577398,160190229384142515656549610105879797687,25962752096824622490822376517246921,3451289534262212860313559048185817605121730474628080844981163399192549,20527660606810713099061635155107814,51109938458212846482502155017867088927081490854773019327333336420555519386712882511131850370557296125340981338111]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 50792514578779334948552534086225618845283620055869779416950689548952492325849140355937030264096256026366208257912982776942120431350902687626699859159124377453911632478827904243026918898227350860702932714151314693693529078579156651278065379382327265379766661481062574583265639265963858855064850276780413779921742585001159308811172578785504717343748241933986031114110615760123653239815291116367383121949812056248446656826890919738070669481209977446834895591097377742865217344660857348457823018866204146258566042513906417244932356256566701348457710992069712608570604687150866654103363044686996107846425536322701176650221293255136174103729083949506459439082176278587168786049481983184919275126244553701412807236520879666415817143443938236378057696676495384436904504857388159577759103458464479526943421650774151024383131438075640046948970598747124000344437235096500175324344833746560855217868267038948055697711191006617695596690688943190959928141778591702868465265137968764541170600794249802913567108306987048592776462535376176546754593385697016216300753827419497730368204442578050150064870986217049835569267532127990523652836776476232864450033449831896692748639569292290495175409377266756982531894931163008847614822712725510783447272248318730129384683841085819208587498324530232598699671399819850063802348438484972574115730447874659297330826470001118451145138043899788083754409057977929545826781858541779950905285470341391622017477689359872063116086393157401455476374721960247911915735935462161339363620659512649368005569350240825486896883056066493978288559271221376753244492904000157069426130425416290445214290207865787428728874253604862690147557397178635150792260722251255712538881803571190717962101120516972110860128459027922833801777218867998256362195701049752980557068266136164544032059930447010416391032431477407718872411611457764554448718588292856543132325031473061069199090203847456549052546172166374021162665185652606339721469206097281245234704914035297819959380194461309928815789192552003531646419328297245996116912956405487272674911251074267668859771291688141384803078434888520240049460896288390217857674127678453640184860111606917714194152648963237336369924155615168348458958197128154988828612591014209059928490240347487731324525550826776520668860671382503602341697371635610878659127993838869244237267661957800261387083484108231383228828028229747037142263936828948562960706354051328622594353437612985937934567606295836541721254166262916507962814419823393402827657411564219178737072732773008877622414291360101537039048190552767530521453590617174819373318009288120755445029684800913428537750080323601734787045681759353711593342493068056412356016491902599921700610866279665817336691068528595279854416673696427294432543595004320617560030026049458550225990933134083229495826069457778375793171668875388837374961912379313577875723955205211856077905022108104386690838935312215792930695739751990322258196309683006078424261078370714171916411302351653107130744607628670671043681794313264454732800765093911573564281931653114990647892218174230704492989088991041776825500381017812037021507620284692516941203662915182820325867722574551411544801414564096497296552385171753608710698884472065740373293261354323258124728932723818683581201665186435481926005710546501079223164362590032432067752839649973233458912458599354680458092060579448950422467100876665414600785574606261191574357990412651804026465963200985805766367524262431186654026902242266938353470088551557947901718098958911304586)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [31338406256203536190953034389061756095366822445610703281233967,297423351251339651318587748,620386556540888769745338886501724517056639802387308191345705165171,19878583880573357099700322149081471,103688384304306522110321333687047135617,3723877189608089100496201884034,2416686261453242209030447604099,270822407724497255390912901,1257883702847407272653900194182,191033302783254999914652039,19960198792695831695346800077250952,1822460534305670535827316449673,2466271563903627561578576093579,93547390251279423358467803413196323657428729995660,308303683627871313890943375,4040782583748739252703300100497,960859872355620429687499570189545714437863343667749273,213351479115639299944514897552012353951,309522645683327902709424544,14605048427976389699159347281404322,2535609513881012426525422100899,1312271049091154754894178213048485594145189,84415876746691316183847136778507493800,2129479336930903436314551296426,27156904261108635738547,11106990802509693683590545104107171038345699767,4248764971648702724182182470073,276870284008211258962715068,1001908273991405171884217436282561179296191,1001911597629351625514011511204796125028801,696981374102753636903678039636835883295172,210376116185319447156629957,696981374102753636903678039636835883819462,229723505226832825865707975,11107110601842649133228726528562133847828734412,37635645818847963881933,2337458098201018016699395514830,2525695111019770718121760629201,156867484309427891331859207531239711188,89892877894528383753919286097987841314745417081301,2466261898547962999687217291735,90986684594545522048185434326491015584745064899032,37193103907133142901210,745385575837839880177988334689208444823611355601707489,3763492480381408787072150282722,85080734143412216745436372754590999013,90989449925066418131080693117398019130566799925736,15416483478333293999134112167272938,93546631764605150583384749382936046065295834358251,217629671319180007539876332,20689870355155956383172715193573869,85080409535713576568330790704709640686,3437801330994242268763523742400910941817283977942606650879213218603515,81853548055924608972146806476300406804181565612541,11062323959949954315300864039668775702397493759]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 116992191435460970839625992445891220713693254739282453083552682695922098244370482711167238805570899662221729311232824299204482087300751984607637446201954296489477221407860778927249897927772749863567721420531400192888246281817101511637354359132048645649943657161282533601952061780756013763675975094196151254284280954654559468756784052851769310576081614168848597080855476337161232495103206972495238039056076132876980677751328977629414987518790742066026904566529661737866474645322940221089386928710537931283313679538339130522901411853449642654118885494928217289162737905505916312102213164559144558066736655503498683676735115880747737142010617929424989649770608262666184698641984320957181315745335756208854850603516889711596800660768139322012682572587300037144480545690581296838987895969290005613156498411506081555385869012147857976078683804343627535008269343751674304439343943091987791548907126185973951270658159974027947545984541933173024477956432758116160465520002504119515417705930949170567956332026506118084198201462003434202982071388424289624043822277760213806961675392903515987623367594802872846468119688113729234603324740616883321564696204065180531773455403935257860202922031490667363720881542132495700094935353963800200445144409381752998324306208262165642887957491925689088050802402681972415550140141580121087035736386315442988797028213781761137188159421851108455062766938779304680559211214781210092663311354023599896356966140234267772142642682655349739719743739913922741631270279897005516888498982222015390263818053029027023006699750771848529467903751568451408309203394623624214933695989920511251186040249141678288360238545943406904861150381927975924763527789300221848191608501838355519559137374248757045732002301482730723618568917509621691438246455882039703449418395917660428038693394610819914994432800611670753959557666225289669308773102122255519778402610808254680120592947202488624937448212101554336349208905385913815570386406288930146323499788797237417196261082639476802864452853124563112180721188269447972076926734023951027116817235482216846976617664881118791349809753330472227691806431083087373525862283757028743611040272615110927315634094166089835359112487491376861554160195768841574535109661328344352777553401025001703882481306594682830135244729476270666252631956115161345858363381383831451078766588364124479064069399987448086345344948356009498858733323362431292083592014357596096831186423457988668789618005799424062868140513434939587982192221326032741904310285442884022596098207502613767740882881746499136815621594571653055006400945448677275979390023978425478303064658194244278650637516398476318949722509473473600433168844326138715163632649196403253586330204781910626283600409703688693001673384243172539006853320578036569427396590097883057477478015199771887070272530007432447402928899372731146673024858465988704191986821148908192662425955869089083466720473523974441626672520982004384594379629280966225033369604399174398975413723464359522968682178390785511820039907826740640299420204969672529574909)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [304675872592813963555414657,217631442692999842339496578,14037091436634949591913541152285321,1023693656715189015171937434750988162310796,1023693657201986665999275604578154136347278,849415244707825236393961784258111598371476,11151407182623355882402498261209044547867124373,11107023490220844523708526930742678531662029465,745365112629422440009730565187676352694560011708015266,16633289379877747658523402899956387,156867727846897155285223456461086925479,36749301304219057398440,307092691448610669678830251,307092691448566669349495469,15416453767772203485967539201745585,299836627539363550102168408,51427902905617976116859247106533650181145869075199607629030268,217629671319180007539876733,562781539776297100943565403614263385664717637150450566,10304672454430092307594128318243732,418008781993326151365831213813005239552560387948228313876832068584,68698918429723767205025073683381760945371376133098,51427902905617976116859247106127972226520998862311119458804718,8386098441127740464760071155112316045592634360,8386098441127740464760071155112333645563438075,297422908529473087269970940,15173054930871966398615717850391551]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 4774104883417876840850322881820262613292020176860048500743038816289263926488630548255940292306504531794385882941039713140890056262919668221985491827258423190855640662939246101635464449284497777941875070731828036091476423048284235516320136433953739755921627933750690623933112251406339360719789084339080877919601485750539354533644203876829029654232766039047373496913484345168985754676739824550123039294208787711454993658404312947499809978365519140102185989608174584004689735638000515986384701297081136844744234862605570247898946286500204279479429994791350944045620620659112845049061171526951958627367701162400952089727594460784650465244554237819877597434431449442796057949659961996540197893412163978003933221007706975012557964846982803354808061000454431955991530762805558164522129771551893349150554278507122822477542947562647020219920284889524573166328699030099768974071618052549589041778553301359669281819382966471977439691636310012948188390752165164315876729511097419957051145888205293192102518120366600457452965913887285704271227987459912847229222603543926081290808904297736791898203958457638896887866857462207368567225325861748831699959937154819549775232862241315091410860940903989067096269155402501324720629627203099463790688093714058374993619473517376359168435763003995735944941441175190179897890853171327027290074967593376586694686282865108217568099308807461769669286959536944412987156929816709475619503613156174818098096222415845267420543014339984147302725120967740951434310648479595744670756720688195425117453456627716173603910736525003883635885412568674891250991073790576557986685496605212918698240338380077917527712239152130324653874904097272721179213519912296984700122424473084901730666572881069741374824982435773296002878034239027475316322070556002895976494028153765438037231264394343902218609117333051705321990731080184158116141723315220798036817291344136906456236453183264460460505332837583246250934801759075344464256881238577852502803237242506657037899772698937667108305029701902337922584946429573521828632367975630739723898266637270058824955842082916382677601029399447211113321338425483573993768112834589540148873354108792343043014587141736299962420383530148970792614932767696744026240716466596558924556658486399535284317953877138890566788090995330369252782275338071377917342229327087406950936391302367386317325552804719259255994728112267904909107900915360054752578980731035826585167887173612314581185433233050318035361337293743496796716395564956032578060482148528627665253182669708532533762982913668826075392127574639703006971431819803655356576582894066222800192425817925998519787498158703820678692863158877923254879714783455834366327069837296949028160836590817574512372135937781968369893083850957453799821151569615852582771500808450223713102809342538158477691287142026261816974189497520759251938459990548160632876721134553260582573539797370892544008913111826672604845711142476896882572935879316599190751578102)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [766335471058159710718084083588838162548682990365320240,11419326497752872506491102102963180011353154619,19554471362787401563937948181898303,86239034538306042038014654771607038623857062585482,766334007415645393579087896694258658677894186099680472,1634276720863646549063301473497,217629671319180007539877082,304675872664741814146573531,766338759436843705249650041879711774185477216213542231,160191122354913103394209757267808363870,15254224201504966097470271701951840,1140480255590481630351336798481887972073586934232655210,421296576839561187007922520507551548804341642685594328487196239291,9991893655545851729298167449168416982453593540,528238301330901232846519126872125118395405420268477528930356438472,3451291178963006812492301543726108985783750368992521935269781803247069,3050432967219856553932525184478,14136475200579683564557762962677941619094102513156805390927357859388925411,91352327640050531388750216569868418532685118318053,257528799204034895367742952,1254934030650831813209261289898897847810508008090784462245074135542875005211857283911967254000,56248054853654852443983110341573520131987119062675777176937977,3825483055347323281070230066113280890452743019013804860925,61870940187027934433262155640294507673729051303771659619739135]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 61139551127434916980172789852007932549206051764420653665556884121937772585054735832503717389148203270960241464243291393239743954247429967860862854198930651853065821648877315617041348409367963362215018494963219579427189179467275481599069289375767972387216445965092124185603890284805339129195197309051315151561136292254856652611791531236034230988920776737305222214248680335235178655304814520788870421723744812429065528101400022033012564980815665226793292615520184165817169263395940070759009082891994403562215385026412989182274012474359990956863558694380429738773609026595523841339613549092824598182830688820116242775497551350230026947910227322726443408374958089893635655505705877130810780793612756231210189349607532125932976820662407591367195251921311840183754480523498229200767889834552239123331258823689677686184763190383753269733877181603118798726354809266293870413451423870323638967761125290885968686888416687929287046015707672280155685691184630136466670244591326093554701491380286109027208480729745370608809683351542307096481962893784969603976080704176901075373976165209625815339693047503967140435389236491791937936233849743321835251551014368448648253854077143176591165970123082969994043357444477292115714502273551435024184140723973042694269821015161985380109157960271946560276430538628361794593967726709721652274944782032498260748883259478441293461399295948647620594736719746464057616455430828581180729220917528454427359506078519518369182323336308035959597351477207848239353392934834292996319061676381740601935945247738034308334913668452640402215689883908974586288261390493097606195467044943487690269725636862610437668122678464457924548972049516095887041676993495993032782536829316929619644765235438013581193592368463114745730592353305413765773245590626957934187574953729905336135828449916357405554919808205426999266873287859946192964729884433722755413194264249395775484571257154167086672295612302703640522499563911863394757409171566530433747658985394140178697551988497230304083817533084183303048218307974150621192756533792985284070637110070105798470431100839349930136616093921142038774696566367349195313506232017495157098932261209224064977872329154654668039642429848172770645385948986180022631056049348003351121096752833147474787232278905997896070679663515269924444210989730534638409374331886569434705604224255351001583089219987301669331171454692476474100339464352870753290373545701010831281877834135887558786146276014769518301879895197342040183483305106794244424643691987259974395118100325316321855086980758490800988018705481187641136983356686066420476600188245693615577299303579840099649064696745024191666967862201177951406499856365906260878488787076395106950585863454469946055025328699830099023548072624286410352111549716788165677892200066034357785837332287710244860351490775242818018164664436638154038577279168555967507164623857503222843507607304133162758075195783805321845596481400972375961135297329900169544118685346556412610763284038782296154035934486096264199166267372)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [20122586818915908034979266218960539,297423793973223808626894626,766334007594056802344471043448862238272607521906501548,37783526016212301490095,11419370059878176119613181171605585470128269232,921948852941771990783885206435488008131082279213803441,93547390082499369365682325535362518371271697115058,93547390278502012712142880490266292251970186913715,93547390213167798263322695505298367625070690314164,93547390245834905487732787997782329938520438613941,33207976850400554952630,31731696813386354173879,37340155633507915409336,305885979562621037255632825,305885979580635435764918202,93547389989941900624571561593815541247434803783611,27747164064665387050940,309522645052762382226630590,20771713132869729046107291097376703,20771653705709708188312404438689728,301049538270257989645084609,454574852247034997724981186,259946060457416992473524163,1257880076069948437562737534916,1257898213499882300444222695365,154207811066227980487726107126255200198,1257883702847082958498436786119,169496042942964940166221211497315313608,170161874024146974818928713785924265929,3169280050826692272139925956554,1881891329073755308344841185227,10304672454427731124352693495113676,10304702149267915897954249730959309,2227012522899196102722949822173450369968078,1355841817540865734381934938523191705741263,1355837828396099185023013541350424353581008,165508440006055502898292060618570377169,83086648671663730686843616574586234834,736403917659438176521336197250976765619235127888324563,1125538955407991090538489326598135263804447625459214292,276871759963927531099924438,14686207776951201360234200389527512,19229992473986149482854914982815708,37192960029470453770206,1023686345798863789622151651039031749126115,37488252056408374028261,20447046011898444968406301624444906,766335834471103465973118798054903133626382091822180337,155537363788557409153094618703893243890,157532098346906628035911611146004473845,289508275187805258814107504739597732002551623534800423475759025627243555465211,1532004244332083930072132911682886813944173501105043157551784875617255994934867671403458668543]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 229457170545799683909963031303456249050514397498742861761229085550070068997547637746681811892186988963913908628336135443955995490864194107541512455520114289540360757854497559200116116613471990892984270493524707757993277961471290765146870804693410286310270463115868039240321870577217258515544526410955944389976781804713349276026574173522863976460899382696618238249385576422410975681700653351482868417941477139968881270381354299993540997762558704012774030564618723365968213149464652314555109696832639354750057276591267226699597879212239774474804175733699371846810244769489288428102926818427395943003894594766717324175026222881742670905054082297625121730435591928730984115666727106847323713011078711256121809153408692921137788667767617671002761849699909573728353244596238829870325622055771351095890835711629085812165418247957369755892143930375956948714995909277017014325660041972228240618813751379352410904785014685923489705842083733944945655777653392362329270225767973916274854133043102503268598674999840914667709537006288492390204394740884849737792287071886782596315772192193843427556832303648593316447842746574847454528873325174526809191755734066146199141291550346372940588272286997816744565491888710921266390041813625983263659816241302326628708321652220148456490263286726752148585546692574050568144805529336852632035554529873330789652958211923917522719105984995694403828498521094638067083344166308598736350785679657022718194231401492208563634184237757639128190884761051574737770640641251865270888968099899125386056487202581690189626654042371854473725606828302177230077090355499883255550705043679734069253458494803447924725358186359416989866311627129542244025063246615194150665168931940287287819351664276694925595981826367183925806398707045508411659068805355098130100776742271821184399151363432598906195239354202800935102708109053537184272468026382299953096220265923732604256584671000792799150850776595793890813476171868127425701534353602947097698725855097574831394707433715059701012222736577460677713859189849865852025857965449437811043947597337660634883763584639345205379916304456267321821382136473892779620733098241746027373651222216976489676272611172119133523739028205466971800586105282917724202624664135340358748813451322765704380982352799409847459185993998447117663860877088541283555906342276176301147510132879285442917207855726867939633550506765101061707005603547464392960922098701217421667203812356767311613972469476091603169103203289003102337425429873148456706904122829969467723839387154901184899461445031652764249504566965301232300349221399790152695147489133474023461411389845681519968302426355542358659339244223227767175095434149870428142133119400196065642030006771143071558020459358669938524602169208278740119368846088437574016382653150960773313972986653861226879226931383654922168527769206366586767938762284749773360772976913368245149342036933909245423086391764792946269721838512488323362178110941811577921808078567549850430841831221100288411296632455049665527862077215164880467652911884065278536082584569047381647174553271657918379168916956579720777170569413184)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [11419364609377805867747980109156339573301586021,20284756965271809218648416914843751,309522350535431527503636753,309522350427358332196890899,276871759891869938404862228,696982703249649508479343382827343434721559,93544669299027679888548297871227878336240477415710,2297839180797813478421978196256,154206675261193696308501428277889607976,295005647204103772118821161,309521760131525973862295852,33797804220431612356909,1822459324789465032247671531823,257528946796050267701946673,270825949643542774012487987,309522645683363088960825653,280497946928776286155483455,297423793991242609478183232,166173459780906356629642006788687604034,191033303774046917936163141,20689919883639926606610182146632006,2387034944959824495105736059224,127330231016531772382757711520495803730059970992049012080190372273078135708016039011691007]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 867366945405153988136389356818477636997252199419880305311558862917362829606562510952775442646609372917081196798089555725513887123799450088117277299448296018391278060631868859353257899095753104149719520056776939958058607152981521723023831719108714914581052043853708465605869174492989546700732903541740173861179705495907713143806427893130984847069849763363043009928660328193014800770866307696346495647576397609419623525288682397031440502527580052753924891181379856765352586392189006733105309808778753161072738070568460840172587557696949320345880918053350751537382279792677418712816715198965072802488342085292413484517273384077521242249468216266364049368423097206485009597435681146394444965125281220093064661742866833788282151447999199720365357584267700819727567952233945412394835959376805581102431448520301643069789102345406328182204451221225196468282108973735970994965372862780550388643947975979313295611746979911085327248294649284383087647960795228592614524629478971489088930848686234805773706651409977282119336785868153856484949689199886630521509965487202586365886212626570819424929890371529425498223237225786608725606663201180162826326941190097017563682076797334800913112616155209450690815575476198470843597296527493910667928986642669711695712841708289637067921656864324015522841323164079107290869335929562516071145077004618415956775492585679697988078841268456815988096074060565981061884576113523041651330792220961325655434004633071858992563481166797698540628724617232444358050542481217364236198486967435839259213803966256351230381208490874963124358171761407562040449990523445359125999886124507873497933094987819223884443288694504467717299082350413492331378982105585725935491205976650665057662776221563410326079934706034486703085026406499729683311694254647640717950248310984378591013434503240907614720761416342151205090715056424838700953869641862897256810901839332770798079224655274118893143672124097734584013023367856183706728737369984931630896159091753212362370432774121842227746024265096683371314818362084810166141182140517140629018510750056643245868192036326681010319906308841241976350566926240664928809853363632555427706304807160511654182719626854862805615147416773766477044508854409897637316927699702666552470908966920566964097849092902572750140376927750276459803795524256621496088082587043530712770033921174051893792847459577195340998028066244600378631885252019615873579567674333402095269827666803200493779032883095002805756230370287603149062169860418108003386310424836040947404213071510305861364120459351604306595129016371335187733291549253225778508630142082031402281657775621222663503778155293855305466990233098457064167355788590980336930273230479720080725962009506629675388915252559856663426701371353563882319438537175633624528025393168554545234390102438131077104084605934135809865259731448047537537435370328571975421248904687379461548376199960164532010199096085089819036813351383906749019135150603106710545522447968070070407058642776927422124012)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [31140950614475461438000,766340951912530382145509490787011340380304039740320364,309522645521136743473457773,286549955481055059231255162,3723878399419406447471489755771,37783526022810445785726,10304702164988673973479291074095784,11419359156880834748940756218277566672307890865,37634745028553745443506,122303256102468868907311967960690469555,126291913823769722112944677404126489272,11419027014041464830128130486648052844816378554,19797493856243254465378243482364603,11419359161533132734187961773440891383289096892,11419359129631579666064837026830290648275233469,20689919883639926498482009647491774,218840516320954349440084671,19148456740462296870959048230316737,15254115247062964247501100112816834,19148456740461411283093137723894467,214004812880342056900111045,204332816153739643618994887,276868955662456549825981128,291377246161510411371686601,214005698324057594958588618,214005698558268964837665483,284125167019377330106542796,226094956790444053603691217,226094366350518506822183634,211587256515142956725709523,11419359164856202723650251455700409033989958356,11419359160868518736295503836988987853148924630,116985045916353089963943431456661842652,18580549284859857284195152294718173,20527660601974714600640344528661214,18580549281233080221685624165247711,19878623499493859681524119596051168,20527660603183640312168582646475489,20527660606810713135090431637203682,20284271691566893090003064621771491,11419359129631579666064835698664717341187517156,18580450235147833857084915903769317,154205377038414166710456930107738958567,20689919883639188628719061265427176,103688871230718832227111657741396880109,478757648013721317204175599,12657273489155673152846862868163316,16771837404489384450591941573863827669372414712,57004228925830801811006876685627080265684428040954,57004273538212893799881506151097591940427826473724,18599670925443108297854861726000468074332728062,11240599273716798368638700259794992756369107714,1257883702847407281449993218821,103688871270337749187594351446072371975,301049538270257990450391821,270822703088575216857525006,154205377107742435687897043001334967056,2317687322395056865618732919569,37783489987423336540951,37634672962161467304728,276876482852898336198142745,3644649025913053013596536548122,10304662541237634246401288803167003,1388504933511168397758999647921365987502881,30505942512520507894598563736070946,3783299521305122719464814521124,36602375933722696133420,33945864616753132088112,2109677132005669840430759291702,34536232493501968689978,1377614568541662965511418088807943816227646,20771713123198322489190257431292746,291386101481371318921079628,170161387176995478250362725197010447181,11419359149570080772123718917306627840765995856,301056475002731200464694098,138253424055275183425130625803559512915,301056475002605855333821270,1393965406418169383378602194432713680628567,270825064307845452188920665,301056917670449016942242652,2416686261453080042056167861090,291385511113531983544593251,32470161148235592412006,2535602254422109768261535935340,297423793991242603572079469,142243623358560248810873868193979313007,2525680601992122576208523045744,257525109368818199826410354,2367227903445868810932587473779,231612230528694076463639235821568825111836111195612547473801663369918175652740,31338430794094410364947687614224326265729147000068661813455783,11106996252345368966438022740968705328600198062,20771713137714434011355226959653809,162181069709961241460037639436510309299,19960040339997728289533482445876149,51428221652717854808732480101207142752557677379353734053505976,1230585336452206234339312798061308301683641,20203429250403631158621121228450747,19554600179885932344487261810600892,256315298033360053704993726,11419337386787721590118290250645808495532583901,57004228925817505717906499602666406821731595234281,3763492480381408793662777601003,1355845139393455016202705021303807718337516,691536856232048327217488581724272520571886,257527913382010391804914671,122303174972826827523027319693155118064,160190797390661129779300719246875438066,2387028893689268060276178299892,20771653638002630373481587023948793,249915310332807878777754334330743434237,1393964075810533938533087295309728734653438,1792733045892301342631604923391]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 162645178170249198985553482648226065455295398146857532122757988969320038779991913384074535372174497670557055070144340708051693985873404063491205388818546070048272099106103944037532795544472770695161155813908542084271112179585192892686970759917751848437530580786948432785897674629206470334095488113529940940563363750592475814523724481467569518359236430834881408443220607505460094058637125847894515041205494892649813889914113738022469192969241683417905134135529616096534736725869975382388338949941727392940071978906051859233649307580322058065032126837781483055679870035097600428832632592969354817445418091995029097962089048545116192630999094352341518197992002678800690533738386987872053848587104106431649397300343952357916757453885082408612969120593751793822638830543746361417813369592954620438032455268356735335076512541197337183694912229500711781791644842170723049605858368372988352352549014211636160092370951816943105506420568279668493009897404450277285826866094533861769806322737301398477094642291846987288921914597250941706138986913770593179147306607071937444101064429630226047638684308023665204918850968947158167594470040276711088677906300553676696915560220663517290637847305350943845816205337138093791023664791914313799112932340097931186188788638674587531200407888887136000766547825786958717977914868134319434781593564422189235790166271758871115752635641930042270334515423859081936074367728576413002966202868398480282115512655856026973737365217606036094338866142521418729421622523386896054426933225955771800400613870503567075679712802673083389624410187901383538367638484515394315057979124842449490571597410461637588506969769992397841596125743338274267556960320678225027504019892110584852076534060775808824958116539884769570233603494529683519321077237131223843278192897765198369570604623064464190750854318779840553130368656425514341028805633863521890096477302021711724389023789789530868898853584050490044085807249996610460452452593974220083776066732940252300403135633435092634904689189998176571183459620864584118660761948855741193884678550457263187812172578191734215787958001049917111522543828098192018612066419587035038049122467293379709014359500754056152689943109575986727723059228704292428709238953141990020574740526079183729727797406784404687325182486334783309789620551848646055703447629630287089196465675999292167730689961296462312823239330701323254795097041767478439139721178841411218024842431215491218529094059300538402369841232895058622559162092570457021689311637750760289215046073433476535335689974180635664637272957909489465793960588273263422645845753523268131540620782022258067360451843298605893897238121444698267025145630206375787681038735922647780916558065184916586537001025479790181291552780548131436558610167442081887982135657329537473086099243083193655201858070108564745587617618381580577255060550862312334064930547626441560075433333275035558047058189782133175994516409961793397292724040981795154666412760894657981372248271500569912821340592412102783259513301600653583450340910269476539429263400956674779128546264013226502383680161875597289567151823762534538304457125826302277515589883317010140390871875946401727666723677036143846951080261805169647835611303600062003211862864317475174263133746943146192040328014391650550619453015743360871193618081049490008529078360331257122312324988778991967212269594227426126785929388602946239128412756853354525268721827937315663457622672849479784672698844147534539379642778339127584825738226070399148564446290097835868799063454659291558344669301268337545789958521544)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1355809247560290752164305411846320767773714,214004812880269489132678175,301056916859772484902071328,11419359129631579666064837469552148417304472611,11419337376150895817309262817341753648527322148,272039155179947862596135973,299847992139194518105271334,25680462072496139054120,30993245275525609444835444854238249,210377887072750523273980970,231612230528689139146375638446364346799826030233473240262727382673479110110257,19311181543195081131047526446541875,281711299840839214254926900,1393965405687982804005423059013111510871093,1355829185899048371095146691660087431146550,154205377157260037259005963043150375991,249915310332793356762895686434809457720,985574720866027473727186960504944535153734,20771653638002630373452968583113800,218839483141150066235812937,766338759883163536785089672684258714397594014949715019,15254194488523662635721219266980948,1339484334416875763322532939646960183159893,3723869935610359491758892264534,1241475036807456225770054395005694395690071,170161873984468820345710900052260432988,18337150461258248916294375022931118,11419370021325858296950643397544573873704283459,3723878399419406489255348448580,11240817055096566226334727422829685475237571913,170161874024156646225485613223910452555,11419027014041464830124499281970631266999872844,93544669299027679888379824373133266941704659676493,6277859073851518637521905587843918472795230215801121156487,6277844108074752369076023182150889061381562954251796098487,41634785152988718683186273809029290360365120193476388854837760216408141255,17228484527180135032903253888387878564853708186979876368549743999536999885,51428098933348371407470781908180162432300233050898690026122744,2823615439707964768874544515473471890909112657615533812778405339801914416126897663]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1987806153004846405165226361431600494928948864691176372066266860375774491027971274608245482231454866928237092975943887082278390770882949690774476470246116482976071961518055305183920166864195711431581863823429377413502694314407480202213651291415017250445633523495523557715729513863373752436057539413718020788120527747658633904996917977179372211614333744938917759951558637205425322208571709433406948398687936644861363587019305950794153431575088067294809649162407211498919540866706138971195952682177040564874502704986885686990358810764698997727959810784003775792558694961520400890403606785452194797859119902226740830819891995541109066965098658959197435165578288235494781221415307897326642739001570783190745464630328464407152953260601537120525244237037995567632822567822847698914866789877717533058097941718957133945192371945167094092433392571787868580851156507672664236898897360113294397614767135470740729897102863243392162022411179062871048759984606285710828333192087331271444723450250403521611027147742254923399144910441275569237306842661049471114388654396453638734062199913636662681157959026410682132772608100358696252510073734883518451574492458260569543458702728299983434624570316388041904834603767732205192286300352751648405961412420477976583840732901156250449055050157025624493769969854848281143532374085800732819383120264528768625905248927913154821832946426072432909837211532571595718550670480014388844758141683655676912336007811165644132627314553213159295316561624940685578465686996819310607176667644055120756999236224554700375337401797176723260234787072211921610628537020772996044688191390829373848486542212226366697745326965306721669138763107560514303214624742542140158974134802949682153644106633335960288967203871180028342733760307329359684837508126645605091311478597416193836027005772627200993980814247825674770370300777906538268024169999782362338213775506576938569527911202374433057155079840937309571612564283096807892444309106409847911073167851566267774384984939418953550089811417155244296275581865584615766248035342583071838871109852781967693025804245371708813227966626101890351034233904871519714147651513917371279931519237866606830112249385724816307653236013375063833391210613234879477988758035572542555708829238977941463945614295977231830703392066985294009588076693833075897479376243043965720016220785650324226784193019164525407243304889504343571410432692297108045540961810253208595678919948077964297027478049492153923928212733419337250376734520177235478081320689141791622164474133179257844738053654192990418719168302073220723746668022088702691289596925186869520006795755997100747758914828512342982069348923110224992311582352236627061379730154830936161630987984846716094856838143050841534566341010970003136517954873914308006955189692045311426937822466241844310159976973872435764817817660776478075931167633415651043695226829806560026927732389804193629583073473122433109672260927521998174931111499063765082278704001191518497461044931255419669173889028759357860856979382412133789067029947114039982655927026679484720923890503730917322808741420272819199847870)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [11419027014041464830124490279743350514624901052,93544669299027679888558197762846241150886352924610,93544669299027679888379919878568164402589351161796,20527660601974714366446566835630023,15254184585004086114337955953651657,766316469217569681755275889817911055391396680663183318,6277856080696165383832729107004461526951625309094455160791,33797822252425529307096,120309332979145826936356900194495639514,1372143466029803370695349264165075216642011,93544669299027679888379899326829573236263033384924,93544669299027679888379824370329289769512801710045,628634167622506078871802304358125698129464899403596017748342091742,76737569289856699081030554731135336738602035371223114616549343,3451189148037917379826447774272831179787375448334964260969314075422688,526612885068591304258194215039564936277828092401657173215586070497,6277856080696165383832731135285035973375907959007412629474,11419027014041464830124490279923494499719720931,6277676489913423901881441089457931289747532585032076898276,18580539374085102873954442063785960,1867719187130726344613680482787759387223381768434307535296240654340186843172876287]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 51661256217590301567531691449026028816057912937688672333695052741846779754273192150624889961556489081978112964166792875965635367490268689714953141089850849223211647379990158848148253419759249922570957899626941224506872920248460640897621196706528585786208476211094728327421951356685330397691355137643302281120216297803469207996338414126292849306036338040128946978467974040026578400824092462006279704268023891096904717848935204437953889093995695834931340982572975933704099668459148538122957662558689746508416482544662171206259020611963055088650931020183227245393074315891155046599285864009203527393974192901591471558947913063257642352236141064050129096703576886856384469184782336922611129506290380316576085166560244275805577371945764006494448971029350550745544068300219028915317656500452896301766242429532729459298394055715223447273778333384034403037616780336201827852901078225438653918111468077969140125073320770118843387400760983967303662729889850777039887091573276293005047749834379222700257922819411363808021170628948611271950612261970654000555441453453656456877335080670489624909917782561926276096173846221742158225793052518670316406587025429428279259585367842570422639809396054013101193143119749391099434981443132890948394880859379945972584350159677702305192079497564379719957655611411241489353871207953170242926212262397926502232638825616334919996683238327344407143831747206158593833755927891783598138946508539022584234360932507214097640323022938285915055567773882947263001847582784651002370966615393009517243476123293869874057794133320736487515396067959570297846562763535385700063920427805460634132602600199672351783825383993770845475117955141837960520795902424456419638331289200211598038876097979906212957809876883967598796869926669828670507871494376348873570581246280241881795144808560556884351485015799544334878818447777765600343353745776391912319626800291862183127620322794794388111959773067610260825999197882619955506427301439449686854245057257592994563623953863841687508438380235421976887477922116607856787340351370634007738152831807143665893464256479751532488736168812483161181013749975426819280779358948398414223268891913701377157997862198438764418886664730245416785160940989497398488004173091916273290563110212397760514478676154162943469109489066376002655493466798207222600045359472244189295204986175969835882657314924507071557588834508814689455442006676592494175875723077100497388955366207197012754336311301665166736306319103165987470972212850373726056561248023375565745671002475499208291779836521682879933381180961345965213776217687432851030589316804668851036497543934811137824803814136541237543613309222453484019202989941079244932782035252428356723734770289286941754130826325096116948642870513833196821096767111280251274468486892785162032987300861765967402604372236173936252090246283409474854233359702427970295777225551895456787300348190853095359259616380625309595847797996615954329150667779312103341)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1393924196049983499771055942331690933694728]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 265 s16 12288 (Replay.Compact.unpack 265 12288 1077274010621800961234649357354049694873247098546755968100271425192873595659167989063588432404862194460612681828192704635708506133203162854590836520085292381526245550330188761904253199309788553262812624370047886766106100982391271166846670220445441338327489124565344877969640053705843746706974964258677412295159946407017642466447205652805977529700796626787884206423684707010568160256586116093564471200340656575167549279003130306894543299751374889726267135484085197740376463610798166319856014282855235093716206068072851932869148324877376178309742575806714675803937777616146688284708542839985503867166432867100060923322419431075271425538856701743065448211115923390005229282629406812480780275030150258549498216530811689266341107517989414840109154180491787218505698360151029335305718855310753133442177971159485162324192792768589407664492713827939006960339256624010376246991710646093186639324387483027506762189480020219467841796152325043704917761986655767937633078844402453870665058930852790981858966680506833635416723515700988985727681158982560275688735220908923654197514776931423969618195661855855121584803601191246400071364298212871177857406017384415442379034675318646767897829550200081163379944756949571956253755520606601102860045451801713048019348428985278220509575749940444586569953411518808546956425554156603398156597031709624815100815487435230329096680459088131920525337198129914824911427060123558953127126534151452012733341799755051525384178056)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430448824996185360901915427555878881957620146383841017200640 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))) 12552
  rw [show get s17 12552 = 115792089237316195430448824996185360901915427555878881957620146383841017200640 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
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
  have bit2 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195430448824996185360901915427555878881957620146383841017200640 : Nat).testBit i → i=28 ∨ i=40 ∨ i=44 ∨ i=65 ∨ i=156 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430448824996185360901915427555878881957620146383841017200640 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430448824996185360901915427555878881957620146383841017200640 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430448824996185360901915427555878881957620146383841017200640 : Nat).testBit i.val → i.val=28 ∨ i.val=40 ∨ i.val=44 ∨ i.val=65 ∨ i.val=156 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
