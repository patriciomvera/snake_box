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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 1275109379))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (leaf 20341569134595) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (.fork (leaf 37935634227203) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7231862348606289805445) (.fork (leaf 39033266823171) (leaf 39035280089091))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 40133852274697) (.fork (leaf 79791760605869319544422404) (leaf 84122371432581))) (.fork (.fork (leaf 92919001325701) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 110512261243017) (.fork (leaf 7379382255801213173892) (leaf 41232558546947))) (.fork (.fork (leaf 41233498071043) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003)))) (.fork (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 42333143965709) (leaf 81000834017446539126980612))) (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 7526974222789667537028))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842271574514024582) (leaf 82208726765350394861289480))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 88520417992841)) (.fork (leaf 114908697059465) (leaf 114908697043081)))) (.fork (.fork (leaf 114910844690577) (.fork (leaf 6493974569610265067656) (leaf 7674638256168252850312))) (.fork (.fork (leaf 7674638256168252833928) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (leaf 29139004465171)))) (.fork (.fork (leaf 46731190509587) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 46731190509573) (leaf 46732801187861))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99516071190675) (.fork (leaf 117108257235091) (leaf 117110136283283))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117110136283269)))) (.fork (.fork (leaf 6641530511650192507012) (.fork (leaf 7822122132367603810436) (leaf 7822230220957885309074))) (.fork (.fork (leaf 7822230220957683957892) (leaf 7822230220957885309060)) (.fork (leaf 1237015) (leaf 17044108140563))))) (.fork (.fork (.fork (leaf 47830836387863) (.fork (leaf 87421443301523) (leaf 100615582834835))) (.fork (.fork (leaf 118207768879251) (leaf 100615985504407)) (.fork (leaf 118209782161559) (leaf 100615985488019)))) (.fork (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101715094462613) (.fork (leaf 88520954929289) (leaf 101715631349911))) (.fork (.fork (leaf 119307280507017) (leaf 119309428007063)) (.fork (leaf 119307817394313) (leaf 6789122479188201341064)))) (.fork (.fork (leaf 7969714099905612644488) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 17044376608787))))) (.fork (.fork (.fork (leaf 50029859676187) (.fork (leaf 85232590957989897410068490) (leaf 102815008776339))) (.fork (.fork (leaf 120409073901723) (leaf 120409073868947)) (.fork (leaf 8043492070650799079562) (leaf 51131384569883)))) (.fork (.fork (leaf 51131384602653) (.fork (leaf 51131384569869) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (leaf 1302559))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 34636831121435) (.fork (leaf 52229017165847) (leaf 52231030448159))) (.fork (.fork (leaf 34636696870927) (leaf 52231030431771)) (.fork (leaf 52228882882575) (leaf 88521357615255)))) (.fork (.fork (leaf 122606352326811) (.fork (leaf 122606218076311) (leaf 122608365592727))) (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 18144022470673) (leaf 53328528793629))))) (.fork (.fork (.fork (leaf 18144022437905) (.fork (leaf 53328528793625) (leaf 53328528777241))) (.fork (.fork (leaf 53328528777233) (leaf 88521357598865)) (.fork (leaf 123705863954585) (leaf 123705863905425)))) (.fork (.fork (.fork (leaf 28040029822979) (leaf 87650737709102135901454371)) (.fork (leaf 91820295217283) (leaf 94019318472835))) (.fork (.fork (leaf 94019452690563) (leaf 98417499201667)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1351717) (.fork (leaf 55528894275619) (leaf 55528894275589))) (.fork (.fork (leaf 88255274378863047984037892) (leaf 95119098552483)) (.fork (leaf 99517145063587) (leaf 125905424130211)))) (.fork (.fork (leaf 99517413499043) (.fork (leaf 125905692565667) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (leaf 125906229469349))))) (.fork (.fork (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 6641602578041397330052) (leaf 88859811120685952419553286)))) (.fork (.fork (.fork (leaf 100616656707747) (leaf 127004935774371)) (.fork (leaf 100617059377319) (leaf 127005875314855))) (.fork (.fork (leaf 100617059360931) (leaf 127005875298467)) (.fork (leaf 127005875364007) (leaf 8486285992611741450374))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101716168335525) (.fork (leaf 128104447402149) (leaf 101716705222823))) (.fork (.fork (leaf 97318121824393) (leaf 128105521160359)) (.fork (leaf 128104447402121) (leaf 6789194545579406164104)))) (.fork (.fork (leaf 8560118009301034123428) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208))) (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (leaf 102816082665643))))) (.fork (.fork (.fork (leaf 129204361732267) (.fork (leaf 102815948431523) (leaf 129205167038635))) (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 129205167022243) (leaf 8633859947400709554314)))) (.fork (.fork (.fork (leaf 97318390292621) (leaf 130304007577771)) (.fork (leaf 130303739125925) (leaf 130304007577765))) (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707709976289488437388) (.fork (leaf 1433647) (leaf 97318524510375))) (.fork (.fork (leaf 131403384971431) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715618958)))) (.fork (.fork (leaf 8781505959233624260750) (.fork (leaf 1450033) (leaf 62125695688721))) (.fork (.fork (leaf 91882494649641645491191848) (leaf 97318524526761)) (.fork (leaf 97318524493969) (leaf 132503030849705))))) (.fork (.fork (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 132503030800529))) (.fork (.fork (leaf 1466419) (leaf 63225475784739)) (.fork (leaf 63225475784723) (leaf 133602945179827)))) (.fork (.fork (leaf 133603213615283) (.fork (leaf 133602810945699) (leaf 133602810945683))) (.fork (.fork (leaf 133603213631667) (leaf 133602945163427)) (.fork (leaf 133602945163411) (leaf 133603213598883))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133603213598867) (.fork (leaf 1482805) (leaf 31339638579221))) (.fork (.fork (leaf 33538930286629) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))) (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))))) (.fork (.fork (.fork (leaf 9002857884217955877012) (.fork (leaf 9002857885867424645268) (leaf 101717107859607))) (.fork (.fork (leaf 135802102669479) (leaf 105015642742935)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)))) (.fork (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (.fork (leaf 1515577) (leaf 66524279119897)) (.fork (leaf 101717107974313) (leaf 101717107974297))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136901614297269) (.fork (leaf 101717107875993) (leaf 136901614297257))) (.fork (.fork (leaf 136901614297241) (leaf 101716973658265)) (.fork (leaf 136901614280873) (leaf 136901614182553)))) (.fork (.fork (leaf 9150449853405299277976) (.fork (leaf 1531963) (leaf 7010609527555859234970))) (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))))) (.fork (.fork (.fork (leaf 9224227823600260169882) (.fork (leaf 68723570810909) (leaf 1564735))) (.fork (.fork (leaf 69823216672799) (leaf 69823216607263)) (.fork (leaf 105015911309487) (leaf 105015911309471)))) (.fork (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 140200551768223))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 55531042054213) (leaf 55531042086981))) (.fork (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125907840311429))))) (.fork (.fork (.fork (leaf 125908377182341) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)))) (.fork (.fork (.fork (leaf 15503794375) (leaf 15503909063)) (.fork (leaf 14430036103) (leaf 15503777927))) (.fork (.fork (leaf 69521130762156212991049862) (leaf 48933166964805)) (.fork (leaf 57729259987013) (leaf 48933703852103))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57730333745223) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119311039013063) (leaf 128107132035271)))) (.fork (.fork (leaf 114912455614601) (.fork (leaf 128107668906183) (leaf 119310502125705))) (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202))))) (.fork (.fork (.fork (leaf 7181279307) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772377291) (leaf 14698504331)))) (.fork (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437))) (.fork (.fork (leaf 51132458688581) (leaf 59928551710789)) (.fork (leaf 42336231399437) (leaf 100344827939109294114897932))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114912724082885) (.fork (leaf 121510062301387) (leaf 130306155323595))) (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (leaf 112713566560397)))) (.fork (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 130305886871693))) (.fork (.fork (leaf 8707854109071898083468) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295))))) (.fork (.fork (.fork (leaf 1712209) (.fork (leaf 62127843418129) (leaf 62127843385361))) (.fork (.fork (leaf 62128917192721) (leaf 101553901350691461298487368)) (.fork (leaf 101553310987325458780586000) (leaf 123709085556937)))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 132506252353741)) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 132506252353681) (leaf 8265082710607389065360)) (.fork (leaf 63227757764691) (leaf 63228026200147))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63227623530515) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (leaf 133605361344659)))) (.fork (.fork (leaf 1744981) (.fork (leaf 48933972369429) (leaf 51133264076869))) (.fork (.fork (leaf 48933972254741) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))) (.fork (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 121510599237843))) (.fork (.fork (leaf 119311307530437) (leaf 134705007239381)) (.fork (leaf 134704738771141) (leaf 9003002018649834406084)))) (.fork (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 119311441748167))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610110881991) (.fork (leaf 119311441649815) (leaf 122609976533143))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526426882133) (leaf 48934106603545)))) (.fork (.fork (leaf 66526963769431) (.fork (leaf 66526426882073) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769369))))) (.fork (.fork (.fork (leaf 66526426767385) (.fork (leaf 103972048137830297584074776) (leaf 123709622509781))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136904298930377))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (.fork (leaf 9150593986187843240136) (leaf 1794139)) (.fork (leaf 104576584825608357357961242) (leaf 121510733373595)))) (.fork (.fork (leaf 122610245001371) (.fork (leaf 120410684874907) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 68725718605909) (leaf 51133398294557))))) (.fork (.fork (.fork (leaf 68725718605853) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 68725987057741) (leaf 68725987057693)) (.fork (leaf 68725718556749) (leaf 51132995575837)))) (.fork (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 123709890978005))) (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 123709890928845) (leaf 139103322218709))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103322218701) (.fork (leaf 139103053717709) (leaf 8265136760400524181660))) (.fork (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)) (.fork (leaf 9298167940976408625308) (leaf 1826911)))) (.fork (.fork (leaf 69825498701855) (.fork (leaf 69825364451359) (leaf 69825364418591))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 123710025195735)) (.fork (leaf 140202833862875) (leaf 140202833862871))))) (.fork (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 140202699612375))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118)))) (.fork (.fork (.fork (leaf 1843297) (leaf 53332689952801)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025212065)) (.fork (leaf 123710025179297) (leaf 123710025113761))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709890961617) (.fork (leaf 123709890896033) (leaf 9445746397716005191888))) (.fork (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (leaf 9445746396616225063072)))) (.fork (.fork (leaf 63228831637603) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606166782115))))) (.fork (.fork (.fork (leaf 133606435217571) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 57731139264581) (leaf 59930430971973)) (.fork (leaf 57731139018789) (leaf 59930162274341)))) (.fork (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 128108474425541) (leaf 130307497681093)) (.fork (leaf 125909316706469) (leaf 9003074085041039229124))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 61029942616135) (leaf 61029808365639)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 131407277777095) (leaf 135805324288199))) (.fork (.fork (leaf 128108608413863) (leaf 131407143297191)) (.fork (leaf 135805189808295) (leaf 9076870068535266394278))))) (.fork (.fork (.fork (leaf 1908841) (.fork (leaf 66527500755045) (leaf 66528037642343))) (.fork (.fork (leaf 66528037642341) (leaf 66527500738633)) (.fork (leaf 66528037642313) (leaf 108807456308923179341512744)))) (.fork (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 128108608659625) (leaf 132506789404841))) (.fork (.fork (leaf 136904835915945) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 136904835899593))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 9150634525732254580904)))) (.fork (.fork (leaf 9150666052579047833768) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002))) (.fork (.fork (leaf 131407546245323) (leaf 138004616011979)) (.fork (leaf 130307900137643) (leaf 131407411765419))))) (.fork (.fork (.fork (leaf 129207851638955) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 62129722712165) (leaf 68727060930667)) (.fork (leaf 68726792478821) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662989) (.fork (leaf 68727060930637) (leaf 68726792429645))) (.fork (.fork (leaf 110016824868412175078228012) (leaf 132507057873125)) (.fork (leaf 139104396091627) (leaf 132507057873069))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130307900350637) (.fork (leaf 139104127639725) (leaf 132507057823949))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))))) (.fork (.fork (.fork (leaf 1957999) (.fork (leaf 69826572574827) (leaf 62129856929839))) (.fork (.fork (leaf 69826572574823) (leaf 69826572574767)) (.fork (leaf 69826438324327) (leaf 69826438324271)))) (.fork (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 140203907735787) (leaf 132507192090799))) (.fork (.fork (leaf 140203907735783) (leaf 140203907735727)) (.fork (leaf 140203773485287) (leaf 140203773485231))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203773452463) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102))) (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 62129856913489) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (.fork (leaf 132507057660081) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088))))) (.fork (.fork (.fork (leaf 9445818464107209818288) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851)))) (.fork (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255332403) (.fork (leaf 7718330451) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)) (.fork (leaf 16577896691) (leaf 16846332147)))) (.fork (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515))) (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))))) (.fork (.fork (.fork (leaf 16846315747) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 68727329415221))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 64329148571733) (.fork (leaf 64329148571701) (leaf 64329148440629))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (leaf 136905641320629)))) (.fork (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 9298276040562678857908))))) (.fork (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 66528440377447))) (.fork (.fork (leaf 66528440377431) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 140204444672243)))) (.fork (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 140204310421687) (leaf 135805995376823))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135805995245751) (.fork (leaf 2039929) (leaf 66528440164409))) (.fork (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))))) (.fork (.fork (.fork (leaf 9445854497302006923448) (.fork (leaf 9445854496202495295672) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 69827243696235) (leaf 69827243696219)))) (.fork (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 138005018665147))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138005018534075) (.fork (leaf 2072701) (leaf 114852675792889672658419804))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124))) (.fork (.fork (leaf 9445872513899808129212) (leaf 9445872510601273245884)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))))) (.fork (.fork (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))) (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9408965512754617893054)))) (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (leaf 70927023808625))) (.fork (.fork (leaf 70927023808609) (leaf 70927023743073)) (.fork (leaf 70926889590897) (leaf 70926889590881))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926889525345) (.fork (leaf 70926621089889) (leaf 3162371))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (leaf 3227907)))) (.fork (.fork (leaf 3252619) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))))) (.fork (.fork (.fork (leaf 3547567) (.fork (leaf 3326217) (leaf 3326221))) (.fork (.fork (leaf 3457297) (leaf 3473683)) (.fork (leaf 3490067) (leaf 3522835)))) (.fork (.fork (.fork (leaf 3408153) (leaf 3522841)) (.fork (leaf 3326235) (leaf 3391773))) (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3359011) (leaf 3178789))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3195173) (.fork (leaf 3309863) (leaf 3326257))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (leaf 3506485)))) (.fork (.fork (leaf 3522869) (.fork (leaf 3350935) (leaf 3547567))) (.fork (.fork (leaf 3178821) (leaf 3195205)) (.fork (leaf 3162439) (leaf 3211591))))) (.fork (.fork (.fork (leaf 3227975) (.fork (leaf 3260743) (leaf 3293511))) (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (leaf 3293515) (.fork (leaf 3342667) (leaf 3457357))) (.fork (.fork (leaf 3178833) (leaf 3342673)) (.fork (leaf 3391829) (leaf 3424597))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3490133) (.fork (leaf 3539285) (leaf 3277145))) (.fork (.fork (leaf 3359067) (leaf 3211615)) (.fork (leaf 3318163) (leaf 3375457)))) (.fork (.fork (leaf 3408225) (.fork (leaf 3440993) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))))) (.fork (.fork (.fork (leaf 3178857) (.fork (leaf 3309929) (leaf 3457387))) (.fork (.fork (leaf 3309933) (leaf 3244399)) (.fork (leaf 3285391) (leaf 3375473)))) (.fork (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3359091) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785))) (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847)))) (.fork (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325))))) (.fork (.fork (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255))) (.fork (.fork (leaf 3441023) (leaf 67)) (.fork (leaf 195) (leaf 12885426183)))) (.fork (.fork (.fork (leaf 12886007872) (leaf 16107044871)) (.fork (leaf 16107233392) (leaf 12885426187))) (.fork (.fork (leaf 12886040640) (leaf 105562780467216)) (.fork (leaf 105563317338136) (leaf 131951596797976))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105563719991326) (.fork (leaf 105564391079976) (leaf 125355600674856))) (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 105564659515436) (leaf 105564793733166)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 125356003328046) (leaf 136351119769646))) (.fork (.fork (leaf 105565196386356) (leaf 125356405981236)) (.fork (leaf 136351522422836) (leaf 12885549120))))) (.fork (.fork (.fork (leaf 13893107776) (.fork (leaf 116561118134336) (leaf 123158187999296))) (.fork (.fork (leaf 125357211287616) (leaf 131954281152576)) (.fork (leaf 136352327729216) (leaf 138551351017536)))) (.fork (.fork (.fork (leaf 139650862661696) (leaf 131956697071716)) (.fork (leaf 136354743648356) (leaf 138553766936676))) (.fork (.fork (leaf 136355548954736) (leaf 139654083887216)) (.fork (leaf 138555109113976) (leaf 139654620758136))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 0 [7, 11, 35] (by decide)),⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 13, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 3, 15] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.upC 7 1 [5, 3, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 7 1 [15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)),⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 11 1 [10, 9, 27] (by decide)),⟨(m.upC 11 1 [10, 15, 3] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)),⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.upC 13 0 [12, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 0 [15, 29, 45] (by decide)),⟨(m.upC 13 0 [5, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 14 0 [15, 12, 30] (by decide)),⟨(m.upC 14 0 [15, 10, 46] (by decide)),(m.upC 14 0 [15, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [12, 6, 30] (by decide)),(m.upC 14 0 [12, 30, 46] (by decide))⟩,⟨(m.upC 14 0 [10, 6, 46] (by decide)),(m.upC 14 1 [15, 12, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 46] (by decide)),⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [17, 24, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)),⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 23, 5] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 0 [22, 21, 19, 31, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)),⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),⟨(m.sepC 25 (by decide)),(m.upC 25 0 [24, 27, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 0 [27, 29, 17] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩⟩,⟨⟨(m.upC 26 1 [27, 18, 58] (by decide)),(m.upC 26 1 [30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),⟨(m.sepC 28 (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.sepC 33 (by decide)),⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 1] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 0 [37, 52] (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 39 (by decide)),⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩,⟨⟨(m.sepC 41 (by decide)),⟨(m.upC 41 0 [40, 43, 9] (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 45] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.upC 41 1 [43, 45, 57] (by decide))⟩,⟨(m.upC 41 1 [43, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 39, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 43, 15] (by decide)),(m.upC 47 1 [46, 39, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)),⟨(m.upC 47 1 [45, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.upC 49 0 [48, 51, 33] (by decide)),(m.upC 49 0 [51, 53, 33] (by decide))⟩,⟨(m.upC 49 0 [51, 33, 17] (by decide)),(m.upC 49 0 [53, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [48, 54, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [52, 50, 62] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),⟨(m.sepC 59 (by decide)),(m.upC 59 0 [58, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.bitC 0 0 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 3 5 (by decide)),(m.bitC 5 5 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 8 3 (by decide))⟩,⟨(m.bitC 8 4 (by decide)),(m.bitC 8 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 5 (by decide)),(m.bitC 13 1 (by decide))⟩⟩,⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 16 0 (by decide)),(m.bitC 17 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 17 1 (by decide)),⟨(m.bitC 18 4 (by decide)),(m.bitC 23 5 (by decide))⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 4 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 37 3 (by decide))⟩⟩,⟨⟨(m.bitC 39 0 (by decide)),(m.bitC 39 5 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 41 4 (by decide)),⟨(m.bitC 41 5 (by decide)),(m.bitC 43 3 (by decide))⟩⟩,⟨⟨(m.bitC 44 0 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 51 0 (by decide)),⟨(m.bitC 51 4 (by decide)),(m.bitC 52 3 (by decide))⟩⟩,⟨⟨(m.bitC 53 4 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.bitC 56 0 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩,⟨⟨(m.bitC 62 2 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩,⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 14 0 31 0 (by decide)),⟨(m.pairC 19 0 31 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩,⟨(m.pairC 21 0 31 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 47 0 (by decide)),⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 38 1 (by decide)),⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩,⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,36243148801,37316890626,39464374275,39464439813,43759407110,39464570887,43759538184,43759800329,81366276542475,81367350284300,151736094461965,151742536912910,310099059052559,327691245096976,362875617185809,433244361363474,362876690927636,433245435105301,362878838411286,433247582588951,433251877556248,332092513292314,340888606314523,340889143185436,393666775060509,464035519238174,112160119296031,367281180872736,376077273894945,376077810765858,393669996810275,499224186818596,57720213542,62015180839,62015639592,57718050857,62013018154,195732667797548,230917039886381,195734815412270,230921334984751,459649822396464,477242008440881,512426380529714,442056560644147,477244156055604,512428528144437,459649820430390,512430675628087,477242006474808,512426378563641,28725121082,398961164933269543421546556,58794086461,63089053758,55033827391,63089512512,63086891073,34536232497912903700547,204529834561604,239714206650437,169343313154118,459650896138311,486040249208904,521224621297737,459650894303306,486039175204939,521223547293772,450852653797453,521227842523214,486039173369935,521223545458768,21745864786,25503961172,29798928470,208931102888023,477245766996056,490440443531353,477245765029978,490439904563291,486042931925084,490440978436189,481642737930334,34536448719079703908447,244119770468448,244119233466465,512434434576482,525629111111779,543221297156196,512434432610405,525628572143718,543220758188135,244120305373288,525630184984681,552018464051306,521231599505515,525629646016620,516831405510765,31947657326,33021399151,31409672304,33021464690,31946543220,31945494645,33020809334,33020285047,33019236472,26577834105,26576785530,22281818235,3664450022650534889795930886268,66311590013,67385331838,65774129279,65773604992,65772556417,67385397378,66311000195,66310475908,66309427333,67384742022,67384217735,67383169160,60941766793,60940718218,56645750923,302267762492004626020765836,274910391472269,266113224183950,266113223659663,266113222611088,274909317206161,274909316681874,274909315633299,257312835670164,257312834621589,257308539654294,556419732115607,547622564827288,547622564303001,547622563254426,556418657849499,556418657325212,556418656276637,538822176313502,538822175264927,538817880297632,279308438048929,266113761120418,266113760596131,279307900653732,279307900129445,560817778692262,547623101239464,547623100190889,560817241297066,560817240772779,560817239724204,543220758712493,543216463745198,279309511921839,274910928015536,274910927491249,279308974526642,279308974002355,560818852565172,556420268658869,556420268134582,556420267086007,560818315169976,560818314645689,560818313597114,552017925607611,552013630640316,3723878398533908715133967536318,290175846595386507745562816,2416744297419774144177620947137,295012731564574974149791939,2525699939344351588941450088645,309522645737434884140306630,295005647204103767823323337,3367337155829698736959615799498,251482546378130106297258188,30506011840789485172599468301488333,311907879299243541086212303,23909610725211147210960,2416152786,10469216467,36780085461,38390698199,40538181849,44833149147,3490025693,7248122079,37853958369,38390829283,41612054757,45907022055,116561923903720,116561923379433,402469848453354,411265941475563,398071264547052,398071264022765,411266478346478,402469311058159,402469310533872,411265404080369,411265403556082,391706724319651455163306227,31289353326164871090420,33650536567599693697269,394124871286943072905269494,33945864629959086248183,191337842970872,200133935993081,186939257491706,472847183614203,481643276636412,468448598135037,481643813507326,472846644646143,481642737668352,226526510551297,235322603573506,222127925072131,508035851194628,516831944216837,503637265715462,508035312226567,516831405248776,2525699939344351588937154498825,37635807919851809476877,257527913381994995692802319,2079965361398734984301899256081,111947714834,110876397843,295012141304800008190693652,461828554846755158853521686,473913975381508598435877143,494455678061052546466844953,2297839181240535331792960917786,295012731600610359648588060,113021456669,116241895710,303476392731339920553677087,301056917940763964056211745,24989077512599129068293972283920674,2416744296976998214624686018852,291385511383846930658562344,20771653705709708026163038458679595,295010370147117758516138285,85080409585223917500413821525277937966,278084965896596592349352240,33650536567599694778673,31288614639056880046387,291386101679666085457367349,102286266679,113023684920,2436495720376259463441191375161,297423793991242605182685498,308311653576219430940381500,28042366043830084112702,229723062631056051436032319,1862087914042038434918423728451,478750269027835068952154436,102285480262,3819501137640591688,112486027593,3773396000105323967912179667275,301050571450086497807700301,308304126367774272855937358,113022505295,102285087056,27747218134252147839314,2535609513438380717716632736083,37783417958417406103893,3783299521305122794240196153686,470287788290532664729211226,470277161668759962972721500,67797605706495997883648211980384342368,309522645683378482124132705,301055294375075096216506724,309522645683402684265075045,27009186215327559356774,2535602258555153365631918969191,105505788264,3723877189608053071708579172714,309521760077484981921517931,102823268716,3793203041324257920264383107437,461828407236833154376339822,3763492480381354750471275680113,309522645521242297663721846,10304702164991478401066422056653175,111948763512,301056475002715806500065659,309522645683343297752043900,309522645665370692764242303,10304702166201142054406405964435843,102286004613,37192671763905632932231,111950074248,4129922732009881355041239863689,102284038538,309522645737421677652578699,284130628156466261864092044,3525797111177821447951515521421,37634727005355653271950,284125610047548079492993424,295012731672674566863458705,3723878399419406515654096589202,308303240906033340366393748,302259054529800367040696728,2535609513438380752900200042906,297430878405763610013012379,309522645665335495506235807,2535609513438380695726400180640,2535609513438380695724521132449,2436495720376259463441191571874,36749283289814641971622,302259202175839138057359784,309522645611292299977789866,308303240906033336071000491,37634654943360616010157,2535609513438380711117683921326,309521760131528172617109936,3763492480381408740881655828913,302266581756288516842918322,309522645611314291016176051,3733781915305984538622387294644,691534197451538212190534726467527252087223,101212262840,2060145021258005580073207796153,308312391481982579375968698,301058836456188620449812924,70456386216624323759461067773664432576,111946928577,372358007887384040822149571,115170382276,297423351269384840449135047,461828554846790351815905737,3367340786149004507199608328650,30992789678531565876414272769593803,30992789678531565930457468298039756,30830520495764186554687255288385998,1938453072505124126963317885601132298506704,30506011840789780536677421177147858,479948568225676996370371028,301058541254246842370396631,297423793991242607867564505,479958604479581744309408219,70457359891139638563532955323616924126,116242682335,3773381483992360453135567294944,308312981777792938081489377,302259497341767518455140834,3783299521304960605267365433828,2416735828444972180940004954597,295005647204108173386584550,114097164775,115168154088,2535607095586705468456820969961,1257898213499594034883698889196,195868859424670205243167213,227305210955793596409876974,3723877189608053071699988222447,27585315141253940271372237661835761,276871759909884336914338291,276870283918123871910334964,30830530399284500837703066202313205,3723878398533908688737902825975,3763492480676610742045980365304,102283252217,3773352469772257303686535320058,3773352469772257303688145932795,2436495720376259463445486866940,115169989117,4248750463800889492696113746430,3773381488715303467134850044415]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 6231260221100651178003861738266119565667497331243050754986001717205197761414193001672651168427757559975617320973700248340454127348211853807974929626664230656148924062234173432037621235327727856688193949673941492588476035519081418831054400029348574080180592601270936853711003697919670834589213155409877431242111586032369459276207459174841701433827725911663606012843067079457086002850528250772631389493305791504937042481586558507696273777018772173222810997313890093527297640546573359021810870254973107120324291853991258895125652270071482335815335117457540029490412859460548007282922357764523501247682945980578519566105922903266819181167310256354736046445695414296809927713506241464040802437744670437291004355994329601883320893589747023738348053218017271994443127949907675094832373057850496358564075049776082757738564078404811554435928784353270687662879940666883945082329252664840017731477152118482063359403676632155152128972522571077192248737433108430320623824005116841000511996484035044036781778723113310146758577011018981308178909188800353672592489076697122837763925597635464544085823245593941780839742814279594630626388526760658871370359769073821470577530402962586496243797350672716479028184440452210299174517698296402502006557039320299459174110482098852678383388186333877697762195542128044821958338192535293986532772743966889911867599959010273869180086366721963520156561856822415417525733931201966342419681982867547371969011281527298777786550371719526037591430064550321790520893996164019378414866770823795689625036227324422533602095913694603189077409101930552442040306056256482578023946193322331784882240261652826966322341513670585974292384664380457968388338946854391565465224119299837779216197616249276313570931152712561156485369744405226799925368588966293067120718654461693724181465418810709012481019550878910210559187948959732716568135801919258024161726932756711490018293731830948464557822375703370998776663614465488341427921711549102623689975207400504400693154020650825059652410383709087015398848202249025553635211698778840937717551593230757610398678737577974593576524292956029507577259367514532140239347207253574022487036628490225800827874766272674514914369033005106863789013239622487989774398845067573628480212855975585578578190016102856809710525326765252999851127444277670070200712915914436760528006121490517507589553223164085799020640389303672553682268199406290602805468691650784112309398583661810969293169860588694644175125610918965704154921655171334971926770882985516833082284370863390362127003653961765157279593847806790004095993875625463562230761824303873141748408405754293689573198705689475438176602589733809502646206350161628344393430930233966157720027156312527032279354673055281318859870430034202325044508096649438940818905377242991382224145664110440213081850025797860911113050471846436893149091854592180316522381594969783055649027186321871709861428995259057228303803944777289228664587054741411722119896956020459784201593553208504138034849476616834668456218589006199975105864442340597748397151823572980820773050217028828216364410150657091199734796568649619758800851292046021312972897376280743828947416312956420663749532556127468961016440764517087520422015879417018483879619308957657925436567012331545643895260186434681531917628599944787301069688669223193373227987492221569322369790967010615684956251600978756659614086003488625537518228061416766564840873289512214225994450952883647795909583970903068491683056840664535360977682673233962841029295949248742136303465673436305245814205431158209517379346350052300725913151613249219760609797026480989630056317512314525332063286391872173062736166944799733274127276473399451620506198279754560450009540163757253542540299986809523188881597241930521890142529214476138080585110550280348782903812585723904144747650932601531165489423404255292689985369652453454082482438379777405690648822645239688205346243349262136548084274040473179994493395574599706599750854536153315228914278106054741214765585600104666711605069996291748306008709193440401931386567650858326468790738657472111577141213383947037565271689688339897828499288694265299236276051016199593173601962463365587970216328384089470698412509306064395513372319115913244269054529255391451336415650967166049942008873790941628998949232363766565576718084542058808513146541921551695348153316701822011750600636461594110719415199338205854806857367218794436945978031341570)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [696981374102783336583550534367036677165568,3367345621852282965716307153412,301050571432061101766021638,2436488466673677724694029636103,301050276356220114594730507,3763492480381408725488492253709,3763492480381408776077034000911,27747218134218052375057,2476177510334501825987165655570,114094019092,295005647186089369313841685,302259497341767517918794262,2476107384224474260752938897943,305885979634683029876970009,2268127411667032521142139195930,461828554846790343225610779,2416716485041508486718147039772,305886274800611405442912797,305885979562621037255627295,116241764898,30506011840787714231125196656087587,295005647150034184015811108,36749283289818937463335,105504739880,163514598081719703039442622885966909995,3819512132756869676,34831632655246777520686,111949287983,2466271563903663596975080739376,297428516934256594264887862,285340734711801393967174200,691534197289090745499707799550777822417473,489630011036498777707057732,3723878399124258614864468775495,32470161148251430589001,454574999821002989960434251,3783299521304906568672933286476,696981374102783361978372380764608531010126,114096771663,2436495720376259463439580762704,2436495720228595412469614744145,28337117550869238256211,295011108088938300936131156,15578703124155107335238112896848470,23041728536384761322409794609123932,3793203041324257920268679123549,16772098722737419833344466591986353492928369246,4540129834176254560,23909772878986988360289,32321614270791040504419,297431911243254763545629285,2436488466673677744489534001766,34240472037204135481960,3793203037191682791817545257579,3773395996563116707419159269996,470287197922664710911758958,459410703171527897864082032,3723878398533872701722326569585,10304702164986902995967419068748403,696982703574227489305465605703324193919604,2466254643221995685269370573429,2515764992124405384157941731959,2515784337298990690040006316664,2515783127635229254868411617913,2377133843235266664079709704826,308312538371322039957983867,278084522940520851268702844,2218658173032152683010557219453,2387030109256474025168583266942,2466258271770738362762127217279,170161387157173928150219507070226403968,2278072040624667082946726859394,2387030107042468368978693591685,2466254643222374073399976661639,3763492480381408751883483222665,32173968282603196322442,33945143970446965805707,34535439789602838221452,31583672463447323906701,29517529023204852634254,30107896891158669955727,309522645737445879256584848,36750039967126250623633,31436639013189729227410,308303831273912288226480789,340930363831959589640278678,442483380261475680100225687,319167042423477278177628824,355439244482743809678217881,423138205676134613663027866,285340291935918021595533979,308303831273901293110203036,253902021312832249476518557,406215605402765844656951966,406213243949297436000260767,324003336069786156507730592,295005647186089374683271841,279289906697023172663087778,1257898213499540007081870234275,1257898213499503969488221246116,3723878398533908715125376586405,3763491271455481050856539722406,3723878398533908730530352501415,35049271596843900279592537636475560,84415795567524424396280674722102874793,696981374102595161235098419262847787504298,4199191752552384344279103410859,493256788495342665231176364,493257378863210619048628909,4090272371908672979719595070127,4090301392622498481251604566705,4209126711137056274081923863221,4209143638755366494641562391223,4248709354123799555275068379833,113023029946,4288323435380931724071840355004,475112864947218479671546558,475123491568991181428036288,484794307758040261008233154,489630601404366731524510404,109799379653,109798789830,109798920903,109800100552,282920816586847326348251849,282920816586847324200768202,282920816586847320442671819,282920816586847328495735500,282920816586847322590155469,282920816586847330643219150,34536232493511633539791,30255578934535570723536,34682797512225863111377,28337333750042583896788,28337045488880106607319,20284796639806441709977091107197659,295012731618629172310708957,19797969280834683930549271726265054,18661797771563159662425473600721631,291385954105665107338072801,2416750342639167902335458448099,285340734711818994744169188,3819512132756706022,2525695107773648276458404778731,2387034944959824541287104647918,2317670402747001198388252250863,308312981777792936201655024,85080734133505068915752721102109676277,2436538038388332704989446869750,3723878398533872701730917552887,27156778182317086839545,2476164203885642158507327034106,2525624985795799388758018593533,308312391481982578569745150,3724005336778040008708385936127,295012141268764605508915968,3733781919438559667073521160962,264782796933714012697236228,308303831273901288814613253,2416739461273719729718365950726,11151717557364347468139342801340338598374806280,411048357058066173695496971,160190797717480926928280161294508757775,277154422952952319775224271699651990291,309522645611320888086336276,20771544704115466870209505277252376,82961168328381060406225802022406666109332215435674762870919966,277153449070441320806481346283101098785,91546620708,85080409565402373451361176314947867437,5709649634589860699391478786239914146945471282,3367337156862788462685952021299,279811905220486822755186768686405522229,30845766654107052020534,3763492480676610673863373525815,2387020430027524740010880537402,10304702164988674459872449950356283,10304702164988673919436088834691900,17363723556929453043558410042217279,28337567983399742739265,549962108708018707482251286044621739856706,17769470778161000238398614088028996,32173968282603196486469,80427868072397680304756257846635303753,34535493832798366831438,36306615475246240863056,286549955535177423356171090,37783490024808610927444,80426732138609165279380033112810230619,658865095573719212305854200108931993080671,309522350535433726526886752,2387020434898041664810073985889,2337514919485481402737951380323,37783526057994817868644,19148892559436573398894741836927845,1328619228187190663352003563882924587619176,3050424501049698372588841571178,22717170333585195676965467746669419,4040787420632753455921579234166,287759176754973586400646008,2278067204626384920200658031481,2069121502376488532258625379062502541661052,2307797108824925572868450816895,4107742508908417920,2436553755900015493231129432961,18662045389796671580519756151657348,1822468997229237788991648174981,86238945400686715514073671401387630593175581627273,3451264850890285955358113297411006750012332055232282919399110362534813,2297837972314715717163786212267,2228552016921805903403476980653,85080896432399607344587011642351162287,86969696012434564531446507922607955230032849277875,2218658173031756291474678879156,45677323562231731524274072920384882694458347557813,1393956766192807800893858451092503752315831,17363723556929452935472018985325496,766335836523033389012521304099679276272193214338831294,51427927431549018890657109955366989103662690858559931439649728,2238416850724183394544560214977,696982703249649489134464017534816590238658,37045314008291889779652,127329198869914063950229105427293672686673488322029416341767591333429730307201086807512060,2357267558304572857436169507838,18823967907038138101692802439320575]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 104937561486129107602368529867239401127593586111959698942702382422546078753744665833635233110034833553881377706593032480367027519045228558783140637601563435054854080786611066051576571746122485180539023781266835843249438203928315876466434114038657384592158784481256847958311241466101930520402847345459797969228841577937458427142135486394730044830023238383539836374167102635243285088734440223104213406357141263830967631870375271695271961759433783448124586644175610778601368248396336623491080833560151505014872049237496990195846103806916586323901152015300504865142416662706162327602720458252462658104196135482951686766246962038533661219205099100366777053795286014026372370103009268946095735873354733608822184156829110407318547779470679408387780603943670850276573179916479502019095331038697631297111586691529427978547157017182031524712577786101384519960149968015077774161508722194235183266342992617838467754362397340638789997043498424403063555388511939457261408035924712828682859060526318563845673369914788450121839720243094098253150210225978518484609386840604716460407578595207157136361527736089709594024253042171088305628477334104778943658068599585600076037199462449693404496994502222330469724273062627337401968291366543012722556220688036188443258695169105750584872020759464131566831487365685842757809023278674366196958055470756925105157927789011386520032522311189089929654613471815312143828160424613953948851390279007693035511552138579581900510887703991788075134887239872793661446312918904248399296587255064590917283023049855240173286791926589712680068547573315452165601671117995442858059211513308600789857124602465638325296564795225057951048619615889755399526505631793668666988580184879163480260517094470303048036463440092806140313399346568795553018881915785617454394239231543885598415261203139528037200296096285789847035188132988580572817657278692601460205567594892489947280740285067761993927286941119515937092690990577090107381032705764854545466791482478850806205923949559598425862141215270263318845859543293893610566745838008180629662014999347410723595643340618912881688571097750223272596566737919120205046126098968421914618494166954529817788277184848467836395741209839126694990327485604669623898947465880774315212644929848280548161628137620794683799893993041205141885441568557804489907742749872192348465229174672155850149502560059396002973679028718977189011186913596890573064890171847433893191724184965809965824927881757637807620033255261611048500196654022864989573945642323631544596188014252302952014466667924658622083375373474592141938628385384819052258348938799925010554291313447248740703686191173469643056141726066132634079945005070416795205869331772486970177754446377108101547443533306910110767668412149916910624735128430362784932245898765005425345312703002341282991490646993075937771549211809597240952130389260471584609793890280276126251669843908878383352223923179175152100532102223712405306332275283385417876739000986961922313276105394848820812729382598966713001760581279152443154652135568153128354825200956337289307954788791334293897736277285832708910643111048925590677910520087299503561355159153914653885543770662663181481205766690264396795974011093506946518331283008092881691114517823606591664538925897579176415419748965946079196625685845275673060645129263492624093374188139202833662167993383756796376773173408612149106624555152050981412285085190711421583616440554803619641701807084700448101958083301909505538534260493582902043746412439114352996417421910449829812896008571163142179047231297526520304149625663957502727468169070042573959231111203641716552992512666279133234875388277363312508470928972660630388755241630827318431895948189888384695849042658130388734402751744979662310621445284777051415262730875943929021544248079170243091324783024420131801949379374227847193756587486349870)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3451292824869593006640192917550640007939261584187496530731770564318228,156867727846910454503139608633998447637,411066803874197477285041174,28337495925805704811544,85142685340970163743403312975521585744421324854304,70160420072500516816222216952765174314304906695723,10527149669216375941758614580181332607895606322,754362849734614727481116305057431429580601510630265909,231612009524526332566848771561072924594231359383448003371346443315552497603704,1045471728928394873485707913983759858275453,766334738344870021284217376990452303515743118007702655,10750227907909369841750079104959544212395660422,15543137330317208885504164944141691945188910039967530119524483616144323766912805672124,380176407186797085380599830530711914345794020755838158,1295922874295583952868499104324230856021203,231610794817167651923064861837999008868579805354275131688827536402557745140989,291386101481450518387627263,291386101679666081696847105,5910012268173248031760362835018464886768010624661228360989,2297896001934901052658784933150,3451264842051023177438633571240795603584346650823489180359959734359343,256320609110236663533704496,28272761586081981894139120872708806885219125628109344088630648573368603960,295012731672674566862411089,28272950381411704988178552964771063728980065709479965332090367845501670790,421299791059075383177907551886281341330886971429397364195086800292,15543218847946817194828814865552620167876929158721496529559277705874891711774096004539,421296978574084224376904398980030198619288269422428090174435988926,127330048802380326349609708183649674178983395133468144932514137301367260316095466068415991,6277796229648005448388356646814524841694680026653764097533,10259567955405537385080639459737138738566796799]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 13314392026519947286597752438860413653430986679814150352110218708544464770806484899506636627829799789044290632919312130439967848328781298817668005032590689749804671775812573756861947601831329634303858455760203889606069373134843463982137309774256314826181644540271534922413726740442335187928190248670522764473729571288852110261989784138333628520128038174645581171858262210778631057397776389783335123438450486858262012758863467191451217378767736565018233837788779190817230336608511641923858141523598436426170738317102218433326156175652559213800840725655775567916271705060035284580422871831722208414641063094761435597172444126684771748175800071699140194357260213780309420855403022249081198063325453977492747286216914910118872245086445962104706299602477649674573858370662409113367739100734236847642675183530345647621391271171083887536946583583139739179351028554989002730104735074948386398724825981935461450843521854219280362733358241233769045301416022777013169844593123342775143152774423544898092972113694480349689529153579995078041017011983411622424339524769303221086472460087463402134794554593928460673733377607250635581190850789177169534718340064056764559009408961688945583327540237231968414550788529088984368686683395472906829399938690480097862541601508481316785812792863147144556151815724257480809367939909322645235527038674370722764986069838158295809408875204149635569136531971910965919215927109634015318684538734823051959200940642562934124315296690559694439037844318812681797173024109186750284314515534024597160995283582331437334269647171109950308226146996754843657713174698869752726460795507160053990933871738721925056031801906613135311156647441645306588493743765186639689651553038667154742166948579681903959305863781245276802417686990494893106053618058165584386246072103597894051251515275341183764916604987131722690548877146565963107934088251427630223116816101019072010003153418010234258786661557100063183274925417410885340213072700723393779388970038419125872287487054462268151146776051800523421549654749484178763771453464088645892921588407238306832265147852017678474977216249605362940332776490583493683614631241767397575356066566588246922600714870502264626855545182521813020221087740389386093705566860288903709796502422261635189285023352633112954025531541892070800263147653520401315300602958739374535408571186461169047698113259912739132900458952823770584954739278828811313777986276061801213113274855614341150034578255871739445436792149072892661036051524124352569287717976573512793070994992311046131384234533689677980086875602754942457134192897820578895261422780532341827498119993831699154547998553634354720455804418520362181814411061371348272847034101976194080352539141543989714629139258433997543881631578811807520401681185342732980237900201420085620844563047506924599276155106749318519553670369187745584219310386777457684253423985288534120431747706)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3451287888354842043428041467523293124241985696095150902921953564071613,2228558065830944903022669633215,2436538037945628872629344212672,696981374102783328122250460749541778822858,696981374102783328121069797064632454518476,2228552016921805888008971622106,1328615238961551985241418645183443440244451,85080409585200949090504828480282990323,127330048802391178765939423321463755908467999339187555037814819706168464175284000754931623,286549217611371284277499817,3451287888355920932261798020213084895114227503719690262475540104386517,315253931233283046929816638702396621138452547973252481226590479379465607086139819149688825203881096464099372845406207]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 10547446956828472103032108653335319338991340379676856448811476690969551278722801321840922434951984190643488299423486051136510547658558921522108873556476494515081891791389519468578936032205898701585779767025549295788261047643098185915028036932748751920148406189411998870710675669898482899432593956752456082411883847110326098064576842394774055947578269098887574769455004440144775611774027071813278718588792474263530923573258759967744064886074484432071669766142107048073688125345585318856523606602989477214593360423583820767133093819006248897116298055459294668691174035823052569294450098254422223388275867391947932309650800991042808391811926677603676784490273705227309779805681265035795242360693598333193269058935943111564610182321857952540337490886295460115747883238325250131689889940596996565275023452260201539755668338756436799394690113886264342088013294737163916249148818532846162513403700269287580378823877830355678463496148124243717574649092054099835599991793139833044967829632775642957561037656166110227096233831289373234720446363852431151616331129057989265955402033163107653883184320866982873632582006759700535968248565276337256444069382047455502994788769937613376792076125533700430759771170301037986503454854029909776142287491893295847406990861681004610447962860954480314410890460672563313165675720054036519951075412516080799905317150059103293277934719746875180863519535509122590967733742416699896680181320767577437024838847637644310426456358590872715001772041359416709396357533990649569591127883789522955013667335753041250031175782433282025443959739618044692504094853518263395311095659191237722720470284694900277673270016288666510082821869779953480599277261279563992250382644640452253051694516962974667475063866340978021621389673532280033140874868245285271337472249460839671271028682951938135081859951821873425484085787860200812020473581977688051455017515851201936778124217745285864491368251904099166671743747535875031347818610030175270933122705949414490034187548830356269952162407376299577074562768077067941864870552552548193843644356815008183407313369164971571386838342479586292724819970662554186895661608486747358565776604367572123623473058903429399243469891868634341489404019496612818618535672811286328311003656445673528964117383886825819186450865665284313031810197108043775846196180297047272916899010460645598344425834456488938617771896659498272637234904745454505803408500161834728210477471895932128264377845148218784399625975038689465726273887005113696405507047462123666281946289800509683868365233861012570115345640232667423627941685507532500021767652306029879939960919412905078015407720571230002444147770365658414845798293141866834173245018280527532392846276745960269273249226735267308525499664005057348198366940050036538055208009318013989493916020205501000991825810302062038448)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1388516896887678726222996641882120607733809,299849025210844260129282098,20365995605281247586097345128962102,1312271051200812583571164243902809201711159,1350403942564537833399225782042702287706168,276876482852898336196401209,164178806342241250217923298087833442367,15578742729772703643040896451090499,298634195694498312483772485,2436495720228595419067758450758,1339506269842911637459223167849955852294224,3377240671421038765167847544913,297428959638095568348846164,309522645611320887280113749,32322082735325394737246,295010370201167567220512863,160191203118089830464528454958331205836,421299791058940679129399593214162114904270805261531364747752937716,28042438110221288937718,3549179592655149304,227305653569584767202826490,20284756967689808503898857316718843,1361289658887129440048280389664088835234047,31879811277092125317377,696981373615926269470915442552304879704325,1285060426603059688532029074533869735123206,10385811996363685016678019982039304,85080734113695610434880810926968805643,85080734133492979066594167933251492113,19230042004891513066336222298773778,2416720116099134423836301367571,285340734711810198651148564,259947093583189105867266326,2297859734160186512993977932055,461828554846816746537982233,30992789678531565876414268742539546,10348711026563363692348696702363771761456060702,34481304692310739782954165007096096,301058541308287839143500066,229723062631075845329590564,3892234614885201898028365322534,4143813095423580455,461828407020607583086942504,4050661917871631396599383660842,3050424501049698372587767830827,18243686561005654557808087485114705637470837040,308303831273907890179971377,3423140386208717109,37193104124854432078136,23041728536384761700718761183353145,305892768649057679571949883,305892768721132865795922237,2278081712621519810338830162245,15416493386690639870343116580034889,309521759573011450078992714,31288920883831541242188,35273309543754053523790,67798741600669224645452894423341996368,303470489268775985860319570,309522350535433719815772499,295012141268764580006500692,309522645683396074307295573,299849025120701881922099543,24989127097901136677734560738089304,301058836456188616423283033,3773352469772257303688146196826,19797493857452180447155474391046494,37634781048553328580959,696981374102783336583550101968689448753504,170161711735163212030488837863302502755,1901671769201714720458137409893,10304682343441378528099473394309482,2416735833167915194939288623467,2535609513438380717724418382188,297423351251352848142473581,93547479525076172403227897398994100790558969567601,309521760131583148199025012,20771713134087214659384079620970872,3050387024349290319090063153530,37635789863667294771582,3367345621852282959114673985919,297423794045288006176938368,2476149696628070683185024571778,391706724553847431879596419,238184952586128548187150724,2476144861367676229619079420293,2466258269556732706572237543815,2436525943521749829172438276488,2535607095586705481650960505225,302267762492004611255802250,35049241881443712377145271124760971,2228552016921805903403476588941,256318840042486368486103438,30830500685096632955841576960924047,295005647204103770776639888,295010370201167567222086033,17688162846152130068757161623689619,74445774203715786664649797383481399701,284125314881608709078587798,257528356446190115056556439,3723878398533872664338930375065,34805427028982903952681496392341914,67797524626382444011397843746247809436,3367337155682124784364033808798,2505882025615091126907235735968,2436545286334863663240038783393,205376111180557190199366586613709805994,2525695103493445145635467237803,33832327020619486815331351280916910,1355847134777367443422545915224913008925103,1260165177169609706096111527340017896493736958324054449,2377133843234582070754981976499,2060175245436675758910058469812,243021246520722781740603830,308312391481989175639513527,4090301392622498481252409874874,30506011840789780536712614140746171,34156845574283226997105035301394880,8337122987065711436386981301919025555720156362678714112452,411053226980487224038824391,279812878904870586479869875017007012305,34156845574283226654767691946826195,3723878398533872664346716019157,205375867702510262222590531748359707098,85080734133465167279417053318921099745,460614315662265969858451938,8386082106241005575766353622873513864410601965,27585225980556892053241351174396398,32616690140372225563119,32616690140372225661424,5709682301696517132684382637595283649372756470,308303831273912289031690744,232141061844209301687638521,6253318206994635616905316894565375621206540970730553612799]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 553837445553022321423072656045019382951295577956895027926419301101917377283722358177409834224377302874235175058541665556615642099631247596330541551104893994786416452924988541896993966890771451236353808122836104638959713113683341243739019320063777799976382388281758776044438699518106962103064896189073187198603569417269447106832522257224851131299860462231964264780533848726782099415148388555478152215091785818831318485433792954229662769744536312871188499137016132106406747240770143658334483446757937818351884775424571846395002988814836185806771038367245408290958601633164032123394770520286821681747797430248653734912042524788903216089945626655572740143953551254721426498589101505017499080821272944249769468411153203577939670974214285100968391736879708630238469806159032239247478992757158225826146194141623221739108979271777000244906735375214843190755432791772450600525115748918000891484758916833401041862096195120372252484253829382692683036796683013314139138410948192019633404687798476788106114862104616147428245856088523384351646058591982820267410557333271494737677190585440349532911339753694624049005660342071317736573602626261400911747535771536056553839111674920435307429503998117590296432568859017428948683641471780548429011749164364181038819703964356436638719852835308499895391992112389402505564671839665213384642106020926691406349459408212826651048234533720603664271756372540433816494316483925555110117105883705407670521411582986682227190896454311603975252992771582449641885727316175839073653631279290796375832906516029928109333585767517458986848423955602626729853991560286982543252527299705776504372558231077850734401922364396665039560422474954265206401737369568863579785824009037913099905796031116966854508737838136756627508011797993213644241789086207508473617658475018485817935706195165379661944965550205647789298755826693980351977096497461274732220351374261025144448591428090438476525780283974363657223887673022915707683573858132951733014726942342600782361171801982591666496140773179730215626897410384755997462155117209197106023377549982020221638898813431557948171327971619414839279977847138475413482708208180722507328998189535453001177731786134678006746421517374175780529213448537948936623906431782805234276351987466271273344598281551066958123572268715835535602804988683002667973293693450650874180182529178595601449697178661069795335525321298302869940532027619997982243082364310385360504762339630632115708867366872260128926977822771631454997441140304465370114596092949594546886819657154282010293435506343395357660971989247161382444943313546180462257269502525135893250019091658835406749845983959128972725718471238053916583982223263518643974730519541431294254129503374360181705247611416206769386822377637522204141774531307485878624652514805948590540970823804388698983330387185193066999229477250342942061938541465615485080776289630079048723959614043541329230340708860438414922293292112701245862755996474928907372785488512465203260509778022045713666649428414522728514952743940593549862621431123944495116532703430897070603147927007425104594591478287237021804082337739750256390080308415513277012555608573312685444788495607814697721797884857869621849151329065057256530442250870655873284166349719053103501828694834976016742937318089281877592673568367096974601158727629360639885699505020811519552991646251827369991400772089462407744)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [290177470341320526220237447,11062509097488693951017125307846814380531063476,33945143977044304173845,170161873984468820345710939664747961132,4017553956854799238,1393966067056379186639482836755070722644880,307104351286161486278302611,4594082886394813333,281713661888850952840027031,37783417916627104865176,309522349994931395518700441,2387032527107716926675613653916,1901671767873459075158502284189,37634745028553745963934,19960278086147424687383575307230111,308303831273890294772243360,272039746358481350119562145,20041358196074371364461795717684130,309522645611327484350405539,308312390563164690628418468,259946208121428378947197863,279289021235282238562311080,291384329711228145885453227,264782796915679820830972844,454574999820965605759785901,411053227052551430178741168,2169124850849731419436969728945,4209143639198070324804252408754,1881896165367509749794790808499,2535609513437822187798076267444,3050430545678742395942117088181,3367348035571725408464978877367,132938378350957311183242123299696679866,4129922732009214690340228733883,3783298311641415384663353433020,165508034338067274143738734399155346365,3723878398533908750318340185022,3763488853161210071018967538623,33831970449157917228006705197620161,10304702164991478743359784409111490,51428197150749594620288036279727416088417100304023191592803268,1263270388984785606976159265425265105312709,10385831800987052239343518724266950,34156845569442210263649387090320327,25070296340730316931745904729922504,10385831803401509677656611004128201,84415795567515960144007297550290394058,85080734143368688774363780433075674059,80427868112026271033429461185101339596,169496691514600756586147933799960255437,85080734004719403193737504735049456590,696978714186309728532488657483610155031503,421296977789434534832156348633548472291564552386522571315098852304,1023691663359497750948041213714282748484561,1017785366616355736772187849979763398216596598760807380,1017711554404873293105251045721857102048736365873601493,305890702577699229794442198,1198451699891823006217954696153,127621060551248802435290570665981123547,305886274800611405442391005,696981374102595161235098419262841076456422,11107099728096437515142092565397331026569599978,10884048715314325628384766451984207245547150318,20527700224519485812100455857134575,2337514925536680037839022496754,308312981777799533271423987,1743228743095197694121862142965,2268180609716298340578940165110,2228535090779487476296339364855,158193710132211755781249296707784547320,2476177510334213606610425715706,290170534041230236980911101,1154365406816391455905611411100814678301695]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 8831397034861243557490890036279152524441408838642984097735820341766876746435840610395683374725532421415712125209138344906967131941335604883287491997325165448815349138952524991796735756566332255121922179233852649558760887617601547250415410173334050098092571303313900823250081066499250730339739564121023725862202782070125616797277440593094625404174306152090950295188076096740669942721305199859187439506618191585200971429465792250820590549001841306171060823843407020488217219363767681396379800919321988137358965316426430691480155559766564141826290506647421175773418979955969316659215744227955651686804952480602282795662094950170892301014572450817876565021295696032604811206840269908678686785578683221969720125640068449686852338615877497778986123378869419460217123250655392564708931247978652278735237761798249318220240063904716876212146089685149469979069512978041843873976880694447534366899876806778292357861618252840618610539761190194012854268567968805750864080217308324315733607308196287573840592626701261211140290766355540949313784140040190856982517532534398094576639972772398201003673147688785351380925554145780999541304551199524406640344272623064953870134258813315234104649044428686985923599252972937589102566748482554034678572124999251110001821817395836895088926010550432433068980817233580099367992730681128009352439639550743823782992612753534611334242883425393772719055466308115695787574457623417330352508835220880272413322682074400034743151066626058656476087149680661072206525740034863688077392467611914413865294485605024633674103213967947769962865811068764385757197079664761595827429268017891330255037747176147834985211064455657598844121401282558931793468657366515415436764183035446943453864861442107904681009483698390127853672368720584027240983812005591531444015560152708205964175965361377816510156276369429616861604520939669763130556354362308454332210899594197829714438486742520477753011223250147735568955296752653570132051267967493021615209342633864131946102245833779107198250205065618073289326704541955575659795070811677135361822725451581772432085832695630334269462454357177084674216940880999876937517827630514051254921894542068801028019645323264807509343332968936439174196591438529161588829656282331492081003655968333666425850351368550954531326029174203599414955926836046343643542108912997906223271502136310319626251351501708484280066238041116982964709582724647458740837592910185393213778847853644878703600761484002814344613768906844708689471813975339309098912732686252070586460483088700731799141068779002009444052334871853162848832708261085502314610731554061063065177473259071711527067538267328088138384979510987855562876150438244326368947909791567517350094391003255606514431033154378850314295726260114565901128979403705171846558871075890651222457048487914903052179304400340603992417200763816808574956197945785502292779379876608256092637738931405700585685880398361347229488342735863879642957366429312836589085389122859754322672557989610873357356293438550827071259636204021558289811706170812839600703854790428687090346195214602780590527716541508991616818143509788549589775249975297516599643697008869696629645204930287998533311676848)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [232136190786685404796591105,1822460533715320677875035839490,307102431815925334666124293,1328615239042711351141929650579851876244488,144236816255699510408233278015553936395,2525695107773648283055474547724,308311653576219420471172110,309522645611314299606604815,1238086333625308026694462643226,3783299521305050719057461845020,2535609513438380704520614157341,15578604088951669861494438846536735,285340734711847580704873504,299849025319003227543575585,36602663981590121454627,309522645611292308568742948,696981374102545613409348063619647491841062,696978715322243524299593896481140519771182,309522645737445878182714416,301050276284162520556805169,165508034357877941549763662685065452594,3367308141019678070733075487797,37634727007558166060086,299841940706251253621759032,5709682301696517132684382194459074923416296511,307095495515865831752834114,163512407106055497606972960848680131651,308312981777786339131890756,291385954105731089848114247,309522645665377289028508744,170161387176995472346557823917351771211,309521760077484977357626444,170161387157173929478655296354956352590,165507790582669788243555286333932969039,2466199027616472814692344634448,165508845664166816709109368794273291346,2535609513438434796092506741844,276871759909884336914472021,301050276284162521898818646,2416716485631804297076852038743,1388511583788808407550309123528258266078298,85080734143383198392956350007671037019,85080733895780679736624040544194829404,6032620893468080056648893757542394759811081316034114755681,151133585647605209121987682,309522350535453511024811107,309521760077504764539870309,10973186357906720921986753467431332256587717734,20771693327041715738535252530830441,2347411190672353560825658612842,305885979634683029877070955,163513705180270131314024237252435713132,10973219025011673613057445697631738572217097325,1393966072005812017716664023347488868932726,302259202175839142352952439,15578683321949887404290549089311865,1377607923699847395715645959524531767876732,1328619227943643260345179929275338797882495,3050387024349236269293706845313,285341177433676756256201858,165508034338052766886329406259382459524,309522350517454505678576774,3525789855851890215112350801033,33183923690242615170442493933329549,2436495720228649482054496197782,284124281611710407660215448,1045415228786829455761797949068030960082073,82962884726381081770431831518869366339717467523895843103055003,3892315606715947087957032311964,3852701525458814919160260336797,3922026173857911161597739408543,3852701531657929866203388452000,3892315612915062035000160427169,3931929687973079256753804287138,70157654437044745314441456207798624113733402827940,33102794100192273748222809993125029,1260188561508044655911585185355918483312165798616964263,31885849523972140216861078991051944,1045417887567339584087673761923824240172201,33183923709585428626567723789524138,18243686611517535748265115081422649414880795820,1045417888541014099398050326985730058034350,8337350466872558716764393869352979835125390728085119311023,1045415228705749342203498732358870035995824,84415795567524424396280674721834376369,8564177683784798918624673400602329491743906995,3723877189607782855722345995444,295005647258153567938288821,3367337155829698736953710189751,227304768017763045266857144,2337458099824367543779434044609,1388479678179248478311899987806571508800707,19959772942531243344146863953222854,308312980876996044913450277,6277865082452266012961501931862253463768640260707525238055,8564041564191484886412073676820866642938567976,6277859089928215059570604450811499438293059849960071011625,28272963864676046967050958799403122341684106609270647965354406874285252019,231612119925486537365092320422870488418846251790019050055163937992948430314956,228896917698683418732933224370477343329653528865709213307943375265634349653484,1875127168842745210498673580400548144822741010040452065763613357627472242246163967]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 5865364805318848635336189459130379655944752978698350946361541941465086767008230413397722340981272028886220232769436147952229683490320426210660438422189735885527753399217861461809057584334498604580544431947449494274703855168881156677855393096767478871476101197972029010938619170436125324300729992450307289924934001350061343162035797140139296393005145898007153130816887157803103093817386598796712838906019840925821330369510070619973958033090218636133353573470282558843176681002212895636760031751725135752251072247533248374657489740984123744612629211610691805797495103723680572260061046711771858403354383525963620487977988101597994939617595172563011873373052508849659183041884262989753944198154260962471292226117032848579596997275411917328819738316610219432971640569352766848584427616720728403762417944174924350309048400260485509260545078199996887810187260659558487922807771996323793184317371166135279635621339305966560724931718768168941364871208331780421052308175460895015125877759041284478547939502716223105291031492810332759387642793872928751195398774245687628503864579695149365821868113889869833764946982532636035831068547554232482110505444384885092064621459660153517917859982846965759703786483507038353147845896524198283246606221608078561165608616398591681195726568949948422550956948441322568484472673203617163028768947219333351130210970572662333011051754094847857947826755010194496305217365529547477541335313676561014681831963152647999054480915244548514615070387536158584886860289409475044996827657754175775863124841437656716768057690868658914416980863457871195468401432949449469778149504814042954055160499718176148033662766714444688180924167351235185694038268554185265649660396282278932056187162967664431507275732691328190744923312658851210476766227944068063148492982382806726244396901940241918453224052911538525355255348620759916765683278463909215584107952288374832625143657077133825275221087581630908191216541668329719806802011097578704249449225984676781043944938015703047217461013452387538335870394448701768888332314146738647135548364791746789810403815111782756378850310780539699933104954667621464141027647841564437828857267446484097003521005270594916479254192609863790695900809592056456002670567199386339799089515299927518884295492491502039021136735699539118632426672542508798570612872093398935128130614241825420035770191943030316667741108666597170492243279351264500046214587655854042812676643341775214059760834211906365284985662994317398580122716794233279638275054356219082156300242796079896974999719471298216673344267663156619725315918853730692262042615355372693382479767494058410165751627892767485516565619746932375247701323449484957325703013559469704189813577044076952281861866706286153852103876435986564416382591865401702008873235124690553412265798608874353324483153780472383685289591140866397059012707960611674658479354528675806921998098738852839637947232860872258907792200866072086047578962445278500297495764934349551984859583005304306648833950486925332153754459314563299254376827561615355022407000374582506482603151798671216353285209958653139158062370752842371713866944646102566100802812497459791725140368234042196240284978039431592316423130996338885016441518853824285705109492824295834)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2337478651710892959462247145013,5082265909347024365172429729487232281520630113186123781334235967856194,6228783314758051653227638200202211861935934995940681719371,297423351251339651318586958,2416686261453242209030447603379,2466273990020326920764349259444,19960198792695831695346800077250229,1822460534305670535827316448950,2466271563903627561578576092856,32616690140372225728185,1361257088825573407281082610975824429457083,766340220938502814888989801124450613909071593338740412,2386991416988733892787251748542,411052931922660649335398079,2416724952245188803124070227648,1045413897773644867344281700130785151033026,4040782583748739252703300099780,309522645683327902709423813,84044908667263852819730422567269238912854515523271,23041778053986333115929757148323528,2535609513881012426525422100169,1312271049821390833731057080786521673440971,2129479336930903436314551295693,18243686611516318437253807616320365604525776591,1017742977359174497359061725482584700300035361186455250,299847252377682208361979603,1851221156783989188807646457891859437592279,156867484299498984165461861715700358872,8564166801397063637015568182740064318328610522,85080734133488140559410610212701118180,20689959498930699710053617974124268,11107110601842811461836243899350617855316991783,37635645818847963881258,85080734133499023252970383310095785772,89892877894528383754008434706515823140884600332182,3763492480381408787072150282135,10225384981258663411031096485055040515461745436156066209704,7552712757988553242054139269704901299230664407067864014774,4708209471102550558317183157802375693465045580829874659270,17530454770452222522262677401504685756263604171,261208879300383400614846670472936857548,169496042477499485394918228136051089362,1339479017504862911887697150365171695230934,51428270716537943585882664531560675392594736523175405655334872,307104350277216626987245530,11196019563385062026443356060421063380442292191,4708389083079786826418318460728651482909560970392487501806,573444107619489180691408373275725112079085374809430047367087909739138640189503071827188338151745869750271]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 98486933213416204923044153222562429242414677524056027446797035436706949653176304400049420985843959605329742746917728223664670492661604483697600119963515368201651576127662079824465003524062572612652928599602733394201903707412501574623172846518982813655404596042858303842252033884773313327946333650900009415764795156597031543720041603708724039285612896533074160865855358362128553934082081486168738883044741565332494285671193407188850143208886271118284276353857274215154824460370475239703960163040123843174301254812021319423680361006003426959160488923307689970560372116096158932927887421595229253233448362239268211121643520019752601858401631639804711013820509024976413460379559656547176365815295643814329673729488419429005901768027198534943499529257852533407891407317460617897255549354635193731040496559415550275475872461396364403699810859119999141450702146796203392596584793405214069379722048558514257923673913553196074356659091065440594958500279144412636261571180916676526079037150706640407251460304717830636593737939297105931751164037374775925614777765543472851700596894680540798112608753309245563337736438213284828791976144473937618512678617067978342388080013173018231362508544046241438741539037483417233450756435378527203497196488814060475175201944905434947790114711116377508320121652827625658729791891758248174604112184865168530468691424194786849794891683035653184987551841865882389575729473591276928739920477571531544013479713842180084639227629050190648470289079239913534734508326307208941986978880069231324432149944706461149619904475548659912438682200431843292767966010939254334831557113332949488725504149625480349896024634180982100367554702866377923422267948379194093128711312769197603723588670742295672385753187503391928693876797391480227835528847674271096154220075143467926147358588532616951135003856983127570473098714514679068552638167352145039303081057485051051507154166021874337553577722322488299166384083564068463896977511109487150690049695615863606040733010284673068760652728108175461267010357985410089159112933208619446630897734868946751762916521491408485433071218152494897248571377424604996434516670706618022782852977888885334488209015713230821546747869622439869835974931308355348447988128616242802549646513869482672690751366800414495358536164034250457117983177037204782614036934488213092819935860775778469448667266460805741494913669424126025808966276977351161294166440497337560175549711095342129416623124629451032282452010072266948933155239080419677879883183488815879777852816482103430769325420657602664486977031591177897439807543775045777327711011004671796547713297003105829574202058042026747968031628017307647499731324137006921441127143691582213928018886111486885608436194414165912518286783007620587756978408253136725959160671011195450401529610644787982241561246026021559596247742738198064177586286439819291737371055521413576550502433197165864443434017316766272556005792471413960125600053990716662985284860015465888125171934599021107632468300683163088626377354043538230313971067224126776159459707872326589235716)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [36749301304219057397828,2773168244062731485534551810122,85080734143368687593267697174912049228,85080734143368687593267697176254226521,1901675397012191247867096080477,1339513580353677819544650990788494349049950,160191122354913103394714178018261082224,15254224201504966097470271701950577,3783299521305122723869572931699,257528946778035870267383924,4708200486886075263484637953751858980217136806171339071610,297423793973223808626892926,1350403942564537838235371818403174439133312,5709671405350346154864106078855704401989476483,162183666145628870042725544627421126789,37783526016212301488264,766334007594056802344471043448862238254593123397050623,11419370059878176119613181467311943600345981185,766340219555856612580091166349236081004873179967955202,766340221161510266874296032539807796635555208398545155,766340220626292382109561077142950558091994532255015172,766340220893901324491928554841379177363774870326780165,33207976850400554950918,31731696813386354172167,37340155633507915407624,27747164064665387049225,264782354121709476276445451,309522645052762382226628876,20771653705709708188312414103544077,301049538270257989645082894,19148862829528684590510480895779087,259946060457416992473522448,1257898213499882300444222693649,766335834471103465973118798054903133608367693312729362,154207811155368126830118547035684610323,162184477422205975481192584299027636500,3367308141019678125708656025877,1267801733813660833923711410454,169496042942969776017127668005491187991,170161874024146974818928713785924264216,152878502029946001881809438293377425689,1881891329073755308344841183514,10385831804610435641393031767040283,10385831787685473950608843332296988,1355841817540865734381935587041538048270621,10385831803404314033122381105373470,51427853734061832865253449891433941716756842184251439162761504,85080734143377149040987331453011140897,84415795567515961472821514555293180194,124236203214690940100156617822187967494631274520867,70157788263299990480607509934066420204546237341988,736403917659449070209781340338796135266901747587621157,620393787762087935201043542103521454606099839816690817199147000103,2466261898843615327814699458857,27585344862694772468870785960681771,70157788263299324487405764427816379472603009720621,37192960029470453768499,270825063713431874027036980,37488252056408374026555,20447046011898444968406301624443200,290170533230540537913680193,270827720116710870238634306,20284756965271809218648416914842013,2466208699613469670443574370738,6277865060162225144900260010985581451147754784000379363776,6277676489913423901880776313101726795470372133612223898051,155536227854777360888154419647360278984,6277823155987279593251789193665766479522119548357307179470,51427534974989332760370917338482334653286909388470512885080543,315253330043048718002769885396836181550576909580667736905532976994789183677190186669172378986706930646507726515773951]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 7130016058337273202227955770636691370877956270753542872089707720760729038574771470467992787061651077033927160972869927204862946319643881694379764556520890859544122131703451437454551894234240421624759897763033684109527336452284844436943198443397410140285540490973395346176159754586860171572278278071721571172118855728027924592534296553262573629917083318948484375147731043935123464009597132042270457212487936947000071784461262890948873991114931831496019794501939879973221007796574009552650434509495321433176720787825157325284299098657808483257848611900764911980902835023204269879571086615009746691241671750575176916229483024586248324139390609823457559805896389951876417758645301082282346150857458651923212998808244806372420616548617541621830825573337641495071472836614438067539254623470212733946220625240243098432092608552199946459856087052839205924742904300209689648401714799883044308705733144587720432849472521152095373253529582425262935336912037331170420919458218469138132351296275562800356364018602339514437748251946480774166517553282541152367679826870804049346439620399765739388274071539643058297735955527651042652452121383477911528526226292608305778824595915763311947156303713940559941475328692809456105504037831793689547221614631448773292126046089003135038642837418734701271906858657606942619224808055400556628668499358501784933476138184094026668760043875754936263915830121546044452372172456062642901042683727583592134683977111020574638011833963165967204630756643360791646785358114021305432830738127228086807844021508242119647941132885231832202439583351069384917227317312016580716767596810579132271559896444884393015776582328732955662720743390481344707345192001930164797538776774320190612862854355664072333829855786715242296008853465668340065324004471994826249413075175407607652279230311571500044573615489635523992207272991108110894523312207107904743057761231490548594105417857667178369760294654405181148891509325135821153461601570769846369872971568524462373771214991724176425574931589451798979600209432668663675570805509395119691230704502522812302065666146086322369874016907760853530672224271555459244207892480445667840476903031406158269643990350545622055275910211801731099100375583617035307902813209201535779280908174379128783253217588215705989899321622875952286575610446721077351771202708996702579241982142735737610274511672480529183370143761424175986292179690295979753161387891732895582413885861888115559253957670202037946881333675459064077887498308554255838881739303504064084646797426261124906422693838324418361006819333740438487628163215347587855468389296124431571423673835392551409086678535319589280487328494941442059879283209687538394420343399223559489977595433358643677552497361157169431687603946565527267292296977859872001321671560373042800210763502631244908051907798520585547409392849777388962002720330944369179306313840084384855787597823696314352808501297065985844248796979108860046450391979840093010798558252586939779087997323785410617803299496187244856413762883342443124193964177464844101977330717865355859827260413979807222306402210503982263092322856286497099055304999314378461780996921114079675277190875013800554807884)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [309522350535431527503635049,309522350427358332196889195,276871759891869938404860524,295005647204103772118819452,309521760131525973862294143,3367348036162021218834153349760,3367308141019678094922330579585,1312271049821400737251371363850716199264904,257528946796050267701944970,2416730996874286876269943759499,1017785366616355736772189087924638386875330014583857804,2416739461273719729719708131981,3783299521305122776650426032783,2268149173217211279009762255504,309522645683363088960823954,299849024472097779043279509,162185369996787382841289490529268015766,307100218206544118195167897,20771693256920623927917406926676642,166173459780906356629642006788687602342,2357267558304716979222925648568,11151712103540825691087999020226725076443997075,31140950614475461436308,766340951912530382145509490787011340362289641230869455,309522645521136743473456080,2466271569954772120498770584529,3723878399419406447471489754066,301050276248127125394170835,37783526022810445784021,30830530399284500837738257286865879,18824057038719933631408865756586968,257527913670269359289574361,226096285172231957805474779,33832327020622881016240913838121948,85080896155065975120181635654026568671,11419337388782212660513435393525001985913267169,168162920219455377627991368633841361890,93547390213170456800483529922166167235670265734115,37634745028553745441764,127620817192044119705560427697861436389,308312390509119293929661414,11419027014041464830128130486630038446306927591,20689959498930699854203972167803880,93547390251282081895628637830064123268028305417193,20689959498930699890232769186767850,232140471296223737095267307,232140471224095774313161708,19148496369051549282183754154386413,19148496354543554003092665999434734,286543756636475724473443311,232139881000369397924504560,232140471224161745010828273,232138700336730668893873138,276872349935443502999938035,291386101679608872731812852,291379459914943037265290229,232139881108508565539529718,284125905177403645358384119,232139881036389398850446328,291386101247263308504245241,291386101787695263788704762,286550103253245176680162299,20689959498930699800160776639357948,93547390082502027902843159952230317981871272535037,232141356848038860350170110,232141356775963674126197759]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 11617930355778253356999926393954720399383890459106543818239234370344773351157198734528208195308922253443628605293039500531260964540535260578162688735738201355387223721868766156486492961419833431223781286865557704716493382539993840801005862793876909318671402920586282861978155061549053633134953938704643038575493345085775092980949731226246821594911132728471188943017362574352271727686211704306827910218083341828318986123728758256080955526658501428283571429002796619057362130535292886672387051384020713338275350234494219383402871642457828214034070755432674106986935222958266104123098145763250138319344865764321182200990592382825753826489277866142634619074819947032376117943789318672192589903504309459884780500641178557056376634095460495515829975724094493806047747436316727820615897958142439678188958023735239426695566576490416142112122946962766892172127507777109260608794745541693648372788615926200363309769083236474163888868294973828295086939177313238123666020162914613487270254971826062665171413706106553789957916793517720346441555242055295411380398861911483032012818055575700198479396098605151516653825421098841361661872721630411374137102381544135509426931138716491093984829518320371738324838229317773125820763295915871196633349722696310846795687301071231744722020276929618026216737295150683695421826789167060031000685671031274991013307428082325911193738996046105647924805228583792481266387263319304407974090099040149007610942124140745985095719719008981717347077586384155508917171742462048866659938047544033432015043054096723426648174776564952463540992653317142395226617594619576153223894356236815683748584804431375192727582561758619414143803732381845955174202822675429149911283106531846958013646174356990632992566956818527744640624657037809378920819046179011872970798708423601259562956644101409050837126079914691102082064546040151926014278340133038256868237641421510239947158985452425851642484941470729760607003791772364333970367689688290928244788759200611612472227844646731045960375750052573963019546353016166340744750075113231470671467043951504340648043894495660483922816830129483368955650276690991099380511859386093319912292496920233436614624634800952118593967727087399113441988373642038477628390969908356263136192540451997155708426648315093102390400225128293401014346767231614394734427965654903874613968847284292362357996178213884521438466583249930780417925441241785917734582308025189372894235971918993038024766123035862911359175248665693319504119336393861660585671922649465402495361854130004826445357941892843638177462779060232587099295401345734992090126779498569176317486373595228572097845610133276809190568941213312577270770319927059041455625664215592961371544365104820070515552433253864110842256513628256338475943332812174019389383229931991435338827739826492464306310455815462419599884791205530470217475023506659231058261345694107633286977550593181304341897074494031232550995931509778328703619196422681303644898486774046055909835791309544178823241634686173945491706335474296892684705434798407485776447527951171799766593588524985183430253121640332306432377753521488957573995780933261287285457772816045169894102519380889499835102183736446209773107149910680337748353106860)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [93547390245837564024893622414650129549120014033921,232138700336664698196206594,475136182460442759760323594,479971885738901276459148299,127620167996461131911213189365128111121,18580588900150483408262286074586130,20527700222101486526841191176479763,4050771934844069234673156006933,19148862829528684230178511718327320,127614001193071883220737512222996177945,2227012525819863090485083937539107129467930,17282514685516628927157281106568221,152878502029946006309082059179198260257,15577900838654786720336648629003299,1236243318414406206763265006525355989836213385880020005,493270070439323704448001062,473927257325489637652702247,479971886423562783526233128,470300479866645750128583721,489643292980479816923882538,478762960676014545556218925,127616029998616332367294552665055306798,18778272889674375294321554681001848232334664751,15577940457572337426774320805454897,15577940472081513693895267054527538,124236203236469011258548389870538270104617715115060,15577900837447484358381668963329078,127614163808926223946007111551636612152,1851263690213724078240344193877598519567418,9244587835104583728328996034019015050939442744123271554108,4040868419843187223391062991939,3367323858974046723131675649101,270827720638989863851304015,304677643065920479614215252,37783489987423336539225,37634672962161467303002,276876482852898336198141019,3763492480381408760679576806493,10142403264407387126731452153734238,34156647478486546852598143961932895,1388504933835696859775657761666870529107045,8564183137609780791461230123354799455544845426,766317930897634753645607996689301808222414841582625909,34387865826016434922616,127614163670260012813105925155257984130,3783299521305122719464814519428,280503998127444381971784844,33945864616762796942479,36454369591613561250967,2109681968446854117084629050520,34536232493511633544376,93547390153280760222398360352612236327679060518095,1045427858481307711296718567406825912083674,696981374102783342633197795423546388784347,406213244093423620266140892,20203528323086868904244343497303264,301056917940763960295826658,301056475002685020172199139,1238070616261937829774353147108,1045430516531611470137142120123205565818086,301056917670499597967959273,32174923050122514113778,307103760558005563345085683,2416691098189592370070018860276,32470161148235592410362,297423793991242603572077820,301056475146855194298426622,6277841128439939657405838722354889598649635558092218213635,2525680601992122576218187900165,85080734143406167983456963770077586694,257529536695482281176868104,11106996253010550881711366752464679293551650080,20771713137714434425714979981239587,30586745259802043801457001245648165,152212184260128029954776365501509543209,127614001193071883220737512222996342058,1246945478032118443336181805386779072668979,17282514677053410103883984028050740,162181394238423256199924188455881811254,301058836402145420894840119,70157654437044080700433655393844610705089325442361,23042055352555132662802367977923898,10214901110852686051245097431472752240321635646,19960040339997728289533482445874496,421299991779076639580058711003534461498356989852568556757863802179,2139948092096218569611110345890239391638854,127616030018433044992785455034931356999,281713513864487812422706505,2270613857345540795815612733941257085953364,2297896008576269410524477957462,20041140299284644023675157152277849,304677643984516255467873657,628656664754946093489219223586450998534108181473647518851435079044,10884048715315299421755620849402289780759602566,10214977356039682403258874383018677429946295703,2317695794469326204028762203544,150218342266450655259886865157568472473,37044737459567378572698,127621141819554637985848484439170360732,1355812570873679042890414234313295125685669,2287990063768978781201242531239,2525699944805182400079638373800,2505822781018139749862755804591,272039156062756743654942128,2367224277700905151633784055217,19311191453972050033440985976939954,20771524945434970303965188069533107,286549217142820971910407604,232139881000296830157071797,301056917274132237923657142,308311358410205264472974775,308311358338147670435046840,93547390011720637046127104576748394648423667508666,281709381793815301483144635,281713514026667976542922172,272039155990699149617014205,11419337376151220345771281246126801423242110398,2327604146206774641489642268095,18256070323517890667673397472798144,288961608167623002966468033,232139437828081297414202818,736403550187758795133728071025411068847463435308377539,169495961347861070788236532334697915844,19148862808976945585028374506513862,766340951377111047561020178964808684046141718489114055,20771713063960809682045636934903240,1393966067056379186639483052987239349888457,286547593829342485469865418,20771515041914656020922988876539340,304685908342177009932182989,231612230528689139146375638446364346799826030233473240262727364659080600659406,133602992289420183425038854721934206415,286549217611371267902940624,281711300255198967276512721,162184396332156248638394712743722624466,18824344281917986357102609252230611,154206026224077914612532754993582056916,127620736062405704656156827960338687445,281713514260855157166187992,308308849310788272138167769,3060299011276903786747347772890,170161711735163216900501368288514680284,162184396351992309980552058704588973537,305894244352561382026782178,70160286262581485178596160990421112574509640459755,10385851615278137120480061341607405,499305107032317927720134129,20771653642839071557758212707198450,232140471170096582067496435,15578742755162507290432899148424695,18580588895312565709721855768012282,1339484334579164754339614671350372730152443,20689959498930699890232769186768380,20771713132869729046107292439553535]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 13025830854103376752471094854065649063807365533644025837737335212956633357844725115596479792193731022606905331438370994044294227899923966429684206680768955809145101595981983517463764173560060110956921442365602192450412180136431412897002914387084099533361004628990922201195571623950276143935378954829321202006051951353448498810596220836441613121946686082709152346357097963675594490028167489301174255018749892396822780663632529591905902270480942715760459172946174325986341376557466139547155035443478048633100167434750801411312701853184645830354494179205267735206160217653819094355101255278267607437234336607456460341968117500851420819335706597914818493749542973754109253030267251996957510941875831031068954120369225278282733403441256682559806022818358344815390963444546185877484221079481959933715325469123989641700543648857419633484728090252723794888565256738604380928946909396575717387692405660809621011445848991545511231682767712684486338879664686307331148954584636130636360492982569075430545260167441994892524614278268129437581929912238256614827621360853744002549934586208088920767194430380366833644317924884403565195001877460675504863190832140580650878218599754546423800780625816265274912162006571647676212443230330730521716600573828820611409012948024160858352571009167186304653028553038164154493724140690484393423161604545153837574104754998639636304564520165755892308381381846964581996458778453902589190941093199241937411533569274536059396147423205928099965051848989514643958310058653568019965374999926387166082402447872014721050899394938456934949044568540085142442573164798027525905061271057553817925923878037310126967092249642765034284870348022172318435897713309956423277959829578754793309806061846090495239847160851908068431095038204543803577764510312509569765926141359721813593411221373551261219515001008045769144269628722423922515122266843400624783212629046137273501892273761267369190661669805895712960263499361686143883524909889319478672664643059238951128706303550692596870893048645229245101554420489674225902618344173831570596078972223164238518201081204137473475186761641706116054315611188928311443832607970633476861190165538418941236805932933520308874581677531031078573361195398642510892065873643105932980359870769285283535950507206422752587188706354389060229362192417663716147049214125529729842436561687659229939848218719527192288550652461530478698235843709635426696748905710540748615811230736052615176588081178125876183018632631078013858267686184496305833118497548192243874277944748456133997655381025597300615956723064997672641933094554114074018964291122353688706753451230121594052600632439090537681641212396179431256471444918296906237642002572083453249214292667244704110804187436234093822188252078098765752226964358887091531505250864845389065226976953253181647198168764506368087444658567504672415023730421836033414212165599917501106351984899238278399908743016004183324659073384649710816102294610830012707639444324585022508056848210302555738380715978115531422668772479165380411219469218776967990511762253807753806216411268302449159826765749144091464091129107668505933499505168441101939924570699239975756114644040945275659689759676376025659864235590756662650337345329968630177503949026351601192810616059654261777835173734583875320327309190099093436549868077482046402573388267207941023668784877431524867260199877773104574343138464264997657685209053216343718369543387451613282672193445575196279129863314807302854302700813126211426421942695708125624036665023365979569431976828226315646659614440456576727403414584620311673681350536321504749299727431577174148986505482711799489212397613487273900994396263084157540728771567164628103882169338692493757899507928077040352696881226161539933637451138900896228575492026921085505409075212435433928180740991524326252873342)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1154365404869250423395879088706357092591110,18337199983697589753401932745418324,11419027014041464830124499281952616868490422134,127621060650284005725586764279739459454,1393952113407975449336742021051266423465857,21203890422931499725410845795589139577529958489226507821741099445822039961,766340221518501861799057419147504818608277964194752411,51428123552052613465324875785220935346271095078028598309726118,3451289536069723825180105553397117674045382315197529759723951999592367,11419337354218633886858150914663298063805065138,1350368053002934120327908498618140164138932,18580846423115005920092534415042517,295011698492808666714122198,20771089137344715140966998586173400,15578752663519410403676157642155993,11419027014041464830124490132007259539585804250,93544669299027679888558197762846223136487843473371,93546096568499122269984895498004671022383691114460,3451287879114850206229980486880950925222459663209903629408276688185310,3451222058932557357988294288113648633717635729390347761050592310372322,15578752658683707017179628398061540,93545516749123960473783215582759172147413250910182,33797822252425529305063,2446427047164985207846250489832,36750039964923468752873,287751944694438015379023850,15578703124154517507907668822861803,19797899942890167070114329367947244,18580866232573486287597350386935789,127615705381019007726632168358139078638,10385831804610435425213651778185199,421291956500377056936179674129644462547608093636622315142440200176,421287737797597336405577169725918629708306664205138792678643640305,164844231270081557963657577983120189426,85080734143377150074437397927974021107,236630168445999530354504638092465022964,34093708813911246153718,33797732151842458150904,127616273427155327669698433426777745402,1045430517748625375835326268994460822284284,766317930897634753645608135284178938185904135057876989,766317930897634753645608135284178938330019323133732862,766317930897634753645608135321659770970874925074524159]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 97928196850030135519351134571101889624352321496818689411988772330830135947054222014823119328217601034743003914651389520030463095383564776162341274114654080678088462332031333885901427473912334096098151588082646170181750415904789621812903914827584752468484870661686626466954692900121543362806036831332171165565937213989841436659415063892935709879056394329792585160674411051019277093037122860257931752091793599379139191325711890494807171103851315214650565370603338214653788693080717777245927551824043979377116853517023133355072252972123623449468647942090172300222681615520564452410668146610276602239145747497168071154343209413000880417064590064479043492419321543806487695356596463029214638255202076602181070760761287299324286584900542977953155511797968197223773508897101443565551205685514114685703003742655452838473610346694101500729278459335787924225620965064551974500827463446212655339821978914090543692723453993064035928910075239991529351784268128599800065871763931951141370052866940503068724459951330575177425259014874296660910647719468570681502346921352078787517808135937871021779004195358826241688260323882975809040782202728885074314346627560338273899310665763643680861193083024535876108460766358155589215645674233777610027447334393930044638948058203131260055870154206725654648288631553045778162595671907652549065052843124930217428677344485501469947554989902450263460492409302598393510765884617973164727902979752894780280434105049547918082797353505802069409632079391985672392098825576509311292397256172425573240289064942366732151963653841390580008000540616534094885676967486135780554264920226253184913943217755448064012064504468639688446726769263659330001502556073028049717504861782433374474932189406857193496181579775032715738094715514368757949647976120141233927723738620817888542801351246145267973206041383909732084511000828954478180792071867453108654436550402823261777524182465602933755887825948435930647244936047564378666308187731573603405895781693223228991572228838913123011064556557394935488068082263481384545800638984247150919456650093016396279272546953589922192435517129170989983222935024930126993810453572847384058254297388821727175141271571981207502778202805099614854735993139194434051432619160240338110313317416415824549143540528943816360242932947611989806413067194524686934211338094135405330873025440390909152819521070647859683677307917867546893021972980369411230428666252718526712950463814931647548418020671328021635298769379486224664234251697618548653109391075277290898273761536236704862393427206107717032829079481539165090485568892101360850936548880333180086682413190147336767644510645998853060473547156798461809517996587264445856882215354060185544580469672589913915681869081032766383116981043523775053515093417899907946204864233904215988065870795129928198531350460389370786595403428997207368700226654661108869198279636597904118251201919624972221636010607710256148765433165394026560064600709967520083544762991131413914639194134745482508445122045846675795996400465429523008420994914288)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [766317930897634753645608135324078212905914542129588224,93544669299027679888379863058907068562428463589377,93544669299027679888379823161403470154883895437315,93544669299027679888379823161403470146087265347593,766317930897634753645607511338217227436742480671385610,766317930897634753645607739143363562832983184544344075,628634167622506078871802304358125698129464899256022065158665709580,421287737797597336404595675570413962217887548806716583961244379149,76737569289856699081030554731135247577898198427013923401017358,5149771101163569798117804477301765719806980944164209658417519721883663,628634167622506078871802304358125698099757965090901998426253076497,3451189148037917379826447774251049784504239597217809153088481825564690,28272141500726619175538260532307514655950942036034563502410886857330829331,628634167622506078871802304358125698218588119604102358524821940244,2268163684311957701234832451615,1285058432355328686190332349889365841160224,3828733714473188448179120737858111460868485607078444390122273364388081,421287737797597336404595681016261385704951413800493718258490190166,1267801728500692302524211702108,421287737797597337136550892369598493034760848473508171780511934850,19797899936848342291484760625654176,3723877189608053106897246235041,5149771101163569798117805280281040032309680175745746818434052712737214,11419027014041464830154726854661560288150465023]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1629672423197462533426154072343063948369596604835812644024298633785081751879406477789176734677180848290864125974406507237374465726184568717085113623494139519979733154800154634490226026849443187206840914716884991950132393378226374169531060640843988935439400403198468914857998001818730949071390399766552914327498062955664247880284495969183258019177261629548299934332427391205214771059933361459156463520110732329813694046444240954153411028819527363123681245562470631983766661925578032999639949171390517821178924880502350557855681267991996792703184146796064820409675769668763548756558348092131612292640891392828782509320613685681098971965290087782032123244190417049172495089993468573715042114990361082767757809554058979720262030144659213111168766280824769121464506759104035265234804092351194877832387387253521328909065861605411736132416508264110341064951304996826881910694876304870746086423428748907998151297143855361580594806876621898360524260614891332394921779091148172868463759376920864273001067868413184452502108996492763382112596057559650178042400152845065031228178971245233668198276648824808461686777756771110951134366975163058499516343576160716792492610155933188669703459421461024923993140922868536948735753973427147729965957384383050282042277434397278606034315859631859625146386636195181374612319536722808587110116884442708313589814192083775326195176353315418096467619148085906022823730177818468590921948805884133390926374818691317725654557075688744317910130005538300483814069681218742039686673121900589908346057154261446320074213273299381713780050366467136726419511770789244225979706702022379620354271239420939188244264298221986140367990404525707592481820395243840591241758181527635456010543555384747886765068154745386391968362621971643976614438568136243206501857167154016974897262364326085434372064803818322038096276095714859407280188843093122220227153118960827987090890854293710665388579691855753813714519825278467547886242101810374195771399696990143757333203855008009564375052624028410246712345237040279714697270900762072040960788527628128668940939058876576896225006528015843387236601028394406167928152684572551834811633686305033134684008082629488182364802607556414544100297954952517260172734501046134630021846035910798839420559085685686650670522519497165936580995481283594432861613219435126980897830100341665604650651882077845582950586376463813679661100857562273246285020392611951686011220592602008447048570089757606583980428020099936875894546760505927062713586673578364743454142813263873690975952089223127847936002484693504145075674572105827721076098857051536357727090146606186869392405343976243640712470266872803387988338624250979150868744160410293448668755145909132841535084814841312870162830759358997176587517913468833118188656335491548635927588901736555266906506594935169294331423554250139309794319892681072644958139814636998505796532734393902151159099112264378779093118495669111171426381765427041871595741034)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [68302419764418047686179894188078219913636633962568038572763660,93544669299027679888379823164207501379069522389562,93547345410230239984880821503098240062855509355150,766339854715665164619096570804327055864268890072591090,766339856098311366927995205579541588768467303443377077,766339853600606125956143689772723595924927980504001528,12283375995268983118248926036161731686669815895875442717265538024421413397664513069615257339112447]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1360338847566569502665552923459447708321689023021021077614821148252829843298146441219064560936187744685330438279420112004295840910045691654249152258533211021502818838868824271224184784315732980280495714608218973829430483376258921035922378209125915058626163996346807858069577390588260129639541324173759976171102612433163874101207128297773013922788533173016161306370911813332176136562908199265580750629577533965965225072301927100762025376702853254582469387731117322157104566925170668102989185316163474245149687508535405128729740413144486901771471514723004420437056549064317860313668443295007075424181540663119619395032628115476109399860498772174602627792908756826202593001500307512031939922798107906614784550069503205518613663817316032363538813480166842958657843550213179525834921003239841763090789311160329465643762952725802528460134817246267990842987908496798186626015289190566937779320493014109780938948070210777147101093099354851399250831861982401974887187421616374239998268219867611150471101081693996656259443957240595245847943995169711125985173621359136936289252157252545322342033564615371136342210547084694826334872158399758140421406493837665922921254808343184596647952370890020753562427949598983997413242285634152754405203657492055148722812489275999784011790178608552574416018806658165308879094262461882325960274670337930957219929755781799500343385523581383546548478515800930260812841630051705141421811600292517764117608595489256751905905470367191455637050615171473243832271617820909236274216020738722672008596352724815243132415612202003058965188441885235253103392209804431307634434774041527148966753621074276446838832552154750073821770694982988750975337072956405099377040781845275247957071389898521575427373760035274328111318816341058648239883044223092352181142978832163677772951860487172594205723812069471447422118897124407869284617763746849391273951708627374095534658452826349972166500273651021132657316186927610926925468061150835988571086877520689470496143559672248450610386234670229606972033529516986650291862705086361941426077174540368155638181099199366273265455306199349664762525058890395466241443536982073039639289211430644267308316466766472932523729222682927014569423028835315973094129220299098357343021969074718398319635999389299916705819932731710629897606344962608722554183749141095548782837304381913694593075783467904322519605553380285511439755945963455287957254553066513160180467025167381682648051461849848391699978293949661361563652315817834261861041770319103570685131558668649383178572176465555842722378089780897167678876709491154706481150367458803238208235279820473546985150440847521424574181448477120008595503131604838866641112904256141307660257494557386969819940612353833900850975599398169803446262423553618904073244946840406160735108732996202175962)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1393924196049983499771055924317292424244705]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 482 s14 11264 (Replay.Compact.unpack 482 11264 4171370774933326969311829066609808207486744981723981391313984968906326995597986986133196878835682755773004496216693815000204912273043888438968906995419556666601501806642319515310803993970338278477762942301613988141516663376252522514164350453826560606559641311940973682875943936198574194016380589931861873080343714534441081322565549016458578035965886537125836458201304019038455227840273718281759874443135343136092517959832242941005282024115703040466694219175992813890268548131251919915160471759356279990907447969314811625535076780723638260813801253046298967344977448225621571541310570725254188966893201946606840035858543568243552830741756810576505577925593528005533958947602258550171975968438246052801132862426139464757656499790107205225248451180182182375736588058503231727351157696324742244772853417026406323453967387156706368872292850520769931936626150911757953747963461273260601669773184695135627743213672553053211978055004198883717325878949111942111330397313181187242521799126299155873086373349737836017271986776894954114854722791856166637390929629913747361203358339958772345596773152835641299122126905259376760858501735442965071317193488034603825770530877916481666975496868311284899115820701765526219368491464996240754234945377067512467527965239285750940166158405460160093457282497011692921486261499744259006870841183875529987060041607790462362251273888856157590729402770101791359574844277249060983751351633498067655398544184650060828567560863708216642785406854793367026398907280033363706751484761420150525369636931873019725682685679745365952301553287236546854755635290073053214726332407748492365063023763627820073432510479410387989555040346336150010884661294055689957652835379324718173355009432595945792216088410731830771789696299230529010823600319971268246330194583991659082512371108592939716682120417971388924225508310050839436158467026073622883912148526953288774256831605797161638547134981855797922089929458083393612775045635663598907230216322364464589642945734063642250380994380889277546351860234819567492533488930791567853111269966932932993363812426397287036585367303066462523193841747190597801812052552791583781380228314726924209858865798798500234795219722545829535885895640329430437782843387007902050980958036515441372499852357827274338826140202738817444685148075973946145277999560950777719686666275486113458029630366401567964889060902644347423148681385848111746985466493968388838032198105916517854409041482749702859666556110344087356111086757140923149671064715387525371398009035168223146947241318118494429818312122068139262839866640903262499929382999402204502394207648071015745849)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430448824996185360901915427555878881957601699639767576084480 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))) 11745
  rw [show get s15 11745 = 115792089237316195430448824996185360901915427555878881957601699639767576084480 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have bit8 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195430448824996185360901915427555878881957601699639767576084480 : Nat).testBit i → i=29 ∨ i=40 ∨ i=44 ∨ i=64 ∨ i=156 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430448824996185360901915427555878881957601699639767576084480 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430448824996185360901915427555878881957601699639767576084480 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430448824996185360901915427555878881957601699639767576084480 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=44 ∨ i.val=64 ∨ i.val=156 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
