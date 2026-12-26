import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 11545476112387)))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 1105927) (.fork (leaf 39033266823171) (leaf 39033669476355)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 13745036271621) (.fork (leaf 40133852209157) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 92919001391241)))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 41232558546947) (leaf 41232692764675)))))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003)))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 42334217707533) (leaf 24740957888517)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676)))) (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95118293049477) (leaf 1171471)) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759))) (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (.fork (leaf 1187857) (leaf 44532435656717))))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179)))) (.fork (.fork (leaf 85222151577731) (leaf 98416291111043)) (.fork (leaf 85222285795459) (.fork (leaf 116008611373187) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 15944596496403) (.fork (leaf 46730922074131) (leaf 15944596496389)))) (.fork (.fork (leaf 46731190542357) (leaf 46730922074117)) (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 83418980840616371656237060) (leaf 86321931657363)) (.fork (leaf 99516071190675) (.fork (leaf 117108257235091) (leaf 99516339626131)))) (.fork (.fork (leaf 117108525670547) (leaf 117110136283283)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117110136316053)) (.fork (leaf 99516339626117) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 1237015) (leaf 17044108140563)) (.fork (leaf 30238247673875) (.fork (leaf 30238650343447) (leaf 47832447000599)))))) (.fork (.fork (.fork (.fork (leaf 30238650327059) (leaf 47832447049751)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 87421443301523) (leaf 118207768879251)))) (.fork (.fork (leaf 118208171548823) (leaf 118208171532435)) (.fork (leaf 7896026202252887867526) (.fork (leaf 7896026205551422750854) (leaf 1253401))))) (.fork (.fork (.fork (leaf 48930482233367) (leaf 31338296188949)) (.fork (leaf 48932092911641) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 88520954929289) (leaf 119307817394327)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119307280490633) (leaf 119309428007061)) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787))))) (.fork (.fork (.fork (leaf 32437539397651) (leaf 50031738724379)) (.fork (leaf 32437673615379) (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)))) (.fork (.fork (leaf 85232590957989897410068490) (leaf 87421711769747)) (.fork (leaf 120407194837147) (.fork (leaf 120407060603027) (leaf 120407194820755)))))) (.fork (.fork (.fork (.fork (leaf 8043618172539877081226) (leaf 1286173)) (.fork (leaf 85835946946058649289785356) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 88521223348365))))) (.fork (.fork (.fork (leaf 103914654638229) (leaf 103914654638221)) (.fork (leaf 121508719763613) (.fork (leaf 103914386137229) (leaf 121506572181645)))) (.fork (.fork (leaf 121508719730829) (leaf 6936696433977169445004)) (.fork (leaf 8117288054694580748428) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 34636831121435)))) (.fork (.fork (leaf 52229017165851) (leaf 52228882915351)) (.fork (leaf 86441664369572614550798358) (.fork (leaf 86441664369572614550765582) (leaf 122608365609119))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 122606218076303)) (.fork (leaf 105014031999119) (.fork (leaf 122606218043535) (leaf 122608365592719)))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)))))) (.fork (.fork (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 35736342749213) (.fork (leaf 35736342749209) (leaf 53328528793625)))) (.fork (.fork (leaf 35736342749201) (leaf 53330676293663)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 53330676293661))))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 88521357631641)))) (.fork (.fork (leaf 88521357631633) (leaf 123705863954589)) (.fork (leaf 88521357598865) (.fork (leaf 123705863954585) (leaf 123705863954577)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 88521223381137) (leaf 123705863938201)) (.fork (leaf 123705863938193) (leaf 123705863905425))) (.fork (.fork (leaf 8265006124671624741008) (leaf 1335331)) (.fork (leaf 21442960056323) (.fork (leaf 23641983311875) (leaf 23642117529603))))) (.fork (.fork (.fork (leaf 87650737709102135901454371) (leaf 94019318472835)) (.fork (leaf 94019452690563) (.fork (leaf 98417767637123) (leaf 8338730055520019054755)))) (.fork (.fork (leaf 1351717) (leaf 55528357404707)) (.fork (leaf 55528357404677) (.fork (leaf 88255274414891845003001860) (leaf 99517145063587)))))) (.fork (.fork (.fork (.fork (leaf 125905424130211) (leaf 125906229436579)) (.fork (leaf 99517413531813) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (leaf 125906229436549)) (.fork (leaf 1368103) (.fork (leaf 30239724199971) (leaf 56628540137507))))) (.fork (.fork (.fork (leaf 56628540203047) (leaf 88859811084653856798556166)) (.fork (leaf 96218610196643) (.fork (leaf 127005338443943) (leaf 8486322024707295297670)))) (.fork (.fork (leaf 97318121824421) (leaf 101716168335525)) (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 101716705222823)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128104984289447) (leaf 101716168335497)) (.fork (leaf 101716705222821) (.fork (leaf 97318121808009) (leaf 128104984289445)))) (.fork (.fork (leaf 128105521160357) (leaf 128104447385737)) (.fork (leaf 128104984289417) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))))) (.fork (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 1400875)))) (.fork (.fork (leaf 25841543503907) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 32438613270563) (leaf 58826892337187)))))) (.fork (.fork (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 96218878664867) (leaf 129204361732267)))) (.fork (.fork (leaf 129204361715875) (leaf 6862972516324592599178)) (.fork (leaf 8633913991695816810634) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))))) (.fork (.fork (.fork (leaf 1417261) (leaf 26941055131685)) (.fork (leaf 33538393350187) (.fork (leaf 59926403964965) (leaf 59927477723179)))) (.fork (.fork (leaf 59926403964941) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 130303739125901)) (.fork (leaf 97318390243469) (leaf 130303739076749))) (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709974640019669132)) (.fork (leaf 1433647) (.fork (leaf 26941189349415) (leaf 61026184060971))))) (.fork (.fork (.fork (leaf 61026184060967) (leaf 61026049810471)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169870) (leaf 105015240155303)))) (.fork (.fork (leaf 131403519221927) (leaf 105015240155279)) (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)))))) (.fork (.fork (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (.fork (leaf 1450033) (leaf 35737416622125)))) (.fork (.fork (leaf 62125695688749) (leaf 35737416622097)) (.fork (leaf 62126769446959) (.fork (leaf 35737416605713) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 62126769446929)) (.fork (leaf 97318524526761) (.fork (leaf 97318524526737) (leaf 97318524493969)))) (.fork (.fork (leaf 132503030849705) (leaf 132503030849681)) (.fork (leaf 97318390276241) (.fork (leaf 132503030800529) (leaf 8855301943827497320592)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1466419) (leaf 63225878470707)) (.fork (leaf 63225610002467) (.fork (leaf 63225610002451) (leaf 63225878437923)))) (.fork (.fork (leaf 63225878437907) (leaf 133602810945699)) (.fork (leaf 133602810945683) (.fork (leaf 1482805) (leaf 101716973740181))))) (.fork (.fork (.fork (leaf 103915996995749) (leaf 103915996995733)) (.fork (leaf 101716973625493) (.fork (leaf 103915996881045) (leaf 134702859460773)))) (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)))))) (.fork (.fork (.fork (.fork (leaf 9002857885867424645268) (leaf 34638441930791)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 1515577) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 66524816023607) (leaf 66524279136281)) (.fork (leaf 66524816023577) (.fork (leaf 101716973658265) (leaf 136901614280873)))) (.fork (.fork (leaf 136901614280857) (leaf 136901614182553)) (.fork (leaf 94902964506261946789871642) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 94905178124557991190806554) (leaf 1548349))) (.fork (.fork (leaf 35738222026797) (leaf 68723839311931)) (.fork (leaf 33539064438813) (.fork (leaf 68723570860077) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 68723570745373) (.fork (leaf 103915996946589) (leaf 139100905971885)))) (.fork (.fork (leaf 139100905971869) (leaf 139100905906333)) (.fork (leaf 1564735) (.fork (leaf 35738356244535) (leaf 35738356244527)))))) (.fork (.fork (.fork (.fork (leaf 35738356244511) (leaf 69823350956091)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 34638576148527) (.fork (leaf 34638576148511) (leaf 69823216705591))))) (.fork (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (.fork (leaf 34638307647519) (leaf 69823216672815)))) (.fork (.fork (leaf 69823216672799) (leaf 69823216607263)) (.fork (leaf 140200551768223) (.fork (leaf 9371810785588751548590) (leaf 9371810785588751548574)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)))) (.fork (.fork (leaf 96718788228420168508112928) (leaf 1613893)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 55531042086981) (.fork (leaf 55530505150469) (leaf 55531042021381)))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941)))))) (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 125908377182341)) (.fork (leaf 8412670172896167502018) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 5839069255) (.fork (leaf 4899528711) (leaf 5839052807))))) (.fork (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (.fork (leaf 14430052551) (leaf 15503794375)))) (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (.fork (leaf 15503909063) (leaf 14430036103)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 44535120453701))) (.fork (.fork (leaf 57729259987013) (leaf 48933703852103)) (.fork (leaf 57729796874311) (.fork (leaf 44535120453641) (leaf 57730333745223))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)) (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385)))) (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128106595147913)))))) (.fork (.fork (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 7181279307) (.fork (leaf 7181393995) (leaf 817072465783336024931681452042)))) (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 14698537163))))) (.fork (.fork (.fork (leaf 15772278987) (leaf 15772377291)) (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))) (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 51132727140427) (.fork (leaf 44535388921869) (leaf 59929625469003)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51132458688525) (leaf 59928551710733)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 114912724082885) (leaf 130306155323595)))) (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 121509793849485))))) (.fork (.fork (.fork (leaf 1695823) (leaf 44535523139655)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599)))) (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 1712209)))))) (.fork (.fork (.fork (.fork (leaf 62127843418185) (leaf 62128917192781)) (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192777)))) (.fork (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 132506252353681))))) (.fork (.fork (.fork (leaf 8855446076609906966728) (leaf 63227757764691)) (.fork (leaf 63228026200147) (.fork (leaf 63227623530515) (leaf 133605092925651)))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605092909203) (.fork (leaf 133605361344659) (leaf 1744981)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51132995625029) (leaf 51132995624981)) (.fork (leaf 51133264076869) (leaf 51132995510293))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)) (.fork (leaf 117112149942421) (.fork (leaf 119311307415701) (leaf 121510330671253)))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))))) (.fork (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (.fork (leaf 48934106488855) (leaf 52232641372183)))) (.fork (.fork (leaf 122610110881991) (leaf 135804250415303)) (.fork (leaf 119311441649815) (.fork (leaf 118211661586583) (leaf 135804116066455))))) (.fork (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526426882133) (.fork (leaf 66526963769431) (leaf 53332287348761)))) (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 66526426865689)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 123709622509781)))) (.fork (.fork (leaf 136903762043093) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 9150593986187843240136)))))) (.fork (.fork (.fork (.fork (leaf 8265118743802991411352) (leaf 9150562459341049888920)) (.fork (leaf 1794139) (.fork (leaf 52233044189259) (leaf 51133398212635)))) (.fork (.fork (leaf 52232909840411) (leaf 122610379350219)) (.fork (leaf 121510733373595) (.fork (leaf 138003407790235) (leaf 9224371956933029675162))))) (.fork (.fork (.fork (leaf 1810525) (leaf 53332555817045)) (.fork (leaf 68725987057755) (.fork (leaf 68725718605909) (leaf 68725718605853)))) (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 68725718491165)) (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726917660))) (.fork (.fork (leaf 105181121517887267174711324) (leaf 139103322218715)) (.fork (leaf 123709890977949) (.fork (leaf 139103053766869) (leaf 121510733455517))))) (.fork (.fork (.fork (leaf 139103053766813) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661)))))) (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 1826911)) (.fork (leaf 69825498701915) (.fork (leaf 53332690034719) (leaf 69825498701911)))) (.fork (.fork (leaf 69825498701855) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658223678075989245982) (leaf 123710025195679))))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (.fork (leaf 140202699612319) (leaf 140202699579551)))) (.fork (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051153)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332287299617) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (leaf 123710025212113) (leaf 123710025179345)) (.fork (leaf 123709890961617) (.fork (leaf 123709622460577) (leaf 9445746397716005191888))))) (.fork (.fork (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)))) (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (.fork (leaf 133606166798563) (leaf 133606435234019)))))) (.fork (.fork (.fork (.fork (leaf 133606032564387) (leaf 133606435250403)) (.fork (leaf 133606435217571) (.fork (leaf 8634112179769926238370) (leaf 1876069)))) (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497435301)) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (.fork (leaf 1892455) (leaf 57731273482311)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 61029808136231) (leaf 131407277777095))) (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143297191) (.fork (leaf 135805189808295) (leaf 9076870068535266394278))))) (.fork (.fork (.fork (leaf 1908841) (leaf 62129454243941)) (.fork (leaf 66527500755045) (.fork (leaf 66528037642343) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (leaf 66527500738633)) (.fork (leaf 66528037642313) (.fork (leaf 108807751456828358694338600) (leaf 136904835916005)))))) (.fork (.fork (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 132506789388457)))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 1925227) (.fork (leaf 59930564976683) (leaf 61030076604459)))) (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 138004616011979) (.fork (leaf 130307900137643) (leaf 131407411765419)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138004481532075) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (.fork (leaf 68727060930667) (leaf 62129722712109)))) (.fork (.fork (leaf 59930565189677) (leaf 68726792478765)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957))))) (.fork (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429645) (leaf 68726792429613)))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 139104396091627) (.fork (leaf 139104127639781) (leaf 139104127639725)))))) (.fork (.fork (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 139104127393965) (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (.fork (leaf 69826572574827) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 110621361574202983892762670)) (.fork (leaf 140203907735787) (.fork (leaf 140203907735727) (leaf 140203773485287)))) (.fork (.fork (leaf 131407411994799) (leaf 140203773485231)) (.fork (leaf 140203773452463) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946225) (leaf 62129856913489))) (.fork (.fork (leaf 62129856913457) (leaf 62129856716849)) (.fork (leaf 62129722695729) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 9445818464106941382832)))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267)))))) (.fork (.fork (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979)))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330451))))) (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (.fork (leaf 16577896691) (leaf 16846332147)))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (.fork (leaf 16846315731) (leaf 16846315699)))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (.fork (leaf 68727329415269) (leaf 68727329415253)))) (.fork (.fork (leaf 64329148571733) (leaf 139104933028083)) (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 136905641320629)))))) (.fork (.fork (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 139104664576181) (.fork (leaf 134706483732693) (leaf 134706483732661)))) (.fork (.fork (leaf 134706483601589) (leaf 2023543)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431))))) (.fork (.fork (.fork (leaf 66528440377399) (leaf 69826975260775)) (.fork (leaf 69826975260759) (.fork (leaf 69826975260727) (leaf 65428660215863)))) (.fork (.fork (leaf 65428660084791) (leaf 140204444672243)) (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 140204310421735)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204310421719) (leaf 9372063017957162926262)) (.fork (leaf 2039929) (leaf 66527500640313))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905775456473)) (.fork (leaf 136905775325369) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (.fork (leaf 2056315) (leaf 69827377979507)))))) (.fork (.fork (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 69827243696235) (leaf 69827243696219)))) (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (.fork (leaf 140204713140467) (leaf 139105067229419))))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 140204578857195)) (.fork (leaf 140204578857179) (.fork (leaf 2072701) (leaf 114852675792889672658419804)))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104127525053) (leaf 9445872513900345131228)) (.fork (leaf 9445872513900345131196) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)))) (.fork (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)) (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))))) (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 115457101795695841518534718) (leaf 9445881521099734106334)))) (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)))))) (.fork (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023808625)))) (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (.fork (leaf 70927023743041) (leaf 70927023611969))))) (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889590849) (.fork (leaf 70926889525345) (leaf 70926889525313)))) (.fork (.fork (leaf 70926889394241) (leaf 70926621089889)) (.fork (leaf 70926621089857) (.fork (leaf 70926620958785) (leaf 70926084087873)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (.fork (leaf 3293443) (leaf 3326211))))) (.fork (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (.fork (leaf 3457285) (leaf 3482023)))) (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (.fork (leaf 3293449) (leaf 3178765)))))) (.fork (.fork (.fork (.fork (leaf 3244301) (leaf 3244303)) (.fork (leaf 3293455) (.fork (leaf 3326223) (leaf 3375377)))) (.fork (.fork (leaf 3457297) (leaf 3490065)) (.fork (leaf 3522833) (.fork (leaf 3358995) (leaf 3490067))))) (.fork (.fork (.fork (leaf 3178773) (leaf 3277077)) (.fork (leaf 3326229) (.fork (leaf 3227927) (leaf 3277079)))) (.fork (.fork (leaf 3326231) (leaf 3375385)) (.fork (leaf 3408153) (.fork (leaf 3424537) (leaf 3490073)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522841) (leaf 3195163)) (.fork (leaf 3244315) (.fork (leaf 3277083) (leaf 3326235)))) (.fork (.fork (leaf 3391773) (leaf 3359007)) (.fork (leaf 3490079) (.fork (leaf 3359011) (leaf 3522851))))) (.fork (.fork (.fork (leaf 3195173) (leaf 3309861)) (.fork (leaf 3162407) (.fork (leaf 3211559) (leaf 3227943)))) (.fork (.fork (leaf 3260711) (leaf 3309863)) (.fork (leaf 3326247) (.fork (leaf 3195179) (leaf 3309867)))))) (.fork (.fork (.fork (.fork (leaf 3375405) (leaf 3391789)) (.fork (leaf 3457325) (.fork (leaf 3359023) (leaf 3457327)))) (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (.fork (leaf 3473719) (leaf 3506487))))) (.fork (.fork (.fork (leaf 3522871) (leaf 3359035)) (.fork (leaf 3391803) (.fork (leaf 3440955) (leaf 3506491)))) (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3375425) (.fork (leaf 3408193) (leaf 3440961)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3547567))) (.fork (.fork (leaf 3227973) (leaf 3162439)) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3293511))))) (.fork (.fork (.fork (leaf 3342663) (leaf 3424585)) (.fork (leaf 3457353) (.fork (leaf 3490121) (leaf 3162443)))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (.fork (leaf 3293515) (leaf 3342667)))))) (.fork (.fork (.fork (.fork (leaf 3457357) (leaf 3244369)) (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3490133)))) (.fork (.fork (leaf 3178845) (leaf 3244381)) (.fork (leaf 3211615) (.fork (leaf 3244383) (leaf 3277151))))) (.fork (.fork (.fork (leaf 3293535) (leaf 3318163)) (.fork (leaf 3342687) (.fork (leaf 3375457) (leaf 3408225)))) (.fork (.fork (leaf 3440993) (leaf 3473761)) (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3539297)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3178857) (.fork (leaf 3359083) (leaf 3211631)))) (.fork (.fork (leaf 3244399) (leaf 3260783)) (.fork (leaf 3285391) (.fork (leaf 3309935) (leaf 3342703))))) (.fork (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023)))) (.fork (.fork (leaf 3506545) (leaf 3539313)) (.fork (leaf 3424627) (.fork (leaf 3252619) (leaf 3375481)))))) (.fork (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553)))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869))))) (.fork (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3539325)))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (.fork (leaf 3441023) (leaf 3506559)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (leaf 1138695))) (.fork (.fork (leaf 1105931) (leaf 1138823)) (.fork (leaf 9663807495) (.fork (leaf 9664782352) (leaf 10200743943))))) (.fork (.fork (.fork (leaf 10201653272) (leaf 10603446279)) (.fork (leaf 10604306462) (.fork (leaf 11677319175) (leaf 11678048302)))) (.fork (.fork (leaf 12214255623) (leaf 12214919222)) (.fork (leaf 12482723847) (.fork (leaf 12483354682) (leaf 12885426183)))))) (.fork (.fork (.fork (.fork (leaf 12886007872) (leaf 1695751)) (.fork (leaf 1105999) (.fork (leaf 1695879) (leaf 14227767303)))) (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (.fork (leaf 15301640199) (leaf 15301927012))))) (.fork (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (.fork (leaf 16912539772) (leaf 17046683655)))) (.fork (.fork (leaf 17046757502) (leaf 9664815120)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 10604339230)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11678081070) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 12482723851) (leaf 12483387450)))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 1695755) (.fork (leaf 1138767) (leaf 1695883))))) (.fork (.fork (.fork (leaf 14228217940) (leaf 15033524320)) (.fork (leaf 15301640203) (.fork (leaf 15301959780) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270)))))) (.fork (.fork (.fork (.fork (leaf 83572547584016) (leaf 100065222246416)) (.fork (leaf 102264245534736) (.fork (leaf 105562780467216) (leaf 13892714512)))) (.fork (.fork (leaf 116557896908816) (leaf 123154966773776)) (.fork (leaf 125353990062096) (.fork (leaf 136349106503696) (leaf 138548129792016))))) (.fork (.fork (.fork (leaf 139647641436176) (leaf 86871619387416)) (.fork (leaf 95667712540696) (.fork (leaf 100065759117336) (leaf 102264782405656)))) (.fork (.fork (leaf 105563317338136) (leaf 10201194520)) (.fork (leaf 13892780056) (.fork (leaf 116558433779736) (leaf 123155503644696)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125354526933016) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096))) (.fork (.fork (leaf 100066161770526) (leaf 102265185058846)) (.fork (leaf 105563719991326) (.fork (leaf 10603847710) (leaf 13892829214))))) (.fork (.fork (.fork (leaf 116558836432926) (leaf 123155906297886)) (.fork (leaf 125354929586206) (.fork (leaf 136350046027806) (leaf 138549069316126)))) (.fork (.fork (leaf 139648580960286) (leaf 100067235512366)) (.fork (leaf 102266258800686) (.fork (leaf 105564793733166) (leaf 11677589550)))))) (.fork (.fork (.fork (.fork (leaf 13892960302) (leaf 123156980039726)) (.fork (leaf 125356003328046) (.fork (leaf 136351119769646) (leaf 138550143057966)))) (.fork (.fork (leaf 139649654702126) (leaf 102266795671606)) (.fork (leaf 105565330604086) (.fork (leaf 12214460470) (leaf 13893025846))))) (.fork (.fork (.fork (leaf 116560447045686) (leaf 123157516910646)) (.fork (leaf 125356540198966) (.fork (leaf 136351656640566) (leaf 138550679928886)))) (.fork (.fork (leaf 139650191573046) (leaf 105565599039546)) (.fork (leaf 12482895930) (.fork (leaf 13893058618) (leaf 116560715481146)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123157785346106) (leaf 125356808634426)) (.fork (leaf 136351925076026) (.fork (leaf 138550948364346) (leaf 139650460008506)))) (.fork (.fork (leaf 12885549120) (leaf 13893107776)) (.fork (leaf 116561118134336) (.fork (leaf 123158187999296) (leaf 125357211287616))))) (.fork (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 139650862661696) (.fork (leaf 14227767375) (leaf 14228774996)))) (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15301640271) (.fork (leaf 15302516836) (leaf 16643981391)))))) (.fork (.fork (.fork (.fork (leaf 16644694136) (leaf 16912449615)) (.fork (leaf 16913129596) (.fork (leaf 17046683727) (leaf 17047347326)))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (leaf 136354475212896)) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 136354743648356)))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 17, 33] (by decide)),⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 7, 11] (by decide)),⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 0 [7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 1, 13] (by decide)),⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 21, 37] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.sepC 7 (by decide)),(m.upC 7 0 [5, 15, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 13] (by decide)),⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)),⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 9 0 [11, 13, 1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 1] (by decide)),⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 25] (by decide)),⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [10, 15, 43] (by decide)),(m.upC 11 0 [9, 15, 27] (by decide))⟩,⟨(m.upC 11 0 [15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),⟨(m.upC 11 1 [10, 15, 3] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 1 [9, 3, 43] (by decide)),(m.upC 11 1 [9, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩,⟨⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩,⟨(m.upC 13 1 [12, 5, 29] (by decide)),⟨(m.upC 13 1 [12, 5, 45] (by decide)),(m.upC 13 1 [15, 9, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [15, 9, 29] (by decide)),(m.upC 13 1 [15, 5, 29] (by decide))⟩,⟨(m.upC 13 1 [15, 29, 45] (by decide)),⟨(m.upC 13 1 [9, 5, 29] (by decide)),(m.upC 13 1 [9, 5, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 1 [5, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 12, 10] (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 6, 30] (by decide)),⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.upC 14 1 [6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 31] (by decide)),⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 31] (by decide)),⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 1, 49] (by decide)),⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [16, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 23] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 3] (by decide)),⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 19 1 [18, 23, 51] (by decide)),(m.upC 19 1 [18, 27, 3] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 27] (by decide)),⟨(m.upC 19 1 [17, 23, 3] (by decide)),(m.upC 19 1 [17, 23, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [17, 27, 51] (by decide)),(m.upC 19 1 [17, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [23, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 16, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 0 [20, 23, 29] (by decide)),⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [20, 29, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),⟨(m.upC 22 0 [23, 20, 18] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [23, 18, 54] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [23, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 19] (by decide)),⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 16, 56] (by decide)),⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.sepC 25 (by decide)),(m.upC 25 1 [24, 27, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [24, 29, 17] (by decide)),(m.upC 25 1 [24, 29, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.upC 26 0 [27, 30, 18] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 31, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 31, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 11, 59] (by decide)),⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 13] (by decide)),⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),⟨(m.upC 29 1 [25, 21, 13] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [25, 13, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [31, 28, 26] (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 22] (by decide)),⟨(m.upC 30 0 [31, 26, 14] (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 22] (by decide)),⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 37, 49] (by decide)),⟨(m.upC 33 0 [35, 37, 1] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [35, 41, 1] (by decide)),(m.upC 33 0 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 0 [37, 49, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 42] (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 51] (by decide)),⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 52] (by decide)),⟨(m.upC 36 0 [44, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 0 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 0 [37, 35, 55] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 47, 7] (by decide)),⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 41 0 [40, 45, 33] (by decide)),(m.upC 41 0 [40, 45, 9] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [40, 33, 9] (by decide)),⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 13] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 47 0 [43, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩,⟨(m.upC 47 1 [45, 43, 39] (by decide)),⟨(m.upC 47 1 [43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 48, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),⟨(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 60, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 39, 23] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [58, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 61 1 [53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 31] (by decide)),⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.bitC 1 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 3 4 (by decide)),(m.bitC 5 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 5 2 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 6 4 (by decide)),⟨(m.bitC 6 5 (by decide)),(m.bitC 7 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 7 4 (by decide))⟩,⟨(m.bitC 7 5 (by decide)),⟨(m.bitC 8 0 (by decide)),(m.bitC 8 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 9 0 (by decide)),(m.bitC 9 3 (by decide))⟩,⟨(m.bitC 9 5 (by decide)),⟨(m.bitC 10 2 (by decide)),(m.bitC 10 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 10 5 (by decide)),(m.bitC 11 0 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 12 1 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 4 (by decide)),⟨(m.bitC 16 0 (by decide)),(m.bitC 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 17 1 (by decide)),(m.bitC 17 4 (by decide))⟩,⟨(m.bitC 18 0 (by decide)),⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 18 3 (by decide)),(m.bitC 18 4 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),⟨(m.bitC 20 1 (by decide)),(m.bitC 20 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),⟨(m.bitC 22 0 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),⟨(m.bitC 26 3 (by decide)),(m.bitC 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 26 5 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),⟨(m.bitC 28 2 (by decide)),(m.bitC 28 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 35 2 (by decide))⟩,⟨(m.bitC 35 3 (by decide)),⟨(m.bitC 35 4 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 37 3 (by decide)),(m.bitC 39 2 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 45 0 (by decide)),(m.bitC 45 2 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 46 4 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 51 0 (by decide)),⟨(m.bitC 52 0 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 54 2 (by decide)),(m.bitC 54 3 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 54 4 (by decide)),(m.bitC 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 4 (by decide)),(m.bitC 55 5 (by decide))⟩,⟨(m.bitC 56 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 2 (by decide)),(m.bitC 62 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩,⟨(m.pairC 2 0 28 0 (by decide)),⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩,⟨(m.pairC 4 1 26 0 (by decide)),⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩,⟨(m.pairC 4 0 38 1 (by decide)),⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩,⟨(m.pairC 7 0 28 0 (by decide)),⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩,⟨(m.pairC 14 0 31 0 (by decide)),⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 14 0 49 0 (by decide)),⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩,⟨(m.pairC 26 0 31 0 (by decide)),⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩,⟨(m.pairC 26 0 49 0 (by decide)),⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 31 0 (by decide))⟩,⟨(m.pairC 28 0 38 0 (by decide)),⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩,⟨(m.pairC 28 0 59 0 (by decide)),⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩,⟨(m.pairC 31 0 41 0 (by decide)),⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩,⟨(m.pairC 31 0 62 0 (by decide)),⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,46181904453646,81366276542479,151735020720144,46182978195473,81367350284306,151736094461971,81369497767956,151738241945621,151742536912918,327691245096983,433244361363480,327692318838809,362876690927642,362878838411291,433247582588956,433251877556253,59379265671200,59379802542113,332092513292322,340888606314531,340889143185445,464034445496358,464035519238183,85771840229416,94567933251625,94568470122538,376077273894955,376077810765868,393671070552109,23356280878,19596021807,23354118192,27649085489,55572729907,57720213556,62015180853,53959954486,57720410167,62015377464,62015639609,57718050874,62013018171,178140481753149,230917039886398,195734815412287,230919187501120,178140479787073,230921334984770,459649822396483,477242008440900,442056560644166,477244156055623,512428528144456,512430675628105,477242006474826,512426378563659,28725121100,28725579853,398961164933269543421546575,55572861008,58794086481,63089053778,55033827411,58794152020,63089119317,63089512534,63086891095,34536232497912903700569,178141555495002,204530908565595,178141553659996,239718501879901,204529832726622,239714204815455,459650896138336,521224621297761,486039175204962,521223547293795,450852653797476,521227842523237,486039173369958,21745864808,25503961194,29798928492,21206896750,56109797488,59867893874,64162861172,55570829430,208931102888055,195736424386680,208930563919993,490440443531386,543217001664635,477245765030012,472846644777085,543216462696574,208932176760959,204533591281792,208931637792897,490441517404290,486042931925123,552013629591684,34536448719079703908485,230925093933190,244119770468487,230925091967112,244119231500425,525629111111818,512434432610444,525628572143757,239722258862223,244120305373328,525630184984721,552018464051346,521231599505555,525629646016660,552017925083285,31947657366,33021399191,31410196632,31409672345,31408623770,33021464731,31947067548,31946543261,31945494686,33020809375,33020285088,33019236513,26577834146,26576785571,22281818276,3664450022650534889795930886309,66311590054,67385331879,65774129320,65773605033,65772556458,67385397419,66311000236,66310475949,66309427374,67384742063,67384217776,67383169201,60941766834,60940718259,56645750964,302267762492004626020765877,274910391472310,266113224183991,266113223659704,274909317206201,274909316681914,257312835670203,556419732115644,547622564827325,547622564303038,547622563254463,556418657849536,556418657325249,556418656276674,538822176313539,538822175264964,538817880297669,279308438048966,266113761120455,266113760596168,266113759547593,279307900653770,279307900129483,279307899080908,261711418069197,261707123101902,560817778692303,547623101763792,547623101239505,560817241297106,560817240772819,279309511921876,274910928015573,274910927491286,274910926442711,279308974526680,279308974002393,279308972953818,270508584964315,270504289997020,560818852565213,556420268658910,556420268134623,560818315170016,560818314645729,218839483159155665702949092,4107749085576597734,379611858025047785011482856,25962752060549764190518612958613738,25962752060549764190503218990452972,3723878398533908715133967536366,33946116849130403926257,2416744296976998144255940923635,374793864665728548109258999,2416744297419774144179768430840,295012731564574974149791994,2505885644570463920013420826876,162181069680248262223061613017412342018,25962752021863400147132925538177283,25962752021863252519119547878772996,305884946454854524398768390,25962752079892577304352679485509896,27451673835331179581707,275661800586142430563799308,309522645737434884140306701,295005647204103767823323408,218841991844292096164040981,30506011840789485172599468301488406,25962752021863695240977312612389143,311907879299243541086212377,23909610725211147211034,2416152860,4026765598,6174249247,10469216544,36780085538,38390698276,40538181926,44833149224,3490025770,4026896684,7248122158,11543089456,37853958450,38390829364,41612054838,45907022136,129757137703225,120959970414906,120959969890619,129756063437116,129756062912829,398071264547134,398071264022847,391704363136410020340699456,33650680691584670011713,31289353326164871090498,33650536567599693697347,394124871286943072905269572,33945864629959086248261,191337842970950,200133935993159,186939257491784,472847183614281,481643276636490,468448598135115,472846644646220,481642737668429,226526510551374,235322603573583,222127925072208,508035851194705,516831944216914,503637265715539,516832481087828,516831405248853,25962752060549764262585005237047639,25962752079897299832976133247766873,111413072218,110874169691,86178107740,26714110299565811962206,19797493853822893690613033678803295,220047817025446136090661216,37635807919851809476962,379619974628471217820340587,305892768649057683332469101,257527913381994995692802415,2079954478262363281442927645045,1328614574915491289172224089132743803474295,276870726549865660946780537,1393964741398493567731113718768611079426474,104431063474,116241502643,3109892780192054758674024436148,1852894182641677183752866335538623243876116200202351495356714637524135349178503641,6204251410924309123089245062370950821726740371253207929343]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1566762745454530441083532911093082614957288616826759385714921849148905255047482758424130821181790327488086761905910596475948611950272801795504070076634536579491942626717531470354280064000926373502338840500126619537978339003339606623531489244110779168402862599745381734101287981129248678601847243636006660942520661876010573056559821745343546301148155015317877360150959643931401275290986080541856943926298990595413758709118508962450642136106930924852533112591975382364603725086137874317114850620725774961831468203596049217817629364192941993053471509528762409716254615426611975107511452950023254199373502605918023669906527389120286288833743462111750648820112777697655860372939902268868356667981912916533713596381930164854306069581593193635866284393602659087657430350494949340769559698684417138806712696158053166063074476218503146954720345917016216740681349308860530329105293596440143332394337012275076646011127656413160728792289923331559078431261078136432034802994674668005191042412701835307168261944812602542352411797234731734146172815485181604641487608283010537051235748953102208601575919775636369450009063316202646295314335628816889443390693928743071988263980125175388348855925366452552357362209600658063515633458247656624113944797748723994014418813299968557518919464391989318524616919734464512543912183864514457430347809203173267974425605938260923124610116542240126720332544649541214594448447135499415608855297791110661492707274578485011648300609077830248819506951586089737113938512551481447572791238660636706614285208098195471800654943456456705989737016626997163497675218312176810292877769920993909067282758565452649694332423366006696644639620135140840825899585630099962699921187928513092288477044391417649293913996933550255623488460265008604375882004676696051513538263267920819268156209348664019369608140184518792432414581491220891557428833528612046209387811347266507830018315853051249763668694682751233635521040136895404397852588823104139561082222016839852335285996564479968762379777404584915773952209649762736748734071809968857083249691092919460625789114794772478516200407498914038935488174857171062014857932440329813485798145183133107167283089343751932267341053334993170531504324164277550150380425177631344080550094687711457651403935237762767816094191084884847242651792603106034233052997262741117977546617888655219885135753188209730546482443688545449335854012646315808755900736830972896772814987679135334704426301696425877486179541999171128991372884349526913801611563931601310608905326779779301078325924087022142338722576461486940812773696427292396602771545939137564591306174701454062773941050644428476669070168374750937240650932336149885063297470834560614378756996825484400205040000629347945026013090756810369218119433548037584602738038919747628701127902397950828809488482645098526262197554333357816361158053030829659056734694913030554913709695608962596777398089105442819861972564892025675974337702726770737719245512955680012297070051555187736871941306915113171626159630078399336464988300508322220967887116162892012195687051949804030091555359668393180967841878628591924927514552175392240007885017082068176829240798264188911210377887230071437067110168616588120221813623651810391867218651664115375717762871556854750285062070987112173579641841154285758421583573392619311554742209553325520668550492007299896068644861102125959681497544059472881054589885443256461634468599251012999063445984244951576596364519712569771403236495758584946475684677202151937480156258013410968022389458870050328134993200090824018040435335451336499772883089096905498622317994807808093917495596397644707267850097905413907199638106786159283487665336175265120419906264185272514390459026104966878982380860347901420349753480647741994631379995770408387760916569875450157316909257333045098592328136602270624213365414913659639711934702787105494562331379566085859199332990872076849980458782167479014667748900215636658898959957592960215514702517902625365326957343173107420567552667368223950936045132419000354723308908888273268216645120090770828689410)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [766340220626406719643221364504244403496759235672707609,111947911707,110876398109,20203726429766389912307142815322659,295012141304800008190693924,114094936613,4209126706414113260082641113638,29856974723800339790458176694391335,473913975381508598435877416,2476177510334555939557612818985,494455678061052546466845227,2525699944067294602927847412269,23041778044314926414897535674815024,3644784427818549221701916824113,2367220645020199975997378335285,295012731600610359648588343,2060145022143449308805405741624,2139382855178826834701491671610,2436553755900015486631912182331,102822875708,116243075648,3733781910583041524623104545346,301056917940763964056212036,2416744296976998214624686019142,36750364204313750999625,461828554846805749273662027,295010370147117758516138573,19797493857452180194914308276294223,19797493857452180284986300823704146,33650536567599694778963,3268312835528038054057002472021,2198811229291259196762999067223,102823137881,102284104283,116242747996,102286266973,113023685214,102284235359,110874038880,101210362465,301057360662582140735722084,30550979072081988686439,1709784646780773366659653855012440492937833,102284431978,3773395991840173693419877044843,696981374102783336584288512231770890441324,113021522544,2466273990020326973536880857714,3119763651097492908273139454580,696979375635865440794415236090395668845173,83086161844304760700203810415336297080,478750269027835068952154745,484784271504135513069195899,3723878398533872666537954611836,102285480578,3819501137640592004,3070237586602510439716137669253,101211738759,696981373615926277934134157719443315626632,37783490022612003590795,267200943162201960253231757,308308996272128136585089679,2198811231504886504404969624208,113022505617,102285087378,27747218134252147839636,2535609513438380717716632736405,37783417958417406104215,3783299521305122794240196154008,2466236504464184582819367490209,470287788290532664729211555,20771653705709708188292620749050535,3367337156862788469287586763432,1938474340153056681989179226570437772317353,8600633083084023788327799076557483,36750364151517326021292,470277161668759962972721837,67797605706495997883648211980384342705,3119739471842978618173023195828,664302963572076130396118206641637491348149,3070244840157428127491185906358,2535602259293131225968621687480,70456386216624323169345438786670367420,309522645683402684265075389,20771653687573164220604610439746239,81753850605307540441347916236635574977,85080896402656397139494066357909394117,302266581756288517379789513,170161387157184808187556202357419348689,102823269074,461828407236833154376340179,2070078766931388276847719748308,3763492480381354750471275680469,111948763862,301056475002715806500066008,309522645665357482517566169,2535609513290716715134036710109,37783526058004213338847,102286004961,3773395998924588214412358718178,111950074595,25151356591633120091278263918105319,3783299521305122734857978090216,2416724951802412891149093212905,2535602259293131203978389132010,3525797111177821447951515521771,4169529558678970041954773570285,114095002350,102820975344,3723878399419406515654096589553,2357267556681259363553881133810,1881880445346907620353327534835,46773449806549502104435078530350984275945695023865,309522645665377284733539066,1733320387077744279796490441468,297430878405763610013012733,3169281252668854067275066938110,1822452069906183584195434550017,1733320387077744297390018794242,37192671561568915329796,309522645611314291016176391,37193104116044647142156,555392668548685884668290331002590109766414,2476152119350389026202514789135,101212263184,25151356598886822673028004585444113,3070237586602492414317411734291,29856974740725743986936139547644692,696982703330798953933988280747377105998617,30830530399284500837764638853993243,25151356598886822673028006196384540,309521759861312195243840286,30551159007139205976864,86177977121,301058836456188620449813283,3773395991840173693417729037092,70456386216624323759461067773664432936,250275686881884169804550957,111946928942,2535602259293131199580342620975,115170382640,2050233037134693367833318298421,37783526090996810486582,461828554846790351815906104,3119763659362643182765442077498,479948568225676996370371388,4288379048182891887777912722237,3733781910583041524623105069886,101210690370,2198847505330871796140124148547,479958604479581744309408581,400169500385016218778800966,70457359891139638563532955323616924489,110873776970,86177715019,301055737186998254549373773,1227287242224105952754028488310643670155454342617273189,2535607091158820206273231885167,37783526090985533346672,309522350067030755425424243,115168023412,1143519817813162639794622500962392465819649270565016445,29856974723800339231959038557590399,4139826251733796487500073276288,308312981975986514648044417,16949922194029230934797035384572769425703179141,18466372867529313308421464227112858008109847430,3733781910583005487027845075847,696982703006230821012279327862065770959752,3733781919438559667073520112522,30506011840789780536677421982454667,25475914766627096899847914417197964,696982703574227489305465605738508566008717,461828407164757958756635538,2535607095586705433272448357267,4248764971648702732978275488660,3783299521304960605267365434262,114097165207,4209150892753042071183292896152,37635771961429442106266,4594210436187886492,253228318989209752806616308309103350691,2535602259293131190784249074596,691534197451419366315262964140858274223015,195868859424670205243167656,227305210955793596409877417,276871759909884336914338731,2535607091896960290760696959916,250275096676392127540925360,10884026937242761637922524110022767670521369523,3723878398533908688737902826421,268405146651490075718423478,116242879415,25475914766626949163759140548285368,250275687062285475521106876,30830530399284500837764638585557949,309522350535497500080346046,309522055369566930322854847,3763492480676610742045980365760,2050258427823658535146222457800,28558900509164714133691705498047436,3783299521305122776637540635599,3783299521305122741453168022480,3773347633478683026015574561747,115169989588,2050247543801734959974629413847,3733773447659456241663342318552,30506011840789780536692826153063385,249905248999747463862172501622948336603,30506011840789780536677421714019293,4169528341487910098427834045406,85080734083956028483959120700346536928,25962752021863695313052498836362209,2535607095586705459660727423970,3179172683282165060019737007075,250275982030031238493869034,253892933046530587658666959617190630379,102821303276,696979375635865440794415236090395400508398,250273177998804856796091377,37783472038993911976949,89162127092199143633015707725931961491289972872185,745371323877494943429695928806157143274876491233006591]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 229234566371797610844305157748007821131846743501757948177844414772435831226433415979699784015877402600378022528653620664606017437211584303201797109604054454504104555483756044935560236368661933723416175476693580160450740694098034591194322388547729732058232375679297103409706301169897034717471941114998363269893666422662289477057094541701275247972723248673836560519058904801805264876744734549586466130674506467366676111666763449959418245234253890436897163802017152027569414244623486088415213849911208180146793946839472463513081551811040000724395321248632700403088209307555655729007703772995213148916338630286504776237398344630319528849727975470490646930953507482330386683683531313746966187960757193749869462212930470146998341505408189014341892887829662118363017537655598536603360640740112471080086210821768872414363794592776322081721360503672063516773727582959523800380384554419750900528626680025232144394894982806118850808329029754718702471533403555465856412273426905515594520931238214864633853514029035781550135896297843292234021750164619271172743551082776615387093442657653197870739202480814631961009952158036555175439808099484236974464820093729813045993800385893290472297875223793926814081775310724724554388747510132787466417198634451231390193585864478935025357965793200488047836186668839520387949136683704966299039017598154590255512594872586144764585114517758058177379281150163926489752371276648065428900912900425345516356783086643671483739302118219622762251844550403805617687027002973726155154714183616384047701485967905239998980149209028263774274045798317842048615143418519425582883799444611440308753162081775042839881789344681656809258641635814088259665982824374733198697880753794774456218416627805511480225639226425941186174708650283311431181972160481747496386600777127954974208751292477154923035085963601405112699263895279042461734268256611429106465599750710727362686843704977647904073194871020819572049154729069217853834043485500661238875720119217508324005334097497538508198375962656460039416127361554008543833659033283815817575364412242845738782794903809068540687463680107670565248496610852299717664413354726250522096464378075545247870555547273910904242121915686292917256929515145952270569048844135279506446018515278210300680669792956224220495690244337023252336372233136301376806580303716275509435214071511629538249194790799009893497171168997197122257808021604028385890350662685433114710794799567487358490502367768473827178937043515290005234635572501404401405524947050342117083389986526112383227364381569902783967253295020283851288204105546323170245562565372730438082119682517317765659616374281373731700267228082856332977912774289005698701082873539597075784050195826032971574127422493090312859320502893272140220123273212537218987165225208078745151257680569637479656986116147350039788309832946598093088019961880571472261141821887104380827503891930222737713062305004300884364038473927513062505493595722576612839205700612024982270276014356866165730585632283442050595712484641811883161473822805003716503784051157474747695262891665524800979435463526677133861446852968333166270283621281519719653828187938769757632783505514845325443660418450960848339458008700420610334421569557799459759473121940102754695612258478805842486948365820241116556595267137122237613578678804424357436415192353376780661070914155385383438068685423091609604765678681725372614732326761571821198341690924022773368993439672089512487840778123340855044242886627582153898145286208775665941789686958883913363569999406379728150081205078396789656810084407040191217748505506922868520972480718619089572499686713235961082380646529335655765541405645025759414030026505470935540595729535942155010246685966682460181158184617)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [50624654476046321656679043497261967051511070418865654186021922,414717169467771467377425373329786632534629309219386454711914206275,3783299521305122770042350048324,2080014525801965732134944946546010033034309,250273620792746638210929748,2466271570988042082564615312469,31289353326164871648342,2337511298759113074572677256341,1747775317240073441326516306448485392192680,2292419178002394448254877134422637060822275,213351479155282403686396023352931915013,2050260843756782328719508673832,22717170344465971189690463112795505,2139417919635784194912359683457,3763492480381300654491941311875,766339854269650262642244962139282990109508812353738166,26043881727986117841469447912265147,138853896477838376665901461803823405151853848958399,2050260844347294320652125509057,212693275062439150653277927527219729862,3451287882127957115936316477068395812946369714093960298965835466577372,30551087140883816682975,30506011840789780536712618435155424,421299790298822890128944882454638160760054896739985388057352639969,37192365281608807650786,116929364540458147742265985383854338913442236634597,187012965476367616324233008937074151121262934854796382149521318400924725592647388160759295]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 388368341258995272744075808059343399320957147153427055192427029218593012486765036361549554984647884413261501735143675998360929284955463411721296714305187906012271278366923439563284341807568452552385244666774771452813390654590270241187293598943798997478844639274174907959411933037847389125809001367171854741580907345214344907087934877238445275137942697262883945229388574000084982854356197198023194458475817546862609164060508990221654429210038823261738887461928852622801525318148286039899481024887740143200513501434356370046763079079629724136762049388512044219536981779624896344391464613079857177369019649834628326833700874670460439250904018540020527185496153096428223455068534124775024261257967967616917537543199313128830192492157804594838276578243895294598760393349967879360039972768950867887880731759359572962473315441769203531570285214132821354515921961866599583713194691019216801372794768053867137398553049982571759317091526087174874995623211818366221845107193763431733997572223686493493266391757185454611103587480929798402798299222815232414330563807439917783276567091007204392818249839219587670711538556941034303590122941838987309745360663521949372535890479510770389985386024019468118125145248604991101901825968693583097561380015621389844365455858847596028190152983166577699672234976685482515360171967225980802195020286318601332216837636588782162596860837943292477736442837935695914880736798255282676534893353938720834428230597869135541002647129115623622759624449569391450058114961763669728901895467976758517096068464475863450241001218777113644661613316110171684167415007849985069348829312788151764329392735374298337952511041986063629138508997380931286855006606176444251120235793875321130846162575827926362067626095019430974111061821395607349527639868458435258614294561822585016848371195108472384026102835522692433763412574744259035027370428680531367052472165169773661144659785124629378806970306377432817161601066152815806232318743531890054629224561440451135793558579349445674177583111173130539040553033379074923468484856882584351984310123557336296404017927384977032308616975401747853300610889750436673529631584206531084459160427262532375674188834376771862484501087895939381295917540959092149017364765665913607875293112401219513983193146546935798396220789902171213232747458243882210369687664331294468843930025977053982514218504061393929293657961050988903776698322528675714983661425638849654458449415533133761091121847843337151043634717649133487734846713371641608599076801340643126887420658195577380042248219862962905937724957700188759247460875467932364880391253286735761685136708223554120792919899072373475298333965381051484871945980401533408022226942561263817181741921194736156344747441694985925066680371901226744077565173760993822358732550171470622751531604366790534590703977945719181932502338981323450086965845970931211413066877141663974307019603054032)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [111947454064,86177650289,3179160593728676871368181159538,11419353697741780568940199080188657124706260879,3763492480381408776077034002320,374776154674522877107836818,3109852885197285618142229108627,127895220370994013727906730510039206600894300592022,257527470516024240295745431,93545338343163036761656464045832191398759407982488,37783489961011701356442,6277721388705179737615076130619111522760072953729400608703,3723878398533818651929728489410,528258389993723412364155650301912113957241926405790654232010332111,11419108684467900707413856809547129708631988179,6277721388705179737615076374057555250402875667353752213463,9367379085261206943212810150835973827784131567703012317147,114094020572,113020540893,110873253854,3451263199559597297845684152574224896040156684014792804792766582659062,766338758143422261141661791446518623070951027489413119]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1388493137189239676313887434102770835632999521361244766788782416120474281843123787332042261421590655775341843136958626364829544326826934706388338280163157906356258185411577058726886702957553581534802007489624680949531445052764158102160050818061537275475420466928519268497971995882297930347700757766717895766899216437497161733489322259390593740172261812200831657280767785967658150341457244678101075035352011802832005002195668800739685601954752050167229457204548082527150896141139554258870311299978720121922973691656142426541180271533426452769813651401433601080589085724451676088974782254740087674250867277334243107174591084808567549331242833936271524109155242211017818262889538798223366454205826978127884615802456789645899045291029371870553933586124616394482177617550453432104054500993327633268365147109044617289848440550877115700747164345344378443814981992294642277914995787495267821527376196885893517967135336764369758044303710337003226928144407023526145568038070298092457323725191569189630062582244406194913109202609439712068993338485478394981464289745090669049060693514795307537860248357048296057943861084026733228792497667958442934092383746171344325291975715510962363281762763353800178813147278132822091181977535355395119239937087987910614558577457001254106766769977774780352834819617633855079199301067595690954090387483931014599545662192800829457248768345502217820919652917036827320227643498789863116052950983517262961724535515131020146861284112811299330693957563052229250849643608089102499330572709512178325995305919604108996063676924316671173143955950984156426376005416299140224333076768600445803323286267471192270673419011372616289814411533350061368063225729918746221901778182009145160244084034921698068655367119680267558533015140258756832284677197809329456859790664088200805113987198496781847008755102617431526043561817260885214092624291494420456064615690843277679508637128867449617894753292669585234971805773787851012355844917657151652746843481926303292699968438322812982588300731636089914510828373546559925491947982138665652899193811784214897891622164035316140088194323611651684741821904385869938651141892604227576873855582981110761706384053839836625370498843793279965367219544830516866145285371513486364063637868628446012893548962235126916246357404803896980972315276172793490875411026332191093564118449088595671326991949532118537788522798844488232520216134817740856305726993896017461529739564140967687154357072940735771212870524639377030574028801245890780222021718532664228835998433820506835935373112126856114381058637825316315785586391408950186520225234960081717159926786917370872228284884408067165291428879043319614134770247659131957039646999204338113319291335368998949725824946135107463651943470115818741062816595959066282856258147529384344726785057667201681561728156779534393947457914761955546293337960054011427674538324)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [766323411707186152633619018443204422986271892002215953,93545338343161042595134314983809906429130788214804,3793203032468739777818263033883,3179184781248251330974113830941,93545338343161042595134319821284756865867501180965,109799774344,2080014525801965717620751525415156205394131,93545338343162372147658571587305227415316392745219,461828554846790343225612553,3793203032468739777816115026186,766334373638510268432907180388393696763048172167895382,30506011840789780320504639868672391,2416716485041508486718147041718,4169536812676645655884194388408,766323411707202486187231223490661362467230999203027386,29856974723799011120428926998321596,3070233959825105641224507955684,139579116047406914187358916927346906491881717668326,3451289533458032664472861540078240493109256334615836434497356753705471]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2662360139764520263103668132481842895914014415450517571974336624183993242755103467992452954417181955171028186952528260015178194339431318573271659393092978323459626487186821834392883074451943463254527488778465172995456910824525957489861985715553420368973628433583886562991926637085738146094967565689353433997160495244149283604257758617568525561653258134539369297583461372565374503180820260701400620332842386688480985007476932708888119850040217421927928539018812017989613772679328004907365187170355563358559066726637885111376694742108985625803020234248879822879128916349515217243542294896635551012579405010655648431230832890802679431854054637591736576425969261245163484809129319050930751890035310012526120858883861466944978656955257958234433616510672562512757810180471485551023670762114934960964187323809496842995663230311229028940028634609225827477654541180125241340628859151744493464763472650743159912812408355949604230264627154678767155512071674494268118321008333797046685519554595103228067523330642582258812677179846471729003950756889410072041168878014296127736860104489264242308386332255791392087236982454236916655552131330024704626018234352403563764580615214162548536733174214868484869767225504343551762592301352058176489826821751218694140600639050456735408232778565021187962971347029030363080701592908391598662635925054631559000119464685313793212606450041494416583955385478969283133632687914211016471199682193654752415916562922455008757652836600191685869794747651242580746974047733053787893260735141727944622775975153770157568927395700257251756662424428147915387807365755939171642257251303025324779557839104931985552130857030327518800133920939357097795243360508447583224239821379432370656916867453861470541915144487073086336033944383112791552338902072604066335891695782442744916156346766791547850571565563318257603026120807011384134982983384856409571003963730330443137387489628372504735827297366705711674444253950150318536532772711276829801290186618645035730014256620343103933275320643421318932619520825478271822955612428018660830334104767815909657445753352109160093375604134200119823965711628366336910278910622429994869644472687431720405598200192965114905135865236596981345110408731070374460735374515070022658914102836418877072893238575287155435222311359029655201592503303464694433029753438002491013937574596096893130278053746926155500859973703674035453354256529435164174086119172979746501296365829437186138509915913803185621311767622092594736959637450393691486136181764394013267635910182463410899763536409140050844441438696576941097777928690175055880834337353837357981852672759353686457250841616120482615578451062898878687622038193332880984438754230210174132766151909142939772625543237812552916532816149163566804674274686461217153643264847972508547453875705766936377759306713259775984490388753895395228833977520564123881023282308867572770)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [25151356598887265412911167240444427,253892933046519699504816912899402799630,4080405121582948001594859330100,116241767043,30506011840787714231125196656089811,295005647150034184015813334,3179184781248341394178352880348,11419108684467900707413856809547094506006125313,3080149569840360739476367481602,25962752021863695313052503131986691,3070273863969513885511768939268,105504742149,309522350535497500080347910,34831632655246777522952,3773395996563080669823899802378,696981373615926283982748220930853237168907,111949290252,156867484428278604078075700368811662096,374784861591768861665696530,454574557099129818909022997,696981374102783355927101626065837685218078,83086648750900355681845256572353125152,374784271350003903954098978,301057360662648111433390886,489630011036498777707060011,3466348180898822679940456749869,3723878399124258614864468777776,3783299521305122770042350181169,32470161148251430591283,99063208756,696973397761173752458366480077895551163190,84415795448678549124518348053125012279,454574999821002989960436537,29856974723800339718409370964761402,379620269776376397172644667,37192743583977506773821,3783299521304906568672933288766,26043881735241000870702729293339461,696981374102783361978372380764608531012423,3763492480381354750475570649929,4169536812676645614097652259658,23909826915584906828620,28337117550869238258510,4576057476125530960,37487134778853996600146,295011108088938300936133459,29856974733472189105270564448541524,127895220419994674564521869248765150071068923042645,33649779844097590303575,36601258895891119217497,26861378024972473801563,3179176310059605878508534668124,23909718829193849740131,37487062721259958672229,383168100815253521239532163320635263188547134939372390,34684040540910610684776,33059484033738884520810,288967363785980987213880172,3773371812585659403318149389170,3654553752791684163433583876981,3793203041324257920268679125878,4540129834176256888,23909772878986988362617,32321614270791040506747,37191986873674107362173,85080734133492973311210014730942716798,232139437269527187454073727,3763492480381300700669818608512,256314707179050564649098113,25962752021863695313034906650057602,696982703574187872805471228394173193689987,25962752079892577412450068075027332,37191554706249825000326,34240472037204135484296,102822353802,3793203037191682791817545259915,270826244341085788651363212,307094019379952799304162190,3773395996563116707419159272335,3763492480676610709047746141072,301058836672403184003357585,2971226568764546171632350272402,37486702611429177891732,470287197922664710911761302,3763492480381246595901639007127,459410703171527897864084377,276872350151616307126082461,10385851581424081578169382155885474,25962752021863695313052498836495267,85080896402675740690495679971961871269,680637185043761743939122031412482794527654,304684728561435151883967399,33060384698677232180137,30507259758095331026126583596063658,2416724952245188739340851321772,28337549854633500842926,26043881718313825678707287722990512,374785156793719442012576690,51428123567027524795227156217599377699478956694879572036164531,6277802213400281111149359699957878564542355322127858801588,51428246196610387731380198725653575823534677494651820826696629,51427902914614251363362716395449161472373385518004184538160054,6277847121326288381174464829147522360203517800395004189623,6277865080258407903309523716026746777889263332494092278712,6277790239317188053100162612182911834289322036586448427961,51427902869707785519728870412375182964979496615886495537175482,51427510547859457323582779870259111120255114864325483732147131,51428123576011376341165674956906496751247860392548154073160636,51428246148714055359060889651370715709967041750237498674781117,421299188236560575002586891823012435382545803787259068944995326910,421299188604413393664414912046888875908702472220700380030825667519,6277823170968831041868451623710289222227167342922623622082,51428123567027525731891124321647199801469432125426413719526340,3763492480381408751883483225030,85080409446555291025279223808734010311,33945288098829181197256,27451890065298370403273,34535655962384952007626,31584104809011551476683,31584104822205691009996,309522645737445879256587213,232141652103999660541090766,31436639013189729229775,51428221709596941128804232954994988919895154232748735770926032,285340291935891636538874834,340930363831959589640281043,340930363327552033328274388,442485446296811935570009045,360275538129070279925767126,336094069753274360757033943,319167042423477278177631192,324003335781555780356021209,355439244338615427194231770,423142632894712303955418075,423138205676134613663030236,421299188677964195775412904186522025916978987162597950492821953502,285340291935918021595536351,308308554216915279507528672,305885389230775280165755873,406213243949297436000263138,3723878398533872686328894495715,3723878398533908730530352503780,3109856503562975099229216087013,9979718091468205620281728056237030,30911660032861337989466484223646695,35049271596843900279592537636477928,236630168396478300677392952305434893289,67796956609947007405797159546214554602,493256788495342665231178731,493257378863210619048631276,4090253029095270880087980481518,4090272371908672979719595072496,4090301394983969988251246468082,4209078345839049337029869607924,4209121874843481996410426235894,4209126711137056274081923865592,115167763449,115168222202,4248709354123799555275068382204,4248735956100614165207198211070,113023032319]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 4578285740718693607651335717199846736220000782032019718910082037923232374908544831809233972924668642025031036903854208887797224393704718779154368647843695472211476286337220451415632754519345184514204856395954886534717140093758364456285270723908163104170607378581204384264718538630274225382951833418194456245030742172042183422429357324737340848126512733493247115134411115558704761105680060716831294174407580328539958759397183916343534889927745839265185630317107345731336215276895669532190580914003878667532552051546599499495529553383910284642795187216789422861965681918396277309664812397453316588748363019942243172179759505602901659173396530484774051700217501381363468741648497237134863682206457736787071724919451025691200879469641665997984823396499181387535373243983855367511182981233009060122464817348107774615233703319494949127043673862516076953191769805118676082467176431406235683139379096839837942267254080737293691410677054030595572472018074654414459297699758533245192142944475393459112993747705107341692816353638846207796527115731205994299130423154364217133074458441107681010741812167861048509360692352920573423762700238294691683420368807056340349031144777629694423768744651349418110912181671935971657662263482280510805214000137073911004642664240299101930452152751218604499383068441904515184243132049356378408531636997359876680158951668821179055733333849816829449608017551381639740783358243565499430492846619213136808787725583321853640354935700827494686097465864768738453935697580951603579792954578652381842622384514576416923558314100903947405080494309726026236340807284028161681073420203472936383118054693634988149845719761436710554209368585238453760686293527813334219043492684206794682001883656026170175212978303472201672345240082665989195340428551992852350074346948225463483223888623896741674428812124049206186866547538965484578809988681056068592608780872319326281017950279087631754090723887926138511901050182471486306321063328684579887309453586074746406682503475134427769908700995869986083942848308062213965249986859417841464500077384778563570909792557107421158392913038129217878049893568726674382586569277995442390564928119061260833571520243182050617828473353859250198156681051958228215547339528172053933514379950871268355879769645459183681997482144927710575438319668818796034903797745579659173399675446601497491438910418229903611799996887790679679951718530054176171652486897631928169516027268888542110329543703079050541520182786319270833143590764885717831989642762934665749663797392922443266707807426866503066155688402628300663359714275623598912076777269275387428127157435429902485777865396119794188855921464493750649090288479130983723369120745709103709235255719632382510095570578491559159636235404143785735261299683234412326479139183629362142538978684039006569224063455678563907359167208265422742054477255482213042956216220156104768922314088710905618903616709496407046909723027693574342048882127715715059944919220447909160082598069343438241713344239304937001294256924685265761268035304225309449096049275835238095624078311371337027566259696853148479908995469958378623966580530186456836103701901263349031475953688240439680579003543244603796703780664638708426747032531350158458451337727799825018242924954382862052338284517420515913696974821171076773918707682111840117590459692002296969796090402175605503386481362371547339739663864133419778723954686310648346902494067711991994332464598642313341776607829412987560807273177524535547882758375001316794087284787966276989845808178217005133883112)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [4288342778194333823703454948353,105504414722,105504939011,475112864947218479671548933,475123491568991181428038663,106578025480,106578549769,106579532810,107652291595,107654650892,484794898125908214825688078,108725050383,108725246992,108727868433,489619974782594029768023059,489630601404366731524512789,109799382038,109798988824,109799185433,6277802213400281111149359699957878564542661566902519995418,6277802213400281111149359699957878564542517451714444139547,6277802213400281111149359699957878564542265250135311391772,6277802213400281111149359699957878565428141311237597436957,6277802213400281111149359699957878564542409365323387247646,6277802213400281111149359699957878564542445394120406211615,6277802213400281111149359699957880984165224256034005326880,6277802213400281111149359699957878564541904812630197115937,6277802213400281111149359699957878564542301278932330355746,6277802213400281111149359699957878564541904887398331063331,51427755762111772186053659117576725026024718164279840833018917,51427755732178026401060770998387954124746167497161674081967142,51428246178643781390010468847512292349381162140546806599392295,6277802213400281111149359699957878564541904841218842696745,51428099059071858264680066446197685919699534633504685916691498,6277802213400281111149359699957878564541904854412982230059,51427755732175102862535554662054941200733040834207674715085868,30255578934535570725933,34682797512225863113774,4863988760683453489,766317930808404548934364721409012143106058218357660724,766317930808404548933958964277004808303116787240934455,766317930808404548934364721407801298825059923389586490,32470161148247404026940,423138205676125801732086845,3723869934872273547237672066113,1198451700629332496592531135557,2505892906980683546669371759686,4169536812676645655879899421767,2416677798529620899475105160265,295012731564541987458784330,279819694398664145425769331780353825870,37487134778853997386832,37487135036140255419475,494465713594297782285442132,424348016056649290152483925,51426725799382630931417627015759802843341007867564624620821593,2198793095403964970727503338586,1901671767873296916964481670235,1901695948751124676768366894172,1733320387077744306186111589470,6277790239317188053100162612182911835765475893648930643042,3723878398533530386369204690019,3070237586602510439716138196068,26861197825993812515942,28337477852030614412393,488421084496224636411911274,285340291701704452694219884,51427216215916101681651369670769965242509502394048122329504878,16876549545730557081346493460520047,302264220284781501363100784,2476148492572930182314990345331,2416735833167861145145346497652,2525695107773648276458404781173,2416739461273719756116578147446,4576066273292426363,34240472021809630518398,37488252071820866034816,26043881732822558899625518589287553,25962752079892577412450068075027586,20447046011897116604632826269277316,220051213280179667255106693,1742414542274605278140960888175974121741449,30831778316589461103425851427265676,28272707685935706666028534450543635003216272717641876606813761803758607501,249912064592538741428264112508698926222,252568897961699838828270216024181185681,85080734133505068915752721102109678740,249913038346299138246847887147439758487,167502525477800362327216208234809531546,28337549850234917919901,3451258266059571739238615178195085205396614966485945838752584755846303,295011698492852656843922593,34683139858365310704804,302267467019816075650636966,99064257707,696973397598874853089400212283006481112237,3773396000105323967916475686063,3070244848421623515705372253361,696978715322273227600782983254887592303798,27156778182317086842040,287752387290192760381086905,63810651965122397204138449283530169533,222467293797830252358311102,85080409258360599022162506002838887615,2129510768264001333967905725632,383169562539996314090547665756871221550233069853809882,10385831803404903968651367227890918,13827670812407430321789372811158974516642258151,3723878398533314149815147076841,2238410805652363463629657447658,2238410805652345438235759320299,295012731564508993519983852,2456291877425353621063954341101,51428123567030448913571747715728592303420610872652617632455919,220045750990096677353299184,411048357058066173695499506,270827721143586542874303733,28337333651061303844086,231611678321573300906772521306550365970105412650468831012397370234141830028538,10385851577797451747321284132248827,2149320229548165772428076784893,696981374102783355927101626065837685742846,3486308759976618446889656786175,16950613574683404086865992612748328347095571712,101209120001,85080896402689045958799755536240188677,2387020430027524740010880539910,2416745504574418062178744147207,3763492480381300674281539542284,29856974723800044570495395517996301,680636517184281176642360187802761217318159,51427510547860553449810778047447763883879652076590225681554704,3921925832277013384419533462803,6277811198713105646877250857399042318671936455866997546261,37783490024808610929943,309522350535433726526889240,305890702469599640033041689,3109858921414632362678089489691,51428270749461922256094242192917032629509074550484205781130524,3733781917667456045622029196576,696981374021624002115848816784934402694434,6277799224264503375024136856334305165929890280467906960676,4107742508908420389,295011108088942715088805161,85080896432399607344587011642351164716,275661947511497510402858285,45677323562231731524274072920384882694458347560238,421296977789440520777442850640609053787121962092278703161615850801,37045314008291889782067,295012731672674566862413108,232139436386810664299371829,2337507670653596706381431479607,295010370201160965587344696,3109912123743038355689201802553,3451231934370406428333761854787956402120558326054598189811433041304911,36455018197933184130385,27451889966313866501459,34831632655242214120789,275662537915365662125956439,2971226568764546171632350469466,3451274723917556313824918226313878152333314463097842408798031954845019,297428959638095568348847458,696982703574217583366856150860193460919651,2357267556533577324573147831652,23041728512206245164304390127394152,309522645467170511610944873,158197361104602996403881832455363665263,696981374102832883206426034821534257519984,696981374102832883207163850541287111138674,5397134272916944778554550091983957481145277811,309522645683378491520425332,3109856503562993133419739553141,193451598171349688572157303,3783299521305176813237878627704,27156489905753658498427,272040040677724198036315516,25714074064434744971474952225306577451899612429104711260413314,168822178809387606603971444087015480708,2357324384901662488107598421381,287750321236831137860656518,3733781917667420008022474759560,3763492480381156550297638575497,67797605706495997293460516603259198859,236611995357473429666226883102915042700,2535573241531253194588764151181,3783299521305176784648696470926,33101942368427631102561061720890767,206045917742718942024021449646495735184,276876482852898333780483473,461828554846816746537983379,29856974740725743986936139279146388,123626479682905264308842688850356739478,3109856503120091105275994414487,301058541308287839143501209,25962752021863400093087530717978010,305895130084535885419650463,421299188604440320004938067436780712855129887441611352714956250530,421299188604416386819768165736065357055239875168324635380673682854,51428123608934622744053467823481080872867607113688930176998823,168167626213903181131345639724951936426,388084079850297963568537003,696981372966780223431342817348940668378543,80427868191265314913304215336900894132,85080734083981415483268999769270230454,309521760167550372834745784,51428221658716224063430146864699727255701690126361167956024762,257529537037775644066323900,3451282953649882691792182511095988436311822533360165564471445428641218,555407955725550533873889756378362844356036,85080571794990405781694210867874373065,3070244848864273304883368336842,10323273131373531958878941419881065943535282471914682129873,51427657673417324798745769397697391318472398476909678981029330,51428123599958080668832519271673872735304157669610608789822932,51428123576006990854988223747042817311687799567645621580209621,3783433726238289540885537299927,23909772878988867476952,162184639830034395465161396604795723227,696982703330798934589699265315005591985628,374785156793719442013101534,257528946742000473762340320,51428123576006991791652191851090639413678274998192463263571425,3451282953449383286085315201430667576057699258654633171723002488036834,309521760167585557207358947,51428123617914088803814535352924520485076449986454979721043430,30506011840789780536712614946053607,30506011840789780536712617361972712,85080895838114635599865756829499792874,25962752096817538851015077942566380,374183153098463745821511475211967241250153042697919984,301058836456188616423284209,577178715886279451109385750502753301634547,3763491271455481086042254515702,3109856504005751019983640272375,2268124992486596985901725490686,220048408780574506668891647]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 773083207485911890356303268108041085930795872396459712403133391129389822359291921460957085855391328214804817361529806643958595327742940329913810436229772763516048541340835208088150302376494186627778771026378449450359859639572258184401912432033060524331054847039579101326616207055823780065770956646447963355067266353501006909019672068404190537979159997083245531718008863908310842026179749704935759458437685151530439474619660035850138193030553225462825990668913341172515627297995122928330706292380860404812753156062098206815726544557360777047072454163402042593595664162285167714007469147927132244730415714965625203336348932063441748945080789639108721221191483803036571875790472830863139082170470276940792216177041284907791611311993493323574387925139050009892734635363273352985079593843660062986831086113750988847071269905083881946223859276709896056128197135594372695462261888767775312397910180377315869111054206721289843219434500955850304621851775258491263249552287722188478186086937135730150048808020048896105513411516448167151445084348382342766786010211212392810834486029422273443032750914158600448039318768621618817792748215348432903391788442466458012982853530693894321484911340346567661519584527990667715997341285459617743849492926879208381949849077230214308381287785586017995838941158186891064637869671115319414337248867916236395004412190299255857799912500681736242988780190620359551789096302133430191698960771942971009030727489001263459814886256268985843501597403726914684934555375290955907722247747822365251742582610515888803103391430714309849309810957435775343546828615676616453782983190298096552730333970915736348909454893580623660845415359509264468422929239698772800327202178591993847838307021437623631072939907402443918774532207782139715291360336869224517009928973319583203062915370771357961740419680618911702352985812295051752373549977060457921573518985473119601333893346251241079717070549419296384186323621678075967823135781060746015958248854736538485880925952386191926874917182967627160636344608134580821646483611003731896622094720326003611124325182520115877453693266274194349706242593440918401716883242933635179531479316881587507052491280208986577944647704854741928495537720047076734026891074399922366216694247421318790860893139927505095823091453360883448693085623081089483695867143489306927700820693830678638457887058178494557370117623361772831929292596618439979569221378963513744413795014966688448467614480683060346078815344936288445609320761509718846323862565151596319991131632166771467746528578890340102592652474479292384013959059528617928346279206617768462328220340394070131630085827043853737161030929121121690471520564450585233273028214794068051252589456751092246823000562151503925770099113910764672429695686281492547149638734042638713949494817021403130888547706995081538958864329614053226763710272102294606143512710881991176656284521662084609770193898850212916608812444234284026755724526186871266241471284186314835598789701341178567814752738366296264501941802058695596003884211462330730613523342381560457574946643158349364459267735251532966092303781570539408896500546152366817069631902074310102371306517604201308311870538529741665195650044745609945068878909386437666658416728612382413997881778305115408517368477470652310508704398027665941076159689501853765011080903190556643093534127322910644238424042634428958252381096828266504249371252857391683148104161142393256234138935381401634406116082373663593522303097882580712465363192911011008850492132734057961449784997947684529533363065358850218671058114258916448750205159613431768126529206542506861435043857759239493811767292361445076576031627087717335567099462887496915970174123839337188715163005217129974971660157753210580548360484592318630942946467044692655460832673078773681890716639893520495522555617444527899066699823516276834474668969129541938)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [229723357652873638582656550,28558900518836120726619945607929393,25962752060549764298615998326021683,3070233959825051595825124318772,305894981537693609132596789,305895129976429699126926902,766317930808404548934121332492559101949335854738841162,51426725799382630931390399773702474519945016251408114362097228,3763492480381156539303864475213,305885979526585640750292558,2535609513438380704522493206095,2416735833167915194939288624720,222468326869545973668159057,2535602259293131225964594634324,301058097577522590191427157,28558890586300848794977315641630296,2535592584787124941598610726490,3451258265255857517822581319779026498954118337276797963078677115969116,3451215476914279018339944665818261748559450772242306619661136250019421,51428123614927875583338166635995597170546953593347847149067872,309521759627092029271744097,51428123608922565087925655126987708463656299406363465675447909,6277847120229805308583345388874336673865963846210526912102,2466271568626570575564973416039,302264220284781517201022568,51428270743479264768429636566753643212437423865069626318921321,421300193161385380657452698572343929790582684199973944396222832237,25962742176372263129407868882132590,25962742176372263129407868882034287,51428221667698613349473328185285805652933148291650144424959601,51428123576009914973332815245172031915629453745418667176500850,421299188653489168836362399784473754535961201467991096138877116020,37487819466748268158582,37487819605291029798521,29856974740725743968868964479966843,6277847116211657071381863472882588445808161385721407741565,51428123516141691537458443863042581036379772658009140721098369,2248773312146818621128288048869790425095819,421299188408244972909865238407093190548339610950886779066529357455,1941294314267947965133415947921,35049241881443712377145271124762258,30992779768966032055331598674665109,281713809660911340265545366,4413800345921789595,164841797301674357781497504141376495263,85080490189924980418096507144166088352,213351479155266679680882796648219745959,25962752094399687139728229582413480,3451292827280098167709070291011513306907229380252765175591685651177130,6277769279191054825872621881219710409751217181355695939243,170161387176995477069626962895728025263,3070166259093691409269766528688,374785747035484401603124913,295005647204103770776641203,36749301299813494136503,550804898609266247932789832295062168526313796029456065,257528356446190115056557762,227304768017763046341254852,3723878398533872664338930376390,67797524626382444011397843746247810760,3070196483124643542324197760714,20122368977741343963661174185434827,1238086335248711590374569451212,3179184781248305345582339825358,3451274722511411929387899176137200939971818940467506325107573538430671,478752777568851908727480017,281709381649664939238498003,206050948117094091949500404585345523414,33507511276721658901699567054593752,3169263123504034417097611058906,2535602259293131190783443771099,287758586387072645086879453,1260165177169609706096111527340017896493736958324055775,3644650234838800546445638770401,2535573241531037015198573436642,2060175245436675758910058471142,3109856503120181183866148921064,253908023169185270478725872963636600554,3723878398533818590357076352752,460614315662265969858453233,33797822254624552361715,276871759909884328860098292,295005647150023189973278454,10142403264407387631154403240320762,11240925944124346777518799409650468639952641797,213351479155282402505389974711704526602,25962752021863400093087526690987787,25962752021863400093087526422355724,1633553424954927371564205739463043518439183,3138925056327962053575500229725352703360107292827834457895,362693684952237913229598505,299840317068524611945897770,307093871986212386994331436,227305210955804592599899950,15416473566350498960768513977294641,37191897052389272592179,247857539806734889492553526,37487243005998113791800,276871759855814746395254585,5709682301696517132684382637595283649372757823,37192960029470452227905,35422018535405181607747,6277847115846772278443505417040781023431088894760556175173,37192671700111676972872,36602375751210209681226,37193104116061560676174,37488324131611509563222,51427731248169064108944874981869495605389862273507857729331031,307095495119485308169363289,26861720371111921393498,6277799224630012588828053769624075588418903170325587173212,51652612997558112591709,33649113238778796220254,6277676489182450064866992159875787929263679837197577756513,37340443892473248227170,36750039923142027222886,51426725799382630931390399773702385382217558605955175751622503,459410703171512495842434920,276876482798848542256013161,454574999820961199659196266,302264220284781502705278827,295004614078322860752019308,272040041236183747312164717,51428123573012374000097204996952711369534086773565764203192174,291384329711228145885454193,51428123599950772179380407585283030206160615391863912835325814,302264662988605082016063351,411053227052551430178742138,3525804362518949643505245527933,421300393587237294450128377954721265721644501835054920272843120513,3723869935610413561351290265474,421296175129671830619383905483761221241916466901905690034548514691,3723878398533908750318340185988,2812711000024906160493820419973,3763488853161210071018967539590,1267792054142494204109090365321,4090256657200985375872209493900,10142403270453049909069244167626638,7789386226204146541703005213368207,10304702164991478743359784409112464,20608176124192823071773857920720785,10304672454430092956103678298136466,15091123008167146522075523541245843,85080896363065285472934564519535353748,85080896432395979681468193672747458453,83086648750910034172654521025814077334,84416120135610193864954839932163858327,83085512698250258351621328679371317144,236630168396478300087043061359214993305,70456386216586847059251190246918004634,85080733846238899944036504130804293539,83085512351595613066579389929799950244,680641838234351290371258127511000225193895,15612209517943605191394862202922440310777487272,15612209523925131172426983630989572082039037865,46773628239745643809881306854939173011306607484842,128617809089700860333219428829049656055407378112431,211586961295173613380837296,2416744297419774144188359548849,2436534410725430145565474987954,2228535090779325331316591239092,421299188236557581847233627244135355379178331326183497644337536952,27452034081501942357946,85075865770822369042751486915555172283,2228539926335264039821157900270,28272586395794786618022854810505788396749891614245497890449904194040897530,691534862065506381993547226121776928301053,691534862065506381993547172069785038397439]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 705536599131861173356672760319876058378286538789179368349573009911280597259684921945140431014756353369197435523531798217830216106927849610378485525368545660883586250784238556901214117020209999252712393133617821529924559447532496907601276081235595278039839913822766291365436848868433859853813132674101018116806380248524363069917352597470479834541990318995165473643434482758749520020112429387123990850203389587306523505401424424864536581035973750776766841476969881196617463530137589576702863154217657565859261224295795292211670082106914887266952710264148733093811171749921171956757805287738486949939602133769592021022317506452351921639360894135894591077187199858995978222571560672645059541891495155419255590213167444461661636067143199678262136967188759153311171344342633846618901107031921538445228665298983386499853313569112878680507472925663837175731740571424886765738129759501650972155679140617392510246672206832290868900800582248359746007865180631444569415776502622130377762039479136909062992928348850890741419941592449758808549476291765225755774169225585620862412261172707708903157350748336628059597300900390681437136857366002987686924471821985773526353779219801489710984466828620388203044135171144724950118897485439015786043314236730877247136164416441467504155833108383298633362358705586870394489811266981777772858904564340518316322246455033663299232279574993251684413860652518538104690358872371086788655611665495586080830324877043291451624630565271803877832470957949919214995530519094421117443659838379544472215479724118234089235576049768456332700136984209936546910329935910871828544133057953686284378578615749723741061599388159068635145497237377408086544138834498516568235008270987221869539153610159053871842769869522249189878404444927313695302759978921225823897516559043969223406220054079906220897965075777143323563342074298256011023325851349285593651466207334018706952491225214645872976607404683375418686716959793160325981088819435088424854171517803739931376357640017846977580420023957866902038677052728295377897885145373514491418335417680808742334239752076912359330246585809722018908503623223934504656286434062019704852061431596920271135035891727400726780157232229179067567283079892444745563409323124995214441319283854647110248578873959928294793545323861310153904021329644534648562470653921587850682709128668328644870351660902614194411604020059927608235880913936112624412879242742742920004713344747971258264138205296926640850776668720673546603183290156632119952970998802351329450733053472163722034833575721951476546618187174312015492794858618858286143463266643446881338567249087663441761428417702995836335140309162525479295411708379629036301531555883490265946235256020137218738394052465804836192132533517683191040211289045728260913467363504091603278032434446189540163379447345777172378207353542014134695970270655399042542955816693621325326450829527952188020197337573670391421008949324921063038730785538104054401979639077193013512923805740623396268622696158468856774780855516267545453837398761384114366917253051439693443766193611084140079722657833159350536283318669832059084357579458177165846211916040901107007355594611502396464458582097582225913923505680050516674178825542791291946239121045979682321411953559469341108815184641395034575591720154593778354801659551222890981753844771454181692332480525104262989295237718187447709945785385190844982134118352231499611286885176918015781793871095970964129907345344098159965831572697975331729781878511871140001516660839141083177)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [37488323869906533654566,3109858921414614328486222700583,309521759915375181981065256,307103759981406268281626671,461847149182795861154799665,421294366515118599918245094952208918169208363511270989944616394824,3109912127876279968501304205386,3451282947020355941045537298745567663951469461900276004607116807774397,193451598099274489729491159,421294366515106625835285808703107294419437908936804311300546765026,696982698705854903083654755735878830334179,3070244840157428127491186434291,2228535090779487476296339366140,51428123552052613376094671072516801633531926125326390814056718,51026364404322498262236241517926924421390621879925481166774549,3109858921414632362679431143702,307094609207254655270560023,2228559270771402913064722800920,253902993706008952314042989545632243994,10304702164991035156725125017772316,3451243452098838654646561801833925017737243255170907357791233013719337,421294367226202517190724032608834901060026630605614453337503834469,421299790740181605898320873665830762221429930792317774083073515981,3451243450491753478842661344895854955884104713346540067425316584038877,6277859095409381439223661916922489090456605129131943010783,15543204027464683096697675994515791924748244142681130508496008510074373728371914056177,51428246196610387731396532279265780869780919475808545700848114,51428246196610387865184669916837314672748987130541989862580723,3451261557670650576222370117563564686509874269277998884621540062405108,4697654126337612125679654363294176385788666921541007489838521892563229927882734650316352321110959606128189948,1043086765142715753067068245506384664564496462285088160337993894679758246782590805023963488767]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 433834820546042222890903937194627128293185808389722511194833201176859960823708492030408784554995260250708436588538493864338519126104518153282720141284989453364180414160512007888967955063165204093100002738122979622475093580449851984541503125517852623582929514695125704529392568954061766067713838234089909641154357283203967507850550325896585993266030416968548285640996191928325622926905100913782792928393381215152810411622581538226550697026506110636098254081465443302807553706607909148869179199805678640640540222942035121236642689578762879514482225400142135506809160042145616162618834877755057656160931822319286113503106037261422318743196237349727136713481300753669085733986973851765090847006331916192804186884856142279580049104519708691343799873098211566495732136135614326965057163751319002669923523266975330115674052295203273079095343161523984876922207153503010794534872309071324002128388564279943279664577239288306979151964578794058295149020006253865451401501236218221458818545442124433494232905219049555199306508935826242157402670587363288518758554825625229704700567814075843238963548698586295621215349986636352262678573187156226113640367105896311840718318615618348800699290514889121811583018374474725969485397910140807838278227435281726169839131845616884218246856214244138216404070071767079192652947826025976291000592990414444669479042041378431952987860905545772036323959202093184061572384742707856339842720355945739198812345528147143566048111010202845102056839612525079886092095249813452713333352409522068870566704367940550748638646435923659981138846616086157240517251447816825051910926078949867011559347472188536251942698731694426158272852963741071391759476218866863055398401522796460350037642439873333119463100480502207042489997876841465878015942531609673348040873642388859369741195985814377512405076569339017912605748701277205691037104342666958039157325282825072643327576994243479908653116746586029414739684734170379256360711750518942537333482383449535269233543388533954709949075590713092853054283598501111093966489947396905480215459968228855497050451265195563896548157446937683080145821444088583011429862745333602489954550006351690182509456067856646372563213483115377501588074282637734477044162760144287549879300815848741812292907042534686711865373065682388742491200694424815504569689711598327574254755419967347472559999904867169142631768550568377655741979054180642153897189770197555142659924142205256082989752969787655626581884344402384790183177786729659792749214436551951061433718136782955743515958457394046964579993591150348341698499202312804457365716240039700385048077958966073757650926609640378033097339705897796738341129881646816116611358536970111247199901974618188345621542181931034776953637413001619830956528773026158677663775537317144057230805658747737972670468709560002008161673380244664346740488309455681352212030862595534327029922613730006047314263730246379567834019521099063144195749708060003359809563001596350231193085304656273952495412951663408)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [51427534974988601786533912195203527150810291618220462247256635,212796772756690750714389052,10385851542738602978499239236575831,421299992196062092769346947086494645608455883232607373886062076504,374784418923954293264589402,430393531643407235837731420,19797890041790804217986280237179487,232141208715512371920544353,421296174957942523324150582190533386383988014050390086912813834851,3070233967941727076852239114852,374785747035486605189784166,461828554846755158048350824,2535607095586795531661597352553,3080149569840360739476366959210,1822466577016127052733388956267,421292759577062367575805719568623807366023873553363986689228546670,253901135869125508853244529,2525695107773648283055474549362,2525695110135119790055116448371,680641838234351290371258073467804696748660,3783299521305050719057461846648,37340209683300512244346,6277859089198757705904074555743643185456487230596051116668,3783298310312817347042902778494,24421288964529243791253746905588358,13828062750559752122444583633703137888890036875,308308849382854663074554508,3763488852275622205095306240653,2535573241530982873046192792206,1101550599175946048341196394358428996023211274939146897,3763488851832612035582506214035,3763492480381246611295070233236,3763488851832612105955277447829,227304768017760847318000278,379621450331966117467988631,276871169560024181851693720,2505885649293406934004113482393,24502408684908899866776931010028187,18199259295180862886298241711057086235334222494,309522645737445878182716064,2179022328010241592019038904993,25962752096817538851017276697387682,309522645737434879845343907,32322569069099636368036,37488252021223999972009,22433835080338885354155,220050179073383096072577708,249913038346299138246847882733287088813,299841940742280050640724654,206050461398655715811387715161016574640,3179184780067605682460779094705,3179184777706134175465432162994,307094610216265482038649524,23319422911065019687606,307100808394204299137098423,20771653705707346338470061759668921,116070898748993955215155899,150905753736704127701821282953430936052896224912066,3773394791769709966293831426760,2416716485041508486718147175113,23041411559657060924858603296432842,2832519253416520878227651764940,309522645665377289028510413,2971186667866800910915966477008,51428123614927875583338167965304841450628905012787770213802707,421299188064927060736313847065230530634785980674486940191098675929,309521760077484977357628122,25513133222168874695677458120313057114057592465028437794136812,84416120086088964778120943507185509102,6277847114383798759259733716059597337097261137067022492399,85080734143406172115689785660422922994,85080896432393562271902303833058976501,51428123608930238239141475114726469818369458264629962379371257,473913974660849086315438842,1822452069906255648387078726460,6277862087835054310016916408877977791522670564260543996740,2525657627235308526158152672069,25962752060549764262578407898850126,51428197183691843309813428523144652660825917114238836434805715,51428123596963097457266707965435903206792499145029638742615017,1897368297558592112059730023443110861196125437286361626709247693909260272202425343]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2732436071452294328404773559166776621476144925766805097434585114906136889363328983406308874828056253302773188341851067658053434247799708100445635170690711899910083263525058446712713283554387349840175561912914453934219298387147396990758517749217975893009324376132481268060513043478166363528554795882747579040892372478574874614274602277719265926036791022064566932869072423834095213956360606854624307146109572754067565787651908662409140950995231153713574915109667883823600699975435252955332117454811766982929059233801989056638903551311169384768524637385248242915189798855052780065102355283095974377875493720819609459808083033849119734687906824654544956365020309464437450738353538863198436728532915713424121456682533969037774370360066565730752126105817633351628133721055791733467500595182945349812474322074602162148190130768998144052348530494981224655613163311612171245283013204333644461686631595233975730008272825686918023635330496679256436866604802431678148173937615731432675426242662427448028488958754192050864625976606440264887414017010033663858816694310524850487290494133690102958003882798489143456692219210937896826273188777985966184398505751135749154441307945678448453409606295874365948635185511049363360711332362824504297974756415375523449307043861440537211581553107589958696686031857874379504780442996563379083903056926658044955402534684023911953685874274793844006515178955329462594696035537283721623795990383462885918430959084437136649431804597536312936059866171563728504188700189656836259146813095032737887924099182531632133174566961396237599573389738353775608782655007287147362527245778538695147523738646082190007743251685957820808735632950286794849814066325118690417445009494916619982591464347238507058981099400060361119662062391757051135812649770994278598553355202452942345944758472568088557907900607026400440695740346493721792501155393243606011107833990920861124021039734232261439624318718211763067182565838867873392968164089358929960579324405364264461605305293412997210527895429875251286204968569187463083499126514155031892367485797452896146081346855351988129186904154625639509660413389875048671634212607169072054390737246700583858581147476990358374346845316089786338537915282197812421670938843147480995773641871030086832350461548456392676168924806304630407322445511263892236002249416060151937920525580903671920585238233545316454447782199470304310768576455660017870947273530825849135278548428699418702881062171745564668654141807940226016997804244081747427263833301269598082195149327776192790925034128732811256088694125035653555523610086189346505218812830050481290461184085630358595992928858321521014852866131853626190641049956989240021244256378590616174842200807319240466676149868264337379441812667728047134979624588667123608245478902111090019585053308200065373258193912939676584357175624002100153656117908253745740131593401442901837745518561312899210899037480541413966470629939417521208344795520986000613680542989485387234018682956492702898974630444254269086660687143652627912379310674390511319250333194565315306256445848182164714332984283576932594762618003400850420103457246079881320105926)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [421300394028676825048309964845351528570380238274807432699509482502,85080896313483610685433767993596617739,3496097430124663032834954896396,10385851605610567035968202602882062,10304424798714567805537474441618554,766338759080053559479947963386181315563630496205513851,85080409535702689889409533987412518012,3842681952546502449131768652932,94229996677,309521760077504764539872391,309522350535468914121024650,3763492480380958365525756191883,305895130102515090966094989,2971342618559463272348664603792,6277847120231277190436214171651835521579937953728353805465,51428123564032907940336136138200116623433821466170267794678938,459410260377623521054336201,309522350427345129734841547,276871169560024183193871564,3451189148439627367978522617425850307947210047134320675806160880936154,696982703574227486886433140666165929944283,309522350283199155333407965,6277859095409381439223661916922489090456100605027398460639,85075865770817532749033080858889463010,6277859089198757705904074555743640765833167815780888487139,86176736484,2535607095586795531653274838245,4090275999424091667344141690087,222465965398034580274717928,3723878398533872686337485448426,3109815400085126236027799545067,3109815400085126236027799643372,3451292827882920643583571361294336146259797014639928405961191403562221,268405146651481248755066095,45749042318667342390513,29856974723799454220597860818658547,3783299521305122741461758977269,2466271568626570575566047323382,295010370147117773816505592,28272411106775108019520414209000853805502916054268357244555737842787165435,30505942506474107692912768907486460,421299992171521224086969553231173447068784806985472609844932650238,28272141497434605675617250886221694058444079223831932980180634606183261439,78947109100712079736063754778013404559285548384586332243109120,80554047144971070011605716870354567161807751378369125078410497,81357516167100565149376697916525148463068852875260521496061186,81960117933697686502704933701153084512766533484812020523214084,79549710867309201089391990562641340608983228994137831270262021,80554047144971070011605716870354567235559605865252076792325382,78143640078582584598292773731842823331776301374577887539373319,78947109100712079736063754778013404633037402871469283957024008,82160985189230060287147678962695729764329954372151917913711881,79750578122841574873834735824183985860546649881477728660759818,79549710867309201089391990562641340612611629982637385395217675,25560134924643488184585349337852742850928218694300912985222071946158467399670193923343,231605383146984289694656519259928117808446317847657206521098715065974384207120,28272141497434605675617250886221715839174018195077507639095293156681458961,127326405912812426913835465752757606630730729928428754839415246122844573635324341355947282,2608795791721406234791901806794986231982648947282619036097728027425114243226346771,28272141497434605675617250886221715847150359824523081164923089495586448660,79549710867309201089391990562641439652647081638364970891879701,28272141497434605675617250886756971848193461505559780095603347718335046935,3023870635173978613478985096593038863475379520611961701452354506811487667737994520,766340220626292380779927413354085468391911693194011929,37340209683285479630108,295009779797226828402894110,302266581756288501005002020,56377825827973983315237,3451258260032769369697040471971442634455525702697192172750623247705382,411048357058066157857318184,168831752958541768039230632339322119465,227304768017763045266859306,3109849250008075445639590815021,28558900526089675608296524681815344,253898125888145605391393394132514776373,696973396706349789276969820066295390446904,222467293761739874364532025,154209109150353388801793822260113712442,2466273990020326920764349261115,2476177510334664072136748508476,31732093114755835897149,56048241970021468309590794962151837473344155723181534340064574,421299992220567070993406376148348590218695808875668984354550588736,4040782583748739252703300101443,25962682755250377395123677681919300,22067737062483081221959263700821318,2535609513438434789491678881097,150907894869629232363822154123395178905048761050446,3070215825937757376390993782100,26861594019615182005590,274490611761449387114373338842778412378,20642754291197111473820461386205674697701893409504292020373372704378569635907038815581,421294366515106625835285808703107294419446371417199329133678044510,26861305789239030293855,3451189147636060263136871446071984134748149623186771118640322498930017,296219591114641966700995939,319169256032766123323827556,85080734143412214383964900943617303910,309522645611279106643567975,268409573870074366037435752,231605383146984289694656519264313470214106738141455202515478332447535927600490,85080734143412216745436372754591622509,295010370093037186571707758,2416677798529620899475105621360,231605383146984289694656519264313470214086131861998243773326696877524613539195,2337507670653596743769121793404,3451189147636109305991719860414385247331373709159347847531213574382974,421287737748548499266567365773240386637130579731095437470906721664,31436566948994058134917,696981374102753636903678039636835883296135,1792741509553738363145053382028,301057360662522765765617037,421300393268388417058200745129714410069127342891740958102387959189,28558900509164714169720502517015959,2119573395222827956351047280024,309521760167576760308508057,374784271350003903954625946,696981374102545643634264981916586035651995,2535609513438434760912161187228,696981374102753636903678039636835883820445,85080733578840224238141605506566137248,696981374102595161235836397127579852613025,51428270743472322635652314777892175711900463455765877694408104,1822452069758609631605758141865,421291755240784704976088020342947555335979414315795483798300534186,304682955638128525574448555,25962752060549764262578406019605932,2228560484125450226187356775854,37193103907133142902192,33059303885337755952563,3763492480381408787072150283700,3763492480381246578311063053750,257527913670236370182448567,79750578122841574873834735824183985877473234867767785663112633,20771653691198022821730477071803840,154185746061193137928875752231392531639776879961824013576645774183512870584808466228749764,3525789856442185970490910320069,51428123584990841419661283985240867986857862664856973530637770,14318831158074588155455408014303205861048915998599228851926851113463894913095360922267600254346699,307103759801255673231877581,307103759260823717947418063,304685908162022016835954129,299840464462251830116394451,304676167740719142908241365,3451282953449383238182771893243828055865982250993359192857591309149654,259945322245334287285593559,30992789678531565876379096182629848,4107749086650344924,37487135018548069377502,307094609675629017053275616,257527470606111626542818785,287133369458513521128449748148562961892,3486222926243858164775181657576,257528356446190115055904234,231610021551924682938247794848029457699450957324471586678828261020115152414188,2179001773910124906287098078702,78947109139625291759229124509103301428055144779993729660626415,37635303532075701675506,2248670961509706490331322045985120718824952,1125473186451626883978036085197965059662990455236404732,20122259999118463997752442510648830,309522645521220304209159679]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 6824877068215479212650859949784837071571264504618467993470628287742294680093445858189473439264473566739662674089189703774838505211350387698426503530875757791059861387343759886637443526541154735616436194554500533788708059409822775691673251448692111954297328472402966292361277082246844721626489457103200268866146160841657298056229569105961321542461815599402520967747947388238033093820191895838584384701002244227650089911261660448648240526049037403167032006218585984088474939287083665247026006935856559902737658668240624753933462490847530522167089298544975241091610582800905229067645967783389222811916744677131065214730001807121167673488958671715816476916675681146451767835433989934645834557356618414207578914000586163545774445942665067287379765071564697082842510366796814480051778953568107520222369134568126940481343917548900280522027616706607001351270665218880148131197569123382763859510958935143883919260775136508824608190752133894625963521145511124554559872894645944556812086386996852189706732405929544729855378923455253860651410187104935107401032558260640009858148685797037396899509132871476693735603786026938740044949625234246370604310265821688497399456058929077944837289011308523716576816735545237227797776417111375524083329215290847325229339596553332539149352759417357107535152103792499094210710670149815999184658200304104391095648597012206447172622692736005867176201790467082378642110709468197921187097284495535061563709127615873737003251267605004080035732625130909979482156608561658758180214928237791285856792547072172661768740468632909002447530384413937115211226208083629746023221782642637221480575035526593743372258309084567969061700057231587910895821724531488658220107987462921647720691333276554004401851089415114822417227652605918606196743853126240008905180347322856755875503889920973939997640376171290898837731728971323383853657515916113537677113065763489209147155507327260771791689980111047169085383406344431614295292683279271230637310234474535133757820362855050302827236486582007808068566370010055905888545679659411826671482359286384127719567566411577301023852252847861614467093725251076397003768241616828773195020623602648775007092447239155548234818625877879206071343969343471251719752246875667556472270239516384956322654568001301938144429212828288649685773848012807821456210004748491252775550651170479908256787093510384959992382788929436989684314856299713136541724565583598171740532803185393394914290761856693459911127296509360614870983760574533519560618372564895980326911495817498421350399324882899371119746440189771609652354865434586680035997661425092516604409013669263157028463349349583771431956773386901758498860446684325898474272066966285817338302778569646917043012178404040400981419504054698737554197707134969178795985673186190877173967393527816695911692058513952720470058656850218723948072578472171859077040928497392672322184214509487477126229835828119711489155084925912537725071916382504853185754718793403525877258353147088837747196529830111895390534976842384057273187319108160096617252648668674769323284714858235643913695178415070839344350540960364566279681747437213535012772386086916697654375264626670629653522959256713222292378015778800490699350761768992874006358007798005946295896698023295410715962624035412115157977314322972026995916376691900140795179268558255796692097380943197926866283612379987193800428395740311514640216786073271639737334259969688245084977113592793458591230408255140001938924006098426247235068084943176795323336779890889641159223868493778753537623756901049622205919041104324941294739100)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [31436512846421143692800,51428123573018585382055860005045832749991179863204153512961539,309522350517430324744300036,27747164064665387050501,36750166096499361031686,34831578539479455081991,308307963849053923833488904,27452034081501942359561,499298908349729660140627467,305890112173789270858409484,2535609513881066546688106079757,301054999191141112865400334,295004613916182279050864143,459410260233429169751369232,285340291827831633759872529,425564321925098646422988306,1257898213499882300444222694931,2535602254864903716616667276820,3723869934872273547237672101397,10385802025136883935279261779666455,10142403258357445366362873000666648,10142413177600879592782470374499865,10385831768339709429784969992775194,30994017786378045936772819428779547,10304702158946406058651975116924444,10142413171556249846133802480870941,8276074915343749669611879468181022,10142413177600879592720896649569823,10142413177598518121249085675251232,28272141497434605675617250886757015406992936018310332344161109074776368673,10385831735697826784416854743262754,85080895838114635157125884663571359267,257528356446190115056690724,369124833395261061215696422923954939372746207821274734090515391677443655476773,83086648671663730686843616574586758694,83086648671663730686843616574586234407,1687995941230438491508758184188582866757160,2519867467187147396706599290308308803004963317295295770820600071087349931534657065,18821502204735490469833465848558658647433701167214845407285564763575609032806157297194,1747904194100901874445240236120996809210072753735257428213726779995218605037959493053535430187,6277676489182450064871645025798219434302398779646442481197,92085665334266653426378078583780430560767733704295,4090226434055945436083524839019,3451258265255759402189370913029155994943523824443315682407878822733421,10142324030199653918879105344382575,9168609895973645505203130618914417,2248670961509706489121953486469736703075955,380175310703648249740319280444387830959365997758031477,309522645665370678268044920,309519988901836724865345146,2693923160129055618067151070843,421299188261080503656441113556745987886289901658703375496539022974,51427902914615347489590714572637814235997922730268926487570048,4468072241212073604,30507200387757775583611032619198088,2047303561842684755108614097231221586863755,1125473186451626883978036085197965059717035851130283660,295009041477070927371576973,270826244232986203454744206,309522645611318701143828112,680645826161727554317477436110449555416721,2476177510334555939558418130578,212694654167206210755874883729270449812,175073322457334878970280770915013064534841673825211822763314289346634173580458177271441048,2179031999269656954806230361755,270826244791447953365313182,26860891458071700481695,309522645665335493895431840,308312981777812737880958627,19797979183146072394007623774643876,34158034116415076259921537850680997,51428123537094509761052933549869708640616764169306417623475878,5709671415985387303434368606771769558005458602,28272141497434605675617250886221715847150927771615736813361895188231038635,696981374102704114470388257062384223168174,3496097431305362715747455641263,3525793483219698919150641620656,36601799407016607524529,309522350535431527503636146,309522350427358332196890292,2003710197409620031597430720628408169866934,84415795448678549124482317057082795703,3109852884902137712962876286648,205410039411401162070880123790515102731959248271122035605422274871535944549204255393851074,2505855422015269322861316974278,2912735559025675728790105857137669122951301124236461087066365591843875041376249543,1822452069758681695797402314440,249914985616125770868377612486201550538,1742414545682584939680590087007211588429516,696982703249649508479343382827343434720975,305891440447455566609852112,3723878398533872721526152505042,295011107998866309462501075,6277811192866340872216889143397493193008097022083549374164,1101550599175946048341196533011340173444645951165179605,308310325320560923475486423,25476608158129787373475687858349786,3451282950636873858806575744465699214501285084975292115547379043935963,276871759909884330202277597,10385851615281973592885236000532190,766338759124655049877171478864111161270829744353715946,2297896001934756937470709081869,5709671415985387253901048638176097357804873511,336095397918854265183119203,295005647204103772118820708,231611678321573297692381496327175916680539024929601688985216123158257644873578,295005056854223827994552172,307095495659967842331961197,9342805269946527038326662606577268981047180095600771245948,232139437972073337771730814,1742410554590617989889722653950199691913087,2426577691623741265414324332416,8564488067833307508340441851429385521506297734,2268128621035718097731423152008,70455412472758985807693058785398695817,421299188604404402140699023166662939096681052070120288516780074892,2456305178560938499173879949197,2456305175609171186197741676430,299841940814403613765707665,299844892401326293803313055,232141209400145277188089762,220046933004872477789661091,2416686261896018120986900146084,6277811183365777348290370240397636282415635097498917545894,298640689669089370341255079,85080734143396498348309954738367801256,379621155166037741365798825,264781025523790604961163179,696981374021673534231614373762095786665900,11330128922255632287944244894724354527387363247,168827047380080501885423518936475281328,1383072381937531454682901747938994366621623,2074467659890801874198526896598601539758013,3451282950033904293279646577811457426586833034825397495489507666175934,37487243005999187535809,208704374071082225164718702680987838403,6277847101230016392560488014156085121919196834208033286089,164844069010805937528557849649243531213,25477222188486942923629927127132111,302809199664700176140146547226746508647620901863959930749834405854,28272977351222560465274722807160919557154612422130149392895110598223996927]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 5077685773818904493970497899887497806714997137862247165475607261019615174465256983819337392153521537379487197860212398844259662894622945153421511947580907275944255951708396328520725106050634391801657269356045522289514896073231921697397924067420288441702263290189842797562331105115715858155428590648037628640516820548270833620530635906092071145058631452887329427830133675418217622474537295178955701100313994522038377272178197943915952071927094018821857616162006136218384067392568412211038076549576897886096032879780625379416847856433332479969151204773339920192602458803740825316996482669458347399765757776458752476786318236760082466213470952474287129235415998755772891427006075640210068030021390706854502283019576146739760490066784006071651959823946719678361531113382991510553702759222158104406202905585798591506198957940734336587926986351803425529526632004595242544300101427309889374463307993255605778834803383735261040857215469225420994438423616750895318082251379521081173467544809186528118657176035603115084761263453627666876931012114906843493260877477463021795808363101061273125467426196027325813350567158162221049347802168187186749302389786973401661051720234781101132540056057676386652475819791480139719137643544836500991963464656131641881713698222085374300609708132983230026645869353814024747039541582923278232065081590366037046460711153807843150505539980894946803132101023020388209978257238437024494671317060074325661722996205853693789585743882690863416416031234137618177827797041572029811563500803994451789965665040692339044202033988233372836085149229872515902404084295177754003729796758247933428495729371576663122138236118411909515917960721760399530704836835340218465328484019721511885724048580022541292892388018275560257266030609327222042572223741222976745588783109547178685444416788056657443794480450494661617720420217249661427869935207142087354739556386056785105766882581867294669037633434759070037145130707861705496693866203870058371820026793054698372434407849156319798069779792322095232424241850154977322778845500344357174433491640017296655662092397112883136660689372863496132888705589221770673904957153070064280947456470097179569083613749765945306064951079953634486080346091446822529299053509175777287247317918245347799827795165258282676139274953636937058712076458858969115069958103117844819393388340908805105895919757580122017894708221210465887600152304983866109215748094567963913977701766071039276507750201498842104979740609007941402880355433266388380653212108797003877753545802143865693439127982088130079098931999611833719226771366428472837734878726378478682365505971138618124355168489978152970701980290587132160454355873528217629898776814473998795177014905791742780121269795148020849069025954234208357128314930805206345729378774762672104696219433337246777385074447674286267480493987690456655821634211885067363784971693339941027744852729909122004801882337828451460731618532598655896984581466134035760691664454122966018625591201011493393515652576463919225439734679235930435396191668603011948135639945327546740705640723000013921908359630568473008019234181955858402300017465813203131602013302738694091758141938593641109538099063522463792219170044152441862521219158781708337098718641445062865926192729838889450132548562680512653327373245927631351805793676274891328722394519038817939464074588048552194769348356040717111417386935846435732759256815772926780282590)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [51428246052919563558964186479728821343498521861225765554891066,2416681425749801598933709662539,6277847101230016392560488014156085121919196834208033286481,1350368047972252728792913989792649813862756,51227231770612582449901040933215235899634797386493853449169256,299847253404458930050738561,15543241090885778058389357405464746329676023328328922664646908815339701346074367371654,299840464858447648898099592,308312243781929200132794800,1897368297006398504176436675353924661527881606073254476442359138391736762391341510,51426725799382630931390399773864753612276010410216470911134180,249914985616164468892240695134905182697,2416677797201347224383795276266,1822459324789465032247671532012,526611279013372239533728354795770401019159593230831593028217907705,75533788080155696368227602260130444804462280450415211350239743]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 562133479497050219403307360276515402334778502875245834142753014103376213413707313903633019242745422046045564509333620996421852530476478444546557082443431152883367504181111142810113920276980843655112529809828126189817593064760145729258451613320770209558119256009369346627554942145218603714309642819658272138418986513433886874995569983011275025690341961093840375875422414061254809387608902231417092460621772512446888339051631448324246406332654179436648855726453221992912353536244259623438528782402562258606937148719713071606566700727871487070049572363442201987303211096517207951213382881379325917866765703134369893459010845532475247583750023565733585768424535198977162605291910477830666000987043475693945580701434655736043118791847943422665879267576759980068024690138875885162288686687462010208192085099946962406213411895139693200614248263663107471331165666531064057442919826193263851072420803216415388086773883883747489271244155596901255021119458728868406587996890684251354360421816987070687242963647061371092346305258982888482014316874697754674268915409298810394622684707667544493011639540166509823372181101786197494554238132693313849145272836546716546475986489239260927441867588562296466337366786374489360461145700165370446250485644896726037738477204092142342246798811278272582432892942904642465990268372322910678869408414107425246596798178528328829743097163443828629808120010774511191235334232715836421797705111816593551513130420698142831901229660874068906751931824630423683253175604047564073424467747154107776275482933742285957752849816993286881799462369281871586245724749859393896789125387649866722308567729519010764255587633973593834168290833470277162939191686794131667741181891436229592986278598319562596426814133688835334000788829775909676623285383930080976273379821144817598155211909124926006950694540856150053101723386444916209581183994084322557463281730025764083277491954075971173168726143978667983483373777158193709776021348140521428854585022286825094654921655096249601809069035474793187483468993754899601985228264677541508291020822149038248390053188773228479511262016857541050901985201334352986904026374988841486398445246811895268110143699189725984897034598125985552735340690451119164277444839056193376272973633414360262515585551393062064417499395373510273922693841409656104221866591194708647077636644951860041700965359356152701803308792503247598781029885378503846932171504499569470161371258531381896657991874199594394315222533758112838082131351589066822593786857264688333209171016227803964783742542438595279121620647219554312899055901007616844244227378970959713001256786560503526699740023917159638985313119435574442379222833407429356003632079866713399930221699447300699319086948668835949525152175812593094444883553983480963864761778704553249935384216389408135739692803678348880252238)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [6277676489182450064866991916486872681901859828304700516969,85080734054267234994841383487504132714,2109692848188682590625582426732,24340010752750362258767647353645678,51428123584990841419661283985240867978394791271456240412404335,28272909929968752570252815455843191966164513807318127715481486266188704368,2139382855178826843498389613170,28337477852034372512407,257528946796050267701947041,28272141497434605675617250886221628718912556032484691664427783458132208293,307103759981456849305906046,257528356446190116398082943,6277772272346185050331075985492650044096519777950893353857,51428123453276294287855521135847954977075913283114446703831953,1257898212318335824243342093202,7009785199070564213701915838101005403209222829053147480465107356883126017584222122213043427015439742554876872,7009785200712938003691110084908773329994295512768477473574336520296584332046157169484300278218930749627968511]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 809857134910519041571573606919685496598820054530892720602576757960296388659840146909896204508559808938846010707678341567106101298074994389509084479896571855386938206842289286214627198001051246691801854100481558501165750048216894851769309850311307393774123668043465524215860471296787316717612437760827609649956543694827968832249692313973719211562952146269021378524931486780982963325582073764225278417454378705572291397609086217152145132218634163265636201386378435863433093879670575625490066226743809956947118482775870305396053097484560905001632831225038493587351954169814144493123489702186615578020962531371916510799607294227789241597851943293266140656725524653213791386029027113214417070204255251380507742354313964638354853257486074599153428239210807866373533946292116711428464330287347935536602581898876425407392398455884779163490063963269392126799974071912832917453145228875465086234595381509919696114595868305205996476712855441241369568996181641100800008776269146489787801997123164030377454106013410350611389034010225841182617295124104325861229493739027430905834962861578049737461343486835470129265095907479938994542548982016371997424828998459701962016147515921915224304671480868468789682338450155691150682630458334623457626428882692136148345353653358736988298368642101365253324963691495010644223213597708140207278732822925174456874377147594338782903245289665165704771053988143878374675107244870551468212943401818996903521786385203240483276016554225483862189766030484099926255415141699054877813030336119842205139487888723469137598355233339984972649808754560921628116883215805964857686773618570301479210530193336613413053840186325597047370946639267477826852014505408039625367342407831169061904134878042231475142281857527286093807959720660860936172346430559589601845042675504641603515646126708958325721585376816920449512968949649157709544052146561240567865983513670033207606560522561287339223927188991229128664548055753665444999167772372257831471956684011649551450671059143634472002552237028854848746339829025446239634142445812832608231842359025353287461810028396050041342807099791251171569903969002543127136208392053732481135672672690328941110209312557394635897980564312931697696258031188579214994001545952278693008755878942547832480535722020198578165025701727396679377670986416549691594060123317222279868608848312349235210653231955459317093148038291372318375955572113830568899163001420188223961234777333288956973079257921306422765693191463479787268245785848916894467661656930734086383467379275641666542595054846168842468605711223938469579644333869538379990823609885205630131074229781288712845151097270359152003391283371685621503889160206512015631720196449326348559626371326062498458178840384546353839403596377050088617691545041767479643478083488883148300344949425807938846686606232210522739851655689257535504817828)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [307103759801312864211086366,51428270755453713058491056901325983968090109715865595626662945,231605383146984289694656519259928296154513557054094755666054867613541805992994,9078987960581105609580120391356023329914156434265067315117475092882491671155237228638352764513319,304677644020738583445679147,231612341010570328590357984693135372241509607398456758340048572943664969690166,305885389230755488955804727,2080014525801965721247528984259043729517626,168167139000263391359748757015391906879,28272990846016885912236615130132350508762374201927962753949541519724915789,85080896402679372190807408674972675162,29856974723800339592255804840258657,3783299521305122776650426035300,5709682303027043301730011855023843929941486695,36601799290457907309674,307103759981522820003572843,299846663288972884668361838,2287990063768834666013166677103,93544669288135320914789913840395574492705187966072,309522350157131355680287865,33060024428307821407355,302266581756288502347181182,51426725799382630931390399773702385385844040574470777318419583,36601799290461129059464,20447154954256502023191889649478797,85080409535713575534448358878604602544,168827047380021262749158692696104545639,46773717306586240691852218624334817233959721381331,766339853600595233597170099804162271821541696028814804,18421635229617928817938947511187146009670987221,307100218206544118195170775,6277859073851518632076725131827451168695029711108090113502,85080409535702692103018822832827575779,25475964284228668315058909844975076,93544669288135320914789913840396295191790869556709,573443834146382668774674245299215567138538501093743316170033742995641620065362837067229485865607417245183]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 896846823149052917299557534911123435817681658853301060102778030092922308621987027369324380571871885432826671399814139129384202047672563214346175161330054528299569117961530600521820535878269690766262549943224903448851065897738675532439723756392442230339859225775553099458090412435013179217597230254230273691821414780886547546838864115209115984744831399616998198041761680752677236330678230546270150944181515429183888435562597818224027800051300700021857108418993664228121741240552709835357174789381404617746023058694682593205007066576510385972565601607988012414704011779546133676298357057588653401656311159141866191480588477728626361974643651415204617400855145272578030771299393992846754905708659025780596833393030906168015086675572339141980549160782626338277443666158638167370661311590606140736820469310759849152080913754439182508346517930427933805854956253334329845734945413446545668207145397771479271715808234390911909837102461586695973744875326576664794937115463022432384714685217115374436292543525563982096724532193349149091158478228497989051144623340714360325805096647856777941559607065699185467999545053343645290824640965834006996963415744932473307902196541639069339283926094361387897654549742166027953884355521575272228651050583873200159131017440030678919865668961018162144248815677052532335819832588567966516710199573455348614771653444567925771055369059435229005884791102555521270618768651993157523927452176602927183168080233907016590046728558356461563488163511495418598692655642365502003316210609165597943923939834907334916155972447037555866300098168682633312440240312297632730856041273163802994288167345047280740551725657538703360861098908999954299455769511122942184288846453805920356583829228846857720281132623272491072428457820104557906395508422666243807900104387896647490748098585532413289105449450132551244112669666909565282478250507740708883640206783008145788960034410420942035187381344176154826020268790160837156478204878822307123663642805359934289618324337072589677392283477421307460863648333999913267280075773582360247455242275159995739409610567494685215436777142906846839145443394522927407911086572183558494729595586337699264858333844113419161483751263076502472063704937430382939722539852364435619537769011124780105133950763581194704960078100550602107463435604941218043254150381340699263678157026506916563655279306041289457210426682516022270023970236099741236708405084864347272698289355159448435061364910925860152429165621732630319147942503298912947635704867740812072878318616406289098230933205303287024682143069127224975596766410515785373366481766632905886376679969816878244047599502247593450185043313295884801706563681615897943212267081568722122789470609479630392479366149262830157382767766368764212750551992520630625044424612913143477858871030819915219308438345525630536560296192574977255236516351513935525247938287504523866891230905813705871402822182405106801586688623521010572234761155488647033732091672191812613053338071122607030683904)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [8544979008233288955311093409347766148128189162816752734333779558474445640805563115565317903035905,10421538441719040612388050029858603770456521618486660836871,231611678321542028887432901673560871645143143858977802929500211443845754531336,309522350157098365767036425,13828062789775710001088009932119039520344321548,10142403245062212829662548412050957,25475944480814817207829395441790479,170160981320802880477821166983538060820,276877220794718876200480277,15701113137996055842004103185320168163711659542,425574947808184233476795927,6277865081720087946602014879215563896351349115727094492696,2535609513880724191750686420505,379619974628471217819823642,37192095226146978180636,85080734143383199721626390246577942046,11240904201946239534567874542024647284098215463,19797969280834093634738913020620328,29856974723799454148540266781781546,425574948528828354851745323,232137076788919857973079597,85080734143412216007620714575462936110,270822702007711306288508463,256320610803686895212604977,299844891680778949317242418,299846662568260596524953142,85080896313541645766305691673683799608,28272141497434605675617250886221628718912555913642447893031277067816283705,28558900509164714061609924083756603,22717170333585490824870647099403837,2971186667128732985183248461375,2466271569954772120498770587200,2258274672583627942038856707649,36454045257665012641346,211586961295182409473633863,3723878399419406447471489756744,3109856503562993133414639054410,2495990595001978371718526414412,2638438566566159180820335978957209605999117436695157470593561918338282717626707546,5709671415984737790900041144030294450558185054,28272963881132700655416520232039897414240990445516364120050867773763759711,22828256794951056678604856031382160408996274152454852620922956052159577910456579468905,2535607091896960275367265742443,84415795567535306352132763886609215085,18256298122621367925345027650793071,84415795537810231953065727845861961328,28272909906927269541008659677788597854750416723125812099858554806068326002,10385792145795528748373012304932467,113279490373842616815760133703423112755548980457079,28272963882776196049720963695838170836747595571916426081489879606484020857,25962682755250377431154673724075729,46773449806549502104435078530350984275945426693842,696960766443924451971751428546430065127184,83086567542028948170751430060726693691,93544669288135320914789911417231272943828865363772,766340218976004566322899650722946104990197554444742606,766317930808404548933958954363808511841815408320688126,212686865038518680231740483573186867199]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 869492793331884737596565715198500100837607265896245869324478357459166431408149872763929259542006723873907527327239330966528029528407096843880019709875583154520743923901015043987457555176323875019082585553640309205732497031294563756062267393996774102895109856319285796214706294613001182065411306560635034733075512236981430976223045280052118394491866319648335768873025917712966541932098136866770767938318222453917652637541847558118953147780148331809897525450835044307288952060410309646470107796896874234020139614429213732901051510306972718490557965875720214134999171043031915156815605904634018832198224798848212984978393443004062180279261742787050378102131190171498532851245712669716247078243631721188237404667305294013547446677630737996623989878846588322468362122771656072091323973865575009817464379053183383291724900932249134596382527398854359018649499933513385073747300042670388105575738340810142815123541739315802332661693726116854014429278360187445506611575003053346597124838121748663865725920829071770262294675550503837616334245589343859651197227370474461766982358353165698326056539443920873169195071294052436861791274555987843302209363657762824663250820220789920921337797338232967870146289159695868234883305230267078427242692478662835181841511347733356627710197973100603788657839816209770442906548458210189246940195618703368847536129267301209515783110608064241065032999090069985922524093153411311165107226883826326862537781124754820347646903347575887937729553352377818093669593462278819334294388093873161227357486385656677902927075511548523659964395495048156070678158229940005292996545224094012998291621942643662163697687937405084059311614127961569088398583519772796246932434380631011277076838785410861703747083143094545132845863691888697547060659419541435024095373440536473952283355722095840429569802122637002849177224591981789962686082834894199247710782619930827639371358735970867103666611348741282978914107000133737034780724772584166923446811291549968782756604720730805972545721175363742574062331215783294144409187061470114381626080290570732887875803727431845855090061621350021272482914190131902210546649504299446890179159477210535747361272490983124096533389593345743455142267106550180919186605467997267979021059839014785734749269291840795656226254330969365679608777342439634684668835991302949327724741835902439812615738425013676181850750719090294924687018684582273557087147786130656749435714903289938970097481871316188457643158651502980981684945205783091762082772737765650736579257928691607112098284734139927803614100104402656464554214328738859007283504006866983012137095324269441822196015493273293681496447780995802356005631819384057939738282654025883072060517235065754154852121016731327526423925546814286386840949433211003931479983164508774706621740145838973805293876622094016089344286179031304247865861246496493959120899747272384291434237694713996753229595577696716948968713704236082782546202654806515226021441232512520070129603236010418651683148222759995753623967516073894562801336694965002046817615023697383673821488901543728651304876967468168)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [459410260233473144847773808,25962722369331634563323470496051314,11419027012711831166356190358404474650025504889,10385792121616717280243838612189309,309522645737393087933493387,305895129688128941343551658,290177175950145438522716424,37192960029470448070921,34535655960183509004554,290170534095339424681734411,3451189147636060263136871446071984137993662014627921506369706372772108,167502525477800362327216208232658153741,81960117933697686502704933701153084507930239910534349025718542,78746241845179705951621009516470759302885833922968763355115791,79750578122841574873834735824183985929462210794083008877179152,78143640078582584598292773731842823326940007800300216041877777,81357516167100565149376697916525148531984413787865801712480530,9637098278895517545906220065675464423740911668040323707155,9833257708126351319776088485150703999244110275679824785684,10029417137357185093645956904625943574747308883319325864213,9735177993510934432841154275413084211492510971860074246422,3120133657793394553782391276593352398794948571081654417141366204365047289998815511,3451189147636060263136871446071986796774172142953797319225499652862232,3451189147636060263136871446071986796774172105476358933311660682031385,3451189147636060263136871446071986797747846658266977681265025573204250,3451189147636060263136871446137325665062678406440402843701580532035867,35422018535405177450780,3451189147636060263136871446137330982298942385047647991230604135117085,9735177993510934432841154275413084213558744490694309720350,671417286112851447830158816879846717435033538642690279386868101407,3451189147636060263136871446071986795800428277615107375160410369339680,25074467701587055916855483861146863126459869173720951611990023788029290106104035029281,2495990595001978371716375032098,3451189147636060263136871446071976161976630375059166462942844660363555,3451189147636060263136871446071986797747915987746061622724840721232164,322075020332783103127482419306300000732314140221576839672065663859653652066597,11419027012711831166356190358404549418159452593,6277859094679567251856548743992591174265788749697661546930,3451289536471360334358123119570147514789658118987975031850202689712563,421300193136901356347653899906595619938175308040154330196306309620,2466273990020272877568820818421,696969406425897053925368457537443566367223,92816416185599207809593287458589721919423828177403,231612230515135108665831808823403495479682343976254337598491077617143998853631]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 6026661908812222629558430305994254191888120710058412005907198008589067840986704581378520893762613628622493731542245786039769021239690955065976707920070247640368560318839703517431472233264754396312077993358411263590076077956336211834960309646135817299293223791873922738638248897506586304768764758516802029832441420860619950760629121985691716969261125017412809176519456040389690619150899519129522062986708727420166930112420972691660958206181311130129653919535343844677373430826460822391121550243197262245249030948612110182727133729864992182461869490642419398696882842766920930765318142371864015822713355229798289069203397139135510676543943863344021566589747337139274507296730352910170801919350092400712935171236259717467337925768739557621696856713462279481969864896319269909624292878275272988275896523839715121101328974861970153725866115130488781913203927254574241150304869154582990893987998466798084906043719483397889550645137959786677732975378029852189547866837946904358908844032488717161893402617736219190775469856394323045899219755348600668295033910107336040830590956683438923530065939209215401205504937768889760072112481847180348996396216528082258296544696858368281533477571918236331248157530001671684865538791045195380308617522613644290935944522781217254755302322186529886625603612661307189249030957398607452976553273728996451054764522428503531486403049129929299843936803898032733393395989727291344383812032658040010049177755482481090262750669561437988043288831916896203546241963159269209206807944351844553147587632290270620737639463543969226084886382866875856984262182185113313426106319301302400329759043480987144268999475358889452358413475327146187644496695193543807555252415038612157463853053568683799113632784812467713119645964561750754036062300198914199088698171992501828156264963505038021908932281753247242254576142454098529674701560580102539938884746924613169010983694159711132736748549569446434642609536429362015373316563747997753743903696408481267500344752053620683369641707099066854167729130756377130162946674100559659963751399147083104277821073277078297670804745375172008451482426082790858216839868473598567574527490508570820802182271997397710154327164997874268591454319003156021145460132365484946428368534711325969032585388258647260001688950642718205688983506943967633840045284956453422229270861710199760798228825429632395821055510714844659123926846505612666705697749237218277900513187800264214286500818112220325004224166879501113762798484250969102641304123356050980202148298370174457486103142430326328988548831608055342738812233452763149560550321029330895376281851982596706091518055785549739346686218454397785556140615755780495329566938144910815217219009917193927712140359052324229537386993752084324604058643249755438461867556636792268890780671634666686599298323037857173628618967873181741424286614582505216275760117348888942053607586736217297183367237193713179599216492447871518508918824759393643474795033597047361938943756969264000223164023554676107358472028012813234947266797752729850384254845994992751046184254821462009967255986135449999603414653506690846)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3119760032732722245079463244299,766340584351413899048629201644160187541623147184009758,421287737748542512589950127694334001219922187605505456620727054885,3451189147636060263136871446126436626643504402145589040222833193071142,10004897208703330871912223352191538636221953100877512585767,9612578350241663324172486513241059485215555885598510428712,9735177993510934432841154275413084219905055015373198602793,9539018564280100658971285855937844644401856407733697524266,9931337422741768206711022694888323795408253623012699681323,10004897208703330871912223352191538636812320977626349187628,9710658064857080211107420722978679273557523066167097569837,9833257708126351319776088485150704008247022195941785743918,9539018564280100658971285855937844644992224284482534126127,9637098278895517545906220065675464432743823588302284665392,380875690648607733616014560131024462743523995493366017717451334757633183265329,28272141497434605675617250886221694068413857069989233327055962306012492338,421287737748542512589950127694334325778094762992642867090218431027,421287737748542512589950127694334325778057285554256953251247600180,1897311298740095301178626205813253024678390172705903510268675407172568330721702454,38874086614272091311095681887790355562905206490794107855822491010942906936,421287737748542512589950127694334325896953937776694636382187172409,9710658064857080211107420722978691363848484641624051429946,421287737748542512589950127702310261848471485161181974555153150523,45059183764069953761681692251459343185149683571932950938783544579015193148,3451189147636060263136871446071984137993602560864300628592601130938941,421287737748542512589950127702310910925148148441090938974181274174,81960117933697686502704933701153163749393742510094019386946111,421287737748542512589950127694334325471048155811482645078680711744,127330109599728717734084925194796415390494303761480841344167769253863370291691311518888514,135287463077621245526971226801812996416004843030349423216056705039141520459606365091443268,421287737748542512589950127694333027565210293146893751371132187205,421287737748542512589950127694334325896962400847907912921419887174,421287737748542512589950127694333027565195786037058375821035713096,39315798380466687393491506262976074308143815945016704060936966960864375369,34805526110133196975949032622043725,1742413216941406617474585339568209886458447,304676167236186241733866064,2228560480287554569184729576017,8263982274279681128817141129348787395218521414563816157778,85080895838114635157125880259350737492,2080011867345974132076659447647800379880022,37488324008449295299160,20528284587834667214339868825662043,41524357311824083339266345849348363096068402916126628973711952357310116444,766340584351413899048629201644156202810566510373515869,4090275999424091673941211460190,3451189147636060263136871446071986797261098543176869162331568908153442,6277736354481946006060958211714355481879939210235662840422,10142403264401188930626498035757675,16415341244740042831715561625286403323728441964,231607591786701684895911233200867707931174626955375985281157309033594521662070,3451189147636060263136871446071986797261118353844570335165034171150969,23041896886558697577210145881338490,84415795537810231953065727845861864061,3451189147636060263136871535514540336618326567236826876135609795359381,10480949506504806170219333189543108626653473532631565495536880488101301201639227064910918512980633,208713946784002256839533280177427559074,421287737748542512589950127694334001219922187753169494402728538788,6277775272809314121395886495727960337112694569325724709574,696970071039894946382862043457019874259655,1185383064557749049207448818722983309814483014619771593,3109834742898240070094595470027,56522081381075565870737420660803772017861931874528116562072924769915725630710558770708923906309434471938230104783,10304583307029900516083011270193873,10385792149422749001145461331374806,421287737748542512589950127694334000823748733299166396318398690099,3070233960267827496788071068490,766325238584221924567988062953412386691040706978657123,301050276248127121098683239,28272141497434605675617250886757015406991881243874422449589553634156000110,51427216215916101681651369670445446648949439205505197969519520,6277736354481946006060958211724297686639335820721608995745,245252951054120384636087392799660192675,3451274720703361418335913391652347522282786953601195470750300652188584,6277862089296600548838216388327945695675733096407414092727,6277862067006782661006370419868927615048699442511855498169,3723878398533602470351252272058,3451189147636060263136871446071986795638169000785894011773230405268412,6277847113287672531261556527406833718463475387656771482558,4576211425201861569,28337477656300900824003,8999580133895307780829147702380935812358428113473906160580,2129510768263911259776335066053,37783454024602115388358,30992789678531565426005931521192903,270826244899602522196095944,6277847119133679080585168200281008678914923294144217756622,3783299521305050683868794794959,92084595040054586729189921534781527564351666402259,24339961177118580614623372737950676,309521760167592153471824854,6277790239317188053100162612182911834289556223767071699927,6277790239317188053100162612182911834289304022187938952152,6277790239317188053100162612182911835175180083290224997337,6277790239317188053100162612182911834289376079781976880090,6277790239317188053100162612182911834289484166173033771995,6277790239317188053100162612182911834289628281361109627868,6277790239317188053100162612182911834288943613271470257117,6277790239317188053100162612182911834288943626465609790430,51427657640486404530996532119002413746500782454862799639950303,34683500108955326231520,34683752310534458979297,34093276356190658507746,30256281531265033843683,34093528557769791255524,32322316867520503624677,309522645737445873887753190,31879811257309774590951,37783489987423336543208,309522645737445874961626089,302267762221753456221336554,93547211807208868393189600789703705091407015588843,276876482852898336198145004,301058836402119036642309101,280504588657459513487668206,276871169560024179972158447,461828406966557793710748656,1901698369407083391372673168370,3109856504005696967994166817779,3070233959382329738054484145140,2337507670063300966395765470197,421299992245039098199409605797076788668859901899546569531595174902,3486192698523052831414101718007,2505867515848834523959157994488,2535602256783509215467315278841,158197361104602996403827767265841296378,10304672444756324963756817030624251,10385237513598046985390305850471420,10304662541237634246401288803169277,10385792179651207261888611083105278,253908023169185268706937721962045551615]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 94330663046262476303566200556218348092662533693728363675073240927944231408217713525211083708407926577574711052884873980560498815172308237451563770320672949723566447352598562252312831154524621835762148127044779445770250230926903765898735369039238361257141573011774228153833777557544988106595454614737229776310155354411631911777210235796967392964604513105199102696576103616977560315427393359745936529249745498542421438576830014290760529412121169175342539607058689691833692501297313758377045115392508055403088300324446577436260650290196125530409067018447034397093742905647340531611038002506006304373262159377913289720937641491918030409582091600455928977004969286052047945610187329435915405651656767344827184661539015928173857859141929021407394058715465833494008782712312775065421895698474889383338771511956074202109107834449342319110738193576860989100592195889118985097382558629282753551178119650956566391372826487313026522609197002695374173478809803175185038645540411127609144645674382614197930381071036691506635492495965408449097010880477667991294775571791509153269796308187300625776406852677461597688765194316744321279461830131731161809710337390330006265142241002097479927875243834682808696699070526288084016222210682795759723742041264125765312676175894917723640995289629346828600373270022619079101452119743604509099719130226032775537558040668614670101030687753617888798895376634515933444639212453265646417259520641206551340534947218945384052029127000756676962543465943262850319226456418209449625996606708855872798982047428678315475953725671644418214554822787163949820992015218345836720178452578537644304246256510661337754421159107365297791114597353805706825424813115963223454753517997569518616393189163922772502007635682796823229856983371327242738511393977678325140385206526817082039007392086065062272680156500392132967101149927857650357497403926368843127300384144400472312543064200916943939175571656414101004277967565091754117806133014748064325667291573682019527892764667465927319181340020596368570288528468207575002332640412801394464980288301475384319275816465475746556450250254039684634047388278321004014865396747633113587818646865720359410925677222738812172637794243352541986568190824334444147378281071375490025676628126807185801917624700748865189277067965413168302392357642205503289707368184576605611633644182404074024505633754525357185688390967786598380648484639917337531592098448095754848122196265811689111598031598838957436158122542182757585325496816363107964432019127370680488525067307393490560437971418518741495651879885772038942609442052990978153949865645154494394811142368950627900059162607230090357811034663514182824197477069770223186317910967884062373933957273498508761478897391625203107288145321233587797346654784442701861228611175900809298782050680622744012323165539103871410778081819886415252157036412648947459245051238296112577333321617243660592907756937999838207963053791385572848917437444699247280213563782018209663295333364022284285894904588025474420950712390146704697744095657688857066525539378445306193138367322578435940381689971482534541484490127729813659199853551148837572476945181557942862427050967167055014894294825955069728093630749316643663541253724213464384735586107462008784669420331676952313080603664882528521909716423382575712321226087327851100653170105690125261494776431794141262886176485096812694504796261962068852701448144)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [85079273245348761317871070309357368320,1687995946017542724742188712394883097900033,1372178029771351357195844559624349263770627,46407717476387955861424800254378032711136975827972,3060848108103888661725522932268904190241683248745233351068165099744672906926502917,15543241090885557364321894095474158034963655478946443306104410187776416017976275514379,153552027870888401300796428,696981374102753593381905757600422527677453,51426725799382630931390397779860183697057042439223870986925073,3451189147636060263138698858603351795801145482349520909894239806305299,421295572356175925471868023875215247714130573246388082902985618464,29856974740725743986933940524135463,2727366891100418018905638495443883015624265713510573335060513942102554445185430572,3783298311641271234289026446384,1901700784454403135268959204402,51427780174275140328751245542475956556290697745860915690222643,85080409377202842645930999019253576756,3451189147636060263136871446071984137993602577790147817170711283479626,1881880445199297638966632166501,342141060322854506272470214,109625290238385477457649492281969434623558860059850,82031381664892763440218862703872064015095255822048626853758100280148318487621571933294579333118211277,51427510455059947932312174473399197922213636151478499713234165,5709682288401640689646366534165284651285624078,3451226995446278358469842268123998124695859206794853079193904693392695,51426725799382630931390399773864753603814562690555804801086798,3451258265255857517822581319779026498386121733063174135423811116610937,51427927293847063454081647943790582806311580448519733653026283,1897349296995267524655304622044975432605771946919764660485112893507981988574017005,421287737748542512589950154947500061522448899628293587039279134200,156175039229158524029052641550292197078571137557253209849435528087746237024898376977888767]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 29396845523006059735303420665025065974603235385680936837547087933855009588252177664757482341934871122017742053289310388555584445542378806828235441243930300966606721601024566713052103324362144566999947829783750029915367634325854651191140628296536264716388144309278364264726943210394807306278443124950734643450686812126371744290347198613282792110508757453964520256235356044094345801461921577730016479703134388966942310721021869689475222644582320845671213319726658579463380350284759455322307511382940021790101543391615385967204795367873210364867919724900734912879938418536915372976760125092161463086922337543875417407247512717246909598473817467727403037927964625389636066030676255293298297799168725559544125072810086025484178337743019651924813111429947567135849180005233390758110880333504914406238845073750902800887584456719660367842632160729362088367104691214676150839039471794320596994269679955010250168352867560223900682058128213370554162291338697871930583761089484780549990129569698955680022649063141661669067291514606058171222627707156905923616635267827827612278282105870642245505133309443929256193896119124292653495656578421756202076818562090950719710413606790333867903920275154515234251620232710045684818801158538488182859775956149532470253727980614393689023178394846426567221375271496636112237883437068599880262609378277490698331716566659279581618106921827473904332330155647480938658695159290613653222842283039152570034294697220232164224033223613600024188349598651676462943806538979067163766567730968074256863131124503770660222151664750386423245147311596389561131773267636911854468892397266756187486940058566009782232814946624442207793825388057679343098150529457127921357214650395618115704120302196717922261195235740721691868126780970566788016635384979004035251390507038800125078728273771866898052093273287775988185020405414609532296654098384129025164037038445191634728118971884810604809140718191863598682743586853319650383772262524083885704792123590656644520374251549720052015585943894754687488674506979460858943640780214120301794007684798317025936851655682344576434028682699331100228450887469831373123208489623657785945621319269914507768439570517183186923913724166078876912774846495548691941238221328718895694929660428034129425155101775175642450941771298590469269994417001328607331387701077591633814268860445374007362767623914184190632687604573178544881407255624108648895823652635860037954390800038373468277289187452115560205608357661662149454245256986345576233669225187984958288183377896792405957808583736819595374331327591540292430683351409610750999789136503825342289270893652365194117455919890990822109909014209975179589674858649026406178492824144428582132058599344908599774759798116509381698519649449721178058577742061613056070347789239260820979868749971822696531079409466147206816638578281674248027941944269255283295695440665039942497593079710334391334860303519383414959791624165357045726)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2525666087502454565110855284251,10304583255039596334212659381974648,6277676489182450064866992159895599805153144859686987904678,10142323978210678118726260724512424,30505942512520507894598563736073897,83085918386032233683047832667863660202,231612120100732772719800760919585130066401402639618663423228271917064294512421,85080896313528341826275293399736104746,6277676489182450064866992159875779464274185281395227899782,696981372966463275720961035451447728977802,1897311298740095301178626205777329313808332149965096764946853870504405825256994752,51428123453276294287855517812210038232801825982969828894586865,2080014540567569833150925644613477519570930,51428123453276294287855517812210038225546204687608455022000127]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 869081769217551111943106329612439152415018850260186054185997550670332129252925128362600348423734488973275660584751176674625715757282102714526325652289309262806989070129630391988682917461606418408138957837357632516034258136580146059962957645319502779662779448950189218380029293448396271169998895694010840241189488535433410958811982688246993165031452197447659731371524996266187287722689016627305194831286890616359193427211993367564589142660484416363123006629651153032205587963934598435234009293650342268681108716639632986119633958438305535617231331310553432221049664402421217537037499918003239283545706348448356648079546952592983937907190252203629197929640577758214418575458419240847974193735740937294652998165532318916019996917969077089127867374994868839407260917509898891728882446538181721773842466093068521516078779825450780950234716043451337371383582621609545076159788686636864371307770878403098228084530042917553014891179888699370120384962910404336930133492493721180332152921392067462478293615381267220518063836044220419029446795665858978723335599537401854283666693465239816977235698069537124731186017775630570464920724195378460079155061990486610412264626880476046646723520916299515475833676269474345861513365393510351095231872479134002551198040889412272642527194281303181452138986046950341032398121064787701290028209364981826744736005570917929222947585305229780222600702730314251059051916911659131705825568802577351847743722651474766626152242690050595128251871370430857593051454379957031484111056185529442364898712532613608312536770863678337193319487553747406116431886813747044346203056373123496613761547140589489789334016475431958662181076077643408284867829032779352090694831557494101422091500801936461998581429916945221572660780839584258114216185947139661497471250494102336004016263234392527213971997408648362494389919882747409408404466394110350594699121527231316526200586853552812976975295073676650984210639178547706760621172810822837680779695785970517690166194708468039664187139516582958746723166111929363073353566692807778831676072558630402581919407625426958664644455643387519885961711514123281474975576609017335449217047968496603328680715295644812261195435417346930291767555435171012307056851011624900660291709835072437965188886998835397066052970304676756634729702719874832256275817313473939138186574468376407626423341877643415282814240212872141430171422736577599601036527383948524517626997407664215262941089823915423784887318473826492139714921480792651167479461046119145395895009368108723482585822099362457388067842990290602308280325297261997766385480266278246549543507726770211073911095601468074753792677752620918913593046098775762277448609731390620121773211225233619869039540644801269320896855423596743086077680210093397814969978920564640466819396527996157975559671252526196947758813838626812)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [25962603507745050016952017342150691,1238076662218841188254977275943,766317930808404548933959003891086360385032379761440899,14929656102436279525083733486221446,14929646209796592838546965102639240,80423567765763286565339722536773793930,212686865038479993867570992698153220235,18821502204735490469833465848558640688501403200991284786496622767845699870546411468942,2505894113692605609086530795665,305892030635161947978446995,309521760167585556402059412,499301269460948690666633365,1742394607749465657666584266939680467466392,4314012766534033373146649879653290993567058200477255515677203331561703,3783299521305122719464814524659,3451291182176098257305221086930297697309659613484225929122161106368758,6277847101230016392560488014136239391237184506184787573110,31731660751601301830009,305895129976396709213682042,28272141497434605675617250886846174826993742073784073462655605675987843451,43403142080093558561654476182724075361360626303638354145387334190216001916,2015940294826347314223218363550499028205878407943481389560329805944701505648212353,56522081381075565870737420660803772017861931874528116562072924771742602677374187418463529947204788246508145785218,309521760131561158234913155,212686865157380271538707378892490717572,766317930808404548933959033601647303234158977340422533,766325603959642148988158593165311906572798456352749961,93544669288135320914789917467173681978084355750283,34535655960184314313100,19311171596153290128352622249687439,421296576962244648127425297962977779438755918364800458084247157139,766331816322898932263203443869984354771599558677117334,249914985616125778837641376060657121687,37193104045675904547225,298638475717465376837384606,28272896438476485359173410348886493186561770528843879868306302746764786081,28272141497434605675617251618935119884753658084264218583200172776401156516,2515792794171035066521210894757,421298785815425656337031148249614529030304002296712857166472821176,1344937493161999496102635898951181157611962,421298785815425656337031148249614529030304002296712843972333287889,766331449966180580905390428623627707985765659898558931,742384379816773679969912244670117697382854533730580954,1897361964515497199079017692776735711428867226607792647105890821408219536024189425,3451281308144638749725377722533301881950544928200564921757739011324415]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2432076300414942891235676851762556873792032136820587761255677377291032140553467230917204227118287767825176884191463715619149129761678065607568975022491133226685835723805368665842630611775481173078917073550300283013159473011166023263277956607773665606283657856800229303819245242176881615700103420311258765933378085237897860985031130190968615276449029645432208098187764486340512858994624835904879387028990710579338317879194888763670404628310712275151816936802888540359813467407329207567658738131396790499188386387204574886964152304450305308611244502423889866367240839246535063048391292745739584780647884994126838527266320990227937042740474324513563152948523545329089115962527911554947601613519272139367813611634959219444714259416978459157314068644953803375489534237309963316521947074644523485387177170670817855924191822602912255937973800791013846858273918152142105476623022285930065796365823306561396737369749219447714736397931816534432397472886169825732245756970083162706589135803410491447589442118965325117504210748327583219459634784949642177813504363951732159813286625050375694649713749862762986923956112017771938834852008374210776687910890137106222733301300241390653473121547104875535010500590889545250279814765197238025590720724536899300044248956362924300821997635289576615864241816639571140265113817648219297255570368004082482383891738112756818227439813299243483850711926493832966009846889299909808946075454818297161490605904152350090919320827614301830443043630230773784594213206866745720874751979257332462173911966036919761562872598332324677549631387401604236467586500936540942417071681936366938758331152535772606108180661938223966944573246669153583792685849004948814162653057436797289244414975131443224325138500088935036483309605134163493712705981568357806302376784660166432047253762040513120864271470740823538508566862046883354199544295845336996978059901111390656498001928819003177141342949951982356241776205767833215921583571819601296166811513259600418824592229558914809102369346921408248143995844523714874486535970575778953942525856489732218210850180524387361023091502053339519009437417541311848629872263361514713638957358709141546415570615997647654833876119491502483076220225424936414353558910200354502101919669266507248844914501514532505137429819676638197209919951034582876309272687596484716830060558442768617452597573291757150196292143870847596764160843793037217589432247649605708759202946445255438786489430645421576375226059680476585046879945494782748786521410779965873049036347134453079878571441366908369173566068783247308363673595940780022280735211729130973610035215596037439799783609076963421347106648898910272570131348803796621220434682645540733350267713213552609053766298662234506145454717808233422949138072469831528762248453503037884521918266032568005727696483545718784285981857608680387772820288117512746031623636722397327740827767175773660808780436992993335475212491870757592437743022947791682564486885688007830)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [309522350481401517523778064,19489294636438084837962030879078372925387523698689818394093919160486314960121580272198,18214418175914950135171134002676267082375197174398822508118183299745021311083372001867,275662538906157580147472978,305889669397868521534175889,3451189147636060263136871535514536348690950303290017271754398457150139,6277865080258051058716581464406327134530478274746804091815,23041728536385499426359923345767359,421298786403993744171073452736916664432597160566358006301562518474,3451189147636060263136871535514540336374937649575155209842179033021389,3451189147636060263136871535514540336942894659052843704305342586567632,51428099097976665939768814872553619693469704831947636024294354,6277862087104169795770631180737579957450139559636443249622,1897362869141517935985454778107222075724982658250644038658969385713671957166439423]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 5545909841497589970681539027649268540044972546107165060499732426641196154304570993362629494863990998019342355589461989893735338760006319160499611603918666700790275867178044143622153488649451440703206516538917261795854717677885191290842826409683808711908833807957432160909691398208316921079699160817625425830938299896400402933684551392441839496747254802196732777095253358901377272031385121525038283746268252901642503744781614187511711995156338357355056528696285072020370127573889462376002414179795801193529756917038718708977229359818184517399907559040902186857990587482425256122536450660374748225043992891039166464013134255806762074361183490275855709837681197408961441472424499767993997734539775462566645366171685801329599823950596902897191166684178244253953682693677157354753737289542581203030977286659034437668402104754672024834032355769983181626939844508062986880249786491895957872104628581497432516884021635280816078152246569177249712350769312488108182910480819024974330446427037179130519230959374820834019613069021020816902824094074205939236789868364204372143735963250516235332796441919691899841435994360851335661510809391927906053344168591758149882894629704322359213985909955846038902490882278280259723668064849289238495835039798196713233678113919884052202264769137521290888400842833939822713732329316788891682197978627747410372509365040172796270585190804601536864644520342191246839193357666270791379694036884851504675026813197738136101272114668022185987106376924249449867081470351517222039352682003423238023484889173849332235235848327404051654587167341268008587094384444707807265488752415864163411885933927624919535947120613783576705614489915326652746734759494987166535619538120702239615433498130513821107501175529967650294537500488233436291935613487199408972244951503249670828424161236913800328351110718562595244572982405789039124269757883574829403356279846895091597089536160336133865857997248461033997812195025611167069051506383941986792396276934526280670480381897130429598180420763898509598248537612417265358868246457479178204822508132717513301043828518579920994697056283219364560652300600478993052830902534585319268505308748857675540231586034578079336494168769510776979652906605794547035052418624715515166991585245833760670526365595888453936653408163402498237271800022215666360226079879539393873406102329470644771751023567099779755605252283235317206842988937255527881676413668380538387133132361864614791788960736515740551448320905386141048365419101644306299112233203754342999323949230728073573157328687404979511237655091007828154618400333253257120281923962310143510939331621620869128193188138039763990503852290136845803849511555358356160710448381133752964621019833013623043763856216463463062576334076989563286381561167652022114861748160294856267108573849977823960710786113877683416777017537898561191502803565492311533690385745658564237739690046)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [766338759927525437155086038714297163110734783751404558,15542774159278860707255306280541362464840886153509300683255198612902028548284443573506,28477513313932414715351006578982166,51428074512195305667651203605411932823634360976903720836283704,231605383146984289694656525262316502106794326243449681428691084210061607976280,51428099097973377293454099221549591051446146610347372430245217,3763488851832612072969928621410,2831116603057053330005158098011667381060844635722651871267129392823892170255908222,12668358732485869145378904418222855286157393282,421298785594728338058543516425107705601831999594870462249446587880,45610191101397032703526503356848847473302805857054305631458550185357884907,10714353034958052391413808885142111354443694035576386203281670782369600065550217558793754095140347,2727391323061710660826368816016536138572260335342285856435464665283322343215676927]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1357998784398858383047944224327519363412537305371699778757960048716284043644350068836335692624962785047039135301784870199893911951406093176898576522605914896010664937422421127368266530200334316797444088374809767781125209476117430297507796052588687217438451653716227033258234556641988803910378915866585876213604869927186847507841452026608983270773484595580454137056333263927349136843455075587966676263218173519404026694113497683174782070042793321338461907566220210035788780913219575932249931590147712318236409630965686402638594505095515078346533393325851158347726783885217856368116240232480621231727263607076557801366732171312817668979684439891647894095799158122208837345748032532440021685642180116973829373822643086827399725801307533836157003228952693707369531835568751235192073388521018353831560290805950929472613168320662089985666228874995614543553094521042780104073288821646056432450202678802881926576092990110401721452183077490811136031487984842802082839471163948712575791250262514042792428579186041261570575501332788814593378787150939383415423997710276985259423627503996708798326261146698013351097624890547671465107056381535403210321487640809858700241747637282998785220961515575958502666757788830920156521047804450980009494531786741316966558028192620328789832754692308404555488457320932063870060299184309985974674250878307861252031295653594435166736979514455267048214512495027181561209617673558958576760463448202698967914166330541568175122176561031221798171735253295179774205337328589295200190884024423009763047730572102612572155390686122847725436143434999496051895528306425464548408613659683035580041494873148516969362104994757986194411891607716808415855990985221074623160351017857642275859032446777925336241790084403617389829356103308929362085968949203072619372763120755636693774568404896562561191663438093571439440017389404693576273001114354792676061801623523576643752052163516938544865184162700374005106065932280422006364411710268470649311267562199911154804835303218637297168927189938292115329194456784093364773048045572976951990844081410405910438969961318826045065360874144523660271023290615289560842293585285380720252163015539334639835518038165888549815068457596220299428599810769915459017830623457063728666784140389203386097949866683832982721489762602001874754668171280099840000778023888947179523893039501696983823374197612402477236218584568700277364573989789108012783698240027558276081281739182011700049932420300775400056394398070917114872258890661392659847104780190374889184683305756157926263790338547981586201848899417162259661065512004366984507035024482961829037252130256922250536007686285006595506117149306044644283568011643912571791292580308918478139986628239090369828477711136694962060358868234248998735740159958227800038555182547207481623519922031836640559071042921301016)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [8544730458011725015270524210865734778102384572071272696221482507002587875117941692607753085337100,51426725805370403184201944275890648832921832144945516343738024,93544669288135320914789921093951086778776351424180,2060143812332185978638172569270,25074467701587055916855483861195989785638822125637259439768325504346279634518043147967,6277862089294950261023759360565314558230846866308350623439,766338026723548569968522345198121375747085632617594667,766317930808404548933958974180520546190197704197160748,421294366515106625835285776029353767721587713593496751559720845103,423142632894703492829921072,3723869935314923277035865161525,6277676489182450064866992159875779466193151191364589076278,1897311298740095301178626254948896785258897237530051116284672725682493163597250422,6277862087102697805027404983259789731583070297732186128257,766333278002964002825849572748764473210681739823038338,28272141497434605675617250886221694058441482808001572304052219638226009987,51428123567027525776492614718708446084540869012996708411654020,6277832135453339348874136801508614548070198299824229728141,28272141497434605675617251618935119886082885971077769559085035086446608270,309522350535418324773158800,249920014593915945603416079047754301330,6277832135453339348875466110752894630021347523769652232085,3169280050826692269940902641566,766340220581690890382866167071014031846650152138063793,224882634860184712925429682,37191987065005772914656,309522350535400732587114467,3451278012113622021685670313894480721860290282590646349966613400010749,3451292827882945169508035771890859296576276865781145582651765951840255]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 15938884994021523402890619696236827212852589133448145737452442841995653252713252085159944521807109379911477950935896903048940482200295686316164163766418784133946924477402500934137917288403739349943271304177130970670074393504448757151235577234587930804585597241056775261376730057253785026219503875962753564039789548557529945908564418606919387446539203307342251650868049061010420898705123862895268053564214579467332872999384047799338812783297731535801311767169660266379213647167311609224088471393415774074552835094651842345892575905668108466216233122825827249449631738501023249006205575651950801189963717172091136173131168210118638800225478319822799386332375852630680677192052162413937304933750957541240971176342909171218590766467512585507754684034180677294284810583103451040204499613402642971978973419651358279827630261977312111252496154210605500712798311291512629487806958534864489704481204615429902457773926410461298318936320791953374231836425501289686385337245273594686452496023109825631307438514091124355566783117220250436680634975185495745583555826140724943803461490693284778817805107339913340909442753563569027491109279310320249034856665935392952942511490195263339561672715093738397448152164916799297335425331524456982064122009046931159580549281353594921931790123321896386117536604189241464771493864148030523678195903453334991674869827972665291236431675352010275013099193853305931138139384048387978145664094825950199325604759536057313194456381764395211724647557245745462569486620417740852567310500896126923120385313695730092052070106563712904827771404166575210646337712705503632981489096250019931001152739901091864819955010842534927268693386789388951024824971170463276536721966115069331247608576196970289130118903591384175984693547096568893619600940273522169670697313410829855541449630096726105288590927186136826097364436441893226518348804097747458797680413867320370678740807331426315971779691340234755915028418184005949827571458482772303584279428201354535096555282142982117302732481140078749393128225558643165495256417020850979651767004168918151481357627650715667236462547051495543131784775829249177006546784247791641598175192972702884539492293508710201295121329562565273419272728754177474092211553938185063636580768741676655072759068407164449251219736919724282020415136472143052551509983744575771984231783909126424998966352183451965932457102821570515736260219951555933687061070888770224532093171700118570381210650246036888884443217310492235997015223282103027812549121126595265533409404275052915728417443161841794000987741630162719880089220038166733224875181808979312313887827107022599629787068672919384442989826698767394945627679386223032876395150738285528293763121608291388743669874651355097129587502078695639181582804154482573269096128947989974044971307107863274489989711740709567795355698817812205967630166204143317981042552040123627006719341802446628094870581073)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [51427657673417325780125566762100410853693245179234645781528617,8544974931177154345559426646072276968196837278499758965004681938451357379879849856630804721188913,1715311622304676056632847083934089610519324990083347990698048059860110869240853259187683344448,6277859095410005925427423231706463510776896193692026814568,29856974723799011426673701659525248,2831116603057053330005158098011667381060844639046289857338466631139962540952666241,766317930808404548933958974180526302637198213636702338,766340220849457727771493476042924898172994114647507076,6277859090295240887386880881992896197867815953565473849477,766336930597331463485774671722765457766200789829959815,19064335816263706603698398586911580554024447199042256597262559670543836799224240029873,51427755765104927940747988444971279014582905901515523233169586,333675923362465486624964788,51427633117563499197293111031780180046571727280977532897476790,766340221295314736736008376795015425733300245465678007,6277865082452846088231662027461695487052970574423258317069,51428123567030448913691531096893278468994959592852928029016334,3109815400085126236027799716111,6277859087371746854770584276774442114123607344564340539681,766340218976004566322899650722951860662578927977120034,28272141497434605675617250887961293759340226474268706986666715062851092778,3644650234838872595242509943087,3644650234838872560057064112433,6277847115115664762193740761919824194515311492550599393587,379627944756829161560719668,3451235222969015924642745334526443444343495492659344739012431226093877,766317930808404548933958954329958588172029851050393912,272037975092747905303888187,421287737748542512589950144057134767557903461418881740156454584637,3451281307541816285809977881573242255113455711180408876807028280148290,680641837828534723941344348956077952319814,122303661810086901448356766668005622088,28883349732136902022829512596799817,1938474340558704874062212580968800921469258,421298987369239191018599989615730387203830052679255619968959791438,3451281303726025069516032410390806523051210743116005025905294217331130,21156292792297800421743729980927983947800856954004800309403992764140555756550054484303646042396837870688928054797914589544959]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 3975898932385901080462962391016184160462675674116353796132335092512127543830896639355695079728957876989775856035148462576114690524111934359829951450869456555073263383627014719016772501270018557895070762476881940209432038886783433042279355997129086099548791257823468526132544215813563727025934502796460686600317308251404886359459571581952085000641917362679503115669293554072754891847891857994709589060951002811000268381779236233162684464977993258205189843161190476947824751501143123917680378694888790912609039525853596883754732636202016509030828736949452821850071466395928131644268463677268948757910948448235469355919730826175975648473055709337235028712825472354727202497185259312802640392605670592574069269559722543443866514762625252963896496815921450437549429773523150552732929620568635362896473499674638368002048778582797847074377794387610490068462720345889319112922916885738812407285524659908429723199594111122961219247454376873126098812012975438560627224149099422745381822125047283736135851268711690175154633390010485629606723414343770948624789344763170988860240997901353766823940879001893561489369015851400703644869970630454554525749797626770340969158016659101946485337798954896253496841951916752980709730462209990355285483837253087498985748657192881250365425145370668668305123904304172366032452595034110219341883629026439134027333808013005389218119227543724340679592207769021560896786262303465666726908233363320069549384005502517204451213091268657694703398101247912888081644955074104648638471184459595713275525294306304569532898319493890595163033352370773659870977264208414098255690048458797158641771283263795286254408155753878173918418829840062036925163860715229866407140512307729588551255825014445056579515139111613057456921342782640525558750693104367137012028050186505214052573301208025253425333676008859761489543038925345072636057482570873024872030577992110447432586980275882563231282375404986340325845130189527003482253943045032316685331282659367523387364726703207905527998982766436595640369305773711349835146637837068475010615307394851459328304922182000143610139234969295982597551557186709940998602454680247230050207309340226283600219403636621818830491189015897639975793338384338156033128327661113377936832220736428021052256967403412921576778507695111412117183725863347809106879771266982071185962154676856927357356461466727911635561344748893212666114378609734699557613181060963706122950288956820835852219099902981481176429942008004913088669847543932459750072488963996510618089942713751529718667011746758366337312954375699757248163121067643632532290684160557582231321548607519526251762490951603058931954816086281720924983696340420223053672545166907477419147694775635459628468753960334305084414039480086180449834830934195925928007572360885268350966508151065233726452324896941697787410591793071026666937270603285005140123948682637404788549968529194451596414565615509880291855772695798427526127814568)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1938474340558704874062212580944608443417126,1938474340558784110688535874320283033813554,51426725808363558537455627469871832772659459221855042467545879,421295170670767576486856776735302611692657454175595599927618847575,51427534974988601875742341494880722275240013503801177108923229,766331449966180580905390428613955710538455364842832764,421295169984128756061219032507109615407150432276772933205488845746,28272896471389991248941581546321403510478075588516633987045298293481686015]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 29916702802896228859608725263264742616649998221962747214173543587209575740968294241247180217299800516922315327467763378383765789361392526428907163805182106169957960856045365578865648548271457462657916153185313259438371889381964531197545187335934117973328101829184475393208225599878676112179064734967216297553013314870519773973232133018938381752698679458048616446504678599630999316945804632129571723365443396060525445206701353213627320237454092500179511220294911221212843855537214581099527054952464260335770705906848266262636889129570675218939610521502654942590954518462570321455235953929017490961941997917431328197178436504822346512928916180586727685016181559688372170481387579700830740697112761452946705158959993691019856943796721619979885482276151957186881101030157385689813470891368161427934931665959188271664659618089013497279023765241561255480266804815089126553582542409719168144486040095920511689307051829116317841613089883376926241787580985266315410792950649608552023473682644670591563788098788181516484564118548328427864112246156800244499212114210215533754930472757672135518847078193671661357361946307181157412286016814550613436630511593080052184967376904000495678323189527455167089278880759908815678959590211832003697481149975642414636927825654305041507916809564741684577979541576822974058270649530766295510362558556039029740834234365093453055039325256086785748712348061279859117097243852306544278052971648234856298856109154189849004474652664699874996258656194158300671561524184219342233277653009472565172733006585487852950380564633245201800079428534243629460802358574283264173912334605720185522292374910857037743501469023801500689812414961241567879519067872795114767656630355720180702021930590218149844687516485238675680695939971366789595782560253316085363812675048037617746408481792948683669095998237803943555519816564470681056645620416936771273610577936739042962071216101706228189313179528582018384999723668335986547576128774570117889338371130060391228230935225866774770251165930368457355779512703701987275712615756490664163738182790020149174671460956404839430574128370986030080003890212664410892853022853481601889603229378324770214420557476376825397700988641177317144911534811471034164464265571317758110267127576405075584794039029880515588156398846176028277565649798657166990969531788609831047397138026552934846280235486031331746004745723061871051684006353243882959403656021889206959460084521696367841323062482927331623153314360922027491463309277708817072136285658506259464479563725985244729813062055706051563785619472759977917530440454797875866302657541411538692416068821620769979516527332303626055487344853337262297978033775662759791447568547258082764439454847810121238218096187285862384735994073745537616021054781560685873590241043602697227884980211444754599006444161516703432)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [51427633054703217203420843141323609403433855861107373810926595,90621665681318042849691900605645109167267173417990,421287737748542512589950127698322577831391667423498476008638792712,6277676489182450064866991916486841249830549852344204674126,93544669288135320914789913840395574466315566203983,421295170670767576486990602985230054727787328871853031687084852320,51427633138521432676618260208130264821759957502155249388110973,421295170670767576486856793069521000253922699148223422609757586558,51426725799382630931390397779860213422133212663922358656189638,6277847115115664647854877467968674035580927284720174384327,3451189147636060263136871446142770183095712327273987428080800784205000,27452034184856035378379,3783299521304600310704133358796,766338759303180794846418880967112847388645377663321294,37488251950855257375952,37488252021240913511634,766336930597331463485612402527907049324902792375321811,766333278315266992409080791992326566920980241860281557,6277847115116021595894988734830150427663648741967860614364,421296577035843346936215533123851380588375253847418872072523498719,6277790243337075895435758972381007497615096866333571433696,3451189147636060263136871446115547593255209882758399027892967229703395,28272990808160437323285513533915118826341374688898566020218404884209485028,79549710867309201089391990562641439652651656124619688530855141,421299992245066042444666010209741038604441393917949235756767921386,17039479116329450884118891165019729992589755627,37635519740046482916588,421299991705600671103575252802703480211983532765278708049370170608,93547211720096582461429354143079805588874353460465,93547390322060814052875041383729760656464891102451,1045471064151890088379355936745322515875063,3451189147636060263136871446142770183095712327273397060212848040625409,6277790244798934344689838380554956901823742259773599663364,307095495731968244316554534,766340584351413899048629201644156203026888827411383618,10385792145795528820441601459144003,766340587027535992638065628785936688238742186333848900,6277787238123040543537818893554833585807073765514479420744,51427633138521432676618258878821119591388848755985098764207435,6277862088932027966332637761210119773650184034040793023821,25475914766627096899858909533488462,766338757474367235419981447038115160063132870800328015,28272141497434605675617250886221661388013622565000321600595411930408174941,189495695846287989521907891849816835815819944745550724595807416971019435816973233272931691,25151356591633120091309050243630445,766317930808404548933958954367436912902368158437623150,766340221607590507717732167593077281549816964897326447,766325603959631257293717613880670065448886344172717425,766317930808404548933958954367435288363899575551673714,421300192548348247078963227193284107606294885583194822675077547380,309521759861268213973435766,11240795257080253216622001382371385573181801849,2379064286674570903071536972543746694770363519629674210917204189767302212420945277,51427216215916101681651369670445446648949439205481007371044246,1043087760153342632817610151190762698560639530941278720473665375643574282894801468319433803182,15543218806329727909710845446621883102735003887289233232153636194471852004755488163253,9342763354077784230398475764596754913126232593650082956734,139587412920971526744002568364074438639161967625666,960894951115754304179377935575680206381321299828721096,25074467701587055916855483861146863126459869244503672021269914782625919514603277829585,345595288459112955322895275636189865852153886602330293967455538318442847552978,70000534793190119555686498208240984891656721537123318004478099503488923711990768691562860652849317360,100624014069471452723986254300796612622837501977048708880326798029396816637915518347619063831750231544,3070196483124643542324197967353,232141209400158472938440187,766340587027535992638065628785936688004445054547805695]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 277581821201848631435948348695979987349262577114529942612324535755963649085598855326430999437922004502330525702801187666550269907246449374500446640252913430518832370781120400517121520280006184261281815397630634867101665065008250948674046503750040560974942874854904028807567891678193116097759477028589839630932407039667498032833329860567556407638508390086442204392505816685843152948483872706889511284030522331549728440567624907808817204475672603713157347583048651626135744270242933873796708996417326193672830596143804199433453277301665300067049973815750041986695458025529503720681121755010643403298681862152951608547335520590273047446484551568791573342299430239079009716814722017090783281490034549706400453626832823135550510642072538027655820886994806118357003625223032621287962545583050202809700870534355850560330187404563155949928981609135270089238421663043567227860622989978118852733793731912006326113350782461942018800972109461714200759806834810285446875393995812499300950422389323053009504666996860392645263294726505404404152932890234347885906072309252011193199143491172763661018616791512277923865476685357099942003480827210990328604732446277651974052179674316677725403032803579134384363266586352758046259684432104633912016264264881063945489308004879475302139747536390862446898365296081349947319909255517840277553909254800785820086865916582981985780886716812544620946261202596807036081710356632642739155619278511642745071978478208171778844280401562201324841864698787692764231999086481697738478367816903394025097825431298458600964283025924558747906835506936279098043238395035660045870603188502414597009140756912962845935118391721101160482017241657788291980875013661454843913078325223996464759768172125545232621700007381476612437560912348932700039796553127555584084600055421582399877999648195870242449367630980149710279193732510583730887366941409891811756484398679196164480663667912677102975782545572190892343180181910678406029555092473560475146780170462458426840888327117186125384352359444498999959862706353820753172958012708588636809411408750639981924698043821091495435093400449450828239586178140947982808195463831535988931217950582731332677937084086322204025258090861077967611316534129243077246496445170241374317379483755186340884962706518721927423531695716396485415082079430728687339444192439982032825530641717781767507326451089547267845757501746479735306064469259304858857507099048513836588880118221945066562614037717107670729281116378766623917460845172242499586897005547632415405966814756152498307400073116327637322613851415646608330659530469760798016114121431601633324700090463777541418419565753768911579758832771901216245882755790088965226507126595416920940158545925949516528994469867090910593125390869665628651533017484173698502724297639121779316074870285322027238236863458861857330916791968584792902815437681215302107539908042145906703816212849538475073370932405822192870540099931835312608597573996713254816211907993978906032021072835542158840349737643276943744017921700080296239712942731543004114473669369797139764965751954886543627835785619412849310114651592)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [18499786111760451003080585176008198,6277856097504950691036198054047071267038371887805101262420,11419337354218471578061304197283288654244234920,51427633138521432676618260872744262726308923235794530996602537,1238076657496366618994812569259,189996297810743232793825852257934119580019954227003268867109456200380090288814375360579244,6277676489182450064866991835357200415600476774304609945272,46493614581128873732423652360101166931094269838712360084150779905091847866,766317930808404548933958964277002003857436093180757691,766340218976015458017178360818780660961697018223543996,236630168525242201011784164345737692861,286549955661304589926713022,37192905966452840253119,93547479214700101534955902412764260815817772648144,285340734711847585269073618,28336793219106019395284,6277865071854416644063889684735139346411850887535936161541,127326405912812426913835469050194841285033755971582131613915892070858602980198980680664854,421300393906002345222056287237582669850946243644192324043735844853,421299992220546113059927051001831101902451260872596298610148394998,69998431912032051325096132522958267702646187836504764645680122261932776006995174811440267069611788287]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 14345712233728892407803473605653480343980016162729706116229499472590286782682433961105414943301150918973791481750869902865947432690780850522159907519331674270559501266504716513688419681117237810649835369598602265671732659982315658163733641817126584174197632036631443805370182486614430257525845466232463436437949105882827090318847955630864079191458923779093410511946001378350515340798295251803156655274509888472279797503457835310254741070350617013749526505309492704538094623469890235665680875344743221645742009583099472918704318426952345745502796845029688306559172239329946240375667322229981491514089816147706737477775520189134353545911034900944047852883647658714633416176347882716331964586189810563817618266021524555839784196604672211764431206703636990117466119180019673999618496721969616226674104695166759859819316855451884314104723696047442518604138321404749512286874520182934092236462609024966156253554151708688894451100461390534421409812355594224832442650608700802029984320943319233213835377257981599281189048691838100740196741265796219259679637770588605596953247339373388512220949888938904268255897857971833122333376655118837902207047393015156474444224833895392903531997323190789661494265501855137434824128139490145958383669002612419102923068107651218455328431402806362152734585339760022266837026969629767470998230633256139523669035533012248577583746853500886089222761094707790343043528096804882229365635968813023968452857585314117781304428746786460608167716708500283835368033845144252259298480837116255333947526760081771156324645257534653729219671223671509314957056019366558048859513220812240099469893545086233725153384077410014045712833114632917398998916250527107146234010243795601285396808011541559481653219749278510134016484715268193251575249446420639466898197482871577557410979608331634423790868391422381953414274527094393054899587833007725268401590145733436255579559300121377055202615322164292794122161082723278039117985868731614759779668055353948194313512446572625078378084306492961586618550966569190856210274632277033463151552548562597183867117718683272441313752192029003113389670635144961073554206624948367203471697430229167283536366973325434681706058451015927417218786291050613710926875499206112456036790588218660282894660775878901357945402814642362864713485004611021338633443213791696742909697604534531582480768261449372836145263960434136728447786431808122141308048526374347864816777371742952156492299641843696775541183658839367797426290578639535135870571192726825108554828078096444443327893084629874316744788929327789511331539670412149611179317637463605511544845643644827040497089936405805247664847572365189734707943295123401353456664630581352709189549384305044889951134191185492309091003741045770727166553525649133947505168261768971073402104290744521642864301906117082959373980062330105742860461446633194987659289407432793327670707462342206)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [766340218976004566322899650722946105044269338618775842,51428000964381965607225518641872300974845192996690621826877784,766340951154103594246080283781144939747540389128849849,51427804804961504898367345942746310966645009565938696850786747,421300394004153895565951262712752427105463703910525891658550364668,421300394004153895565951262712752427105463702138773754060815485437,12550231740462201935591267902229323393198607599871257439270207037108234170173095699136502848866815]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 13660370436852036183347002934280158571110145573290652493411125816886234009597508014149827683842746659883938277973191671744253802571175101039035785475511348831179404501374967505528938944035344018912228234431134895174223401003165742370981452209249789454598970841184344345420280259853362782896677944401846341701634560308891465560470365281298346596702877438949434852280198268453774955475341910814527064566774168721220159418929504536004831245516070147121315811443075818154913993697036594274065305233908479326315075176801588201075626579718187556928167784188736428562394469670385490185588748851920657782259205606058359617500940762014841378219038242451065008190223677542674143814600291473993896668572660406822129727372442380459852821950393985629403286466374188192693093591533674630798103744411978849745311063265155124194704987622667817256784230775959256832098212402290659195249167389563042590329086510535771472882941164591863249112595859307619020207566877153325546087571290667263468871642628395743091618075802751340379705391146929284090362810359511342524156733376465873875018820165147959143604153319350914770290637166909657842332241121482944379175605075987494493569714660781226787578664529470651085422773034234110165686197751988958107807919264359228450111290488701671299344817544610746615786396630182115053794096690536274897241615147320316956873933103468546811542113107367606223956602171161876155901770241200728757271504535512053966392506325006368887866832835921107810573862166272378878770588960516129139633997549214780304312599699250284187947899379525014149104211583227879224118906915692315723518070177623294865892269136368588528006292486632059770684266578881998858312360663121400470305911936131203400048865067210185426103271337634495628836400256345778446742524879947478487867672904267569560417850838077018449325997895517676690019751906247920660663235775785067578417701691749671423369716887957568857374668145571748682999786610925470728421562299619800242053257416917136453784285004391295656685165926671805838479337908454523452864923456363298837798366345918128479326091993405506403043367928541953207173631618622907585886110586584978835340752335442300592176814641587689297927163331808514078490114065048397193947392151506186455452298550862850228249585819986694977933099002396307175890198466716213130713112475931565693433665076910933699277778729359124328666208722980009696864564117008068898838494158868369840344808321735443096590873447656076067402667689684148824162962806040625395314190086856955917653944392929282653887503229692694689314343999575592140067491159777969171725355123426426726290953051118195965308296084588096248585076615925022039318508928316877141011605240186071532099445232535836961908995469163467663637643604138715787535573406684594377042588277124784586197570572025877865012168759789515029)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [93547479214700101534955902413059913124155390970506,345595288459112955322895275636189865852147904346103293999781222664506073959135,2831116603057053330005158098011667381060844635721029030876975051459696963265579807,766340584351413899048629201644154283484520304770042719,93544669288135320914789911416049816660571644513185,6277676489182450064866991753910634836743244541895807814565,3451287879114801151405799261389486801901051220520003179100573539781614,3451287879114801151405799261389486801576453427818286441054453846264816,127326405912812426913835465753360404586695944316029283336290987305091331290399468415863807]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 102376538290674459429401313345971921740057388276374846276439979131771605869037367702512113066321225578292493572887166470242475951038065159485052969261768522921769082925415885490553795019167600571208941992423614506701737366314430536317504419054607402150698450709622097406358469965615259304405868037666955693960712452149805335627902671045259156899331638955610623738394115003154656410107457674517863817026490791710615608369838331590064921411496773821073964410105372650803209091232070511993678186791719155975029309954380959968690198429538675057725598631282204631827409453014469346735803656267712730428445379514084890860311876026862492157992511690498137918146741693684338719207902662269716241400450075100145857184223812632428725116920625483126923020337637693510990283847704904906061171665931848785023190424722984424379861748462404909888841736331607795340139244811125556378679946214023817898635567098268367865364878299819569715078796611961145036695971013988376227211019064284186153595838193195763069423557315216497213855225239432223465362116780730417715724587308775252852697449956851375279251004117111321244410614076247366861059580508752621174481267985133450383661443527318005500251296833700068445759919543958931132172631414373586778279989261076647796578253049131785286950962092701738223042738457555232612319017798354867058118607494448485989348670848857363964401126783893210956140807462320638929401639581243959084956333377833000925826684404531963197116505736273332361571893366356643480879125803236640697852904729414637560043801919381557764794796995414248355184409192175386483825143287598576851536824759194294267032474058769797644629337841280764823626891862739617816497661015377610954880672008269912795225611968415841915576639458377550015155753750981699674599658355400771386384913652870893522828387555843040143880282261368542019428438446202541967785940819233109395366761989507661194750980804838099926256201892275550324289482831525912859486706374927636780015602055308254496682984311903489729806499678876832667699267280271803534942335960034691441102636871105665238907438382065608919349111237405295116577258822523411609769962420664686803141819417272375427143312092070012143250054206918228907487880638170403258377831475357683544003314357157041942587337787980572236418783607663279071940447929102956218660936540913007454496194458407585605014029068680895374612992553538719209992209845333235140706307626089700968667796448211022645434316289865987373717798700452341944910874306935100634091953372769355896504717930569149629671201156500229017555333789035712141523379160263603724052904656489759890351010257240527514990620266143438070519251060902626334760770249926250689171944136720101101746935476818524420382318529857591315447993860674864135176870883314936305629496032320130859815981559435562369435228504585)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [421299789931005999927465730150083838083063162575474419070808640526,2379064293300827090793186852876197668433075895561579992611046702504660978577165358,3451287879114801151405799261389486801819921582105395848866646983986235,51426725799382630931390396448035999868792498589002556979301439,6277676489182450064866991753910634836743244566086406130777,766331084590771248179660877692743251823154515080924250,11419027012711831166356190358404503238671092845,51428221709602788072017524670715625761217232304741427237375092,766339853600595233597170099802953345281201591550954613,51427534974988601875742341494880771797678321449325998130875510,766331451438062433774173206112803425233246575188528252,6277859085909085546018262451992983326711963254170190105726,93547434613209704473709619341327661475899232242838,3723869935610359491758892272791,93547390011719307412463336269891602567935976295577,766338392991020380401238471935830151768092829658926235,14006555826428095419675884380261888324557982876,69998431912032051325096132522958254224318961591909179359076404543192339655349353609254527441018899617,93547390011719307574732531128300043865933430934690,33507808469375222360948313726897320,421299991877267110078689486652359168849628319917737290163998182572,53515433216545377765776844674215679616946429233071593254945014301999069291646706661301715304110275945803083762870,766317930808404548933958974180522318140509080041835704,2794063134501112147469615382814884157185772313907145335796294952950773465289117051,766339853600595233597170099801739549647401827544878460,6277676489182450064866991916486824316013665305839568964997,6277676489182450064866991916486861799798235573197775064457,15542774159278860707255306280541362464840752321804886078456364772515136140207092682239]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 429391488966085136847087320232171259758270822895948139345003676942087033888680587927409142763045697363365594497139541069812673105519836178376612266011827318477963389458999650063383571224696713855084796385422795943239817746745233986865670633141979898390454475859064677699036345209144571353826903469626428714177132909258071814590137514768392838502984217629082042994103807447508657563375666733461444472036256760804388469684760923561261650051747086989873441898350673718815947810404065874422258949430838815765774735168661212035581005828565875488547680697222146429285405190019934962279527151380335050563676212641618989586855750047122774705806047341669209161097873013127552350550998709259280519880813128785303148482090399018777088248913401798264398031073092693827143111254452676511447418706262501085407203240434875081723618018030499744263198781794657926317461643185970430673517978023077612281821073875906914098837886232899382225572773172756458957717484880758339744143394754920546794182841945010869719072210612220375075911644378340612100379536025240261598523040576841689076428238185624947980912831622812614462973447454154001228050730411911468266113446059723729192695576489960735207746814054593195186338201533682186579876186194330224019958135227356128814243702803405836517336543109821407678774735729160995583233392267123405344394598946729394049894951493405883692385711613417507096159657009620677603490669129364448021202231720686914526292301884173783457879614173934680293419704691426094059923058196802437260543390655120738254014367832791185182825113260818392795019225260099209389892133856357474946304576879926342913640998591035234724309493183185466919934616688819631791169952385646093949993217424038823671075863080993097031275754603908652678297394897450849181940267340155679395715646203399417038575656374668512804896552013635167329416507150951784978226160214411539016075960206338627326212615260057864223314655947423814811559447985228654459273664527351381249383985961698577718961264849520331506500501842512111849440117443597296856998613242265099037722943886390956035877165681995612860480117490776344075286308593585600781257293701611031551228806282176488748561808365048989722442037221706381720617474555224798953983809015786126983090952026664540879279014078634631904254799163720042860781407505884786681037814212700046981825063513188862241895170487866225512639249538898206387094550666476291293182077943758016257602322860772473843756770281235325771059332321358591741017537261632550283691022552282857959904180970439660224380218611055259317907627060151645473460220959054356745316843114596119270777659079324203881690797586881039263983996715432099195232424722464110750840227420588865473283125622924443861613757728472056066772109184241498460297324850085681628687909357923746152553028015440698864921533634787598759941601676538821012287166471930802267972320553300310284500907354538594271784)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [93544669288135320914789911417083699011031741517539,93544669288135320914789911417083699033021974073083,2327189430696253247521777171253857606083430001328876113343707912541288269639307019,51428221643747523357233962766931874026132711856615769412751121,93544669288135320914789911416049780633973648805652,5837249752424575499415841094298919080457054851325426641838088419299099,4179213032394811152043819666447211794028291181939744712639163804176161,51427633138521432676634595090970465665013101668854786010926884,11419027012711831166356190358404474650026266423,51426725799382630931423071533224533100047633788423616574279607,51426725799382630931423071533224453813855794684820691010998200,766340218976004566322899650722947728591906417037561789,4179213021146097710685977288615744400629555048709753353055148522622913,34130252674736564418094683539139378627345093308824885768316891631002853847985578886892782590416592487156078404544650268987391]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 910555117555412508713314973716203140234019066179855663867939009452610535102477178427969513919669037429771558538232599118972369931584302752439452374222768252773784999181825125149497863984583717616732882438056047645350458294987895246274275439074132253726974068460153187814101261110270578548856597401268804996235039040129751228084002028506627179556293196432180639267308841230559594533808273753761903856703755578889129260241994402033854924612567584844823691404457593880221661415576791729726359417790931771652671384254642389185515945820422579809290689162909791852754042965539222728902387416880731643649658434978777256470288472849857053107400276593941075525345667291135754402441160794420506046970372298051736877095954589107079015576587783583701628263060261370227972884690938049412957496229213666522793768868767780070859122461676232846794343913581408058003146942761803783572604449275114368429330182909585314900630077752253022464351717789579018970462168327408883550392883051322675189988303100725399928843663173025960617660071015965755758305663249110659140297959336509270164339635740122827876854573077344437628533156752935511335411296299468797715856375093344115223479773632068782446017478486642752827004824278681521204405728469470499736308077583282846822699347232616780948936634860903532424071757830387462741933740139224565109177962560220579637665763994843313035433431883269077779442538696208756799452616691687822133082370516085074532091155474011838346697240077288086305768258351333341139180400481296960410382622147958005125578081309345399726293914927345977515616395938430278817365868918582299100631273596666914757273191814631576756380515812392171959116478491900264435361395275001223040437858641671032689827669201165699232540977876906206754388891482930901869798097260054327013231026092710220614893513123272896303076291336392151100411803832328097628441636861258498610906356803414826919327562134606334591785153767250973827419126763435130344873306071650517268299135979130545051679418108162043689025398744997543341266619626124965703607643386537695785309292938547606741079110730434425765030881840825157413294939574183993654079325138391054589208570614076155767587190867842555323443926214956997037731251162147149182627934572353667231376069619566188864258211126720058700781134734774533299071321071576846496582306607243912060520292339235257428500783448489655768303084653752341979121579434890791697799611248577712560672619016071531817220871014377546177026176398247329451141800616976342592212086407683959997624284146576808804396818418191993448352969018515133962844076031425230055802319927290257448556308096659499774284057753742681340331289843966445901582284335385494037594070647204426920833080037766813464444866771228818868582808760273232667720493411525339858230313321241321412214429051780653486778403731744191942812184594811414996139993024851112871789609832)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [1393924195887674702924339643359921221947891]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 500 s32 20480 (Replay.Compact.unpack 500 20480 3542710562645348435855103829729705087638178946971636846727183532990023424590081015584268885990246647420850175787203400400598638208212705926951611413115293728396559320689956662969608944156131796452168072078786355646023050017829952263638160375691921383594678423611359964916398969356819844699660128683298215962156583706760804689265878271488920704657703091969791528761416953035721332507933609017766886395517998103554916656619992441541899636674625727015200733513021169612201452837419308942123473366427757211508113438295963384297819096085609225137133262539694534675285321880068140268193066153609960673492114696380517295102989624589366798658659843187628385984852791811489377237494727168925384494040022850817642698360236342457498678176313169224599418771065298368859874068770988409267385483800049152691605010535987247991326008343479142749509966996577886080341746432442541341939410723045319292966258976944430689618024662951621936839764892036338562451913484855344031113016423625125396126382616555375751374552594959766770983916301142064548484350750635937439353493099324574945427556977018593409448934635914835437442642980670543087573117643028821517848015935819927080763664927732019895635933145132798753273699318644420953207410439938817766634498730470692709312204577842921674278698682998022167951788852799725643154325498675250734524885650175151422849474409587240249911400737923117366066782551875032318728671767126417828192190260471724408395161272883432414979407202849941827236567981231669718271664551645643291987649258955762895191246257346245105583765709511266747263182665207633943677481096368391650509820483406344118040741664253114573651328065270205574745727055288562911249802363096572693670268050833444024811525446415021688794046798840936848833413311411282585905959529695143855116228441682919146877834907616572517506132005486243242042867364125796587088395434139299811064839632881402717974843956038254030377033986181232523231505318589304713374124418959262888144735172570137599504963973470594814532847697724495516708335582351993268895654675026698882544981728908427289122278780927544293002715937264758335012260996132232012749690245586553036275413932046340518907717445234819680159542085436996934134669048873396320986205131577280788023613122186454508258458389430865680098890636834048884508965573350606884410488934521442779263333760898704404056803520956819595319439236858209508464805125221723631741055090226154766384471978343413512188698688040004139998096523319928773168406720423904633627024461264730607836332161436641450649428521296799608204865292178662815719218549910184074288641723719900239750265637296541355623753281867410286050084454391058784995497413852790164337272292441496215260679550767739054008360365243662078445514284689910938507574023234827435499241832320740389009212028260623393836025210605199427493950738608939875652543645502977289439113279661817272292)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195429955362180406726855279525750404564122894949729501012033536 := by
  have h := step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))) 20979
  rw [show get s33 20979 = 115792089237316195429955362180406726855279525750404564122894949729501012033536 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195429955362180406726855279525750404564122894949729501012033536 : Nat).testBit i → i=40 ∨ i=45 ∨ i=113 ∨ i=157 ∨ i=169 ∨ i=181 ∨ i=182 ∨ i=186 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195429955362180406726855279525750404564122894949729501012033536 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195429955362180406726855279525750404564122894949729501012033536 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195429955362180406726855279525750404564122894949729501012033536 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=113 ∨ i.val=157 ∨ i.val=169 ∨ i.val=181 ∨ i.val=182 ∨ i.val=186 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
