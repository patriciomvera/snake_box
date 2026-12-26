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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 1275125763) (leaf 2348867587)))) (.fork (.fork (.fork (leaf 2348900355) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 1089541))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (leaf 11545744547843)))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 78582687194285503361908741)) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 13745036271621) (leaf 40133852209157))) (.fork (.fork (leaf 79791760605864921497911300) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 92919001391241)))))) (.fork (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 1138699))) (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867)))) (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 1155085) (leaf 81000833945388945089052676)) (.fork (leaf 86321394720901) (.fork (leaf 112709673787525) (leaf 95118293082253)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112710479126669) (leaf 112710479093893)) (.fork (leaf 112711552966797) (leaf 7527046280383705464964))) (.fork (.fork (leaf 25840603766799) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)))) (.fork (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 1204243))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (leaf 85222151577731))) (.fork (.fork (leaf 98416291111043) (leaf 116008477155459)) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 46730922074131))) (.fork (.fork (leaf 46731190542357) (leaf 46730922074117)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657363) (leaf 99516071190675)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516339626131) (leaf 117108525670547)) (.fork (leaf 117110136283283) (leaf 86321931657349))) (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 117110136316053) (leaf 99516339626117)))) (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 17044108140563) (leaf 30238247673875))) (.fork (.fork (leaf 30238650343447) (leaf 47832447000599)) (.fork (leaf 30238650327059) (.fork (leaf 47832447049751) (leaf 87421443301523)))))) (.fork (.fork (.fork (.fork (leaf 118207768879251) (leaf 118208171548823)) (.fork (leaf 118208171532435) (leaf 7896026202252887867526))) (.fork (.fork (leaf 7896026205551489900678) (leaf 7896026205551422750854)) (.fork (leaf 1253401) (leaf 48929945346069)))) (.fork (.fork (.fork (leaf 31338296188951) (leaf 48929945346057)) (.fork (leaf 48932092846103) (leaf 84626873552489231146975240))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119309428072601) (leaf 6789122479188201341064)) (.fork (leaf 7969822190145161576596) (leaf 7969822190145161576584))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 50029859659795) (leaf 85232590957988797898440714)))) (.fork (.fork (.fork (leaf 87421711769747) (leaf 102815008792731)) (.fork (leaf 120407194837147) (leaf 102814874558611))) (.fork (.fork (leaf 120409073885339) (leaf 102815008776339)) (.fork (leaf 120409073901723) (leaf 120409073868947))))) (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 88521223397525)) (.fork (leaf 88521223397517) (leaf 121506572230805))) (.fork (.fork (leaf 121506572230797) (leaf 88521223348365)) (.fork (leaf 103914654638221) (leaf 121506572181645)))) (.fork (.fork (.fork (leaf 6936696433977169445004) (leaf 8117414157133615939732)) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316))) (.fork (.fork (leaf 8117414157133615890572) (leaf 1302559)) (.fork (leaf 86440483642843358226989070) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 105014166282391)) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (leaf 1318945)))) (.fork (.fork (.fork (leaf 18144022470681) (leaf 35736342749213)) (.fork (leaf 18144022437905) (leaf 35736342749209))) (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 35736342700049)))))) (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 87046201075363972919820304) (leaf 88521357631641))) (.fork (.fork (leaf 88521357631633) (leaf 123705863954589)) (.fork (leaf 123705863954585) (leaf 123705863954577)))) (.fork (.fork (.fork (leaf 88521223381137) (leaf 123705863938201)) (.fork (leaf 123705863938193) (leaf 123705863905425))) (.fork (.fork (leaf 1335331) (leaf 87650737709102135901454371)) (.fork (leaf 94019318472835) (.fork (leaf 94019452690563) (leaf 98417767637123)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 55528357404707))) (.fork (.fork (leaf 55528357404677) (leaf 88255274414891845003001860)) (.fork (leaf 99517145063587) (leaf 125905424130211)))) (.fork (.fork (.fork (leaf 99517413499043) (leaf 125906229436579)) (.fork (leaf 99517413531813) (leaf 99517145063557))) (.fork (.fork (leaf 125906229469349) (leaf 99517413499013)) (.fork (leaf 125906229436549) (leaf 1368103))))) (.fork (.fork (.fork (.fork (leaf 30239724199971) (leaf 56628540203047)) (.fork (leaf 88859811084653856798556166) (leaf 96218610196643))) (.fork (.fork (leaf 127005338443943) (leaf 8486322024707295297670)) (.fork (leaf 101716168335525) (leaf 101716705222823)))) (.fork (.fork (.fork (leaf 101716705222821) (leaf 101716168319113)) (.fork (leaf 128105521160357) (leaf 128104447385737))) (.fork (.fork (leaf 101716705222793) (leaf 128105521160329)) (.fork (leaf 6789194545579406164104) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (leaf 25841543503907))) (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 102815948431523) (leaf 129205167038635)))) (.fork (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 129205167022243) (leaf 8633859947400709554314))) (.fork (.fork (leaf 1417261) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)))))) (.fork (.fork (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 25841409253391) (leaf 91276186993368266130636814))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 105015105904807) (leaf 105015105904783)))) (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 1450033))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416622097) (.fork (leaf 35737416605713) (leaf 97318524526761)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 132503030849681) (leaf 132503030833321))) (.fork (.fork (leaf 132503030833297) (leaf 132503030800529)) (.fork (leaf 1466419) (leaf 63225878470707)))) (.fork (.fork (.fork (leaf 63225610002467) (leaf 63225610002451)) (.fork (leaf 133603213615283) (leaf 133602810945699))) (.fork (.fork (leaf 133602810945683) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 1482805))))) (.fork (.fork (.fork (.fork (leaf 103916265447589) (leaf 101716973625493)) (.fork (leaf 134702591025301) (leaf 134702859460773))) (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)))) (.fork (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 1515577)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (leaf 66524816023577))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 136901614182553)))) (.fork (.fork (.fork (leaf 1531963) (leaf 105016045559979)) (.fork (leaf 103916399583387) (leaf 105015911276715))) (.fork (.fork (leaf 105015911211163) (leaf 138001528610987)) (.fork (leaf 102816351084699) (.fork (leaf 138001260044443) (leaf 7010609527555859234970)))))) (.fork (.fork (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))) (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (.fork (leaf 68723570745373) (leaf 103916399665325)) (.fork (leaf 103916399665309) (leaf 139100906021045))) (.fork (.fork (leaf 139100906021021) (leaf 103915996946589)) (.fork (leaf 139100905971885) (.fork (leaf 139100905971869) (leaf 1564735)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 34638576148511) (leaf 34638307647519)))) (.fork (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 105015911243935) (leaf 140200551866543))) (.fork (.fork (leaf 140200551866527) (leaf 140200551768223)) (.fork (leaf 9371810785588483047582) (leaf 70922862567481))))) (.fork (.fork (.fork (.fork (leaf 35738221944865) (leaf 70922862567473)) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))) (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)))) (.fork (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 55531042086981) (leaf 55531042021381))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 125908377215173) (.fork (leaf 125908377247941) (leaf 125907840311429)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 5302198343) (leaf 4899528711)))) (.fork (.fork (.fork (leaf 5839118407) (leaf 6912925767)) (.fork (leaf 5839052807) (leaf 6912794631))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 13490512007)))))) (.fork (.fork (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 57730333745223)))) (.fork (.fork (.fork (leaf 48933166964745) (leaf 57729259986953)) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 8560262142083443753096)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 6107537483) (leaf 6107553867))) (.fork (.fork (leaf 7181262859) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (leaf 14698520779)))) (.fork (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 14698537163) (leaf 15772278987))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))))) (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 51132727140427)) (.fork (leaf 51132458688581) (leaf 59929625469003))) (.fork (.fork (leaf 51132458688525) (leaf 114912724082885)) (.fork (leaf 130306155323595) (leaf 121509793849541)))) (.fork (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 43435743043599) (leaf 114912858300615)) (.fork (leaf 122609439695047) (leaf 131405532717255))) (.fork (.fork (leaf 113813078204559) (leaf 1712209)) (.fork (leaf 53331750363153) (leaf 123709085556937)))) (.fork (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 1728595) (leaf 63227757764691)))))) (.fork (.fork (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (leaf 133605361344659)))) (.fork (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 51133264076869) (leaf 102762089264516544363790356))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785989) (leaf 119311307415701)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121510330671253) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 1761367)))) (.fork (.fork (.fork (leaf 52232775721031) (leaf 48934106488855)) (.fork (leaf 52232641372183) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 122609976631495)))))) (.fork (.fork (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 1777753) (leaf 66526426882133))) (.fork (.fork (leaf 48934106603545) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 53332287332377)))) (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 103971162662587912732344344) (leaf 103972048106303450790821912)) (.fork (leaf 123709622509781) (.fork (leaf 136903762043093) (leaf 136904298930391)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (leaf 123709622493337))) (.fork (.fork (leaf 136903762026697) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136903761928345)))) (.fork (.fork (.fork (leaf 9150562459341049888920) (leaf 9150593986187843141784)) (.fork (leaf 52233044189259) (leaf 51133398212635))) (.fork (.fork (leaf 52232909840411) (leaf 122610379350219)) (.fork (leaf 121510733439179) (.fork (leaf 121510733373595) (leaf 122610245066955)))))) (.fork (.fork (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725718605909) (leaf 68725987057749))) (.fork (.fork (leaf 68725987057741) (leaf 68725987057693)) (.fork (leaf 68725718556749) (leaf 68725718556701)))) (.fork (.fork (.fork (leaf 105181121531399715726917660) (leaf 123709890978005)) (.fork (leaf 139103322218715) (leaf 123709890977949))) (.fork (.fork (leaf 139103053766869) (leaf 121510733455517)) (.fork (leaf 139103053766813) (.fork (leaf 123709890928845) (leaf 139103322218709)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (leaf 139103053652125)))) (.fork (.fork (.fork (leaf 9298167940976811344076) (leaf 1826911)) (.fork (leaf 53332690034719) (leaf 69825498701911))) (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 105785658228184424664186958))))) (.fork (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 123710025195735)) (.fork (leaf 140202833862875) (leaf 123710025195679))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 122610245099679)))) (.fork (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 8265145767599913156766) (leaf 1843297))) (.fork (.fork (leaf 53332690051161) (leaf 53332690051105)) (.fork (leaf 53332690018337) (.fork (leaf 53332555800609) (leaf 106390194929471084095537184)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 123710025212113))) (.fork (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392)) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)))) (.fork (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 63228697403427) (leaf 133606166798563))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435250403) (.fork (leaf 133606166782115) (leaf 8634112179769926238370)))))) (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 57731139018789)) (.fork (leaf 107598678076771388835266596) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)))) (.fork (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (leaf 57731273252903))) (.fork (.fork (leaf 61029808136231) (leaf 135805324288199)) (.fork (leaf 128108608413863) (.fork (leaf 131407143297191) (leaf 9076870068535266394278)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 66527500755045)) (.fork (leaf 66527500738633) (leaf 108807456308923179341512744))) (.fork (.fork (leaf 132506789404901) (leaf 128108608659625)) (.fork (leaf 136905372803303) (leaf 132506789404841)))) (.fork (.fork (.fork (leaf 136904835915945) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 136904835899593))) (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136905372803273) (leaf 136905372803241))))) (.fork (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 1925227) (leaf 61030211084363))) (.fork (.fork (leaf 131407546245323) (leaf 130307900334283)) (.fork (leaf 130307900137643) (leaf 131407411765419)))) (.fork (.fork (.fork (leaf 129207851638955) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 68726792478821) (leaf 68726792478765)) (.fork (leaf 68726792429645) (.fork (leaf 68726792429613) (leaf 68726792233005)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 132507057873069) (leaf 139104127639781))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 139104396091597) (leaf 139104396091565)))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (.fork (leaf 1957999) (leaf 69826438324271)))))) (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 110621361578709332567834702)) (.fork (leaf 110620845065368920025317422) (leaf 132507192090855))) (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058031)))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 131407411994799)) (.fork (leaf 132507192107217) (leaf 132507192107185))) (.fork (.fork (leaf 132507192074449) (leaf 132507192074417)) (.fork (leaf 9445818464107210014928) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679251)))) (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718199347))))) (.fork (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275)))) (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 68727597867123)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 68727329415269) (leaf 68727329415253))) (.fork (.fork (leaf 64329148571733) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (.fork (leaf 2023543) (leaf 69827109511283)))))) (.fork (.fork (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 69826975260759) (leaf 69826975260727))) (.fork (.fork (leaf 65428660215863) (leaf 65428660084791)) (.fork (leaf 140204444672243) (leaf 136905775538407)))) (.fork (.fork (.fork (leaf 136905775538391) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 9372063017957162926262))) (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315)))) (.fork (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 69827243696235))) (.fork (.fork (leaf 69827243696219) (leaf 140204713140467)) (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 139105067229371)))))) (.fork (.fork (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 138005018665147))) (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 68727732019293) (leaf 70926889361469)))) (.fork (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 9445872513900345131228) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700)) (.fork (leaf 9445872510601273245884) (leaf 2089087))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)) (.fork (leaf 140204310388959) (leaf 140204310257855))) (.fork (.fork (leaf 140203773386943) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)))))) (.fork (.fork (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70927023841401) (leaf 70927023841377))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808609)) (.fork (leaf 70927023808577) (leaf 70927023611969)))) (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889394241) (leaf 70926620958785))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (.fork (leaf 3227907) (leaf 3252619)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3424517)) (.fork (leaf 3449251) (leaf 3482023)))) (.fork (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3178761) (leaf 3244301))) (.fork (.fork (leaf 3358995) (leaf 3178773)) (.fork (leaf 3375385) (leaf 3408153))))) (.fork (.fork (.fork (.fork (leaf 3424537) (leaf 3473689)) (.fork (leaf 3490073) (leaf 3522841))) (.fork (.fork (leaf 3195163) (leaf 3244315)) (.fork (leaf 3277083) (leaf 3359007)))) (.fork (.fork (.fork (leaf 3440927) (leaf 3473695)) (.fork (leaf 3490079) (leaf 3522847))) (.fork (.fork (leaf 3326241) (leaf 3359011)) (.fork (leaf 3178789) (.fork (leaf 3195173) (leaf 3211559)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326247) (leaf 3391789)) (.fork (leaf 3457325) (leaf 3359023))) (.fork (.fork (leaf 3440943) (leaf 3457327)) (.fork (leaf 3506479) (leaf 3359031)))) (.fork (.fork (.fork (leaf 3408183) (leaf 3424567)) (.fork (leaf 3473719) (leaf 3506487))) (.fork (.fork (leaf 3522871) (leaf 3350935)) (.fork (leaf 3375425) (.fork (leaf 3408193) (leaf 3440961)))))) (.fork (.fork (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3293511) (leaf 3342663)))) (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3342667))) (.fork (.fork (leaf 3391829) (leaf 3539285)) (.fork (leaf 3424599) (.fork (leaf 3178841) (leaf 3227993)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3178845) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3277151))) (.fork (.fork (leaf 3318163) (leaf 3375457)) (.fork (leaf 3408225) (leaf 3440993)))) (.fork (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (leaf 3391845))) (.fork (.fork (leaf 3178857) (leaf 3309929)) (.fork (leaf 3211631) (leaf 3244399))))) (.fork (.fork (.fork (.fork (leaf 3285391) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3506553) (leaf 3539321)))) (.fork (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869))) (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3539325)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023))) (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (.fork (leaf 90119) (leaf 1138695)) (.fork (leaf 1105931) (leaf 1138823))) (.fork (.fork (leaf 9663807495) (leaf 9664782352)) (.fork (leaf 10200743943) (.fork (leaf 10201653272) (leaf 10603446279)))))) (.fork (.fork (.fork (.fork (leaf 10604306462) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 12214255623))) (.fork (.fork (leaf 12214919222) (leaf 12885426183)) (.fork (leaf 12886007872) (leaf 1105999)))) (.fork (.fork (.fork (leaf 1695879) (leaf 14227767303)) (.fork (leaf 14228185172) (leaf 15033171975))) (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 15301927012) (.fork (leaf 16107044871) (leaf 16107233392)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (leaf 16912539772))) (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10603446283) (leaf 10604339230))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12214255627) (leaf 12214951990))))) (.fork (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 647179) (leaf 1138767))) (.fork (.fork (leaf 1695883) (leaf 14227767307)) (.fork (leaf 14228217940) (leaf 15033171979)))) (.fork (.fork (.fork (leaf 15033524320) (leaf 15301640203)) (.fork (leaf 15301959780) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 16912572540)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 86871082516496))) (.fork (.fork (leaf 95667175669776) (leaf 100065222246416)) (.fork (leaf 105562780467216) (leaf 13892714512)))) (.fork (.fork (.fork (leaf 116557896908816) (leaf 123154966773776)) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (.fork (leaf 139647641436176) (leaf 86871619387416)) (.fork (leaf 95667712540696) (.fork (leaf 100065759117336) (leaf 105563317338136)))))) (.fork (.fork (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (leaf 123155503644696))) (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 136349643374616) (leaf 138548666662936)))) (.fork (.fork (.fork (leaf 139648178307096) (leaf 95668115193886)) (.fork (leaf 100066161770526) (leaf 105563719991326))) (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (.fork (leaf 123155906297886) (leaf 125354929586206)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131951999451166) (leaf 136350046027806)) (.fork (leaf 138549069316126) (leaf 139648580960286))) (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677589550) (leaf 13892960302)))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (leaf 131953073193006))) (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 139649654702126) (.fork (leaf 105565330604086) (leaf 12214460470)))))) (.fork (.fork (.fork (.fork (leaf 13893025846) (leaf 116560447045686)) (.fork (leaf 123157516910646) (leaf 125356540198966))) (.fork (.fork (leaf 131953610063926) (leaf 136351656640566)) (.fork (leaf 138550679928886) (leaf 139650191573046)))) (.fork (.fork (.fork (leaf 12885549120) (leaf 13893107776)) (.fork (leaf 116561118134336) (leaf 123158187999296))) (.fork (.fork (leaf 125357211287616) (leaf 131954281152576)) (.fork (leaf 136352327729216) (.fork (leaf 138551351017536) (leaf 139650862661696)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (leaf 15034081376))) (.fork (.fork (leaf 15301640271) (leaf 15302516836)) (.fork (leaf 16107044943) (leaf 16107823216)))) (.fork (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 16912449615) (leaf 16913129596))) (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (.fork (leaf 125358553464916) (leaf 131955623329876)))))) (.fork (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 131956428636256))) (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 8] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩,⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 0 [4, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 7, 11] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 13] (by decide)),⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [1, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 0 [8, 14, 26] (by decide)),⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide)),(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [10, 15, 27] (by decide)),(m.upC 11 0 [10, 3, 43] (by decide))⟩,⟨(m.upC 11 0 [10, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [14, 8, 44] (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 13 (by decide)),(m.upC 13 1 [12, 15, 9] (by decide))⟩,⟨(m.upC 13 1 [12, 15, 5] (by decide)),(m.upC 13 1 [12, 9, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)),(m.upC 13 1 [15, 9, 5] (by decide))⟩,⟨(m.upC 13 1 [15, 5, 29] (by decide)),(m.upC 13 1 [9, 5, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 10, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.sepC 16 (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [17, 23, 27] (by decide)),(m.upC 19 1 [17, 27, 3] (by decide))⟩,⟨(m.upC 19 1 [17, 27, 51] (by decide)),(m.upC 19 1 [17, 3, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [23, 27, 3] (by decide)),(m.upC 19 1 [27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.sepC 21 (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [20, 18, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 30] (by decide)),(m.upC 22 1 [20, 30, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 7] (by decide)),⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 9, 57] (by decide)),(m.upC 25 1 [29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)),(m.upC 27 0 [26, 31, 59] (by decide))⟩,⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 28 (by decide)),(m.upC 28 1 [29, 30, 20] (by decide))⟩,⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [30, 24, 20] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [30, 20, 60] (by decide))⟩,⟨(m.upC 28 1 [24, 20, 12] (by decide)),⟨(m.upC 28 1 [20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 13] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 13, 61] (by decide)),(m.upC 29 1 [25, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 61] (by decide)),⟨(m.upC 29 1 [25, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),(m.upC 31 0 [29, 27, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 31 0 [29, 23, 15] (by decide)),(m.upC 31 0 [29, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 38] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [38, 42] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 44] (by decide)),(m.upC 36 0 [38, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 0 [52, 4] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 61, 13] (by decide)),⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩,⟨(m.upC 47 0 [46, 43, 15] (by decide)),⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 39] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 52, 56] (by decide)),⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.upC 55 1 [54, 51, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.upC 61 0 [60, 53, 45] (by decide)),(m.upC 61 0 [63, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [58, 54, 46] (by decide)),(m.upC 62 1 [58, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 1 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 3 0 (by decide)),(m.bitC 5 2 (by decide))⟩⟩,⟨⟨(m.bitC 8 0 (by decide)),(m.bitC 9 0 (by decide))⟩,⟨(m.bitC 11 0 (by decide)),(m.bitC 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 3 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩,⟨⟨(m.bitC 12 1 (by decide)),(m.bitC 12 2 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),(m.bitC 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 2 (by decide)),(m.bitC 14 3 (by decide))⟩,⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩⟩,⟨⟨(m.bitC 15 5 (by decide)),(m.bitC 16 0 (by decide))⟩,⟨(m.bitC 17 0 (by decide)),⟨(m.bitC 17 1 (by decide)),(m.bitC 18 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩⟩,⟨⟨(m.bitC 22 2 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 22 4 (by decide)),(m.bitC 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩,⟨(m.bitC 26 3 (by decide)),(m.bitC 26 4 (by decide))⟩⟩,⟨⟨(m.bitC 26 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 42 2 (by decide)),⟨(m.bitC 43 0 (by decide)),(m.bitC 43 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 45 0 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 51 0 (by decide)),(m.bitC 51 4 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 3 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩,⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩,⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩,⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩,⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),⟨(m.pairC 26 0 31 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩,⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 59 0 (by decide))⟩,⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩,⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩,⟨(m.pairC 31 0 59 0 (by decide)),⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩,⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,2952957953,5100441602,9395408899,5100507140,9395474437,9395605510,36243148807,37316890632,43759341577,39464439818,43759407115,39464570892,43759538189,43759800334,28589718409232,46181904453649,81366276542482,46182978195475,81369497767956,327692318838806,362876690927639,433245435105304,362878838411289,433247582588954,59379802542110,332092513292319,340888606314528,464033908625442,340889143185443,393666775060516,464035519238181,376077273894950,376077810765863,393671070552104,499224186818601,21208797226,19596021803,23356477484,27651706925,23354118190,27649085487,55572729905,57720213554,62015180851,53959954484,57720410165,62015377462,62015639607,57718050872,62013018169,230921334984763,195732665831484,230917037920317,459649822396478,477242008440895,477244156055617,512430675628098,477242006474819,24430153796,24430219333,28722958406,398961164933269543421546568,55572861001,58794086474,63089053771,55033827404,58794152013,63089119310,63089512527,63086891088,34536232497912903700562,204530908565587,204529834561620,239718501879893,204529832726614,459650896138327,521224621297752,486039175204953,521223547293786,450852653797467,521227842523228,486039173369949,521223545458782,21745864800,25503961186,29798928484,21206896742,56109797480,59867893866,64162861164,55570829422,32174977212080062009455,208931102888048,195736424386673,208930563919986,477245766996083,490440443531380,477245765030006,490439906529399,543218612277368,490439904563321,208932176760954,204533591281787,208931637792892,490441517404285,486042933760126,486042931925119,490440980271232,34536448719079703908481,244119770468482,230925091967107,244119231500420,512434432610438,244120844341384,525630184984713,521231601340554,521231599505547,525629646016652,516831405510797,552017925083278,31947657359,33021399184,31409672337,31408623762,33021464723,31946543252,31945494677,33020809366,33020285079,33019236504,22281818265,66311590042,67385331867,65774129308,65773605021,65772556446,67385397407,66311000224,66310475937,66309427362,67384742051,67384217764,67383169189,60941766822,56645750951,302267762492004626020765864,274910391472297,266113224183978,266113223659691,274909317206188,274909316681901,257312835670190,556419732115631,547622564827312,547622564303025,547622563254450,556418657849523,556418657325236,556418656276661,538822176313526,538822175264951,538817880297656,279308438048953,266113760596154,266113759547579,279307900129468,279307899080893,261711418069182,261707123101887,560817778692288,547623101763777,547623101239490,560817241297091,560817240772804,279309511921861,274910928015558,274910927491271,279308974526664,279308974002377,560818852565194,556420268658891,556420268134604,556420267086029,560818315169998,560818314645711,560818313597136,552017925607633,552013630640338,218839483159155665702949077,4107749085576597719,25962752060549764190518612958613721,2317670402008590994683928187100,3723878398533908715133967536350,33946116849130403926241,35421892403824187412708,374793864665728548109258984,2416686261896018120986900336873,2505885644570463920013420826858,305884946454854524398768370,309522645737434884140306675,295005647204103767823323382,25962752021863695240977312612389116,311907879299243541086212350,23909610725211147211007,2416152833,4026765571,6174249220,10469216517,36780085511,38390698249,40538181899,44833149197,3490025743,4026896657,7248122131,11543089429,37853958423,38390829337,41612054811,45907022109,129757137703198,120959970414879,120959969890592,411265941475617,398071264547106,398071264022819,411265404080420,411265403556133,31289353326164871090470,33650536567599693697319,33650680682787769553192,394124871286943072905269545,33945864629959086248234,191337842970923,200133935993132,186939257491757,472847183614254,481643276636463,468448598135088,481643813507377,472846644646194,481642737668403,222127925072180,508035851194677,516831944216886,503637265715511,516832481087800,508035312226617,25962752060549764190503219527389499,2525699939344351588937154597181,26714110299565811962176,2476177510334501902959153615169,37635807919851809476931,257527913381994995692802375,2079954478262363281442927645005,2079965361398734984301899256142,1393964740830427605026990220017624390766981,110876397959,20203726429766389912307142815322509,295012141304800008190693774,114094936463,3783414369405650210799482769808,473913975381508598435877265,2476177510334555939557612818834,494455678061052546466845076,115708039573,3723878398829110705291095970198,2367220645020199975997378335127,295012731600610359648588185,273243506387217992029409690,2060145022143449308805405741467,2476152119350389026202514690460,2139382855178826834701491671453,2436553755900015486631912182174,116243075487,3733781910583041524623104545185,291385511383846930658562467,36750364204313750999461,20771653705709708026163038458679718,461828554846805749273661864,19797493857452180284986300823703981,33650536567599694778798,3268312835528038054057002471856,291386101679666085457367474,102823137716,110339461557,116242747830,2416750342639168027681126224311,102286266808,113023685049,110874038714,101210362299,30550979072081988686270,102284431808,3773395991840173693419877044673,696981374102783336584288512231770890441154,30551231273664879989189,113021522374,83493360071,110337495496,304681923214942141158134218,484784271504135513069195724,3723878398533872666537954611661,102285480399,3819501137640591825,3070237586602510439716137669074,232141652212086051597980115,101211738581,3773396000105323967912179667414,696981373615926277934134157719443315626455,37783490022612003590618,267200943162201960253231580,2535609512110016986025940718048,2198811231504886504404969624033,162185370026511246986551563982979011042,27747218134252147839460,37783417958417406104038,3783299521305122794240196153831,3783298312084155274431668621801,105505985002,20771653705709708188292620749050349,32616671994013257273838,470277161668759962972721647,67797605706495997883648211980384342515,3070244840157428127491185906164,2535602259293131225968621687285,102283776502,3773371812585659403319760785911,309522645683402684265075192,302266581756288517379789305,3723877189608053071708579172859,309521760077484981921518077,309521760077451992008266238,20203666995344549328876346175328767]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 121782864477287042768282941109914187469651165200677262236725486330182091343035176683377068991782382165883437503878838121771521058710978555927640970712080587039359719206017233452861979515670364248012481279213549768671673384478162741710826716691950699700821570016034223736727224476560017227100307839845698546370797306523632979116047567371032233915104280225034071556119185366831415515043991329604737301148801127673219631661421206889713465141035573094547652663336167821651678700167014026714020550699211566326948013175107729298083207298413000268922589170143897916278426856349781579967132715009208749301365005216491418299865434929746611968971626974711835621506219232208745337824992304608878640125068672929880132450674064970730156802700409479737573970949342987737176827566528180940139186549733266652029689126275685405021736715075236429209455517698658099288880762586062759825155604671144264020231453269358781096678184633420861442592453900858833863813596168851269495908140132175443525009967629373615858564076733689338700242314071295846449658992473409963178818853905796643349378927166968387108439225359263697460725937383365329493099106466348478752296351947192692885887016421527654998594891519789431919957392512632856932534705175895871502493381846226532889494262434583145227791015842308891313951648310320887655401063819880862001184343836303516286849705895815767254636056836684110977321932491151154731089010507153249791059280587787092954484697725485748505558163073484680875267116999836572184518255397241468619230489210772406700144867012798617732860727417391662160395363203370721066440638539263595120889993861543500524740436379295168110818387416526169675380375423052769286298412341009047743645861767666118317862365549144481218451580920459428885898598215519072235980572461582008743541277625929947115632476031443890532796501323929045381171913989301234503299794981959548855669100655280208163935587686266883937291196660897433509870676660320715267153040122711540105184461736361933982777459227920087064930632098295226007931812102601603480002771704412840298686880781300765439823708846912112415455542608590731221277262842424451504405131023267954634903273108280566391729821982464413566080613507001758422838429959309834923990436527870756809314131277521145846410808736782402977571681900492662253975161337448779227536315624444305322069873082315010920345897636336463194727147731996192581115740065895286779115137829142470669800289005869935799823014982004023627930365859116746499570287677153832122879667894641148929235868894245728185832285879912582314697458042388213050159091212039948140324829209484195284684682729155618795151499259055078303389680378818221423914332839189248990132254435415338651416938176452040658566775768977498145081716120401576655367792614157637585884530888658377150932861867882597525228558577767715777200470410817798782694450860770821040065959984602693514325621553209643174052585833398839858142245962822047189752695098628815166279773577037390991966814657125079413538661855228002019554721108724918963286895572231004716368025372622300638480133723987652082797609310045459030424619380460291736250329571776085584938577661097567371708006872249792150898435920647835353512100047781205462756204343895607784687033645724203624161714931375885148170471491960288622511824510598830321227937863042998839554910432728928105078465067817431173273196495754284497575013269354648349042714486648653094369001790726088393605712359566346495751891556047847098404019016091514200020238356719786636306546418250659788583145446637326468660600833699511502396294128303044311287816137591943765805714584272506183358753502399282676083007072928615642863647176990784633173792548537551734953625926044194478614068226997149159371158790751461566169980857110219781820148826432907898645694972613353530118844342179744195774211002553380309791798255504336922039936016241090459037185486743549509526653938088116916142405720214253021898204217375615665623800129204768264122442536149463669646432280158983957856490485017326412395584737296728941710594310977669413637384163851589923395814400879166309028303649302557215437948605897234733791533612064837115648929885101290642755019919559323408327054254793918155383769830887576220950716558355376204980554139164842499762143973230388445186)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [170161387157184808187556202357419348483,102823268868,461828407236833154376339974,3763492480381354750471275680265,10304702164991478401066422056653322,111948763659,37192869928888724754957,301056475002715806500065807,309522645611327497235796497,309522645665370692764242450,10304702166201142054406405964435990,37783526058004213338648,111950074393,3783299521305122734857978090012,114095002141,3723878399419406515654096589343,1881880445346907620353327534624,32616672055589132177955,3179184781543543384335481311782,2535609513438380752900200043048,2535609513438380695726400180777,696981374102783336584288512231770889916973,301056916859763688808911406,302266581756288516842918447,37488324078818037895732,37193104116044647141947,2476152119350389026202514788924,23203690671332491853376231406244414,3070237586602492414317411734081,86177976909,70456386216624323759461067773664432721,2535602259293131199580342620754,115170382419,461828554846790351815905883,3783298311641415349487571767900,479948568225676996370371166,4288379048182891887777912722017,3733781910583041524623105069666,101210690147,479958604479581744309408357,400169500385016218778800742,70457359891139638563532955323616924265,110873776746,115168023151,2535602258555153304059267814001,30506011840789780536677421982454386,696982703574227489305465605738508566008435,24502240263406274219370601326875252,455783925748717205942375030,37635771961429442105976,4594210436187886202,1257898213499594034883698889341,195868859424670205243167358,168164137183839846872952371244856054407,227305210955793596409877128,3723877189608053071699988222601,101209379466,31289407195608567812747,276871759909884336914338445,10884026937242761637922524110022767670521369233,3723878398533908688737902826131,3763492480676610742045980365460,3080101211478870072072065389205,2050258427823658535146222457501,3783299521305122734856098255519,3783299521305122741453168022176,3733773447659456241663342318243,2416724952245134753316167357092,30506011840789780536677421714018982,4169528341487910098427834045095,3367345621852282965716307153576,287752387290192786956194474,295011403236850093464883883,25962752021863695313052498836361900,2535607095586705459660727423661,170161711735163214244170221686420968111,250275982030031238493868726,102821302967,3793203032468739777818262508216,696982703330828645146361929322973008728763,36749283285420354081472,3783299521305122770042350047950,3763492480381408725488492253903,2466271570988042082564615312080,2337511298759113074572677255894,218839483087098071665021656,30551069137479882511080,213351479155282403686396023352931914601,1742383309311333127247461237798951189910395,2159226169780465677906051928957,22717170333585490824875045145940883,22717170344465971189690463112795028,766339854269650262642326091777697596791204601090446289,1747860394484978743738884046381077396952029,14273604069880145037602898262180969816582525925,14273604069880144988055070446222393107166270442,16949960305654326079904943282528801783742862316,344685251792817121967719254977337813948996812335004684456879074326245536470015]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6139818831385465226703178975901270328120067416172374642549012827081907275114172895193138293589445623125541488502074870495496808503390827227544284439449466689970135709199526967284856257071691170049821147478974391297546004009614064329450100397258686042472425084114484041716440217429327607203976473731838638276256088882770214000526968830097408569576630286531149576175481767316672906017739701300043698941256465301224731396876413650889440704421981742738131001499241506713040753436771291924145492668396307357436604833553454498721506165550184740343900772246707568976842951243648913001083130540398636866129832497786914043134459498995199884575413928795066194626727751753953556078573454285022261198332947692672965431314439320217586079408058466516663578554568432876101398449362863896245740473980231263853659735720741324724754751422843500736093257382033050641862516413150252346396717517562214139322850749700149268921803256638475437819993011157795045480948915029061103897346388024852910257409993391807349040215000160767983913536871584570437156317226730022063158406939930861311079623798327304285245174394575615126426785331290268917428341178905265631328266111765768578060344993920459217362130561801278898121743833565213811143087864423196399294431284291010764545190525640079544966584185174296253801719407951222338308055099996864412821201416883043372688874258896446414270428416228512740542139219884634137406214465055445313153762136023239392178381540106578698015401751158101154277228581517702162589844973365732510921771923963524569090899826905860481367894860877980501496422066451139456365873268387480584396450952671025874983340749188739523988554657282105633387162713456527324583606910133876430478875440170019957077320189962269968957746834078821016287788861932266822647763906701749640057833330411038892924070893826612575273287623687123963685402285394982047960651521470019793430288174538742558521029824285089641708308863229496186073563379404621319233955372959286201272704409128188843786169006242565370269678623878149156188248294493832451943994458603369503540772472267915110434477862088635416369913990184311750273267300430006671243634637756403203319793368799779971747864829576263261963287508728086018212660959219275938446698545133567017355464862237360048091416437557646526116201014120774882486894179829892711388248603716502055236799691125447197608976413481816736959944637730093718824687812186752161589095581196203697483620031575128856712065181351449517921633220844359663117881261259389255598455212270225731665543986481612692742205674212909415935112836382840197917429300757699483915920416051723401435144369813887178089998478086697024305601295684794186270548511309554924722516550619831641883134498561648512776593828390292406465737178069733089957313523836908584673174785246099798804580275260707594656250911412454571536333647894656179896225257947956938019822995147453348176787842345856849246335476550281406154824015004209545818343782834804842855100868024989779637906318220143907162033889261298964930151261006759197129736851668870351584451954652372288129317204561986691015998658648197311474036046768075627980942575952336151394218021810226469717694536179171532699262909373531226437699369882913813775909941)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [111947453621,3179160593728676871368181159095,162184964378319173067663356096038966564,309521760167611944681116966,11419353697741780578843719394471699323630818610,374776154674522877107836212,127895220370994013727906730510039206600894300591415,257527913670278155382723898,2079965361398698948907810526523,93545338343163036842786102460438873094548144690493,2476177510334501825987165656382,113020540223,110873253184,766323411707186153298233016335662359420161023632905544,3793203032468739777818263033161,302259497341767517918795082,302259202175810550217938254,109799773519,461828554846790343225611600,30506011840789780320504639868671324,309522350535497504375313757,37339633152170875229535,11419108684467981837052271564019012441810048362,309521760077465184000841068,37782661265709946869107,3733781910583041515824864040350,93547211687429475318148900065202651168778185250224,11419108684467981837052271416264915867038815679,3000909317625070300434263119296,116241765827,6277721388705224339105473597553206794149653038610989356517,421298183360778631504044749827930978774857940436378215964648838655]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 22412441947112948799308227700414838295789621737266000379873595700905596545851779589760457923899473266492287158187050103253109846308719904805357409949759513702660781672636314610121882092844727666275171855640685321078971560221496471258405895940219998605926725122638667716127855199051617682201735374686154774689591486587699213448478969519614901500035539545412805156216505308760843332240836255973258731321685907470181205781717121837688212468453533277501788610113273291886647772019041229814996115763236370629288631712119898035650840322879072033212476499512222868713266066459378335167091157471948042720302451328022567306247148513047106146977148550826100999386321019454175236557939422917686220015105976088918674903799020514572204527351546762500397775454009261854212960629921539016300460393897813590698170047659616590807238156349258269588217073301841202974300925564155938640498502261176517277078471100251581974047762920093092344981361808502211789169199125725247468896658603632916055384322396489926527317828017974767130579939743157536136090588272924541621729084555828923866555921124218842827357232217511000892015699225341590567929534396526348121110130162617140864908373135167737946323645773711663691114980337727953106562884459940100554245574126102567951647978470241114247616404017816851627055421707973609059141887626197889573850222248004440192133673491759868571890559415036032331431722140946213852109514209648073297988962790588892972726148992690680912803732145909654789204439600212929215590394459160962945245779658460777682633645342855668004194498586177944564031900359347687673646805503670422604963889495539372960983946727859971733569103133598107955091299378942643660733408594170106792425898732164435804461670949719211311206514531236538588119221535682586886302238790921261152156004254798236359815086045286922836774107146254972896310465926156403142179433220107067979556175098320796272528130667318829556431167059859638631598271805278869230790052933286640978756824073352269822704862485126971237334601255553588865139679859176976655155724653298263779769020578658042294707018207933945411567198801912634596748179996776592689096840895883414518334319482382730049586887372189675884417524374292588232789622975086137024711516553499998313274791466483200055912789348190825807929523440652140864825032347197591527605928657015825027396893920923488841490324855422012500854116068423012867339894441083811983834214622310576120450209839434479940870142228931101621527576972158216214086367508729406297452391582100384749553567263493551906283650237949198521288965906028862315817435813004091155615222623495368845551798864600418590238574223486111712816396380152359224440530079782187728229289606488391253060674817533193779157536234189998659082567780277977713038064055460319601523729744894812787429126132274425567761708710713465860086423192796230097543405822612169878729020267756855016039650259810725140195197562899385056580118005557494252)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [295005647150034184015812178,1393934165584470439093294850613865734379156,25962752021863695313052503131985557,105504741014,309522350535497500080346775,34831632655246777521819,374784861591768861665695389,454574557099129818909021856,696981374102783355927101626065837685216930,83086648750900355681845256572353124004,374784271350003903954097830,301057360662648111433389738,3733733552221550857218802980523,489630011036498777707058862,3723878399124258614864468776625,3783299521305122770042350180018,32470161148251430590132,454574999821002989960435383,3783299521304906568672933287608,116241962683,23909826915584906827453,28337117550869238257343,4576057476125529793,127895220419994674564521869248765150071068923041474,33649779844097590302404,35420667275173707650758,36601258895891119216328,26861378024972473800394,85080409377202842203191129046980007638,23909718829193849738974,2476109802223759500190170060511,305885979580635431469422306,37487062721259958671076,220050178208687569570338533,33059484033738884519655,3793203041324257920268679124717,4540129834176255727,23909772878986988361456,32321614270791040505586,85080734133492973311210014730942715635,256314707179050564649096948,83086648750900355681845256565642008310,696970071039894946381681397786508253992695,696982703574187872805471228394173193688824,3724005336778040008708384888569,37191554706249824999163,34240472037204135483133,102822352639,307094019379952799304161025,3773395996563116707419159271170,3763492480676610709047746139907,301058836672403184003356420,25962752021863695313034906650318597,37486702611429177890567,470287197922664710911760137,459410703171527897864083211,2505892906980809658449489991438,85080896402675740690495679971961870096,680637185043761743939122031412482794526481,33060384698677232178963,30507259758095331026126583596062484,2416724951802412891149093476119,5709671416650001142840272022768066078206072600,374785156793719442012575514,6277847115115664647855542081966566493517379234447788250907,766338759927525437155167168352711769792476770230245149,766340952179981433509544473879960844217006254129059614,766331816322898932263284573508398961453341545155958559,6277772283674250161570163639510877565028448647000343615264,51428123608937181442430795000565779580620854052092771170686754,6277859090294750129431725174655447633997898774173067253543,51428123608937181843800649107837737627406968705406994230974248,766335836299906133040663603235862021504348052277073707,6277847115115664762193740843049462609121993234537078232877,3763492480381408751883483223855,33945288098829181196080,34535439789602838222641,31584104822205959608114,31584104809011551475507,30108185121534821668660,31584104822205691008821,309522645737445879256586038,232141652103999660541089591,31436639013189729228600,340930363831955191593768761,442483380261475680100226874,319167042423459685991585595,324003335781555780356020028,442485446314837330271344445,355439244338615427194230590,423142632912737698656753471,423138205676134613663029056,51428123617915551242115833695195299884276660470775350000260930,308303831273901288814712643,253902021312832249476519748,305885389230775280165754693,253902021276796855387789126,51427927413588990198843056136700732015083559661918826838529874,1257898213499540007081870235475,1257898213499503969488221247316,2773092083064675681564833224533,3723878398533872686328894494550,3783298311641415378067088447319,35049271596843900279592537636476760,493256788495342665231177561,493257378863210619048630106,4090253029095270880087980480348,4090272371908672979719595071326,115168221023,4169464264581917168233097631585,4169524719433412293938318612323,105504413540,475112864947218479671547750,475123491568991181428037480,106580186985,484794898125908214825686891,109799577452,766333278002964002825930702387179079892469905790244717,766333278002964002825930702387179079892452313604200302,766333278002964002825930702387179079892421527278622575,766333278002964002825930702387179080000560694893647728,766333278002964002825930702387179079892375329803966321,766333278002964002825930702387179079892439119464666994,766333278002964002825930702387179079892443517511178099,766333278002964002825930702387179375256552265303365492,766333278002964002825930702387179079892375329803835253,766333278002964002825930702387179079892425925325133686,766333278002964002825930702387179079892375338931885943,766333278002964002825930702387179079892375332220999544,6277802217054659690680378391380703481260089672628048402298,6277862082353977220460262391616978789286999339898454316924,6277844123421857698325203504737754371601253794605226694526,6277856096043270713081909429323903983391750824800711776127,766333278002964002825930702387179079892375334905354112,6277802213400281111150024313955771022479059425038107940737,30255578934535570724738,34682797512225863112579,93544669293579838785574458946787546344159270311814,93544669293579838785524928046884307232472083896201,32470161148247404025742,51428148119888562336933666121467074726012471472344187465537426,2505892906980683546669371758483,295011403236843491831715732,19797969280834683930549271726266262,290167876593017188353742743,696978715321966171322933316035967319840664,6277676489547825474203041527373162766204096127173532227484,166173459780896683451945461498086234013,1901671767873296916964481669022,1901695948751124676768366892959,305893801810869576514279328,295012731618624756815861673,2416750342639167902335458449322,3723878398533530386369204688811,26861197825993812514733,28337477852030614411184,6277736354481990607551355273010194844203818535984941143986,30587141450182345155275974572283827,3819512132756707255,2416739461273719756116578146232,2476144861072528324441068771258,34240472021809630517180,6277823172431001843116763189364085777103114768322368280510,37488252071820866033600,766333277378477799729148786666802384807748642346014657,26043881732822558899625518589286338,34240327906621554661316,220051213280179667255105477,3451243456517918288333233394269901933765706091901538235344267962128327,1742414542274605278140960888175974121740235,388083340809480362934343629,3451258262443323570623591687548566496209695453130715764733346356664270,25680461966938727684048,270825064199759061132023762,85080734133505068915752721102109677525,421298184194587919917692146193634578251843724158020564831440377817,6277823172431001843116763189364085777103006659941078833115,249913038346299138246847887147439757278,421296175056100065825026266870181850984783933337568338924474374112,295011698492852656843921378,34683139858365310703588,2416739461273719753907621894119,27156778182317086840809,30507259808878185001849201125791724,2129510768264001333967905724397,2476109802223759500195002423278,18256337770557713761610021663283184,3723878398533314149815147075569,3733781919438559667073521162226,264782796933714012697237492,166172485977601756558102564550025910263,34978161647371867461624,2060145019929785945975989377017,2456291877425353621063954339834,6277847115116021595894988815959788842270330483954339452924,220045750990096677353297917,411048357058066173695498239]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 695449418485599138138315582422030776666109847298206753563984594865206899342746222840394568182193216605995818127984689136863122956631757030059687366214015501267166154740054692701048395861326996920451082977260375291845815707042234520437966438380546620762952516718768470307637582337748080997089005303717397790655420855737649835402965012583517044400392106205535270391299956499827359050691189794197465039355396820367231852868618968422469549331439071591480271225889890168627663310912313460491165609995752827175513448598396650227136350341821007145587961462013458605317008207621581161588011781748080895777204215191862135429010314236902889792563502939422260638706966889257879647151735079758026900927342553502315767875179923574482739408361894226105401187544786368632419657893414771822321850104196872015762598266043647686191364568433109445023993257854982670319822098226779029973271638958194440012352550466363845959488023627404034789394968906974362230996890545657922428645405515001166169500026401060602481719515694114981355982512705185444168388417525867366610662073902402985473434194345159059403027198639322791351521572740745293653756995495063877355493802428638792838196117754995853708084033355168757745209307179650673312990961267193151740114806537495565940016596986577614638826922689927650403858500181925316728366503166669669397207677937590044972900929333274358008943656470483458997689591582064711262054019851114505014892507149692976873914182598264471357782693606325392763871879174447090788978983066399775438342299266010650547845813844116901540203614134294499468588846095723366355424464291225480598747721373979600831919204108091235952718423765299210015908806470587939189813904420513344191221851625033520024290653799864643724253191719327256463363895784453667122412614033192659687687363346881048375084852639113003071159644738317611035785785811270858832691408634059205021802119093837502550267479018748920005323215105927284882513591048411241045708278043842267660391493021377050294574125810199591123174522828202769308932637707790162475293678288675340137694936423329917138484374024785348676767563881466932507473985813590688833554488485367876999898350343301492856615259826673054797912756203224276475771325264995943572603202733211838444159319765122453446768779402717022323598834556787715400071314520197600775284648298535366528551410782242155352939099054309538484210911043966317535255392770399692733346859681241806520600016774951475800278756869246560896860545245526648608267950332199247999077221371950617723864768619285335714697565625321682711279393345188382670049702764592921305018763201944063994383652427298211151956826981505083350550768174389779891807759252218541658161028203127997097332751211839621868501204969006205207939491987048359815828263367424179580836452563843865933501313554030109930716388191384532878442735570512804941528346361688767560176010901176160314111678388468666116511162061202596424701034300621254691827116529866240199306221029437378042158751789620497462859661838797785426948820428386119233869990452738636969326818263344640214321154577193340830401763596181026335801409899392689956144587314298357208488460509906591549061472800617749487405669809409013704089900901432379675303584744643096372547551077635846637558713540821591263170623487260550596252553213672115196360331322015005227235579166981762751130351024215296597773084728026489245431771122360872812622234096590716133156895327273239918725778470364107089266492249247478097289096017596132210525475817293128886863074009113099664901094565141059843686843732340224994231400119578951787425496691700289806230843318176619518326160025506583625332088555078056299138343749161120918948410577766204116)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [290175256731989884867221506,28272909951363928333346255042348112961357194626467254909738335081403422726,696981374102783355927101626065837685741575,166172485670591416561234960056685762570,2228558066273847025726294824971,3763624253738558737806075500557,227301668748563888372357134,2387020430027524740010880538641,2416745504574418062178744145938,3842681951956134581177951197203,2387020430027524740010880669717,6277772283674383966041354823249726779338084537169379498006,2971262829455368706821523380249,766334374842908404159901790942008639722703656884541467,37783490024808610928669,309522350535433726526887966,19148892559436573398894741836929056,470287197976725500236961826,309522645611320897482627108,766332913118225509646582210733910842757121848364144678,4107742508908419111,309522645611320900167079977,37045314008291889780779,297430878459809005101586477,295012731672674566862411822,2337507670653596706381431478320,303472260534549017392715827,421292960738575003824086573247271188794153425715032448005930653748,6277676489547825474199717889446521014660417258504504907831,36455018197933184129081,20771415994624026314210533200500794,766327431371928476117475971934726845696966049941329979,5149876400598238099986407676095531736466184503417579566623250226419780,25962752021863400093072131648690245,309522645611320887280113734,2179001774795568621825156585543,309522645467170511610943560,25962752060549764262578405214033994,3783299521305176813237878626379,28042438110221288937549,27156489905753658497104,227305653569578170133059665,25680714168521618856019,2535592586705766480255890495576,3451292826677520933013224160318278229309065570670018995652755618961498,168822178809387606603971444087015479388,309522645467177111901935709,31879811277092125317215,2476152119645536931389383809120,20284311306857666247520482303678561,2535573241531253194588764149858,3783299521305176784648696469603,206045917742718942024021449646495733860,2268172147088005049414071228520,309518217906306064357267562,461828554846816746537982060,290175845820747581702445165,309522350427382521721100398,307098446706524521676904561,25962752021863400093087530717976690,2080011867264755377696292891230525643757686,10304702164990592849198520632842364,51428221706615114286535126048097568881455240304009464618850430,167500902667128020416826783050263828609,51428123608940468750608235953024630627613886581806231352416388,102820190341,4143813095423580294,273244834714925284021344391,6277847120231277190436878947918922837925173475025102477452,2080011867345974132072969990744461946951822,6277859089198936269760669141689684948433085352251433064592,3070244848864273304883368335505,6277790243337075781097560292427749796617164608230760290450,6277847119135507894144594718785140457490490005067375483028,94767126677,6277847116211790875853719270619330118054591499189737658518,23204334450932379557535878146889881,74445774203715787254945616538280204442,6277847120231990814283231765590257122501456924595839211675,766339856232181174992083746310283709160782047160473757,162184639830034395465161396604795721890,421300393955084118398150683144611510174304454688717669578751514788,276870726549892051369924774,374785156793719442013100200,83086648750881012868731422505289914539,257528946742000473762338989,274454203490631046900324527,3763492480676610709049088317616,3763492480381408725489834432689,93547300874076715828436419961833634469525396560051,51427020056487601821709069733652735973824968005343323547408564,218839483177187659347859638,309522350535433719547336888,3723877189608053051911195859130,10142413177601617588666006243121342,309521760167585557207357631,2832594202537151925979143674048,20122012411110607173934224311490755,25962752096817538851015077942565061,3466348180898894686956422928583,270826097397773511752161481,19797493857452180447155474391046349,2297893584083225794603953428686,51426725802375786284654982638223076322085277440846549573081577,1043086765324507442497088185163042986440384651353038177444810994789881092567531083977336887807]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 45143768068172836960073990900960410661267972755087692872258720136693327006703789631165297700275593033910252601608433302248588254586692474510031928916888660709887637785482226991610798028255358146392197947637474208659263784074733959203722880265593154601159255142468056530400164797109015816260575806560504749705485614576960421244303211396069653566064373140926417111778130372169478754917308307142176333685465810494149384794112452294825922109239238974892695534051483448929457225729027328470972814976124460522783406978825598480856020221762970420973591427334507169211096928638828027753955493084472782328448826659422383191256600663247362011913416095113953176303995056600884140022785037942346033073429448823952790560449279419786627113374220488116858703203077700174263315221397521830024379637094367238551016032087397889048416963259887869250796002017294298719054461819224095232077232802551075733182151048309668684112541896955780233272852741845545631285659767138017849721530550299699534900406960821850299278111204178184956018572426601005482920287137282246485277706824977163019050533583583586847950856117399155611001381823366909925832405812839314600092675010496426036605041451548235355697216475254907963685440618366435091611578292854829082938637199483117518191592118443463816396273841238736488753488292302486728584648253430610556636637538537162912298041019932860935095792550853244131586085601621234607971474322622045727316970618532410106240135376237293701478777846880666228357821150198496408516988765972149995921577151926340610417709621699405142315672274463780530451971501367574651802729552641849884077569656222440103609941446668323851772930964583636673838537287136777027813612116641473639216755144830903231011044850746045436476082790894561499496766682371084504799662170663433776222905423794462310649987091827461021420790652449897415185691256280406960271345644804695767479164681045840268309678748877400959846209268083504438475984373708607089826321651697316948211287890724052710565954359684433586927339599089705353842563018588013240482862446700824014618564215975269522263103782958352622455498219979802912339597557213870751307227399136793027730267618806726694031075537172428340794411131856366588286744274908451578148442198483739904042118343023204125126001179626704626642261230919267741802369090858997672221461543319042165935429483134265678790531271461134104398403733241755185216552804860125036029744609546118488005729514202790675231086971746855055038868384539197412726106694612108386594320432134592808152563703399954553484089868392576352078158979612972915427039801773691952727408809666100252175214089791803203453308671801969743378691345607850398820535369770553512117823508597563715772365582733744898370936790740540897445441221916207887816994936485994312158336804162521615339907276477167062977365784123587434013413732275299219116211861030848049395490202139820793154626532104340885421124867854073441583848132799605267925889975610836126180546602779979399319002065519255104033186421510920235138257031941496700379520420946209895673940502970968551516246051327628513452066930458800143045180734480600995482791636976720785615253099045957742653580698003408078636977917299869609955127612756200140136749880388971494585424004373071732453630223519812239773585874072728784237806531027406078)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [309522350535497504375314957,51428221706615112413250750635022628930652707087100498845014544,28558900518836120726619945607928344,25962752060549764298615998326020634,305894981537693609132595739,305895129976429699126925852,93544669293579838785544748385697087218582809909797,6277676489547825474199717889426711554852046371540681792039,305885979526585640750291496,222468326869545973668158000,2535609513438380717724418382385,11151712112846314364934975364545932863846324791,2535602259293131225964594633272,301058097577522590191426106,25962128096456822802563099775244859,6277847120229805314029192568853632171231413080036375697992,766338759793677406497541901807782237460932319692364361,302264220284781517201021514,6277865080991121187553110483962936795392192121433878862412,51428246235520676349786706368775457005429094499075420621019728,34979170576848733149777,272040631477986096472169045,307102579966384845935352408,91545705049,302267762492004611255802458,35049241881443712377145271124761179,84415795567531677508404396564602952285,4413800345921788516,25962752094399687139728229582412390,3070166259093691409269766527591,295005647204103770776640104,74445774203715786664649797383481399916,36749301299813494135406,291385954159734693022898799,227304768017763046341253745,3723878398533872664338930375283,67797524626382444011397843746247809653,264782501767774641478081143,6277859091757099336640960371296484016683143117579283241593,3070196483124643542324197759611,2991069870379082700797845641968,421298183900318839036608786150225275615546137192739296731479841525,307100807313395375960136438,2069166696128345225447508863867476994956023,33507511276721658901699567054592761,766340585198874887023168529072465726711811046970399482,6277823169507195600067022135765647634171132410706024372989,2535573241531037015198573435646,2060175245436675758910058470145,766333278315266992409161921630741468966850767340608259,22717170333585490806856248589949700,2179001770811017847711100738311,33797822254624552360713,295005647150023189973277457,273244834714931881091111698,37634727000954654071575,299849023337181873363262232,85080734133492976262689068728862939933,189996903946144450894823590656993676502179217965979086383286006058370043168792675451476769,25962752021863400093087526690986786,25962752021863400093087526422354723,362693684952237913229597477,299840317068524611945896742,304676020346983128644852520,227305210955804592599898922,247857539806734889492552492,276871759855814746395253549,37192960029470452226863,35422018535405181606705,421299991999854783283640200782058934897158782884787999501599546171,37635663597914204379965,37193104116061560675137,37488324008449295555397,37488324131611509562185,232137076789023220387846988,2505892904176652344478271347533,421300193038776753902367905311269455668741908522695534928022903631,26861720371111921392465,93547300874076715828436419961833634432142001216338,766332913162843333597255662063228521283612679645600596,31436639006588096060247,37783489989615380241240,37340461887071689808729,766335836389190781602847121033236990160664020378884956,36750039923142027221856,33208084958790971988835,6277676489547825474199717889426700673781800076929727372132,454574999820961199659195237,264782501767774642820324198,272041074776381591135361895,93547390240393046072979448567274326790776324266860,291385954105702490733386607,272040041236183747312163696,309522645611327484350405489,309522645611279105838259058,309522645521233511772429171,459410555597559907776633716,291384329711228145885453175,302264662988605082016062328,454574999820965605759785849,411053227052551430178741116,51427755753133768386155261899954325590796987895307323164760958,10142403270453049909069244167625600,20284578701906152033814639065144193,20608176124192823071773857920719746,19797929666752245540180834546457475,9087618921352024811390322480585604,84415876746671973370733302711711669125,85080896432395979681468193672747457414,253907698650631607918955630976775789447,421300393881533317018215720099885691095801225494535233763773160328,85080733846238899944036504130804292497,77102688553871819059429653044181703574,225987908146235002309253588375153843095,15612209517943605191394862202922440310777486232,15612209523925131172426983630989572082039036825,309522350517454505409944475,3179183572322485750752964516764,37339633152170874706849,170155950847402198667792003813909142439,276871612173775768615230377,421299188604413384530029684173263507870687683157925223902326725546,1355848464654430032914489186975631932857263,766329623089139361794613409023326392237620176977566692,305886274782583806887893989,93547390011721966274132824455191385967081807059942,2228535090779325331316591238120,2387032521352242677289356565481,19067317205782111289364996889222130,51428123564032907940341580656070851638850268891934667012742134,421296175129582024631925554482517504028827962992770755981072571391]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 886501038153862397673648737834550926099418693103353890982506488246019613562053952497195096213881098415025860158715798313587416324778472736122867703468760406223486401694989220343350702160834942351665316470152902989295542173779318231768277316061170021866290748273308764372233665809737986067125455336659703205656711632887372569650561180235208546554365634860769489046713024573999203412359894474676853746006875383076169942026431516289049490866646227668569514289820077244539862965689035892824691307779273875994727352925417915032304909887054548966840742494988149058084642420684967832152883024207772723103840396859811539590375873843353580740002629536231445861892324092174604011626246790830348758268972896725561928421412180606051572766521300626180238574997097241392395391575277811959853819940618255130832568638710052045279751294041129085026673092397360233910761903125260313932454738077905120759268447547166800586700529752120464159211040170394364626057766752774035324370370599207680067112918315533026034073797175511693867820623443012012247336812713557914278914320532412128396320495429486375706033241999908912432830954066636095879270441805352485395553149503551861793598922033164053818126031808390523445985986209080628222726686503635306328482402096647995156283132303614758711170964841127290713382625858770408142954375678086546034455270656453630189150982615363686441351491903698248943816955903093430968623513042636105195023043993476806700884630830055468285796031424968985959353123881986715221361760217673477393531681553558949169281594935852697292043027450003702253967670815734068021917217700195765893974217179461745683878041928940990074319993440989164823325700725794543128346807738671253929173286343853296394536244660022113284212362436434622873387207233746894749851765333708307679135868782805353170656423360969905307154378050297263639144798707255242323366472472498125750157358297851807099281196723285710902377767639676587276213702029257704437712726664310554184068578516723346602213209694942349780142330068724658327008384003058093455425871656256665401216075921169404610909894762769387849847069902893229547596983744375471129030634098079600737569837530213623861523128602872734014654965557471861009582817414118699874433070723000332918999794174068526650520044284527839378035709325081221924706325620467987510876232879966302103372971391975131005183404772285370826520997043797361721049799301823725255374372025970709177852791797464038195715477206744801622443380398283091852951680769514354402145158856709928685629994938960626910040393433040831794082319826596863567893703573101284185418253159697459986991972992470264983716192723924645308026382775611124032109941142907152202333170410279905915592190626496049942361768870312471754324409899190079972099125565601047841326000974732335132692450754231054431523933661142353406084558676175213082430898473099079799725014460116475508156797303612261528383794953257503547794652293373208903937963270412097838340893461650637120036172836390708850812522117329623030535862207438964008567606863424137011116169837768994413959432607685109909085103431504929175825140942683999773050949303568700593134013231249044811983001789439229825594288807904140462187663693266776035611779238841019079791462529448723123831382941974180812711668053418969142838281028671343982676371509663460768525682713279318260131892844477417477808832336336039667024859081218570640152440262258304559980379881025196001780)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [766317930853006039331750486244528652781393875844897798,2505892904176598281485359750152,2535607094701207700931704888330,2535607095586705494857716997131,2505862675570295097027421445135,93544669293579838785524926833530692407863346109456,421296175129582024631925554482516773763044608767819034841654402107,307103760846097396468325453,2228535090779487476296339364956,6277775265501582905510650014762338631838192220576290708575,2228552021201900888468440915041,51428221703620860933763616769640100934416376302386800343030882,374784418923954293264587876,19797890041790804217986280237177959,265991427046897935565855849,2476177510334213595615309438058,3723878399419406473867554462827,2505892903733876423708277283948,51427755732170718179223044882926080032992075865104416679304302,2535607095586795531661597351023,51427338815559736417377804352758824281318515197874540996107378,37783489987422799666293,766340220849457727771574605681339800218864640127835255,2535573241530982873046192790649,309522645611292308568743034,309522350535486500937538684,766317930853006039331425967690870226054606319630326910,227304768017760847317998719,2505885649293406934004113480832,309522350283243135798516865,295005647258153567937764482,302259054493771569484635267,25962752096817538851017276697386116,309522645737434879845342341,6277802208284490140829027882347416799774455722995963305095,32322569069099636366473,37488252021223999970446,28558900518836120726630953609337999,22433835080338885352593,249913038346299138246847882733287087250,20528135976995314944658188500901014,290175255597014609049984151,299841940742280050640723096,206050461398655715811387715161016573082,766317930853006039331182578781675463100940672593992859,766340584351419343566499936660785117398459915938733213,22433835009961551174815,23319422911065019686049,20771713137710893137283378075049123,307094019776269566512962725,2416686261453242200228716780710,2832519253416520878227651763368,309522645665377289028508841,309521760077484977357626538,51428123608937181843925876342178021359494992865546902649085100,25962128096456822802563097896197293,421296175129582023901174735817065477019517853314433784130359958702,227305653569578170133159087,473913974660849086315437232,25962752060549764262578407898848435,3793203037191682791815397776564,2466252220942939755127671758011,483584496656866072398339260,2416716485631804297076852038870,83492838615,309522645521213707139390680,305895130102515090966093018,4278471909355921905637561998557,309522350535468915193945330,2535602259293131190792571591937,6277865078067270484573760483876196027991142620829989641499,766338759660052607719568066039668500363669139443064141,305885831952626452662230357,6277850102058520894740083907776338302172500885929387793762,6277847114750110832561228107430523881695463312974484512108,257528946850100063522168222,1257898213499792219662293147040,309522350427345129734839714,295005499630151179220688291,696982703574227486886433140666165929942449,309522350283199155333406130,85075865770817532749033080858889461172,6277859095045790089508148270876785758136316783081777700279,2387020430027470696815352225208,6277856096043583016071492660543147545485461123302749019578,17850382531872038398223483368840637,22717497184816187087948927063432638,2535607095586795531653274836415,23285474029140240649479316111662531,4090275999424091667344141688261,253902021709162212166835654,222465965398034580274716103,45749042318667342388681,3783299521305122741461758975435,295010370147117773816503757,28272411106775308886775946582785291106246587964578257105936241783600192976,6277859094314593413832402906619129505868983609159375560146,1383073712788734093864703583530619246288339,284124281611710407660215765,28272141499080110232938456928332061750604368482531597409268917746519907798,78947109100712445111473087503742945576973413172299047033249239,78143640078582949973702106457572364275712311675407650615598552,80554047144971435387015049596084108179495616166081839868550617,81960117933698051878114266426882625530454398272524735313354202,80554047144971435387015049596084108253247470652964791582465499,78947109100712445111473087503742945650725267659181998747164124,82160985189230425662557011688425270782017819159864632703851997,79750578122841940249244068549913526878234514669190443450899934,28272141499080110232938456928332083531334307453777172068183576297018105311,421287737773062441243804349427403670021287088768814335282979806688,28272141499080110232938456928332083539310649083222745594011372635923095009,28272141499080110232938456928332061749940160192284976127031225868091530722,28272141499080110232938456928911935586232941275527100547243208673392270819,1043057917298467804160194168917762824288595947881056113998603057349734940715948094294986006010,295009779797226828402892284,231605383160464263028231839162377327151966766437117387196172477247505635155454,56377825827973983313407]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 554974778529579873559738593589743491188041668113715284295730971650120085466041818249817275857194203251781817557903212986915456119495868179921944078179517223972223176378368192759972093811597272340716831571070385845377504301887110206871699784454141453505139628957101998652507843868930819951327153735329630037563671321020521883074589096871119492232968150856129365384866400300377519473274682974139717090713957203648382256743873407411051208455031426125556142917942297914534859620022868371314693137414676007440823081558934388838470510436780158477536923350292910415089178616891043517743837336005820213375581901576031264674816760276235018592603262314345166759752809919728470738147319549021613949038968455686889309725238599627448034747514000698482899629470021143856773803791638244190028082132780781627941412151519248194478235020314698285242977160827057310197285304128386048934906581125160318907699705602882931305706634145452967194490559585731176542182165557358878085058946794484115188811999075773568963536759358200408851013936538832000687006688004062225330170137432003186824657116178166069800355610479150100576965466954525626138182629631769413170705406092807242604731827252504341033663162298751748456148719558391125707700332655733979965743118826227759410028851562033688391036779468208471614940473900170821955825684846504700651614089007406454787688509487455955871442157219102639320992790098309175519791685822132359840859930211180181792877844495813650268878655458096063617827783920074735185247589261153938187612272024287272600893079320774396790597623112008098724539930505908187063526714987876485490659255525768799343114292047608829111989117467753955493612144044351313115046063224738112511488811804190251908255466503935445960072415159151769512034113395985759600956548413069821245226419125597987289454640564463609111145572972207984993358451709246698703866079094268432088420063421649763080566977682788364494506360670715958105691389521840865070317042923556238381351679137738129899439488027306937595185462020186416889732776394142380200363766156800124873439031889508426225345981217288361460841041714523473507510047200990686180623251276410315684461402524138187812245674829932831097655726924983153669814606747395079946885508919329380270742482912540647818072144288660999821897639473820999427710558938493433622041298174997278892595106829619780852262017463672291523601594865107166303666201177769108531023218543442272872296231031327271300716794785843867862247621468347331572500125104563726128946285560941290413838258619746714462994674355660225587330538021702533374960517199189414417472201987818742451123579352276945703537529408029712641701643981268374396767367528150610745959206425118945335769169492447270310218497497681754662945438544655547439977430983414014175519513609722070944450949569654279661188102956710283016110660559352825899330950027221450526189349252896155827850317220956442575406883504199030203486669269299748629370243947307665421255794598699241441776961680563969976736915714514307443860437925769461626669415659344913842399456282241755623919586927539341207307482446260118579428135665042084031760130661033290354181011415913188825058688173876316752037215337910157148781559990992265160412887883781295862323782364204977867374766645867021372273509602179167351677315340903643539060807445488112707562816172489979047599995090816342748313206374483148498816468445)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [421296174320409410354699014427877974610346692827652594551046544896,30505942512520507732433790361705986,28558900526089675608296524681813509,302259202175828145889713672,2416686261453242200233012403721,2436557382677474330519436303882,85080896283817785163665322033730821644,2466271563903627561578576092685,642511599809138600658772494793726065516046,31732093114755835895311,2386991416988733892787251748369,411052931922660649335397906,2416724952245188803124070227475,4040782583748739252703300099605,18255842529252478087832706872778263,302264220284781517737893400,3070215825937757376390993780251,51427534974988967161943244920933078072019503688629101160570399,6277772283674383982374908435454773025580065693894253649440,3179184781248305365373279837732,302264663042668083249225253,257528946742000473761553958,232137519637010374876732967,421287737773068427920421587506973939071535526669265529999006801450,60949159435404012920364,2228560484125450226187625209389,280496766211048181567102510,33059303885337755950641,421296175129582023901174735817065477019516644388614169501185252914,307103759801255673231875638,304685908162022016835952186,304676167740719142908239422,28558900523671824005078462306885183,299844891680750355571580481,259945322245334287285591618,6277676489547825474199718132865146818095272004349624491587,257527470606111626542816836,252573441568105699873661650736127024712,22716853391916786698027702912458323,696982703574217560394166525173456816283235,1897311298850523242727275226412208753233283069908639496484090616468186223679315563,1043057917298467804160194168917762824386687638406933781930427984647299364880673852112853999215,15542774160183486404421838654842418795625681257351243691738542350946528150078142488187,140910500516138316243015288225541135996,51428270719527079809644582760677181429376152532747376389430915,13871760494860150426920839419245234446411767436,309522645521220304209157773,231605383160464263028231839162743371659899303418829270158239359954043947392655,6277862067006827262496768211450368251968357491876537212560,6277847115846995285896155337270088838550609601674910015122,309522350517430324744298131,766333278315266992409161921630741173602700238106566292,31436620998791220076181,27747164064665387048598,36750166096499361029783,272040041650622666780876440,305890997725591199973973657,305891440447448977056439962,305891439870876066513067675,305890112173789270858407580,6277847120231589580557357951926027997985228621276673121949,2535609513880724259922017951390,2535609513881066546688106077855,285340291827831633759870624,425564321925098646422986401,2169098254481609867387779128994,2505875973606628843156866244259,10304672454427731124352693495111332,10142403258357445366362873000664741,2228556856757407233812298636967,10385831768339709429784969992773288,10142413177598518121249085675249321,2519867467187160876679932865628205771137097494384903038471603162302835569356644010,12750704599033541508055280304880900296680108228663431742451377785807928532441913892185141194727083,92085665628273941597306853964048855149055813918414,1897311298850523242727275226418198352452235346541973789609481623465496299903852240,51428123608940470222484643639403695918280580342201220079197908,309522645665370678268042967,309519988901836724865343193,36601619197037461151450,30507200387757775583611032619196126,2047303561842684755108614097231221586861793,309522645611318701143826147,2476177510334555939558418128612,299849024291916394446757606,299849024472097779044851434,33060024428309432409836,51427755690266543322879825047334494055619592278147888162709231,3496097431305362715747455639280,10142403258362168183216707211075313,36601799407016607522546,309522350535431527503634163,309522350427358332196888309,2505855422015269322861316972281,307103760846235939498368762,20446778557612594255219891671801596,766334374129192001003119355150803912468817007252774653,93547211807208868474339047455635876186856820743943,2535573241235889101223127457544,295005647204103772118818571,307095495659967842331959052,295005499630151179220852494,2456305178560938499173879947023,226095842198148417166548756,2416686261896018120986900143904,295005499630151179220655906,33797804220431612354385,295012731618624761379266386,15416493386689754300513593473179477,164844069010805937528557849649243529049,273244834823031467629715290,299847252377682207286140763,93544669293581168094769206919614687116982815727464,93544669293579838785524929255810288908503359070057,232135009168210984311365482,2139382855178826843498389610348,15254075620891415865506705872920430,257528946796050267701944235,307103759981456849305903088,299849024472148353088266227,766329623089139361794613409025748671329717658725031925,30507259837898603319098197885755382,766338758946249088953378222429425238320208962580291583]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 46343066634139250367302365923564204462801548567667542787576085417518653022487940807639418314881813653620009287634197048457461219258581675220860915657673191264443263794918360212756596568786546252990085279747585505795118266322918130436464025986664853555966169327961085369065664388255232055451134246163665531200341837053803918727852156956924530182910465970432871683461939907082896159514667640461140350824605311346926886688626722529640914561457163653023499600719562062954382058809446664885610525844866961135257346468827036701182549847258118341622045207106020436033496589863206406503476336809693306659782509808928286456890797758653595502194381828272827605168609846650746804914534263928412208464672250528085275053405400158011578379355814172393421418364084844796875699168249907011615869838234649727114832139359051768790849632145907649316641676897789163636480348172608640479114245804014095939272757033145510845781290363608510572987714115067174344674846049031320498210727824509928032811707009301241071817812990669234065836846422298621911513987346290827480332936428912758885961715287437731810226534997264689359041666631420234232922647684111389420138083960990812493184605478336443066025232899748421107203011872674563798092703171689656080896578884724180575276190532679407867996814206159007628484506729829933382438389560831961867279371776469850750407877013920480639831657307244176950654308523947974602475126969670595912673539998935351798815558612357307494386328686679067620570577979891997833512287479057525605400690175263741124100759547701001357821993797846381317433196350939786634764444246004260235778599035610816908407806863175927029136238508239107660951717119802713193055900860530884766217547238014793312636004272878050795012197006222606317047047841332303154357571313171300617571933198799328858623532857326207631878315505559015109487272428773887219369936949083399098238801641765380985440074829536567013138488322166001389526068382147737366368076208290418663694131045745354213584920726342123124031186598949134581779800752689418125782160541974996153450201000286124268308433747114581847940256504208852845449470211861332011331393856464174326439995568946877270667950158660118003756864974325993731703890165583638575189073091831553586805807791912971930829005207483538983416226266504860724135663849425468761696472212802863922373256856737859485542486578370985068383453854553075565215101698169123324132225164267034207251040938516663906107983773044693907935304066440281643336490180329754675947577656197099835724915755976747650470284695736579014453356671037515540138387366483692125703607978988137264041486113464768738914630387905087622166542481273599692738469907364172421814172933526847087358017276525832127556621564571178426852851988360106455624847401956276677046851262039262473180884820546526113823976289024020427983680410101372167694188937805887231033536976324078206524109113724181345742090246761063621600120611946484608352678034411369616851540289303741507306205899654345402597062418274097652657085862574913096185351607556365721629183542513504591247980939506590254741151293198184253894491995219944124739610380647371029148693032983321818516016150059925125078377893968491486069680493114013634970394580529513269575254250522676335639855820980866132895782752263119111853488940240119444268601629802025145146699629290760021177255293427551367880815921741917531187858906281683276444318269145454195895429190934330)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2416730996874286876269943758851,6277865082452845832335998708398036985291201624704871211012,305885389230755488955801609,766340218976010012170079630025704699977473066882474003,304685908342293561117286448,307103759981522820003569713,11419027013376445164248648590797064233058476087,304676020473101509591965756,6277676489547825474199717889426700674224485861903286411325,6277862067006827262496767481135055208094476048980197679166,307093872112330767941443648,11419027013376445164248648590797154407775903809,252573441607618231214372233678394138690,307104350853815922052735044,51428001000313350074492481953852480050481468060734059875573829,5709671416650001182430174320750046927195119687,15542774160183486404421839057288010785221260449945861436791418699662246470719890530377,6277859094680280875703566337931012775187307720565146951754,290177175950145429935923275,309522350535479910310223948,3451291182378338793485852434636725202524509164982856680018551116308564,302263925118853128750178389,51428221679669772101184778416808869619407642037687249045725272,307100218206544118195167322,93547390011719972026461228728123274522218422771804,37339579102378276298848,304684726615631593969066086,766340952447857157267577967333744749217092473032450162,309522350157098365767032947,2535607088944868643863924449399,309522350373271147880816761,3723877189607710771740029984890,84416119897888222538150001747999334531,11419359132290279086195436548323473701809332360,170160981320802880477821166983538057356,425574947808184233476792461,2535609513880724191750686417038,85080734143383199721626390246577938576,186110094350560027158496717833534414998,2476164204180808097878546817175,51428099080030888985412033849687092126912095609042298679500953,51428197138789032067772006073930547588732502658540172236726427,33650734734779392106652,425574948528828354851741853,213351479155282403686395988168559829153,19554303001731214255016497054392482,421290148302752420799745628867659572958607164300512642942585184419,6277823172431001843116763189364085777398370759892778000548,256320610803686895212601510,299844891680778949317238951,3179143669062061910571241382057,299846662568260596524949675,305885831952613257985695919,2535592584787088871020418605232,6277802208284490140829027882347415590258340298008082948273,18256278320419099347183525222588595,15416493386690197022371360354738361,3723878399419406447471489753274,2535607095438789152135241965761,36749283285416058593475,2505885652245102110209297260740,2228539928253491229706305446086,37634745028551598252232,301050276248127125394170057,227305653569562776970371274,162183666115914681584691928581572010192,51427412438203787453850326730786265673092986947517456923926747,308303831273901293109584093,30830530399284500837753650449653982,30830530399284500837738257286865119,30992789678531565876401078630064352,483583610546481434209100001,23204007592447390921342438517285091,309518217960358054099689701,25232248552812557963737163645886694,691536856232048340511687632346929394360551,10304662507381364878620179015966954,18256298122621367925345027650789612,127326405920223120625023702260469094773765215083213528415674082045397193026089196376498429,137757279540889691803220888449577798779914090848517,51427927392623382720753986047283698627586660900993631744598281,93547479546819679739437307602865543946905113239818,84415957876310391371615899266912559373,10385792145795528748373012304929038,231605383160464263028231845159649965037926702863083123846109451669728092496154,421300394028643904358553698705123605608343691451348187768390328608,85080409565408413800796561580231368995,257528799168047884085928379,11419288353557716092560980078021512069603664326,11285222542185261425393389652062990963763814872,22717497199323296941325680724156893,766317930853006039331020250174157796930326903749059038,26859630445771010318815,473917517336552123994415584,47374517538169328738787,340167534720962752702105703077131900594611479479647467745617987693012502946294,170161873746775865892836099246052844025,3451292822257975294957545729833001474400304212504871120572450131386879]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 46804697335144173005623517250079845944458144969655280793553846599110213054761871622962982650107180800473499533972987279504727256020431420784605133744887084811870599058487035839623316892396997333555023460330631753255904019157463135105297779043662271213019326447392948390234828986497272767299250781058948623324009341467327860173509235998910308163061349515153071266909047365609314105813432945547072267451130238117929636418081424134226396778247645007439119287242562626904684840549980356297644569762873369876740448476920630200560430032932882721607781325380836851588604208444971873915927114979078300132058994802047464277352433826509056098065143754143832448518122059822492760392593810160726394521821110163402999376836784654005652203550553234257886097248935011941082129461774492693018230562073933301485574717456842564980865758252355179046420680947045918583007972313534591859460687937510828453487075799383077684677395188195451983631003284859725646210450462344213305726188985484905607783492905380172661512008961006006460989557413577956314638085421531610732629774535286784250172061696175841510944401721599817262537231211765753954751287080576245213528779367592939037375322591560513349671076956704249056259072953630059530402936810182502368318739033547166767256102282294086564763527613213573278291964360803962679764838578356882548224357981247964412642786205222989402692754277291995916822613498473037768333456750066147906815757998812941679536464938993709233030919688529721663429003849528471749421764107145928477716550756748056442560062850152220885730369994767837173115559883558998792894229200926612854296310613041503677663910345351567161748475414976803578907576137594255670732552973812008324042861770626569561690338609412400391328219899577665671130022637288904197748450842934829309396731022040183805212437376228419431296604992548903063800317333420469284772722002109972506976730092373173162197972435971836586008557449427591702354278422253359650061360084304046583164601464301820675961631461820914934204706058869736891668986918056644665621978774532733372696896122838197738884643620503807598524685827385230445545249114339069721998714949272923860844343854356492898075936299759003247072228719288688377651277220075134802731794085238921327968582802036792699813220052415903789137291670997915542404787257149140972530407778366656053912463977827632940853569007279062870958742091743271918961433022812735284673237538482580302410239717633476577836573963801720376647876615074937974016875021017189375592658324657986612975752774584512568666562152693161502381583357329840061391099337843501567837338726263674697772728153112187339487992032798976696833010653730993595296237871048565042476040375536654378998803106959675929457539350248596974126946147279506072703381788910170326403482161353793461823267594014483539023720096617588818479450794735164396970075695496202234510162978742394521687651881230622324450408076751942204755511738707113213132083009533112946029497520318167537023661955520296525456552409292450484440707545515237593627124833677130370999924641138594638987353961643946825147145308084623902059729105684562541206648408682530966438685471027871234383668924192123685033616440288146126644593281360269367925665062672917923404236179621918374522718485080211413)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1897311298850523242727275226421193700637895093607049400948174791991639003773215398,696960766443924451971751428546430065124067,11419027013376445164248648295000640704141828922,301050128728224325094220790,3793161928547610526921206998011,93544669293579838785524926831316812859053917316094,766338759793857078910751804888882809999559308478948351]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1308826420745873911253032434557505136913652405939931396232282272711789660583805330348731705459202637444676244418182027289064559896906932591749774448116560786253849562774989591297194903562659183975831954874190830997395348671750231889157401675399120342215516460911391857940521107945621607042247489003282629684227628556452541249987274446078244872535093211447192882809245191205434683268848450647242522172504280316988098364474647824465341954838539850263058282047521757680295839472742485651114257291397133254086857416176501643716917113612028640652507728888585646121029435943798987750226012645049721498092584518409629210674615953579545590760612392442593845979024486711643328084051619530530451512898278104265816789023929460977327329905331755519351239229601690543024395048902417912060708416017022749026077126816077051530681767430668121411240800842842980825297243624397618467104706319977775103240078446635768851582901043084851727081512974156665056578598690825252822956715207670214526167302803337788026803809029855477947478202574878637027156639762513126637388804382155507956411375569311738021580012698093006701085608944190666239228598216527509417468182970234230416004582413413994955751278615726088796413088448109946127102745029846929955960657280457103954111542466834651399549220140838204227588703159604563618778494824539590483989489020558336913120737208156682143999061044111301932212638942163168324171655031660210092184147460350338845685395299951800609192732303135140954194795328414689903387314919549134902131131664875288427789745365475197280591624936649692265632160011201679177933755833502052203932651912870186036881779927855834223288497634095605024476717674500435636484221767846279250575039517228074930748351300179870048835849731029583079744248707170295834921468564912950278280095421234699988929767781728870396878838485461690725995901500636108446757132674775379046911381689134033363975581143120424904333267082290699022784942637812821356320666638606691481794434592187000888949063237304624961810030969736239181277643544402952297726780492697463739383753482726092271606970638563435255048028823888600677270227496162051028967245819052231038984714895997817697829587350954965081312174750343400958014161600518116941130829463425459315049896805174770555925825590061699350176804864196618550865846765967251077094900656274718524437960414406609292229163631843053869062577650783836830449089482063752648320301494761980928919161528388686765833107771257671101945834452113170317419602063957854530801770054351400747739570956033535966696017717972188125654550568576333086393859979183172841804090215409005320172656378023688681624451921687062366849098653560266783438786731401741355706038836072598013485778589024960422817378676154216768318300043442151082549137463187533245517320431601772448212184038232125280792017366034248850538596119870573044)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [11419027013376445164248648294838363781656192005,257528799168028090997449738,85080409258360598431794585271657964593,1862087914927247936883016475700,309522645737393087933490293,309522350517454505678578934,304684285785520988619187447,34535439787401395217656,30107680711777067640057,3451189147836927518669245230509284881665572324527782886873647185798394,81960117933698051878114266426882625525618104698247063815857403,79750578122841940249244068549913526947150075581795723667318012,78143640078582949973702106457572364344627872588012930832016637,81357516167100930524786030642254689549672278575578516502619390,9637098278895562147396617126921746286251637350134160958719,9539018564280145260461682917184126498500038046314410419456,9833257708126395921266485546396985861754835957773662037249,10029417137357229695136353965872225437258034565413163115778,9735177993510979034331551336659366074003236653953911497987,2169098254481609845396737533188,166172485670591416561054809473175430405,3451189147836927518669245230509287540446082452853658699729440465888518,11151712112846314364934975364545932863573763335,3451189147836927518669245230509287541419756968166839061768966386230536,3451189147836927518669245230580070261991325839297741766020899496273161,671417286112854440985512070569023198571667421276031492537523119370,34978161645170424456459,3451189147836927518669245230509290864814383826358719372461394781021452,15253956775020424180203468629648653,15416493386689754300491601089570062,15416493386690197022331776322151695,11419331909700681972684303389971263345061700880,478747907268022917510276369,3451189147836927518669245230509276904025640884565937278821824683189522,11419027013376445164248648294838438549789844954,11419370021325777117792211287927295703101384156,93547390278504671168124556475024492598797668886011,1897340247425039681033959357475253253662672004587419318698000409473743098137585151]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 68342865966135791705578563457527090523006932793578773893350227389544950249982311184543663467368215312937905231697444417758280197828258654799908200160448786292513754557994090530547996664692451832036553119697151559054299559157282316974426767365636307922738523551079389776682640118708413806278648034560863465062318160997892635254021126332788051666576343489839172253593164309232431800699073321087039601606550206264598192032521667604353495516453119059704052717164738392633499142037814638067938232855714038585620426472035596204909273863481524648217405801450612363038811010830764253540571001569039710578699343433102908575389163365202236113886851837204412037455303587098518415261745379275089726698706280510570087543853187031939726364494908931458309918972157130128348100687789558716299589960319959495467106599206856149604902456088189560534945040473609851845012867273233300596765678321049903894626267752050034027189147018518587191273595048220873623466229717691990123409722496970765133766062067295884286432870068293360459327512983599940021385973083205757155903030384927929277864929663770182142536719384495320403672838440380443000189900123567661217139030994127694338053536724810562997941445952675350156566314875843706093824624476352752454800030407846898135535018842609278372022226917974781741315781559221288470658446902681204089538446927204027033098117198239137885282147270894743426761103641065733633856477862800859902528623580460769391461574701878085566492271407119013308651604019690186762464073797751815370009464954734804696166087073483464959344835937750766613491104719030071880400720281067226312161071519481255450967181587198302976228573402533775951594973934129064302978931685665687666903576500389430973963029810907720562394488837349186784823981517008443031673457881711150801279655893635626630167362902208987453485752828858083255040563693618264503958434208188703091795360258955695339654404979986593008030135853183406774455378075015014435490391027794125593503243402242535962003797325025693522167377878158244780351354508089599583203691756816956327098915984181973611912377357334998403011626386944372668200872615226110078642794399062068096511125619698182537574410061118939171240556976089863576633735209003107553430840787496483370317534593308324544072160625604958324050202397355378583821915310499708916273284937824715281419099307880673697549618456119852537474075222688337941895371146703476854050300232900275410299901372637243238318653816278595424346145299976759194482038070768008293308553247612553468558942541362879921631490398413398594193219032675368704449827114181905613834316190368523240477994734085151909752309566692396205258892311089990229727201594044836089599225180946837786338709696139405091401352004034846216923314569656939450063574565743621387169790527548892554346533851467613305742752689621158156442525919175879907834944995346487134614477589869926526153742903334921711788265632711015221763939271498753326013311431976457092796223185229021333743401490975033419679304649532475773654632599666517708426048423914521288)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [93547390011720637046117231287993028885932754249238,22828256850140071304349266924352416936117963120879065997368093237252881630571317863966,36602159508052907959839,2387036154918481664667370563107,93547390011719972026461228728123274432044779087401,93547434613210369087707511799264599796794416080456,51426725802375786284644085623462302637187512381541124553320012,421287737773062441243804349427402939656434676606953379045524514381,10004897208703375473402620413437820498732678782971349837390,9735177993510979034331551336659366082415780697467035854415,10004897208703375473402620413437820499323046659720186439249,9833257708126395921266485546396985870757747878035622995538,9637098278895562147396617126921746295254549270396121917011,9539018564280145260461682917184126506912636163809387783764,421287737773062441243804349427403264214607251994090789515015890517,421287737773062441243804349427403264333466426778142558806984631894,421287737773062441243804349427402939646544458461272902879498348120,421287737773062441243804349436043733153238017492400104721085638233,28272141499080110232938456929001187569681336679163410181533544748381939291,37548951315688503931163741136017527746216915464176282859321055893267293789,1556482494999211609870029334091906774497083524006766570123459202369116184454365858387175876190,3451189147836927518669245230590959297894936299876832594218123672168032,28272141499080110232938456928911935586233184783289425022626998633842878050,81960117933698051878114266426882714669392995761234304195372643,421287737773062441243804349427403670021287088178446467330236229220,1897311298850523242727275226421193700637895093607049381136297279591515165559858791,304676167236186241732945512,1897311298850523242727275275547852879055329644768781913655110704209130776239023726,92085665541178270365921982667565519034531421005423,30830530399284500837718460707808880,252573928623278292400632431446867748466,2080011867345974132076659447647800379876980,93547434613210369087707511799264113377230348625526,4090275999424091673941211457146,3451189147836927518669245230509284882476977664328024252536481651631742,28272411106775308886775946582874739123578757849837774509017188870789539470,421287737773062441243804349427402939656434676754617416827525998224,696970071039894946382862043457019874256532,93545561350613692515363622798929174886077296977680,421287737773062441243804349427402939260261222300614318743196149521,3169280048465509030704834193171,421287737773062441243804349436044625608979603360372618478061102874,3451189147836927518669245230509272915854875699330678477212715671758620,6277736354481990607551355272970580757928307184649106794349,766325238584227369085858797970041596426795308209842030,51428270740485014760829802746480619302715885016812338707605361,766338392098963347212122631134744969099921790424491901,766327796212098146006987627390161689779794950451799938,25962752021863400093065534578927504,309522350427393520863946648,766340587072404268398882536289213258160489325978363805,766340584351419343566499936659571617002591152934135711,3723878398533602470351252268960,1556484484292157249016597955620899361804978821723491887026176581506739804312401469773351987111,2129510768263911259776335062952,270826244899466171747706794,309522350517454505409947567,766338759659872935306358162965823253702260377301460913,309521760167592153471821747,51428221688655085773176050429654559194984398074337724288378806,766331816322898932263284573508398961453370132458284983,766331816322898932263284573508398961453339346132707256,766331816322898932263284573508398961561478513747732409,766331816322898932263284573508398961453348142225729466,766331816322898932263284573508398961453378928551307196,6277844121960177633254640858608875591482814712424080779197,34093528557769791252417,307102579389785553019348930,37487819605291030194115,31879811257309774587844,37783489987423336540101,302267762221753456221333446,11419337378809676327431547754432420261840463815,284125610047548080298371016,280504588657459513487665097,1257893372483076767402978748362,3763492480381408760679576807371,2228549599512852503118748755916,1257864355311836881521593853901,421300193161418310845809968616440704320783178240255431054835754958,2109703731620454446423601915857,10385237513598046985390305850468306,28272141499080110232938457661090083622793786930958981774487810990102816723,231605383160464263028231839162377907025801726744741972976646267769598692501460,231605383160464263028231845159649965037926702538406075176585246687681387440085,28272141499080110232938456929001209353735562346767841930992556110670407638,15542774160183486404421838654817892879564949649739288266530597836430502379494474459096,51427363404332790407285523964641145699781230716783991786481634,15173035116577784572363941567473635,6277676489547825474199717889446521013332215649803328464883,11419359132290035647761380459975985648442451956,51427534974990063511184143588982714334143789303317239581550584,69998431916106123277765109222047329020451719315723315771142487385420439379192480144456486318110943231]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 354619702665005908479262145664472869329328211257776453490702563386740999709533676735879287368306284025669093455079763172018616041572670132688015152868356916089637578536455427892181223855533132799051328123068226561621762890293348672311478534555165490977768688726124522338440822708830653219447711981887098505618015367049571397622282321552471562736741271863093284318288008659845537265178866207653209618905944982940663832750120496365136519174849466647793366248904790410773088405747391584771181559737687122318001517779976391918608047130965714863331029981756437295408948846622172676203692417727124119266999140635672121379903907739015075101634875264148969715535456974393190949025675317541430319984991011817294323578133749273411166738010426671144907002741008002040913520756946449721727925982611298268934989437381526521692900968090915616973882707076547969710303898465107522459163996064261771212583307121407776498082293896444091167441103558534108558252399886834084500571776923079885414662718587924744072441246684896601158216435142630299475219840722234977538506575667984205207512083970087736646587509239872004378079135124508130904795893560963594466010937729603263940683552726646265631133787311758218424215738438106883575470201312136809241729654218965891201069454686848690463349384019491965101809505679286897033956996313670996025866985593090543211149038002277384627906776258620815076707816199532213744203307150743779108746424004353690144726285849193504830811405305125652842749853897102054801538137555231739665081171275987357539812736260705962966995894931022421692034291598083035647833133402195790917565335776692242855059051148560054453650517331941586654667073451206344813465589069833899541642985278744496856856477940409667973818367770489672700775581144908747002273299513480412777068941697745462379466357019923864488141473341012559692523374167199933281316980033266288421862088265032801884004039939008098545344962424106566529791176015006400773268960471873302896567008180102201328499704787789268944743450396026321055672920173397069926368657330042757436689077517005172183123900846235731978539660805687484355691841180357843961145575374834239284236641652405855269325997029743205175431249431108698957923418860401001966468353315663397571154154156889884407616577473806464967131814170647633591642952014713637457445660242732790425560834258645137632883090545979505738444154795764445193581560978666249464592816825528865188030932791514225778684947307895957962756236643737000511788445375078136312680523446607743942854636900894730011428703941134060178518118103111458873222772352611286714243488974819280818423544609046676147318258291750173717160174202256453905577399916057078810408336010029778310377503558189016092824095237171259358516970230030678814322529320283672738990550019869615884690097570922389215460799675715720847203725646144635615696433319572978228801889247884659339134051382301779937800149438755132689135675489435833747215321213762028299056656154983868857959850090913289329813112923823762946129561528585060941110819025847873184748005663094149272265712023667459007220594099371094707289798667307361946150167018946352207015923482870740840121395854559056492900961253150686255392495736745310231684882367892692796791276427543328109073242708404346685)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2486041130340668893880459798638,13381971624003563297959823989270695592199366797,766335836299906133040663603235862021504385435672422544,23204037341696174039784774274164882,691536851607124102752367858209905695303883,51427755738161413569053825373909942263826115627732341664164051,14929656102436279525083733486217430,2535592586705640326683054876887,46773628239752292383868226116718351374027879917916,766317930853006039331020250174157796930326903750142343,28272141499080110232938456928911935584239099351182833189745787911766550920,1852162631291736444184986134922,309518217960325056939207051,499301269460948690666629516,3783299521305122719464814520718,31731660751601301825937,309522645683327904588474770,305895129976396709213677971,30505942512520507678364206554196373,44215688136759866504015519852659247856565772495255,51428148107903516241925170811689509912219110150865796619217306,766325603959642149652772591057769843024699787469662623,1881896165367455693405659703712,280503998127444381971786147,36602375933722696133029,93544669293579838785524932882587675694793623873962,421296174957942523324195183680930447650081753335790253882798778795,28272977364397846422001271603052294647531792623392083386819464908572993964,280504588423245939216591278,766331816322898932263284573508398961453293148659001777,36454819997761696737716,28272950397865143696906140357563342644127118442591425038281104353524099518,51428074413419717553243620275839497999612298497818828716911043,9220259512242713555700478856500971858770306507562605554117,41524357310182395750216788745223476379428176804853003745566836009718294983,766340221429119209256663500344389723682259578272524746,309520579377813059704039884,309520579377813059704203726,2179000564984305291657923144144,164175966388940423155918972310006966737,298632719864896031839660501,766331449966186025423261163639043121979482369166682583,3723869935610197326985517902296,2535599838342042629388156316123,272039746034283752553621980,766338759927525437155167168352711769792428373733288414,766338026723554015815702324491200594859602140120492520,93544669293579838785524936509365080495485619546601,51427534974988967161943240932437774520034656691320970736839148,93547434613210369087707511799264113403636613556718,6277802213400281111150024313955771022478951338647051577840,6277859091757099336640960371296484016683143040595483961843,526612885068588309275874782505308502795906144025084136928559278580,2535592586705766442863904205301,298640247019289188102187512,51428099097991282606571499811492175036162497637594053700135421,298640247019289191323576831]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 95515697240435171096514241740676917155797842574649458632320559254182976444503398044195236912470043453792439328189303660108351230275987739616941205869774150108731611758888286908973524217102304767262923345760576305542653056968237130925079865595618228702750517209327294174543074712369316650723980780754128216707547165859297857461478837792888262478152457393042774331772440727612241619147474930325433481070775105002981523415977326799804957498831262398593973912878499587242456630816875315249276401744437690557384592176826248810960811547862139052037157444068170362403122900367933867759226509584514455743799076930321480144295819993182302908205135392581285102336330119229401376537394622677168076892701340992294949288863604671299028112501877040976017257616563596891657806558738706125189771474792110349911010224028679519034510183217749585978430337000945343951908101120445726991176143915541503022768744745876978595005023821149781897282044585127706453479615714763675332084414931852883865809504377636669743405031913557945202714543202422353272886585533724208822601032381049217659828340037991258417910600283511884112442634140183743890652926794350370210245857548982900950523496930354743551007390667401089252220723088689799133713386987381340597649577050831420170047161297393058971477613360935149034144339261478607979499884783333062399691105647032824087488319063602950006552895977941524433605738446239695005835374609721551461930840350785361360677420606341844702280101723184111431793182449050067047418700785255024156368184390108194708859329750718641750646168375339586905506561559129880156304476657812688248637875569677410979848412133201765590763429713277533060106363018496771830265799208416157361123475306562949096732946419540640429972093258432671769101692850478463808436140647241489722158747001298690931281856936298099926859192507659958996429701962884299486171184786050018854591430188338417178092589800026548427000144853371077293281198014463807492578657982480203311466706272926723630109223004308746112418163922981130823523917456822505847657736390500453932483246394662631114849991801402957565905850569184846685211137003285654876797270925827401846760914217776889300651563441862005449190288843862646427403147488341812621262426660827274722556122624460201260791829167564905378131092019910488876204362597889773174064885623170400359234775108134541479558825453847054905488970041250253150865359188265053709280658320475000494074069265244794433276153008140083566256626391803270257252830073787030637219929430211751901406341209931466055940196373056152317349779765982097597903673810682307539209728939765607107028696020891997692502796894252840676607525291909427715897635026470748571624853898972099019712607631145617016774155880264373828299151300751243232415970556705656888249336241167088068438781883331718311766174586613274735985192253603335564762920189992944087473768363121946742346475560626960355211311685658738226973240737918645606928667151744396295086759811032537654217582292950965015929735298769162597947862706481486947610947355632)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [6277865080625879626251042379678560516745452880184108034612,3723869935314923277035865156238,305893801810869579735673487,421299992073462465943708760076101238607008641864258004710503754385,231605383160464263028231845159650009650308794527439198444227380882704098929308,28272586346428645365934611918472804734562786543965069807445547796916873934,1897367392380418179211200292878785131928923744838275108738082376951803961079507703,309521760077504773130824539,766338026723554014486393080213536789722790142399490910,257528799168047884085930935,6277862087102697810471922853994805146997064014441454250942,766333278002964002825930702387179079892375329804921791,28272141499080110232938456928332061750601772066701236733140502778562653120,766317930897634752983022794412382753327636267639516098,51428270755451888366950093824074601285058014793409909136567236,51428221688655085639371579238470820345770088438447540488383430,6277832135453339354318654672243629963484192016533497850826,249920014593915945603416079047754296270,93547390207725938848569356074642574252995518049231,6277832135453339354319983981487910045435341240478920354770,85080896392756504340593674185050205147,10385792160303081305601933384133596,309522350283216752083872733,6277676489547825474199717483728949884482173850355845835757,51428221706615843164063968245459757800196710084198393751284727,51427657673417325780125566762181540492107851860928235763411960,6277847101230060994050885075402368193208150137553237584893,3451189148439676422801972779806539793473996073111614168636651921124351]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 41252375719924562971417516091254329375693440531898481630562385807429155464547178862353031614850051127849628957735851817499910058428098067297197992721179544438055613375227071568238196815103519568883838422402836314259083730484187612869081404148910855458141192252742423067969279841717370334231600909631416743810636224595923494153834052387477318951804137427274035265377248913711218577443878793948465714276824711457871205101945049173517957193485254823880323019309249404392627343312260354144929465038512352006430723170706029473636414794420314671194590191989743026176735818110798283912894398954129493622046502876867447372741914068551597941330853274935531545023695574300423703621707453130748838613597880589324602716299309092379206854056148865915729753033009322095655310413290895769470975023816438379291421138768063832589033840110054032774922143622009372967241261417508713730297100551725839483278837922191449359496410215031003259330860502072170223344903276513980297695531089384445679093695131096032687700385620807590901771250990410310955706723594164620851022803957911550302354349373429597761484868633845781065860887763764723616261021994945434788867016632071698243300450071200438740252257429236100231792743079593204943716695253713316790203813071586811644405345103665186186007875987712111462141290999230753467384231275844721778753379356605219172695765483030990097317831958804332916907035805554868727053341375023792368361641474993789837722213306682976595926525377749835293958081093851031074618058032906758314414046891956811296027552565485940813450379785264291119022398994864008294633630857646921080114514389426960996528676239823819555687777039623795308183346473854341374814348668435295003528737926205597189696302765235253443288558714333381238209036894257260346814605835093679244957596022386414244185932609295962103700661988857613210602739091411340468872910261529802949498012200325650662741421125977707402904538468249950059369604335205651539642396136727015589558434926598301383174022162544629532166555655432108602798339997717107341872163070103386868468058758391829337616705246555372349435150045908407547018682235147998974190196921778627782620689568094274037558166034602589527638766297577854114159472210699325690519412843905154944651824062338495045189971052971963156640033015051946245752527534947004940573260198631697520179298622775889397929321420776241634258315784979780195139978867409401264406091549507843349036848001111768506670346695927469232415117840664459931338413047845645307950855447057829003694093543562139039389638885080516200900053262301383218676889942971025551291189874859314205839017076563774405624362137926801940115408259893366613207873599191247739884676185790060931489068998065556708613073074552780996086925186265387350867281395982096621073057252325599546376853533479429955164063007196735233451170136353795037292269671666929909239658508308801870830326875344042795168644447043531386248768237237076624)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [766317930853006039331020220463597739164480538139175969,6277859092853403829040602709832409294456892186493344558116,28272141499080110232938456928733529621986159129555557359449017859774229541,6277802214497031874351959121139393762732537858390024793126,84416120086082913803342902408424959016,28272141499080110232938457661090089068641210269462788203953719345052658729,28272963881132700508210132917977380464190148947441916167467468718677077035,51426725802375786284644085623462302634767594454714656631270444,2535592584787124941598073859118,766340952447813601124612087210421437231213435650583600,766336930597331464150388669615223394218102120946871347,766340218976010010840770385738367274638283437759015989,51427755765104927940747988445052408652997512583209113215052854,51428221706615114063527674062791337466098057577431273573723193,766340221295314737400622374687473362185201576582589498,51428000964381965607230964489052280281230565406640467952806972,31436620992189586910269,19489294636438195265903579528049845225957281499335385191800936982594072413538249321547,22828256794951167106546404680402768346017988980324561201523942543019855942381143862349,93544669293579838785524926832645248674728269261904,272037975092747905303882836,6277865078067270484573760483876196027991142572433492683866,421287737773062441243804349427403264214607253470028497990545714268,28272802098413223272232402217671718306488799878364084103781960278934301812,3451274724922064239968292090924223031202089810473479472253694698073208,295005499576070600296901754,6277787238122995920267355452521137729923851963770328067229,3451189148439676422801972779806539793473996073111614168557469098585253,6277676489547825474199717727187244179100130760322664639659,93547211709207546801088961726858499844647752576190,421294367250722447306302904573962638399131626274733305179646897361,220050179884031031414598875,766336930597331464150226400420364985776804123492232427,51427657673417325646206757372236718746777937611037977437547757,2535592586705766480247299550544,2535592586705838449880407911762,766335836299906133040663603235862021504299655780117843,112926164653263061875808709855105863691327560254170951140492055179376440078695535865698666829551119799,766324873208818036360129247047620359465755450182741494,6277823172431001843116763189364085777103006582957279555064,3451269787403957907001060453720632573099226154681857299997391748083197,19797741449086814982049944230342143]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2843375521234451770888015622633299221899044415422253078959068967648382257929712118221168771647671866367714346461456110750071241598363129498947501571454883112898683276035628913438290964558743114655347351838726955900927201885177269666322074009881703718768426356211053517662375066727032985359009953202585968922678800005752346243760413658477093232987554263687911517967579324598651503014418563022533674538169709784938436739253306641406191508259867576713959997804580066424098059779774457554690753159984940218765205166104018814890819414254056561808067944434730453955515535669323268705310014097409357826803423624955444560062361216939360153985643216826359762983942743320340710260828375394978740352791811829152758668048373351849385161424504839811549947564770204200436243457832076597076795833670899885209354084484334965325703557128297613689346346226498100502635636026174906557686701588584417275198990261249396477805300158133933573982442010794108188946563099100005916763558861733482858093348253397362292130104291805448832497487858966654005972058618249515851927600175971300430925585649640810986044432208850392514189118657911283761687236298638589934002985227005258522282301914154026192292786589937532103176195555037066015514133699898644249099951996741850114693646927303091894430606445201631445282576876296443594178959434999741978388505948522322667191194971590901289249598108459914872816007549503577811807190608691739618689562271955674612122512494117377240335634916227998956027872870416640841415468378712048102586854319543109362372430194425188289832618197963139041781057825313593567393023912922682535355256037488279577579772198982286513006096977768349674512781888240380640922866771503547941024712858618670029058426913247481299522697802482693137168833873868810199766300612800731885968255925076053471969948650314958910258469886455163892312755232082703830010244180743374421556863808485673099428670841564358081446763514160502673254640988000846881249995252642850617736485273757617657912823590939068581138838528668692836244914188795615990349095092411636813350228711012718600014466091882922216982285415599759386717814322554616663970100288226765213122869576918310703851079576176938369283193364121576041769920366040189026491126452123650261900488114960312686633101152636925013219709686713713080191456471040930857193513853110846624278657123913413921089401051288494337832534414664105776650322040571673018163626842522274266447104322048463832073923038716313598103062480272438044300648878442425333650626996390985929573782948260420575438460653090422038762029401277954116656482120281801604212491186009145738486065874897121942697048986284554770579753297850463295757291642392808917999276161254256302738062824131814168840733808187400695491187716893267674575842797359197552786446924257929635752631896048583402079197177186798202482645285434191899786806824889614804892868768321222495547557888379500453064512091276042079589783526590314726345713713236474955123508199523065735604066543567466916138443962663094672185885992)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [62478746394136387097333625545495719437,642526221317092234733374724950148107415056,93545516749123295454117339727492719661336363281941,302259497341767517914639894,302259497341767511475596823,766333278315266992409161921630741173602673831842164249,6277790243337075895435759053510645912221778559923553316381,421296375187664942728483457169812796085807068151129964496555355678,23071090406479383240411337418755708209347888400014433607563423871057042562074063154719,766317930853006039331020250174158830254239806146227745,15542774160183486404421838654842418795625636606858191951883443166974683672589818965539,421296175129582023901174735817065477019517853314325708734419349035,93546988598306398637513875943307588096757440196143,844453766232948293503433504878998987997459845072627660363352146427677082237109112187089518239672290815651,766338759660052607719568066039668500363620742946107046,257532193476997654453530280,93546498183362515494378710061325662037428806102699,17850630121091625162952507038215856,766340584351419343566499936659571617020605536679505615,10385792183277394244725372342644432,6277862088932027966333302375208012231586635935371909934802,8564477174143888680821696924044483201688874711,26861594224124881776345,766317930853006039331020200650506577623485082839559898,6277676489913423896436923218722920711071492466966015520477,84416120086082913803378940003683938016,658863766021016652439493640068185622982370,421297581372121008805137746850823707812894288160741887649162473187,15416493386689754300498198159339237,3763492480381408793662777601768,51428221688655085104153694473735864948912849894886864344854252,766333278136817474677951056375132115471735673463254765,766317930853006039331020200650508349429650482940096238,10304702158945668765400359257485040,766325603959636701811588348896085479442603053440839409,766317930853006039331020200650506577335243708887215858,3070196483124643542324197961459,11419337354218552707699718803964982244226117365,302259497323739918826581750,1897311298850523242727275226418199814355367766096203586018004030924814469838089975,226095842036003434733645560,766336930597326016309204427455957620289112781725380345,6277676489547825474199717564908154266548411232012372750244,6277850094385548084882348703588393395217616867515291676630,766339122849798349540345175978444888188771423973814231,6277865060162180516185943962271689086595115907531869728755,421300393734365837800474590281021345193028575053179424248886996981,169185326565039597657486649972419780766526110046466797870615266670091533496319]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 256850134924980095484486269706633467018151194923666466481473927699488342393767309989970660835891855324625015022629651065799236787126141573448356164310679936687251524692035479096752558290299836107158487774855510343549607750623551009202857884821974270708318883006189571313508231222264086763117892046386093054586289561579730304529909813354178263784006529032470713805635673819781217986030427835175220244540759061233638687727480177182427592892471243141633148702725002245316435213998453993566236783661607468875804901068303885576081617842968227537077082182015996269272334250195038747760264551439880647494942689039461602180750433699721264968875443239644482068957712265647209201350084220059874272644025996728608980899306429396311793232945059731681558829535796035798917279764740716384174526582044591418449398352303048613609260065334789560325654126925622912243356735049575392280970060611993060703327487586916584699467473871863326873506454351455737196963681645252280131900153832345925984313410654012155524266428913265148524824256106206464454868147418304973124787011608581425800653641154913085515160904623941965538497386318259718172507832984866368246445325465417249094932169639564542791414014304852060192962467469249198935972934519909398629812296860900624783967959565910746201548619571674291605152205168223502604588483811173837632450292769285867031579808258664272257867338198760750341225913484540054705578869960619341423805433576776864121301963929019014791241681628950891490155552066329739098895015761366905885545592950066753951559601504718292678002459104173074057140531326354254294162229152265652515258250176092876306307336917935431131390035608420532580847207317753745384019324195668897050074158844260654739891557461537472378754858721555090294796226646731974036033541985888789603937440196109879284175158852776263755622161504682576357836857850620937424778955614589370250800794852514593862433202984519338149443916997997559010911823932404945205817440258629352249130924981796789003296322461367819983778655860333047627549675003686934894356744050933369339015282637939728754939001047880424215409097185508444313929727485422888045539710362636607802235856917583232459594354659896044954864469936271726153143120853493943936202285809299700523064158525024998165487525949237582184677133286087642096787469521693657929829173146757861967180385071372707477502910553751953079261762187152999080220161688201835548774001220866604624847497410500610344655557845509488049432727972068911603071244071171469529781200892625465467540979371411156688422226630303052236114081212112585677720759408883601068870561119396459986897266062986901086430281007621156491372819379172258042350553754306514267791234963277431298810691210228239074375071493806962845575970956970536341142686930949224066583136527081733168676568281706657295186088388579277679589784479477763912983941143505288798393333511298038416041879954854260814111025990238334697931987397940025208909993122427031380747306104489016437488339070322238487604610405636122294807311197725)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [766329989222872039238684262564077953341629505140437023,6277814191137128262526478697239958298774443007598199582752,51427853865776745863106727876708330875158492798679080355770401,6277814192598629899857381615443643131490726027254132125731,6277808204826421755148125734946883492879194496898503553060,6277814192599700422742520492762247420250761763079874424869,766340951823125950866612975926929455036106237237538854,766340951823360068458530229154928841634745863734833191,766340951823338290387047289093267185659870230569300008,93546498194251551235848740892153649475245388869673,93544669293579838785604176762908626568830631817258,766329989222850261167201322502416297366753871974903851,93547211785430796991379177542654411909363831943212,766329989222801257182889059791285660533265494105665581,766335105727373646460817668623873568452663425832857646,766335105549060244999850826316368593394195286356930607,766335105548967684872572683491587822271476533785014320,93544669293579838785604169507582605277197352841265,6277775265501582905510649527865658645100846377405250809906,51427534974988967161943245585547056142928226504097284515704883,51428000985347572148558059835349430977539472675217040206999604,51427535058802432754824775753727406886434887815069058500669493,22888965234020568148256079539249584310710044734736279218306763862259830171480605601846,421290951771765568636303535722837631725083370205192524400237490231,766340219555856612580091156455389093415620276271722552,6277859092853136220098220342354710865837620406155272794169,766340220983245865409146139484307572509421148791124026,6277805211671068501458949253800346089931570241548655538235,6277805211671068501458949253800340045302472168402782007356,766332912449083370974031698576308275933874812087447613,93547479546819679739437307602865507819134062440510,51426946496701274749830064615919873804585360475864522818859073,421296577035831374314847119858207131246409634648526114079865319491,6277814192597916248787110053832243532492095765321274896452,6277775276464317089124691881781148371651322793324033880133,3451261559077628698102208398174700479109806937349828129869335329255495,766334374619884618620983354480405215014968740965265480,93546498101694747433353478830115756253804435353673,51428000964391465546279575616956345082428869527125537456402507,51428050013232990711283335460576102137990958425236791522242636,6277832148973567620571315320191952472673421824300873429071,766340951198705085307755527963929343401952115070087250,6277814191136994458055287513501109084464807117429163700313,51428221706615113885121712474546352333812311396244381525880923,6277796231109328641635411995253688622269855387002193850460,6277796231109328527297213234170792506665115286123337494627,766331449966186025423261163629365073711887720249569380,11419359132290035647761380459939857877391650918,3451274723917629882592539171778921395418004548711828847070670088319084,1556484491577639883784278657745465387365325378960714036036080132756303402362009655879010332792,1043057917298467804160194168917762422554066920182238078474505444101388997836347577506458284155,6277814188579768006139780957861199805888378597275935715456,2297879079482057541085809488001,2786652440789937390935840415088228557863524045449775537295402404354493192261087362,2773092081736095763897082097796,93546274974460045495304151941913899633649783320709,2069063686151285674116052659822456345735304,766339853600600678115040834818368759256906101332848779,104508518465452480920612734015632680148686273720462,124962604430918696984994641409408938234,3451189147836927518669245230601856973699567966807523134952994698670343,25962128096456822802563099506815241,309522350283243135530086667,93547434613210369087707511799264113377230349152525,5709671412661667801437751461716731398862975249,766340219912668535756581126719960585777994060367409426,80427705813112384330992875984885952787,93547390011719972026461228727828054469267093205269,28337333719231024771351,766340221295516187885152948635377182257406201080066329,3451189147836927518669245230590967938688423138033183829471264148566301,6277676489547825474199717483728949889204612390819529273631,93547390011719972188730423586236495767264547844384,421293362178834952103991783176285720315508061195908166992065212707,18823967907037105192126463755956516,3451289524619407527435291801763153689671834131969577596546772605120841,3451189148037917376842428991965072317558710885457476702590517086499253,766317930853006039331020200616656654746341857421439428,190000304965568805471453103936167311677058133065460301714294075629755714549313756329718224,27585225991437224429773004887732689,2416735828297344158760883073490,93546274974460045495304151941913845601452592378324,11419359132290035647761380459975985648442454485,15542774160183486404421838655430900075011766537366110099045884775444673048312181207511,284125314881602108250829272,6277808204827179980484875776133687243048623634927253205466,51427020056488332617156448836384155887612788974600227309138395,70000434424325643198077447637990438859757014521387346404846885496622839338600873088767083759098868217,855685300840834619075983842140029022397092886751904730486976142199501444992281612526568989794697238295039]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 18853844339456095492727078761509251358827202845988168974221381798066852535939366711228676706315924360352992976720929217243227905172822104674512063803065777467986058145668409696508197990492493849192073653001025463712284497734638123472122610656176095470710661671121125383646492764323410856720576155125199057011754406390250167705205228139024034987325896210402589621667619912508623460506597347207482821466971104525715567882278682609566470296583267911437757365065962292744599542406326234446249037177199915991048484060154089932881014413753783954947887528201844653878021814583634329054018771480304699680010527994988588759456965910694788046323394097145485587697208638632348100882969413842546972830425143723521541987195279111213480728130840384778969194640333903500157396920726608400235560453411002798813915086524489810508215957610257069850045463154012472160010315535086359420801060211488314877350936846827612026425741001111691899057926372051407250096719482298943054965499414362459035908023628816106718845059818772276286910210422707230178207502889212008071894169322832574661620409986394034158657082837277860342010740774743927647692111358749928199838353401125548703500713202973922078876178332388963431724597855721258954788737532818463807320394915447084189069365416651555565142800548547070384927643023540650681225319249751795926478346555801310804139370738857746384758052938966731012564605461855431084800200444648419132707749662522464840297888843830112497656702091388659786020863021551036425204409730922724406893776578749373090025758601480807326907660257628431995678972626840466119887852520223679643878557427913149218212355006713805903617769316802229664989329204847618350561156884599548245836427902760406328944216204401554669847322812011261562355174645328731217798042159174365220485341114414776335257010786304276570821419025111970721213819412431898633321873853857749474831529543121136933081892969110221147852771353622402306261607076430393044706426623792576026141010707948283668054702847086030068810258644461304620656006350977688985392310171318287691826459137920906151986978180500780548482309901746390418891266275891292460205928968301784445668039864539467111197117787385289251681316491952517807055134729084657521739551850255466977700197819593250669669087978212022430163875558129375077439737111912873824921741868977261426373980236278615259496054170397795392269841666223755531119577298649992132783653646087659978296434835131134798033402341790454742129221948858038473492469723592186865992983515602066773739686865802639997978731794278567983130715392945516009600756174325220589625875390819773756845207163045490385715314334046639897243109637850808176796945500757899403441650051311653551490206406938199996479446298298436565857534754944351830643260855964624909993437078704712289079966026344340704078388082666135549496938460816768944020195928365175067141870146370492577137510171313421885621876664046888012248659460419326325958264857701167085695351199578432094664084368387829675067031004958062683512222539175254930122492316756878056038432029322435951804976418742879465213232000642132175971104149518733982973870217618714000376618141478398656925697535808552676352392772728355016122350557)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [93544669293579838785524929255810198836507590275862,93544669293579838785524929255809550212608132658099,93544669293579838785524929255809784505341872190439,1043088755285245513346251174820600202214604358445946587426949765337344509437037618936152896511]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 11734738494416947936777181198230352260968482382137554171990260791812700137524616324457464209477944410231442587686418775890918163321910956244962447857301318422714712016519324105077353059260575073538756810297352213464238847924107141995971787362971758829228109642750455908704991328579239527083396505085892513031660115340874984662228008800085596817047237325632482646008975080245749295995087493418850563304819038871244369293733879153986832596667785802971113406448298412686155695094563021066157873943859366054865063313646887627323969645369783109807273396503468053045046158331251006548708539371905135835354694212844728664458694855934898775884138534222402157817948571904441828681166418075174198363710032711028663377054422765538401706635744689908504162086434808491996032953182923714484813072088316585622982591959816934552547612236384283392291291802414653361648475258758517346734758537639490105758031638992385155594712476901674158034557560465603335272269957563556101170049588046920517153442080719459998083200915010501068399567147174318118319624576444418077555676483625132604532084881817208907377365318061221276455040369438815643955129369505078751922119292567328381531444805710782286484395974747289938947418556145280954356812563161915138981293899384620586322354441448436029470726770895175589851094427801242354169724756807101768149020395189118788228850768518742961619460481148360473758280424308687530156540627562471514051573378828288906556257317509475825224687188532968940230831184327807638204472295759634578989876047306875207294832172818222544890425762458755013313938717701224542661480010318535086260221118480082219677066146415363853857144827252911477267103370378713465930144731866064323596561955651168716457965303758675760088607614501010581056099976401590818246547766563292779849047964866769826506103117810527033975353086036776356147984404027977301972568429885797128173755635995881987292946188176863746603717246583487352586997231609352215471565022805096254885625079090437597244779659491299847080125181754256522218722116637701553975205155939439638510682798970463443145858497996792587468828999192177439455329050488699999863527136552162489308283490091978725349405189834330962829781517542086991746536157580599852323475306812169717679681275055969275348938764236120081869653606993368423359824125596221053005191193000332974583920086845792668378868675418495884013387820311741179597465841549819556963270586920631901704819371295559177177708949458517581569368891018823550373449102421792445395062704266723647590404952744215565283958207918370024699016994732916098675327200492668174037179560492027710792740136547752656816390514024727862186859826283904201564749807589405895566373195420509681407767562009098353404743947918422137384426209028883996)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [11419027013376445164248648590797064229837091938,766331451125966339858119562919876910482070934511694947,421296577035843347667100270599357398509855457023172447768159728740,766339853600600678115040834817154963641118536812999781,93544669293579838785524926832497674737531755967591,22717497208995884089878825501668457,6277760307397923267727247690281209950100320990031672259697,6277802211572868819375718426332733591367060564929544467570,510157840868507221073849489709582638001639137673630122530435249274,31436620939409270355069,93544669293579838785574458946639720121802754897024,766325969335046034537317899811248291581550670187345025,93544669293579838785524926836040008151590900085890,6277676489547825474199717483728988577044431333399756584067,6277787248354667123787151230804185197664694716212245181580,93547256321586979847243709685211416195011764991224,766317930853006039331020200602142608773076001064498546,93545605952104089576609905870366116499557048399219,11419027013376445164248648294838363781656950132,231605383160464263028231839162377907031252229954580738979387350657956989154679,51428197013062621225930051738191194625321272258827155372520833,3451251684643306651980003336454981474470450240966175819176643078141318,51428098993212939974176468441770688712327977528511032315884937,6277802215958667316154053223081927809758456794621257627018,6277832151531686053290778788494803585977741772594189972875,6277787238123040548982336764289859883324403502556474783116,6277838136015381709534311919294430391108362021868041155981,6277832148973567571567331007929241342922248224243176453518,766317930853006039331020200622703203152510583406081423,3723869935610143257401710392720,421287737773062441243804349437374015953176652591869308047719675281,3451289536270836333877275784878759637724440048745897526567838082839954,93547300808739177903968662584954477487061313271187,766339490143082658375449787102555666208334484298020244,766338028463039365884286598285437203744127936317633941,766339489429458812022469846573412681483586916106646934,766340221607525170179888829474115009074591880455665047,766338027749415519531306657756294219019380368126260632,766317931031439224174206592697226648432677570445850009,766335105459764704078450190915771771178088624452547994,6277841126246215232443664610924951029040522865210366899611,6277841132093604433414103053109480989852552861155759240604,6277775276829647896967020550085786508393505977943324898717,6277817181003389202930252761752651805459528822411582780830,6277775276829469491005432305100654222647324791051277055391,766335103720279352680556732277082501303455250665190816,766335105638170665666695176048057517359275516500391329,421299389520726741181901114176564546583037509985593990983430976930,51428148134854338523181286357383762590336157714647810019964323,51428148134854337185125685409804904067362233368308303078372772,51427706725247620321480275859240709759777529033552303169484199,85080734143388031144791785526519051689,343793215743708719336266145319896111833086994560224629630966066701734285424042,421295371660643704217429705463863534366811498376531191185624282543,766317930853006039331020200602142313607141030039401904,766317930853006039331020200620283432169170142066128305,766317930853006039331020200602142608899178989654128050,766317930853006039331020200602145855381998782884066739,766317930853006039331020200602141132835360929001223604,766317930853006039331020200620283432745710059206751669,766317930853006039331020200620283432205216531271136694,470665730119667303842605830297025706618712556476291189953400354231,766317930853006039331020200602139952243740209442174392,766317930853006039331020200602142608574886827912902073,766317930853006039331020200602147330941369697558115770,470665730119667303842605830297025706301779353942286499552657094075,510157839495376248854325090678402849083307315844646826834280625596,3855693661140314553078626961793234586024275508744163524457819892299197,628634167622503083889482871822532653498158549093020954589870175678,460792702775740067589676015201681603529398647650079916947977942463,62275126891525421002725230795703472788489219856823474115622336,510157839495376248854325090678403335950329932604265112819783742913,3451189147836927518669245230596412455828793337310852009065289635116482,28272141499080110232938456928510522161359816230315993988588862433670051267,510157839495376248854325090678402118421378315115351684010335843780,4314012754481875429587966218272578945356654219741913915355390337136069,4314012754481875429587966218272578946574064265043153342545021790631366,4314012754481875429587966218272578945356971136019338871497190393787847,3451189147836927518669245230590965279502116293843189719425481536222664,6277676489547825474199717483728988577044449347798266066377,470665730119667303842605830297025706608844097519624255612190930378,3855693661140314553078626961793234588620493265072367081212249614366155,3451189147836927518669245230596403812033371191048820641365795011343820,3451189147836927518669245230596409797372732439209390801476946269877709,231605383160464263028231839162377906976769828806817161594607711333625516307918,628634167622503083889482871822532653498158549092840825997938144719,3451189147836927518669245230596409797372851285079939620798427090957776,41525085235313177867438105898601422598085562376743746891833381481006020049,4314012754481875429587966218272578945356654217324062402226921554097618,28272141499080110232938456928332018178508881632586735522281579595784828372,4071373234477519671435963082489391635307664636295619625822891880789461,3451189147836927518669245230596409797697518430228706766828509925619158,510157839495376248854325090678402118668973576675099545332092253655,1897311298850523242727275226421192969485614011262746475849545033371529355874579928,127326405920223120625023702260469045721931997092558359188782402844407836649944771839440345,4314012754481875429587966218272578945356654219742504211165749042787802,28272141499080110232938456928733551404710183433856806739065040391352661467,2119690013187884124858615479068483311312056964809035767702202024536358321853773276,766317930853006039331425967690868011598640741853967837,421287737797597336040335570308236366889491074884945886546693993950,23193396602242285824151990226582923788703385383967321986608163529022914373695526712799,3451189147836927518669245230596409797372732430745434144460674353608160,3451189147836927518669245230590967938282774997949421423102340623513057,628634168407155768416505949244106615697011048837209335853273593314,510157839495376248854325090678402849083307315992310851416504251875,6277775265501582905510650095951410257588426042280521250284,1548301527760270619606573296109891571701959929176636513993633649544856107555248228688303764977,231605383160464263028231839162743371659899303418829272576681493163041870591477,51428221706608170280473428846161161431324082201506444704232958,6277775265501627534224301530459419307479295136089366607359]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 43829454408402315533283125788694747036693296425079218866812194452204585410687829604546560822331565555965843642108281627267545022103893401895242079352654969040860885288741625582322625264272005894813138882800352538825975926305896260256295088059088616433549351229700180595649246200978068880151232497488573543814165112444569520709192935291628579522708314919543955024289576395132149182529483148757199314933491658089729262653733237187803868301250119716499425552956357215940626477369230343235938708920874553143773081889157263508670514386606375884073426829686368926001869354589228499933339156520799639961929253402652143367050092947295529327660372727959244130915789592314009291670151481279824087753820574159339611257563938744443870863431375681872738530572061968751319848584381410071775107511957004597380473592735832571309520809734890673808378938315598543499984873931973773464806611293667927934488221829781434330789545310778175210982772290653498730561122441921126082782498780836735557416625717087269419989378142057559620629889752089898276005017729126838158730500947222661165579796386493425598742500300259288152203461113806166494624588252490892085668079987662783709629378093095302643081511615649773730301412746492209497969167509740458673389028068242535357745753444567625212758977592109211452685575492166481679176431964203730781132515647408215168431352536108287089545496395153027669923088469368183075044996943172978326849299267462515281901090200321723280257252685836132815641281481924805353951634132819364473916749558095303622740052218186026665491095453064232796043064076301218310246198960436308764771362675101962985640530591415214801851000555331514443256606776063954006386023586590228178976064146032797229128541072249095641569133512593298589393728617208264823607307839714164751356460554321729330639466079000938096279342706396650707468204942010629849478277729944931527392914815701068634416632669185884605144205424833663738568038683494881263996021610987129808360475560916368271898628728805131018165358858938961352849729323857898408008731397346401684138159225101915251064181883557846456850048987466055825187532732800180207405278746590192663094466555549744370889025396700511795470717942182062392073331612461007700030876260550377020077589914334992506100396150846963882602410427390356874454067778769516482504461866775396291289154284892503562824039228975974859455101311383104431424772389985450152917552181955619582672286375659862189399016250959907642588425388081056217422400640442420940255923235235755348613622960932480021651874353587959020371187448641993440446953993350062393279270352953667622144399729251903945850077673409982915362600341714847926489030180657440315322833904991790128171180189956530739499183404753166481049065942042630112156301091177276296405846577430111027355543839569227941536006219608481803107275930672263871450548335123170496756838988112953506791147405483553838128581768244388899689509366070762415280686453546018190819310312160221406481527112267691008383099380998655666863325480531640976058233578983194351306667099821475812158788013158123443780089472496328677625696121089172334953370534692769970735157225226848059614026435973370872486346457201952943013351424484190974086075301702998649926754200351670968236819605221407911067953788187068928289123050618668816)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [766329988464548694520343019380167994799275214657304073,766329988464548694520343019380167994312886454901290658,93547390191392385236364309828400593096255879788197,766339122849782012663581782506852157285105865042704162,93544669293579838785574458946639900265787849717544,766328162524160555142486290317530511486778605804205914,93544669293579838785524926833678266360448190527458,93544669293579838785524926831316236398301614454768,766317930853006039331020200622702465282747635024017407]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 666737286928843138453466812502044437199061558271496502567328517711103281347262796173100967351936374994898494740702927747072537829198684272899153002424600572028116915156367025181148189917790221004272178292345450295855716990129853907568956597114458024183893157718504600667155773135955945109509050799492740171248559230814648800424028855612153677656477381484493891389351501549914955948752688493899038519439422868459926115979558663772911390857807082148544990919017888399521848193342174502188348079385424662431776351202714001574625900866902475100086464486301755411251123188073201176595434972485652591239421638261501023361772711047883998516428613967332417338419118126137316700975569064776936142420743315812745389677356508667375698276006725948494457279022031754439352064051419299499101598834142756219902771568636773266128602720767756901218382538428517200807195228499900889504743000974358535545551064098631464950579028978242727974859747257816147508684851423204840828349251157435729963462936299154491866077833674464320725486324474658410826703451005592680124432387103694449508594543500674871122670165797862256349574046215970188396541861732925052957647151021984082763188395195682221292332520177569446387213313920031590758702324391160584031118411239957990990910177857568466775121814523022429218353425947715911547651353992955904271018586230816515154627170118792800250894839118644839789662148314967260603163743369985363780824724211087257799105893733720437802993440502739232357169108583830127893445038058391171026218085508809992835281703491477524303082317883695407624651116189418618994975967764015893017036025379103687586141319020480397772858888033680653874730327918167980751116781996489182219901547776920327848814597355507347788221855902178993861042753505541119761467814114122983669325985271891672749841002086466261398661429866737072843637860545128177561876181277230842503253822214534784718709496363862133487707594797837650318734681115659421693140589034130084432876242934073853605125354429335798597498800320291689573240385683104543007656317117150539635354794749570180295117204773308188785948973381234339128900999956896449783210171518562415554891775228883536807583439061626335332304852425242070027114796677559539371519679740948264637402529667754465091351856536771155359025455708891922022342191992494803111290595631606982952366471116139683422741947296366748336480390834446954192580025299922820611897489100470454049463872594390721710035507187416213003239517194081878002452230058962162611655224733843076353686378681737243893222023458765891443311710660323835536119240261910463524098264941756830604729718764888277105923297842943484906950077679614772108807429468812718964777776997209202362137983408208480005257824602294948983465090774539104178367513730608375619937797672585269297634995814985582064573405978408537818568)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [22828256794951167106546404680402747391372486871309169099644868884743111659130749859841,6277850108636616318329429598895440461826314291170426238979,15542774160183486404421838654670734386390114688603665629162151238036033638299930769498,6277805209114065056995428004391852168537525931438807201941,70000367845862680561242483862865268831441868645611510464147018853384715188445348380983001870775040168,15543203984942415961179380079717931553651149773832092678283954094743318966755756816565,150704483406325536059485243027141385284822410527918459325348270859327980331573246855428286,11419027013376445164248648294838407763464567214,42187652884605071991031842461380017046174383916474929738812936572372269488,4071373234477519671435963171757736551671617210760009010712025194084785,3451189147836927518669245230558292189290975687599425499443379887978933,93546141169988854311565302727604786161022758304182,75532365756662090775946418057518133594827749071458155244042685,11419027013376445164248648294838383574208756158,51427535058799144153106105981913869689313934064540245095102913,1165323844512294941788840845221484073387616016223255942681523259110828823161843902839976966609,93546141169988854311565302727604047449737590487509,766329988464548694520343009476647679993815458689333721,6277775275367744846222544080665554032748315287780284709338,1897311298850523242727275226400236131463396489028450175975845214266484907429116386,8544946409191312263246048597377875640395937704308824386977403231267208167460501188612804206967295]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 589485218051937084099474456710942527189747428877825845302449765683678951420944112511873412066605552807407861232985078412502735169799486793803262001991779148194854003999713673204775650204271536438367451883788472706178047591349009836431111258513911618666332352998097133761895139185953503201308946613646006524559352142846714645822316891244657636731029653766443131189378203626725929965367003269417916985898218488467074023266167537137545716568791990113356479083426989694594172544749496564785596081930809652562827197349628193426616235847457448404546457784454703197945253051008756002236488880189126440919747749599059176386884681131758912627278232601569611442596534914082773150606837181591147482103670273948947332004858061434972039035495065484747480514765693476128489836588729281892228718823554786319058560767562706016741644484695535029977115411952183465622629320553827318895978896638126346391391239104952080019739147194346813926666377513004342904634238366321958719690343057404986202123458307850653242635643663285958420541826414805498716239076576295328054350684939751409514743009863467381806166118652990031988518640480301404071227513939047255607990274656394501232211810017449996821461463986397753307311455068530991079330314478106510651773659317910443888298126035697213934780690101824652643290668369588868898092470771858820667715516133704986425724335133399211689955035365313448816925751125096531622299661358945814709486440341665470423024773226674932527817770888371193835983231921579888361420031144632842264335894784208557056582674521435261798653039918894782122344598516447583895478753397782845405975062785262231283575745959564292002549231869570265154371207651950897723341947903140088194228913082186580378692925313543703675586669659987813142495106775626507064877349028888393791277752850287481836313352038540258669959041974153843212803899369708140630786012599897549561155793384471244653975456400203587762382232393868199600225656199758519425770521225277214302072038263149882632536818675713163454105228342774052351054298751223004088629965848604216905045732116096742149815181540309054958572141617279060725685045574923835509848323180595515384481142634489435145288719195069458620753516887096296560880768185289251789744706255951943381284857110765265104791504248294176732167896550549453864996417122870008710407214539811665369433591627296705469084713248706271209520839369569434310327804495222990631244690688777800215556372269588344449941815986399684819665302916755244981974302568764836939330004938747619038594238963152684388344829969939213798311339695282806713453986188266722979151628838326510769361142801844546329007308176141529284834917573086278177543812054708878796394777874678962425417616055677925345885338096391763964770503742926620779144479785170557983471071659225622773526702446153991295721425133449)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [51428025508267919854396151842464857758701956427400939046189621,6277799222802020477679250699797250682730731949932174687008,6277775265501582905510649527865625999232731364508761373505,6277775276463826472730324208072034585848982255799222156104,51427804792980113360442336585398974601075232026342751265373101,51428148128851219031366703208274850399020957502307024906763186,51427706713265497898926687999186643210957237484598678898621366,127329563127746573114103970354299573385960791198898972874112828633369473997222872054250495]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 18448614760064941600346085870021530897633819386081038048094345645331597528801315928488128240774223911557213179299663228379420735630403687707702195807953255423238378302656258169475695078446150851924846038833174885661158051269232727237959032475790144543144397611008409840186426628488141921138828938365882982664587101051405178507689260772838794978747171985611881043896029171803964725037197039846181678683152317358073822817050861472309581508733632212028423922844073835720945200094315400150082148281610881691183239046753819450839340158021197703300473765923970413370176359453367065844855981617042681420301671926284035676738335178333821935315796320794916703976219556847103481851599653864332105439879785872821606061161127945727536197569041212844216431530781815312436808634367430554553097112309596171046973135348468615328663319232780751104490992375253136178264893528607300160502427765714783302721012658439886643413390276554879743363576150369937586907460182418862385908526776624957383283223097124972282184601106275451819509638711324542934583276801266899717201928131353126332532620417204015075902962260916121894899626389732177194292600665494426763639256249042119365082141843029277596600176252994687998298752013685685960923857135327520052984682430692998084631718301811420754040791042232910625389738558080369085232819322117531251471492859047739802836559352718945312489805103501722049121213845618121683718078212247116367431043064403592036592273811177035599604626912020434315273280318163672679725853981387932595870924210729248201702796103306448482338875622899781906915009432062743581730493173159538176398649018294847007150466488836541150091841839016780941767198650546996026190692679271679172785368853925755276120272815304642703059800828972591273809418939626393114554448734537885621296122677420771550247652144034095432190222673732633852219445849116418145699124016691928723307378790233623958957516898261676692428812255281227813069086351394870339890732045714475497871530591812306202737821903832621220411228371994930834744239040636117582686361746533596580063562752485061735516551414025218072492497007516024867443673262410125857472090910737769686434526764497549965481313092874845836656767438316679182276692919343701044251043647148118543625319746656869704391331726565178297488654033139798996595074012732111116666616292454482389187109430338057197675587415651757302976970076388265800808260486831578875662074940905203293285063201807328961951463873542557892007323004796776705071302995607452206135950019080372817972122370745575868910542153255799768929757016335892984599726562541465965067595920131970480738653188396333948665467607562981282196394514978764315355961216356365425513586333392372996005159833526172041141726712890909396914228222470030881376925217289110042481867423788292546543875917049160406)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1393924195968804341338946325053511203831033]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 250 s22 15360 (Replay.Compact.unpack 250 15360 998252169946032606765146156152913306643164821749289398606350967438722704623757936032239161949959239537502221837923698376631955928380379318278555149666457568442511379089142866626229865966431930195534013533272270692859140831083104079687967848820762390857625653729841478559202854338704529384509474733793901704220353754339870731055357061788654443763918891234365996794694410336217010562103714152393448716949097432730665098315013979505789647035351510551924040978594004171125395677138341077155617727420903273986544112685284172129584451367220217630617403150065285533430245976070863460040708145651520017685455380855145261101727089032296415650079253292952306400619755384526416012447864905673913076437739427108457066176593033030277801290460552723353987676969009921593805936751321130113426019854712777448097641591626873813344724040578211331133262624315785896040289411846896409069595560921857447358280278716054608168181550779720103154520925749591312247153151176840560598077572049319972608042853713983249747913156296838865246643453844757970829006614109831142563859372178987441894853583015958464656747923233012688532140022111987307024671284309749779121187912207112607915779283947380281265814569063334865500324757284845353224830961395077279128780654419855178019646584531507980723428532131276664171312945609991718711501257572148924361124286326244303820764542339494562840325040969938366295022032640353485085254457485076990716116)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430053441895022143742214454767845325375818920502824433352704 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))) 15609
  rw [show get s23 15609 = 115792089237316195430053441895022143742214454767845325375818920502824433352704 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have bit8 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195430053441895022143742214454767845325375818920502824433352704 : Nat).testBit i → i=40 ∨ i=45 ∨ i=112 ∨ i=157 ∨ i=169 ∨ i=181 ∨ i=182 ∨ i=187 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430053441895022143742214454767845325375818920502824433352704 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430053441895022143742214454767845325375818920502824433352704 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430053441895022143742214454767845325375818920502824433352704 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=112 ∨ i.val=157 ∨ i.val=169 ∨ i.val=181 ∨ i.val=182 ∨ i.val=187 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
