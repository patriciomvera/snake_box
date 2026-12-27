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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 2348851203) (leaf 1275125763)) (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (leaf 1105927))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 13745036271621) (leaf 40133852209157))) (.fork (.fork (leaf 84122371432581) (leaf 92919001325701)) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (.fork (leaf 110512261177481) (leaf 1138699)) (.fork (leaf 41232558546947) (leaf 41232692764675))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635)))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 24740957921293))) (.fork (.fork (leaf 81000833945388945089052676) (leaf 112709673787525)) (.fork (leaf 95118293082253) (leaf 112710479126669))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552966797))) (.fork (.fork (leaf 7527046280383705464964) (leaf 1171471)) (.fork (leaf 25840603766799) (leaf 96217938927759)))) (.fork (.fork (.fork (leaf 44532435656717) (leaf 7674566190327676371080)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 83023128322179) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 98416291111043) (.fork (leaf 116008477155459) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 46730922074131) (leaf 46730922074117)))) (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 99516071190675)) (.fork (leaf 99516339626131) (leaf 117108525670547))) (.fork (.fork (leaf 117110136283283) (leaf 86321931657349)) (.fork (leaf 99516339658901) (leaf 99516071190661))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117110136348821))) (.fork (.fork (leaf 117110136283269) (leaf 1237015)) (.fork (leaf 30238247673875) (leaf 30238650343447)))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 47832447000599)) (.fork (leaf 30238650327059) (leaf 47832447049751))) (.fork (.fork (leaf 87421443301523) (leaf 118207768879251)) (.fork (leaf 118208171548823) (leaf 118208171532435))))) (.fork (.fork (.fork (.fork (leaf 7896026202252887867526) (leaf 7896026205551489900678)) (.fork (leaf 7896026205551422750854) (leaf 1253401))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 119307280490633)) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161560200))) (.fork (.fork (leaf 1269787) (leaf 85232590957988797898440714)) (.fork (leaf 87421711769747) (leaf 102815008792731))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 120407194837147) (.fork (leaf 102814874558611) (leaf 120409073885339))) (.fork (.fork (leaf 102815008776339) (leaf 120409073901723)) (.fork (leaf 1286173) (leaf 86322065875085)))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 88521223348365)) (.fork (leaf 121506572181645) (leaf 6936696433977169445004))) (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572))))) (.fork (.fork (.fork (leaf 1302559) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 105014166282391)) (.fork (leaf 122608365592731) (leaf 7010483411371519295630)))) (.fork (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 1318945))) (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 35736342749201))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53330676293663) (.fork (leaf 35736342700049) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 87046201075363972919820304)) (.fork (leaf 88521357631641) (leaf 88521357631633)))) (.fork (.fork (.fork (leaf 123705863954589) (leaf 123705863954585)) (.fork (leaf 123705863954577) (leaf 123705863938201))) (.fork (.fork (leaf 123705863938193) (leaf 1335331)) (.fork (leaf 21442960056323) (leaf 23641983311875))))) (.fork (.fork (.fork (.fork (leaf 87650737709102135901454371) (leaf 94019318472835)) (.fork (leaf 98417767637123) (leaf 124806046703747))) (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 55528357404707) (leaf 55528357404677)))) (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 99517145063587)) (.fork (leaf 125905424130211) (leaf 99517413499043))) (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 99517145063557) (leaf 125906229469349))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229436549) (leaf 1368103))) (.fork (.fork (leaf 30239724199971) (leaf 56628540137507)) (.fork (leaf 88859811084653856798556166) (leaf 96218610196643)))) (.fork (.fork (.fork (leaf 127004935774371) (leaf 127005338443943)) (.fork (leaf 97318121824421) (leaf 101716168335525))) (.fork (.fork (leaf 101716705222823) (leaf 128104984289447)) (.fork (leaf 101716705222821) (leaf 101716168319113))))) (.fork (.fork (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 25841543503907) (leaf 58827026571307)))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 102816082665643)) (.fork (leaf 102815948431523) (leaf 129205167038635))) (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 129205167022243) (leaf 8633859947400709554314))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1417261) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (leaf 97318390243469)))) (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709974640019669132)) (.fork (leaf 1433647) (leaf 61026184060967))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169870)) (.fork (leaf 105015240155303) (leaf 105015105904807))))) (.fork (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 35737416622125) (leaf 62125695688749)))) (.fork (.fork (.fork (leaf 35737416622097) (leaf 62126769446959)) (.fork (leaf 35737416605713) (leaf 62126769446957))) (.fork (.fork (leaf 62126769446929) (leaf 97318524526761)) (.fork (leaf 97318524493969) (leaf 97318390276241))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132503030800529) (.fork (leaf 8855301943827497320592) (leaf 1466419))) (.fork (.fork (leaf 63225610002467) (leaf 63225610002451)) (.fork (leaf 133603213615283) (leaf 133602810945699)))) (.fork (.fork (.fork (leaf 133602810945683) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 1482805))) (.fork (.fork (leaf 103916265447589) (leaf 101716973625493)) (.fork (leaf 134702591025301) (leaf 134702859460773))))) (.fork (.fork (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))) (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 93694038668630720082395158)))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (.fork (leaf 93696104730988573316399126) (leaf 1515577)) (.fork (leaf 35737953558581) (leaf 35737953558553))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66524816023607) (.fork (leaf 66524279136281) (leaf 66524816023577))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 136901614182553)))) (.fork (.fork (.fork (leaf 1531963) (leaf 103916399583387)) (.fork (leaf 105015911276715) (leaf 105015911211163))) (.fork (.fork (leaf 138001528610987) (leaf 102816351084699)) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))))) (.fork (.fork (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882))) (.fork (.fork (leaf 1548349) (leaf 68723839311917)) (.fork (leaf 68723839311901) (leaf 68723570810925)))) (.fork (.fork (.fork (leaf 68723570745373) (leaf 103916399665325)) (.fork (leaf 103916399665309) (leaf 139100906021045))) (.fork (.fork (leaf 103916399599773) (leaf 139100906021021)) (.fork (leaf 103915996946589) (leaf 139100905971885))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139100905971869) (.fork (leaf 139100905906333) (leaf 1564735))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 34638307647519) (leaf 69823216672815))) (.fork (.fork (leaf 69823216672799) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))))) (.fork (.fork (.fork (leaf 9371810785588483047582) (.fork (leaf 35738222010417) (leaf 35738222010401))) (.fork (.fork (leaf 70922862567481) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)))) (.fork (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)) (.fork (leaf 96718788228420168508112928) (leaf 1613893))) (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 55531042086981) (leaf 55531042021381))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 125908377215173) (leaf 125908377247941))) (.fork (.fork (leaf 117111747289221) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)))) (.fork (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 4899528711) (leaf 5839052807))) (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (leaf 14430052551))))) (.fork (.fork (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 14430101703) (leaf 15503843527))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665)))) (.fork (.fork (.fork (leaf 44535120453701) (leaf 40136939708425)) (.fork (leaf 57730333745223) (leaf 99135754527527676485861384))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 128107668906183) (leaf 74))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 202) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411))) (.fork (.fork (leaf 13758980235) (leaf 14698537163)) (.fork (leaf 15772278987) (leaf 14698504331)))) (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 59929625469003))) (.fork (.fork (leaf 51132458688525) (leaf 121509793849541)) (.fork (leaf 130305886871749) (leaf 112713566560397))))) (.fork (.fork (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 130305886871693))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599)))) (.fork (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 62128917192777) (leaf 62128917192721))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 123709085524113))) (.fork (.fork (leaf 132506252353681) (leaf 63227757764691)) (.fork (leaf 63227623530515) (leaf 133605092925651)))) (.fork (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605092909203) (leaf 8043744303020015894674))) (.fork (.fork (leaf 51133264076869) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)) (.fork (leaf 119311307415701) (leaf 121510330671253))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))) (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 48934106488855))) (.fork (.fork (leaf 65427317907527) (leaf 52232641372183)) (.fork (leaf 103367511432038939215151126) (leaf 122610110881991))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 135804653068487))) (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 66526426882133) (leaf 66526426882073)))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781))))) (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033))) (.fork (.fork (leaf 123709622493385) (leaf 123709622493337)) (.fork (leaf 136903762026649) (leaf 136904298930377)))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (leaf 9150562459341049888920))) (.fork (.fork (leaf 9150593986187843141784) (leaf 52233044189259)) (.fork (leaf 51133398212635) (leaf 52232909840411))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610379350219) (.fork (leaf 121510733439179) (leaf 121510733373595))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 68725718605909)))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 68725718556749) (leaf 139103322218715))) (.fork (.fork (leaf 123709890977949) (leaf 139103053766869)) (.fork (leaf 121510733455517) (leaf 139103053766813))))) (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (leaf 139103053652125)))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 105785658228184424664186958))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105784551419033653416149022) (.fork (leaf 123710025195679) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 8265145767599913156766)) (.fork (leaf 1843297) (leaf 53332690051161)))) (.fork (.fork (.fork (leaf 53332690051105) (leaf 53332690018337)) (.fork (leaf 53332555800609) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 9445746397716005191888))))) (.fork (.fork (.fork (leaf 8302034753247350751392) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))) (.fork (.fork (leaf 1859683) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 63228697403427)))) (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 1876069))) (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307497435301) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)))) (.fork (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 61029808136231) (leaf 135805324288199))) (.fork (.fork (leaf 128108608413863) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (leaf 1908841))))) (.fork (.fork (.fork (.fork (leaf 62129454243941) (leaf 66528037642343)) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (.fork (leaf 66528037642313) (leaf 136904835916005)) (.fork (leaf 128108608659625) (leaf 132506789404841)))) (.fork (.fork (.fork (leaf 136904835915945) (leaf 132506789388457)) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 61030211084363) (leaf 109412288176133265261609002))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407546245323) (.fork (leaf 130307900137643) (leaf 129207851638955))) (.fork (.fork (leaf 138004481532075) (leaf 1941613)) (.fork (leaf 62129722712165) (leaf 68727060930667)))) (.fork (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662989) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429645))))) (.fork (.fork (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 139104396091627))) (.fork (.fork (leaf 139104127639781) (leaf 139104127639725)) (.fork (leaf 139104396091597) (leaf 139104127590605)))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 139104127393965)) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476))) (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 62129856929839) (leaf 69826572574823))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69826572574767) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 140203773485287) (leaf 131407411994799)) (.fork (leaf 9372026984762366017742) (leaf 1974385)))) (.fork (.fork (.fork (leaf 62129856946281) (leaf 62129856946225)) (.fork (leaf 62129856913457) (leaf 62129856716849))) (.fork (.fork (leaf 62129722695729) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679251)))) (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7718330451) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547)))) (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))))) (.fork (.fork (.fork (leaf 16309313747) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701)))) (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (leaf 64329148571733))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (leaf 136905641320629))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543)))) (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 66528440377399))) (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 69826975260727) (leaf 65428660215863))))) (.fork (.fork (.fork (.fork (leaf 65428660084791) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 140204310421735) (leaf 9372063017957162926262)) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445854497302006923448) (.fork (leaf 9445854496202495295672) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 69827243696235)))) (.fork (.fork (.fork (leaf 69827243696219) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857147) (leaf 138005018665147))))) (.fork (.fork (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228)))) (.fork (.fork (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)) (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700))) (.fork (.fork (leaf 9445872510601273245884) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))) (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)))) (.fork (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70927023841401) (leaf 70927023841393))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (leaf 70927023808577))))) (.fork (.fork (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (leaf 70926889590897))) (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (leaf 70926889525313)))) (.fork (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (leaf 70926084087873))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3227907))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3252619) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795)))) (.fork (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3178765) (leaf 3326221))) (.fork (.fork (leaf 3178773) (leaf 3375385)) (.fork (leaf 3408153) (leaf 3424537))))) (.fork (.fork (.fork (leaf 3490073) (.fork (leaf 3522841) (leaf 3195163))) (.fork (.fork (leaf 3244315) (leaf 3359007)) (.fork (leaf 3440927) (leaf 3490079)))) (.fork (.fork (.fork (leaf 3522847) (leaf 3326241)) (.fork (leaf 3359011) (leaf 3178789))) (.fork (.fork (leaf 3211559) (leaf 3326247)) (.fork (leaf 3309867) (leaf 3391789))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3440941) (.fork (leaf 3457325) (leaf 3457327))) (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (leaf 3473719)))) (.fork (.fork (.fork (leaf 3506487) (leaf 3522871)) (.fork (leaf 3350935) (leaf 3375425))) (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497))))) (.fork (.fork (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3227973) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3342663) (leaf 3457353)))) (.fork (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747))) (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3391829) (leaf 3359063))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3424599) (.fork (leaf 3490135) (leaf 3178841))) (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (leaf 3318163)))) (.fork (.fork (.fork (leaf 3375457) (leaf 3440993)) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3539297) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))))) (.fork (.fork (.fork (leaf 3441003) (.fork (leaf 3457387) (leaf 3285391))) (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393)))) (.fork (.fork (.fork (leaf 3482023) (leaf 3506545)) (.fork (leaf 3252619) (leaf 3375481))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479)))) (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 3473791))))) (.fork (.fork (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 1138823) (leaf 9663807495)))) (.fork (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10603446279))) (.fork (.fork (leaf 10604306462) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 12214255623))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12214919222) (.fork (leaf 12885426183) (leaf 12886007872))) (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14227767303) (leaf 14228185172)))) (.fork (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (leaf 15301927012))) (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (leaf 16912539772))))) (.fork (.fork (.fork (leaf 17046683655) (.fork (leaf 17046757502) (leaf 9663807499))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10603446283) (leaf 10604339230)))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 1138767) (leaf 1695883))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 15033171979))) (.fork (.fork (leaf 15033524320) (leaf 15301640203)) (.fork (leaf 15301959780) (leaf 16643981323)))) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 17046683659))) (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 100065222246416) (leaf 105562780467216))))) (.fork (.fork (.fork (.fork (leaf 13892714512) (leaf 123154966773776)) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (.fork (leaf 139647641436176) (leaf 86871619387416)) (.fork (leaf 95667712540696) (leaf 100065759117336)))) (.fork (.fork (.fork (leaf 105563317338136) (leaf 10201194520)) (.fork (leaf 13892780056) (leaf 116558433779736))) (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 136349643374616) (leaf 138548666662936))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139648178307096) (.fork (leaf 95668115193886) (leaf 100066161770526))) (.fork (.fork (leaf 105563719991326) (leaf 10603847710)) (.fork (leaf 13892829214) (leaf 116558836432926)))) (.fork (.fork (.fork (leaf 125354929586206) (leaf 136350046027806)) (.fork (leaf 138549069316126) (leaf 139648580960286))) (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677589550) (leaf 13892960302))))) (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (.fork (leaf 105565330604086) (leaf 12214460470)) (.fork (leaf 13893025846) (leaf 116560447045686)))) (.fork (.fork (.fork (leaf 123157516910646) (leaf 125356540198966)) (.fork (leaf 136351656640566) (leaf 138550679928886))) (.fork (.fork (leaf 139650191573046) (leaf 12885549120)) (.fork (leaf 13893107776) (leaf 116561118134336))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123158187999296) (.fork (leaf 125357211287616) (leaf 136352327729216))) (.fork (.fork (leaf 138551351017536) (leaf 139650862661696)) (.fork (leaf 14227767375) (leaf 14228774996)))) (.fork (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15301640271) (leaf 15302516836))) (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 16912449615) (leaf 16913129596))))) (.fork (.fork (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 136354475212896)))) (.fork (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 136354743648356) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 16] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 1 (by decide)),⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 7, 11] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩,⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)),⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 7 0 [5, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)),⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [9, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.sepC 13 (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)),(m.upC 13 1 [15, 9, 5] (by decide))⟩,⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 14 (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 10, 30] (by decide))⟩,⟨(m.upC 14 1 [12, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [16, 26, 50] (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 23] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [18, 23, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 27] (by decide)),(m.upC 19 1 [17, 27, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.sepC 21 (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 18, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 30] (by decide)),(m.upC 22 1 [20, 18, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 9, 57] (by decide)),(m.upC 25 1 [29, 17, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 25, 31] (by decide)),(m.upC 27 0 [26, 31, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 27 0 [26, 31, 59] (by decide)),⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 28 (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [30, 24, 20] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [30, 20, 60] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 13] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 21, 13] (by decide)),(m.upC 29 1 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 13] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 29 1 [25, 13, 61] (by decide)),⟨(m.upC 29 1 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),⟨(m.upC 31 0 [29, 27, 23] (by decide)),(m.upC 31 0 [29, 27, 15] (by decide))⟩⟩,⟨⟨(m.upC 31 0 [29, 27, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨⟨(m.upC 33 0 [35, 37, 1] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.pinC 36 1 (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩,⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [46, 34, 58] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 39, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 56 0 [48, 40] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),(m.bitC 5 5 (by decide))⟩⟩,⟨⟨(m.bitC 9 0 (by decide)),(m.bitC 11 0 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 11 5 (by decide)),(m.bitC 12 1 (by decide))⟩⟩,⟨⟨(m.bitC 12 2 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 15 5 (by decide))⟩,⟨(m.bitC 16 0 (by decide)),(m.bitC 17 0 (by decide))⟩⟩,⟨⟨(m.bitC 18 1 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 20 4 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 21 2 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 22 3 (by decide))⟩⟩,⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),(m.bitC 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩,⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩,⟨⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 42 2 (by decide)),⟨(m.bitC 42 4 (by decide)),(m.bitC 43 0 (by decide))⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 52 2 (by decide)),⟨(m.bitC 52 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.bitC 55 4 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 1 26 0 (by decide)),⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 62 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 4 0 41 0 (by decide)),⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 31 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩,⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩,⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩,⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 31 0 47 0 (by decide)),⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,9395408897,5100507138,9395474435,36243148804,37316890629,39464439814,43759407111,39464570888,43759538185,43759800330,28589718409228,46181904453645,151735020720142,46182978195471,81367350284304,151736094461969,151742536912914,327692318838803,362876690927636,433245435105301,433247582588950,332092513292314,340888606314523,464033908625437,464035519238174,85771840229407,94567933251616,376077273894945,393671070552098,499224186818595,19596021796,23354118181,27649085478,55572729896,57720213545,62015180842,53959954475,57720410156,62015377453,57718050862,62013018159,178140481753137,160547220000818,230921334984755,477242008440884,512430675628086,398961164933269543421546552,55572860985,55033827386,58794151995,63089119292,63086891069,34536232497912903700543,239718501879872,204529832726593,486039175204930,521223547293763,450852653797444,521227842523205,486039173369926,521223545458759,21745864777,25503961163,29798928461,21206896719,56109797457,59867893843,64162861141,55570829399,32174977212080062009432,208931102888025,195736424386650,261709271634011,208930563919964,490440443531357,477245765029983,543218612277344,208932176760929,204533591281762,208931637792867,490441517404260,486042933760101,486042931925094,244119770468455,230925091967080,244119231500393,512434432610411,244120844341357,525630184984686,521231599505519,516831405510768,552017925083249,31947657330,33021399155,31410196596,31409672309,31408623734,33021464695,31946543225,31945494650,33020809339,33020285052,33019236477,26577834110,26576785535,22281818240,66311590017,67385331842,65774129283,65773604996,65772556421,67385397382,66311000199,66310475912,66309427337,67384742026,67384217739,67383169164,56645750926,302267762492004626020765839,274910391472272,266113224183953,266113223659666,274909317206163,274909316681876,274909315633301,257312835670166,556419732115607,547622564827288,547622564303001,547622563254426,556418657849499,556418657325212,556418656276637,538822176313502,538822175264927,538817880297632,279308438048929,266113761120418,266113760596131,266113759547556,279307900653733,279307900129446,279307899080871,261711418069160,261707123101865,560817778692266,547623101763755,547623101239468,560817241297069,279309511921838,274910928015535,274910927491248,279308974526641,279308974002354,560818852565171,556420268658868,556420268134581,556420267086006,560818315169975,560818313597112,552017925607609,552013630640314,218839483159155665702949053,4107749085576597695,25962752060549764190518612958613697,2317670402008590994683928187076,3723878398533908715133967536326,275657520292919820109484231,33946116849130403926218,374793864665728548109258958,295012731564574974149791952,2416686261896018120986900336849,2505885644570463920013420826834,2525699939344351588941450088666,305884946454854524398768348,25962752079892577304352679485509854,309522645737434884140306655,295005647204103767823323362,25962752021863695240977312612389096,311907879299243541086212330,23909610725211147210987,2416152813,4026765551,6174249200,10469216497,36780085491,38390698229,40538181879,44833149177,3490025723,4026896637,7248122111,11543089409,37853958403,38390829317,41612054791,45907022089,120959970414858,120959969890571,411265941475596,398071264547085,398071264022798,411265404080399,411265403556112,391706724319651455163306257,31289353326164871090450,33650536567599693697299,394124871286943072905269524,33945864629959086248213,191337842970902,186939257491735,472847183614232,481643276636441,468448598135066,472846644646171,226526510551324,235322603573533,222127925072158,508035851194655,516831944216864,503637265715489,25962752060549764190503219527389475,2525699939344351588937154597157,26714110299565811962152,19797493853822893690613033678803241,2476177510334501902959153615146,305892768649057683332469036,257527913381994995692802350,2079954478262363281442927644980,2079965361398734984301899256117,1393964740830427611071767108242542413156746,110876397964,114094936461,29856974723800339790458176694391182,461828554846805744978694544,2476177510334555939557612818833,494455678061052546466845075,115708039572,2367220645020199975997378335125,2060145022143449308805405741462,2476152119350389026202514690455,116243075481,3733781910583041524623104545179,3793203039553154290014651683228,36750364204313750999454,461828554846805749273661856,19797493857452180194914308276294050,19797493857452180284986300823703973,33650536567599694778790,3268312835528038054057002471848,102823137706,116242747820,102286266797,113023685038,110874038703,101210362288,30550979072081988686259,102284431796,3773395991840173693419877044661,696981374102783336584288512231770890441142,30551231273664879989178,113021522363,110337495484,1862087914042038434918423728574,478750269027835068952154559,304681923214942141158134209,3723878398533872666537954611650,3070237586602510439716137669059,101211738565,696981373615926277934134157719443315626439,37783490022612003590602,267200943162201960253231564,20690286317517151568057198860341710,2198811231504886504404969624015,27747218134252147839441,37783417958417406104019,3783299521305122794240196153812,105505984986,20771653705709708188292620749050333,8600633083084023788327799076557279,470277161668759962972721632,67797605706495997883648211980384342500,3070244840157428127491185906149,3773371812585659403319760785895,3723877189608053071708579172841,461828407236833154376339948,10304702164991478401066422056653295,111948763632,301056475002715806500065778,10304702166201142054406405964435958,37783526058004213338616,111950074361,3793203041324257920268678074875,2416724951802412891149093212668,2535602259293131203978389131773,3525797111177821447951515521534,114095002111]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 573586764037405934555687205268099030765565213190544330214401480688787991607215859412438851001740939503068371620212514889064602977533355837900627404393681935988096409012583425574717291112061995551680627531162975510329846510594247248123866412550252324810635468612591647448822749553316877463279990895318838168337682636997203357257074124371811932813955691231177584663554934355113889627108380894918313250851513116785585165370049834392402935878152302944043797523999467977443324198061522172693268239611762069987339003795818002778107727399122493102944580074316366145037434834021166191778215273823828462523631627546866329520041557305267241521539703953533652517810214478892318851759005372941488583148181488661327920542188180161676096433678538648049743261180763270178706627330713799093043925007595690817381690584855207322108024625934923357759381399344738523970331518181281065447074124239496301592303934630561818507405091816586520244762995319344054345268901120438783248096940965043113971840075545585764791962832296623099948631807485618420862097579591382075559151931543008858508949666251596760112812591869746805125870119924643159679585203576344809554633259273575427762051517199714964242777806252649201596672810398365107726599520906114874176759768574120947768258877188628533967412230492171994042713306856877075467890161282335843924744913706151055730597505903745343396917202338643540256836278122281191308178474514725511874261242571033148527704881032383127868439935133727997065541271245878057994890130105465743798295107363535257076627743254534786110097245963727456965903203848095709769370737608084613320948108355672477091190810511457226370578279091058219287381228166874413481678484809684073954639383898263593045083507370837849044913160990806035494327217020335573674978288898993034623981710400627776183207155900684923324181767975892825228463647683616812706732373219560359998121333142159148193984087016830293286846307477037507328618441820527548403133646538086239069341105879740196741543888844161149961819765379539721303246408726569082510514210579278653150125561941331453116543435045395897244984703216749108779257186640929040154787598805626661799449204089906747095579417164864335153974777088710781457321859354995678326358219102331019531495227922927639242685539025524888626445175102764049532194339703858782747073957445812017224474465930400623547649402655883092094850176565335634678771513889762912823664198469783106408307601803920950624290429505223657346771737863910844865306575281602051781281721286001403771578375169544241406564227804519776693227679848132331850759291620860683970499344367990247596719653371523439071438787584566400514635420367533938546381657796809999802597110207472222201098869202148368241859007003351312036056337856153224535335266616771826690110837604067490917395547034039384657258712397076888246210638427952015783500012259892375924481556971368694566258555258696599093610251282547543393431349080629419979721096163238761494569997331331137241464856323881221045570340739949271953655085504931584772253170336572473416908256852409926068307465019562101950769789499842021501327839498134767109339032201566236703034032333719410886182236661068652258843071352986656152947740635961938533362553407022126345438851467583078068024563182869643316900041282576739485512841653916585437244843315894069656132479589541210388783494811913397246563015547370349201425984313860407651463658320798016408541329463419797648017973996122194738912113393623548420056931742560682570724126812722404236583191280636687386898975379747361068160123150467842208642748564479665862429891653520829927260356285762459714367513485289895861493574271787390499048940980008050525489823611511613223878478044354387435936933295155233083771407682168678328117524467850389598366675190062518637561912385311565451963110457573450808064013216630665159485609328190049287962193379405175557635855663464238313107277385228157978334552152379273754965133824399745852174796407263803451600344063157877740366306709477764948940143674852502330538929409704868450119650990219517753764616414593056260026227321053930014244787524109913315035265330832850481738007065919490)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [284125610047548079492993538,3723878399419406515654096589315,1881880445346907620353327534596,32616672055589132177927,299841498110505285383361032,3179184781543543384335481311755,309522645665377284733538828,297430878405763610013012493,696981374102783336584288512231770889916945,691534197451538212190534726467527252087319,555392668548685884668290331002590109766169,2476152119350389026202514788898,75729922594317519256485578309858745209281148339661022053995054,101212262959,3070237586602492414317411734066,29856974740725743986936139547644467,30830530399284500837764638853993013,25151356598886822673028006196384310,86177976897,70456386216624323759461067773664432709,2535602259293131199580342620742,115170382407,37783526090996810486349,461828554846790351815905871,3783298311641415349487571767888,30992789678531565930457468298039890,479948568225676996370371156,4288379048182891887777912722007,3733781910583041524623105069656,101210690140,2198847505330871796140124148317,479958604479581744309408351,400169500385016218778800736,70457359891139638563532955323616924259,301055737186998254549373541,2535607091158820206273231884911,115168023152,3733781910583005487027845075569,696982703574227489305465605738508566008434,30830530399284500837764636974944884,2535607095586705433272448356981,455783925748717205942375031,114097164920,4594210436187886204,2047375332365407694500056957029573159162493,1257898213499594034883698889344,168164137183839846872952371244856054410,227305210955793596409877131,3723877189608053071699988222604,101209379469,2050247543801734951176386679439,276871759909884336914338449,2535607091896960290760696959634,276870283918123871910335123,3723878398533908688737902826136,268405146651490075718423193,309522350535497500080345754,3763492480676610742045980365467,2050258427823658535146222457507,3783299521305122776637540635304,3783299521305122741453168022185,3733773447659456241663342318252,30506011840789780536692826153063085,30506011840789780536677421714018991,4169528341487910098427834045104,3367345621852282965716307153585,25962752021863695313052498836361907,2535607095586705459660727423668,3179172683282165060019737006773,250275982030031238493868732,102821302973,696982703330828645146361929322973008728769,250273177998804856796091076,36749283285420354081481,3783299521305122770042350047959,2466271570988042082564615312088,31289353326164871647961,2337511298759113074572677255903,30551069137479882511075,213351479155282403686396023352931914578,2159226169780465677906051928934,22717170333585490824875045145940844,22717170344465971189690463112794989,766339854269650262642326091777697596791204601358881706,26043881727986117841469447912264623,2050260844347294320652125508529,14273604069880145037602898262180969816582525881,30551087140883816682465,30506011840789780536712618435154914,3451287882127957118929471830322084989427516251496907923221185314591715,25962752096817538850997489246409701,421299790298822890494320291787363890310976104919056142971335775206,37192365281608807650279,116929364540458147742265985383854338913442236634090,618760337986650989001824920319160173717360312325484301387583689713,289508495935837048702570977787468576744729309498716278446035176762993225929727]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6622999501935636856011695905985787542253926521220458362590046356262053593315951562522334103045907189408012103507903866215516510226541439113441893831793476334410889220503480281040618455505019547019633431694947257180190322459324470142858397905007393567907115367838779044466660938180615143717332923778194251317278982135837005245528618737183545161867078683037533593867436643493071425934565868203229112464618989419169617541206215976176515193888744761851110039595454998840360962870169223685706811016847585974096536833423555251697246818154497434051607162170949613923336979923717910642519047192182641193635417847702554297013375758104970826302256637901777324673348664192577095493493434519521258147711133798203305911690982007697212100426757044874687186339897929001682387677835154342671122383536336223274346835529268422341075297499445614268794531631704975525352488296549999937498935072602723560971118606727790408094071448342129846225736761234380805579723731134752303643018146822449103612516627723511755170227155703390139123241521272839996453253334492628487172775265575244966405461747774700676453315174970086527494918320662100978242449029801381044053787242002243236900272465693709921499232827388603447036008016650392803257398136042973706151131282149060866532336070836055994704166094662375777646801189028350331334178624323226093532034027081950210793628939495310277890298841067159926518936153686152638569143089541911092246069232692391634261318987283910314593757107944737758323616982722924439274008787149553490529384336187619093831146686902948710684897706619287043998819506368152382281621153277159054431336877314036065253131867096676509938416626389117968782037105992784958042032127720978490001210472853536577613719624387363106512682639183435946688487107596898955958736635085096028675426639983308693520689872853166350623719878334171060963490733993556518906331723576407741873614701816505085632445941763619756374663194182210760679572346773609888426969727582241743724053594788268660908883509737877478008138157165171595172801248008583763565170464608211136073934876178115616685378174438183688265896266306550826946128784012834923371870286499992394505850308172106541386617448736198252809811031511947237136790552682591415161914738565235236867612027484665118807102354241885718158546053500578125666651593037164684509954643729988462328178457809399839358421559734348735491032308331000871415945991012120042133137675781504691933187880680003825055895721966591079768902074980713688350764241499726740487162666669980168139704266850715383885118238274604766176348483539448421124093089399768248105207821579557085450845387011559901514614754353281583030027981877844420463351923470080505078275292037971010074384459989940893871395334893819346526013112892510064422391071289966291130836737967540742582245206278871015457945738682830464214486262471256279432873615480484395693042157175447814513025238120547564243819796090824120045002633711333521061731141649749688876163891926203461001604879017491667406556147816940439313213733069803871877722093557143079369615370215860824612335965120147890353984895352115164858048721972799957697391470512720007006922108109438907361150051762726388204525713904793048186802547251916678255212148462439147305306464267324239241384729905006)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [111947453574,3179160593728676871368181159048,11419353697741780578843719394471699323899253960,374776154674522877107836106,127895220370994013727906730510039206600894300591309,257527913670278155382723792,2079965361398698948907810526417,1361285003911588821755758642704702082323666,93545338343163036842786102460438873094548413125843,1383073708244919693518825412262765475566808,3723878398533818651929728488704,11419108684467981837052271416228825497637131529,113020540175,2476107384224384171163910051088,110873253137,86177191186,766323411707186153298233016335662359438175422142387525,93545338343161707209132207441746358332660928386376,3793203032468739777818263033167,302259497341767517918795092,766323411707186153298233016336873056937977809301050711,93545338343161707209132212279368998991541487179110,302259202175810550217938280,6277811188846676124446893492536164956656970722570369668506,6277811188846676124446893492526255391565799385081457317318,109799773639,51427633099602740022323795273871306011226937504476739088586190,2416709232076886589510595155409,461828554846790343225611744,93545338343163701456783994917932603140309524059619,421296777829473234429923826841177474098875123242774021426543760895]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 21550821880599452567665973388938948110520661071545373456885266154720592608226897099608822779160031730407844680064314239703374683238049991585011948267293060612295957314725839123231754625978669202054523263993738795396169382484215668532418449613038024330810659529717595743322585855964107492239725419829513235720432171301128219365924758413271304132584576145839230820762746762878042663939371139505832373361071145329130612727025920756413409551682287381479887788556360173084149324252766659895125306329163196055016836858625431616435014904788192440610639796646655176744853642668849039271079427595871564897743444425794312682063221116591205843742839073449528115960943832780793781496769583208387179108791093621660553387250393350279022728110798465672318886693871857342625780222600697287613888512805298343671671909990087730562562966948616262200783960049029651673286509178425588572874596528856498923439493850576242161770664414533184128415064463041606851978097777780732425180970214094633977461578796357822090816888437298447764460334093411085679016378682194388224550464968688904432258726353038619645738727105802555340963498080912786167794358272533715463129213233035983646980318311709117281106501352103330712576182730910615455858664285164843459346766043023974965547427930608133298275158979065426794782602190036237032259175382607056431645668227171975073455949379530275922247165084290425111797810707193545498743273711442739014573199197144392962616345546251552710075986592410179705910890550906614035449935977522438677058224692225306118766850681353057635099801729449843859030750653055135018064837495005146430196267492380006957587181550628615286318838978549588613428544892252832442884500400565249716436320983526206524611964926714636591057484861849519491777567823982176078733717971456863698994021567038169879162498232278658752052622465862786050646837584300485910220838030505162341475905478152046330744010409157224926541746870154974319824091886822240220496524981237892064102418191585226865721502811294816362715437807401798334154271250419209671690025559277029935385123242884047435450323078535970118852490404358100779063766935156377818150574215427664262298261620489213267447457345004471859929003695427525693804912235751207846475972277993492620945980615157839240495536786330622724863260837100049558970422811106118950239860975963626389943534276171191327532205935727421893139917907446023438528726769940201094708860862603367682945283853495262702683546138801134833045096309795539414684034222431047163960836660942755537662818156226920133727188933281402950661664354970827811845620916984743588345811553282263378820871430472608053508245944588144330698379181894166108834685915300591318084225068171751398787298690786525799739338427606719765405246954944154322522889389808549848146652399884084174436966641314571174977532257337918202472097949322811217844770264308778686183727461544260758525064288854623705652347750574443301305935283738904509)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [30506011840789780320504639868671551,2416716485041508486718147040833,29856974723799011120428926998320707,37339633152170875229765,3733781910583041515824864040556,4288379048182891878979671692910,116241766032,295005647150034184015812242,25962752021863695313052503131985634,85080896313544063617944993504364599011,309522350535497500080346852,111949289189,454574557099129818909021928,696981374102783355927101626065837685217009,83086648750900355681845256572353124083,374784271350003903954097909,301057360662648111433389814,3723878399124258614864468776698,3783299521305122770042350180091,32470161148251430590205,99063207678,696973397761173752458366480077895551162112,30992789678531565876407676504610561,454574999821002989960435459,37192743583977506772742,3783299521304906568672933287687,116241962760,101209577225,29938104371886057809117016161916688,3763492480381354750475570648851,250569863037254002317940862994978314009,114096772890,232140618113349487755761435,23909826915584906827549,28337117550869238257439,4576057476125529889,29856974733472189105270564448540450,127895220419994674564521869248765150071068923041571,33649779844097590302501,85080409535713575534610490663407589159,36601258895891119216425,26861378024972473800491,85080409377202842203191129046980007735,23909718829193849739071,2476109802223759500190170060608,305885979580635431469422404,37487062721259958671174,220050178208687569570338631,33059484033738884519753,20608988302330026630411814737286991,4540129834176255825,32321614270791040505683,85080734133492973311210014730942715732,232139437269527187454072661,256314707179050564649097046,2179001774795568617424694122327,83086648750900355681845256565642008409,696970071039894946381681397786508253992794,25962752079892577412450068075026267,37191554706249824999261,102822352735,307094019379952799304161121,3763492480676610709047746140002,37486702611429177890660,470287197922664710911760230,459410703171527897864083304,2505892906980809658449489991531,85080896402675740690495679971961870189,680637185043761743939122031412482794526574,33060384698677232179056,30507259758095331026126583596062577,2416724951802412891149093476212,5709671416650001142840272022768066078206072693,374785156793719442012575607,3783299521305122770040470345592,6277847115115664647855542081966566493517379234448056686457,6277862084547166471115746914762537287835605978558057846651,766338759927525437155167168352711769792476770498680700,766331816322898932263284573508398961453341545424394109,6277772283674250161570163639510877565028448647000612050814,51428123608937181843800649107837737627406968705406994499409791,766335836299906133040663603235862021504348052545509250,3763492480381408751883483223940,34535439789602838222725,31584104822205959608198,30108185121534821668743,31584104822205691008904,309522645737445879256586121,232141652103999660541089674,31436639013189729228683,6277859095409782852637900082136929191322090847957476087692,340930363831955191593768845,360275538129070279925766030,324003335781555780356020111,355439244338615427194230672,423142632912737698656753553,423138205676134613663029138,308303831273901293110204307,308303831273901288814712724,253902021312832249476519829,305885389230775280165754774,253902021276796855387789207,1257898213499540007081870235544,1257898213499503969488221247385,3763492480381408787059264886682,2773092083064675681564833224603,3723878398533872686328894494620,3723878398533908730530352502685,84415795567524424396280674722102876062,67796956609947007405797159546214553503,493256788495342665231177632,493257378863210619048630177,4159626037183951283645597423522,4090272371908672979719595071396,4090296556919147956344774662054,4209121874843481996410426234792,4209143638755366494641562392490,115168221099,4248752881947676631531862562733,113023031214,4169524719433412293938318612400,105504413617,475112864947218479671547827,475123491568991181428037557,106579531702,484794898125908214825686968,489630601404366731524511674,109799577531,109798922172,766333278002964002825930702387179079892469906058680253,766333278002964002825930702387179079892452313872635838,766333278002964002825930702387179079892421527547058111,766333278002964002825930702387179080000560695162083264,766333278002964002825930702387179079892377528827221953,766333278002964002825930702387179079892439119733102530,766333278002964002825930702387179079892443517779613635,766333278002964002825930702387179375256552265571801028,766333278002964002825930702387179079892377528827090885,766333278002964002825930702387179079892425925593569222,766333278002964002825930702387179079892377537955141575,766333278002964002825930702387179079892377531244255176,6277862082353977220460262391616978789286999339898722752459,6277802215593158053349475473177018648543806655170065373132,6277856096043270713081909429323903983391750824800980211661,6277802213400281111150024313955771022479059427237131196366,30255578934535570724815,34682797512225863112656,32470161148247404025810,37339633152164432025556,2505892906980683546669371758549,2416677798529620899475105159127,897986070980790432665326748704344868022670013302511580,6277676489547825474203041527373162766204096129372555483104,1901695948751124676768366893026,3723878398533530386369204688870,26861197825993812514792,28337477852030614411243,3723878398533530320397163861996,6277736354481990607551355273010194844203818538183964399598,388084079742198385351596015,30587141450182345155275974572283888,30506962616218127946426125511301106,3733781919733761615448401385459,2476144861072528324441068771317,34240472021809630517239,37488252071820866033657,766333277378477799729148786666802384807748642614450170,26043881732822558899625518589286395,220051213280179667255105532,14273859930313566438530751595937588804829845503]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 515156556239149264363660090619700788400277036238914444654418595009538605630186668904619047923147218553053779195083245335274924056045415250585272505476973994383573475710919781277836302899729764167742910923189632260780844822693360935744583385186797696409493190176121192966794191640968874103025527956225160446395545589210202430375688060453102099759771056944556356392327369297021921548446436446975212147608476119201637697873406287850355884427609284513935690461737424691860459586645360168236662670247307744351861048766502300201371041027600970967992053536172200183386832324093006232057921481748299722249038244236331049781184265861670748546619060050000218690078059577304881199873130260589823815142944285296572283558912739597024094790087245881456605831252848391184336986340927302517353078880211451667419984881284799240443113445826003050844794454689658207945151067564774392497852340908503542398787962639444776147165160840277504010639051987263759595730547605801831917707990079403683360330759008245936628574092591940689074297837153735151965601636639390649626028195686133974430399736357548567957379320651657193286755503181621047462527266647747282060120383872615529127008482159913456944333425951378218324570920194679604451573059362309941175453867572796974544666319601614613959196428830373998805377033382699068713590918503380977209711197796783251712955075035380440909267999276833417586857699527642251825500000742847759146496700128827194767104574950605634716912451716311015474161727162061558103164281674257346850161498597554075852590113569459877230256442986514713987310371215719647163441967484962311475690879682755841128472498994178942892736130884095011002237227186195092654866207703440990765031538844535008456917907300753697289636092196547680515128866291878223050995711305525769302489967353702163944605925155901459954595310704659117949116355250730516352695021648104752053892925713681354903944188895259964904787051946089226887885511592271337770291978436256476011075401587798965223825703952670863093804084664850287805754909516719918327942838878047881255125517780820629318099542061928943041732529876323153211442078722236102924687514351093693225146597964965565295926189799649817839252478023709827371240794276072533092334900650261481019231092749322903402754467525315537407375254347491793747558299898451245951769604978429643943455307538274822888013008467097665699169671715379488407419841887432835891918270768091176880397122539764805603883897505129324190360842880357562931093000464441983222834861657371632161183309654909037958104224980102640095536543147541628993432769690700999013445451635200439749088725094458560976916161443408190092534105339357886748414983479679910951962609069310880056566049823275710415130262882155806327628298509800703982662500014433962478192273659812948546315830834234919847925452541458973278394765715084585151900055451538771884095922763584347160606813238503643983422124404544219458005768878080430898245534253507914326723471036512367221140223107570599562165821783737816381583683976507795025397541013251524387703236020539109591859511736485240294165388489832663064068383025663320926458790362443329244998807758111793494715062489790498448658063420993459257178018945021427835612031096783632135969390840402339286251307475179518397923874751790855152749302571241558351355488275840887427878891280796398262299223704114053375700695551321652801975983392563541274154712176015654584780655979665077334337146108744383337319533294540830500903231225460274431005973688939141877847082408690784472040912132658263507644547995405946623294440869)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1742414542274605278140960888175974121740288,388083340809480362934343682,85080734133505068915752721102109677573,249913038346299138246847887147439757320,295011698492852656843921418,34683139858365310703628,99064256529,30507259808878185001849201125791764,2476164203885642158507327035413,2129510768264001333967905724438,2476109802223759500195002423319,3723878398533314149815147075608,264782796933714012697237531,34978161647371867461660,2238410805652363463629657446429,2456291877425353621063954339870,411048357058066173695498274,28337333651061303842851,696981374102783355927101626065837685741604,166172485670591416561234960056685762599,16950613574683404086865992612748328347095570472,2416745504574418062178744145964,3842681951956134581177951197229,6277772283674383966041354823249726779338084537169647933488,2971262829455368706821523380273,37783490024808610928694,309522350535433726526887991,4040787420632753455921579235385,696981374021624002115848816784934402693181,766332913118225509646582210733910842757121848632580159,295011108088942715088803905,85080896432399607344587011642351163459,275661947511497510402857028,421292960738575003824086573247271188794153425715032448006199089243,6277676489547825474199717889446521014660417258504773343326,766327431371928476117475971934726845696966050209765473,696982703574217583366856150860193460918374,309522645611320887280113767,2179001774795568621825156585576,25151356650877569018342764038396009,28042438110221288937579,27156489905753658497134,227305653569578170133059695,25680714168521618856050,168822178809387606603971444087015479412,1862070986719092325309359888504,31879811277092125317242,3733781917667420008022474758268,276876482852898333780482173,461828554846816746537982079,29856974740725743986936139279145088,34481304692310739782954165007095938,307098446706524521676904580,25962752021863400093087530717976709,10304702164990592849198520632842380,51428221706615114286535126048097568881455240304009464887285902,273244834714925284021344399,6277847120231277190436878947918922837925173475025370912916,168167626213903181131345639724951935127,2080011867345974132072969990744461946951833,696981372966780223431342817348940668377245,37634727000958949562527,257529537037775644066322593,555407955725550533873889756378362844354723,3070244848864273304883368335524,10323273131373531958878941419881065943535282471914682128555,6277790243337075781097560292427749796617164608231028725932,94767126701,6277847116211790875853719270619330118054591499190006093998,23204334450932379557535878146889905,766339856232181174992083746310283709160782047428909235,27599482034482358163636,421300393955084118398150683144611510174304454688717669579019950262,257528946742000473762339000,274454203490631046900324538,93547300874076715828436419961833634469525664995517,51427020056487601821709069733652735973824968005343323815844030,1383073708244919693518825412260563230988481,309522350535433719547336899,3723877189608053051911195859141,10142413177601617588666006243121353,309521760167585557207357642,30506011840789780536712614946052299,25962752096817538851015077942565069,3466348180898894686956422928591,270826097397773511752161489,3763491271455481086042254514471,3179172683282165060019736484272,6277676489547825474201047685329965371348246399251545070072,51428221706615112413250750635022628930652707087100499113449979,51427780174275871302582815473210285140250076519419312619133439]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 154742075818414402778614043217874724743732591935308996944228923479826905391645288588622277488429599670123328540565714475194298111509312784316023082515500996905606041038955249087161748237707873330474024168661039220992875932875268535818838240081242380414297271150286090969038459896295702271806748096087327302041880061626062287424893488476346769126793950369946698987600669697484175914598487321403036659496106790264355858946564248300040194409776926327813767324114622900245004728894098852457448859055580438562879816916175361098889945455259959145336605137243356468766561623597861691893088477743471847471189157013532180331262360183115838175406127045596889475490856752472113148569319862891025819854926578176201812019914875089121914928367951553065032192648161279701925966249171679768883193794234776768342592702692309800837146230840973173866736172703675795122770654043012562760488181830047227062445842904737193478927781379206585419724824052422630167039220733276059459719362147689641006790965278150334866315878760646919032297503004470719957788065548727544130960174866071055455759175716543435240622135064036787734748131163883226001040794904111447126169873363965567211375017334740803289642047627642894492247823615927897588820552269838056463511301992085440603975051459146940556673864274613491732433476498930765358305759645121465985038866550428375298752053164111579919232788712017310357310034900687302224894246664941689196797172114181178671005135743432591505376576590395412251499304652863383277850085089407452262468316284713829416155494909537628447004779197983699800811196277542775912668133803129088303510699919160027703674303876864634600733257902683991257982189409709643375205969361928275273775074190881818059628568340780046170374864897550883384278422873285585412195798584253864763098474987182144091663866182186933908797441061533594594836008577809556046311995160978754250183707820240284545679655214464794959586867921423284450608274240554791557785380605951057691196612072126014955536119509968798322782864364195179591593154779700179994707370226137162581702825771545510742102065343968756966198109629214924796411991356835069617085314646357119451516180771607988399330645377032911181596012503767126494566726067676390124765070203084623537970423118778717199535951414545898887918266744603477239577681815080376431260150341626675288052593198360401439989969989354938293202344371315108911783453983790157616753383107531924309795584100459675577388409748251806529841326514476003815249889777999326238466103990843797143784525393307741308412983077017787921807892802733931076631847224731506771227763952893656894697658864288190410202981015154275346555174518652966180240213253736290761165008970031563837784699123658662768156587605848631730133997795758468524999733627243177055421383598680915390880639027806329355565763259060265502716120362998989513386779165579998679216670295493921449958893334973099401633945141657494717440103939950043163838597859920883115301483550261095172954214058339230642609574167265854907421415472107919464833306422586100686765939305972714725294211050703649334771320059136771909011464813415343197390661094210524707618649597458699090242133421781283993922846025963062340423998387155784657786373545)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [28558900518836120726619945607928323,305894981537693609132595716,305895129976429699126925829,766317930853006039331182578775630538494632577750800910,6277676489547825474199717889426711554852046371540950227472,305885979526585640750291473,222468326869545973668157974,479958309151519384916859416,6277847120229805314029192568853632171231413080036644133413,766338759793677406497541901807782237460932319960799782,6277865080991121187553110483962936795392192121434147297831,51428246235520676349786706368775457005429094499075420889455147,25962742176372263129407868882033197,272040631477986096472169009,37487819466748268157491,37487819605291029797430,4413800345921788481,213351479155266679680882796648219744840,25962752094399687139728229582412361,3070166259093691409269766527562,295005647204103770776640076,36749301299813494135376,284125314881608709078587985,257528356446190115056556626,227304768017763046341253716,3723878398533872664338930375254,67797524626382444011397843746247809624,264782501767774641478081114,2991069870379082700797845641937,421298183900318839036608786150225275615546137192739296731748276950,33507511276721658901699567054592728,766340585198874887023168529072465726711811047238834905,2535609513438380711118757665498,1260165177169609706096111527340017896493736958324054748,30505982130228099259251362005555933,766333278315266992409161921630741468966850767609043679,34481304688683962324103680413309665,3723878398533818590357076351719,2179001770811017847711100738282,33797822254624552360684,276871759909884328860097261,295005647150023189973277429,273244834714931881091111670,625363248862177752031207093051114491096197287082891502167722695426,37634727000954654071559,421299791304139965302343382870439539873972783052921412337835744085,213351479155282402505389974711704525658,25962752021863400093087526690986843,25962752021863400093087526422354780,3138925056327962053575500229725352703360107292827834456951,1852178349983812710147732478841,362693684952237913229597563,444903593119979562163772285,30506001937269170547213320898517886,299840317068524611945896831,227305210955804592599899009,247857539806734889492552579,37487243005998113790853,276871759855814746395253638,421299991999854783283640200782058934897158782884787999501867981714,36602375751210209680276,37488324131611509562268,232137076789023220387847071,26861720371111921392545,93547300874076715828436419961833634432142269651874,766332913162843333597255662063228521283612679914036132,37783489989615380241317,37340461887071689808806,36750039923142027221930,6277676489547825474199717889426700673781800076929995807659,27156868263103848160172,454574999820961199659195309,295004614078322860752018350,264782501767774642820324271,93547390240393046072979448567274326790776592702388,272040041236183747312163765,302264662988605082016062390,454574999820965605759785911,4209143639198070324804252408760,3783298311641415384663353433017,3723878398533908750318340185018,3763488853161210071018967538619,9817805478959668766838805465537468,10142403270453049909069244167625661,10304702164991478743359784409111486,20608176124192823071773857920719807,84415876746671973370733302711711669184,84416120135610193864954839932163857345,253907698650631607918955630976775789506,85080733846238899944036504130804292555,225987908146235002309253588375153843148,15612209523925131172426983630989572082039036877,128617809089700860333219428829049656055407378111442,9244375313765968602896380110397918853172734368122965007315,37045548195469024041944,37339633152170874706907,170156356505512300896854858728117836769,276871612173775768615230435,421292960444323887356422897689751049268093219772752579606634470372,220051212973959086413126630,1897311299181887957088862947014566095346350696289849012791336850718737613795924991]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 16297701703790425372856191098186409166203370323749961682389692782948852311851792911273006846586241741442649440528190297773106583721454107466176018983823849725514931223211047013325010200335584160060191119642930403683129455366679705323563380600308719352431197751356466645230866984215717593222800387198252827216589076943975482585580351656201647740547186116102553063534725003234596107656986426256995406849860217357624669523702035157123942719046327913628769861905272854508048298503876378533141899922582861577256744348886482301094869294057903047086511034224586149581909550684555340317371640934865988347517750335471302986547668749891963285241011082703846937868016271647796323837528680443954132702416232702784445706075358790837251790114312947302057074686489084301203689286718482007349638421901422893759429933235451879351860532089411950068179212639535563332730067738186772572161701291317522450667348969630608793247377601561308329391248025115278782497704528799592829164215777946066678225653839261347973133281068240060698130022665112657638052462869781483625972831270369532485494883388259448460948416570521953552885140130732215218519856343424884902759577292458835910994598250065630838249652019340308436720201275339892419646569025828475989070422391363717444213289313739941281482910309288615042160064388913616932361133248530173732692833586897102122007187656120837294471242193705765239456778803646088200125444048752165557816065144472700696906232771860664283821155218541118202396056080814691066890061741767148136418843330581428364680733151242800055094155606346671820122417820627398754673682795202753897223862154026097451484485696185823282765671136982890354081176922731248285892937836084533100003961276548529540967385164362168145559450025553845008280732325262254076395363705531715661759631897196061285089961483771853461687080810137645888197103631651774931163835964874373332903171735019350062717323462561012388024215236876349849393101597907142932327373744146086297474978989760564025676331549028091415368685902175819178771933570254380137133380627852835694978469149297767857816527479186937135361952096616353197839999498263210481295604773038272331077063626582811189353136378699609955318936627876850445525586877636265362767227555006684594737842520929175444600094099460572191986019697036944477251774394977064913459676417015789445691116751206247898719224043737290027769473016021821318195987093106967305899255076852953255146534309245776914092161490060073194595295637459755449437574621531778971148533111522424503549682467843860540227723587638042417345905474326204661015375029873459810835976077577182816866174005766071365649170362523096679519445685913276228376186594716971623388601430187091297884914285254651869085383743760960020800989439608327232053827893995382872256587397855277881073343843686689638758307139893125466647094603902250127714545390524768097793306914004218945839140985839537699782776802548722236958762629533820935248292370844215754002660253266910890473163735247336186757155945009677682426979023078033801609519382762398436104121644601202016167195260969421741708321364546159976903340361864370868411975609206869124519748146704160853254270450736666448610263499966989483181590348173974402019821639308913376869338561295829082548992648248106328576117456954308738094090191702376742256680)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [305886274782583806887894041,6277859090295240887386880963122534612474497741731709492251,3783299521305122785448399150119,766317930853006039331750486244528652799408274354379831,2505862675570295097027421445179,93544669293579838785524926833530710422261855591484,307103759981406268281625716,461847149182795861154798710,10304702164991035156725125017771137,11330150744196831950314472533003018277996993669,51427534974988967161943244920933078072018470688975376230390918,374784418923954293264587912,430393531643407235837729930,19797890041790804217986280237177997,3723878399419406473867554462862,51427755732170718179223044882926080032992075865104416947739792,51427338815559736417377804352758824281318515197874541264542867,3783299521305050719057461845141,960849276335010646989219394831348487276977704111643803,37783489987422799666334,766340220849457727771574605681339800218864640396270752,309522350535486500937538722,3763492480381246611295070231715,766317930853006039331425967690870226072620718139808934,227304768017760847317998759,276871169560024181851692200,2505885649293406934004113480873,309522350283243135798516906,295005647258153567937764523,302259054493771569484635308,25962752096817538851017276697386157,309522645737434879845342382,22433835080338885352629,249913038346299138246847882733287087286,20528135976995314944658188500901050,299841940742280050640723131,6277676489547825474201047685379485393722905992088954084541,3179184780067605682460779093182,766340584351419343566499936660785117416474314448215241,23319422911065019686091,275666374730075200696229068,307094019776269566512962766,766340220849457727771574605681339504854689917343014095,2416686261453242200228716780752,2832519253416520878227651763410,85080734143406172115689785660422921429,227305653569578170133159126,473913974660849086315437271,1822452069906255648387078724827,25962752060549764262578407898848476,3496097430124663032834954894557,3793203037191682791815397776606,2466252220942939755127671758053,305895130102515090966093218,309522350535444721643167141,11419206685789655067329748868115730644255219165,6277856080696120755118414518822120160568979712956971720168,6277832135453339354318654672332776154012402210072812690922,68333320002034065959394368921546025976462018190833,15543226269498135136072632964377895794816074865189194983277101413599475057630468480511]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 4812082455468243593170950509486015209594907353329132955522558009489061319960197325311520832786577324351741648285680385467342767665666523362752630945788162262117455154241403043638511102485313325043513013935840679547114429250774538398453575805578826124525938480131854524102062603729179907051037386105148850060186880396786075978803102381911624582492420717903208797849644654191393853500515101102008654133020710794927528713286301676928837177908757718214432883171251004030132575954547922275822347393200661476289624245601844728939837062144960941419032373181306522047728879241672551959205139689257236216143981270512592606834764080281764777540571324782282654302952168008604541133353524238960318795362494882206461486480769941741142270931828031354885238191238682575404414345813256700425515653335037984644123937711650520522590977613483866519900223306014815415426682236127953555407992434851979365076493327078582804669059879111487827868042409003864251891014156747767273440950471436091262711673242820730809267052725526034363181871601509831246403640647892206480568413265853978804405272093051074522268143247637056086819787995751557277129673487680236700372225566497494399005100386632637155261357024008115281530244330434708914990502562706420708930303346268760818349285677833876033615216135193818760678773020726570131100919861261843145677609847571197973633084512031234397406094129780392011198124823574727517211097474609491731056369026163538536816597339767160371522768278766122048393242955528872045030903928870011556851630652107802479374430614500409799985931921712633754428938736531980853922337610102505127005894405171318727258476230351753719512193768531821816961042908362535511475757767650370184362227434297045874815909648957069552878988932959755777660777060804793248408703939671241571370446966164031615996029496588500155932648114070095231077593765058570425408273981318768190170161566721512739198950972407581303998355747833971268192022306354599649549345160810828473178274995693973696415502455388059860981551822990289789836013206287689608675010732729679023385726048088429020100099543268175473236660784827258440101055997289401255403950495254282728275631702971583668655417776617720969780222859503622441361737338367523703350564635352169327633954001302541681145539159900559284827170472642682300334572985211981612082790260013777934685858833887994733944712552586181910524392606960606154903752179620910854449512101879354406343276076334959501799874798814773156783356429973519070159017150683178745855560479620160278967325370793683020474371912403232266843521266067319972571025377734931964981812266678298675178518077394662956373473097313472152602539781834857925254734223536278166105025961448931083812681682620124243951193566351343561020283040667422239517316373383393689771530749666231654255183952461161248329547512247681911780488661799916129341486788502392588328714188339435562771158695925737416308947140708405364368083867640254527707112851753297709323957931857732337262165116824007640128878606544187330085047840671548423310656634849016712064820292236614189627536336901077032139862782583226226334626737301920396456809258766219607032880)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [305885831952626452662230554,51428148036063403169710767372503763371397127257535743769452065,1257898213499792219662293147174,309522350427345129734839848,276871169560024183193869865,295005499630151179220688426,85075865770817532749033080858889461306,6277859095045790089508148270876785758136316783082046135869,696978714186270099941170210876477594902079,2535607095586795531653274836544,168167626213910435128985185269029412417,23285474029140240649479316111662661,4090275999424091667344141688391,30587141411496276097637285905604169,45749042318667342388813,3783299521305122741461758975567,3451222058932532823092766916843908270356989587352743227517314344820306,284124281611710407660215892,3451189147836927518669245230514729399536307339943196772470976826973781,187506402900649747578983529390006127455256630421859264327700808606858814779195901071269462,9637098278895562147396617126921747495177348843184685456983,9539018564280145260461682917184127707425749539364934917720,10004897208703375473402620413437821708248866278755729317465,9710658064857124812597817784224962344994068367296477699674,9833257708126395921266485546396987079683567497071165873755,9637098278895562147396617126921747504180368889431664795228,10029417137357229695136353965872226646183746058463687614045,9735177993510979034331551336659367282928948147004435996254,10004897208703375473402620413437836216392061622394056777311,3120133657793408033755724851913249732302492080896991235713577474651279040878681697,28272141499080110232938456928376663250971207664120578458541124659855466082,3451189147836927518669245230514732058316817468269072585326770107063907,3451189147836927518669245230514732059290491983582253055487874676498020,3451189147836927518669245230514729399455227226387701118587448074575461,3451189147836927518669245230580070926605323731755678217924429635329638,189004444547012402442120109989438196514220255943989065238832460432931657375331190191562344,2379064286674584383044870547857646756532350371131726352138920532028426888702795369,56377825827973983313516,28558900526089675608296524681813615,302259202175828145889713780,253898125888145605391393394132514774651,85080896283817785163665322033730821758,2466271563903627561578576092800,31732093114755835895425,411052931922660649335398018,421294366515109618990639062392283775565983774364823584483526057603,6277772283674383982374908435454773025580065693894522084996,232137519637010374876733061,421287737773068427920421587506973939071535526669265529999275237003,162180582872703585534407842293876465292,60949159435404012920463,37193103907133142900370,33059303885337755950741,1792733046039857280826529816214,304685908162022016835952287,299844891680750355571580579,259945322245334287285591716,30992789678531565876379096182628005,257527470606111626542816935,252573441568105699873661650736127024811,22716853391916786698027702912458422,696982703574217560394166525173456816283328,1897311298850523242727275226421193700637900544110340369352592139756223148927688404,140910500516138316243015288225541136085,13871760494860150426920839419245234446411767518,17282514685516333725197937416347359,28272141499080110232938456929045821735827551696772327706646245316435582689,6277862067006827262496768211450368251968375506275046694626,31436620998791220076259,27747164064665387048676,36750166096499361029861,305890112173789270858407655,2535609513881066546688106077928,295004613916182279050862313,425564321925098646422986474,1257898213499882300444222693099,2505875973606628843156866244332,3169280050826692272139925954285,10304672454427731124352693495111406,10142403258357445366362873000664815,10385831768339709429784969992773360,10142413171556249846133802480869105,83086648671663730686843616574586756850,6277856101157366712426295621252649124935272436157156990771,249913362864852796526000706704977436469,309522645611285702908026678,36601619197037461151544,4468072241212071738,30507200387757775583611032619196222,309522645611318701143826240,2476177510334555939558418128705,19797979183146072394007623774641986,3451189147836927518669245230514732059290561313061336996947689824526148,51427755690266543322879825047334494055619592278147888431144774,3496097431305362715747455639367,36601799407016607522632,309522350535431527503634249,309522350427358332196888395,62271963551311838972215104402810247482402209354754741644762957,249914985616125770868377612486201548629,3723878398533872721526152503127,766334374129192001003119355150803912468817007521210200,276871759909884330202275673,93547211807208868474339047455635876186857089179491,295005647204103772118818660,295005056854223827994550118,307095495659967842331959143,295005499630151179220852585,2456305178560938499173879947114,299844892401326293803310956,226095842198148417166548845,295005499630151179220655984,33797804220431612354417,15416493386689754300513593473179508,273244834823031467629715317,299847253404458930050736004,2139382855178826843498389610378,257528946796050267701944213,307103759981456849305902998,30507259837898603319098197885755287,198285677884097350955343778,307103759801312864211083173,11419027013376445164248648590797066432081731495,6277865082452845832335998708398036985291201624705139646376,305885389230755488955801516,305894243776030252389769134,22342589571894734838816539203696888620087781255524400498316696374720162818826579419068,15542774160183486404421838654842418791240239583369170877386829811674458305178057777100,3783299521305122776650426032078,307103759981522820003569615,1306838495002627783661404677102453683691474,33060024428307821404116,36601799290461129056214,85080409535713575534448358878604599256,6277862067006827262496767481135055208094476048980466114521,307093872112330767941443547,11419027013376445164248648590797154408044339164,252573441607618231214372233678394138589,1897311298850523242727275275547852879055329644768863043309242084667809860137951200,290177175950145429935923169,51428221679669772101184778416808869619407642037687249314160618,309522350427382513131167723,93547390011719972026461228728123274522218691207149,85080409535702692103018822832827572208,37339579102378276298738,766340952447857157267577967333744749217092473300885502,309522350157098365767032831]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 446342852248076270477018976322095013463273945937376877265681157237851942043505437378788942845539902267057682953692703566508398022504199149082234841119118516437318537038950134544749516846645229314873412053990447185023785288187248365333854299709527043790916032077108895807638413038157143287967533428157119210951532123733869033654231360528340043979805557284349022527401915645768905614967046976594018038571980846215033969870473847567479633998938220779351840346729950153344828719842484937312197110041155726410635402360965521369118320067142376488254891013613984109333214813319335545765401962045341047287652771296945996491656022120988009850285887943330938666128668743961840678754337476420055724068822469058671212334697137722116994946023914847391649567429267613504832528551869319166486417992020822885272065027631902851258792713027383566129614193363908988397652191038836014630003285875022838447796949801051960977818720594045274072724057160822054170768606003935225387220560690095506741060370033311804414004804170772381371411225630796106956524945224522025794631939201240255782503556453513724565488261346304886854494158140095779740274486175931901524098203714496557370365745236790756383244022766350311294241396660633703524456406244927421637781444753503830008806969138341333083051722313310233196342793783460950560523795835880284385593008068883384664436537184216980361479441131782502551682891395977773563268470170858313593243989344732905761160818714954685676347421203103608987225849710129525371765740683730427518343885785021347673243217127906365760589755452154944281770353272749114630195682223655390135379895730807239050716703693805427155435702709693083358509450688446577402668163189441706716575452773445960234236827106663689157526455219576760625431182413143161445331315699507251221411932077347494052655494869353804140979341240477548299575778717374064094149622526461681159913111561636943967520706579102999193441997953546623361874246487026370488479479960322315760276588615503909186144051787913764508243151482543847336701365551802516953056569849120901516796878854247026530504646239007015811873160791228156848231047495693415150281261646832745429589438705004101660625023174674911185115605676921365746627342933981008290898873683915492988385574440243179240447853878022327373992034109438495762880644631094123437786586709344035725812708718522789680620722576490477460506228655846714601994395959671353042006064084392286620298357219857166519003208483829282641641651955462550937061627394192663191137804362974876136019666471435672580294386744094786782962613111265440107741824543052537682928505158512945268045862061647458703205277275518707016975421512966328037541249932251741323116518582404781717453170595376328576302941042448158295118852945711768680894147154469867489356917926632279100682708370597381089830558740633199485526939738444100849747674797952034697572110189501106969478017229130464771034523667429548159215369853544525561772675088178851626277543428754956109654581986525281923200789590372969472207445788134461022634140954902342488736983565535578415651494878239799332771529611866081649689277309857445394304336997381241658763173682686787566164679079949445375360835653165838972077898838752936924465577994484709791088875543198673633311408429643016986610611738333007966745340515309277752888248941491677123217707038638115587308463310551546980754980654091145616385891413359103309811993513459750123985053793049510271442230587555003874270979152609498728857179624155738150855709697081855361518372079937928551052238730499794906405028912)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3723877189607710771740029984768,302259497341767516307955713,84416119897888222538150001747999334404,11419359132290279086195436548323473702077767689,276877220794718876200476682,2535609513880724191750686416908,2476164204180808097878546817043,425574948528828354851741716,256320610803686895212601366,299844891680778949317238807,14686138447473002321983193708699675,305885831952613257985695772,18256278320419099347183525222588446,15416493386690197022371360354738212,3723878399419406447471489753125,2535607095438789152135241965606,36749283285416058593320,2505885652245102110209297260585,2228539928253491229706305445931,37634745028551598252077,301050276248127125394169902,227305653569562776970371119,162183666115914681584691928581572010032,308303831273901293109583922,30830530399284500837738257286864948,322075020332784748632039740512342155701496697572081822407931297430716075417666,23204007592447390921342438517284932,10304662507381364878620179015966791,7871280268180496029640906704010770290138183653419261304916,93547479546819679739437307602865543946905381675093,257527913670269359289573462,84415957876310391371615899266912559193,10385792145795528748373012304928858,139589106786703696847567753974044715913212433768540,28272141499080110232938457661090083622793786970592410567190397303702069353,85080409565408413800796561580231368818,257528799168047884085928051,51426725802375786284644086956341350051179109655058029131243641,766317930853006039331020250174157796930329102772314257,26859630445771010318482,473917517336552123994415251,25962682755250377431154673724072178,231605383160464263028231839162743371659899303499958910991288174858828728181029,696960766443924451971751428546430065123682,85080896155033330728815108903802216806,124297503744327434973392342666294042997,421299389299987509228707342509196056876018886000439586266524590457,766317930853006039331020200651715651089149479488823737,11419027013376445164248648295000642903165084090,26861197702846361084348,6277859082986082276800974486320629080087591913697916985835,51428221532991275080151785471743629033895135767978509533946348,766340221563038017981588666087159177629686205511868913,766340952447661154624231506778789845407086202514022898,205410039878335483307465971650540581278402476493934867313388645782403761992381457431241215]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 77913518022753315375898411214137355358465129698412969787894067993052122544455701237204076119568685167785118924197063659314493367920833418842411729414351612009101742538703761045018974213475111989682904731603808265493380107604322221932691082153907234911824525837898044975886663343766328175143692273941159749754087510312625623204842819305526759290743388488111022678029536509537645480779975256842298713255689962730917769633013499597496031419791874725878270942081991063951713074793709753777726632884801262781803460604728238633526234528327935029244787462693674865925409319286887962788111032590334784095450298928614094900047593108646863188676119789359122377326890289970486256646320631254421585903149867069520902228839784355067993666082845654050711982121761949713671002860341972119228145875479096032856416479470103768454187771848255951046590158236232838010878023486228115292039474975680021574903462699060958975284630376518656994129904786743400628469765787506316871242376571248248163920247229967496178165591572438766821694765620333138878639081335840604411082644310517745502271064194648136552691452449569566448991803570579958663101971822504337159686857608407615408280881350201590195349485534826773817715728905880896562492115255931647294067339968310239354898510619592637634560903989738048810216255771070088984577115302722682753090886376788490448864415896538992914371346120635762676061704658997493940335883187902779564230794734799205428468455624104378023621641333400610034916664613295197976933626727296261795130397128799815118516382337464879127750984558568262328409760418885373494730500099588524416756525274152695554177433707917327847652954467684363609806531298170785800737030461112741648842698753002817681605547273496174044332961467029241694308136007979183785926489653635355415683920746211530704573502896976962607928377595533658229051039770290899214668650566094298411416562963512834969972301645002343108808099523623815033618640129740727248413893441377435311240078341685320278424386863288136339770791124540144333248705374466325665418727745673935569535430450610046602243309565757824886890546206182892384426778572848087293487817537704378788593073795110035067291941254972997761569365433546013554734924552858420482617419156175546503632131503656597699120254085013923049390843485972135939769733234252463904614948596970191091732175163909867598570708519326692044230054865306721900709527542090743585851980379111821424008538087890366125198958558890557190996393394644925128891735624242635671114468382261617223259437536967035142426471704785045855268184773709418520375182047643600190007346760062813559043431129201874530220351627923511732726432343924239326829393575374595050146415647957841295721706642228294977468432017680326092127614047128871033605921209199306612712756337258999122869828597377050720527859213745509390968709743899264515453553861331007261934261801458087236253270863870116212337016450764249434447103201636171112595911013122229617406005110288817668502323392941456017439372766017101056957939405859651530101306730735099802)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [25962722369331634563323470496047808,1393924195968804341338946325055710225998535,257528799168028090997449416,1862087914927247936883016475338,276871759855834541899686625,309522645737393087933489890,290177175950145438522712866,34535439787401395217187,421287737773062441243804349428067553654334392082909762264523481892,22888965197833221140012637864990982355378006643293367227502540113141945163476062151461,10004897208703375473402620413437821707658498410801911997222,9539018564280145260461682917184127715838401717658096935719,1176403598497993426195876114126189879782391216209011496,1164430977084978669489951527976578089285369816816952105,1224294084150052453019574458724637041770476813777249066,1188376219911008182901800700275801670279412615601070891,166172485670591416561054809473175429932,380875690648609379120571881337066617712706552843871000453317562823642461053741,421287737773062441243804349428067878212502132357064524576021685038,421287737773062441243804349428067878331358884714630499937484710703,421287737773062441243804349436043814282876432099081813711478235952,34978161645170424455985,1306838495002627783660961901197088123167538,421287737773062441243804349428067878331367347785807738885216052019,15416493386689754300491601089569588,15416493386690197022331776322151221,39315798380466888260747038636760517053405358590342019336905675955897967414,19489294636438195265903579528049845225957103049816323698274400480741821138036205593399,478747907268022917510275903,1393924195968804341338946325055719354049508,93547390011720637046117231287993028885933022684137,22828256850140071304349266924352416936117963120879065997368093237252881632770341118961,36602159508052907959282,2047279632250057444746616971275632081904628,93547390011719972026461228728123274434243802342394,168162595631566193864659346058382156797,421296175129582023901174735817065477019514226094235085667751601151]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 230379203369265740584925250692692810734088806852120264854696432133282938540091061886026104623725732871506771323564260338027449398900850639928067833895789092946592460512609861099731795645329126462793967142539458083694150196279725569963398388176607439459259036479019963775248029354458820512250763946516118569172424308373805554618639213558074862883585160300393074207778223784377028244308978037504390212029823354346812099291532039305870849405747087508788753590520523391310472896204153178512052750406417198384095799980030794440198127788231335411252657569140764566335316014545412599266373838296268661738549343686113433124633631300776589837945944187745310209689680459708329345171854675464602848589675004287075074884028370882978168986113196844993361272792457154342647781661575448694828693817504518269221708734084823445136902657900001388369473520890278360896333907866737935392889259203847440521386018615935936821293666866747321081236336500580707498083847333313161990999754837215527952197488823422547795201759710122307410475406455660149639366696996866827089715109950021275725192570129705557021283345931317148399526855342269717917697625987019189105124131037903415171849191322478577280990214815754335453997961034865407262674932844937717765482395942302484811297570620961448716758838245131587771851725902153147627201376359452091782634381462593071624140777631583325235564366473204389473870662791676071064042528977978659865990769911366967877739928198541069289515938148785685499556358332652568756111916017335303265150458921463052290145820299362527020494981944764451781742826998484521142323968679713822665157565819485843886822446493954933470470869503435101264514685784370534053214297093942543030947793759479903851000153531977807928946770905782337194516270335986771949737997153524277610196465492988869539797363987526143367225379085085630990616594272249157428284444198690328872813668627362154091765961459702308944453754191119540967307225858086261108590885031101369364424243327113560274876409812477494360810034408362258492361308157922113598904200880498980712952446695293625609032848157060882906958400153477745034629051441970928304109341315674978963478124005818081616917556196519702440333390027752306889282069787074077729721071760029186548196065409752668194061673974365742549155525700224116497036377103386780130482245969540378859861296431168392586411247656818459190114114520558421094003332432425685351395042924273060915689101720240743491266693445106358216206865443404529525837155350718857745760672038689537328162102246152752047693299515821065925541252355302776732485998565633605460367051920331998507877154738089740573537722908719437268986053329840634789009685821689665136803812410285883426131368332697855688355401201323144657925949006718750437383799461751194673243308795922830820309526505656770030382828753718256660337340577324304147771726925374515218040674591791919601056180136761235176186776198885542800437683500156721581820269556824715283494042088159943431518890954490488269854320762341733513442673968365908397512)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [93547434613210369087707511799264599796794684515356,51426725802375786284644085623543402545694230290929829223212062,2794063134501125627442948958128782025802979326573897366619149967579436606951498783,1221300928796798763843093312187234095245222933880546338,1185383064557754493725319553738398723754158735704368163,1200348841324022939607725286425413461875435484944442404,1176403598497993426195876114126189880881392686160323621,1221300928796798763843093312187235866258796584763827238,46493614581129074599679184733528639857508124126449096735024043985436484647,3451189147836927518669245230514729400753321237179195458078790183003176,51426725802375786284644085623543442164611780997367501399663657,51426725802375786284644085623543442179120957606762019328271402,51426725802375786284644085623543402544486928271206639795840044,51426725802375786284644085624517067173202689465219946351338541,2816385694548672474058272093377086468252841471791104454380757221821192319558362159,51426725802375786284644085623543442179121990696509733749564469,4799291794490586945891972489838930304370771312297609782264548463027254,34156746505225290970786595963872312,304676167236186241732944953,252573928623278292400632431446867747899,93547434613210369087707511799264113379429371880509,4090275999424091673941211456574,421287737773062441243804349428067553753382895476493926544846890050,634619095309843715565849752972137214129062494639989841,6277850098770142199855851580692021291565469824145635583060,421287737773062441243804349428067553654327134691069320357666169942,696970071039894946382862043457019874255962,93545561350613692515363622798929174888276320232668,421287737773062441243804349428067553258153680237066222273336321245,421287737773062441243804349428066092984083338316852048757436589281,93545561350613692515363622799077343316016809551083,2505885652245102108008663393521,766340587072338934184433716104228290235862426750199036,766340584351419343566499936659571617002593351957390590,3723878398533602470351252268287,2129510768263911259776335062272,3783299521305050683868794791169,309521760167592153471821059,766331816322898932263284573508398961453370132726719748,766331816322898932263284573508398961453339346401142021,766331816322898932263284573508398961561478514016167174,6277790239317188053100827226180804292226098199289758754057,37339579102378276824332,37783489987423336539405,309522645737445874961622286,302267762221753456221332751,11419337378809676327431547754432420262108898576,309522350283216747520435473,284125610047548080298370322,1257893372483076767402978747667,3763492480381408760679576806676,2228549599512852503118748755221,2109703731620454446423601915160,10385237513598046985390305850467609,3451189147836927518669245319957285598485569694929504649508160789718298,28272141499080110232938456929001209353735643476408674979807460895451194651,28272141499080110232938457661090083622793786940861293162987295945247859996,3451189147836927518669245230590967938688433041553498112509061805057309,40640933679050676507934511762317716823994395312083748372432136461937452318,35450820426264172539783575353885399137574682844946466242418992592546735406,2486041130340668893880459797901,766317930853006039331020250176577272135280226391729575,2773053392567967126222205527464,30505942512520507894598563736069545,4248752881947676631532667872682,127621060640394991930915419651019941295,696981372966463275720961035451447728973248,766338757474372679937852182059579925935780760024163788,766317930853006039331020250174157796930329107605398992,51427755738161413569053825373909942263826115627732341932598739,421287737773062441243804376679903493396391040105286509015135069695]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 286497124401084782723028069814809648474506742544102117238506480833822206146569106985315412827630294700776281916833404547314257541542583895232599814750972131930051835137948821199911462000562984647546374282915646384646252420035062072970336281966425360524500060643889656534039670582501524867640739705393179038952483763474722295048293196010520892088227764469602199364134379788778018798562300577080008217202097564222937754832430161812253519704952847759599038691458775911583663631412235003987355413080869354816813063653094063836825693577114544252902665836772575562323297350531779441203182682592457128079944192238428586399767677784542838275625357839738671025808442454436595550451793649617398442279737528845537440528531575138947691365637809841296506247887246539435806453304963820689747444729328196778751016530646629267883168498499403494030966174976887509479491017705656288272007243078564956775841892145129336754714115652834823012192759216464361786198477079154631010000273288132576090536078050367136354513196802477676399367478463801849024027028611632583910883931364467618723571681110168666349289347799949386801595435666125199158814071924552239848433377133373650976788471679260997946961299712234087803707604328696938794700968583148129016031629338972813940173723497326921323557565292637644033927357505577621993329637034420705544957999017342159059468664354794773709693302228412593788295833086443904413340244606945888964475732501884774014478821644684035066421224606533312165615995147830299512441911267579131916655931740744796266471841249155865161167254156342250854929045924690325810339609014957524693546854746534155590712738994618021136135528228729615328198146844823108226474926964297893501827197514409255034229997333020209459874431444114849137039696385074492845300628242682060540924704173045779064997506885860782911646171646663971286541408136633169534052083710565227980350805699860245917016300189636582153526066971006295436379902696661042313481417565223965981768432544173340790834951231256666301211337380265142115575121830438573887936380018376051992136532097830069198109555882581450207114979647331123381531527556939359698474501080238173565543484036999082113266328384964219499593749773394160394103293353891400913869005704504045579350074638185831955334114392544373478212660009750174578311263420880549284442904680734169796432103650079941806380878095997571825006542086330597933270304211357231365458020125612223550757128368699503852680144258471851387040352022481728589614311444831460934187258933850943947437825115696034852535945633778650870065756950568923465443372562126387826079742224030333554677403719245065877187061714384756120770249089467729413152141790055513885622794513571228512961803136455081690716963930681956762117445665308723866085963182858413939587406132604766380189458799114772849181679458182139264087146702971310994000691213419719509703629643354029661803069058358413791048369841342562771422980327896934847281786771110898155687744751421357701768922846726318179048794691644010253147392826932035489541500031505122558606221754365927487755561316687789959376771682451109348617048572628044176497947455005086320541238825497819757526554721004267909393612866672266160)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [93544669293579838785524932882587621695596814313014,46773628239752292383868226116718351374027879917113,2476144861367694263810945623610,212686865038479993867570992698153215547,1852162631291736444184986134077,3783299521305122719464814519872,31731660751601301825091,305895129976396709213677124,309521760131561158234908229,93545605952104754596285716681856670291101316720202,1881896165367455693405659702859,36602375933722696132173,11419027013376445164248649033519003380980557394,51427755732170718179223044882926080035410370280247833994372691,28272977364397846422001271603052294647531792623392083534393417498249406036,93546364297228873567295480164599482599279217256023,249914985616125778837641376060657116760,249914985160515479378573167520195028571,93546319575950442556550435014531631101011299837543,421287737773062441243804360346347852811718216382482012448394487404,11419027013376445164248649476240854552940029646,766340587072137483699740872961466061235942454250088143,3451248391022917687646329033275431250605893882432143562370280328701711,93547122402777589658983530299504002653906804320016,28272586346428645365934611918472804734562786543966278733265162426091579162,231612230515187766016992223251804825674917449321078504484629214419648016459555,257528799168047884085929843,766340586804528541317373395263037737670540041093818249,93546542724971191751212243943747446275924991321994,28272141499080110232938456928376663240998833312984308169685799501574612875,93544669299027679807497899708542816568315242522509,766336930597331464150226400420364985776878908536694676,309522350535418324773152662,2080055731869835063316160683557780145874841,249920014593915945603416079047754295195,766336930597331464150388669615223394218181304037844894,93547390207725938848569356074642574255194541303757,10385792160303081305601933384132558,766340221384719168679275441201520793434034351900108770,93547390011719972026461228728123274434254271326191,6277676489547825474201047685329961741323079620131361138676,51428221532991275169360218760078436533748656784539292994906104,508585657354872161159374685375123036013483222139659689860409211830976608719642185122180354578580224602869629832898559]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1400285460948097449824759521208542537749257194227734666587285101602279254268796536964281002112664612793253819204906386357643220260205784150773042436921780982133235084916636794443451911098700756104046790297659005678118025348819718165884274282758721787252500364481975447568932995702018935846278208998152606103358714517481586456391219952669878094033092183736290495076761871240784268915788367898424766598601507118654190234037272868608807568774578652212116398579579964066036709588899498115992856569134794070015459841927440387144943451113935643824530919537731251662136175989111970479884127643404964501605466718085591152802481978709786890791478485779929216706748398528447958298221184378547096040999139437841000333792656327464659458764047851629704438023829767748334709940714788615614413970767140596392882372488672482038417793262809810295022203798996621072731356411475913534794584633819748256797019747670932795953235634520951754923018988816785634303844769060402690151586802053353031303465174756771882019540804593520886780559919191982681956218937354396708576464852334350943841022873901882134008263284344532348946479152544129003954229357064736170256390801532519077128608333982822758424392426805283133516059584522447704295554776074290328313634677319014303730584894437607582688285069615599322144157864092307197139686221666018245070173861321946722374661332652184969864832704644754738196199458237555910769406852016546967068291760564029978494223602362075133100195338290318016430435528416284096393853593813925526755261442860387685375127200302325032884757033658081912975869730873035136482166883645191907266267568975315723471308209717291634106194838819363456977703243308350357913807574198595628025835110395351634086679870976662547280703947505323234220514727362880242777046089145265407560059922959604544534402457231154230316546688363723318720094805148574968540380961119546209451274300145959982303407655567609739309471269379866561591764257421094040764427139105417350291038818980054474871101920396976316163998345989653858239220692974739718051824886722414560657312359403382032277406835679162585590753845923835111500117599052525221918204341867743270330401770803268737391753686126706046399531463726073916330649365538419807503313541634553226072146460326386624093102216084816172844274603519557615768336738296343008655954782500007033858156728722063723292852270502518293972980407882289341906097464428026127296805999501230670882423556086046519309113286610253152579339198858871282669357145838630928619363697126835403044678104934837398981255975040053972399034721085199157572182666843484779294789848298024841927142391185955818593676740710102191074130703815104658460056820934248288745653883000506668179231354389334981253221391004099893859329692599721958578358363103596584909439745273879003855999365926828224748008114949992706830075995544309169126789334378701957330278953300313872200630374698683866327411731138465901613708976496108691078836134624459745687238844570277307883888234646954899326825360990945086491163637116443772722824568174532367128384)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [29856974723799011426673701659519211,766340220983305772386093867568668775936828326337226988,1393964737828373492158371638176252450744567,6277859095045790290957968025243083186779548044120296958204,93547390294838224780349410972591963157373507774717,6277832148972407911038936094855014682767403003740559943935,31436620992189586909440,2786652440789937390935840415088228557863524046114389535187861078910382038731630850,295005499576070600296900886,6277775265501582916400350857008089989800804757636241598747,766331449966186025423261163637834195565359608930675015,304677643588342438729558354,37488251950855257368916,93546988598307063494900683645064085177832803051862,37193104045675904543065,421287737773062441243804349428067878311551842610162691869115558236,33507709397909322960942432741173597,766331451215054982453480972589904621752658837403773284,421296175129582023901174735817065477019517853314325708734687783271,421298183924847751176722821719199527543386411991901619296174254453,127326405920223120625023702260468947627251970106335570777331943126127397756469029897021838,766340584351419343566499936659571616804329404767840709,257532193476997654453529030,17850630121091625162952507038214601,93547434613210369087707511799264113405835905247690,10385792183277394244725372342643147,93547434939884764807456009116014968834307338447308,766331449966191473264445405797100708156868589407087056,766340587027835445109045700098634305613603019723024850,26861594224124881775060,766317930897634752983022853848012782113219295552383447,25151356591633120091309050243623386,93546542741310726889398322311417494564421127023067,93544669293579838785524926837220257500935653960156,766317930853006039331020200650506724909196298563627485,307095495659912849838287326,3070196483124643542324197960159,4209147265975529168691776629217,1393962079372381922326625830562131890055651,696981374021673524558879597248357961181670,46493614581129074599679184733528743308000615163618949727225439887186602471,28272977265655319050211634590146965027480291286703007518992525048832535018,302259497323739918826580459,226095842036003434733644268,93546988598306398475244681085932326695448606058989,28272141499080110232938457295714815849526538494032766666908263601253853695]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3200085716296678969705192668697324668093081822492413798856566752474685042647330843844490463669511331044552713724148690491284188641734754085983561574882381838083267087423849394804000570068598873276357603069296530930525137185490235944195401483893913418175552572034719765138897926944318089742913846598036603181772467584681256437885290669731550064392462128045127975951191169989423983197281289451354641700198654299030278218432794030480580766303597699007287043829875292744233350652323088273325097823892031983722775404724493157277662680585600172638794511445830842311279300168406453704584409726962367250528836128358247216866812841610230929500472647952978175263288785966559421900260842284225287122230576486225732705785483100884044332758274447453333404519084001786410562903509015721611799600736960585917719814506948313303111703449573349228161883299241054798801950115810836257890925083920046404264917402337176735350936799714758332900973133040017789966802534879989469828116440408554901134562083643057129017395213332780180218480038927120303579398615633819062250151612399677552118129390745103721410478362181077036228359466578157054396114637044013790433141967094400068118074314807332672337977524698751567702952473111746158771787133070575828773552855228480464831415197184076225473420700788763921074144004892097934499450412435311314463504272979454040627392683254770637459071248254300771115199574418208818272466280611111442818835664398693792406359197706201482479215040586370306934937820911415248175773120958734560291114443529573940712587202895668840799039352390579317973763207102582270300788191562213758272550264283684449184081333489405381661430737419676453477423430121688098904387106726956082400243313181801523045723050703675527705760110041441700831159814242725469310314028858138243445152290694020260063795756040955853490046594439253469270753746307129582579573678023642780568137941339670756183525026091090799718513398169129978177515375497891437884530079768986683508256239543744093220561659767007480650619358450150277311722774918708451716735905047157247300373533079794364411660902807381721238669224483028925163055116430738094828671081353144747266292847822851784844452615782044803213982136166240720719244147465658175724372758754157940111343917798132354544432966253315126489382147687484171992061374704322168524671379158566132897770227202164034953113300784884945686003953694056531279245908091582279932195673719812962057898836520236917254578612838386944267596171781501711191572122026931342025560224048087348228585548985754535913653011499183070926338188759465405635666855665896592346290978101071119761275126803494218570630558090389454375473787060581566763261573690813190152977369185638581032400274568208578681096276623093349996800097237573844584501513545974028242164873258815383587028060896176210726131420618056029938443414367134462300006051694108152499464854453024687461731488247794032080374370112573022789754048315190448888638760831056559412653071408569134736611693253215005972228650226519955963721584373348667912525438334505197715900087769518121174704)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [5675490061172982739218650480210645712445777891117880292910766937778724,766339122849798350205364831981005053127150496791308838,93547256207250775090374166989556260765231155161639,1263255766827695813455123735332400299158056,93546319575950442556550435013350246738994178468393,3525793483219680904740319930923,340167534276115404166972706919949775129824712660447941307111858008593349913132,2773092081736095763897082096174,93546274974460045495304151941913899635848806574639,2069063686151285674116052659822456345733682,93544669293579838785524932882587747833769776032309,93546319755622855766453516113923506065081799977532,5709671412661667801437751461716731398862973504,11419364576807906382776795873933607590262385242,3723869935610359491758892264027,11419359132290035647761380459939948055598901853,766338392991020381065852469828288088219996359798794847,4159609104842698049088287550048,93547390294862815903949334550216941193531298851426,421299790862844107622485778704049866710234972611786919909810154086,18823967907037105192126463755954793,51427755753122805651998869118294125612733670069414938715531882,421287737773062441243804349428068283424899411697201484374382619243,190000304965568805471453103936167311677058133065460302378908073522213651001217286469888631,51426725802375786284644085623543442176703105787373375472315001,93546274974460045495304151941913845601452860811953,93547345410229574965214945656390986772597746084799,766340220626406719643383673299885885198677069914352577,11419027013376445164248648294982628509757123522,10385792145794495298304341807737799,6277760299724861265778419124726735920109090722356032613320,8544730459006675052348351462548234592209943744328557787632395274068704909743872772284766489652189,6277760307397923267727247690281209950100320992230695513056,6277802217419812027223580890232451955377745401798053866467,585851049132151726793453673076041296920260168924898332656857066468,696978714916476435574042902420484956924906,3070237586602510439711037303788,10142403264407829938674408676043758,33131833653742744097063670568010890226871820056934611934390817579588529135,93544669293579838785524926831463612192507686759408,6277676489547825474199717483728988577192005285989432994801,93545561350613692515363622798928976666110572375026,766317930853006039331425967690868159172593331530378227,93547345410229574965214945656390788449267801336820,93545561350613692515363622798928976666110572375029,766317930853006039331020200650508349447673678885301238,276875449312742271936801783,276875449312742271936801784,51427633114568516743963527504274434985695307533877729524198399]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3041861228467259394544523984666641486263690007377367137710306996814554419647593933256527720702906278075913602343437858375585877637069386243895700325197470174256446075395594198903752280150687805473365913084461182832485919516468499187697231640170091529754968607621003286779593924036217765157518074045848535243727327757162548009039393458707340120976388358056978149594966846078907737832529932287669941549915320558256150182623566509774109277663350909782551632020059159226828183833620120674118411115517382675249469575753800677063288744394046055895934477548584511863252837149222129329871170867990943739198466749814052077990778014859154930669488179605203671533084674184982747820696821332145806634275757403766316391503586093749014999952500902753792464119044318992132454669404769776657068999567389277005456282384411532536811634815885727879620871329506185856734979437587616740150318235213170293501221156091038625198794992011353276024633673010158394022406656535078949120189091335749103693373312740909277790750681343531916854565453865621451429551742360236815336522782187971987822167408136137440937265575143699369891266110121868130727037616352117865175614851688556528188065741685281720758822257210077312691376322764402447373096530778350087663623214599408550972071157100177579623979865956960785683872778908619767693997154862394361335002697692528434005882458718628616084090347077708882446799127738435890404134063246902097557898609752729052236167609521869321048428728436699357808033902723912294640067643203993866323665591540221876883035897047470471237050593022050513627842725446305423066891225731020147049153407124424267300301551323165135739071645166220666593135874308434852690616031577623475227287763302448889851701796877123358793817061942853676209985330177101007645989620921405679167270100295119413131394031277436045794961333120559493460686631787534501606539402538698456313474009948311015306799142771725054315388210188564887027384510289389032065194366941523243111616291378374533976951649108654120320126985410851073496450228679183017822143014670048614504204221690113091903574094927103873078334299287314459148192482407305222026521856551814659470398726952303416030094060931134303096571155673178666505728889662570215975551314596702072246076668969215403326193982722643341259952547123383324463915396719738491011727327266429100149986749983411289431554021620414693109198015530635675719500007611089148994874847395407689443198165203181331805635963204510342359333369547077735050035055707827275930938995459959801578038564081665043350934459883896407418075782545758559744209583296081700149311843226688430538585031697541863591975776611434361568567358277309428144989963218305407683569538087605899973268496535615654531499184244145518536342497035174828464001744999181622632476527010807182005708118199183335420520359743788778104975681532514946803024682781301024294981587157680809199645199027611409339296773100433060061831950252357924920325049634270587088851092407938047538572350175960193637790885488779698724580205910994952651325)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [766339123786440538908620469741251921469538577721601099,766317930853006039331020200603351534592690630239202465,11419141351575206247144763900191176330780781730,299844892401541805330181285,11419359156881159267493209410407295895274433702,766331449966191473264445405797102036538623474701610151,4090296557361977900505666104488,83086567591551385888401228096664120489,11419348243254294177730549631952450865388235947,93547390332949849875474710629164429818676035103917,93544669315361233419702953210110674857504854682798,766317930853006039331020200603351239426755659214105779,766317930853006039331020200620283579743122731742538932,766317930853006039331020200603351534718793618828831925,766317930853006039331020200603354781201613412058770614,766317930853006039331020200603350058654975558175927479,766317930853006039331020200620283579779169120947547320,766317930853006039331020200603348878063354838616878265,766317930853006039331020200603351534394501457087605946,766317930853006039331020200603356256760984326732819643,470665730119667303842605830297025787431417768548968195341662235836,766317930853006039331020200620283580319653852790140093,766317930853006039331020200603356257661807609521646782,766317930853006039331020200603354781021458427821141183,628634167622503083889482871822532653498158549240594907179546586305,460792702775740067589676015201681684659037062256761612736983084226,42187652884605071991031842461380017046174383926390538425830373135169137859,510157839495376248854325090678402199551016729722033379799340985540,3855693661140314553078626961793235253234491157530303533115779754536134,3451189147836927518669245230596404476647369083506757093269325151513799,3451189147836927518669245230596409797453862077623997483172735275019464,5675490061172982739218650480167063648316797671002158760662172267392202,127326405920223120625023702260468947627251970106335570777331943126127397900586416996134095,3451189147836927518669245230596409797697528333749021049870709118610640,4179213021146122230614631142837474145929530071318258469198226361461970,1897311298850523242727275226421192969485619455780617210864960447365248264165960915,3451189147836927518669245230596409797453862069160040826156463358749910,8544730459006675052348351462548234592209943744328557787632395274068704909743872772284767563558103,510157839495376248854325090678402849093210836306593893615697243353,20447125229180773277023391446379743,11419359132290035647761380459939948055598902498,766328162524160555142486290317530511486780804827458787,766317930853006039331020200616657983776641477336378765,6277790231278349173956531933598313015299540676103671918068,766317930853006039331020200613030024861463753713266169,231611567677886350301069072672544350310781227613382509644668722695255209815547,3451274722913219934385901800589034336732933558265506910652473735032319]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 6779561331566377980264272718779872199133396614609949573746445660047770323108699916112338369405139747178841776949210275569129234058997033561381378613801073449577613858197623092514668914905240286658828776731691653982426242220221400889414717220278983130450769725113420759168335877849401516642021375954442817363262871740638122581733850766058571818930028298653829815745653862622673823571319827444404056350441241856311127209647568925501929138387193758615565336922102326901625154454499495323202858194453697474298384225010811236526720485034777246011489067517701580923253320406072195094986921657592577303157371209247729742213349285801806585056340820119699052255033633604939169778138636161325689538328131394047659279202713714651215873249506194027846482208449845601511989829149463141715073134702420556607649575734885216980438714783207895058598109082519608103536473322072991733834745143937021279336494035225775718375137526691360503258431294064399370858417149299067538659393116841887462785820666212883701860529753620806402975955324864835942355757637296127961054380911714664781472835975671023680284703304179473222778014508461023715727487848991956362906746721664667807140672939719370434766556781620947618110204344824237749957273366779804277217443225171098100349063632778411956353452234036182834132620803893734152935847974682621057735412031359551242705202114992350411245541892815554625556217986661569902291365719479443335063848828422362630396983457212356667243164330294620430756824531372472993381492877135175507858837508229131106675972688315244201161076658133247823313857047497616986036815087440123055113746362377160879629024025128688006549764522777899721585652882766663444314207075368065707392312446812099741985660043772575853921018654925710760124529775595995526710667314892214136064343680254079058250454675638607792393544181157829751596878596140047589562405128551999235097431522555007469052755388407035521130035380689371551754236397494830283761050666771885166378740924984663341316813617526230439086035676375095980135191367678601367718886013544195181131774182844351980396681179075434018764273801273314256396972489025778812004151284366251273615471220966722628590454956586038951352434922562006459107037281354688400877605836268945199947403242594915908648199741750686636907470169996042061500067614148028422732374089310091328592882374363887312222453479866720800034468645710390158057646358137321474278609802287345127411879306091635316461915697837884438064231393450685000695460575999597122639967107641988456153306569439464212950786137638393993109406348742468636313546562751376408236455352313225696266250054457922153092530127782112963212471296943843014770379657381018849421266259140731980787140022921917682515188948932767972100845653388833148310563992064090325439030426313092925786257709201075346834852326588172132612242431332039085249126445397339086192383753420952555779189601471082417062870383755904656145975865847912659211950074363072117564468446283473626018098692015060922259765225870802976336507597250131177047409839340220065591384167767913571624523340978503702515873270868688917383917536)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1393924195968804341338946325055710227083229]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 478 s15 11776 (Replay.Compact.unpack 478 11776 34789755925109093298554425386046665412773907975081694435899583415089494485370824349498969697529061989616698648627854267856213075883715989737777941027251548123132655134009108086267618577395572476896134133457922033365329955097793040935787443261060489802436144374198593140272246758357123852765349206503434390236711266372655640840706016819405178840886505222327896112818254459140354072303683167099491772137231228805814034899364898873630054884785481026159158555622854388660342236774223679883311618992406782998867368502259793423837739700589698619318133372528179124330961465594804581638788352331364342557703352636806046588840245191940803454126349154002833715237308282245882446180979467298433355439468119617811114247440405864018546583555325126067203180469210359531597103177024892704405779357461944129551164252359895177405902257572509480236937782949187728372421665831427347536271978612136366149458380011230287187991220296499615374128413721893580684913944381925886340804150017688602104573424726446838269528382781551141099481786599630603152784736015694832373183806685361745158947997709317299366295603336339629979666111733579130204880784829596287309829928037374956949531568968418581400625170974264030356923141285619069169583787472355942901629406086361583647416126144513440428190341565957376509748312580500990824586116902759022765384699592415454968804337901498158211073853310034986404254378234323113331509545805253916773877923714051224143347822938371953562556235719086862744828042249091815846267559869195890768605696047223989451037771493811714645688298329867952775826576898334043690344083632229059810909891880615645298787757868828849121935650399928008383532377250500468799762991163075298706029973256850722196423931625756215588981596788137490598304097379326767385307591678692011733303697856875279241067154150677271940088994116450605562894666282840142107009950589093792017047027399975629628812867920791629735558979429137211509524328146088462555002127851454989499083842851602096705472849548907283454034229704505458987454032639946656377605010737135446638968713987391136354307404753730469385896701249231376431455902612406826683355360557822791209007561229562894679435407243818585244917360825785486462720290482582967370898130113216714450963205446647079515720335030800715705602594287348297026383299563044830493268125428214747099648787165768963334056299229728649571203344623841366800810418030810806685719521697779158206469169783476980282793583713761685744866175386891837657032668661269781781223626330216824385321555267225483404392349893026114814366875502848991695484001541071988801386176155280564615278541293774053003431270489531825830748660664738320287480458696464426940219927445181037364627892914682859472)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430053441895022143742214459960142183910646549033320762572800 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))) 12253
  rw [show get s16 12253 = 115792089237316195430053441895022143742214459960142183910646549033320762572800 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H4 := by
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
  have bit9 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195430053441895022143742214459960142183910646549033320762572800 : Nat).testBit i → i=40 ∨ i=45 ∨ i=113 ∨ i=157 ∨ i=169 ∨ i=181 ∨ i=182 ∨ i=187 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430053441895022143742214459960142183910646549033320762572800 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430053441895022143742214459960142183910646549033320762572800 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430053441895022143742214459960142183910646549033320762572800 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=113 ∨ i.val=157 ∨ i.val=169 ∨ i.val=181 ∨ i.val=182 ∨ i.val=187 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
