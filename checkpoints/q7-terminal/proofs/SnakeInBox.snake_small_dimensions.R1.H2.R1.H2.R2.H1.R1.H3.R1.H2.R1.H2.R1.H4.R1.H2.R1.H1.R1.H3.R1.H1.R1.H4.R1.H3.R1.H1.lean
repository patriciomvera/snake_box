import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275109379) (leaf 1275125763)) (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 7147429601283))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 90719172731011)) (.fork (leaf 90719709601923) (leaf 108312969388163))) (.fork (.fork (leaf 7231862348606289805445) (leaf 1105927)) (.fork (leaf 39033266823171) (leaf 39034206347267))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 22541666164741)))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40134926082057)) (.fork (leaf 79791760533807327459983364) (leaf 110511187370117))) (.fork (.fork (leaf 6198790635083801870468) (leaf 7379454313395251101828)) (.fork (leaf 7379454317793297612932) (leaf 1138699))))) (.fork (.fork (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827)))) (.fork (.fork (.fork (leaf 1155085) (leaf 81000834017453136196747268)) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (.fork (leaf 95118293049477) (leaf 112710479093893)) (.fork (leaf 112711552966797) (leaf 25840603766799))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96217938927759) (.fork (leaf 7600770206283894702214) (leaf 7600842271574514024582))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (leaf 6493974569610265067656)))) (.fork (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (.fork (leaf 82814444134824463330082835) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (.fork (leaf 98416425328771) (leaf 116008879808643)) (.fork (leaf 1220629) (leaf 29138736029715))) (.fork (.fork (leaf 46730922074131) (leaf 46732801122323)) (.fork (leaf 29138736029701) (leaf 46732801155093)))) (.fork (.fork (.fork (leaf 46732801122309) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 99516339626131))) (.fork (.fork (leaf 117108525670547) (leaf 117110136283283)) (.fork (leaf 86321931657349) (leaf 99516339658901))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 99516339626117) (leaf 117108525670533)) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (.fork (leaf 7822230218758660702340) (leaf 1237015)) (.fork (leaf 17044108140563) (leaf 47830433718291))) (.fork (.fork (leaf 47830836387863) (leaf 47830836371475)) (.fork (leaf 84023517546408279781031942) (leaf 100615582834835))))) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118209782210711))) (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 31338296188949) (leaf 48930482233365)))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 119307280507029) (leaf 119307817394327)) (.fork (leaf 119307280507017) (leaf 119309428072601))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6789122479188201341064) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 32437673615379)))) (.fork (.fork (.fork (leaf 50031738740763) (leaf 50031738707987)) (.fork (leaf 85232590831888008332066826) (leaf 87421711769747))) (.fork (.fork (leaf 120407194837147) (leaf 120407060603027)) (.fork (leaf 8043618172539877081226) (leaf 1286173))))) (.fork (.fork (.fork (.fork (leaf 121506840682637) (leaf 121506572181645)) (.fork (leaf 6936696433977169445004) (leaf 8117414157133615939732))) (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)) (.fork (leaf 8117414157133615890572) (leaf 1302559)))) (.fork (.fork (.fork (leaf 52228882882575) (leaf 86441664369572614550798350)) (.fork (leaf 88521357582479) (leaf 122606352326807))) (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122606218043535) (leaf 7010483411371519295630))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 1318945))) (.fork (.fork (leaf 18144022437905) (leaf 53328528793625)) (.fork (leaf 53328528793617) (leaf 53328528744465)))) (.fork (.fork (.fork (leaf 88521357631641) (leaf 88521357631633)) (.fork (leaf 106113677910173) (leaf 123705863954589))) (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 123705863954577) (leaf 123708011454623))))) (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 123705863938201)) (.fork (leaf 106113677893777) (leaf 123705863938193))) (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (.fork (leaf 1335331) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 94019452690563))) (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 29139809902627) (leaf 55528088969251))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528894341157) (leaf 99517413499043)))) (.fork (.fork (.fork (leaf 125905692565667) (leaf 125906229436579)) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906))))) (.fork (.fork (.fork (.fork (leaf 8412490009117514285188) (leaf 8412526037914533249156)) (.fork (leaf 8412526040113757855876) (leaf 1368103))) (.fork (.fork (leaf 25841275035683) (leaf 56628003282983)) (.fork (leaf 88859811120685952352403462) (leaf 100617059360931)))) (.fork (.fork (.fork (leaf 127005875298467) (leaf 127005875364007)) (.fork (leaf 8486285992611741450374) (leaf 89462576903014139050622984))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678565896) (leaf 1400875))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 32438747504683) (.fork (leaf 32438613270563) (leaf 58827831877675))) (.fork (.fork (leaf 96218878664867) (leaf 129204361732267)) (.fork (leaf 129204227498147) (leaf 8633913990596238000266)))) (.fork (.fork (.fork (leaf 8633913991695749628042) (leaf 1417261)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (leaf 130304007577765))))) (.fork (.fork (.fork (.fork (leaf 130304007577741) (leaf 130303739076749)) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))) (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (leaf 1433647)))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (leaf 131403519221927))) (.fork (.fork (leaf 131403519221903) (leaf 105015105904783)) (.fork (leaf 131404458746027) (leaf 7010555477762724118670))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8781505959783715651750) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 26941189365801) (leaf 62125695688749)))) (.fork (.fork (.fork (leaf 26941189333009) (leaf 62125695688745)) (.fork (leaf 62125695688721) (leaf 26941055115281))) (.fork (.fork (leaf 62125695672361) (leaf 62125695672337)) (.fork (leaf 62125695639569) (leaf 106114751783085))))) (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (.fork (leaf 132503030849681) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 132503030833297)))) (.fork (.fork (.fork (leaf 132504104607889) (leaf 8855234388183685070992)) (.fork (leaf 63225878454323) (leaf 63225475784739))) (.fork (.fork (leaf 63225475784723) (leaf 63225878437907)) (.fork (leaf 133602945179827) (leaf 133602810945699))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133602810945683) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (.fork (leaf 1482805) (leaf 33538661720085)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (leaf 101716973625493))) (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002857885867424645268))))) (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))) (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (leaf 1515577)))) (.fork (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (leaf 66524279021593))) (.fork (.fork (leaf 106115288719541) (leaf 101717107974297)) (.fork (leaf 136901614297269) (leaf 106115288719513))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136902151184567) (.fork (leaf 136901614297241) (leaf 106115288703129))) (.fork (.fork (leaf 136902151184565) (leaf 136902151184537)) (.fork (leaf 33539064422427) (leaf 34638576050203)))) (.fork (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218))) (.fork (.fork (leaf 94905178115550791936065562) (leaf 33539064504365)) (.fork (leaf 95509714830349899919622172) (leaf 1564735))))) (.fork (.fork (.fork (.fork (leaf 34638576148511) (leaf 34638576082975)) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 140200551768223))) (.fork (.fork (leaf 1581121) (leaf 7121298999747529801888)) (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445602264933595480224) (.fork (leaf 9445602264933327044768) (leaf 9445602263833815416992))) (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 55531042086981) (leaf 55531042021381)))) (.fork (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125908377182341) (leaf 8412670172896167502018))))) (.fork (.fork (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 8412670172895966150788) (leaf 70))) (.fork (.fork (leaf 198) (leaf 4899528711)) (.fork (leaf 5839052807) (leaf 6912794631)))) (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 13490512007))) (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1646665) (.fork (leaf 40136939708425) (leaf 57730333745223))) (.fork (.fork (leaf 48933166964745) (leaf 57729259986953)) (.fork (leaf 114912455614661) (leaf 119310502125765)))) (.fork (.fork (.fork (leaf 128106595147973) (leaf 119311039013063)) (.fork (leaf 128107132035271) (leaf 114912455614601))) (.fork (.fork (leaf 128107668906183) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74))))) (.fork (.fork (.fork (.fork (leaf 202) (leaf 7181393995)) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772377291) (leaf 14698504331)))) (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 44535388921869))) (.fork (.fork (leaf 51132458688581) (leaf 42336231399437)) (.fork (leaf 59928551710733) (leaf 114912724082885))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510062301387) (.fork (leaf 130306155323595) (leaf 114912724082829))) (.fork (.fork (leaf 130305886871749) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693)))) (.fork (.fork (.fork (leaf 8707854109071898083468) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 43435743043599) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 1712209))))) (.fork (.fork (.fork (.fork (leaf 62128917192781) (leaf 53331750363153)) (.fork (leaf 62128917192721) (leaf 101553901350691461298487368))) (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 132506252353741) (leaf 123709085556881)))) (.fork (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (leaf 132506252353681))) (.fork (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)) (.fork (leaf 8855378520966094717072) (leaf 8855446076609906966672))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63227757764691) (.fork (leaf 63228026200147) (leaf 63227623530515))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 1744981)))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (.fork (leaf 121510599237781) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))))) (.fork (.fork (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 1761367))) (.fork (.fork (leaf 52232641372183) (leaf 122610110881991)) (.fork (leaf 119311441649815) (leaf 122609976631495)))) (.fork (.fork (.fork (leaf 122609976533143) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 66526426882133))) (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 53332287332377))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 66526963769369))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136904298930391)))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136904298930377))))) (.fork (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (leaf 9150593986187843240136))) (.fork (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088)) (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)))) (.fork (.fork (.fork (leaf 1794139) (leaf 122610379350219)) (.fork (leaf 121510733373595) (leaf 122610245066955))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 1810525) (leaf 139103322218715))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709890977949) (.fork (leaf 139103053766869) (leaf 121510733455517))) (.fork (.fork (leaf 139103053766813) (leaf 139103322218709)) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (leaf 121510330736797))) (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 9298167940976811344076) (leaf 1826911))))) (.fork (.fork (.fork (leaf 140202833862875) (.fork (leaf 123710025195679) (leaf 140202833862871))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612319) (leaf 140202699579551)))) (.fork (.fork (.fork (leaf 8265145767599913156766) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (leaf 53332555735073))) (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123710025212113) (.fork (leaf 123710025179297) (leaf 123710025113761))) (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)))) (.fork (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (leaf 133606166798563))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606166782115) (leaf 133606435217571))))) (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003074083391570215076)))) (.fork (.fork (.fork (leaf 9003074085041038983332) (leaf 61029942616135)) (.fork (leaf 61029808365639) (leaf 131407277777095))) (.fork (.fork (leaf 128108608413863) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 135805189808295))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 66527500755045))) (.fork (.fork (leaf 66527500754985) (leaf 66528037642341)) (.fork (leaf 62129454227497) (leaf 66527500738601)))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 66527500509225)) (.fork (leaf 132506789404901) (leaf 136904835916005))) (.fork (.fork (leaf 136905372803303) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 136904835899593))))) (.fork (.fork (.fork (.fork (leaf 136905372803273) (leaf 9150666052579048063144)) (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904))) (.fork (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)) (.fork (leaf 1925227) (leaf 109412288176133265261609002)))) (.fork (.fork (.fork (leaf 131407546245323) (leaf 130307900137643)) (.fork (leaf 138004750229707) (leaf 9224444023324234498218))) (.fork (.fork (leaf 1941613) (leaf 62129722712109)) (.fork (leaf 59930565189677) (leaf 62129722662957))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129722466349) (.fork (leaf 59930162339885) (leaf 110016824881924623630630988))) (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 132507057873069) (leaf 139104127639781)))) (.fork (.fork (.fork (leaf 130307900350637) (leaf 139104127639725)) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (leaf 132507057627309))))) (.fork (.fork (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (leaf 1957999)))) (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (.fork (leaf 140203907735727) (leaf 140203773485287)) (.fork (leaf 140203773485231) (leaf 140203773452463))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855513644349823500462) (.fork (leaf 1974385) (leaf 111225898279995991999184976))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (.fork (leaf 132507192107185) (leaf 132507192074417)) (.fork (leaf 132507057856689) (leaf 9445818464107210014928))) (.fork (.fork (leaf 9445818464107210014896) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))))) (.fork (.fork (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235)))) (.fork (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 7718199347))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291)))) (.fork (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 75566940623010503428030642))))) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 64329148571733) (leaf 64329148571701)) (.fork (leaf 64329148440629) (leaf 139104933028083)))) (.fork (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576229))) (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (leaf 134706483732661))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 134706483601589) (.fork (leaf 2023543) (leaf 66528440377447))) (.fork (.fork (leaf 66528440377431) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391)))) (.fork (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 140204310421687))) (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (leaf 113643749955258445950943320))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)))) (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315))) (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (leaf 139105067229419))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139105067229403) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)))) (.fork (.fork (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)) (.fork (leaf 140204578824415) (leaf 9445881521099734106334))) (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))))) (.fork (.fork (.fork (.fork (leaf 9408965512754617893054) (leaf 70926621089889)) (.fork (leaf 3162371) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (leaf 3252619)))) (.fork (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3449251) (leaf 3482023))) (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3178761) (leaf 3195149))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408145) (.fork (leaf 3440913) (leaf 3457297))) (.fork (.fork (leaf 3490065) (leaf 3522833)) (.fork (leaf 3358995) (leaf 3211543)))) (.fork (.fork (.fork (leaf 3326231) (leaf 3375385)) (.fork (leaf 3408153) (leaf 3424537))) (.fork (.fork (leaf 3473689) (leaf 3490073)) (.fork (leaf 3522841) (leaf 3195163))))) (.fork (.fork (.fork (.fork (leaf 3359007) (leaf 3211559)) (.fork (leaf 3309863) (leaf 3326247))) (.fork (.fork (leaf 3375401) (leaf 3408169)) (.fork (leaf 3424553) (leaf 3457321)))) (.fork (.fork (.fork (leaf 3506473) (leaf 3375405)) (.fork (leaf 3391789) (leaf 3440941))) (.fork (.fork (leaf 3457325) (leaf 3522861)) (.fork (leaf 3359023) (leaf 3408175))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3457327) (.fork (leaf 3375413) (leaf 3391797))) (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (leaf 3522869)))) (.fork (.fork (.fork (leaf 3359035) (leaf 3473723)) (.fork (leaf 3178813) (leaf 3350935))) (.fork (.fork (leaf 3547567) (leaf 3195205)) (.fork (leaf 3227973) (leaf 3342661))))) (.fork (.fork (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3293511) (leaf 3342663))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3293515) (leaf 3342667)))) (.fork (.fork (.fork (leaf 3244369) (leaf 3391829)) (.fork (leaf 3490133) (leaf 3539285))) (.fork (.fork (leaf 3318163) (leaf 3440993)) (.fork (leaf 3490145) (leaf 3514795))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3539301) (leaf 3457387)) (.fork (leaf 3195245) (leaf 3309933)))) (.fork (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3506545) (leaf 3539313)) (.fork (leaf 3252619) (leaf 3375481))))) (.fork (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))) (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3219847) (leaf 3416479)))) (.fork (.fork (.fork (leaf 3383707) (leaf 67)) (.fork (leaf 195) (leaf 1138695))) (.fork (.fork (leaf 1105931) (leaf 9663807495)) (.fork (leaf 9664782352) (leaf 10201653272))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 10604306462) (.fork (leaf 11543830572) (leaf 11677319175))) (.fork (.fork (leaf 11678048302) (leaf 12080021511)) (.fork (leaf 12080701492) (leaf 12482723847)))) (.fork (.fork (.fork (leaf 12483354682) (leaf 1105999)) (.fork (leaf 14228185172) (leaf 15033171975))) (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 15301927012) (leaf 16107044871))))) (.fork (.fork (.fork (.fork (leaf 16107233392) (leaf 16643981319)) (.fork (leaf 16644104312) (leaf 16912449543))) (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (leaf 9663807499)))) (.fork (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 10604339230))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (leaf 11678081070))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12482723851))) (.fork (.fork (leaf 12483387450) (leaf 1138767)) (.fork (leaf 14227767307) (leaf 14228217940)))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (leaf 15301959780))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (leaf 17046790270))) (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 94567664025616) (leaf 95667175669776)))) (.fork (.fork (.fork (leaf 98965710602256) (leaf 102264245534736)) (.fork (leaf 9664323600) (leaf 116557896908816))) (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 131951059927056) (leaf 136349106503696))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138548129792016) (.fork (leaf 139647641436176) (leaf 86871619387416))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (leaf 102264782405656)))) (.fork (.fork (.fork (leaf 10201194520) (leaf 116558433779736)) (.fork (leaf 123155503644696) (leaf 125354526933016))) (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096))))) (.fork (.fork (.fork (.fork (leaf 94568603549726) (leaf 95668115193886)) (.fork (leaf 98966650126366) (leaf 102265185058846))) (.fork (.fork (leaf 10603847710) (leaf 116558836432926)) (.fork (leaf 123155906297886) (leaf 125354929586206)))) (.fork (.fork (.fork (leaf 131951999451166) (leaf 136350046027806)) (.fork (leaf 138549069316126) (leaf 139648580960286))) (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 102266124582956) (leaf 116559775957036))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123156845821996) (.fork (leaf 125355869110316) (leaf 131952938975276))) (.fork (.fork (leaf 136350985551916) (leaf 138550008840236)) (.fork (leaf 139649520484396) (leaf 98967723868206)))) (.fork (.fork (.fork (leaf 102266258800686) (leaf 11677589550)) (.fork (leaf 116559910174766) (leaf 123156980039726))) (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 136351119769646) (leaf 138550143057966))))) (.fork (.fork (.fork (.fork (leaf 139649654702126) (leaf 102266661453876)) (.fork (leaf 12080242740) (leaf 116560312827956))) (.fork (.fork (leaf 123157382692916) (leaf 125356405981236)) (.fork (leaf 131953475846196) (leaf 136351522422836)))) (.fork (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 12482895930) (leaf 116560715481146))) (.fork (.fork (leaf 123157785346106) (leaf 125356808634426)) (.fork (leaf 131953878499386) (leaf 136351925076026))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138550948364346) (.fork (leaf 139650460008506) (leaf 14227767375))) (.fork (.fork (leaf 15033172047) (leaf 15301640271)) (.fork (leaf 16107044943) (leaf 16643981391)))) (.fork (.fork (.fork (leaf 16912449615) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 138552693194836))))) (.fork (.fork (.fork (.fork (leaf 139652204838996) (leaf 125359358771296)) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 8] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 5 (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [1, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [10, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 8, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 0 [8, 14, 42] (by decide))⟩,⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [9, 15, 27] (by decide)),(m.upC 11 0 [9, 15, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [15, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 0 [8, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩,⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 1 [15, 5, 45] (by decide)),(m.upC 13 1 [9, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 6] (by decide)),(m.upC 14 1 [15, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 31] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [13, 11, 31] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 7, 31] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 16 (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)),⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 22, 50] (by decide))⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [23, 5, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 6, 54] (by decide)),(m.upC 22 1 [20, 30, 6] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.sepC 25 (by decide)),(m.upC 25 0 [29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 26 (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 31, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 27 1 [26, 31, 59] (by decide)),⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 31, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)),(m.upC 27 1 [31, 11, 59] (by decide))⟩,⟨(m.upC 28 0 [29, 20, 12] (by decide)),(m.upC 28 0 [30, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩,⟨(m.lowC 29 0 [28, 31, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.sepC 31 (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.sepC 35 (by decide)),⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [43, 45, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩,⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 44 (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),(m.upC 47 0 [45, 39, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 47 1 [46, 45, 39] (by decide)),⟨(m.upC 47 1 [46, 43, 15] (by decide)),(m.upC 47 1 [46, 39, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.sepC 55 (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 53, 23] (by decide)),(m.upC 55 1 [54, 51, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 62 1 [60, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 3 0 (by decide)),(m.bitC 5 1 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 7 1 (by decide)),⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨⟨(m.bitC 7 4 (by decide)),(m.bitC 7 5 (by decide))⟩,⟨(m.bitC 8 0 (by decide)),(m.bitC 10 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 10 5 (by decide)),(m.bitC 11 0 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩,⟨⟨(m.bitC 11 3 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 12 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 18 1 (by decide))⟩,⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩⟩,⟨⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 19 4 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩,⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 22 3 (by decide)),⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 3 (by decide))⟩,⟨(m.bitC 29 0 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 33 1 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),(m.bitC 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 49 1 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩,⟨⟨(m.bitC 49 5 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.bitC 53 1 (by decide)),(m.bitC 53 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.bitC 55 4 (by decide)),(m.bitC 55 5 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩,⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 4 0 25 0 (by decide)),⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 7 0 61 0 (by decide)),⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩,⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 21 0 47 0 (by decide)),⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩,⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩,⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 28 0 61 0 (by decide)),⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,151736094461967,81369497767952,310099059052561,327691245096978,362875617185811,362876690927636,362878838411285,433251877556246,332092513292313,340888606314522,340889143185435,393665701318684,464035519238173,367281180872734,376077273894943,376077810765856,19596021793,23354118178,27649085475,57720213541,62015180838,53959954471,62015639592,57718050857,62013018154,160547220000812,230921334984749,195732665831470,230917037920303,459649822396464,477244156055603,512428528144436,459649820430389,512430675628086,512426378563639,28725579832,398961164933269543421546554,58794086459,63089053756,55033827389,63089512510,63086891071,34536232497912903700545,178141553659970,204529834561603,169343313154116,239714204815429,459650896138310,486040249208903,521224621297736,459650894303305,521223547293770,521227842523211,486039173369932,521223545458765,21745864783,25503961169,29798928467,21206896725,59867893847,64162861145,208930563919962,490440443531355,477245765029980,490439906529373,490439904563294,490441517404255,486042931925088,490440980271201,490440978436194,481642737930339,244119770468452,244119233466469,525629111111782,512434432610407,543222907768936,525628572143721,543220758188138,525630184984683,521231599505516,552019000922221,31947657326,33021399151,31410196592,31409672305,33021464691,31947067508,31946543221,31945494646,33020809335,26577834105,26576785530,66311590012,67385331837,65774129278,65773604991,65772556416,67385397377,66311000194,66310475907,66309427332,67384742021,67384217734,67383169159,60941766792,60940718217,302267762492004626020765834,266113224183947,266113223659660,266113222611085,257312835670158,257312834621583,257308539654288,556419732115601,547622564827282,547622564302995,547622563254420,556418657849493,556418657325206,556418656276631,538822176313496,538822175264921,538817880297626,266113761120411,266113760596124,560817778692253,547623101763742,547623101239455,547623100190880,560817241297057,560817240772770,560817239724195,543220758712484,543216463745189,270508584964262,270504289996967,560818852565160,556420268658857,556420268134570,560818315169963,560818314645676,379611858025047785011482798,3723878398533908715133967536304,35421856170492501987506,290175846307156131593326772,295012731564574974149791926,2416686261896018120986900336823,27451673835331179581626,309522645737434884140306619,295005647204103767823323326,3367337155829698736959615799487,30506011840789485172599468301488320,311907879299243541086212290,23909610725211147210947,2416152773,6174249158,10469216455,36780085449,38390698187,40538181837,44833149135,3490025681,4026896595,7248122069,11543089367,37853958361,38390829275,41612054749,45907022047,129756600832224,116561923903713,116561923379426,129756062912739,402469848453348,398071264547045,398071264022758,402469311058151,402469310533864,391704363136410020340699369,391706724319651455163306218,33650680691584670011627,31289353326164871090412,33650536567599693697261,33650680691583862575342,394124871286943072905269487,33945864629959086248176,191337842970865,200133935993074,186939257491699,472847183614196,481643276636405,468448598135030,226526510551287,235322603573496,222127925072121,508035851194618,516831944216827,503637265715452,508035312226557,516831405248766,2357267556681259372349974155519,2337514919485463383937099796738,696978714916347683765328088780951430402313,2476167837747515523381427867914,2525699946428766109927489310987,110874169612,37635807919851809476878,257527913381994995692802320,276870726549865660946780434,116241502483,111947714836,3733767402735228284338795843862,658865096222756303902982649870322852565272,80427868161524523740622294796955423003,114094936348,473913975381508598435877149,494455678061052546466844959,22068380863841420033864592079065376,2060145022143449308805405741345,2476177510334592010144664064290,113021456675,82956423460,3050424500902124420003460845863,301056917940763964056211753,20771653705709708026163038458679596,278084965896596592349352238,2941442254491758925938220601649,2535607094701117628934593089842,113023684915,2436495720376259463441191375156,297423793991242605182685493,309521760167592166357209398,28042366043830084112696,229723062631056051436032313,2535609505025548435034754519355,478750269027835068952154428,101211738433,37783490022612003590468,2535609512110016986025940717896,308304126367774272855937353,267199172274832460008264011,27747218134252147839309,2535609513438380717716632736078,37783417958417406103888,309521760131528172886528337,2535592580064073812629827588435,20771653705709708188292620749050199,2535609513438380711120369062232,470277161668759962972721497,67797605706495997883648211980384342365,309522645683378482124132702,309522645683378482929439071,664302963572076130396118206641637491347811,309522645683343298557350244,2416744297419774144189433155941,309522645683402684265075046,309521760131563359674536295,24015571433298488652639064568369512,233350725533615477018628458,24015492190628864552925920927945067,105505788268,309521760077484981921517934,309521760077451992008266095,170161387157184808187556202357419348340,309522645521242299274334582,111948763511,37192869928888724754809,301056475002715806500065659,309522645611327497235796350,20771653702081897369456455469699462,3050424501049752422387882791303,37783526058004213338505,81345679755,309522645737421677652578700,2535534550296548722723844034957,82956292494,2535592580064181927612213367183,114095002001,299846219936483630902153619,32616672055589132177815,308304126367774272855413144,309522645665377284733538713,3050428136091370625695795515804,2535609513438380695726400180637,308303240906033336071000478,37634654943360616010144,114094805409,2535609513438380711117683921315,309522645683349892941975972,309521760131528172617109926,3050406367162458202950262493608,309522645611314291016176041,2535609513438380717717438042538,309522645593277903078920620,33650104160455031427502,36602664210315653419441,101212262834,5397422868257550026249611619783533401472405943,29856974723800339718400574870819256,28558900509164714133691707377095097,24989077542822864908519858592584122,70456386216624323759461067773664432574,309521760131547963826409919,372358007887384040822149569,115170382274,116242420163,2436528362258832773967503987141,24989077512599129068293976579412422,479958604479581744309408200,70457359891139638563532955323616924107,115168022988,3060294170850303987673679401422,116242682319,1911609144309554032844085170641,1938453072505124126963317885607733932200402,3733752895034952956850417570259,308312981777792938081489364,2535602251470738844647758500310,2535607095586705433272448356823,2535602251470738844647759024600,22717170333583424789525594194350553,305895130246645672203162074,2416735828444972180940004954587,19797899912666431536179420566295004,2535607095586705494845100036573,295005647204108173386584542,114097164767,4209150892753042071183292895712,2047375332365407694500056957029573159162337,2436488466673677722497690833378,2535607095586705468456820969955,101209379300,2535573237251032055952574288357,2535573237251068093547833954790,3723878398533908723922275439080,3723878398533908688737902825962,295006385145928715806052844,1911606725867618993227567108589,1911609144309554043844301951470,309522350535497500080345583,2535534551182082505856403411440,2535534551182082505856134975985,2535534551182082530045391049202,309522055369566930322854387,2466271564641623431916009689588,170161711725250023999448101722733056505,2416716485631858351272060948987,2436495720376259463445486866940,115169989117,4248750463800889492696113746430,84567298559]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1171352826090100222873499756427590213336078590723672020177362700532739811645384457955400215105403273227109147985567913173180465627707635743400910644950326996865430142567828339257021073889570857981348701792388142317924657991983413021352554735925529063241458107867263914960981796282148115848428855998934697842262001365751015552647973827124451734758384590424107970136443381870670729936074261435045065228024684115442618257372967963196103529791005044037145628405739019662414773916237324265674936665448577670680309312635710525607646291938105566213143205565463026630298443424021917794325043027960143760366027203167985925049759732899697649919943520285267650652581380044949708424337212113974571243747693782568211326189493633864284275996561788317440310422536806276915638057982788567309419154438646662718601397241500023556917070845935787188149771677495514498839611956317606739502849030200245846446676196632242517804709992670538819467039869033451351573052549840232411845986751944017191001653562132110728010580082362796660866693888549822735485394081125957872027033154221366162398099215781082750005977126798474831513597455026280056643686921993370325798157799909770795808810203022793796935695722141739796407961803249309593433285055381150741925340758285107660573618790995088230354870266848383435811366844418778437411880774129925233641308337451987297768845120520627250323937429017422101810717745230990235841038261103002238428160669640296516173498924133712085179461116585817576303395658759104102199587690042618096773214507471558180745633059719562281457107276163282106948768351311815361050917779601556479552650200611622004551235918285266454625724169112937587339589890777736306034407076096128975794105720787184985944212099112349273723494048887072288215070853941459761827902002794216908253807194281919140779217500897213389541390724787624678200869343725530238038674969923678210842213679312765466023354465339608577786699667703422347683515117205125733413939870076881018630375377617028016859935513735795152493887674101302911316581781967249322571243169861589933348160891542830557215794092190247450458954810646546130542219977930570279486493932820265084001134184132442768105133256077177508181992725390362905555044513254330582859981420708651553190820100300927162573685843444505127369327772762369276050994150592300839701139847437582750237936603215189230595994387819161058591394321670145503022727434751526708567527364527236997341828065812587503887897101458839158596408341462660375778089040773892496641609266036948917222618761897584355263100283076870063246061024970900177367282368119076423045510317697885876620692966062173855505645547311650653139539393947252006817936949450146230872752444486015791387995129674540624898858709573430285863404112079089764256155856734896458565966941916371156961520427604618672874275772100380733867118441680795397366847913861527225927192002045693830190649296377428372302554952501314567889877866771296817577385496599682094559631324678789149985469991380526321950378322517887257110498540318854077423532172888305938632164818270214248419379279346845169884805937782998766282308677000336313677501523502491329275018566850139071156806336581176922953038686868752091064846661345143205416652041865687280066780393186345792137853324028656393087389113690109436924905435390903592131044347495424940924943542109259553732916470432816976194782860275202549903253222657789074743304522914055631024847247414954728526367865131926913450560124245357902750731256252598621021182620344733563366453885239449171772157806391234897880611521180000728710733372015107993632922308965053685856294026620570737679116235110122089766700916088607232058102743749605037769670511717948137565725461223244198960158938946379606456089278237879792566032294375198300624166488259199197023070921971964553404053578302704085181386807333252662606400896237635565247678906477440616602257681412817163337875289656582540553722323933063751775014542013429426394016022459317200843047632425985457468597730336191196428429823970212626827807742046662282397784321471140599647297792064288087414865789662512570867924665825043750787175716010182858908259002942421273158678492175242197601054715891192015498700095151450059345373575208343696043778803901756305872214759577893878164789309455736185182591743163093638176848855891399099672672149340312399308418281076034867386796980692387431972866)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2535602251470702804849449210368,28558900509164714133691707108659713,85080409535686973115830726668577968642,37782661267909240623622,77103986340849304360926141043612717578,2535607095586705459660727423499,28883270503974387380156560709915149,3109780340941191465814249509390,111947452943,113021063696,36749337333016075899411,305885979580639835958940181,114094019094,309522350517430315079471639,113020539416,110873252377,24015571418791378817272311907095067,24015403004543193405155310282773020,309522645737434884140306974,116241764895,30506011840787714231125196656087584,356648170878889568489378339,309522350535497500080345636,34831632655246777520678,3050424501049698372594478256680,111949287977,2466271563903663596975080739370,3733733552221550857218802979371,658865096222756303902391921652823510094380,489630011036498777707057710,32470161148251430588976,454574999821002989960434226,379620269776376397172642356,36602447773617727246902,304682955638110932312691255,275668146031837441188991545,2179007819572186580172700783162,29938104371886057809117016161915457,696978714916565614411619260651752140182084,696978714916565619247766071640161929794119,114096771656,2436495720376259463439580762697,19959772940113096557003625862894155,23909826915584906826317,33649779844097590301263,85080409535713575534448343484636205648,35420667275173707649618,36601258895891119215188,23909718829193849737814,33059484033738884518488,37192743608169986167390,32321614270791040504416,256314707179050564649095781,37191554706249824997991,32026394321216353145449,165508845783011474051887919428822176362,37486702611429177889388,295010370147117757173961325,30506011840789780536690616122511982,33060384698677232177776,276871759909884331276472947,170161387018506506468455456744780272244,170160656940913015036217478916998107768,20771713130453648402395490525581945,20771465502551239279057747935433338,170160656792329983339684835650363658875,170159358708222711126484595599915029116,170161387048231577620373173231452885629,1393962083591568819406598220041464106127998,170159358569556499699012063743539352191,170160656792329983339558712860095746688,1393964741479514243243893946148088288383622,1393962083591568830285897416775412358255239,170161387127454901332125899541952008840,3644650234838908650420291539594,32174472690159508329099,34535655966782998516364,33945143970446965805709,34535655962384952005262,29517817271173190390415,31583672463447323906704,24795162540335207420561,29517817253581004346002,309522645737445879256584851,31436639013189729227412,340930363327552033328272021,336094070185633119124132502,319167042135229309839872663,324003336069812544786797208,355439244482743809409618585,2505817944724565500779637281434,406215605402765844656951963,372364058473490014717514396,257528946796054668970463901,301051014243997462827766430,297423793973223807016080032,3723878398533908730530352501409,615297653276973453119082750339033361289893,493256788495342665231176358,4090253029095270880087980479145,4209143638755366494641562391211,115167761068,113023029933,105503953582,105504412335,105507099312,475112864947218479671546546,475123491568991181428036276,489630601404366731524510391,109799248568,20771505121468789985495425749029561,20771505121468789985495423601545914,20771505121468789985495419843449531,20771505121468789985495427896513212,20771505121468789985495417960633021,20771505121468789985495421990933182,20771505121468789985495422527804095,20771505121468789985495430043996864,20771505121468789985495417960501953,20771505121468789985495417962861250,170160169955072327561178534333081653955,170160169955072327561178569517454267076,170160170054124457288977238580576522949,170160169955082000591229128813597823686,20771703211219954993690113227035335,170160169955072327561178503546755617480,170160169955072327561232632504192406217,170160169955072327561178582711593997002,170160170014510376031845069783804416715,170160656891376066814765666509765743308,170161305928483383668219232821807157965,170161630447037042094946015977827865294,170160169955072327561178565119407690447,170160169955072327561178521138941924048,30255578934535570723537,34682797512225863111378,2535534550148812603159622914773,2535534550148524341997145625304,36602663928806581244633,2505892906980683557664488035035,170156843293237845337274970937451025121,20771465502551239279057756793803493,170158384855413806339434144583052301031,1393964741236194686495296623285808333263592,3819512132756706026,2416735833167861145145346495211,2525695107773648276458404778732,308312981777792936201655021,93546542648740630076530833824542979023908257665774,256319725251937743998358256,37192960029468036305650,11419255706391426855925035618332662243734262516,11419266603402536300665361388595065831290770166,2179039251643550627919248626423,20771713135289941976664365661623033,2179001772729533281170834887418,170161387018516181416967445886204318460,411048357058066173695496958,2535534551182082530044854178559,2535534551182082527845830923008,26566049920812311679746,2535592580064181918812093321988,101209117445,3535696995859217580199873483527,2535592580064181927611676496648,277153449070441320806481346283101098763,2535609505025620492623691944718,85080409565402373451361176314947867416,2535573237251068093547565323034,2535573237251068093545686012699,77103986340849304360926145442464535324,3723869935315049452601081598749,766335836523033392335429044211632454433627573158089504,2179022326682310212490449523490,4129908214716200112151453111075,4209121870120412875024507343652,2228539928253725423486414492453,696978715322273223973710376501422668944167,28883300214535773545715035251446568,1911592217134001696655494386475,24015403004543045831202720606360364,170159358708222711569206453368944268077,3723878398533656513547049145134,277153449228916991009379161167478526768,2535534551182082505855598105393,24015571418791378763220315990954803,2535534551182082510253644616500,170160656723005341139577417465744790325,20771574454571847336582542303073078,304682365432396758633714487,1611744784148929556321411509946121857045304,29856974723800044570495395517993785,24989077562165678022353925388538682,2535534550296548722721964987195,279289906678997778231399229,170159358708226337903943439487439147838,392916535835196397548016447,1393924860258263850124842296214806551204674,37191933081186291553092,80427868072397680304756257846635303752,277153449228916991009307096971806905164,36306615475246240863054,82955768655,33649959783549092664145,37783490024808610927443,5397330286194034046030184284904689299286594412,80426732138609165279380033112810230643,4209129124560900398920000541556,658865095573719212305854200108931993080696,309522350535433726526886777,9898816217095866442381053704082300,309522645737421678457885565,3060328028448395935792596390783,647974730604253396554873610189161915618177,11419359160206906871769469937957366055312495490,2535534551182082530049686672259,2535534550886862565077272662916,2337458098201018016701543388037,2228553227175809090344280789895,2287986436843855914930518725513,1393964077190223101554977387270836615779211,3733781917667456045622029194124,4107742508908417933,1393949454383997160679718124309262127534990,170159358708222708027251392254155101071,11419277465186832019235327577394038103825388432,22068380863841420033864592078934929,37045314008291889779603,2535592584787124932802786136981,32911838036754411623318,2337507670653596706381431477144,93546988805215359798898928208736584321759251993499,309522645467177112707240860,309522645467177110828192669,1350402617231220314772453588674158735266719,164844069486232948137899918192171684769,11419168582140414684642372505149631190573978530,24096770406033785638477357816877991,36455018197933184127913,170160169816409743501028308971230794666,2535599834652171315704401695660,34831632655242214118318,30506011840787713420336510133769135,19311062657428357257328349210710960,35126023839124121129907,230931840426270136929817525,28189921929233952084919,24989077512599129068293971209982904,2535592586705766480249178592185,309518217906306051203830716,85080409585228759254296400410623382465,276876482834883922386097092,2535609511666376301565629469640,222465965398038981539828681,20122596786517113276116318117041101,93547479514185142739070309301389096437710646088657,244588336937369965121498379047733859282,168822178809387606603971444087015478228,3733781917667420008022474757078,20771406075384281760873640559055832,37192905966481298559962,33101942368427631102561061720888283,75439313884,14118221077468883868728607644390366,2535573237251032055952574288863,696978714916545798906591495885681783772130,93546364357113917198318654529987183904555297346535,11419364606718619570752907144277287992259711978,7356864646146765486852375785961847528991180199388343571438,79734543343,736385646435851453441022134830014390995975022057886709,259947093583189105867265015,2476177510334664067738701992952,2535592586705766442870347633657,3836152894397205858900489783390719197829010426,2535573237251068093547833889787,24015403004543931401038843736167420,362693684952231313743909886,2535573241383661245194642134015]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1989675252172276679334733898198715865399592636366380772252074023489470171736101342562819022301404311560792532303984419984455321814366564368685051380899703878293989770257730089223689920322858143503424116322356196084185390179357514717556135227202282208196617855099211522215499857817252107424000930987624311789871921802505489419865387443238176730606283092534207024770478345932026218767894072979616737700597614081463916484076871553079311470098608820452398158415224896760431619977655901725143862370666848316818534612655107494069227225792630274376524653356255945029866392797392161321222022725722689374412827698338189243323558614556457731928020206884617285575422188369402825146884058034329398628735546572570683902502022117260714680892737329865869080899990716297061635816890582160397679354288214488212196666333177780315108702520617815533097803513188135214579583660826722788517873427403923452988453477943600062104212422786406002902715769436159312267382714867903662505404804863074185889950129334895989115188030588437916088944632297394176737301146766390359794355000977776004160037494471059696150881768918953706518617257615668113113615662209558355382062709318014147238551075713908890420356260765680377703363353955508198637653735038239114472123690463230923166666206974190936165758765079872923862806170272762864325924220493033190850678813740339381959709217093230763353747306457048294384018244724717279758536930994721285484587775190534779946409322479911110479921271331429419406577222993609806126085877259441315156388089710865671948368460956266153747470419871835073311807706230180578314166503008573478676022367284789216809097945663555146490591605399040071606573272236992948887455774082457287265599321912031641442453625018319452529861801484589585067477921080779334374922236948702879559250958662951849049426954655618164048128275105436874355255145148660717539329576755026027880796282241896000563597565401294533290853776239607896381624017807681536467537489684992800183078779511078036040793815439419264692723817180636245694839629110192796352050301681385047371942827736808545130328273063657148450164445352197475842147375946733222128223746462104518787945810401413551721404728183622156735738537610176605706468601545587100718766690584211729461779759224193028187408008775007690920340676204919377688516964385040759533454834408843533787836738151371097784838370848838103999294908521340705777976263275058122291488408565982164821662520480900125604844253101900087071064807819056042882646957852475018230780215766199108418888869298672306186788496352906316313925518844076812540973683413037159871625753989254421088409755900167506982559907281319942280374591098444383599157482150058366323226633359588657936490666617003478815235349228795839590102442084067649702948349889661816669214672425885522039034215694268415397057258885789628781627865536498885504093696726916925134660630756287584755262383348676016575837710488658655161105505970528418937226496814831806852190704937767634866965795071911948815807555874557520100865336375029537912577774937034323122506908415198017748198300817642484506190153592036658075422081701536478152599301840690851217499965043650722499946304388586648436872497193233172033462917681287485109500997049019287067256251844826185568408769718852123228969727013729337679672206137101413428518683204014267689528595258049450508603715440419782813209445022480412935542634926837803043691057626314277699107922369340210089888241223850927809365116034860623071307843827309194717884080528498767292417970814949789804953826157949284962324639676241618030198660873512988357148101497481102617047024196156451232224067218473387211717123904059877467687295274255805765862208927682976680006539868582121920158651299558320686685414067746168487231751328765976928672219099439460203783804270928918834366535661632896303858936043292683650962189043251777811679506899619938353888672580732500136787629173594182088063572442622762928397518318235456838062237679354955313495262250257759303875721505818458)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [309518217906306064357266432,2228539928991865430999741109251,2535573237251032055952574419978,2535573237251068093545686406155,2693894148418124077380078539790,170160413452943219799811723697097479184,2535534550886862549679277380625,4209143638755366494642367697939,36602375944750834127897,34093618750726335108123,170156843293245098892192658712499459100,309522645232919560387007520,2535573237251068093545686471713,1393962083591657923281771552833395209737252,170159358708222710683762737830885790757,3050424501049698372587767829542,24989077562165678022353925388407847,20771713119576857800725985287410732,3423140386208715822,37193104124839399691312,170159845505859027370088025757717566515,170161387127464575837915969341695661109,309521759789204022328333368,261155133526676654541411386,222466703393909317098968124,304676020545159103629890622,24340010752750362402902629859857472,2416716488878863553430177354818,2535609513438380730910772794435,2535609505025620494827547694148,67798741600669224645452894423341995079,1393964741804220994012913839141381404038217,1393964741236194686493673129608355576222794,309520579431796873013662796,85080409446566169586263853060223276111,36602664199287515419729,28485195987994196284498,631635859755516942799583184777927449515094,2337507670653596803153755771991,309522350535497504375313500,170156843293223337194421931659279406176,2535609513438380704522493203553,2387032521352044518912463148130,2416735833167915194939288622179,3050406367162404153156858975333,3050387024349290319090063021158,36306507388855183971432,3819512132757787753,11419255703732159567971056772564321312062772331,170161792894503730560059084005005268079,362686601186334227162305649,275657520292902210743571570,4413800345921786999,2228552016921805903403476587641,170161387176995477069626962895728022653,295005647204103770776638590,33797732162838648165507,357850307612056555664675973,3723878398533872664338930373767,67797524626382444011397843746247808139,170161711646023070558217021376610374797,1393965407391744840515654610125380462253198,2003751407777360199965563419979752473400465,3723878398533818623342425707666,3723878398533602450560311923859,33832128924828120125821589575046292,277153205770623905612335743204943074454,2535573237250959996159244407966,28189921856644709291167,19473341744925124201599600853816480,196735561181581219042491285537764316322,37634835091749663347878,3050424500459348492647939052720,33797822254624552359091,276871759909884328860095668,304676020346983128644850870,307093871986212386994328760,22717170333583424771511195684869306,3882326258719940343936451810495,35422018535405181605057,2297888753102746234897924625602,233349987663870110350120131,33945143977044304172228,3060255481682175350000681489605,37340624060618604418247,20771495232457503999212441372136650,170160738050725040740802844434582344907,37783417916627104863436,37783417958408547636429,37635411574486292731086,170161711606399317894527935540800918735,309522645467177113512547536,305895129976440694243202257,276876482798848542256010450,2535609513881102575493447619795,276872497851709278186280149,20771713103856247263133541017228507,3525789856442185959491767669980,2436495720228649453464509322461,2931588307957733810748174931166,3050430545678850488933465330911,1393965406093581474852616512769592576120032,3525793483957514632296224036065,2525696320241621097392370750690,11419255708385593536515913197226871176896124131,3050387024349236258299932611813,4090256657200985369275139724519,4090256657200985375872209491178,33831970449157917228006705197618412,10385792185696870026159227760055533,33832128924828120053757393903424751,170161873875573619103565351852227630320,20608176124192823071773857920718065,15091123008167146522075523541243122,10385792185695836269885367168308471,1393966070950968268045935008827025978758392,80427868161551126159978609706995717369,85080409535713575534448336886492697850,80427868112026271033429461185101337851,80427462463825733600299865420486710524,80427705813114802182217774076443366653,658865096222756300276205136945853451867391,1198451699891823006217954694402,168832077120498566089486490802651796740,2773168248785530329362929554693,170161711606399317894527935548588233994,766336932560020284134721251508420774694426520909190411,309522350283243140362933516,2535607095586705494857716995341,696978714916070380360382073191302124803343,28485195987986680091920,2535602251470612715264715298065,2535609513881102575485661975826,631639182581701491216328069953291956655379,204719610611981313057817560680578192660,2535592584787124932802786137365,20771693328249313410579969423119639,2505874764828293120124231488793,309521759915322405422929178,430393531643407235837728028,1267796893830737750308275655965,11419266603402536300665361388595072430776456479,11419255703730942464926419991070866670578767137,309521760131528175302448419,1065605694123323202886403400936096342299163153603368231,2535607095586795531661597349160,20771495216737926389180940400137513,2525695107773648283055474545962,1393964741236155062741009440553311732634924,308304569071606643158717741,2535609505025620492624228816176,2535609505025620470633995998514,2535609513438380704520614155571,2505855422014873001692840203572,11419370061871531285965435803308951792064075065,299849025319003227543573818,4169488446050004713983294313787,93546810366580681424190051941545826826004465653054,11419370053892349831969637808646176356635186502,2535573241530982873046192788807,309522645611292308568741192,309522350535486500937536842,309522350535400734466938187,2535609513880958484486842881356,18199259295180862886298241711057086235334219087,696978715322243524299593896481140519769426,309522350283243135798515027,305885979580635433348994388,11419337383465138784563463567436969298039346517,85080409416844729344488270072202433880,631635859755516942799583328910709858899289,309522645737434879845340506,307103760846097400227468636,170161711606386016020983193910428767582,170161711715346499404511476355532068191,4107678716832421219,275666374730057602871629156,32322569069099636364645,3819448340680709479,6277850112290995017656457283273169994326583951548068337004,28558900518836120726630953609336173,307100807313368986607195502,275666375792860923899843952,275668145167014355499390321,93545382950093963198274771295604929780766511928690,33832128924828120053757395245602163,290175847604243400470599028,2179039251643496560531780015477,170161711576679081855592876008216204662,308312981777786339131889015,2535609505025620477235361224056,2535609513438380717723344639353,1393962083591568830289144205861971824678267,304684285785520993186747772,3050424501049698372592063321470,2505817944576991548189960869247,93547390322082746882772384939388048634171560498568,309522350085040771729626506,1911606725720009005243801572749,2535602259293131206179828700558,276871759909884336914470290,301050276284162521898816915,20771099034817301741455583392142740,2535607095586705494845100037525,11419370059878419647169246911326380557990827420,11419370059878419647169246911326380557990827422,11419359162200748865446843747313109631081223584,279811905220486822755186775288039216546,2535573237251068093545686472099,37783489989615646315940,19960099764746243782605984515331493,309522350535453511024809382,1393964741236155051860677063988663810364839,2535534551182082512453205136808,6277820163197390957320650597695659162037876999722811889078,20771713137706170212343157909525949,11419370061872261135761039029932982155600041447,6277820163197301743450820571315293978936711877886665397742,3451292825270273038039204024833685182077857253123952630354672355743231]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 796728979603645084435763663587144555917295324861094572915073675069323205208889238165437606509846742581779133499937279691917520348513175518459419270486415082892512926474856149471027507125375891007976899358703235416851293651426078234228280884862214603271644249677059537830823086062411053642125319375663123302789789076501330427140391718688998293232207308086533060654857489261917316705451678143228406681981052220902638547112288417520762797213636789668401174543538895124251669167971534683045106419974518645296735480230154086262821915879504437674086744456629421555108327359455148277588579848253980252311321025385485612604259556862939115962844475377512356566324464425440917356657433956738091252730880444872498716852610454710197300794966180007514397390475029488340168285039224006766541543589009307108466291968203030693117619473968956233646579254377683256149699228921980870475659696464496609162373523834102919614218145978216990662328279856725139714621502498646634911595533088520588004856060643848085241736410491226417283803133445544671295974172123162542444141757894955447267477380516454009974193634896838153863455597955569628709731072876308375365927478651891270033031633156659420155408697324598739031295957842584704853013027840318777694071661910055220576045197756918670345931097120608607162415469282369948233046447218211045226259248580015851002832031879076217284739974961272317912110528883198129975896000389202680534825123187691969680403463651676521227544035309301501203590930939275448832567628280231345939255589567305858075187577219944827476118184912795132775048501467653115574990394819571355147684057123679373472767599511443953055904653092416996268885710478194191417408847995504782204925021014023813663788160551923724686628920054639653658700687593035263314263118217054801818881977795257341209158251658861482912340051385920699269572043601684837701516619192030567045065212998291825916750605529588453261816738239076428231208679633411409206828569971841328329933091955934988823267153736874017711197166690178255212639187631102551750747653003806111689016331381989678878224504915725617728305890390068967762368005983457111844650721351744295516212234111081294241109304893158576703304553538089377274780744277454696458416240932446401131635734865785846876690558003378173553839695325722258592278924264422909501251319901125505315710788971649064471263888418222543328264921422928177422675697434267942954548683697475149861645204424674182284749793957267474328930658514241747670799266422195043567479274968302545617727419813468194229473161346100287906798351969189885308697725765022261934455399934562767819933666212983764961052632621224573690972090662428111990418554706374833602918410883559565251368342002615151660112611876506746259737512524770576757092145552153699956960176815102842713257095869298296785658996163674012697358294536945194441738266667610956690926907315480179767651133432916939297637937424470451136020021169186244272756957159783869471389947735324053850539205649593992474018238044355776720751527389389529381645426795485204673948178611473841013833586095140688061631068853608435438261273161699372047062043713452972280988480829888894569153578954592117462859288649397098960228002358848452149117673096018032553748986893580635403917421070297629915389089617250253181460880158134321326631482013466938920184639325855460017079206151053510199352028846872333777927616176703399289969692632353475753127622884687771446291218526175917627193335041344475479918762949597912284719925779496766751436206053445806009903643889958417949660725319962843379763509575441683561155627113476404100774915788888001560070346622393450637420893261123652033904407742251729146266074817355498241967476945896339627101112474365112782266338618786951599693983760814397815035610582592372764446866256273251811580151538249103695520707239768006865980997)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2535534551182082527852274128444,2535609505025620492630135150141,309522350535444721643165259,309522350535468915193943628,1393966071762423160502168763482260222449243,2060180081139792081243101992591,2535534551182082523448321283734,309522350427345129734837968,11419321047916548414346292160530548149333202691,1393962082698994216234440722962855403394822,11419032458559254435516011775009614447558104863,309522350283199155333404453,170161711745018375459525245068658939687,3050406366572054293003138373418,2941467643114940828812015441707,6277850112290995066662437060161932409092325984942279300908,229721881895328937474758445,28272154980699751883638553952112075847265863727964853793660250063269664559,1393964741236155038561460030559615155246896,2179001772729515266772325406513,1393964076622196794035736677702626415875891,2693850619857224027070871639861,309521759915375181712627511,2179039251643928925887216883512,2505855422015125207673240852281,2535607095586795531653274834746,307093872184388361979369276,3050406367162404153156858844989,309522350283243135798515518,11419255703731834940475048110922881708050880324,256319723558434733344593733,17850679645947489401656219202361160,3050406367162458202950262363978,3723878398533872686337485444940,20771713134084115552327678215264077,3109815400085126236027799541582,4129948118122738600091160024911,19148912316906225125729595191334738,25070177490018751505058565048178515,75109576449610175839352382375251351380,19797969284462789789188843414656853,1393964742372098755980995220726995364878171,3723878398533530359980925163356,3525783811222792113366019250013,28883349732136901950712539292800862,6277844125980377767710725806087951356200380171928043722596,766335470523028942226964905520861662893134584060254053,2535609505025620477231066158950,30505942506474107692912768907482983,696978715322243524299593896481138640721768,11419255705060170460711337782472092790741210987,2139393737577184659423468197785,93547390251309998360877615915916910119932129122267,93547390251309998360877615915916892105533619640284,6277859095045433506276655100544873774640268732230547740642,93547390251309998685673474188510656028150740228070,1897366487754936764655166624149625001284688230007617742459448837613904110007130091,233349692191672781339006958,1339503611224640976504080513083081382500336,15543241093600097279606735716546928372160709543727040106440460885313555709831414945791]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 297772987119088903618843036676094606253651633300785185482991030365568478618547610774333029182345764561642359375859626613998390260370674248874293256451888447964467689614294496711359246781411359303066692489389428868431541153399946181131091645245990614298580858908293227544907039289752413747820834302406394665249904596063967541744493403390519346298371848887119830609404445577322549888235465031074211570749062838778726150292868168611654598093776823161542110123201353424147746193549576122925719844727943578331101692341824351009009697126540775727561856509549852764980337614676245304437104471186357860078937188377348682060020041651180752491440039804186896748899941175967812067061103942829767430844819181745425690323942090601469564810261143450531705751865620229925585921837182083512245929326885292757550517688799104525804826873472369963706789399050487811791672354378130995772281543386253288375257124665564704759097284564424059832695912022728541417902342989883157542882752524347463051970915363738861243137226530574647064649169732717444107052270008671677232755541181709000570492053708532197671110672393670621466242585019612271272287365479332793647853905969959725638134434372888788303067381248588011651299138655726471190833684641892258615413038933037263764000224395350333828753565841107782652448209894304826482657998554027206513276478088986738827869056161229117833390891428880252721188618777207810220667078259420949942463964810263852245826148432677043274711364403907379560948009680875134505080527965010095580843684144726429742691208550993904441291590914742566554436924329045195999421623994430668731632265509301483440804157138882707652183363045575962513958286174105601462934278177092904325655964731379486690583345016279896503331542971443113602205524804356739804487252863895447586840505755853689539890215594413726415226058995173504025568545104175731562340105630070937171988735128326264276769507526527771860844525109441366358590687807574177994237019513635359127528018714285821124138247281037293582230387909849095317098062263884438966545826432551852814049179777375651489880666733779665876621138819439818413005445763471840838649706417563474469767448123710326611887177434511622270974822414588086945293403698245325990571063044976373625545592682341625892256410571387916448324226951470173215120891738751252056702983161316221393357839735137881595130776256785860617076489050019622207227848895097312446830616644720044502989997705903828938313351447557039841371049076739394320097352744359934681622711780208751891862291386465468167190886091914867475717153432803203355371557938630278135941691175970600633957752269369558992823083660843240971303270026286219622789220370287568400749879430431720658311238732735942518494629966997026577276457306376718208951473394461969538583183878841877651788430365121830024182971948783939641527064306562862967691017228385188157383629913714014252202457633775706184514741430604836035070595002078980813648730406657282688134497093277045751296160370688759859457574484234992550773970583967271959790942218928612520297236346462641152851710148956815908714409234120)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1911606725719900918852208072773,1393966072005812075745988808569627237881985,2535573237251032053753551034519,2535534550886844535281304901785,2535602251470702804849180711142,11419359160206906871786397703517269028288207079,170161549307493896624794143892810176754,78947109103705966018552959365326239051032864870129572534950132,78143640081576470880781978319155657749771763373238176117299445,81357516170094451431865902503837982954825762676660367472761078,78947109103705966018552959365326239051042458185986178219809015,82160985192223946569636883550008564256077270857695158205552888,28272154980699751883638553952112075860559117300931168537255675582811871481,28272154980699751883638553952112075860560090975446482308021647045013215482,177062614943455826872344629714566977849007359116448028173547489216838902753098858504526076,3023870635173992096744131304614341929231896955192530097817244830022434806504757501,165508845783010271029999256279255357695,295006385145924310243318025,11419255687114780963694564724673861083579554058,299840317266700586930936076,24015492194255641885658020816918810,305886717522460378378934571,170161711576679081855592876013854333229,28272154980699751883638553952112075857900336790765364927854968571601033519,766340220938508259406779406501453193784045192579684705,3050387024349344368883466541410,307102579966246306665240933,2535609513881012426525422098790,309522645737393088470423911,2535592584787124941610959247720,27156904261108635736426,20642754292101958080793275603542217334887702689949363131937518607963622635198503655789,309522350427382523064326511,93546631987847664302348987764331734115927615019376,309522645611279106643564913,304684728327017047778957682,304685909207077049893525875,93547479519631654614088041470334988557776313260408,304677791504665360061700473,75109576449606548619117637523169548666,233350430349677102063458684,28558900509164714169720502517012862,29856974723800044570495393638947199,2535609513438434760912161184129,308312833789489383155112322,2693894148418015977794882181510,696978714916436816657082455755576763259282,28272950360013918171517382575743363308656421047250740889832684695770143135,2535534551182082530045391182240,615299647443525319996192575471843457669539,170161873984536521077179195011459127720,70000534793192111763006018521256534196191025141719307149874084346465496761953991189769139271907973631]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1327653019507455075943875820575477923432078950243241632148804144247429484859291820666890994813419140704703061452454431721833678051519522303351287611015018326516664895109091444031393136619103559978837164556956012743558449581429551260224997769617114026226788669197790176602423304444243624847589304628253471095071245120742607233152718331602079233900381008486933434671220251553707589222962574904494398940239627231416183697856102796724562348260989057812416939323355402265092403070547911873427168484615550584587970504765914875742119374361669742649172146965102446969053319905675689967840255526544924968205657558395628411372137871234771019737651775275445470111845702582094183435914978468971154479473176690096192731730826222611286093932071413599343855692840051644860823227321377477411406177381205260583734991774115018474775650858165478092171895960452275883277404126366863018330738529221422420628042584580911758130447117411078568560622162260566532636237918803944600150259119650013230426895630834400006809578297965207883186865957337954905986737728481108498853226667418649536188270800533475301316504168452981934042142102267723734610380643051912851293811975234741808008081595265678298170697731636365617362718805373275863649410108896632514036854659659486494947678838613477153551728117306420104202977367836842547661894300402240490401430021861586656719472512137975859829379817054506290214285694447441956440083233593615125762845681285752330813320211995286378863707723711932559706368089815466888618415247405261442558590076880778142195025994516982221650886254137881881758878807920053725206358860477908679836811739540610559534616124124226919478933007782296536161589439433767577752717163487752631104868378037267917171803639250880014047098959385163591472384504281048069500568337223549167608424903895657667314521838658870333837236179677257165544816711577740576893817914800530757192797576656473289492368792037588038538157231869971648923690796200944721597923238987822897721923919918439116983951937432297312574652609126476462014291252350294890539939259343454972021793098364114496352422854467746245525743691692541083824659916657669902916532527124393122769655209004214801460376227910823487863739669553718857044077260959416266761426597595506727051618363687313448130414111423171416077774502659596583491600117020902850930275356460636815251036623862235428032187838140403495565249602783757429275194962659814883886722750749207011001046898816403979649778826669601372998410665621993728033736371049656059307969311880384508834359326383623488526504672375632917190121925510405881108030138004093251821557867317305840918712662339249808439138240429854934977632372732368004759432867806083811152261398262316597714606207733467238985226115861184029747571377441691211673173775211924142275680462788758429838521162049055900476153399252599104676789986549719896369570550423145436848325757204870198259878087992481830378840878555182843599198178199642214857750818923897840447605232578733517796176797460178822346508209756167856736760992642614281841309843120772131455536)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [308312833789489389597858447,1881890116753464543982989548186,304682955638128525574445723,304670559425935047269849757,36601583168238294178466,1604554069186609504696944335528,304675872592813961407404718,170161873984513551486498430672793705138,170161873895381868657951050880056761020,3525793483219698919139366247102,75109576449610175839352366977792907967,36749301304219057396418,170156843293237846223061019428067941069,297422908529473087269968594,279288873571240062810692307,309521760167611957566511831,275657519067782373536701145,2337507670653596726175056698083,22554891247297502072222639352093413,11419370057219314430325212340669331171828505323,291385805829104797376518893,37783526016212301486831,20771713132870466843797249593383664,2535602251470738833652104239857,2337507665930563710560560651011,2535602251470738844647759026948,11419370053894946049732011083536468539162434315,766340219555862057097880771726238660879846779208899340,766340221161515711392085637916810376510528807639489293,766340220626297826627350682519953137966968131495959310,766340220893906769009718160218381757238748469567724303,309522350517430324744297233,305885979562621032960138002,305885979580635435764914963,170160170024417521500093276224382442260,309522645737428272843037461,28485069849815329577750,2535602256193159359715667909399,499298908349729660140624664,170161387157173929478655298567134976793,309522350535418326652197658,309521760167592156693437211,2535609513881066546688106076956,170161874024146981902586524483327040285,2535592584786602458078922709790,20771713132877993295538694637165343,2931588309728621241824291494689,11419114129650141991976900202408529517868948258,3723869934872273547237672098595,3525799527848742913905338260260,1881891329073755308344841181989,170161873905298687156231822009475996454,10385792179652536075982462998846247,3451190793542450181108221917982431133699446255855084691608917243992872,20203696703488673520364641367890729,3451190793542450181108221917982431134997599705903975210919795968219946,85080409535653122159773757137777597227,369124833395262707122086340895305411283190545476804734077645685720342080396076,71786750255154611560057517348058438445,2519867467297602304784335400823024577012582795853674872219877366174225102641765166,20771653702081897135269274846173999,170161387077944558628470817940580539185,9817854989305323991041999526206259,9817855000189346382991518945811253,1677063053379229767276344786160185313631031,20771574454571847300544949191088952,11419288375492817936718183993643763312936033084,1911606724539273262742586661703,2535592580064181927614629714760,93547479476068864290937742146958877852120551201614,170161873865671311404612868610973440861,170160656940916641813676322804522228574,3525783811222792113367361428319,766335471102957218380811139500840645127744423492262752,309522645611318701143825250,1897361962859442087789854370804283804611918782168788935902074266582016534530431847,307093724232047617803328360,2941451927078907481282826214256,30586943388243852785925835039841138,24096572315075318250262714628316020,5040556491926010640608654426259981625010461557,309522350535431527503633384,3451289533056616990307768828644968465706984280742896813130665721895913,51428098936341526716122991989527096584196296915133498463132652,309522350427358332196887534,766340587072420633857779951070883792308501679093619696,2003751407859282139348421240986701661510642,15543226267688883660879474468481343806435214769252422324534581781750456246179277872127]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 7707561797500134908925372600345043626646971889087350398572391069473904244658313152780477675923976422201556042407071049495877620990071785604841506583136461289662368966899747551782778383582462379987535351077089924950777029592475864393749664607577397402762875206755549172558071963821338793403376920628235567973259045752654693109879626949956119609409852563910571332838522906952536068699003387627108488036208570163508886892010318861490127401975764722395836261954077091641101214448412133407826787224786499345156552678203833984147933940734740869207164711120534935618901312299571224045507424782120705946572819213911091428016975831198180138687438839649566611489018755631378668923859905604526853555371052789519179790737390508091530579496418379940424211634720239095131964667719452206011131840765649768001417308126523876937657953653844577278473667456747538848865123511206766365011745063772611016488991078440309271487494575217593601856973130293469323741160366401398000131861253592697637198588914487670829766505656806816275677613951201614056087011512204660598347919928931515117802149050026922031552751532633910649633377367286522907109889695824286923750583447315519807723981095550643647654654802345073052506687526632683560316662213714211338803448090394505589855103818440376622910489697164997671254476416464430489392923083588640112309519260670322545487497554852859475895174897605275770430388997473059518168841296597336321693880351195436305260202380722572271222004785016098485331388834486764906394613227764315540997270540766680764201432133969722132169784417149996338562081364851194780073826054563143081877592531122890403119740974423459244735453398440166155524811881547605856232897997574120746672780819713657879687743738460749302004508954984024999219850173692040397103109429990610728021286770414311533917187402192999457208898883627005853361071074926587046899329540894637291615133085746871061337585806801949451035237161377999166874669631670389648004811891981447622925544561059434187231971297850781895496059803639047260370507338459309621193813976778870728692332926806526309392104269225493196931133168387085481116259382735429710847544811285699485160466839062262203946640888012372463269484240136044828650273617878363945013907482271808331705694665517223675417866036242068535898860165747071365037821025067490046147508257037332370274974839488288678215777014065807178060580843416282398147874627817927347151302150131264363752104471338808587272747132808616321457036626984389093576350069467184057751335006039152576936060209555348758210623679095120287055205868045010181958438869217890880759660372090613258378193372132865322133238695963193316003483869901078436619264330036215384952518825115519044110795341840431123520404293362863184563087962344957368839621860987877861281259189982259915027106137658501539537337716915377869605912631872636200275652414444208199355788277051044150778947558372926311697998646784509599664539627308220007830527266919533661315327813477418312035245255427098847318063911789595996334984778777881832262586492744738473652490345592369623431471820640951806747843614185829267451125961012693873272528161382610859560665046067856608841893026765643259743119505491684001950873628022506331069322239476385039994447547254983550178641745808893)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [85080409535711157093089782210996247586,51428221616810952099598914204148207654389109406082665110871076,229721881895267338248494117,51428221610815506784839874692814057510572653993671184950271022,2535602251470612728458585775153,93544713900517412335796699365504727623870279097400,766340587072442414588205957651773184648146752553032764,1393966070951057413028275737523445680315453,1393966071600094520345129191089757721730110,85080409486188720408187519901994622016,170161873905285388972216025903645269058,1285060426521840917223159052494453521685576,207957673241447123949755466,93546810437372706023703101500656783242415057083467,276871759909884330202274892,307103759260823715799407696,24339961226686310358480019850042463,309521760131525973862292577,1393962083591568791598943005453602472795237,2535534551182082530045391182950,2535609505025620494823252204647,2525695110135119783458046680169,24340010752750362510993420037790826,170161873984474864532087157241419865206,165507384894864844945265952432606911609,2535592580064181918811824888954,299849024255975570974481533,1393962082698994216233407254868781617323136,309522645683363088960822402,309522350157131355680283779,93547390316644213459002339535474474612057907666052,170161874024088945641483228468768185483,307093723763662261440519308,11419370061871530969017726159486909035826846867,2535534550886844497897369410708,170156843293223335866220325155511999637,2030458638093624928917679938711,77104392404992857814493172601720216730,309522350535479910310223003,4558181610442857629,1393964737909513038929290813036981376588964,1393965407391695327746097034486166738377895,25070088303933818263084100803042473,75109576449606548619117630926098930861,1393964741804220994012913839189759916383407,93547390327543219383728986892893306675781755870388,421300394004129966766758171191834051841626248580781382748341574837,3723878398533872699523302988982,309522350157098365767031991,309522349724715409822096569,20771713137710892668909009312324794,309522350373271147880815804,2535609513881066520299827010749,170161874024145765891703795730550791360,11419266600079060554060182415302109661272939714,3723878398533656513543022615763,3723878398533818643129607953624,766340949771435613865779838589938240633451822242372958,3451278015931227937201999017114357715731159335269251079715748025671010,1350402616338675437877422097699664854392166,55319407555130870712666525843931670554137730279922795379165757463116367416348734565575669310109219046567543250285,7356864657108652269365480748969000631875487073963955330416,12489756788864857859476385639704178480468204913,3525789855851890149130914536819,15166270835894279472218022309964522491312479604,29856974723799454148540266781777270,197400175209253154515704488907918056828,30507200271689974968737587741826429,33945143970446965906814,299844891680778949317238143,51426750325299057082954376380930884436737697264917285383904643,308304569089632041884654980,2535609513881066581883485035909,309522645737386494085799302,170161873905292647102106440720583695757,295009337021345648611597710,2535573241531235180188105874839,309521760167556972321349033,2535607095586435243683085196716,11419370059876877995880946336563605346535284142,1393956100523738388681543802483130968055217,170161873895381868657933032083500768748,9219876341950002712525980674395161955936046458482236530164,256317657433006694118104565,37783417923224175549943,2535573237251032055954453536249,2228539926482603772239761645050,22068053988432650514704654406196731,22068053988432650496690255896714748,766329988509155632093893221813545935354192946032582141,11419359164860178412688531105677602683253825022,20771693327045847737114965463932415]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 475677647704274321319659312571109540271812585081720084124581398719468802324168153123761208442916340111858188332223371659898653395577705036360225934569539434763685269523681795026521610518737408434726022402667385169989433364119904584939181086124151027362888230542187874422421900505519455624912162522128523334966144357704774069990689476083670740907085904417600194247117802826011472652762609249084404830437591611945575122109333345121484516500208873462051412133835302036550848335281361013629334944453779461870587992015265160048017319644434233729555298515084633156216890328498753208963385016433300001068392109903108961224409450319628550758065334111503567468977679518621004957734501496477139590937662355375811637303047050323581955603961513915341941724360971614329249311852982477864485312321785819837369476898506552002029757624995389423417869560393815787153611891502601853830001186866518483115262311635139150317988253114024669258129226362363429362463728459011814479711004402425529431885024159664327037065158168789410945789816494922819430279378493590295181942084771981379121593046298223943496037635574281218170833042625391218838356987934762598644382033756002268764299807798578261401881451279675190778269708134293491531175474986844243501710270549711084623197772323181705524405602825847102995117638045149295597483868357885469390579224751401095718485845492143337604835785619812004749166923226999650388612897997454880131735048127189791698999796700195419395888280014544560146615513211681728690735694722573138552584272290945347782830481295992663179815018470140210021831574990173258507023581455132230599632370748183284083183841154789556655235684742816151373970015257972203704003108306433755395438558503708245508999590905227183625536824515065010500138804020181394570332147203714208795963433428717612545296388076013619161274323178132707411843635314779425921130533475254640435951480606326863153126750361305830452646153624784860026514644322343664093489588737647567468854260236803811813742705980876876968538291730793576581103670383888666912957882728732050083287628047370158008176920518429904077898938888429717665010005030314257381454628386755744375548185501199977114476490119330592647715349042863784557731004112148754455365256666182157408309514505286991029732553561877880233906655150165837912145720257839588321323467446587638866716624973225449817900225693274425091504448759808029401171349531092979417442725019764937928363933231151369880848658595413863094305310402901078336963121577548646485962722026105621041026080965136414505826519572656530847356529095041197882020871202685416450220656349615044104052911371864160492900320459252822517615864063324556812415750306283497936410593494242578331926902969942034921551379855254909275545842616151195647879503950882916638446194084575874518315099085055403103258042390893780350680841662293156117088060525020719470065473545982824490877109595021256673974445998166556739214158557720358209595440734972944718491546332754537358229989173569958060771947067422492121458634628497539545540987127732881424440990463371289502636600920947424010297879968197009345622698260897229569239650137242912172693808590549614402503831590839996210975302801193221795556229726745550572666812327333439996877988175766953942626146175914665212022109679135739863841139760)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [309522645737428285191495172,1355848463355920025909220346250006740278790,766340952447552261608279695165755379752516345146940954,257529684737875211390459429,309522645737434871252819494,2535592580064181927608186347047,309521760077513567076326961,309522645737366701533470258,3723869934872201469844639751731,2535592580064181927607917911612,2535609512109260299920655523392,20771713137714434443760159718055551,93544713900517412335786795844894738225718417989273,34156647478486546852604745595625114,20771693325829838277675466201439904,2535534550886844497897372556962,766340221607753861865642525365586164264829187329564500,236623192436027309347223717750246612825,93547479546840284233784701888876986564194044125023,51428221535984795987231665309587253856132704618648918209896403,4199238910695999567118928191444,196746352562501594857970170831886393302,766340220626297826627350682513906884996965725866598359,6277859074216894041410114420572085726074352528771365707738,6277679483068732554074903029348698539843177653226266927095,13203435082390792841535846123604362541324804093,1248213747307252557622899825228860858890913950036271103]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 540457860997382417199495038510229743082147888577398204431243122240939352736163577954022615129146012295448990705069486901890278666853282743906216169241646963986591901114735916644884892869158705062708975373913074435210560322301959485941934659181429462507591748054938090662762852082613536539163032644328938930648429385225581254750362569109684983492839418475164054629241459531567952488605861872140035768634949917937873809894263000577521176914279001041405410701576638830400724871107419088548034748089876504548067841071084509138246599091398162476131936906845072602699631968675277354430875517263141403862826232821017409447053533743138593801987161253367925730299272582082539117629567497014314451648407060554249446651895675015774301282451848829170634016011846612140007415352921110550103682962912513923242302986961663542987837388690582165149169355563018527494526982943676088928416400378393067934845125433732049844727104938952878255609957913328096142368499643814393189233873183455083805258521942054516440173125251265772088469321709307162902752663505062324585737260221970360777870390431438349710039572286089395749910109329158619243495440279702712469307914160332722542407979112664390194184241880682774322995787669932420006855179319312775149827759476507860267903116234572076742386428842151851881334310224625641459174660284510107498718684238362008620464608237879185728228512197723257758110098337790151420011026676960341715054934383639872534947910892232173752147917576415491382847906832491563367361265822983025951096034872347317841444700667881026511935428699351775582975361307761426233686161102566284953117016708465992803164056530627007133257065447005270419564661848045098335986915234073588850912815026289590811154689197327493427077825754928441698227833753332300354606000527659160881613543645698975202392349472914579328646500715076622439388451863093402314210368727982637766468200121371117423748435923528439080717277353182506425263084360827614531045339620011250080390678527298596588981785119097271493768868348556395808580947347939596396951311536376523263856300259580229015234064097056383665574361554708661119459430827209783014935430869940692656551005648925268224176545779570653762621517765155435662413797683197311896784469642904836173246583186413772294727673262857311415540497000554207720709629795750847191354992150052232077788224273664054708012690858727472781704951520155217165212256404755656816645595795536600689597824050669992532164216818436458887325987488377584071810163126481269791510593082246109777521959265534451853987912460503283231181922988723241663574546426098411599407441542584088009246476691805869947847833503168719687317488558554876342929847069489841625902238067182828887120349287372541849380282704016824547346715950575464271515531060417045832770956867409689962305592658255671248187810121829443549966483377719674805646007518207912709581369142526141171363465843867970649994607267311885895840515492925)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2535602251470738844640778952731,93544713900517412335747170883305229525259073658908,766318296362252513679363813858288683418784735725658141,11419032458559254435516011775009614447557976104,2535609513289851920640214310954,766340220938508259406779406495406940814042786950324294,6277859074216894041410114420572085726075433542232696987720,372367009952535209028395180,11419032458559254435516011775009614457759637771,6277811196885514981813116652973066956207706319254906511628,290177175950145438522712333,6277679483068732554080219941411103843877721073996440838414,51427804697197680465462185193055939565059033289291365417787663,51427804697197680465462189180902225819182111990769349763047696,51426750325299057082997940500157541665787399742066198817579281,290168320431994189867557138,51427804697197680465462189180739926919806652000712546258821395,33650104151658129170708,275659882268902548737270037,34535655960183509000470,6277811183731241982383291452503218886807833809075104424215,6277679483068732554080219941411111100974413623923722985752,6277823172431001707001157883877379947907856501318450716953,766335834515704955705566086070478371901482565727723802,766318296273038641855171079753453532894868148667588891,766318296273038641855171149091395687779355540057268508,6277811183731241982383290722306752920637109261908258890013,6277823172429931271231628413966586233430769379966163656990,6277823172431269315943540251355078376527128281656522481951,6277811199078837873579000500189387919759217970091092386080,766340219555862057097880771720192407909844373579538721,766322681000968977579302163762000551607923513853518114,766318296273038641854440804049654031644876713586106659,766340221161515711392085637910764123540526402010128676,6277811183731241982383291452503209213040093650606884167973,766318296273038641854440804054490915514955947696234790,766340220893906769009718160212335504268746063938363687,6277787238488415952869878873134460952972216148319345615144,6277805197420535475004938003432311175420855894383028117801,28272802101705035978496579027953119595909476141038135114713748072511611178,6277823156352744211011821569823467289119756673915681022251,9637098279260982179999140547525175665409285262466988777776,9539018564645565293064206337787555877657685958647238238513,10029417137722649727738877386475654816415682477745990934834,3451284597346806418569278433374177542894632322417642261222662182576435,6277823168044891125020601312195088631801395603597348348212,37192905966481294401845,33647816052534278267191,6277787238488415952869879441071640416161837145439960604985,204719610057316475021718918139340955962,35422018535405177446715,11419370053892349831969637808411958384583418173,766318296273038642520271924814341264321433804228305214,51428221535984795987237111822354756987252773123893252857307455,421296577084775439688740274551164998244628557768135392202342048064,766318296273038641855008820476625500123097288068604225,28272788598688209843095889116702210687337154805991453439821659951972262210,6277823156352744211011821651101668179847240919725978722627,6277823168044891114130236180469996055887140967142474948932,421296576962256620748704486470421118346872794058682330600382439749,421297581445573030942356747995657836820000507013112518081005265222,51427804804953100148860982163390716453345409630821573660549447,51428221616810952099598914204148158127115688153646093403726152,51428221610815506784839874692814007979668323733968666724966729,3451278015931227937201999017114357715731159335268365491871820769829194,1355848463355920025909220346241205811978571,304684285785520993182589260,2535573237251068093547833893197,36602159508052907958607,93547390332968461582652382261020651539255164608848,3109777922941762106782305296721,168827615346981414172266210302655078742,10004897209068795506005143834041249869478881644463837716823,9612578350607127958265406995090770718472484429184835559768,9735177993876399066934074757262795453161983558959523733849,9931337423107232840803943176738035028665182166599024812378,9931337423107232840803943176738035028665254232990229504347,9637098279260982179999140547525175665410456321530977886556,3451190793542450181108221917982431136539211365618396957757064021516639,421287938664849875623562245847464738198505599514869071121471381856,421287938664849875623562245847464738198520108691550523233437786465,3451190793542450181108221917982431134997738364864947503412163299647844,9612578350607127958265406995090770718472826744541715669349,45059183764070154677989055285071461338280095883399015390337608110226153830,421287938664849875623562245847464738000413428284810549706967097703,421287938664849875623562245847464738158886677389243982588550619496,22828256795855903285577670248718682091902224625305810731883379968378650036294459367786,152215023827184312238058231641702211947,24015492190628864552934718363148652,309522350283243140362936685,309522645737382094697046382,168827615346981414172266150928487031151,2535607095586705468466754134385,2535573237251032053754893410675,51428246235520676171391651096722724361909672424019968810492281,6277775272809358733777977916685217380317461330929533624707,3109834742898240070094595465653,3451243454509270246951473366678172336014629220866704974449946219815401,93547390294860159070609961386339756561662373372400,3451289535467146638376572041023442213962162644667088054057127711646197,254551833304149518545877311556154682658531015997778705147497863634739435040683868590879711307701476410786892110056165907073638911]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 627969203145765312468382218852346485108517414420039739583580353658265705476621259853569291088751084499667350161693434513688258308002657095720739158131960580858901117183759615313974960360211011612131252740357316388662969059719273134018666024262048299900248291290667780597866461205956057423180830689087585749697425516214045480494669627088862868884169775745588958936174430069722567681045731361168535357661428972218155194953979992933667383065812759138975158182452860559304800287037456381903807449591132339257295987389759604396118794047361304800069772664392594862456162957385384126024011683300303309946771852809572989338949631813059291313398414503672335951413919107011201717016198659190895475044736563279667392679482412916452274323733226903327517476337181445744447882422113117502747254109165989554442960626155222451105427402823367400308077248777107593921351515570283421701064979174117732686827055312104000945949736325639935166764423553932641821499121253992686893308848116787914654134326473229995074159773670035207742609412811150513482886945142845194164671583870197518113156722140786579411496462159294389352089541998247497629043562468774944209988909247471391709440987092718787516497358086037644203789166966730561407722162389278864745103771966846708659225412308420806199854672889524123211505610169838308595385271394534803467781213448383092011328686134100581263567046231156360236766590564001833443490868838670989276161155680633883284143197366006346422302546796320470515474812923286313775569034121822546283640001533500547888689653132889508946720249486594888781226171989346726875739418833786563073156150495523561710970603457541163009199656582517005950982683729262083741306944624954118323516884972649602810912193844735743150766489021639684393342677435091457135084746168605624294326603547858092269377665518833224118684068208306993760915064168838886695280008856971460278913152814612425110728401190395208553513239185449249761420848894715861681394867366249098523122448243199495790402399561880330545319488925923030106167497794379309558497492684389094374978501290574889690455162292137385156392762567993418285701205938951158174430184742906766538762201455810046574646786895124125559011920100634075644310679644903619212821952210239856409652238934546625169740431075459985230767168496446841334459899586862155922627589669733990360522602256277422315975504775491114288204016909586795182310096453866397855043733382395594071834859067084165599040882416755895472844910113130420355791662258997072230861640175373914597608469846546362486438309533501678777792159495336258522406068705217407696652507120767944087850921346344465475964273242415378503762993901759435277996639533749514134229259071310564025432571591785428900198432805533609329469216939717211863273123795817050810088037789879656734011828479395998740652727712262616428676427118431390836357711673188213093971500219209014120719885983735632776196451835284188442408001940686280310505849623943367604853864285563049451009077164221069525753929087794915506472814988231001591786873031081477167427161836367633832845925048401122708209891391455457054313737947855263277389137561496632255956204353947369198569766160715128442946553868580079475292211574863308427693544509923820666921579551947908156884265375471836668550416331021615416581715741734672119228810414696533049168890509)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2535609513880724259922824274508,75109576449606548619027552336482542158,309513494891214673652785744,9817805476541227246130353054196350,5397395641680106656200964643503450792307860096,93545561356058875324634890162409129816626258289349,8950540276953063971454601079361837151149261194792724112070,20771099043283620068165825055335111,93546855038866428183427415789933399350689805574857,295012731564574978445976266,170161792894494053840299419790760420050,225978576999752747218345779479664435927,20609433981300041146112693891637976,10385792165142769621223325504938713,421300193161253666840090456901491970531007221106760899313609253742,309522350427393520863945583,1393965407391814131303504243485084487721843,170161792300233267548414590439274980213,2535602258554342601146195551095,3451190793542450181108221917982431135322019201389668534616202294731641,3925393978841785807466319765813920349960053627,2535592586705766480248910160764,170161387127454904431359052313398289282,37783454024602115384199,20771653702077174588624820403905426,1393956765868150637849125890066466710954899,51428000856626911299241508220382847342730332025459658418594708,2535592586705766436268445049750,766340952447857193160871960313625014518130984448107418,4090259078890051788814550672283,20771465502551239279057751425098652,20771465502551239279057747667002269,20771465502551239279057755720065950,170161630407418124544239578305651418015,170159845396899752174041110669450552224,34093528557769791251361,32322316867520503620514,309522645737445873887749027,37783489987423336539044,309522645737445874961621925,20771713132870466843795050570130342,454573966659204268369421223,276876482852898336198140840,309522350535453520957973417,51428270719515387618118193218579598960179388293252528431473578,11419359171504939019376037559534010273456137131,9168649468946554613820105131860908,10385792173607021534202577307345837,24096701071719736882810317157213102,28884667045413489910532176971178927,164842852383184686497463024529152025520,165507384894864844945265943631678055345,156867727846904408840717657774124082099,39881383658228796870613430416479364020,20771643775587269732796906967147446,170161387157182391663848372427726726078,20771574415885778351016849696072646,421297581175853815019120270934819301499273344051217095745204429793,3451268139488037131430591104528857160531542251731704814764866298749951]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1685694633747994069795534611489198240904194303105606896750275845391821655317838447607486512596026093970376345221951690568472809487387366083301622810201807763189733462187419385014268227740840050622715453590993915706315868111475602858950069458276505181556342633320693489096162126167569988529127354965675102799987188014906574445825564075963825478123914738959278837804264244810715211545626162451670505857641621572139488161962216785439462647700801256546691607107859209030657821856181861285815642905842495366712004873035121801351500556679017258690767957761527530154469224851791123039734033337063287887066017133587856535967505484112986235461256094458755405545960954626322089345307678172805752402452428699041170891375609799814002934530785340430277197153522342387647276815232116013101592661628133856275381286543678451598082104468980696230056424400606348588147326483790350363571649646966415764470925450263583228010252885974517155163520783420115974675714362352914066498690105380373254235998786537249891917334670525440194617087573273843237003750814383916301882140292846795560202636137795251327104401863892219764683616999672269693613797158247645902729713443293702604927491449212605000245094960349379984716306331853808607278983086291650784640676881141420450217809958778270457664650502391123645291262044326709855459348240058098727885752040849042859197009317682596742759963251445395942344223329596563869899769180049150816074395526833096640599306729714459567678354297987352060469002380690018590647007507689632451450496633461396271693957100579201845758230453405343758808001608944391939853714445232799059903232984959436584433314334011712033377153714133006641566168779038956354281217901147996387428531465475898701947040234300285740276491218994621996654251233488809584163764891887972727861115363235857787883774732215817070627027144524179150968702526666758615191213993787202450621765916429993750316041886475071735848657238037719869691328838841983976262516956165867213969522123239227851314559356684218452729567600828849948904937028410666099239918902680134361929281285845795237620388817972902241760056926695457332903903963495942301335233399127983883091173483179536883966738957164698279162090614292446700130700769734589251261328869577114289117030158499691785488021397090574241195699532707656128565848400047305522432222870367172032364038224184515568097510949630400898278295697218449722193590113372587796297779523265900207555944457115842727900371928006414240966216226899010056808368861368420124945968188075685644937990966605401107092398524942878931455482465610967076192579613006746943810198133034368208675053336899215579304409922846224022994276705666511822503881862289505444405053267963564585708859241313977235218673340406729377587706644841341904854787891404316780007028608241283694951632477462466315756146730507030691071216977219904380721335683634136598705524030898762820275951245228337170154964384222569576667106519843427242668069112955244269805080504677246912308944181454945339404105315012726812273280391672039912342792165837593020934518360128293609428256)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2638438566676614088898072089471920994654391154501302823896625325692219875094537226,588077058089870051169119714449497123005478,309521759789248006552527915,51426750325299057082954377710159068410302125031145119251997742,421297380308598282645335828189557434315582493869589503424739976246,2535609513881156548310566118463,11419364617354390717664319040144595908183401542,309521759915375184396985416,15254214270175963456093280316826699,766318296273038641855495667645054114506138696077845595,11419364617353985069472246006736116963157681247,1393956765706000319089577135110257691796587,1393956765868150637849125890095054013277294,28272154980699751883638553952112075857900336770995802475724715941853013109,766318296273038641854440853586600334743396252717982968,309518217960325056939205881,3801447146244121851,33832178438796863478068328027956476,2535609505025620475031505642752,93547390273088070411992541528747732599874067539301,9817805478960702360943495173940711,309522645683327904588473832,93547390273082088399223794743211838073531227121130,766340219020616948414320726835537463599668133251818987,6841826412721600902353515570003011714489804096276882826732,170161387176930189171688992230809019887,766340219020616948414320726835537463599668133251818992,6277739348002763893843055174760144690132229920021449844209,36602375933722696132083,766318296273038641855495598313158360021491111918085621,1524632498217169290331974388503337180472822,19311171596153290128352622249682425,309521760077517965122774523,309521760077478384851756541,6277790239317188058546010035452071655705656815291741808127]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1991499569508531535199926239913262979404599578924026257635986206829924654386091139888019786943825902149354959686940004970579159430034706488568677061282828714480995373756101595900638399881338741534163303645933059262258582766106351549454147537849984881166830039520472296159698309026509711120670798423216839797841046035131778139209612026307553639610465260203777538264270684004106079424534101960644115689425962478082081508111798316027288599743899188211436292766825652665751309289008262117794314601549873598384868515590399467182221752882379079720191573046380538760727508084197211417807303670618884797146538429179429401918656085743683599346299421092298098735585889752429579176778957426992450552800831525642087629809499722026045366275315045435120450046421875816118478500347347107333489795022196674260272913413933390356603771396786949341263281101742158860153605862964463251405867326163214034267417913033736274378433592860737456393369682921740301187515999347207895148960622516172995524891735590839958414539040292494436423996177665632345530015548345879805416049474385862612537604939973147073806880682704256536419259563943486635045772648799921969234517370381888203794260478891337000325484721991313734320449607086458417476560354506132450861424087079935629555761265364472663544816880943404481330181933888267615702575503238653884111370115295083420442453941190653393600355258903783550728325847284506724354084703005166315750747129479397495242835473918897813276337786830472290914172544378168004908087052032928008263685647804336974540945100229014157843166810935008641126392273866262610024652019698989928544937330806941417814522673975167038327621813944109397341176440028107421256827915128595909704213054177578414754584874241124077984531194392166845290694016554370730597114341010688780179357092736089264293809661381976888376952394253059654347876130627465865220108532645841742646232417048700857531084052651813934668465851501991290664431952919096814272251576566652620441412860186593588577648262004838298222278440519697866873252975203422205247684402288689727234308242833840976395266474975074065043637825093461667924283449189069213174045627489636972895001347586883444472850140983636051550558877056494487750963263860581535037455805023888360003848571208620795934516004624774594123366265103585026047416969352406317231241299927865744095224200011463226293566285646074462785207908394431997425813154978926315628341539601583851507828864042747672323414876146977323378548667797366206047417247191304377198048583708937295447911629791406298791926225537572711256908522491326617928559267683691755376938179026779026262320576883494242541156095361153870801969072884499612260207762493494498391876777923176926984887734729110205640410982785870420574900041567043536429185050379509986502508757266221360357747038696194488725014223056368478648298626772732554446186870015822136925904412631060228601486905855952416079915731548272863023276936864599990370599525653265192034488569433652247171727996999406479563787679731588)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [766331816322898932927979740655770465784368740781303296,309520579377813059704202754,2931578636551375060898769282563,766338759927525437819862335500083274123503965855589895,93547122446337720795678373385935809418802645739017,170161792894450531772833401016614528522,168827615346981410629932838005085316619,1393965402523510927756612324878543786485262,6277859091757099336641625066463631388187474116187606263315,309521760077504773130823188,766333278002964003490625869534550584223450921927222805,588077058089850242918679794960739932808727,28272154980699751883638553952112075860560091084390042649167328860441978392,6277679483068732554080219941411103845796182457662234207772,6277859092853404008713015595246635206368823600179643196960,6277859095045790350871593628275929586597845349763034555940,51428123608940468795215172197346886793677526134472681192728105,766340219020616948414320736739057777882710345329714730,309522350283216752083871275,6277859074216894041410115475366370992396548677828693239363,6277823172430511090606790210168266162105858237365319149125,6277859095410005925428088008003249296887908962874130998856,6277859092853091683945360881087329982619138426044440421964,766340221295581522764296935967733654513108692698965582,766340220849457728436269772828711009185763296751691347,6277847119135507894145259413952287828994821032263000827476,6277859090295240887387545658289681983978828722747578033749,6277802214497031874352623816306541134236868933982147094102,766318296273038641854440823876040277229894381813376603,766318296273038641854440823876040277229894381813376607,421299188604440334621693947875944209896287799007350753738047661665,309522645737401885903988469,9817805417297810922429209673672451,1393964742047491036789079127593688678475685,51428221658716955171175075020719047298634586747905485065988007,766340220135681432259676973400121082998701772735031209,766340221295320182583269376759978433176416571046012842,3109815400085126236027799709614,766340220626433942897351336367107584478122956817737648,766340219912673980274370741984763900272218157675227057,766340219020616948414320607979994770317637870678714290,6277847115115664762194405538216609980626324261732703578036,6277760300090236669667290542736378028271151862063431985077,276875449727126210991499191,51426750325299057082954377710159098125699804212521716283647929,4209129131350365186308995196859,6277736354847410640153878693564052205221758059424376334268,766331450010792962996892664091234374959292021120214973,2773112635984218767575747274687,6277847116212326213521865332559785877816073806059087898561,766338759124774833922950192620613212220227667719661507,6277847115115664653300724891237833856997298092222486718404,421299188653489171395685334090821160225164711680737654004948182981,40195220295352101904415336723050225075336245716936,138255939232536870584416698647663912906,20771406092311309270814708232824780,9168649468946111891971136759834573,1372178029283503742182183670969576860198864,2535592584787124932811644512209,6277823172431001843117427884531233148607337658549401855955,51428123614926049642960916958818943747973775345998910201309143,766333278315266993073857088778112677933749423964465113,766338759124769389405079457605197798226508759428278236,766338759124834723619528277790182766151135658924877791,766338759124660495724432478829074169200339249211418594,51428123617916646476292245195224368115012757370444504888551395,20771653700868248768902431304591333,6277679483068732554071579310322155531003751892536461141990,766340221518327634568575608175335615902900186105817063,2535534550886844533081744648168,297423793991242603572078569,6277847115116021595895653511126936213774661511149964797930,421300393955045198608433513049608164304574539462472192623423825900,421292157171476153965279033193587113326092130967877700643921897453,6277790243337075895436423748677793283726109635515675617262,80427868112026271033429461186443519983,6277739348002763893843055174760144690722579773575683942385,51427878388695267271782869619591790102847573079637990860695538,22068024277871707647563658317735924,80425190358527951183482864509378930679,1043085770617659735635192479403979016999461983454476861894274086783350441712834262738108295167]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 6018661705226726805763438579731142006864922691128657189494455475068944926092049697158094189892759228118813582636946850630526292315275851069339604679846872966683752639265881472759842050798900344734579925864050174492577517850770490393458551492948432842982578493093389622398170061377853215478067629494293184883171181393388457154078061505545300264207099815517572522512817956655539400186986534287805811061905784253278383310784949511131392817970208319087813540034438909505007478464315402228161568350798926892052270640191847530822955836846967567364418937138444724510275911376543561765973302233595558525352883247066056651794188849426615142464080183144137538663707341180033466639202080042696822477449880974482376585807147708391017447970404313765656680555299978879380338092194729263692066768191669203483607775640873627785807143848125910754356589975722699828690314528041762289015281752731463688488711721127094537857985739548028580550382548040022175433639276783943573378901745678045688100812693979575144123404258115844106865146582320852879260657288185152390076328820532811976830951569691624063982994959268220925045075370301103522972545960908067796780690500239370332465934758217517824621592083127269995871651018356488344660910243001312594990874035684529888948126871859420555955342731011675644706892204270531196391962061130284473856051181529483607785369493697670572990833035727818465447541974249798425964994903800059513749763539792476168781150510907723495835178406223269269622090789957740904618151617660571033399567308943575335058451909270276407779862190976483250950983804320597758388477583729758735677614823684966991015915079571451250609455726127793603327303234201175508405776013256680187598577769447687243210269394652474729652035718162771124297361845819064460699123160813106813532532250551894469715500603512723835849477057332338414172708912632160106759164667062117650244172172285080347470531334813026134455651685840440500094070554151759186129695094325336729648126709809354954279758666459399780704986116516940341705654687824131944019430939554493834090843197335845163341947151157289367481067077169433533274258045730932815111101467133933254634400251639180606168426314852886508380511498151460585130636652743451420159369936381363360019213948965607936320202415166322366447002328504595685981589887623448329048659824608936151080740268515952664026346017957146649629948893058556127694764072702494386481771570040812706305517619527071699688996127927378761027501596393579920210618292025594630707450290741764623403373834825570760131109885406765718376828412900998126192778964424625926011320198909653721211788263142759799724766733454255888226994380258081375152313045100680910825709055536147891833929200077448812159395338575841359134685009073527893940404551683575480492818936668539814180365087528482342045422047605875043578207390008140049368174968334908271564181340286670338132254221092907446643315548891977664981928754496032115939249332749894094399063486378404733962030471175241462111026141010727787925437629169703222440872231586481025913694017516703959140050606429453509218708566912081682969965562661746410153872194087192284658356924155761408118388)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1350399949119633007070807802238405031274560,170161711487513548366226576435086043202,2208751026087516304783259871299,93546810197789993039530816162632398124878109386851,93544713900517412335856120487094827611923347187813,276876482798848541182437478,1393965402523510927756612324878546204534890,11330019994679103449774833255186189682777663596,309522350517445710927603821,20203577809255040789880484108445813,22068380863841272622072378266527865,6277739348002763893843055174740337647142120301798530263163,6277787238488415952870544704235391999667006630196801742975,1393966071437904593545558020900795052927254,6277859092853403943378801146426450221400898973280146598175,766333278136817475342646223522503619802811265585555744,93544713900517412335747168464715720533051536320801,766340221607590508382508464378863392562586147001510179,304674986644530335118043472,6277847101595481026653409550780211707871329166088815815029,51426750325299057082997939170036931673288928596043262037633400,275658404511497911595379065,766338757518979617511402533054225061599690674364787080,93547211872543747618306571560782642487488616376790,2416744297419774144188091247063,6277865078066333858720605006975511636272953033749624564187,3451261559479363194198622152778462296792894425870301565818583062456796,421299992220591018794172622985737398894438011882061643858805303773,3451291181573521016624525885231382704056423020053989803759132332042734,421299789955531916353617326803770016534021308477608284752402754038,84571392435210424791183476047393127350571684677290216494770682,3060848114398375702977295079923681596384424137272044189418143490176945713358416383]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1291681118603979387269984610833266547468317602403798681881431665860771218943628451865865138293335878552304954722915571368794876050996808109100488109680155480814011040869245729564778502723132672764649269373194032463700670889040562359371654801279825178006412459760118940121991314288850779739077653716442636979444050998924559487871742454122985238368470255825660252969840353509954270773902070713576469857166258199849841411604953712405109089100916957655380139667126970222187932645217665412432798168746870130468577406441845503156576149633241164202580679198425532078317213826126981414724116343045861724867608386086582737268634431894158462596401304146442137497659610903010110467269944329890124584074094316449638383405366751887587962766769833844617992936554871527512327383830551777831837607109148585135681964272811510172122810090841282825287927646949050928943020047225414490084647824099140550290145361669351880872717497200084209324152498184360000708460045720719575811981077495089862764699923969344997212359779479443368959137087062870964812917774634787606366822863370219187943311997426552973738900367939801577907598767216244046983783809918272884509525195899948057556855846409717387217754562978143147498058658321934950065225658238302187996414516849979574249643214915601883807273149641618067246137940632332679033074400237654771142936151138089417962445348030825434258016384265145649524624777441743518551980747405503204738832254707111839173338563119006149734509601613532019374539902197734539309420412711763757497582684006725491660243608656761147192240160704596811671756446342943251247205419171625801651741195356081162302156324944952237261811966205779331390011864333161083666425130247985841527288652317551156670033117790594082888906599487688202000832281164374632881807084049564695297354666102069812828027063187626546732660210756526927668816386088993939063638589724675039960434415563993767188890541708001604857348522494968693669750636553793705484698033445302935550726573744226867538485935233997178388820988427367038207171604838284617049593238886184143804071012159806152177524589976759422033635466054152156792945142121150923721140092897407545841565245093893041550068684333455184584973361815332282067511716602654866773666027455700306933000979065875127317868334124760167015565691814418431788422654420295754947995342684698362405609096906121231734943299781361490364888877461806302796729894927469891866298192059904124088756883025073983344322499604194427909694767223940443065394532761874735966297204694343318435227475173224112099576889473659762153897757122179134088347426919735194858434001556488588914478595955010818455087356079609350681769864605420453801736628789405618559056587240562879403619853098371387924774899916160676632718706213210927339107752593132392070662660682132326248745334238575206711777055819859344042740507588471133364586313858425395774172691492109207066212901941505044757920388666804085104541369535744080146585185700303019948726190002012754635114548498054522714110936006844386922083705508090409943321)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [51428197183674668881482505429203471441554653458450244972096058,6277679483068732554071579716019876087859683718202981132954,51428270734492856620503629339869693356734529859606886288239260,766318296273038641854440804064161141480252263682583198,421289344858250219958417489020314051596190749612124491958652807855,766340952269342305986613449040522227456475236228442800,2290135962250766973063970566565788498671836585210008916178603586785717000423910074,93547211611203566590747363805561305795385217034939,766325604004243639385138571137712974869612991654177468,51426750325299057083025161759796373797984381982790731712211645,6277850107904572034663727347714314206552918809877586848449,6277775271713767750888484288196193957254800156795321232066,214005550966275606895307460,281713662087026933195385541,51427853865776745194062593184773778786107209456165807866555078,51427853865767976184238607767264556677110911758047872271297223,51427804813938047062780383594235101717605245461374563003968200,6277811196884979736704433092809326754733155290235926784713,766318296273038641855171079753450728953713759517715146,766318296273038641855171149091395687779355558310881995,6277865077335092396436867049025550034539925077471815576268,6277865077336965686257462446508444434152009366400614574797,6277865077336787280295874201523312148405828179508566731470,6277799224995923221491391657399553475252437929054021397199,766340219020616948414320607979990933358815354599811792,6277859090294170315501746187725035068802260444182593448657,6277727379766435648569169426662778391630347864649772608211,6277817186118689518744591891598916211648361566444667054804,766318296273038641855171079753453532894868166921202390,766340951644725434461177262054751862410255910158248663,28272761658493624010989721023086509259047482256595673593095349536889809624,6277679483799572592061348363156825962619369206746587638489,51427853853795354771223851061339960623978806977984273686244058,6277775265867092151984997871478865210605481158965321837275,421299991901754106715436074633852102742408774670399903532391017180,51427853772974679379215909394948068365569723039965822848379613,51428270575842103695675129453622133203739702100054130604419806,36602447773617727253215,51428270755448963222782113558262848587367665365525445962148577,307100217071630415029644002,6277865082450348127095027262738446949046915646267579476707,304682365432396758633720548,51428270704549610851849747336173866273164649829697806243506917,421296375212193853040872979654633261464408404208974385817568193254,2003751406560415623746463194551715368315623,304685908918637765190003432,6277859095045121072596710141797804489607267379416661273323,170161873746790376841684127880861756140,127329684551971174994129245198490741467180619580766660967706669846172878788639465242143469,766340219555862057097880771720192407909844391833152238,421296978770282566819806026826967513992022180724715558396287560432,6277679483799572592061349417990691459979321231395991628529,421294165672377009887652897262693295777027468334071903754686606067,93547390240416974854241071900045949920959471725300,6277811192865850234044450067749193464763376986182112291573,93547390191412326252667404789997990120392513596150,421296174957993408792122166330356965908697168598367927335816309495,6277859095045790285534720642245379283530482169716831333112,1350320859810445371730978565419955370371833,766340221295320182583269376759978433176416589299624698,164844069446611613178221938290722384635,6277811196886094801188278449174746884882795176672315615996,766340221295320182583269376759978433176416589299624701,6277859092852154992754002784551748097548118102364571085566,6277865064546953069791466514673972225740090828425482513151,51428270707555919942857757654457578204940717524328393588648705,51428221706609633031115830391087126218336456583818384977996646,3451292827882920628627294489483902689056593822137692845544635960175481,6277799224264503380469984279603464987346116968380875713405,12489789425395050915569909139080707196960156545,766340949771435613865779709824829718022187521232120774,3451289536270836372797796252889300822792921212841871883642062354295752,3451292822056396949521223429131933722921924508322578718253066893962236,93544713900517412335866024007409002563314109426685,1267796896192209237516976696318,421287938664849875624097556316949903603115327797960458195365571583]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 209857363800039104847118703426247630702178436717644134364103005842658523342058631124334388304397039712247512939422778487085467254414262956458105541706633858316619519719645587828092621099595434734023373486979024524143514400793719705291937031432107377431278364550052224199286585459505705899677425136147939484958936140826413530875628219624393286983487052340365388381494074661934082105601765575183636613436419540550685432932293391677405974393130396947585781044793726738807755019511109572660499119008104646000010842161006015100398260066960058932576667047104080413968744704218751601474430362396847637939755629380687662925611066401289187049784303951442393011215256361610798893680904983517434337178216939603931127752548790579066980317133097253296548911932279392697686205265035381088112659912404518878641774446893595621696855877396115281919583419907197859488369563532278072458285176338346473119925899339223340671208712948288596911014153634942852233577977873310192170995219009790413867586223726485313557029076802839678615111268993975527874191100904497814840714070707031948761694308131763030656825664012186788043159210572487958997409616765600761951845481055677965006443535150580151156216451507953982758536173642217572933264433305539610383274619328423038070592375378428904424703604072991274184908525890657159023905815599173794921028288377699145877188001430342067705713722654996502127721839745275514878210616060028968863306947484488839127212352629851326834415042745156756789868622143256742970799365383908869634726433800260779218117855868560258352222601246345520564455559780914137848834445963766541263627416097030539437591898585576782666434984912568688465653980685674214630462769061829919979195233449492586680114876688564302079001355287759112831974916244562538874674134627196103523372761838527955741960353758293889480976439718927815340219757596105417636591865298097743358193525342331147786776229239069044326243325793041027771023548544595480453652845915618452630384820469194944736640303449224179092005957589934323841370368815406619522312584992208631246714502682555858503372205320057983265402963690448657366285794475168232346780867522043890372897360540791020604363815807527857527941075894997893383572828395142588646287257732382861125058668486212738582432311001180038100922554664305747444441018182600438242992600534550839515491931463512514450699303272712073786406637685216630521496439088698820884107345588993558182236860456263160797058165047141635055447859906453435516366113925752460175347365768636277075992842241739460930415480396434776133411726305172273029245225125037170661080417448125853718215153151638393071737236303763048852981711717392007661704852964107307126999706643049302564125008184282069070223013242714866659155538962316648342425137518105488452175787748567738116179703159604084868173960369864465800631934701532995526560977629716990184131162604887391411875019173642855601737874736587748680816725680363368750941070145068799994326295239825540830778934560721725087083980359643565827182279517569498701030409315814361895402898690799253235809827201730344804627564476983645185691815985470133096706746371703068479954992182607591048155878236186741008)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [766340219020616948414320736739057777882710348550941864,51427363371408446941527545547012585544410900111641620839181481,28272842538332621175740152170740305890317339315782237037457047555088362668,51428049896484949847717511633587037764928194426882465119644845,766331084635383630271081963708853301113837495751322798,170161387176995477659796679057640828081,93547211611203566590747379523220832714805990436044,51428123608936084290303179488592275739179377285413713395100879,18580935525779334989997342729710800,51428270755451888277915896407096052913996225646792332828519637,421298584923653189926381201041956477877453716976816763042910219478,615294993847426229566349531829363456650458,766340219912673980274370741984763900272218175928839501,11419364577472601549924167378264652377805336038,3535703048900895745453005221352,658861772179181470076486920933468886216170,3451264850488208057525098645534547598503650851044859569139975397354987,421287938664849875623562245847464738257949695419421552634173369836,430395450176852902573911535,51428270755444944405517110273491651449441133195356661253189105,421296978868422148927015917881155640082916866720339756105482939890,766331084635383630271081834949786456589962315826507252,766339853645207615688591057058782754288078034950204918,93544713900517412335866024007409002563314109427191,11419032458559254435516012070715970401032515064,766340220938731487962711820595254264194702550563597817,766340221295516188549848115782748686588481793202367994,22067727163798470253404377688845820,766338392143570284785672853373950038005058376064511485,766331084635383630271081834949786456589916115936685566,766329623133746299368163631264953740306887663911120383]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 90433695003638711481409032508237230328338528586824738123820486891731533663879829294925960658647269815400248871859381309614326430102407014957073099064655381041503285879321981410422603457988668628646534685859428775650154442675984932680407688042482731798193758026360272312844583537590248582849010226696609072755854593265097548015570711638971084389911531438156367453127456119519983814634658426494081194355199605291599470882475213152144772793152522273034785184706936523432555710596837172794081909511080137267224067407817472404751395706482364939900645331653497903098596680339675055563566693799308981839037273067348020952586520647306650456007120234254945621782980456765394431411565005914489194752935433592316202878351285080513069390382447175151224119344878991039345817157376517159239282726538887542636760893393357117868782917849818100203120795590091838525731389597153999204427320910879619456323300362624183170701651178025978668032793074039082221396605378419863506981187810048094627502988638034039202176503984958007446773674133608383617176185674462403635367213829206585594186072838313850152369784311696402391668021497310916856988064135611807506521327078087427443297395241314353985168438915166543560071310499073910904960411405797043909559762203748821494127631061166945167409810249600176791535985742382192787975216042479669634179312601968536056028280527522122468068048341068577677744157551661583592195264656951429566877899117899452592458476189046955947658436874017782474029203273023760837089832830203752952830742227022233116447967156237958837975154409559134820924912085128006906851489430759286261492110319053032883886037526036486225494437197166986483134551795862668570804933922062867165250456256842857569366988422187858108763993864285518689919161804925330147209013179126932471854201452047382879468056345495927633485497505742821251679562449842168543917039720399394844130926339419464292964473872889652540468057900431461559774771465234712263791080196247662502936532432801665955270846532543594514207544374353609912666978026118646231864910229753207927992777917752105255942117032723548542844879244844153085255100178088858005962157208193911465924570071007673829004210881982171735466724634373310089618192498697555897710504717371094376949063543785595145444842563273591818300568472449312397139295805401926513979106751856336083255294846102381962787031620867971379386929878158769421952141643342121749486799996033182416515999600517796199733173856256241040090768798948160710958166579841617352387951210332054843614564390775757691590456631766969993837041973826763857685809861981501387793203789295419845067771243885618244862111011011983705834554917334500447943706419993461187370101574775776036032105298581948850610443791727511313956429505528961306946363785817234247517761601294238351239073270175013866954010407306406467380860939545669319231617685874690614893801281775270881766593743315812684223389839075379273499980005621852873796165048064087464895602404675627479052774118025031676407671787467778093674703764)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [93544713900517412335806602885523610559310986522114,93544713900517412335747168463535435161529113423366,15543174383785543822525542626768889339255446726167805293899596027676310304873904385548,51427510458053834214801379060306195944986599068690183865282061,93545516754568478263388607090973106941868805238286,51427755732176929784194600382123653063815517677467899304128016,231612120114239081358397247468297932359074553606986512744029502311357941591569,2228539926482603798629382893080,6277775265867092151984997871548203155564306800745861393945,766338757518979617511402473633103175901437479206825565,11419032458559254435516011775009614447558733568,93547390213171121414471518861560899047481167621892,513809708398765021358108422,51428123456270911410382712834244340979769008486648300122189576,1198462575353682624078058565385,28272896446706419313065395923739161883276101717923761919920820830025854730,3451261558474806246160160944131754861638788638868950946234956067942155,93547301042857434516389045211171770767484892000012,11419326465847506404816259480308620019765653262,93547300955745148584628798564547871264952229867279,93547390332950514570641858000668760863463578054416,93547211905210854842716664053266604800938364677905,93544713916852295419485489438391390972725689626388,766335105638383005851824656369022078677680306913586965,11419032460553258718198911251743991911750610710,766335105638176110849504447323885101887408932153241369,766329989847369128712427167890265365218923935509557018,766335103764886290254106964421021385193888357629079324,766335105638176110849504447315420997278177286428077853,6277850114117247463766827741715316389532576990565093388063,6277850114117961087613180721655845532517301738133284761376,34092880057020468801313,2268180606174235228270086074146,51428221658705992436898901515538717688977691277514537514086181,766318296273038641854440804031518815050033927074131751,766318296273038641854440804031518814653659979354517289,766318296273038641854440804031518814761763960449904426,766318296273038641854440804031518815662483890219298603,766318296273038641854440804031518814653642386631667501,421287938664849875623562245847464738347071699904589472382454116142,460792702800262990860474325491771943243068898960070151143414083375,447628666341693342523234572031313139203237241231132055717349306160,516739857749183996293743277698721860412448068911492645026563698481,421287938664849875623562245847464738198488672044637272290942398258,231605493601892367430767033975702125460598631132491906873531157474248616095540,3451190793542450181108221917982431136539052910502294302730901248323381,1897312203586702273992843542328951811862339828825293888121967645286116863441940278,447628666341693342523234572031313139203237241231132055719496953655,516739857749183996293743277698721860412485546054856774269374082872,447628666341693342523234572031313139203157443862625876414396903225,6277811196886094801188278449174746884882795176654062006087,3451278013520428489097328016288872560829618191336893492628901487488845,2535604677586573466521560887121,231611347037733843208664618169121002165079877431230702789674427710856590831466,30923274824415268217888814484919056458115397907340777756065691554271211371,6277838133822817048551690312820972191671958225803019595628,1198462580961276605716740124526,766339124901483242023713246306389381301603155003617136,421298586002655777471425847150967587724168174466709722159450992497,51428148086959102009573591876053393846416084011596109327937396,766340219020616948414320677317935892184457153392979832,679644808923983394467085226771899560405780023529697691676659101561,6277700436983171595884426750857048251325533802813373853562,6277766286401032390917468428108590946721434034714570960763,6277850108635322864219544019819460971509047662893858074492,3451284595538608734064188927711244957913865063794387965825197710552959,6277859094680191852395850120508675104391086781303534956421,11062411064259869034068494072277448187427041161,766329623936600351763481557494025374412206139386408842,93547211720097247237726139929190818358056457645968,28272896474682809051622171544231662485608191278919284571751024452879822738,766318296273038642520271855476396305495792023688753072,11419032458559254435516011775009614450511884266,6277847114750601454402107980695684590413840495123555987439,51427755753132305635654419149057637120138606178229698828742642,38482852321236870574743678006188476334367726376083045779430216129604006289484192189569219513278808682608904646654,679644808923983394467085226771899560405771564443485604191679393791]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2382959201623753806281530681085257925164379137277481286941210124150985820435673269455508173275122992675290254386776443664347006673420611895069472215159730598677840994598591232870465866489959079445766594597668326472822117927474944401847269777512906776221294814944767552503400666525070153964843443849037111974781238161283792033073650869170099736346887435816492258177308401501325623657680625605901752572869808469526795001432923094977576719484419262307993456625421076094225349384264475395567321496591304450672874020459886179132310005354903062554365051375082816360948463702537901898309331059626267724321599285621954686751448986371401937708047518933795464529229594117609638973599032482471555574006985885012066482662487462594259555292410425470319842050135292216936581963990497482456378751850673784548812390829572013648663863260734226911491624479248657976375306680924218031677213279060518573243751301913397492534755667742043760988557942534554206411375002146403578133011487862818166371249751969541505779613962349053709388716919177362550957348436968074315792799410254110057616997958435769607892735924083415082498099710074490007861608055627635216893647691388359306740133479489522187232543201372790114520985384183284540290225027893864632004954222793587690381744170205515028161114499415769794291512853724717289856999690272752505814438896620343161179291519866915628192548229099958056426547916943833280848366474550613157465490097895538361787597599760506549807332935843553705999671458535221850937225350262719412986555336847862017352622381709620513020450791238042067878992888836291782239455605165304062702934777386185435986460487049854253843768592427381565329428095262931322957282568509769806929270417102160666850979553749933713764604250207794398265506784681217433677581177406166816259018436717072838531073843211919373563448782855670010214277846956412504097493866647275664924621547148710415265318520586231857363730607626174597357973605840801478562558916541486852137602012130254831673829460350288561545003863671096729437307606333598771046570249349727986679582469669795204265171198515136593994917429475860194801399401965633911458698201008570438584427251878822880971480575791992187590117726629448942703600474833433929136596689998722183538315087796208930244480892990888183131420536384706198186780821342151733940845935247887376807782930092003922938760545088602819289768736621206493029666349178636361187060902583069772453696798117716041980390188730271850847932528690590588513061354237427741794106187595571434155913738344503115623850348153077181130525855534623087235254170902551378775801775369219465708973059144445923544611843225261406320087065508738712590470048491450114891724037159617317221892333351273204220694220522964307640072111222857937282212530013314114391228510098775640580627479212556570350225757600470254040575901326894610556792768673567187206932807528862328240341033007482237360259989259262286126486968819173001115814053375424339767846097914551733386204617626535845802774537527342085147629732431237886975721755773685417667137423989318922380131029260698863788818532155022333454440195080779797909576476603367207201687140399145619315751967470969567139871437452315537006302564762380048751219557452392002670210554979151528546544631368603568371567713387845811972148380796871318545743994343132417494901737316128230026810596629242121817310)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [11419032458559254435516011775496007627641761826,93544713900517412335747168460878761712734749110495,93546141175434037120836570091084218674033198412082,6277847101595481026653408982872742802377894138272065827123,421295170768847291467827511634981414943873597842914783451835314567,6277772272711649684423996467322501040594456209274067792266,231609358903377449688974637632308988363389772696124690623499405239820248461761,93547390126058835482711272214936999544948505489858,93544713900517412335816506405837587352334519022040,93546319581395625365821702376830399860925246255614,11062411064259869034068498351976142876145660415]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 81101174082548603659684371894187196146816467876172539861093433723997653614323521110628568821477127298373184310059485760897663107306727777815936354168115319164717781986620111384891561492725449428104168040706096397355471758699486674587243569508335684374971311341155683265156217422445065222435955033664934512757695122124420681216829835831631812897715417444621160060694097862203032158508902684017765335220585505888131493254637552211078276275747335172264425574483621057910379329501980622613014161125835710066469913389095398280088114333292123050073017870148334237823896194065705099749051433672800594997383733248281248272390002009042141240275318635331366876631935320189214414261785767500218915947952199971114974225046505757237036237204276067216395892441213016574868310629220280923192005657034281490906791042306466447354006648185582486292744384261566394188317860725723265752447190118559380723140127064843547037876981103846056299384745812963401346868099550251408414507586553536687272636734933073987995770477696898450935710423384617396562983497624483042715062699579959780431387806040970926131870250376027809291239704784051589051609857898935396375513541212105745227350588200740351874526548268973357517258165995869368099773620942625381699198465690495809421311419142172769205209556732513102861095766750449153312122297644977384981961852658603569737462634622582260573059757137034323076957622319779187845713004539522896224804353499622311232489093222400471250789263035575124348529230211599967915043536797658577353125006140126567374066718361634001266979281099292219369425767447000902662070783972137372062859007774674132419901979850697595792681329045823067370810576964961012085754427294072746834082715958820262062471345892190614041221726237022383119834035687733959414461495689889522596145497888100236436905390603462734867766329120339813947760469832086389156156076390297094562795375600758645063721897420130109448675532202109084466714999577962222417643521851664751715934340438874467416204568469159068950117705048576136896822909304012938893660057342498901738504078410974282234272749485180281720760477240602572320817676509622884246599691335329439628324679619037446740157152586951087643940467304520615643689147298343152856585895227660800336584538681214480899049875661498260197148540745022574691586999243932977838196437991461528061216683756593654102140142291805383148945782695423147183099468128402871044082762629273526244092040615159766588717777803617140021085766825656058427003008775040840016613523919151908729839835118580710191256093599585731816458556535823117785916256726399375376028055197103250911763340020109158668041360284776907428802403994535167265998563957813312996671673298185963165113946793356782132579001539368068305136970852274922966229290796108118081239552618823941450548956169191277518084506708727885096878402157693974235285700935718557211595278578789015241637)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1393924860663971488710450656129103326131109]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 422 s17 12800 (Replay.Compact.unpack 422 12800 11113850137515678881601698306886725978562875617380862073164461334031994130807845900877711749230473522770757517340902661064976148832800275824888071339616026746099323869358676235562127042526934171002926394710085028767192984105700508121003111189483884200431778339325532217097774092061306450105475744626293056494368763528230289285672714674432178247698995398462855873913046454760100442395614311521854485781677841000052140016404333714010520279867951674258365324946119382348984415205569140578890633027894874768479194445681876821577338274542127061144043245355323391277696337363691335532987456730169195092497204256558897364489580954735883600744280649657381769239190858260461361673664613677907385279107551359358188528989391499838088110787758072300627245746376709292061366707843898865676599706142040679473940404957746159756299882000058655149402988636877047086382741474864068948704202373714564900456067699562197596647743247697400858390672364033589756532618605707505021869503183723591908386577460251028302208215240752680356583906103792217461519215915562540949987087576466440839801947664857399151373350791455777380634031129650298403680909190379924764811437806746000352983376846604116195635711337396606175498701635371077385144561963275758578278749841246192028610182246168006590252589520158433608180764222393097327819824990425539421420888675892194579608979010329913868352037803601668313326099574597360546554178640350390398408738274361715956642594770568884125775442751076015318103532499648730833965233387814264011986303082475726322041040788284982580975875406893269255980353232728057023545508861255654050221581330293715804930451151840179739621512495600291362889429990645086350342028829345985969326925452782797912149626640671590285861712659573020056547476289254017399280143965778957107464246362238737562544824724585069068017675303574193987956032714061273149789869318595195293435113050105830066675845870178743855484762916845433276664631322034602744332636009188808833198157523143356075400369660982035207847437198477503070682270834988804526466832050557913494980185206032886403330886692101625332458995251021213951908788445449873373992558406782387031981446640549525007317618190436720155153673226881623482679082031569799686921711026877544875678980524099829545159603733814824362356308070877)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195436627847391192387787966949501542769333179534305314593570816 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))) 13221
  rw [show get s18 13221 = 115792089237316195436627847391192387787966949501542769333179534305314593570816 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have bit5 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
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
  have bit8 : assign z 63 = false := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 62 = false := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195436627847391192387787966949501542769333179534305314593570816 : Nat).testBit i → i=41 ∨ i=124 ∨ i=126 ∨ i=157 ∨ i=168 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195436627847391192387787966949501542769333179534305314593570816 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195436627847391192387787966949501542769333179534305314593570816 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195436627847391192387787966949501542769333179534305314593570816 : Nat).testBit i.val → i.val=41 ∨ i.val=124 ∨ i.val=126 ∨ i.val=157 ∨ i.val=168 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
