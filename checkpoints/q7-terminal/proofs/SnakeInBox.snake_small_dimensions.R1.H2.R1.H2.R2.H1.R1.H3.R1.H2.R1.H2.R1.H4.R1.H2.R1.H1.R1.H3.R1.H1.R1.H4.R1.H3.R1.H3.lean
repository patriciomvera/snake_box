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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 7147429601283)))))) (.fork (.fork (.fork (.fork (leaf 37933755179011) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (leaf 1105927))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 22541666164741) (leaf 22541666230281)) (.fork (leaf 40134926082057) (.fork (leaf 84122371432581) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 6198790635083801870468) (leaf 7379454313395251101828)) (.fork (leaf 7379454317793297612932) (leaf 1138699))) (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (.fork (leaf 41234571812867) (leaf 111609893707907)))))) (.fork (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95118293082253))))) (.fork (.fork (.fork (leaf 112710479126669) (leaf 95118293049477)) (.fork (leaf 112710479093893) (leaf 112711552966797))) (.fork (.fork (leaf 7527046280383705464964) (leaf 25840603766799)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 96217938927759) (leaf 7600770206283894702214)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (leaf 44531361882121))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656))))) (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 1204243))) (.fork (.fork (leaf 14844950634499) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 98416291111043)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416425328771)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 46730922074131) (.fork (leaf 46732801122323) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 86321931657363))) (.fork (.fork (leaf 99516071190675) (leaf 99516339626131)) (.fork (leaf 117108525670547) (.fork (leaf 117110136283283) (leaf 86321931657349)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (leaf 117110136316053))) (.fork (.fork (leaf 99516339626117) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140563) (leaf 30238650343447)) (.fork (leaf 47830836387863) (leaf 30238650327059))) (.fork (.fork (leaf 47830836371475) (leaf 47832447049751)) (.fork (leaf 87421443301523) (.fork (leaf 100615582834835) (leaf 100615985504407)))))) (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118209782145171) (leaf 118209782210711))) (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 48929945346069) (.fork (leaf 31338296188949) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)) (.fork (leaf 119307817394327) (.fork (leaf 119307280507017) (leaf 119307817394325)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119309428007061) (leaf 119309428072601)) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 32437673615379))))) (.fork (.fork (.fork (leaf 50031738740763) (leaf 50031738707987)) (.fork (leaf 85232590957988797898440714) (leaf 87421711769747))) (.fork (.fork (leaf 120407194837147) (leaf 120407060603027)) (.fork (leaf 120407194820755) (.fork (leaf 8043618172539877081226) (leaf 1286173)))))) (.fork (.fork (.fork (.fork (leaf 121506572230797) (leaf 121506840682645)) (.fork (leaf 121506840682637) (leaf 121506572181645))) (.fork (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)) (.fork (leaf 8117414157133615939732) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316))))) (.fork (.fork (.fork (leaf 8117414157133615890572) (leaf 1302559)) (.fork (leaf 18144022454295) (leaf 52229017165847))) (.fork (.fork (leaf 52228882915351) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550798350) (.fork (leaf 86441664369572614550765582) (leaf 88521357582479)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105014166282391) (leaf 105014032031895)) (.fork (leaf 122606218076311) (leaf 122606218076303))) (.fork (.fork (leaf 122608365592731) (leaf 7010483411371519295630)) (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))))) (.fork (.fork (.fork (leaf 1318945) (leaf 18144022437905)) (.fork (leaf 53328528793625) (leaf 53328528793617))) (.fork (.fork (leaf 53328528744465) (leaf 88521357631641)) (.fork (leaf 88521357631633) (.fork (leaf 106113677910173) (leaf 123705863954589)))))) (.fork (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 123705863954577) (leaf 123708011454623))) (.fork (.fork (leaf 88521223381137) (leaf 106113677893785)) (.fork (leaf 123705863938201) (.fork (leaf 106113677893777) (leaf 123705863938193))))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (.fork (leaf 1335331) (leaf 21442960056323)) (.fork (leaf 23642117529603) (.fork (leaf 91820295217283) (leaf 94019318472835)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 94019452690563)) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (.fork (leaf 29139809902627) (leaf 55528088969251)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 99517413499043)) (.fork (leaf 125905692565667) (.fork (leaf 125906229436579) (leaf 99517413499013)))))) (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (leaf 6641602578041397330052))) (.fork (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188)) (.fork (leaf 8412526037914533249156) (.fork (leaf 8412526040113757855876) (leaf 1368103))))) (.fork (.fork (.fork (leaf 25841275035683) (leaf 56628003282983)) (.fork (leaf 88859811120685952352403462) (leaf 100617059360931))) (.fork (.fork (leaf 127005875298467) (leaf 127005875364007)) (.fork (leaf 8486285992611741450374) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (.fork (leaf 1400875) (leaf 32438747504683)) (.fork (leaf 32438613270563) (.fork (leaf 58827831877675) (leaf 90068884478223274941366282))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 96218878664867)) (.fork (leaf 129204361732267) (leaf 129204227498147))) (.fork (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (.fork (leaf 1417261) (leaf 59926403915789)))))) (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (leaf 90673421238057828838834188))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 97318390243469)) (.fork (leaf 130304007577765) (.fork (leaf 130304007577741) (leaf 130303739076749))))) (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))) (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 131403519221927)) (.fork (leaf 105015105904783) (leaf 131404458746027))) (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))))) (.fork (.fork (.fork (leaf 1450033) (leaf 26941189365801)) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (.fork (leaf 26941189333009) (leaf 62125695688745)) (.fork (leaf 62125695688721) (.fork (leaf 26941055115281) (leaf 62125695672361)))))) (.fork (.fork (.fork (.fork (leaf 62125695672337) (leaf 62125695639569)) (.fork (leaf 106114751783085) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 106114751783057)) (.fork (leaf 132504104607919) (.fork (leaf 132503030849681) (leaf 106114751766673))))) (.fork (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 132504104607889) (leaf 8855234388183685070992))) (.fork (.fork (leaf 63225610018867) (leaf 63225878454323)) (.fork (leaf 63225475784739) (.fork (leaf 63225475784723) (leaf 63225878470707)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63225610002451) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133602945179827))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133602945163427) (.fork (leaf 133602945163411) (leaf 1482805))))) (.fork (.fork (.fork (leaf 33538661834773) (leaf 33538661720085)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 101716973625493)))))) (.fork (.fork (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))) (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (.fork (leaf 93696104730989123407855638) (leaf 105015777091763))))) (.fork (.fork (.fork (leaf 105015777091735) (leaf 135802505339063)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))) (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 31339772813337) (leaf 31339638497305)) (.fork (leaf 66524279119913) (leaf 66524279119897))) (.fork (.fork (leaf 66524279021593) (leaf 106115288719541)) (.fork (leaf 101717107974297) (.fork (leaf 136901614297269) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 136902151184567) (leaf 136901614297241)) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (.fork (leaf 136901614280857) (leaf 136902151184537)) (.fork (leaf 34638710399003) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)))))) (.fork (.fork (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554))) (.fork (.fork (leaf 33539064504365) (leaf 1564735)) (.fork (leaf 34638576148511) (.fork (leaf 69823216705591) (leaf 34638576082975))))) (.fork (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 69823216672799) (leaf 69823216607263))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 105015642808479)) (.fork (leaf 140200551833775) (leaf 140200551833759))) (.fork (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776)) (.fork (leaf 9445602264933595545760) (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768))))) (.fork (.fork (.fork (leaf 9445602263833815416992) (leaf 1613893)) (.fork (leaf 55531042054213) (leaf 55531042086981))) (.fork (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 112713432342661) (leaf 125908377247941)))))) (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 125908377182341)) (.fork (leaf 8412670172896167502018) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 8412670172895966150788)) (.fork (leaf 70) (.fork (leaf 198) (leaf 6912811079))))) (.fork (.fork (.fork (leaf 4899528711) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 15503794375) (.fork (leaf 14430101703) (leaf 15503843527)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 40136939708425) (.fork (leaf 57730333745223) (leaf 57729259986953))))) (.fork (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 114912455614601) (.fork (leaf 128107668906183) (leaf 119310502125705)))))) (.fork (.fork (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)) (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235))))) (.fork (.fork (.fork (leaf 14698537163) (leaf 15772278987)) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (.fork (leaf 51132727140427) (leaf 44535388921869)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51132458688581) (leaf 42336231399437)) (.fork (leaf 51132458688525) (leaf 114912724082885))) (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 114912724082829) (.fork (leaf 121509793849541) (leaf 130305886871749))))) (.fork (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693))) (.fork (.fork (leaf 8707854109071898083468) (leaf 44535523139655)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599)))))) (.fork (.fork (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192777))))) (.fork (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 101553901350691461298487368) (leaf 101553310987325458780586000))) (.fork (.fork (leaf 123709085556937) (leaf 132506252353741)) (.fork (leaf 123709085556881) (.fork (leaf 132506252353737) (leaf 132506252353681)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)) (.fork (leaf 8855378520966094717072) (leaf 8855446076609906966672))) (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (.fork (leaf 133605092925651) (leaf 133605361361107))))) (.fork (.fork (.fork (leaf 133604958691475) (leaf 1744981)) (.fork (leaf 48933972369429) (leaf 46734814781461))) (.fork (.fork (leaf 51133264076821) (leaf 51132995510293)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))))) (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 121510599237781) (leaf 9003002018649834406084))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9003002017000365523092) (.fork (leaf 9003002018649834291348) (leaf 103367511432038939215151126))))) (.fork (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 119311441649815) (leaf 118211661586583))) (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 66526426882133)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526963769431)) (.fork (leaf 53332287348761) (leaf 66526426882073))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526963769417))))) (.fork (.fork (.fork (leaf 66526963769369) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 136904298930391))) (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337)))))) (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 136903762026649)) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 8265118743802991411352) (.fork (leaf 9150593986187843240088) (leaf 9150562459341049888920))))) (.fork (.fork (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)) (.fork (leaf 1794139) (leaf 104576584825608357357961242))) (.fork (.fork (leaf 122610379350219) (leaf 138003542139083)) (.fork (leaf 121510733373595) (.fork (leaf 138003676356811) (leaf 122610245001371)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 120410684874907) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 53332555817045))) (.fork (.fork (leaf 139103322218715) (leaf 123709890977949)) (.fork (leaf 139103053766869) (.fork (leaf 121510733455517) (leaf 139103053766813))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125)))))) (.fork (.fork (.fork (.fork (leaf 9298167940976811344076) (leaf 1826911)) (.fork (leaf 69825498701915) (leaf 69825498701911))) (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (.fork (leaf 123710025195735) (leaf 140202833862875))))) (.fork (.fork (.fork (leaf 123710025195679) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 140202699612319))) (.fork (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)) (.fork (leaf 9371954918371161129118) (.fork (leaf 9371950412022486253726) (leaf 1843297)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332690051105) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025113761)) (.fork (leaf 8302034753247350751392) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))))) (.fork (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 63228831637603) (leaf 63229100073059))) (.fork (.fork (leaf 63228697403427) (leaf 133606166798563)) (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 133606435250403)))))) (.fork (.fork (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 1876069) (leaf 59930162520133))) (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678058756990325784612) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 130307766132933) (leaf 130307766132901)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 1892455)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57731273252903) (leaf 61029808136231)) (.fork (leaf 131407277777095) (leaf 128108608413863))) (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 66527500755045))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 66527500754985)) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738601)) (.fork (leaf 57731139051561) (.fork (leaf 66528037642281) (leaf 62129453998121)))))) (.fork (.fork (.fork (.fork (leaf 66527500509225) (leaf 132506789404901)) (.fork (leaf 136904835916005) (leaf 136905372803303))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (.fork (leaf 136905372803273) (leaf 9150666052579048063144))))) (.fork (.fork (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904)) (.fork (leaf 9150666052578913616040) (leaf 1925227))) (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 130307900137643) (.fork (leaf 131407411765419) (leaf 9224444023324234498218)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 62129722712165)) (.fork (leaf 62129722712109) (leaf 59930565189677))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 62129722466349) (.fork (leaf 59930162339885) (leaf 132507057873125))))) (.fork (.fork (.fork (leaf 139104396091627) (leaf 132507057873069)) (.fork (leaf 139104127639781) (leaf 130307900350637))) (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597)))))) (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (leaf 139104127590573))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 8855504637150434525356) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 69826572574823) (leaf 69826572574767))) (.fork (.fork (leaf 69826438291503) (leaf 132507192090855)) (.fork (leaf 140203907735787) (.fork (leaf 132507192090799) (leaf 132507192058031)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 131407411994799)) (.fork (leaf 140203773485231) (leaf 8855513644349823500462))) (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (.fork (leaf 132507192107185) (leaf 132507192074449)) (.fork (leaf 132507057856721) (.fork (leaf 132507057856689) (leaf 132507057660081)))))) (.fork (.fork (.fork (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)) (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832))) (.fork (.fork (leaf 9445818463007429755056) (leaf 114)) (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851))))) (.fork (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332435)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547))))) (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747)))))) (.fork (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 66528306159669) (.fork (leaf 64329148571733) (leaf 64329148571701))))) (.fork (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483732693)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 66528440377399) (.fork (leaf 69826975260775) (leaf 69826975260759))))) (.fork (.fork (.fork (leaf 69826975260727) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (.fork (leaf 140204310421687) (leaf 135805995376823)))))) (.fork (.fork (.fork (.fork (leaf 135805995245751) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 9445854497302812360920))))) (.fork (.fork (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)) (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448))) (.fork (.fork (leaf 9445854496202495295672) (leaf 2056315)) (.fork (leaf 69827243696235) (.fork (leaf 69827243696219) (leaf 69827243696187)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 140204578857195)) (.fork (leaf 140204578857179) (.fork (leaf 9372081034554964132026) (leaf 139105067180253))))) (.fork (.fork (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212))) (.fork (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)) (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)))))) (.fork (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718))) (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))))) (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023743073) (leaf 70926621089889))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (.fork (leaf 3227907) (leaf 3252619)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251))) (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (.fork (leaf 3383707) (leaf 3178765))))) (.fork (.fork (.fork (leaf 3244303) (leaf 3326223)) (.fork (leaf 3375377) (leaf 3440913))) (.fork (.fork (leaf 3457297) (leaf 3490065)) (.fork (leaf 3358995) (.fork (leaf 3408153) (leaf 3424537)))))) (.fork (.fork (.fork (.fork (leaf 3473689) (leaf 3490073)) (.fork (leaf 3522841) (leaf 3277083))) (.fork (.fork (leaf 3359007) (leaf 3408159)) (.fork (leaf 3440927) (.fork (leaf 3490079) (leaf 3522847))))) (.fork (.fork (.fork (leaf 3211559) (leaf 3227943)) (.fork (leaf 3309863) (leaf 3326247))) (.fork (.fork (leaf 3375401) (leaf 3408169)) (.fork (leaf 3457321) (.fork (leaf 3506473) (leaf 3522857)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3244331) (leaf 3375405)) (.fork (leaf 3391789) (leaf 3440941))) (.fork (.fork (leaf 3457325) (leaf 3522861)) (.fork (leaf 3359023) (.fork (leaf 3457327) (leaf 3375413))))) (.fork (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (leaf 3506485))) (.fork (.fork (leaf 3522869) (leaf 3359031)) (.fork (leaf 3424567) (.fork (leaf 3522871) (leaf 3359035)))))) (.fork (.fork (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (leaf 3506491))) (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3547567) (.fork (leaf 3178821) (leaf 3195205))))) (.fork (.fork (.fork (leaf 3227973) (leaf 3342661)) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3293511) (leaf 3342663)) (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3260747) (leaf 3342667)) (.fork (leaf 3244369) (leaf 3391829))) (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3424599) (.fork (leaf 3490135) (leaf 3539287))))) (.fork (.fork (.fork (leaf 3359067) (leaf 3490139)) (.fork (leaf 3539291) (leaf 3318163))) (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3440993) (.fork (leaf 3473761) (leaf 3490145)))))) (.fork (.fork (.fork (.fork (leaf 3514795) (leaf 3539297)) (.fork (leaf 3391845) (leaf 3424613))) (.fork (.fork (leaf 3457381) (leaf 3539301)) (.fork (leaf 3359083) (.fork (leaf 3285391) (leaf 3375473))))) (.fork (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3506545) (leaf 3539313)) (.fork (leaf 3359091) (.fork (leaf 3391859) (leaf 3252619)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))) (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847))))) (.fork (.fork (.fork (leaf 3416479) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255))) (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3506559) (.fork (leaf 3539327) (leaf 67)))))) (.fork (.fork (.fork (.fork (leaf 195) (leaf 1138695)) (.fork (leaf 1105931) (leaf 1138823))) (.fork (.fork (leaf 9663807495) (leaf 9664782352)) (.fork (leaf 10200743943) (.fork (leaf 10201653272) (leaf 10603446279))))) (.fork (.fork (.fork (leaf 10604306462) (leaf 11543085063)) (.fork (leaf 11543830572) (leaf 11677319175))) (.fork (.fork (leaf 11678048302) (leaf 12080021511)) (.fork (leaf 12080701492) (.fork (leaf 12482723847) (leaf 12483354682)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14227767303) (leaf 14228185172))) (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (.fork (leaf 15301927012) (leaf 16107044871))))) (.fork (.fork (.fork (leaf 16107233392) (leaf 16643981319)) (.fork (leaf 16644104312) (leaf 16912449543))) (.fork (.fork (leaf 16912539772) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 10200743947) (leaf 10201686040)))))) (.fork (.fork (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12482723851))))) (.fork (.fork (.fork (leaf 12483387450) (leaf 1138767)) (.fork (leaf 1695883) (leaf 14227767307))) (.fork (.fork (leaf 14228217940) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 15301640203) (leaf 15301959780)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 83572547584016) (.fork (leaf 86871082516496) (leaf 94567664025616))))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 102264245534736) (leaf 13892714512))) (.fork (.fork (leaf 116557896908816) (leaf 123154966773776)) (.fork (leaf 125353990062096) (.fork (leaf 131951059927056) (leaf 136349106503696)))))) (.fork (.fork (.fork (.fork (leaf 138548129792016) (leaf 86871619387416)) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 102264782405656)) (.fork (leaf 10201194520) (.fork (leaf 13892780056) (leaf 116558433779736))))) (.fork (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (leaf 136349643374616))) (.fork (.fork (leaf 138548666662936) (leaf 94568603549726)) (.fork (leaf 95668115193886) (.fork (leaf 98966650126366) (leaf 102265185058846)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (leaf 123155906297886))) (.fork (.fork (leaf 125354929586206) (leaf 131951999451166)) (.fork (leaf 136350046027806) (.fork (leaf 138549069316126) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 98967589650476) (leaf 102266124582956)) (.fork (leaf 11543371820) (leaf 13892943916))) (.fork (.fork (leaf 116559775957036) (leaf 123156845821996)) (.fork (leaf 125355869110316) (.fork (leaf 131952938975276) (leaf 136350985551916)))))) (.fork (.fork (.fork (.fork (leaf 138550008840236) (leaf 98967723868206)) (.fork (leaf 102266258800686) (leaf 11677589550))) (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 123156980039726) (.fork (leaf 125356003328046) (leaf 131953073193006))))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 102266661453876) (leaf 12080242740))) (.fork (.fork (leaf 13893009460) (leaf 116560312827956)) (.fork (leaf 123157382692916) (.fork (leaf 125356405981236) (leaf 131953475846196)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 12482895930) (leaf 13893058618))) (.fork (.fork (leaf 116560715481146) (leaf 123157785346106)) (.fork (leaf 125356808634426) (.fork (leaf 131953878499386) (leaf 136351925076026))))) (.fork (.fork (.fork (leaf 138550948364346) (leaf 14227767375)) (.fork (leaf 14228774996) (leaf 15033172047))) (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 15302516836) (.fork (leaf 16107044943) (leaf 16107823216)))))) (.fork (.fork (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 16912449615) (leaf 16913129596))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 131955623329876) (.fork (leaf 136353669906516) (leaf 138552693194836))))) (.fork (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 131956697071716)))) (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 138555109113976)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),(m.upC 7 0 [5, 3, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩,⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 11, 41] (by decide)),⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 41] (by decide)),⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 25, 41] (by decide)),⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [8, 14, 42] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 9, 43] (by decide)),⟨(m.upC 11 0 [9, 15, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 43] (by decide)),⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [9, 15, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 1 [9, 27, 43] (by decide)),(m.upC 11 1 [15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 0 [8, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)),(m.upC 13 1 [15, 9, 45] (by decide))⟩,⟨(m.upC 13 1 [15, 5, 45] (by decide)),(m.upC 13 1 [9, 5, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 12, 10] (by decide)),(m.upC 14 0 [15, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 10, 6] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [15, 10, 30] (by decide)),(m.upC 14 1 [12, 10, 30] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 7] (by decide)),⟨(m.upC 15 1 [14, 13, 31] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 47] (by decide)),⟨(m.upC 15 1 [13, 7, 31] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [13, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 25] (by decide)),⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 22, 50] (by decide))⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.upC 21 0 [17, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 53] (by decide)),⟨(m.upC 21 1 [23, 5, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 6] (by decide)),(m.upC 22 1 [20, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 55] (by decide)),⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 0 [24, 29, 9] (by decide)),(m.upC 25 0 [29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.upC 26 1 [27, 24, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 26 1 [27, 30, 10] (by decide)),(m.upC 26 1 [27, 30, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [26, 25, 11] (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 31] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 31, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 31, 11] (by decide)),(m.upC 27 1 [25, 31, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [31, 11, 59] (by decide))⟩,⟨(m.upC 28 0 [29, 30, 12] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [28, 26, 14] (by decide)),⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 62] (by decide)),⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)),⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 37, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 3] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 47, 7] (by decide)),⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [40, 43, 9] (by decide)),(m.upC 41 0 [40, 33, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [43, 45, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 60] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.upC 44 1 [46, 36, 60] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 53, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.upC 49 1 [51, 53, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 35, 19] (by decide)),⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩⟩,⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 51] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 23] (by decide)),(m.upC 55 1 [54, 51, 39] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 39] (by decide)),⟨(m.upC 55 1 [53, 51, 23] (by decide)),(m.upC 55 1 [53, 39, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),(m.upC 61 1 [60, 53, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩,⟨(m.bitC 7 0 (by decide)),(m.bitC 7 2 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 7 4 (by decide))⟩,⟨(m.bitC 8 0 (by decide)),⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 11 3 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 12 3 (by decide))⟩⟩,⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩,⟨(m.bitC 14 2 (by decide)),⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩,⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩⟩,⟨⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),⟨(m.bitC 19 4 (by decide)),(m.bitC 19 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩,⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),⟨(m.bitC 22 3 (by decide)),(m.bitC 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩,⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),⟨(m.bitC 26 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩⟩,⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 42 2 (by decide)),⟨(m.bitC 42 4 (by decide)),(m.bitC 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 44 0 (by decide)),(m.bitC 44 4 (by decide))⟩,⟨(m.bitC 44 5 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),⟨(m.bitC 47 3 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩,⟨(m.bitC 52 0 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.bitC 55 4 (by decide)),(m.bitC 55 5 (by decide))⟩,⟨(m.bitC 56 0 (by decide)),⟨(m.bitC 56 1 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩,⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩,⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩,⟨(m.pairC 2 1 25 0 (by decide)),⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 25 0 (by decide)),⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩,⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 25 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩,⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 47 0 (by decide)),⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩,⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩,⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 55 0 (by decide)),⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,28589718409229,151735020720142,310099059052559,327691245096976,362875617185809,433244361363474,327692318838803,362876690927636,433245435105301,362878838411286,433247582588951,433251877556248,59379802542107,332092513292316,340888606314525,340889143185439,393665701318688,393666775060513,464035519238178,85771840229411,94568470122532,367281180872741,376077273894950,499222576205863,376077810765864,27651248169,19596021802,23354118187,27649085484,55572729902,57720213551,62015180848,57720410161,62015377458,62015639603,57718050868,62013018165,178140481753143,160547220000824,230921334984761,230917037920314,459649822396475,477242008440892,512426380529725,477244156055615,512428528144448,459649820430401,512430675628098,477242006474819,512426378563652,398961164933269543421546566,55572860999,58794086472,63089053769,55033827402,58794152011,63089119308,63089512525,63086891086,34536232497912903700560,204530908565585,178141553659986,204529834561619,169343313154132,204529832726613,459650896138326,486040249208919,521224621297752,459650894303321,486039175204954,521223547293787,450852653797468,521227842523229,486039173369950,521223545458783,21745864801,25503961187,29798928485,21206896743,56109797481,59867893867,64162861165,55570829423,477245766996080,490440443531377,477245765030002,472846644777075,490439904563316,543216462696565,490441517404278,552014168559735,486042931925112,552014705430649,490440978436218,481642737930363,230925091967100,244119231500413,525629111111806,512434432610431,525628572143744,543220758188161,525630184984706,521231599505539,525629646016644,31947657349,33021399174,31410196615,31409672328,31408623753,33021464714,31947067531,31946543244,31945494669,33020809358,33020285071,33019236496,26577834129,26576785554,3664450022650534889795930886292,66311590037,67385331862,65774129303,65773605016,65772556441,67385397402,66311000219,66310475932,66309427357,67384742046,67384217759,67383169184,60941766817,60940718242,56645750947,302267762492004626020765860,266113224183973,266113223659686,266113222611111,257312835670184,257312834621609,257308539654314,556419732115627,547622564827308,547622564303021,547622563254446,556418657849519,556418657325232,556418656276657,538822176313522,538822175264947,538817880297652,279308438048949,266113761120438,266113760596151,279307900653753,279307900129466,279307899080891,560817778692284,547623101763773,547623101239486,547623100190911,560817241297088,560817239724226,543220758712515,543216463745220,279308974526661,279308974002374,279308972953799,270508584964296,270504289997001,560818852565194,556420268658891,556420268134604,560818315169997,560818314645710,4107749085576597712,379611858025047785011482834,3723878398533908715133967536340,35421856170492501987542,290175846307156131593326808,33946116849130403926235,2416686261896018120986900336860,218841106616742743149580511,27451673835331179581666,309522645737434884140306659,295005647204103767823323366,3367337155829698736959615799532,30506011840789485172599468301488365,311907879299243541086212335,23909610725211147210992,2416152818,4026765556,6174249205,10469216502,36780085496,38390698234,40538181884,44833149182,3490025728,4026896642,7248122116,11543089414,37853958408,38390829322,41612054796,45907022094,120960507810063,129756600832272,116561923903761,116561923379474,129757137703187,120959969890580,129756063437077,129756062912790,402469848453399,398071264547096,398071264022809,402469311058202,402469310533915,391704363136410020340699420,391706724319651455163306269,33650680691584670011678,31289353326164871090463,33650536567599693697312,33650680691583862575393,394124871286943072905269538,33945864629959086248227,191337842970916,200133935993125,186939257491750,472847183614247,481643276636456,468448598135081,226526510551338,235322603573547,222127925072172,508035851194669,516831944216878,503637265715503,516832481087792,508035312226609,516831405248818,2337514919485463383937099796789,101210296631,2476167837747515523381427867960,110874169657,26714110299565811962171,37635807919851809476925,305892768649057683332469055,257527913381994995692802369,276870726549865660946780483,111947714884,110337102149,102820909382,111947911495,102821105992,110876397897,102819729738,3733767402735228284338795843915,658865096222756303902982649870322852565325,80427868161524523740622294796955423056,114094936401,461828554846805744978694483,461828554846755158853521749,473913975381508598435877206,494455678061052546466845016,158197117715687752731464747466059223387,2535607095586705494856107430236,2060145022143449308805405741405,2476152119350389026202514690398,113021456735,82956423520,102822875489,696982703006230876627884922821027457634661,1911606725867492890238977347943,3050424500902124420003460845930,301056917940763964056211823,3793203039553154290014651683184,5709682305685905030576451060872606052309700977,36750364204313750999411,20771653705709708026163038458679668,19797493857452180194914308276294006,2535607094701117628934593089911,102823137657,3793203040733890052314861670778,85080896402689045516132031130746425726,116242747775,113023684992,110874038657,2436495720376259463441191375234,297423793991242605182685571,309521760167592166357209476,2476152119350389037211321176453,28042366043830084112775,229723062631056051436032392,30550979072081988686219,113021522318,478750269027835068952154511,304681923214942141158134161,3819501137640591764,3070237586602510439716137669013,101211738519,37783490022612003590554,2535609512110016986025940717981,267199172274832460008264095,27747218134252147839393,2535609513438380717716632736162,37783417958417406103972,309521760131528172886528421,3783299521305122794240196153766,8600633083084024076584563507335595,2535592580064073812629827588525,24501764877506079494713451443851696,2535592580064073830226040197553,470287788290532664729211315,105505984948,20771653705709708188292620749050295,32616671994013257273784,67797605706495997883648211980384342461,236611995317859348408950594707403739582,309522645683378482124132799,309522645683378482929439168,301055294375075096216506819,84567036357,664302963572076130396118206641637491347911,3070244840157428127491185906120,309522645683343298557350346,28485214002356463538639,309522645683402684265075152,20771653687573164220604610439746002,309521760131563359674536403,24015571433298488652639064568369620,24015492190628864552925920927945173,105505788374,3723877189608053071708579172824,309521760077484981921518042,309521760077451992008266203,170161387157184808187556202357419348448,70456386216624327301416111297609929185,309522645521242299274334691,309513495017335256304357860,111948763621,37192869928888724754919,301056475002715806500065769,309522645611327497235796459,20771653702081897369456455469699570,3050424501049752422387882791411,37783526058004213338613,2535534550886862543083012657654,19797493857452180357032899745354233,3783299521305122734857978089979,81345679868,309522645737421677652578813,2416724951802412891149093212670,2535534550296548722723844035071]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 5917064191998913826711918512455304838621032175419350716119228057561136117681191336779710637035721001301556511568810496339319346774571122200868619255022227265694563260064215334329650195691019707387436142038740486012391954128052058205997696264496437641423170114069275782154217299014620999815647960401248637264155687477575412771867722330086379222140782503622699907082587679994521582335972421706367546958313608401208069271307111477323712014517631945235867108881359402807917877854129845745071828613736477468614401288548777645615543200328390010131979632336425702053793123762804430487848555436235574951476940307399422353636587162210697339638906727376160230601671277179676479715556296808876593541564147506321584460668308079003289841188301610880497975416566174324843376521451668227548798089551795019916718769961837615348667213027455176638792356156382363269254893841844350845262500835600887968824489565517237746556780771083092313335238196143058756522243210285119952952172618526095836635420179801361946576614837923191024449822434579882553243783043570007063657255469075290376307832785645178705774969095273543808612112859074944452255902970153429219307045578093376457290707116100278128631015014850834490288412369865748784493792832459800876910884943225907104142988119166993034918013136448077694753488739428430144122183251135790370330215090476568423515633697917656135547900868928582193086916208496755748030299658892371549572405264510674974441354545267958163502543128860865417670536528627944034946863277405544742785455979199784311936239481181103541680477904855205781552026006244572096568394787085264453686367551620142609393012363406848549023656538992196159813099801320900460509966174437272331382217888284290206691823482239606491205033899095934685808427083046664024118486392975932076485247222942668968557460703994334719416281060050297905751231817097218959439848053535751411037482250938321366159238959104832968534316566241494478311029638584346315226342687678899868685739633977443061471058587272673117028246323505326185689841721048993472198318347972941690426217998664574081892337270418630726209666223067747770134314619615575802653619549927909707576695681322473972682474219185267382777829515150946355794130611923704294387571788726935544160741468045006553079700571367644735328904045612088640178825671254812740117800273653268039618751227896422327995587947859310236196683352808237166735846395989113228631703594354189470503229484986568165750411367423317272455503780319007318221161143473850381542166601834432207327945419853046450492537854128181727610166055073532060281239367900701605961445016117278470243485356667975430287464204427341760559681899551808933436210796277342847707541787358450564527251614360372923874296017042508649706610889771365255244784764208078585533557922438858685126725972521105218166558596477903958918125695672300385897210227248472259480708841477912786401667249953763533935706168488576651234003082754640302128537331098127769498755798588478458389711192011916140120517881573010395799671333402940181697296339241016500546769948639749428231093677616013713035547686778746860017125255165940566451432543339659463511890061858237881178856928396539329054008433033172763726434883831654465912741509652718971232499279439246011783255321623386190747459898742627784186441527652395023727150562380832658879263213050120834786196206685351008469081182414165722838665710482016735050366485078371999731835767623013102101927673090712482134562830777853341729996752347541312806460488123340923912090506740681003901599502649440669488863675220129833844673949405649694479902208429457372798969724144375205101183116761696574502017634124366269829291551492212338248803089817001924429872451216482389423507459935500701517728098809751569781217144880484406126135875521948204399856950209979010937176482652795467263113070058178542545660056103644160106555877553754950679339432775985867716183389416553332165145786855632737668759665817093839850628442678671889175817354788337157574168857775282013690655209834071539802964217707245046761302239607320434618775823785457958343875604385678435506578137827642502332042889284128490578256293733212890619793760506949794108728234066595319357944106467412807700634623575216266788172362772953562660551857497483745607072373205126670049027257087952328779714774705194747816051493953560962099139735922834399148786353970849918826315778)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [82956292610,2535592580064181927612213367299,301050276302176920407773701,114095002118,102820712968,2941500292524776632087035253259,299846219936483630902153741,3723878399419406515654096589326,32616672055589132177938,308304126367774272855413267,297430878405763610013012502,3050428136091370625695795515927,2466273982050450724810612576793,37634654943360616010268,114094805533,101209903646,309521760131528172617110048,302266581756288516842918433,3050406367162458202950262493731,309522645611314291016176164,3733781915305984538622387294757,309522645593277903078920744,555392668548685884668290331002590109766186,33650104160455031427628,2476152119350389026202514788910,4549901973968891968004872857263091306262041135,36602664210315653419569,101212262965,5397422868257550026249611619783533401472406074,30506001937269466253650626960069180,1911597051065744082589133181504,29856974740725743986936139547644481,3793203039553154298817187156546,696982703330798953933988280747377105998406,29856974723800339718400574870819399,691534861659828491453551531119000725000781,28558900509164714133691707377095250,4120019211105230444888229417555,301058836456188620449813077,24989077542822864908519858592584278,70456386216624323759461067773664432730,309521760131547963826410075,372358007887384040822149725,2198811232685478125122112393822,115170382431,461828554846790351815905889,3783299521304960605271392490082,30550942970709957644900,33060294639880435110501,30992789678531565930422283925426790,3783298311641415349487571767911,116242420328,30506011840789780536677421177148011,2436528362258832773967503987309,479948568225676996370371183,250273620792726850219020913,70452816175774495827795735522111001204,24989077512599129068293976579412597,479958604479581744309408375,70457359891139638563532955323616924282,110873776763,115168023164,3060294170850303987673679401598,696982703006230821012279327862065770959489,116242682500,23204007592447390939370031166296709,1911609144309554032844085170864,25475964356764217491943257934303921,1938453072505124126963317885607733932200634,766335835140153045183248653246345865858685860681388795,28558900509164714169720504127623934,3733752895034952956850417570559,10304662541229516724192954207572741,1911609144309572047243131654918,461828407164757958756635403,250276129856198639027950350,2535602251470738844647758500623,30506576349910618165313542997447441,249911658954285248590979330078646506269,1257893376615039338133994246946,1127143482807168227574698946257443395769139,3733752895034952956850416653108,30506011848043778176258149627237173,22717170333583424789525594194350902,3783299521304960605267365434168,2535602251470738844647759024953,2416735828444972180940004954938,19797899912666431536179420566295355,2535607095586705494845100036924,295005647204108173386584893,114097165118,4209150892753042071183292896063,31073919316944844212372974356173633,3733780710070000138491606799170,2047375332365407694500056957029573159162696,4129908222390964493305439720266,2436488466673677722497690833739,2416716485631858346873209000780,11419337388780103299823011784990405771708371829,2535607095586705468456820970358,296214868171627981108876151,227305210955793596409877368,3723877189608053071699988222841,101209379706,2535573237251068093547833955201,2535573237251032055952574288770,2535573237251068093547833955203,3723878398533908723922275439493,19797899906621212106205535578297223,3723878398533908688737902826377,116242879370,162182611182994639301579076036208137108,250275687062285475521106840,6277859091755761155813443228421286044392120452644596913051,295006385145928715806053280,1911606725867618993227567109072,250275096586322322739139540,766335835140153045183248653231837132169393270984840174,6277721389070644371707996612458895049511886139519275406327,309522350085045171117790202,241809959319653350771987451,309518217690082691017217020,17282663238321343172684714006057981,150544169889677736142706326878782422761711085065215]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2171632748394610817535845770022830747242523358249581953760553045850392416442913870475282337970833034608310606666390137201363740126075847214102049902072394115925966393865594317783387477923505233860233766117085165127896151567142139517861564243188193105691916963344771758943292654395274808408417872590627996028120162695583621621096867757611361757880857087766945609554447642300743114950375283360243323882299925760367419975776328235822503130063923368347275272787655507747750403261919194977658137951299645046947192816420362323000243163575461650703185137710848739040250956981501599113097979417714550356852732316612853223919775511407075109452034590780182778742819840208307025629925412588317984557951663107365546820642858633377172616141679731308422525706885781204926931880491860307215282437839611059625641547248820275326933530891988494431572797194980699761189560025108621645589669881049221178872786059170390725523607719256780418241503485857662828789091624131942631058337552025012731883490852700581186708658801917200199821292099540420666176729419093507016656018392763581951041112270994592064194070098684565791070823297329695727305639291183434544388171259946408080082420374734276255693278195762186068130259429239250874798342567925096074577894674408925321530082342846443377132337221017135653824349008699329676151722130220040266303721828031585940897991805910320412402686067398654562860303415853611829953626022011913532719270572833497855961060187143594385926790548969466130675350274004516654501013744576906897334596024221597220926307357475305428700663345263190973390882969532213775707610764306876666245608828569012004151741827432354947515369687918251289683994805114434772266004671369810507622252404590143715478343262795943819838433561050395714204960822129738285476406018120924207751407381878108470704696461903962983600963309527966633748492092093168769045872685464354601613669252066626494030233001850760613017520986389309821670453649938494572265299360715498494465492793167833519203638385592200418901312100234819297968898693561696926213404562921078410277846314218852830739566896062639993042578019143333436330291819637628514880271553173269962234214039474291765867958093742516814310227058096273265277329047011540345455569154781397359934243625032044961545530689205702854525348664906630071455272573575602691367049775503388464212477251438077981856855801048656967187994799155239303258039877071368024416068679494632155845814638197626713414299580168788597347434967214719861411023033723519219646172290100011499928634494761713043163152656708646041758350716361318213901839952790384952437561679221188712771235675479259702553936452832933144338993431894392046464685652187999666508460938735313224039715435720697442771801861496851164385907429019544819273472090491992925619997749546816182169766008252094085184422559550171973921344571859559097549744012455552934242460711681368487082625271447107367507312304968109710751334062906782642603930133688836615624192898215068244518503193081675835963182809106543407459968337513150496904737767017827124441176413726720229551960652195390375570628361525613540421205410282444326737263346102614377392729897653575268104681916158628911285547470863827730732851676409623629091084855877706291054990450177632121763804047782012065145244688121718908749113459703921885111367707676385066)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [22717259503954093335991952253424689,1911609144309554043844301952153,3733780710070000138483015849183,93545338348606890018403474805226421347419640075540,29856974740725743914825768682165526,3109858930269051490465220039983,309522350535497500080346444,2535534551182082530045391050061,309522055369566930322855252,6277859094680280957375322569770963769812290436599337227680,2466271564641623431916009690529,51427093619267814908479228084940595439861693105543198637594100,51428221577890797988263165575552019462349310153844752626521599]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 30822878105663994528695721643246569128330795213614954121653030125606325682077367380843785631528405669736000459163685795732576109853049813388193180410463938401608492755762035810497940662702282986144413085933664917659008714178107668531070207017106510665072930403179717562986369250966867327765329750154189738397328956071006341194231031671714583367123011471287412179962794978702899631005980872236776251047047062871056527684895269266850422357140139828903188342063161348139342748629886840284867236928520684657505000844964331687703355507974213777324020079772128805169400733518325847337149205946173774381035485321346811480882657645182041752601158044958165346769700389111667264914538747204329596388674951680309533289028037742658210625837295460039548657231759696296815467979197909791363256564669367780165573088149578249164609170417125902125857169218312593476998152384370466995512059412785759046369709629029325385956092168560985725300607548086909092035688901999473854937948365356504500945873932525062604181259071151352465193365203570931355223122465078472959980764665696318976118508177432710401728868271806668106858299996241343939787347471136238891437453547392873646020227371353816497751017453588968681577532190347794437586311421976994359192073719274319016943298221563406960630647284016256419008560132844166896763295079835808168635914636140856605034276792452264942765529107600422460007645582814464219105791038437635694850017057829733188329761837486128639974478391532731417813127431016184949926572452615764337055961482681811024798793685025508589111648186684555112819196556340370979892603025689212427623520653354761872097436633570751774015718678631436139229073705912610717772387432285322865089047806090416672027291471781951359606437891276579111028091134915935367936159275523907110071742398034051839534210114123430897995667911893344429283456278663159341093349067509797039764797139126775220209226326637558512852786094953368556146973417209526903309840501772006298587500534534970559824983322367544530621126967842486929701886282055946623102696545666233709385153337273807084385984771649253135518792789398549893963270373925853588386063781960967086094089886609809681130580937850498604647085175724424164844499737301418928844608057420430246889710415416047016962115882647252931098227016082523679791120340183679681645805836500763963037450038873518475045789990561117840879550909871782322376301651263982610436182113128422214942311385233684844746068236746235733086378138990475671745482240027116085165703000001568784818184382552089291538781761726943566325636654396343185180802143449569555980691829164337324225141934181483360224815633510596831838566712543015437461210847885781134833230114176710359204507317761237197420317043575986176154573602024614812660989820790690051146549782848823048361326985540600899899964704042704808323842035737968843431567241268952565117)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [170161711725250023999448101722733057550,13470989573612521290281505942024016437256328721,2416716485631858346873209132565,2436495720376259463445486867991,115169990169,4248750463800889492696113747482,19797979189192029207236948254070302,11419108685132677004199642920559865887133570596,84567299621,3119749143249625618192473396774,2535602251470702804849449211431,28558900509164714133691707108660776,2535607095586705459660727424554,28883270503974387380156560709916204,111947453998,36749337333016075900465,33650104151658132510260,2476177510334501825987165656629,305885979580639835958941238,305885979562621034839184951,114094020152,309522350517430315079472697,305894981663805400258057786,113020540475,110873253436,295005647186089369313842749,109799773758,461828554846790343225611839,30506011840789780320504639868671552,1822468994867658184605565195841,29856974723799011120428926998320707,309522350535497504375313988,1328613907380509462449221802106374469064261,24015571418791378817272311907096135,24015403004543193405155310282774088,3723878399419406482655862363721,29856974723800044570495402229896778,3723878398533908730519345534539,372366714822651027402135117,309522645737434884140308046,116241765968,29856974740725743914863152077510225,30506011840787714231125196656088658,2535607095586795566837647447635,85080896313544063617944993504364598868,2505862675569808703868814104149,309522350535497500080346710,305895129976429694563030616,34831632655246777521754,111949289051,2466271563903663596975080740444,2535573241236033231813224601188,10385851611652834860714722671236715,23204334447303388507430738125690476,658865096222756303902391921652823510095470,489630011036498777707058800,32470161148251430590069,454574999821002989960435320,29856974723800339718409370964760185,379620269776376397172643450,36602447773617727247996,304682955638110932312692349,3783299521304906568672933287550,3793203040733890052314860623487,2179007819572186580172700784256,116241962625,3723878398533872701733869459074,29938104371886057809117016161916553,696978714916565614411619260651752140183180,114096772752,2436495720376259463439580763793,19959772940113096557003625862895251,23909826915584906827413,29856974733472189105270564448540310,33649779844097590302360,35420667275173707650714,36601258895891119216284,23909718829193849738910,34684040540910610683552,33059484033738884519586,37192743608169986168491,32321614270791040505517,3783299521305050712447506159282,256314707179050564649096883,37191554706249824999093,3793203037191682791817545258680,32026394321216353146554,165508845783011474051887919428822177467,30506011840789780320504635842139838,30506011840789780536690616122513087,33060384698677232178881,276871759909884331276474052,1911609144309572045044376442567,51428123567027524839839538309020334956521866115608418540885704,51428246145719072950240237724255412428484668229913833196787402,51428246148714055358946552117629298704214257389130645008324299,51427902824808628165432793264714118375671504459912877966661324,51428246193615405322472434512606512302660710732039294498936525,51427902914614251363368162242872430633403580134475925372049102,6277847121326288386620312252416682181619888610096339785423,6277865080258407908755371139295906599305634142195427874512,6277790239317188058546010035452071655705692846287784023761,51427902869707785519728871077151479750765607628657876664620754,51427510547859457323588225717682380280076531235135185067742931,51428123576011376341171120804329765911069276763357855408756436,51428246148714055359060890316147012495753152763008879802226389,421299188604413390376393078089817675595713399874662889800437372630,51427510505950166497885053527875167896520498062697598964504279,51427902869707785519690756128824056175042360358704587650406104,421299188236560575368051515026897419141222210439392042368214800089,421299991901754106715436074633852102732499209874592740777000703710,421299188604413393664459524427651068899883951274246813785454319327,51428123599955156728904781056149482996682582539576447870473952,51428123567027525731896570169070468961290848496236115055122146,3644650234838908650420291540708,32174472690159508330213,34535655966782998517478,33945143970446965806823,34535655962384952006377,29517817271173190391530,31583672463447323907819,24795162540335207421676,29517817253581004347117,30108185121534821668590,309522645737445879256585967,36159672105764133967602,31436639013189729228531,51428221709596941173416615046415946176938063653477582275647220,360275538129070279925765877,355439244482743809409619702,309522350535479910311270135,2505817944724565500779637282552,406215605402765844656953081,406213243949297436000261882,372364058473490014717515515,379621450313938522672109308,257528946796054668970465021,301051014243997462827767550,297422908529495076428683007,297423793973223807016081153,3723878398533908715125376587522,3723878398533908730530352502531,8600633083084024328786146398639876,67796956609947007405797159546214553349,454574852247050402700891911,493256788495342665231177480,493257378863210619048630025,4278463442890525758129441543946,4278468278593876283036271449867,4090253029095270880087980480269,4090301392622498481251604567823,4090301394983969988251246466833,115167762196,115168220949,4248752881947676631531862562583,4248757717651027156438692468505,113023031068,4169524719433412293938318612254,475112864947218479671547680,475123491568991181428037410,106579531556,109798987557,6277802213400281116595207123227038385959032376603855591206,6277802213400281116595207123227038385958888261415779735335,6277802213400281116595207123227038385958636059836646987560,6277802213400281116595207123227038386844512120938933032745,6277802213400281116595207123227038385958527966826239203114,6277802213400281116595207123227038385958780175024722843435,6277802213400281116595207123227038385958816203821741807404,6277802213400281116595207123227042014359840727774839215917,6277802213400281116595207123227038385958527966826239072046,6277802213400281116595207123227038385958527966836440733488,51427755732175102907147936753475898458985614196658593483134769,51427755732175102907147936753475957892196758091058081730697010,51427755762111772186059104964999994185846134787313105091467059,51427755732178026401066216845811223284567584120230118417536820,51427755732175102907147936753475898457774769915660298514601781,6277802213400281116595207123227038385958527966830803588918,51427755732175102907147936753476017313318643789311278499272503,51427755750139150773044348259075408036234344290291704625665848,51427902899642627430911642425201479839945447931800937026590521,51428099059071858264685512293620955079520951130408578675152698,6277856096043270713082574124491051354896081876185592928059,51427755732175102907147936753475938085156129524973682807838524,51427755732175102907147936753475898457775950507281015926167357,30255578934535570724670,34682797512225863112511,4863988760683452226,766318296273038641854927690839420409863077880149612357,766318296273038641854440813972518782661482859220735816,766318296273038641854927690838209565582079585181538123,36602663928806581245772,32470161148247404025678,454574852247070182097590096,2505892906980683546669371758417,295012731564541987458783058,499305107572811463172527955,421296175252259498710149406401239179089506364982202183135062693716,51426750325299057082987050134701228681611494189983954285926232,6277790239317188058546010035452071657181846703350266238812,295012731618624756815861597,51427216218909987964140574258082670892987446128824029166212959,421299991828215283072571308534509846546941697605560882841129359200,2060145022143449308805405611873,30506962616218127946426125511300963,2416735833167861145145346496356,28272707685935907582335897484155753147705242673486042470333246369323030373,37192960029468036306791,286545674791597047582168937,249913038346299138246847887147439757164,3451258266059571739238980553615309625485876861665597784939622231742318,295011698492852656843921264,302267467019816075650635634,696973397598874853089400212353379520747379,2416739461273719753907621894006,229723062631075843718977399,35569592490168375711609,421296577084850274418890403766204352317062753572078110618720442235,80271873916,2179039251643550627919248627581,51426750325299057082976161098959758650780666202546137166288769,6277865081720087952047862302484723717768080334344898779011,2436525944407211570107343935364,455783778066684812883105669,2060145019929785945975989376902,2179001772729533281170834888583,34978377824552296486792,51428123567030448913577193563151861463242027243462318968051594,411048357058066173695498124,287752387290192794472388493,2535534551182082530044854179726,2535534551182082527845830924175,26566049920812311680913,2535592580064181918812093323155,46054019055549272021687671228885910572017546581351264513882357943123515299,2535592580064181927611676497828,277153449070441320806481346283101099943,2535609505025620492623691945898,85080409565402373451361176314947868596,2535573237251068093545686407093,2535573237251068093547565324215,2535573237251068093545686013880,3723869935315049452601081599929,3060335275214119078536250464186,1257869190129599562512445380539,167497819305010603394005205443912570813,2179022326682310212490449524670,696978715322273223973710376501422668945344,28883300214535773545715035251447745,1911592217134001696655494387652,2535573241531253212169137592261,24015403004543045831202720606361542,13203092067130057774983161646336515643766773706,51427510547859457457392696908866119129290840871025354103625675,3723878398533656513547049146316,277153449228916991009379161167478527950,85080896402689043596913945956034844625,291384330143556117121472468,2535534551182082505855598106581,24015571418791378763220315990955991,2535534551182082510253644617688,2416745504574418062178744145881,51427902848755698046914931893456030413221726988917138714302426,20771574454571847336582542303074267,304682365432396758633715676,29856974723800044570495395517994973,24989077562165678022353925388539870,2535534550296548722721964988383,2387020430027524740010880669665,51427510547860553449816223894871033043701068447399927017150434,392916535835196397548017635,421287938664849875624097523645854832837462207613183540777358497766,6277679483068732554079556219868944507410061012553916782569,4120010748181735229525384239082,80427868072397680304756257846635304941,277153449228916991009307096971806906353,36306615475246240864243,82955769844,339717010757789053105084405,33649959783549092665335,84415795537818699746357208496049625083,37783490024808610928637,10304672454428764718536550725425150,2535573237251068082550569998335]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1307861934896478277866531388613497645755470150141111290199800099950488082966523295641787912049279928786326770773847598872725461902249516407765595156331638068914572802406460781411487570143738707944449639331606368814518016456331453804055285938949992083654285628408870712993387378923442138112564217507103515065713755853933005294344028247766026645196554319730607056631400243571606372666206368485737238645360196389769149177025976465110967311971602406138547255579586716642225420587353793742846078898372372138763683769488455770123219200703540150067749171439600184823578714830572808043397351676138023761975279582459098495269040090508042005856692204751211435760142722655856507619049880996984181067151498855464065734535076595464053490883630243599663510227255995979014716856595970942069677889043541861234809522386873698566658572380311346872024057631452986759978258842245847300856198803437009976004439989951672172700782380406684742696170056209080624828081751951133581794297377662554449511776603189877259817162730206513870920345624353889449606631130533405649020112432221087905331698240216087161633797098839066492268594007458651047584540921592275415510268224527914968586036669412919655896653694534926680798021726746689558540362148525736526294514675165821668312472965230623166721235670028315857064368664536022916687219787904985467122284075825222134408656816393123042846451789343579802206515556375639377070933886275435945597560601578160274285470179128792881528812091125216920663180720476088792487444035117171879642083347684966413140029292713512277308142512678135700724653208020960746059383744605678357539471214412855625031052593372310202283654978147434300173135369515365646681480384204099266543977053441601029055322561251447744238041869095999874159860492460510834989741766783509914522886000647135649098235464441797169423626607428825929772223501601421280515741226758335462175745252373680919281877758127493531536650434376683932394605568510486930073237539200094797508967772620495809916708441834322834456922788044217720049212714425054921702166513006839249440195410811335469144832883871968480217463827389465681416290244449239032873312456413985891563573155749538233192598742559965029989766510313679703053240015924515787202041437651814166960544431563870532369123671197589059859081634758338281091783168691483391606678793990665679927505260917386637826299630414692354369457014569607186675626197387775123946104342935621510656481467564335969795671212371774173557299090201518925155658589713522068493992457539524080338042652524505435996610924761156566813860209605200435206552339050589273207479300833470741775122655523440068933083342404602906940823702684475160671393175699732884802254444827630870742862099193629135218444532671290849408502936621280626787663307243052261496121557419216307457928208135417550329875074581437229663367589037906381442262792012007977103864231993938640722135971750668382311909725041112929861705153427833199899836474619618479902174210176090818182560134376412715908283559105479403800194301916530891612627731445797010111393883876443084625669590564142165105142716628874003084463346420697457433837637430811613944076797970512208578159546000160589828710286083733485995520569555113434207089248181281784649248383090279506486111462671528284398331175767497478924095975032307924486534677778641946396007062072473346797542976597756849720181665035930010974477674408854355147684788780870015287800289472717727431381069440207708190329078302022411375160642091769244408124128200402739215260925545823812911444133920089803624638075786477673247162572776783895754283513050424054797451049144980056599654336072780474193391316248921598368173483724967457027855942463125705252542589110017788006524470726601110719357506865723561907199414826738222123740080207510066669382989868643054371256521751879924499283884196496726530206658662812407740222483094734209591759886756439246189980535772990263814231477734055864292969281920335524753087209687114937153864253683300443049410285721126872222411163129659362167395565015702471156848592)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [10304672454427731070294098092791808,4209129124560900398920000542728,32026574447605503367177,1257893376615039338133994117130,309522350535433726526887951,305890702469599640033040400,9898816217095866442381053704083475,309522645737421678457886740,3060328028448395935792596391958,2535534551182082530049686673431,2535534550886862565077272664088,3723985993964926174641591162905,2337458098201018016701543389210,3793181271361012626553894803483,2228553227175809090344280791071,3109858921414632362678089488416,421296576766091197899433000224669606877434274736078870816612456486,357857391305911442713319464,2287986436843855914930518726697,304684283803682037961201708,4107742508908419120,421295371660634732424833419653086463230013749070879867533968840754,295011108088942715088803891,2228552016921805903403476981813,51427510547859456386929703460570999993445480742596772688599094,2139420334093258523610740037687,3451264842251964007728957914243752521191611687717039192290050379651128,421299791034546477982156509720401985379006561469296325056911415353,22068380863841420033864592078936122,696982703249649489134464017534816590239803,295012731672674566862411836,2535592584787124932802786138174,275662537807290264305571907,276876482852898336196401220,36455018197933184129095,6277802208284534742318760410596686763840503890235740166216,766338027080398608758197234777586150902953081241376842,35126023839124121131085,2535592586705766480249178593358,309518217906306051203831889,13955308070362652726132898336479319,3733781917667420008022474758233,37192905966481298561115,14118221077468883868728607644391517,2535573237251032055952574290014,28272653800598168984801635401424396299931863167942965642004247139616856166,58490900147502390790198005455315540071,736385646435851453441022134830014390995975022057887857,259947093583189105867266163,2535573237251068093547833890932,24015403004543931401038843736168565,362693684952231313743911031,309518217906306064357267577,461828554846816746537982075,3451291176753270920036671595365082931957511723801185145368314228545662,29856974740725743986936139279145087,94766930051,2535573237251032055952574421132,2535573237251068093545686407309,2535534550886862549679277381774,29856964820279730287453196325001361,36602375944750834129047,34093618750726335109273,51426750325299057083019717241925638774103978152297405644839068,2535602259293131190786664994975,2535573237251068093545686472864,421299188604440320370402690640665696613806294093744326138175723683,461828407020607583086942373,84415795567535305761764876140239886504,3423140386208716970,37193104124839399692460,85080571794990405781694210867874371763,10304672454430092956116870290118836,51427657673417324843358151489118348575515307897638525485750453,3451268141296627170717122218638268041049093881432576119408954971560121,28272977344648778823426459026378301062947149400048282021681846630472784062,51428123599958080668837965119097141895125574040420310125418688,309521759789204022328334530,222466703393909317098969284,233349840089919731243096261,304676020545159103629891783,298631686324746573507533000,23204334450932379557535878146889930,24340010752750362402902629859858636,2535609505025620494827547695309,696982703330798934589699265315005591984335,32617663014660034664656,51428123614922394996810557841473290609467176952752983906752725,67798741600669224645452894423341996247,257528946742000473762339033,421299991999890700417173033324298799776005620467420637190853433563,309520579431796873013663965,36602664199287515420895,290175846811524091260213473,28485195987994196285666,309522645683402684265076963,631635859755516942799583184777927449516262,309522350535497504375314667,2505891689789857803518000011500,305895129976429699126925549,51426750325299057082954379039387163235258024779669770192853231,2535609513438380717724418382065,3050406367162404153156858976498,3050387024349290319090063022323,411063852395152285389953268,309521760131563356989200630,36306507388855183972600,3451258265255857517822946784413119419517087767685064720098338907920634,90473404667,421299991828215283072080664916223347748340114097435708735079356669,29856974740725743968868964479965443,362686601186334227162306821,309522350373304133230172422,302267762492004611255802119,5040545601560716992998840440027482803316922632,275661652363574724636481801,275657520292902210743572746,51428246193615405456276905703790251151875020367929463534819595,4413800345921788176,2228552016921805903403476588818,164841797301674357781497504141376493846,295005647204103770776639767,30993898944141949232491023618939162,36749301299813494135070,33797732162838648166695,357850307612056555664677161,37783490022612004641068,67797524626382444011397843746247809328,51428221679674157765768192544470068332031788338117858479610162,29856974723800339718400572991772979,24015373314535170207209913720805685,3723878398533818623342425708854,4728307938215592944715457995365783331179534647,288967806633961536579770680,2416692306082340262380816701753,3723878398533602450560311925050,277153205770623905612335743204943075645,10385851600772502340019491095222596,51428221709593652794732620514850106741607735486430967298824517,2535573237250959996159244409160,4090301392622498481252409874761,196735561181581219042491285537764317515,37634835091749663349071,51426750325299057083025164418739192720741042231971107766049106,3050424500459348492647939053908,33797822254624552360279,276871759909884328860096856,51427633057697103485915502217096370888652149776326675509057884,22717170368644487329768272528841054,20284826335851861729320266833140063,304676020346983128644852065,22717170333583424771511195684870499,247857539806734889492552038,3882326258719940343936451811688,227305210955813388692920682,5709682301696517132684382637595283649372756336,35422018535405181606258,2297888753102746234897924626803,233349987663870110350121332,33945143977044304173429,3060255481682175350000681490806,51427731248169064108950320829292764765211278644317559064926583,766318296273038641855333339030280827814890461541472632,6277799224630012594273901192893235409835273980026922768762,6277823172430511090606790210168272208358828241969971763579,51426750325299057083025161759796373797984381640512751248120190,37783417958408547637631,37340443892473248225664,37635411574486292732289,51428221667698613349478774032709074812754564914762558488222082,51426750325299057082954379039387074097530567134216831582378371,276876482798848542256011652,2535607091896852204378498439557,272040041290279719398939014,276872497851709278186281352,51428123599950772223992788347476021387639668938297667463977357,20771713103856247263133541017229710,251485055405562098671163791,3525789856442185959491767671184,2436495720228649453464509323665,2931588307957733810748174932370,3050430545678850488933465332115,1257893376615922043660958734744,421300192769030595561421223539073874763289024291538298562910919065,3525793483957514632296224037274,3723877189607999037300553324955,1049896472307865294177635113372,421296175129671830619428506975487835022343944340828077550604687773,3451282951440342919855129045772173030506796633820079997426195202611614,3050387024349236258299932613023,4090256657200985369275139725729,4090256657200985375872209492388,10304672454429650288379272804374949,10385792154261403704605976006793638,33831970449157917228006705197619623,10385792185696870026159227760056744,33832128924828120053757393903425962,51428270710547248419064783202372248338402571231075156754733483,15091123008167146522075523541244332,10385792185695836269885367168309678,85080896363065285472934564519535352239,80427868161551126159978609706995718576,85080409535713575534448336886492699057,80427868112026271033429461185101339058,80427462463825733600299865420486711731,80427705813114802182217774076443367860,1611705574600837048521209724707844070873525,5621828497991854494834920804307362130373235666668855531446791720606134,2476152119350389041610709866935,658865096222756300276205136945853451868601,1198451699891823006217954695612,51428221667698613349478774032709074812754565419172335298320830,30992789678531565876407685096511935,29856974723800044516414816594991552,2337514925536680037839022496195,309522350283243140362934724,2535607095586705494857716996549,2535602251470612715264715299270,696982703249590076470336095555632694630862,229719520423813146037164495,3109858921414614328486222698961,284121477454383237738666452,461828554846755163417287125,84415795537755828520043395090938599895,84415795537755828520043403888373799384,281713808976377404467911130,204719610611981313057817560680578193883,2535592584787124932802786138588,3109858921414632362679431141853,37340497948865331534302,253902993706008952314097032741160688095,421299991877267112636317357425957146450979995092678714845356661219,6277859095409381444669509340191648911872975938833278605797,2505874764828293120124231490023,421299992196062093134811570290379629367132289884740347309281548776,309521759915322405422930409,430393531643407235837729259,305894244640800547561445869,19797890041790804217986280237177328,3733781915305984529824146790897,620380932233195968019669645228934227162346811483064024058760206847]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 157713833571600997229659049842574036490786331044418011930717675515285507258971566186351664735276355205984463606107954042766766247840460527888027312815079233881282412438097050988793113738451544105523199505027102814597150925367285593411287295107778541327334857824340257773057703675101487144512317006536039150987561661641941546957722869496444306730826506542485424316735913421559788018308620998745933755649102878170345128860819203677488630552105203731183665025253498211508995052849827223521325298913747820965898397681773041199903905279926630451596195258577243879558934451724103041294897499688640858828978699746360888591566972699709524023037892210952422136286464257988014042629512782849977466302706553024421297187792748526769337627765318954872004024758666320039567590972695434536264092795150715259870846260817827083328844436793338901205783139385382048328123877337372010590937909709044563530840635509406893450852932037613985753194681472896340731247876135039492734606288536593968171730959163672612271418715399589241999132919610921836852060141177254783469565999781549055340395253895772800185901462287717082372338451454478261923063447869979664575266319165889003445999748848793258937976690764483352653681269709696618446271210787567273185062132801616530646713538085380004094534462302781313102403113238292914231293722361435925239153393706445872292080670256302449568033369977355662633793517486870615673623239050170591462507204301408854969846760139858659323408757016599076410811405546140655645093667103286313021609477829163862018226705269459065421939622124070941884224354316129961339081472020426194628154693602771680291086036480451223156461666188997953593497627922277875213227684661609965974031067396690638331753016506572149001050181204979965218346056723603538690555986523392051791942065340195605572415478286220382775015793218712341981061596811650229573627984265726081575219669843831904075895618637134401696534878248360168882113495622085300703631827387655253414078386603248814136584796340984672151062524246274361468959653913044105170384142811537345391658537390062365031738728097519016538533445264592350387642205372553687946772815783265928078723509035257994193601754998529573867386672961986195907821115564681377438702996206609169980499955957641864890986858079843380855641610087691765966414915956333101959280463136034058827441094976876618477278863281860867099910743275773670070119934800933030668716094125723949685713264235381170972875058522117272251902672631924439343357780210769942881730709182379539792634314353086792154882646325003580455683904844799482162400466949362300751325254848129427010417291074753586360359158079500379606184239873130708535460902775432610589121772321173217129783673606237012920580835481229822912433656762463589995797126003482512210435500359060407413512466876260007816132545298377553609633347349202789297674460826976628971850723778684358913767473393905501072575721904307287726521263883045622477835816375029806587358684664031206586697613612932442534619032581466167688863592494076613148798440664824504722952697135656518271857548274159032698036067312630761705546359098931051415464578907460021346681589608576305866874618480594922224595050178648225196590403771601194759755185416079580111362381444277033980199963995181754071769071191647174815236578794011563350399826508809773531154675678287581709272744833581607515729365955924846966278553854004142833325626569962308147482539053031879594978874619732486152747373922061827325951323097688974203816359484623157445287651219328729826925966245199907333454235034784710207375976367966107450073357429916550200382196405012039862191375420578323286708231079101693696278982741212523431242725460865781695576899668700328213937516483277596220287753139412208291031635281287663353406065196387549282627589479397714559646536665066365814749031627824521994362265485713721445169357558592433912253983552864880080084143686768583912177402373546354974012437962247857668487148412041064338841414)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [137752239000742619627779823237392694635347325786627,421296577084850274418890403766204352346779359734321120720878606853,51427755732171083554626933754344119396542841695784678829890055,309521760131528175302449673,3451282953047060254824315725372307030416311492637210785254274734791182,1065605694123323202886403400936096342299163153603369490,374785747035486605189782036,461828554846755158048348694,2535607095586795531661597350424,6277799219879061809955018413612134738627284308207032637977,268410017024282097609382428,3783299521305050719057461844510,2505855422014891020492617423400,2505855422014873001692840204841,28272788598688209843095889116702210687337154805991453440073868149649611310,309522645611292308568742447,379621450331966117467986483,2505885649293406934004113480244,85080409585238430070431362307766983225,3733781917667456036819493722684,696978715322243524299593896481140519770686,309522350283243135798516287,305885979580635433348995648,3451282951440391968691902813976708027055105055922798669844154621925953,263573280728146656814144067,631635859755516942799583328910709858900551,270826097595949486737201737,309522645737434879845341770,11419337375486687477512401919047351423740779093,36602663981590120536663,51428221667694593104911630204327698790238776260539245502175833,170161711715346499404511476355532069466,290175255597027805606451803,51428221658716223662022179138571779867880177841803088870283869,2179001772729533281170834496094,4107678716832422496,696978715322273227605948756215245447371361,275666374730057602871630434,32322569069099636365923,3819448340680710757,2387033729982662174168150743655,28272923426401551632179843925152144862051058467783110784515179430089628268,28558900518836120726630953609337453,5709682301696517132684382194459074923416296047,275666375792860923899845233,290175847388020042164214387,33832128924828120053757395245603445,696978713942881184696612296037158119316086,2179039251643496560531780016759,6277859089198757711349921979012800587249790941403049925240,112906711133446840616482313857502608736099880802939,2535592580064181927614629780092,2535592584787088904016773519997,421299188604413393665440784440305160248250345034479134871465007743,304684285785520993186749061,2505817944576991548189960870534,20528056748832210384516832245717643,2436547711122496689609221282444,309522350085040771729627790,51428221709602422295200224218858127452187540949428435242228368,1911606725720009005243801574053,2357271183458718216239377783469,2535602259293131206179828701870,51428221640747060317376766457706652523016736935934885440559872,257529684737870812538510081,276871759909884336914471685,301050276284162521898818310,6277679483068732554071579472581429942217920116664148794119,233350430349677100989061896,3451292827280318876986815383386323452493156858309898355184589690149647,77050190608,279811905220486822755186775288039217938,2535573237251068093545686473491,19960099764746243782605984515332884,309522350535453511024810787,51428221658716223662022179138571779867880177841803074105350948,2535534551182082512453205138215,2535602251470702804853476203313,380830377106427428381629301,421291956132566153776068710238269274821994758384474503643077647289,766335469140295622979836495535188935716573252675804098,421299990822787448727446420048730169180148760727454750350583897029,9244590850184959568498428897983271006695747530014828370932,421300191690042981101186206849775068543178814212755027045694938101,6277859095410139670006259381378461126293993774925998300151,766338757518979617511402453826062547353367478524025851,421299992196062103365546049949050332539688123127939888259407387647]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 5971895219081060609056137535823098957771647553609373138815322072342697476038880689311862275040086255021154192976386049996394810747060632440390878956457027710761313247173753142976544870180800597506738178151022196228720387053854121463989507292521080041684590980725411036601811790297257727240030649682034188773703594382570276335949831815746076916988685666616614387814036409816239827795774709704768425384429327722246685971836533888306864877572518658991273089791292919269997834778333066378804244799457436851945709433527044190446943334234308798372029997071884509575911792981786169163330159070140620974960205421241339456028553833249972880953806591191147026619569662047200071503226918562516693490286044913158222756975643760420797041079616829308609139813132781317589339653354630505130479484403117895019449769883362070669124972826928180591543949612407301881504188989326431483787976249567056325261576939314381636474906169887290018354587192807465446984834058310551372384658169767573633271547421747128867135308581275811397210317590633836403900881865432416974133411461229520737822381581776470225014048584273284402491561691839994899477020774076896088745227970023799446249465277994429957714360103449555639086210634238036132016337667722740584156443538881773987097983379209895176989672956579516962206873614174849905615650092336083252085283772837069117152414489880565439205408084126622999203513140497997467463831524871934487792427826954825746190201932192353798796141675910472884876758350957925925967853411890320020821518665125668780438897876712438795651094961904163497666342898518616621111510618286930599924159425667714996581536938365734866279051963898383840716334650573928796413755482842822017817043988180902720073205615380148658026443250760482812066169989021803132394766843191992905558742684880112459009260072611155318806864395660546165591939054056587236576938318437558116207512680811385085225107863688593486371617888820135586881866027397858301209149286415336089821223323714188635326715137376153146191317993196433518938611904914392428327903177611978022394151703550230573931671452436031127483112591211236370473393126824454821758780518953315500243694511891227381868328659390175090007158234393250303366952226479380679452579411998375393056455342576307361371091227782633371158738200134874590340652197461886173371215535594630562923634678110924849734063018757154232217263466593072634358224160474315267175474204631816973855199271316213695311624741447498637170547998395031201781101521495055176968898696917554777739020186051321250265269028552645189711177091420404123270271800916563524723048727419740157265051110891426104707770770002039872902272263515120498026635656116942994092851971555751054684608804276821851409234445107974248229416616897395544215108770017824136131383908642268830185395027101853208053986476516691426121539370083056422800953171130649411137357525408538364442543446758774825580634229048928514300635279966758631879197742026911470976867431486078898212123742171658794379712598488151067516510568186712097966385159744736338044482954317185795836944536027811701767489368574372190579275140827028755984795155773850454278091768339260585516237509546274500794214314327822616701646698187712)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2535534551182082527852274130001,2535609505025620492630135151698,309521760167611957567560789,305895130102515090966092895,2337496788550188698825826802784,20040902579736923990031048924273764,309522350535444721643166821,309522350535468915193945190,37783489919225695214696,3451282953047182866440206409495732404103069666983690781405448815025351,2535534551182082523448321285320,2535602259293131190792571591881,309522350283243142510419186,19473421015406978902928027141545252,309522350427345129734839627,3451278014323774851713139086661514179535476815944795674958909379222909,421299188334649269449617376900520245555056332362467650448353697152,11419032458559254435516011775027628846067588505,224883374315408254658485658,24015492190628864643013307981307292,51428221706616941475797666973963662733799505987005015450230179,421299991999890700417173033324298799815631790982748952280178138533,309522350283199155333406118,309522349724715414117588391,6277859095409381444669509340191648911872723730639359352233,6277859092851262935722142734467274228911482271327663201711,3451282953449383283092159892789359161769543902730739093901407268674994,421299188310165270352149102555318996247412379176576136276658658739,3050406366572054293003138375093,28272923426401551852883156187274421640223657074798607362924655292905201078,229721881895328937474760119,291384329783294536016403898,469075615591746287521897915,6277859089198757711349921979012800587249790941392849378748,461828554846766162560097726,25317301314020118657693230816836312697151213590189382257624280171407658510651696029135,2179001772729515266772325408208,15165835354228767508129492564037137063589617107,265991427100954323350887892,17039707665120274088873382851348301961787219413,18601070166536049604659561728075665039814696407,6277856096043583016072157355710294916989792174687630171609,2693850619857224027070871641563,309521759915375181712629213,2179039251643928925887216885214,224886916450593578097122784,2505855422015125207673240853985,2535607095586795531653274836450,309522350283243135798517219,421296174957978443015445111756299483175895921252516798493826489833,256319723558434733344595434,301050571432061099081244139,17850679645947489401656219202362862,29856974723800339592247008747101680,3050406367162458202950262365682,28272154980699751883638553952156677350952608506364412042135640054270402036,3109815400085126236027799543285,285341177433676756256202230,421299991975361793394277335553073042688755648690125512656014319095,29856974723799454220597860818656761,24015403058946036005546125238115835,3525789855851890215112350801406,30992789678531565876379095108886015]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 10875759985614274198916989136113593588917057429773585607485402005044900701628940771111108722957078897236097868227008340010888604361230758832655357665432846355438053142044679205965670599225020827913031967966952686078444380584511005800076469868913709845793562403650201831289042763768408333600430122455892697777829618502352701921333397323775537393840693911490932505878691510722848405851778280611777232063848475296214930889042382662257997831216544647275819468773290540033693023677760300920989014927497447405784424048125071538406960755545537788709606727946415727889780911682286631738006315682659587923331187160506697950392676506840169314688896222850880613601151444655397585924774724540029260329027029986702828899027200003381812765975970987001399046556346015915381300729069107142634239609045149731820188533903864284088141891716343293686809542085692353489630294353549200560427987404769862357817452428422420773022060993082714267911484792548302086754195901306987220247583510966051151156937654573909618894544492276909402804014371643989271956211325203378703443337321239062692853981463172330658915461048695342717206607201439143865344724737648402150776299844541620148901315715293553418282461152716150722138102237856988226366572180969808462151333415743099017897016646314035137282065660061941469821862086194419510772242260664040336631543914315259735147112618297548478294367771513676319821745024303286164235754455537769693253082454101397359430137843793008469811211473847609435544563552909997280752053200820957486625680084458875581839310184484854201075347607713307158482767845460432294730222599109808521774970670006564469030859977779791123727655830161948126583313373944652999271535500164069587359452808121018988828692970159154039290186197374344652461119781203011716518163503298580716192929140731537753973594790627492628840273057702564238106282086237079785896330756799011102590829179531801727717972956979046999708642476726946652519655293212952228946861323871077895607874656701925433260971597683047491212447171076079282822673620489952932491768939229478650154953302529165095866516092594907593906554737938094112295902039034780735833133415186115977998639784030751823563881850452761476107142362503449093141415771229126132762726197120224044001338312485149102689377925312505597697609008350655277778216063935699399751923758227346911017633843714752824758413139621512365126254434130367266155581720214488047170863422160590720328757942893751590923475253826887155522413551515924833036990675517897338303815466250401568320492819731771935351004789443613784423546398361848165119083809341871530347073895768182994380783987695161251356431287433895540711413350386263692090173155780465987811931649884627195285616476084309748007389755144427119131583389708781692288518541992009003182912929291669006110216828851734562456505751167870413493705846977159460494908966020869469877734319134212889907575371904580007500340007459246859417248921280579778177937804036698089104914050095261709387436999051562487741664494439827558908206101229827042176559499993665165164347276151193025761461833854544821372478489)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3783299521305122741461758975488,421299992196014209956890716260420879016393628283023988539826413058,19148912316906225125729595191336454,34805823222997214465552374582713864,295010370147117773816503834,75109576449610175839352382375251353116,28272977346295488780473212885584081835157738392460216238481262489697033757,51428221703620860978370553013881078895961920273881820998966814,51428221664707283758207264639519366992166693263952756532878880,11285462132876777697620708247012825452969532964,28272411108421014409438385559472769697017790667561184956392092281308585511,51428221700625149246120489793833180179442193771236166169042473,309522350283229941658983980,421299991828203300219933170500181375755671833630067679461450751535,3525783811222792113366019251774,28883349732136901950712539292802623,1257893375287558382342231793217,84415795567535306647334745246839348804,696978715322243524299593896481138640723525,51427755738157394261134312107712139894002578978198944474242662,502931885031655349085838951,421299991877282078777968391586278782896378599497673480200810438508,1897366487754936764655166624149625001284688230007617752362969151896946309200125822,90620149334093705868120192537509948270915289096066,38483164272887568969729382837297772605712532966926872369381177827588839103539277859969516657566267620534347145150,90619881638034383242378707468393613511831398686659,4697651889327300517372199582144279440486383763967070945844729107786514012199274634234387290091016563949346815]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 553900197821862850303823274215452819840990267928536488879756274675012355617822942841453892633223665936031655297539618544725171191377986678409370676704562423825936673430051787253877584769564768603898090768974558797424758902638610012520502916910342701208714491259496666404148476636696753772979267027719922206455965911675590100771130231241202775964400761132552079936516698206808570841268879641012814001664649324837943773723846940839379788928550042405661000998385898619724646027383023970647075631879538038751936365842219649900215374285913091394032876436502290697548179383067526637540277301284509276289955480857046324240761905852552137129705898589252922064343851439534663176004305608390074719792473917609538737387683987964596679330697433691252054524635137691883403654522398747538671866700399217122215699988979079039626676908987302173503812482376740358987824379367560299564423268043727329147569525291685739475289749190790477990950464123652087148336451596626664465643451383697427038459405894017095758787649547027660648798159795200878899647002244265241391762811227087842913021611133106543031150046785521075973717843403666643244840909947936780337654498228613635017228025980219389643518107208552217343461252358960257379175486508189466403010874205389054437081422834153135269531105931240744161184496030565369898837087051976849393345056056024495426432541938081295631235777257644674108399159335154299372363386129352072880007094194367713645789087433992804966410348638470137156409905583657434443950823279772175644970102481986275747015012062758064139724222940975511887948417410967825476657001147311959217469270491580699076678410893424841192035857419315250177625401092825369579337284570488991965644804518333640388085473231077060537097990226957094667202161705853707698639408883961146910736219312898084410579544427535916338420532663804348979287661169241462597680807771304148168483790691607549024004834125120519651810662149348323102723444558693673451450359460581795292430482754274384892565572069158705332490470565777657959296863539101626030144189038296310398609798981871245740879983247186685318794740938986989027690454320494002131038021557690231508054341688133929972897221556035500126097341244136519226761603594388153680361005884730442887721788533906119792172614291287591552330557837147959885999659355104201408627081297468283574502213057888130774036746229519674845911246926390898519972463022241089968413215375716109797027578740537745644371687682488622516701410772020029797983348281305334265670757664505179874442313345337769185066378023277116695260883827192597329880764759241869801446249230984075647716950254666723342298937376584116057330135725141147941415117839972743560007160192211418658798855260436415020666447900367110575247967318996750606720362749971432589943146832266789346868044158726190767354938650398845601554007172778436808944001465033379225131251574186088660754971609745916788062683716181532791451322891958457484008)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3783299521305104727055732285513,1911606725719900918852208074850,140912772146009087018067115576390557855,2535573237251032053753551036579,3451291179967637466990836295957465317311535020932253093028294366109884,2535534550886844535281304903884,2535602251470702804849180713252,3451289533056739598935620262700904286115147005397693021849850530275630,6277859089928259661060336898129235251931849517612534112584,51428172615864298608054963670781656597374419586634178333286731,28272154980699751883638553952156677348297398037085914097988116512543744337,28272154980699751883638553952156677348296748940536923619902876901240349010,78947109103705966018552959365326248954553179153171771727946067,81960117936691572785194138288465928834291903082371113978995028,78143640081576470880781978319155667653301670972136980995154261,78947109103705966018552959365326248954562772469028377412804950,82160985192223946569636883550008574159597585140737357398548823,28272154980699751883638553952156677350956178547214239973800972305823834456,28272154980699751883638553952156677350957152221729553744566943768025178457,28272154980699751883638553952156677348297316956972359192557985748459069786,177062614943455826872344629714567002368936012970669761907099923621785840652924813442163035,165508845783010271029999256279255359843,56375556011562765328745,3723877189607782855722345996652,6277859089928259661060336898059904563478916232015261245866,295006385145924310243320235,290168910709783553533026733,3451258260233685677060074084089587123425481546863055692235188812128686,231610462926665214916654851313461048866094953028337685998067401698729123586486,299840317266700586930938296,421299992196059115692206609676987518450562543557981056200309252549,24015492194255641885658020816921030,421299991999887698127211527974628804287970808756237465587708895699,421299991877159347350784244691401316943792684482377180376714224099,92451041059385403748344024953445426553611810546151,168167463479202968824707484526386618856,1897366486870879594533671474501572235802288577707431731867268215085548852707893759]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 15630695207968031648271052876416005021923917676571542996265562738263299817790051071422930891724681630489204672295208224588706448372973965539110563583194705908030182124440459426115784938881408826191329476347388431482946144048243213331995580025523450790113683269334218181897410027982553960575919786133657493851023099036498693925780245405416994306637912426573079304806935751050073594044288393713686581458308427405600847791632618756007630812740919019605448620710014144859836023927625941067333770485298010858263765271852988991008918700925777083580657029681471030690409826195104324684581322708180739398709715484823315360166729018124607421433188954041869727589216095608405646796046050322447607283402282349947225068202252890663235148206116057284972885001425232019665906681779958557205164597550831686856338764717315852517683682213536024591054277380655083893024101368611698031068709841833096014621483479640634992124377755355266739065028454338618987739163031747927878462402258634080845191802520338990087695113604291875443833427716606914519866550279004309531047622470401964192109613513357482326773443557200858991153854562755798829258968144178094012663674250386047404471351957171736576569751801325655201535054604576554517570858706826252299286952654678063260461679029857248243789244164208072337502419852438242805960572112225262436819876643992830420277809335170466719486418025839582593367267006569871148355314783301676655322387936399841609095832509487005559157367508624548505503871030872321431498003552870523710674474636245780041189433971359440956635747570167615510615134814997079259433942830751875936661926617487777409078775547803983646409532627556961395093655908862112815696616050199347872758541780642258337520014681627180616654143893000978274844112150404596503771538934321605270847587015891228472506327062659385281208056981037009084408479062582539598357131269087087959324571797687413680834799955872812709701971065321963081251602784185085727341218243102779974025920116159290695929706352928073577031107312500856459860868190627499027244030560720952626622751452835984262746956884370445641275037532794862302055413095789221551861800629121152704874929573834961564436800753420780156405967157006642883889973590472251482349614052639303319669565041265848075724751869022765419172784238327765614193578500966334618639574457953548065979916441315686491466833585346068500604282121123152415034451512099065420101923144736614915870368773333961956643877022775034804404644446331679521052640588746155956642216615596754650997409007859426401780661920140420889619132631850475782657979161130510794168443201589800242076321827000149340857139287237243337339759010476118343526069298207274715002928159862223239285943732489618187212322253409889143711202546076889929612877489181757821015093051469802500757891959040062282573114233892121988769358593542689143609198764007086342914139364969609060948438017807672947968094146372000349742544620927331765790440396850640886401071821111189082636260824645838118354810417301025870185105544)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [766340220938508259406779406501453193784047391602942489,305886717522460378378936858,6277859089198757711349921979012800587250151235977825526300,3525799527258447132141183705629,28558900489821458171881489800274466,2139382853850607218198875578916,2228553225847157128277437030949,35421784130496558309927,2535534550886862549679277122089,5709649635920062369688077963029934654043497002,2466273990020326920764349260331,2179005401720583399504190251565,309522350427382523064328756,304685909207077049893528118,51427657673417325735415183349168482580284290278266221999989303,227305210955793597484278328,233350430349677102063460921,28558900509164714169720502517015099,696973397598874853084086703286658026480190,29856974723800044570495393638949439,2337464144601003520923533877824,2535534551182082530045391184449,25070177493645528747703277883793986,304682955638128525574447691,392915059933536515078496844,36601583168238294180433,1604554069186609504696944337490,304675872592813961407406676,10304662541230549940045854631141974,2416744297419774144190507033177,227305063381841007807865434,3525793483219698919139366249052,75109576449610175839352366977792909924,36749301304219057398393,36749301304219057398394,301050276284162521898295964,297422908529473087269970589,1897312203586702273992843542331944967037258353757394602362536691892726895573344926,30992789678531565876379096182629023,279288873571240062810694304,309521760167611957566513828,275662536672268804435387045,275657519067782373536703142,249913362488490010363574226686024393393,28272154980699751883638553952156677360926605539407908486708528944896942770,766338757518990507876615407607973870629028954679583417,421299188530736861124917587824870494043146980834470098961974993594,2535592584787088897419703755453,2535602251470738844647759028929,2387027685648892163385697051331,28485105777428551967432,421300393734365838165983836755369688796329205786218977710363157199,766340219555862057097880771726238660879848978232156880,766340221161515711392085637916810376510531006662746833,766340220626297826627350682519953137966970330519216850,766340220893906769009718160218381757238750668590981843,309522350517430324744299221,305885979562621032960139990,305885979580635435764916951,6277859074216894041410114826329253999709283535223143047897,309522645737428272843039450,2535602256193159359715667911387,499298908349729660140626652,305890112173789270858408669,51428123608937181843925877006873188506866497196576297297683166,309521760167592156693439199,2535609513881066546688106078944,2535592584786602458078922711777,461828407164722774384026338,454574852247034997724979939,6277865080991121192998293293234204158871768707835920425700,1257883702847082958498436784869,2931588309728621241824291496679,3525799527848742913905338262248,3644649025912980940604503007977,10385792179652536075982462998848234,253902993706008952314097039338230457067,10385792185695245847936828789334764,20203696703488673520364641367892717,3451190793542450181108221917987875652868334721319389204638704259605230,71786750255154611560057517348058440431,84415795567515961472821514555293180656,1393962081968589779969775624883709890110193,2519867467297602304784335400823024942387992128579404423141085545244980016624902898,3090490883059096515831693214945838952288966502708664826370151388057216851185443571,6277847119135150967883884406268247436118479298519169802996,6277859074216894041410115475415892220745440747125724193525,51428123584991573820773209741151001611767059389083871551464183,1257893376614931234149139489529,9817854989305323991041999526208251,9817855000189346382991518945813245,1677063053379229767276344786160185313633023,421299188604440332062638807630239399218720577802865111934086456067,20771574454571847300544949191090965,3451268139689615560681475169011733686333723934765515328578629829698327,1911606724539273262742586663704,2535592580064181927614629716761,10884026937243897532069148304969246812118623004,3525783811222792113367361430310,231610684375726381676265800578860174581908340704961153855963132670364722963239,309522645611318701143827241,29856974723800044444341829394277162,70000301088118671423816181796833543105887693065865988978478672236521178717593882084558476425393644335,19797979183146072394007623774642992,290164629966042624360227633,231605493601892367430767033976067500897155275525209796222459197920206678860594,29856974740725743986942751649833779,309522350535431527503635434,3451289533056616990307768828644968465706984280742896813132864745153515,51428098936341526716122991989527096584196296933147896972616686,309522350427358332196889584,3451289535065779992095069409566122575880420700377239776025302095143923,15543226267688883458679874464851545346432601616605192272255998612696180652300710487039]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 45989917454433942336255836376765768683160946197334573623015062503300061686039187015665647084292179948638117492441295292534123917430304961664881317864429319731713871914582278947004365085153246769179306600038390887241683035076909743842666000841196183427862621489754671984791116171031834811417418901977607813596886157076230550069376023518842989467874163270657859170718069318341475460442837611401940803431961196146382676168980176161670755773213417533295860380683337761555673914804516542326659913975584781795340433319517475569093473769974764567484173889773286645359101892835101837229170267586467440806220844699091505246523094619981586212633408003431058064027996023661496015823798783651801484657933724858120747784270491840354716587486975300170685131580718534592951715805420764276329583981941851921128426246811356498647140965199806553906997578475075911984401090842074941315105743939179453691342612659387557801131427661042229577131178741775310688468388210435839927363193718556357343049654756108851876047988845277749050579532735995959804769117677847839547186076304402043200540232735996679584959746605265787433897815604588067011363229760135208902689913199399292372336811539750518876120345373927158556258980436808238755032482921533878891990106608681011352781135771518627912067563802402921054966210116590574834337598139723082756036824590087521735845293710318141401420984755151395497312213402495858390977695076273112527059061284125897513230940659333341494893182529643649225273236807402040492274425722258108188826580767040628898261083768074732965809574350752277536585022382128721118863593408446746752421806457359769568674202323266909273680935391731007205823714320186581255680671060098343243696681238712653517199545772206713801753618216859755842600372093363373260452082247782141506202048856618049602257854782493101985682027293146770337303677353793776897699046578821258408421076498528442930047074469802593596183548058171668391691591324485355821293239215848050798316457862824220792751198896567306465345221144852389149719874578957082024579164498033931307845564833262839163122517693722970146789489313487338236994765681584373342967391186664462778873816094563762044462437488758595735275361628254844588923986830421614490587527656309067348809211361891053549191864426528031352310966644904302662969528952295357025117107889088161058601587132473129608980622467106468383200911790972971468374860462933443759831901318366037294481031578505770512815412339973823990998769098791602787710708817121031809446201321670265199808809700024562955779461243094446056703185158062000889857400875774844366667704937957918990468474508912026774505384491440174217103204349296583150836921424348730571082247144295701744778704399448272234111033724601271604479712186045504265750782139401608716255707650868492883149507570883972051089156470473112927147091369165349019950523155058176398040910974146888490228852241371588851016789686759331518671294074439550946686086813012815398277294361611797879664820849932688319136785996875531522700879695933798258014515556831061162937779775881627455466564169719413535570131079954341469265010586462097317759396607114829340319726753431582358861157005819831027085150729184925007181473408663925577184967046500628503694100041933080509366948283240723752046250810794943770440510004370721986876590553987535650460612614864638652675174404570361702463900931723752887570114686526059203860501552727969)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [85080409535711157093089782210996249635,51428221616810952099598914204148207654389109406084864134128677,51428197147769959495257040299156640413853879966926809693725734,229721881895267338248496167,51428221610815506784839874692814057510572654011685583459755056,421299992196059114960563761203594834423052652215981621724214240306,421299992196041145066691315468477562217590405650348562670062707767,766338757518979617511402533054225357306048826056156217,6277847114749218780974550866567775594089323251347284599874,93544713900517412335796699365504727626069302355011,3451289535869347111909073836669773673533063939218746024254773380031559,85080409486188720408187519901994624073,6277865078067270490018943293147456136440404267131898995787,303474179122051077823407180,295011107998866309462500429,207957673241447123949757519,28272788620083786433382215140405664965813564277273325200794863355269784656,421299188653444271506108206827588730329081636307173699645785547857,51428123599943464492787791482528027530272550943884028086101076,421299188604404414198399763360121625460271742431374047735910278231,276871759909884330202276952,299849023751484437014291547,207957674394377424649626716,2456268906358843221425735902302,249913362983767579536031009564485493858,20122418451814353668154111840003183,24502408619624691962260516243973236,309521760131525973862294646,299841055262329005497689209,290167877674017455007474811,151546921076557315087465407751392011390,2476177510334664072121983542399,29856964820279730287453195519698048,15254075620891415865506705872921730,204719610611981313057763510885563376771,231605493601892367430767033976067500771912753196616465885991926064828467258501,301050276302181319259104395,290168762757412023031866508,421299188408250972741246010606530851539271985101919541092670547088,1911609144309572045044108010641,256314706512429849202959506,165507384894864844945265952432606913685,2535592580064181918811824891030,275657520292891219922822295,2535592584786602444881293976729,85080896363065285325252525538802050203,74375069377155483995670570002822747180632554015188743730245809119691791901924657428852646036424041632,1257883703437594990024479646884,696982703330749425451641064552421783807148,3783299521305122776650426033326,24339961177118580614634365438305455,5709682303027043301730011855023843929941484722,309522645683363088960824500,309522350157131355680285877,3451289535869101879692711777352062795359843044402547766736306916598966,3451289533659562068835868282598715621575396058934541109741478917481655,696982703006230871793214283726070234621114,304671740017731695132583099,421299990822787448727446420048730737196563643676074968562298823881,2535534550886844497897369412810,84415389364680805607074517873792263372,51426750325299057082954379039387074101157049355076927855535309,2030458638093624928917679940815,309522350535479910310225105,4558181610442859731,766340219020616948414320607979991080932741559755252954,25475964284228668315058909844972763,2139403409131369572242070611164,301058836564314606005331165,75109576449606548619117630926098932962,421299991999890700417173033324298799894859953497013289875869574372,421299992220605984569734487850710325234141099428230150690096588009,3723878398533872699523302991082,309522350157098365767034091,309522349724715409822098669,2535607088944868643863924450543,20771713137710892668909009312326896,309522350373271147880817906,421299991999758990620055353359404059360789329041624057743630705911,309522350373323932762285305,2535609513881066520299827012858,249914985735011542757934248636183782653,4732914993659084341961743387427037824045148322909612680451,29856974723799011120373950611498244,30506011848043778176238358417941765,297423793991242609478182150,3723878398533656513543022617878,3723878398533818643129607955736,766340949771435613865779838589938240633454021265630623,355440572648317116497339808,7356864657108652269365480748969000631875487073963955332515,3525789855851890149130914538917,29856974723799454148540266781779367,197400175209253154515704488907918058925,4090286880789503892528610878894,299844891680778949317240239,85080896313541645766305691673683797425,3451278014324093682622463795860591128453293741551596840749160014849458,309521759789182032632653235,308304569089632041884657076,309522645737386494085801397,2535592584787088871020418606518,279289906697023172663289272,17363624512054903728274786174641594,51428221709607171684877931366843411598147846840025188983416253,421299991999854782552933989054181026057182955611257888082001962430,51428221631767594257615698928263203007287579780126621671138769,6277775265867002938113174003302941417897678555115754399186,2535573241531235180188105876950,309521760167556972321351129,2535607095586435243683085198811,309518217960358054099690973,59462985421839665493879658722787771367925036074886338265785827,2535607091896960308352077571556,2535607091896852204368834635237,37783417923224175551975,2535534550886862547481059173864,51428123552052978840728763994053465387499828180822801920599546,20771653671854029098252486179169788,421299992073447495781010310165403082828757686102319459193024980479]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 812604123141692814969555026072202983492881085814147605737101514270458313754290754714112679344711438080392605390726697916520518547449110724286083732381622494183343312123452602173593126858728536012031484658959573191936191460782802360739501246206043496814931658888428729793340140022096491418817729420268651327458595226966994676938736689215451978226701945050800005660122822766089842363172799092292475027044995834763864323925778175001321536400295361552063498739693559871235326318311080943058277363316801185300941727475859853159706778959046949147550346333258313160685496573098203311508873839201016684971993770493392596880841918544668374931391471653291776672882496605311149619889818620780602931389872835597525942061332328489265009195776769813160770656990680082308945704511024323439351672509816761236451353245925396701736288627694041119582232626449120764271231607966753359518460789044911178336053309630853751151294357685674368004729646313790307506461531683827381458422383084138103608175105317919472040821966038467043919441587697441103483501875135080342922313568372930790640761651370035490320359035126968297373654041657833556398973643524850632855432179386277513916152192501037475635495750002173673093644811774299951233093101479486162128756417144239109961210771533808432084704317358005758336653766723732174154512529541063340383771051772019193009442830134514212029568198444365919620772131583759643473359787239072396809318436906614456497635599377851438019599987282223121979061513737164890016989041282479527401513041591837217762270121567496539245040094181963812228429546807548109753130206373335775333256372243434650011096493832383172348000041502489591741557198147139684569738018876138781254748082919878175695074091581391688259757360515795755403330304070379529886785297099426118719713793158831666573241222668321195972244104323995500001090612074977049579404953519051040558164465866915958127516366581750154225800772690538928037145156287338117732718611503614944152747590650628233598246226287172566538741283236793631215351352793989186879803525801186471217864512322680527939266019302884212514479228863864897404567662172975050517041545004778241484042264408523950333369439315186834762977186983305015679137070553713167353259381834705931329336266632041070466981973866625111113232427440475516384583393656260487328837836637131169462810804389178250808419296076841572905215617538422060867057922021139230045894537440912937204327080411206289008053399022843687765919906907167334293714000948675487667623685712912162147970196474244484168731413007268652021690677417296355207671977269040262010408566011502568506173627674387916034867998509380104074118945963373352573220186165951499434287811212342858007304919387784786072872051371816748275719415710800461434855086958546076873391696339241630730300996234843168337206772989648511167260623599527801293382358801379416780136977876645325388507636740458084120777024777732852214573159103175905455756495781371323128636282389083297776107286079598326372754931600595832608899816961929644594317862825000038920149956950647895528983621582305189195040154902525352025739063175845694414438354006329815831000798127312108451768583779429926430205365941223920149891803597500108764170174843899183142213348212403978419844741132544860458305601630921050576868785108262757819326229391339124263865014604147008889050575091919814532967642597174076779639364841)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2535573237251032055954453538375,20771693316163154681712055216023112,279290349400862145136535122,276872497725597485986129555,20771574454571847336571547723540116,766329988509155632093893221813545935372207344542066449,51428221703620860978370553013881118523341951591514489287386898,1355848463355920025909220346250006740281108,696982703330798934589404045295049274861334,2535534550886862547480253867807,51428123456270180570344731039991494315721321552372146099234598,766318296273038641855495637934493171675026497008346963,766340952447552261608279695165755379752518544170198878,257529684737875211390461791,2535592580064181927608186349408,658865096222845454934085231954108244076386,3723878398533908723921470138211,84415795567515961472821507958223415140,2060145019929785963570591344485,309521760077513567076329319,309522645737366701533472616,3723869934872201469844639754092,205376111140952779758549567686084011891,766318296273038641854765431563800122031063936617719747,2535592580064181927607917914052,19960000754931576289883107172820936,3119756401822760345730691180489,2535609512109260299920655525834,766318296273038641854765431561378138321162167328745425,51428221688653257335055443502827631230286318116463170131634134,85080896155065975120181635654026569689,70000468035449592895327703225540317837329862057710598062233910820677352056210796350857074917338228722,127329988175514074908571419503988311090462291085583874212704474747940420475193482190039039]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1353811528938207002762470600616003944674005626834984203257792908786635611303502360875520671623621387900772725353817769931729442231439525237879062805720123747403771794382396654760979110169821931544691504635623849777032285368637742256110957322099207203580431889760646540908297722031367505950934258015770291861945049084616937804911176206258806115858657036977153735159624497637827249651713899200119356719481592710236913473691819176037490288254747132329189708990002480103882554276084559855096834972763858528093956467794366437276493127997133436807435329463673256376121790329797990734389629540262667591545766134451469367831656063071213746917593559158767127477453302241776657984915802877176029987866975391514588772663863617919977185119271267100194900143132366989254213560510922192623475990893271385486073531177363378383270026786026854502947507859952646331472467386076367592727965846797074306735208957388161079171149106823574197129480926123790385170902276323862268290361842576058297954664161975613865504001051489607508298849799214486269013077315308773252936647736482642104162614123597279299065908750937590540717480685529547880496324719555690857562175752968548187996704870837006656072981368951951295632123884461437470802003720241141464033078172451843378593598236721390731142059395497818405834061591462105315172656356262745665942629103412257048610616722785254874890301060757655756637277049165629789822113364707645706511533713183858553586741076052549442674891559951233396214929440276233275708196799372174819743913600987458021762834156688045331712188063289814879303358435153445203893081800981969723028241813219589664931471790574397806908633483381679862991104665918161526530151973850272117450985831474895324719970345199598715030016897509132313747356131033897947574879988450059255949584385272599202209934398875453525821270414546308606438071238502165102426288126690307272638395225789256265596699760112684660774421581120022780281234800441925841801390578602195697906567130654889962323386989855363009958774770013202274275919029371651355922100123126032980942678789121439306783141737410278588528835380042119558754571198393050213249102750947876644577041577392828372044985685291183595826774239429143930655372450599782175964886461866191609026987419831777853994185267066656786095619530052338666929292466513027414614808522251540934124163050383018115856741038821443287307486855683608002322071656820262844445103726989843413305230155313293072820538005697253649095713501450980687579207360549332638564079527154979096394739252969861577047931412625268912141846817552244986857687038133223936941058355817572701887791351186848395006742211707888563709590004593147144982240907579031078922380355772448172274166585968131255877412811200398828291529613365736696640592122655986298548680608623410959080552307235222741454832555985691527095075687976060593287707291693921753229073956624135607367278074960663306865837944562733318550724498438683224137817182)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [93544713900517412335786795844894756240116927473745,3451287879315717458768832873507630626175691334281631357798788152567891,2047298245255517245697725011632884347086933,304684728399063645894781015,379621450331966111025309787,18422353867429172723648597384252500375158007900,34156647478486546852604745595627613,421287938664849875623562256757103757170418718011892805487098636389,304684726615644791331661926,2535534550886844497897372559464,51428221667698613349478774032709074812754565022855568089720938,1257893376615039338133457250479,3451289536471703619350703576157564981340910378305818757739077921188022,93547479546840284233784701888876986564194044127428,6277859074216894041410114420591930243847327586324084730139,4199238910695999567118928193820,51426750325299057082954379039387074089067791158930636108179743,766340220626297826627350682513906885014980124376082728,6277859074216894041410114420572086935001397280829933332904,51428221679658079909674725750906713703969312007638604092516863]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 853263049859497259396812208179634589055949236612805034292149010515658911440532928799141797834643405447141656329222628131656091898021737312986800840134977584960452012656427331685273064487889617110840303089464995380781536894493825920225576387146888220879318375665757691846953073052670511575838070527771784662474036664086887624580387511947888309222357204404666943115156689193897372632478559889150496924195620253438441500138752386435291633849772800480685599484617345413971297294196135207535748677388766558330505755784026704001439479083714814783186915595773051928972124553663129628432952033288678802036057131502631124639583698950044234356413094915928306532303007115286961630229904408574829551903490041474985274506410251328349587712933571445227268492028081009472060468955381519699241602122954828883477880860466977972955749484545926519727059632351545453784114206695691171046588760307953472930243261810501013802914625515089587597395436470588341436015492483132804330059717023078652234254929080746157362941939722533188095447276760634986703029637138121069133553702715304685622894165172544415472409585791475035228955282279502619988138420856571954405327035895643588833823014497266010010163754940592078465649245853500521365136918640808992965998289114653192049247040048588302948948608424011077336426115656138476510531770652627503412470829270092096720603358168620948423549226370786473586126994074907971773892868800936780933764229236746124672921238146581051967046235664257262166299812848988869015865407128439495202819461276613534043731214313671680135261372888276446145347392259096196605952125600642789819180297628932588989672619323968833725730389134069184235518017998071181919222446473444000943662085267024768839050035472012666792927824301759713442835486237461579687388264886908453492610112916086236470959715603207091095890455186869218271546471037571727589555199103287741611623460011502211460988376635703311589534911287243455677184176039675068094482225160555871033080592106496422786042789002902694493085138115427237056844290024680475398473061718220860291598177965190820763284624775627429287442587226382535903930862439943420198322429189687621868680755519416014912711607822898931799317067436050029158794500716803630773907929040294873776886246286308234002194776587048060606406860051917030651694345318379516433304218294427630387398421042807022340060238254221693919077707375056732528948796144902654390018990508791563294454234519268354432526199923248533689038516573961192442405666844636441641823943917568831247695698583335221166426942123476581004980034597853059922901605364066729923509497390880011969596827487109121172588988659562909707061952666935091113685378682781936401926797002890006302155657323384337601417920044643489415248102259083576734952522619848039085161329782611279272534165909345109625684019884985064707704590464302625042572107654172565147394898923216)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [51428221631777460508743057398063126663734652012410725547158024,2535602251470738844640778955273,93544713900517412335747170883305247539657583143517,766318296362252513679363813858288683436799134235142750,51428246145717610511944384564225828457020901526413358923033195,11419032458559254435516011775027628846067460810,2535609513289851920640214313676,3451292825471924946255008750662002045285760379148502760940178091846351,309522350535433719815776976,766340220938508259406779406495406940832057185459808981,6277859074216894041410114420572086935001253156861871696599,3109852876785516261938224769836,372367009952535209028397870,93544713900517412335747168461026335682925738371908,24096701077766579878466458955328326,766318296273038641854440804032727741554239679537392630,51428123456270180570344722399116798551742514099530669076294655]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2240696723147000330369747421447702202800276854136710667690816890459096023060299044562322691573816524464911450427316626738736115270156767087295625555209505142993495310078798460320339325997624001071182625055537137779360258049797420861351106885181189472102139840863562926943903072747078098868339931156330324497030588329882932812993243112159497008314347112040756913134507327151684632367716954347058099599633093111973209368164661846313659163736055128472153226822656254057584033433143312289621348145796381425867232500061757289932086784800872086559511784372385184043445564469639821827046374526755704966358737724610540847136147915198298511518244100945899280028723732197211909103657751575740810831948811656814652738783283502642618105832534821351292713560954975513231865733278488615021089273490296526501703764444499762700790328570874236433891524964153601731300327749539949153928025423410890961258215500709471539538213487285842215446764674289441775200601595286393221762693193504738497480339348679521236018703771828396047599781662425515324292988875338470571945679470743503605385111707220545775460716596856518592619007191960991064455075846302608447141452503286566301021936237148872731904702034031484431932448370813167724345287252480033089215681146086199907484279771393234312804800384482224743187797867408526847644282871429204597316085185145230003331777888226053152374352862265421468740649395738162348168192304440350233934713514488238056230685128015828474455197867212640571558837317698721332597690036404096449324313593032626901519979080075250403939577357215140733273561433559916203674749822809975500824518772874572148617261746961568913119608526464483796651661805693807585871483791804893744882369870034346952522590376879062899070249060503171713186431094053794168969672038232989726453899880061715651312615271333938986890136380047313645825594631769787268686599323650547495894831492331014098653140710055977249710623407618032322308401448383563698912636145654609308524709991761348580454248453279209499799206676327051608412403343184075655152661011331197278853157368849316496031734396379557198551268166427022006468111371265078410895881567200411764914399437129236088879743778713562313504804088426056404908298565817730605118673731545488540601737836614110781864646537015252522318059362923450058861121538233524845250955333878038357782517505402870821197681347128562448377544316249763609653083043809135769169685964378623938046927487582418818320764951414556044945892798471323678062469921108451555466772640462532684347760654815650613917458239295953888519015115279946728472305790550766026727987022106558951295845375580431354929341202906716875031458689065148168668964700114031606629425459439024736497151326661243354601501879070052947070478403502442362309644544334195119933089793122659046981183312434253070121450052554100942681300243366334396412390749629121625518820562009025190948385520368525637)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [290177175950145438522715145,6277679483068732554080219941411103843877739088394950323210,51427804697197680465462189180902225819182112008783748272532491,51427804697197680465462189180902225810717122514287319550569484,304684728561435147316407309,290168320431994189867559950,33650104151658129173519,275659882268902548737272848,217631442927400348351376401,30107680711777067641874,6277811183731241982383291452503218886807851823473613909011,6277679483068732554080219941411111100974431638322232470548,6277823172431001707001157883877379947907874515716960201749,766335834515704955705566086070478371919496964237208598,766318296273038641855171079753453532912882547177073687,766318296273038641855171149091395687797369938566753304,6277811183731241982383290722306752920637127276306768374809,6277823172429931271231628413966586233430787394364673141786,6277823172431269315943540251355078376527146296055031966747,6277811199078837873579000500189387919759235984489601870876,766340219555862057097880771720192407927858772089023517,766322681000968977579302163762000551625937912363002910,766318296273038641854440804049654031662891112095591455,6277805197420535475004938327980581439419547891681010691104,766340221161515711392085637910764123558540800519613473,6277811183731241982383291452503209213040111665005393652770,766318296273038641854440804054490915532970346205719587,766340220893906769009718160212335504286760462447848484,6277787238488415952869878873134460952972234162717855099941,6277805197420535475004938003432311175420873908781537602598,6277679483068732559526067040092386575364108834443674037288,9637098279260982179999140547525176874335104877096163486764,37192960029468032150574,6277823172430511090606790210168266162105876251763828632623,6277823168044891125020601312195088631801413617995857833008,37192905966481294404657,6277787238488415952869879441071640416161855159838470089780,51427412378339218797914444126339886865407060982340779110607925,204719610057316475021718918139340958774,35422018535405177449527,6277679483068732559526068094856914125994347786218167905336,6277859074216894041410115475366361316562737101531426106425,766318296273038642520271924814341264339448202737790010,51427927425548456892745475066034136409414863315009537880403003,421296577084775439688740274551164998244628557768153406600851532860,51427927392623748006954894124579156267922216414111601293306941,3451190793542450181108221917987875653192457093062062016862260748758078,6277859074216894041410114420572086935001018857515761577023,766318296273038641855008820476625500141111686578089024,51427780285031754025844245959886903065026120005610841994210370,6277808190575888728694114241150311997965515789116433017923,766331450010792962996811514630061480202606793211554884,6277823156352744211011821651101668179847258934124488207429,6277823168044891114130236180469996055887158981540984433734,34978377824552023927879,151546921036939606610116493107076181064,51428221616810952099598914204148158127115688171660491913210953,51428221610815506784839874692814007979668471307921256401382474,15253956775020424180203468629650507,204719610057316474578943006178592566348,1355848463355920025909220346241205811981391,304684285785520993182592080,28272842544907407399098288702854613966403100185593827399213765083901766738,11419032458559254435516011775027628856269122650,36602159508052907961436,421299992245039103315200581563920643546375156717426384338003733597,2466273990020272877568820816990,2535592584786602442682270526559,2535592580064145890019101387872,421287938664849875623562245848129352156779139900614536979435105377,3451190793542450181108221917987875653192892886641664272326553025784930,3451190793542450181108221917987875652868196044229695390924640020999267,10004897209068795506005143834041251078404701259093012425828,9735177993876399066934074757262796662087803173588698442853,9931337423107232840803943176738036237591001781228199521382,10004897209068795506005143834041251078404773325484217117799,9539018564645565293064206337787557086584676632340402056296,9637098279260982179999140547525176874336275936160152595561,421287938664849875623562245848129352196398057451320974651611556970,421287938664849875623562245848129352196412566628002426763577961579,421287938664849875623562245848129352156777932598666862587952639085,3451190793542450181108221917987875652868473380280361497131071591033968,46051902816580184039945799335030301694407559971640479957576545208705526898,37548951317334209453826180112705006336986901291897958861903549505510976628,421287938664849875623562245848129352156779135325695886118690794613,421287938664849875623562245848129352344968997528600352973891185783,1108274897592596471245148330968957352349647194373439904007997757742310602564036666019530976377,3451190793542450181108221917987875651894680002171966079164419611438202,3451190793542450181108221917987875653760958843308833185172963110202491,249913362270612562563849539568848874620,249913362270612562563849603344550374525,24015492190628864552934718363151486,297424236713100378507422848,3733773453414660228882807434370,309522350157142350796565635,2535573237251032053754893413509,208713946784002256839533280177427557516,421296175031580140094398343584457991930462202879568957980091395225,7969743130798895102105258981985640482557916712160404319471,3109834742898240070094595468560,2535609513880724259922824277376,766329989356611173556882069907863449763798252382367105,75109576449606548619027552336482545026,10304583307029900516083010196450692,245252951073917751644234977377365831094,3451222059133424610527146987010670746825844774991754464573043938143683,28272411108421014409438388483279094433137720191438481395792897174276124104,170160981192022052081280827755119029707,28272842526810673869025767651782729038021198305943268547299105898509610462,51427927353712728414656934830892267703814497356082315114032620,231611125750442228475087774850501929902650619004005224372338816241921227533823]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2933637707518229433529339660782966291283500781958951744516205951718916469055825277136908949135583393827251550340816186983074834603193353973405428387051974142972615125321921499020714001674233580578198688259409285732328135416532701825747028049917789240373125486491560279668315055580049416345102414395219485448492857188043901916942064481387561873744948899080444600474023944139297584366486089264634543476927525600541858882421481949662359445857616683118480560566282006933964291994683130931738620243503762848740265135304952632228382468224147432028806602897615102596210628678525006736896202300328349894509110160881829062256318744254770928419635293717030611742448061018052270958699354689352433473589018863910306633919392039359774849634172440997229091188090829199757485246359007852742299065385058894844910795069146248407983823301334956976755133271291456524662897823638359090243327315810962650009066226170470217497980878566886551853011310612932840887814445107325449961044650724876516789415381892314795774986787059393910629452506432395406565867597618035204507620694947655031159635178353816198768817504259241194577190018857905649386792628112353363135312475780970669542305393781474212881117619531941257851696142348084622411023510959809926408213050765443211555909806212578445260163501475335340876808013092083975491206203104456920124478785810501099930936117436400405879868861518072150700724639953243453228193760650459638922204342951208366392857990796722880119012879480724551952443842151789457913739568549277270829235140695852161638417693901899377760942346562774131744400872109356119655631871168249970418940264139106355577257978884043039597973268000058652178478586266163810757936921291728115125499090447262514304616807061700103900414793686389217334900204376191670518902004298185540579772218757848787729431791448659659070307930209493624608082978692223798107718464432109668541926024617604677205811933954162161084490775921627982326504702104621414988744198463926300691444571239986258621844309796737487423561531550579856945254515521458884205318175974610701428573600536324555776233517278729287449770219834689329192778676617810706484933494245717545593327778388329083335178678240728950500327013018758251872154878232786748675722767801845809306524119108283747296248436915655406531608778141688894103430622213046000028828885956935193748777800033154408664531194779372435270319752652689018873060539770665918182051393140509773823420669190408445849433956233796817515420801669230696951701036863682602699640199623311872613429187074470246115058720902577303212270458305887460013231266365316446789496386186379063309741339878818631850019392342137651776721913777517866642287501677073530236005719726131507589307262479980629123625507790987114749062053547950511532076597399330889579707801326990077663588261008409907014782036425516861024588100047907016740793049721596989314972119842839311774385623064562219066673735775351501634451290384608235969284892280121523312868139109665783560541154004308815116761693666880218683802557148326939509462988642841458389661152578378849721188367481902296365306804118587254423629183044883001082622659831625291182201523020909157992182518801180170432503928628763131592977087304743187066466452672053081383255987231228618709106583301824813366101875793586191432222779536783270756027116837341843774528240359103558346492988499873663026863980326872)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [309513494891214673652788799,766340219020616948414320607979991080932761347206458944,9817805476541227246130353054199361,10304583307029900516083011270192707,10304583307029457794225241167212100,85080896402679372780652826090961940048,1257893368645937798705734528648,93545561356058875324634890162409147831024767774424,301050276248127121098682074,3451190793542450181108221917987875651407902187403903382797826903912155,6277775265867002938113838779520483323835458489430094163676,301057655846588688633409246,6277847119133723692967259621178832510680449623503817453279,28272802100058124958037856354106966565019676702920176135884661161475747553,3050356800613450082207563689699,6277859087371880664686293331258194546354797461407909850852,225978576999752747218345779479664439017,309522350427393520863948522,2535602258554342601146195554028,3451190793542450181108221917987875653192754216805082528335110586117870,2535592586705766480248910163695,37191987010030463201008,51428123599955157665563303313260734525460141816654569940496118,6277847119133723692967259621248168033212807450560740765446,2139382857244862179753859854087,51427927296840949736570860506958021184893265550281273700036360,3783299521305050683868794793737,51428000856626911299241508220382847342730332043474056928079626,231612341010570329795904916628631950215031933289345246280242725844827589881614,4090259078890051788814550675215,51428221688655085773181494947444174459787712586576220373954322,309513494981304259997118229,6277790239317188058546010035452071655705927033468407295766,6277790239317188058546010035452071655705674831889274547991,6277790239317188058546010035452071656591550892991560593176,34093528557769791254298,6277811196886094801188278449174746884882813191052571488028,51428123584991573820773209741151001611766025939070179589009181,34093060229597429739294,37783489987423336541983,309522645737445874961624864,301058836402119036642307874,2456349906307326902423617056547,3723878399419406489252126830372,51428221631777460508743057398063126657688399060420519404023589,51428221709599499291925562413021720082522551645685451203063590,10385851606819492837555239128575783,10304612958345951031786379854622504,24096701071719736882810317157216041,421300393734365838165894622883544765816248057038642693686137499435,249914336579042632531460572692985196332,165507384894864844945265943631678058285,39881383658228796870613430416479366958,51428123608939739382468443905859388372667960383740676324765494,421295572356178919358150513081796889240808932062370925645588115256,29856974740725743986933940524134202,20771574415885778351016849696075581,6277679483068732554071579472601250283096627376850824638359,10304305949216208257478206214156186,3486306342124979222027206406043,3451289533458572186720000170717435475292386410673868938683713781542814,309522350373323933029904310,10304662541236010644679228044324791,309522350535453519615242168,20771693325835151030095669661708232,421299991705519846773804692555266044195344863801930870523998547929,3451289532051618584771008041407294916177530108850741621567170477862911]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 6231105573687280744878872910280185232231958165681933603308415931524441715534403629475105561781544924409630670447222211685126855352760943117014936885264511724459682097124341701813926941803331703682608053836296041621561530263689880434933732870645757873926995621285688550648188168136804789058418324761229554799890368043347601877766573033884976351608315993271493042471357539900576381732105387681140194775814697791914622698124274786932570071493170217148063168455941944856060406143724535302351412244474011247724079608748385893923797972664810166942765863353211012343097744440054724421596942268612676935236139575922017573557109526628301947843417953758541724103479685585088901007757439309424018678296267008809584987708611229857022156240129132474937220932365466272968735994384261052715674223252724096838664149223561261130047023856856606084216051432658383759047224892869094245458490337175620557878197306767667295039918939265168362285076468353657608991528569581528379905959157988738052731655841183267489003743581067417024646117132192706317782489045543986542914347585196981085624634894460208338436519598978989493020393819235572677953954199707539660325181416295559283979513018634064901363545291235330771813303236571841647489929464979698665135593075176079982097865647333386702154404023659494675213777673757783316962205630928722939495587740314076405065297752208304575337809715091096076484958992120010292032268966877994387590735255426971936970464390767416004448704545492890696692831021007997025454888620419238152419103554214168049948020667083972519134960804558022095268339422176779094629423442809204330890988275878922732342833560629011007490600590447751722767279130815463645584977923923174277727642280154758607485080265966489859091271503435323700399682522853925302055908070158159216925320776551700010421318768647916416259966941386831727786470405391408688137696730726000955510238694424914663949710822345012281688655689501370354833795821204328993175728901024154084152317569447190441713952882911851186470708483799411389592178135888453015827987435922556789528624926663191605556670808250625644984239982967186535473012085068798033035183080956119003680496924701443852421284520500035457804953572095242896607196711406584549249061522884109226065671545083521617681740349926788849100537031029791318131314619119345724291827784080953033728344087040669117738248684609249410199647929985743148100406563871259642431794088908111962927168424103105230643296056173628520264465715824677243873570498622346479626481067049672018370326496247585238035577835974871963085725757937329230963025916168108184502039506497582757164400127733725183007951971564895988972354073602137326692149064446511329357237465565722570335628737319177099749688081311365077081151928616960810174166247775703174170516952711171673539145453017095569176568458160534043156882081280672503245588632596753779405957180417238824502581541300225919309114226518272540763806061210592024552337873724039023679271798248406525166366089342483856285773509819893028863719829203993338800327538195514998046760715143028122541391576061664344282493551128662970880131997193329327751717953471689)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [4248752881947676631532667875443,588077058089870051169119714449497123008633,34387865828215995052155,309521759789248006552531069,421299188138441949733042330132668954498617393885135117560000589955,421296576373697508726967844272891977646885096569058453907660124292,421297380308598282645335828189557434315582493869607517823249461387,170161386622325797869040726342818672784,766340952447857157932273134481116253512042493127209129,51428246235525060676156621883979596221812450149240615246016745,766338759883141757380646367388800282660117701370392817,10304583293725074879822020492636414,231605493601892367430767033976067500897151949047399145639300387672450487267605,2080014540567569833150925644613477519569178,6277847119133723692967259621178830092238046202906971255094,309521759915375184396988770,6277847101595481026653408496035491195803729055466839650659,15254214270175963456093280316830054,10304662544862787635142154567594359,766318296273038641855495667645054114524153094587330944,51428246235523233799109958255331841615771554795466045330338180,128285918037106216363040850162427179411,421297581372121011362899422096277807679459322170558129676450312600,766329988509155632093893251524106878221333942121050525,6277775265867002938113172948518593525060746927070487294443,463037331867347935726842348,6277679484164948001394074092727554214378629246047384547832,3451190793944233741015224377024866487426722428039305759216972403618303]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 59307172164591028077142154850952245080286351176998867356478055771006579361658762378791203307433454467956204001578587203914373733713509066092642685400904543907179171203642339337553025406558430653380482645388412476850103225037491033030251421538706886116609311410787266819620514388947331680221524729961964428088158132632310083475483295838485987260831045328599037931604786504093121219352659628671919818399581754154534715451080400974286101817699874963497078717068581911736489093418934593770812740217225087103904418818393634807350872195722444859603047306836041847790565682414730757955175451811440280150723884437690327957524850736387619467248062776052545020245083910355166579860223246662906573370446553676396686665279700344731071616564265430235824304870956305991641939326276279794847256180730536624277542033051163775821506375787935036602977407685227121906342074328852345001954333348788662420386512721059462368980969554146668575686777547638728080860772578633298843817688454768712743865471241713669274221942683104136490013439409984637553305272779928852182764294452047583632572884049856363752119686850531168116119591375565828518148842201564941375397136670771065103185250458704599989060956781628635258943126692658771787333819130244256016236387924519389452388971697176707607536797666497465772597799884111095493209671542938515448243893833349125940514375055022397081431500890459972444170993918699408134598072909087346045410602855402527567761756798338894181605702766154610741199648653830844131436689012058652471380195310868475781773379156871873278687453121702762712131709001733666571605209084928808893766482953173941973994288523368064186486766208286107987814064002334539605046731946389384292667980548502888977349993777006908780543697668015871269560199218338836295865654878643319357884672220202508157823830253841038998158672320984605359851803197852189674542756519149687571413822239767356503695564545342363145951887594178184785418984712643336420204105699850496973641162238920685298201193468289790996820094134488345284989869665089205021354137906411774524409133184451414597520634089175389629494331359957747666461222468100205331909008822299882811800986935333139770925032672022212636686830426216760291779477437083274701835851531931656140045645151701863939230325649115464251326872904691535675958126168682304780656318498508167942021587262986167769806505650543555269016793304842121641383443083061324140535527011971589074181895553690026601715686064585393488249178707678325711963499153655605223304380804647069478246039992244010471594329126837107617404194606925806362464923355802258735746943660940262629426158346944935774588942887463204351333518481828672212398800734521123463614805768001103365301149907101962461660713302372912541192132351767067775650220445101317299819922162665897839335774940097646492316930351304454380253255744996106617013174564219761256950399112993719755109465434376219019034873691896523241929406843009045994275257045050769252)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [766318296273038641854440853586600334743398451741241861,3801447146244125191,33832178438796863478068328027959816,13203641920893782702312004390577990345501225485,3783299521305122719464814522895,93547390273088070411992541528747732599874067542648,6277865082450348127095027262787964550618348871645947802358,1350360074794728724381456612206246799913722,421299991901787040558930116875952740984940942164419943257334919931,28272963864673838162930756331179823768303584471687004719036646599018459901,3451289524820274779974875028476813183526305277505899511366178393010948,305895129976396709213680399,17850550900183403722107629693612817,17850540996659252462246103799477055,84415795418963151149918903067333931890,51428221535984795987231665309587234012824005829816310700487550,421299991999839814949290673944669972649118062492047174358537646976,51428221679658079909674725751880378339936266665906455239242653,51428221703603322735704239163729550639159847659949254023361472,51428221595849730018571428810408275292653733186657701300843459,421299990822787448727401802216138621033054255757981329042969703397,51428221535984795987231665309587234012824005829886680786842617,788464524315964237600215353340951932150768728785292751609903936544798093612217434367019882999112444457983]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1043936816752513767118453158416504707107402614525833217070202877664043868872140017880640600002707545349784739355176836864327789452106246831812533334428628164655009395496943531674885988753425156758633655262997532635636214936145129213295992104993695906808776497073086633842199122364804052643597916716718584353857135739287276785439275230934324338939580739473925713608092085940662063343935030510622897125589686866102395666742410841696959165385754846873379324748759022839225623924241556394563429328926795203859700069549345466199770389697885136207308459179257985376508164384589602736692162886778766462500939536685972426511158423543372668136054534675350246378715154335140367327992492216770631229388934656265032057299382102869732426031669593625801882116963379131771915927574790717704271403824527899985709774820703506031166177486390166351570619678788090328121004009907455484092398306875336028269725654696508096422670538012505456499411135051372409285717880906020612201605950012909276325719331778740421841198341007434137986975159756302016488299087592260974037968478844318197386051281236852773902463402431889520222023364606300572571499444270314270098661039829791670501968741577889767258525756135798266878775008973582354926143259949243351365166725416898612775480673131873479374944782023580903758439372578687573602001493782757152314528939626737770644091556475426777749731675374037541992191805358878019715055067005006590411436995520504206467346245918690301086510846033318639174801643116352381488296576753022111323572598486740822919140830343957144268296611874195030285727839704582737395573952351829562169772887675922635415317468758132129168792054584855388852325174713118379462966066758731592408410273981195667341566146794294221651845194393585078983729808356998354528763898182020111536930971116832266463524820948579937095503808997474015467407845860450385846545914812836543899685018908432740928755010928093991193283288212462018401590344192851835867914787706973003315441790094831501669426234660317189528460750315198938590821731472503261319821232860215155651366207026587567463855450986846155887929491119327912501592271840647573636508982629695468781658117153354212917195064871428732023100360251166753223817710316748924838482459763385577816498346212072248184979286411452277086392576005833880108451485386477985776331253916927968055472170690229506725380429819358979973100245069049484528095936519993710669737920974126375958151367461405921799078451597701814240614270170345840228994636406992223202411363125006200828312383799777751508793032300608989899641688784971439212965064366679193176384915432408532089971981136634574969483836662317821032074377793053795783289416567620082356164026403949466788098957062928370960429374070381617336506247193397482743420863252617126211563893424854894813032458578882275509578427267599302363592298606248295719316808746531896242295862356435698997873)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [170161387176930189171688992230809023594,147223220758868628343021694825757751962907547528893927068891795559710575394369845374104715,766340219020616948414320726835537463617682531761304971,6277739348002763893843055174760144690132229922220473103756,36602375933722696136078,299834856075436534088906127,766318296273038641855495598313158360021493310941345169,304685909206868142147384722,1524632498217169290331974388503337180476819,309521760077517965122778517,309521760077478384851760535,766331816322898932927979740655770465784370939804562842,309520579377813059704206748,2931578636551375060898769286557,6277787238488415952869879927849473321653926844021075129759,766338759927525437819862335500083274123506164878849441,2831116603167508238082894208526378404206915444629313575814907071880451010256483747,93547122446337720795678373385935809421001668998565,6277859091757099336641625066463631388187474118386629522858,24339961197672090489566136931366315,20527878483044863646729603318101426,309521760077504773130827187,309521759915375186545489332,766333278002964003490625869534550584223453120950482357,588077058089850242918679794960739932812727,51427927422555301539491785889552989872011915690754188032390584,421299991828197313909226663121828981370065932933358416033408660921,51428123567027525776498060566131715244362285383806409747248570,6277679483068732554080219941411103845796200472060743693756,6277859092853404008713015595246635206368823602378666456512,6277742343715968031204327869462263544463772424951322424769,51428123608940468795215172197346886793677526134474880215987654,6277859087005256386398531061731763060560614530308751275515,3451289536471948842583216096636494753724745117057622915234405541000702,51428221658716224286551938378076206607003918970507687087093247]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 3798177837549270109274775746992093440393090615558355190050676095699565871503208460751212823232835559825190700532799522217703734544345990579330217698160440389885578383218704234878533714952760757784280583338446786299080104351384271197300014593205002727519952401090979626646501371982387854661762015034054989884843393410003559314359492867277690669734130056837333222670897292316675354013744713629697029094227235547513895187001674654385140765804356374304979859419935378811970306727011845549844074975280914449792944769323914122076751371458410648706363089328416127709918219386849158319004029882510969932863204250263260181535417648327217050821740770751438547798508335637537636788165374265838595796168295422299931413000909868255452878492165329507688529646925487177540415382048409497086146157907021331020958996453248370396561680700547503643719475074553859378035835284705422343194776564329104906780881966423715679317645789207528304600914295174883212080869233037435297170159684352067872994621096988990833160503557009154105389887778499835569508490614233795096364267937499590853630988829183470269718786770413739146024743575295826333213609318125236017160073622737978884374780196662328971537618051066733828820261216650349344488943936518251269119637561380061421953793420764605548074725906968417678579290856457090797250836616037303536345699597856495719738676683602502023231551952298481657327737328305539095600516141325895350396976487183151124458810163317037536709570141630657233287362158323564441965485873892312479632026164930631650320770860903066951839596728172305770335194142543614752264593583304257541017085082196734495256633654142260586361262218862957684247907992589841107759146283484103578812858510266538429847793119468043316039594745609844780197041332503980128567617220943782272711453673238340524073976821853987905168824929334577985579037271975089650707137638584048196300178715003651751764503315469440043211603088698093270701927221523757232501062570837855119014026276025296031873384490302011516624695116471214668455982327584000899460693843014221037159978491667769284471118808929964224220357846873778339708396336449338523033849341943427786852124893616892618339079265819942396227860712616485490306455080003725803926113746303028041723376481583203281485043734779884926106687626872089650216711569061575650438791830658268829720062961664359440386346207662432102226510873482008273922290964398929687702198459333479017356978510996870162133592975867473051263747899778194261010171883875515799564700495978949109523868950374687776750024254711671220719459926950656121508921950230685897472904311456472475698395714915448907791406753195245457457585778749621297991567798582230205093326022406348809430130657172706844858656037358199620068996883467286963593256499392618730663073404136846702352553506811706188000616711237178513022366190411601651335909415856713334155451745871733939471513235899939935454261869951131471810582449030121554928443672070546967895532593344439308)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [6277859074216894041410115475366370992396566692227202725411,6277823172430511090606790210168266162105876251763828635173,51427657673417325780125567426876707639479356192006026908972582,6277859095410005925428088008003249296887908965073154258471,29856974723799011426673701659522603,766340221295581522764296935967733654513110891722225198,766340220849457728436269772828711009185765495774950963,6277847119135507894145259413952287828994821034462024087092,6277802214497031874352623816306541134236868936181170353717,766318296273038641854440823876040277247908780322862649,421299188604440334621693947875944209896287799007350755937070921275,2535592584787124941598073861693,51427755765104927940747989109747575800369016914286904360613438,6277859092852868790828250860291238349130280041702522926657,6277859092852690210638767519507144954934794068584475965141,51428123608937181843806094290484749621567865145766687790118617,766340220135681432259676973400121083016716171244517083,766340221295320182583269376759978433194430969555498765,51428123567030448913691531761669575254781070605624309156460303,3109815400085126236027799713553,766340220626433942897351336367107584478125155840997139,766340219912673980274370741984763900290232556184712980,766340219020616948414320607979994770335652269188200215,6277847115115664762194405538216609980626324263931726837529,6277760300090236669667290542736378028271169876461941471002,3451278010506880157810921660479880739833830750857504819485471570966299,2505862675569754654075947464476,36749301304219056879391,766331450010792962996892664091234374959294220143474464,2773112635984218767575747278626,6277847116212326213521865332559785877816073808258111158052,421299991926306969213274982227972792217949892085577795048207333159,6277847115115664653300724891237833856997298094421509977896,421299188653489171395685334090821160225164711680737656203971442473,51428123599955157621059817561104996987681506310089540562630447,138255939232536870584416698647663916849,19554471391804572695708851207878453,9168649468946111891971136759838518,51427657673417325780016673746229728863355727165836516692113207,2535592584787124941607737538360,2535592584787124932811644516153,6277823172431001843117427884531233148607337660748425115451,3451269787403957907001060453726077755908497423254115464567801465059136,32470161148235592415042,5397422868256576222942592220829287417857193796,5397422868256576222942592220829287417857488709,25680461931753281730375,766333278315266993073857088778112677933751622987724617,766338759124769389405079457605197798226510958451537740,766338759124834723619528277790182766151137857948137295,766338759124660495724432478829074169200341448234678129,51428123617916646476292245195224368115012757370446703911810930,3451282952243787419055141869453400910216488903912401199672073079011227,6277679483068732554071579310322155531003769906934970627996,766340221518327634568575608175335615920914584615303069,297423793991242603572082650,20771653700871643150081323282479068,6277847118769418746627982186747045938787537262599803811839]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 4119643540373535246209209383860242907682589016910437464308124513283398232020793977251097804497130564769905124030780906895007334427058384717781566065119764662915113433615394264821520049271456037543884931038765565657328498152544005793493924558767797909284467466683483767974517163052188445450494713275316898230240796919181771616104532017718941873093098884000078937161186297445387889313793447550254524233638560065750610819078612581298844486979023513191198246697622626910603089878356341802313582883838107541082122694435035808081329692720255058675658763522146834798044710674539418199207762756187957930491285205150163320505774324928615257154389538688343276406494983881024087357206891910219686280555298288381636145081544173137337575582619463836918684536157869388168463472571364266593738400093261677040011943072786573623233162445915398247966133174620080641137690024388878905241225560385738877855101702873712633177384366725583225303061320405341195781696182612852505204184029768702653914376079523035103121380442423888420306791985216952022188990962284792920476213277749723379081758178946764338761036667480358694801766041106835253714078857242997855480623426312240959593218902252174900979056461757811813699691913988806668025933405785143954079452275048268270903946887754540212518751327986529691326514631591810499303926709137490078967565634884433247526576475115788031250727883642099980741905120160578579703934078431561119491787444994329499927017375408058870514483484588790350246668627399341216350022547100956413154073429855855590363517519615601739959135639845194291106631962978820086918133706447122786900298568856446710192215407401479901140895281370751113942800900474611536452280004253949166051387192295641041680056502698711683325486630370203482077716121927412751798449839858450155257373758490460463867861849969712441440208199929878083237710223863863851412541229298069323218746550773153589022918276390065891375219032676287581322729102190733047886401289868007890475599455752523112224923217453060958820650390447561726162382212701613206348191003690727759188692853433344282248264954422806515940893708160294120961215140894670247893990156234761608241515531860414454820917680385509003274660952678219060921970914903891033791811852608564803186179832149891395727700967334749427509967008095687776945432293378993608443066740307237538184319883071070879569465645745594158900205412916993332221111426431409017435889052370828896547595346245047721966689702423823885801354243910355143099001055830580332319293386608654287478520794365218867899549904838156264731062118601469260651854325754250269922794818329743251384654536366806855063972038742722777577797926070527448959413273623642489106255461061015595578014567752284158989462108089271760788685228194114662289301625191816098967512577205112025348140205603622114893190382066763370185741189416179241576410992854075857107945328989184899153229658262743482132892681911664832560325249199814027989177395747671579761171618110426569846251164718761296013440832839125115366329117584239201171890048753654)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [6277847115116021595895653511126936213774661513348988057601,421292157171476153965279033193587113326092130967877702842945157122,6277790243337075895436423748677793283726109637714698876934,124962523350801512203106679185605834760,10036337252264988634854039911206729518101444619,1350399949119633007070807802238405031278717,766340220447891865039105697397338798342700471869028479,81091670744159159619976816494625863811,2208751026087516304783259875460,93546810197789993039530816162632416139276618873010,93544713900517412335856120487094827614122370447540,766318296273038641854440853586601368067311354137327798,51428221631767594257615698927208418659395923818421662514460855,28272653800598168984801635401424396299931863167945385264765094654706497721,421295371047564671945830117117771795651297174488349495296519354557,766325604004243639385138699890730615070528169481386193,3451282953449113456109855576839954042380970249643512238453638517012696,6277775265867002938113838779520483321179073273232111220954,20203577809255040789880484108450016,22068380863841272622072378266532068,6277787238488415952870544704235391999667006632395825002728,6277823168044891114130236099191791536611328460767045662969,421299791132620204825276048965286192127294521483645780660581611850,766338759660052608384263233187040004694698534091667872,421297581372121008805137752296006517084161651640660796019381156259,2208751026087516304783260137897,766333278136817475342646223522503619802813464608815530,93544713900517412335747168464715738547450045807019,766338759659987274169814413002055036770071634595068332,766340221607590508382508464378863392562588346024769965,6277847120231990819728414574861524485981375784569560938926,766340221518588974749603167383090837239594506782030255,84415876617931044102726341123563239898,6277847119135686185768649141223628575697513951956040989164,15543218835280621493811387793660915544630771389487180052705783449677448549912774588914,6277847101595481026653409550780211707871347180487325301238,6277847119135686185768649141223628575697513951957920037373,1682523516468484737378980206351677630593535]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 230171989184987586674942159262674218328990627973707090738198159209010687728459596615348443731977508752388986071469133333587391051303569508458036206870261314566095283130923542038988284747110089428269371187497835461108149670790045405941585433900360541641928281564553592143885677743334760011941522111418277974010268082339338742511620000600475072101550150012250326291379225836865785247093432551371599219264206655914809556336602570427252657381415479881929069979394007718817910537549171566745711618218099393192277836940097089972685691379022659092417653434348818560604959430069268697732515552679097502448438989039896240794829808955770729916999463796202743553207949645078652512583592311522141077383727317139549495203570444066207772960851319537628822250172531164387123018053028792300910186397747412981466822271293450187930246177941993588907427536052732712148357119973982719522482212992970082124071080133399023881477848331174264795050090204912939127103803808793087883867658897610884846577671702041664357826451962456672254563601957594514690255328667248636708889306298561515390742488701597376115028820159464620293563502874748835315090785503224093639093221229956293305444767792908858893259902871190025663018316633155695672079229229434510898390429970245687540450253863057948796763106315811044390748897485267138237537011164340671870972375905741552895496189940332355003055636520454099656168533305001875460712357026984250899558895570689864231309078935848275123919742197397544038121641574424437187837655488272926281257376565085882579628719960188404258071673386220628936850429056082092776771483352399152539532951211295806023052514300747079367743805330229514333150892999636242861098568204054746160397213038996628926704177988586834932460770123397786990582947806234988684836061290781653351607953932306815580708471057887373078487432923165636539865007790135719716590399512734097611416383894131195901650832527603594243451587746199271245420939431477862085948351980350384611512976965722468160976400853681624541399512666831028256579708006607448669262904771066678682800578302493174832132067883219372237673318940919162738269880077790053621973694094256309195271663472529909646209416619781213633818286285856501126730893896143596548839627526279313592516385039218411169824284968287383268560685643944732286908735602212453532397634697953635081298665501177855339978329290934317251246354146831992599740231885129781971199680538778947119483806711602188074668618082573206744477316316161014194215872671502139775383937008308201872159204849291921019416265119952109586724383880986218105754965892210194796528944384758857593588665498011976029031642499452564630115046439804396029730849804861920877575979703858347249774929348648080869496373379779818348457171660486659118367920490261835635233061957145463904425914722182221604843132771988815427559685264079096653583057247747556265354181327438796268303368895889141054179247087836888055451833093487608354722353193427522863686609035073791993433899934261580872610883550965423349139983878250211106673)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [34805823226624287072301441459665548,766318296273038641854440804062951330180710776741575404,2109704938332592719011907386093,766318296273038641854440804064161141498266662192069365,421298184071976304026205174162377773123505368160308602225479170806,421298183900279926555381024610100902830949871091112075600841718527,93547211611203566590747363805561323809783726521095,766325604004243639385138571137712974869615190677437192,304684285785468187633433355,51427804813938047062780383594235101717605245479388961513454349,6277811196884979736704433092809326754880729242825603201806,766318296273038641855171079753450876527666349194132239,766318296273038641855171149091395687797369956820368144,766340219020616948414320607979991080932767944276228882,6277775271713232505779800728032453758584208296564000865044,766318296273038641855171079753453532912882565430688533,6277811189577471550049918501880047576739149932551952710422,51427534977982488069023112793858551118145721038927957536848663,37192905946661630950168,6277775265867092151984997871478865210753055111554998254361,421299991901754106715436074633852102742408774817973856122067434266,36602447773617727257371,28272572886202571829136924149437162641830323297734121128081472323923000092,421295571743171723545735208674252272917245704022537397304407931677,421294367201709529492944595577058337817087043519129155498627349278,421299991607508976558478906450696511226566252306751149464270191391,6277679483799572592061348363156825965423328375552500611872,249913362864823781420832196868780636961,6277679483068732559526067608079087268673491317542148684578,6277775265867002938113173516485483550226144640323577756451,766340219555862057097880771720192407927858790342638372,6277679483799572592061349417990691459979339245794501114662,421294165672377009887652897262693295777027468481645856344363023143,93547390240416974854241071900045949920959471729448,6277859090294750134876907983926714997477367315980258425641,6277679483068732559526067608079087268673491317542148684586,28272963839990667127741381266287966252311692650917504501409851688394996523,1350320859810445371730978565419955370375980,3451282949833306697097896623091214977247025690588980473977808646093613,51427535064795685638716413469101389702195132020279335934278447,3451261559077530618387227650485370392720819870979610087338677103803184,766340221295320182583269376759978433194430987809110833,6277775265867002938113172948469061413575447093125674482482,249915310332793356762895686434809461556,6277679483799572592061348931143526658732710858632721644342,6277799224264503380469984279603464987346134982779385199417,12489789425395050915569909139080707196960160572,249915310332672464180934190516688698173,766340219020616948414320736739057777900724747060427582,421289344858250219958417489020314863070856396846643909557262531394,1339502943121999288230386997679191204739907,766331084635383630271081963708853301131851894260808516,29856974740725743968921741038107463,51426750325299057127637549833960375514075400193600061277780815,18422125197013582177206058525826018613738781523,3109858921414632362676747090772,28272586395800411146398002094960685429462094601972663493215450378817289048,383170292934013962683250770483572407628691595911019369,93547211611203566590747379523220832717005013695346,1731607906350949213643292711622227069631396522835216396702656735244751280291617698111650577267,154873561285152148108259187755983616887,6277679483068732554080219941381393285886765336976652811128,766338759124660495724432478829074169200341448234679162,421298584923653189926381201041956477877453716976816765241933478779,51428221703615014971832119767421267453725212623623464064170883,28272154980699751883638553952156677355609368770292943781070525537874590596,421299790740184599784603362866429417314725536084622336398296660873,51427535058807913430571704213220892942556520488748980305705867,766340219912673980274370741984763900290232574438325132,766340219020616948414320736739057777900724728806816653,1001912926208221162966688514966840410258319,421299188236557582212787475208880030052115198983233892184491342736,658861772179181470076486920933468886219666,421293362767388070872844539185934188631096554357878368487567834003,12283147805461082134288770318560510253008771832525063719280002934477208809387613005151414790994838,89890558366548670679558674615342541302249541909404,51428123564036197255689544621237077029928796568028906802953117,5709682301697815305945095982120036869661146018,421299188236497718009506959555349106834426534006845173049949731747,123633051867057685853338189656875252645,430395450176852902573915048,28272963833402822987874449537968806489542018515337911030097529179141585836,33507808469375222360948313726892975,2535573241236087290393057344433,36602375751213969357747,1682441102953463015569633340165081523174326,124962523301281492632316152356714757047,51427534977982488069023121434733068598202704416215538811059133,421296577109295368342594496284898631808671919312734928344794315710,421293362840887991900375864615659143785320509188200157105800657857,421292759699682965125069696228171083929142674151557691427070983107,421295170621730720007697426047462356171925219150949332026469432260,766331084635383630271081834949786604163914905502923718,766340220626472054522446481475015482434157513880681415,766339853645207615688591057058782901862030624626621385,93544713900517412335866024007409020577712618912714,766318296273038643184885853371276668433524696355748815,766318296273038643184885853371276668433524694208265208,28272154983991162806396722481360238096436921988192525741393847423500860415]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 40331448550523270411597187053303605964474816948397894379161554211330854919590091770919816462464577883345050995467233900204157500998927294930914235335919535608483160369843014218144660249732264817255165457645514402003886986510010791267775773235948822453762729392868744657154671896637883238694710962839974162077326077342012240891190995873240338264725331873007308910411731943414580959145520580591445217172653498183306326802749266889754998561536969659755797140083826213028056454612714126381728541263255061467200558807720033616825458585521208573933639551990285769417887081432917944875776620595294791208189017684819514054126990312223866447361286707256894371401979562749280596786837761006111595065978875145830477549697771269410879629895629558713635690250524446040906834450412670852267637460045732200708279355102548259435519026779824455067187281352990865848346096465964654058684599936229245772144361715166478853592337438184543163494040140418280431179033212179322644201548747776741653342510627780005399982190947754286818688419789248430177980848420886886663794457599602704438847733034050775230351771599039034764091463084321107299878859833253896073780160947141980914256875735795069826726993329052905560513982363518741811722417158387564276194827963881828925956727888206064419042667408429766156989063270514409737080246749877709623756652596541714750849835448447412473569355584025471116765330093568505825176932146308765950375791646870120188874036170394675273998488305388207781603192456853003357923654198778133977884501388752460114731349896542206047087762565540582618727585703689324753023010190692745636963473673248409824184810759028601423299528002070682004006469482610043805285568211807380457762039447972274553211354814732128152501720741220491922288353067482295982947837762087255980869471957722864618471961087033307644854353405052544077497680881965251000771542776689803819695658083762785543903828467921829083922418948261713101053216199642581613320544659973823184497735332360000806082430296287973422617036950353049464247377700226449788744622507512908658392787543811614884580073905969936819556636378017573569629789945569125353217074332834160539694193896412960686727612563194240429255826708584858965989879928790967282245702448923852704576246189128189848619918261841364226887565130111833934387386387861457915925472127988567719369909989842117989715980923474974700462190564870680787349091924764154757285644994106696575113443246236358262931977287504450518223497835015040890402154296814504049562082089489655749573788592623705242310544269852123122328406350271743880573209261408268587363869936890374322465374982270221067119614733518845448987181700604960477828241860043281478363600777079686095002365894121517429463080508358437277353261724385169834434297690197497800567458992456467674653090441120988754339806592803338321266426536312212229998912324479725099367732036973571961854590696322287193970902205941125684097069450408742813602548370231886990174831655248028258313696982173841266583920665046982244676067972609782969516046428889909596245609764822114303927321646893659963754786510384814376010667508885539311513047009420657782257401587433904230511182474545771092406623266935029984205523266571511118776378707650874635816750867645231100894020419862220793253074364887653121017420885650212796186958547577435233324752)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [766318296273038642520271855476399109454960829601725456,766340219020616948414320736739057778369105708597951507,93544713900517412335806602885523610561510009781277,93544713900517412335747168463535435163728136682528,51427510458053834214801379060306195944986746642642773541698593,421287938713895720338772577750410308536560248801060626703486073890,6277760304474964600003015404096085539678474540895930989603,421299188212073571423083083873439328267316455891186820064084278308,766340221295494410478365175721087030613608359060093989,6277679483068732554071579310322155532922465484399931866150,421298584752004709152501855302345581297567714719754393755694971952,18700263313517268615714178675994759139809397364712140433961239733815035616303017245751,421295170008654671756575110992988936419541746988249705820997336124,11419032458559254435516011775027628846068219135,470665730144190227113404140587116127402607356423780179898857635077,93546319581395625365821718094489926782544774479110,93547390213171121414471518861560899049680190881032,2416692307115448039891205242121,6277859085910022215432213923084245142145791773379147382026,251482546324095706861845771,6277775265867002938113174003263314036685643194321943706892,766318296273038642520271855476399109454960811348114702,51426921979766872553517759890175055126488128362548715733695759,51427535058802432799431713327277629124435015019045987969973520,3644650234838746474654217846033,51427657673408555610515823721333429235415126815979278590852370,10304662526728900088688150854548755,345595288472596220469103296939255131676964202355293559371640955194734835711252,696982702843971594964000974377687752785174,34092880057020468804890,3451289531248860733362848477836414756277333392670074249086956735872283,51428221658705992436898901515538717688977838851467127190502686,80427868042678651420735398251969396000,274511057093931018575781399849956982050,93544713900517412335747168461026335555373799619875,93544713900517412335747168461026335555377020845349,93544713900517412335747168461026335630153475210534,766318296273038641854440804032727740473274608529227047,766318296273038641854440804032727740581378589624614184,766318296273038641854440804032727741482098519393746217,766318296273038641854440804032727741482098519394008362,766318296273038641854440804032727741446069720764366123,93544713900517412335747168461026335625753281215788,766318296273038641854440804032727741446069722374978861,766318296273038641854440804032727740473274609066294574,766318296273038641854440804032727741301954532151639343,421287938664849875623562245848794209761507813590445641017785630000,421287938664849875623562245848129352354891862279689051882635705649,421287938664849875623562245848129352354891863313337294332584312114,3451190793542450181108221917987875654410094999128046628625125479857459,9367379064068585740928071470746722458019503966830783151412,41634785154634223215987555583173005404839499226936206120056038637005487416,82964454214353441707407864596179155460865180341953244951067961,76737569292849854389682761488357160283244491785939486030216506,9367379064068585740928071470746722458019648082022080232763,231605493601892367430767033976067500940719394995038040097115665222533594529084,4745371901357177453737018217561303792769898915300399528422098300615997,7700023915606498663034189905207186066241360955209526394174,421287938664849875623562245848129352196381129981089175821082574144,679644808923983394467085226771899641535409979050167273586768330049,3451190793542450181108221917987875653760909273717400363900210636963138,76737569292849854389682761488357160283244492002090277911444803,421299990822787448727401736874610984317175937195544373946066713924,231605493601892367430767033976067500869931356862042828081710228229162599234885,5783329848042477085831698298411558908847522341482570616127668163493190,447628666341693342523234572031313220332875655837813751508502101319,516739857749183996293743277698721941542123960661538470058379230536,231611346350197604108844183844048873523666483320657817372347133668156634611017,679644808923983394467085226771899722694803681165675055505651055946,447628666341693342523234572031313220332795858469307572203402050891,510157839519899172125123400968492539522229284973520523087678389580,3486193907448908450642180619598,3451289530444680540512017765865332823430422182048084842457635381853519,10593375496761296827614749092466969804914026863826528157016,147223220758868628343021694825757751962907547707387023542540895022140175489003842754624857,15543218855184264537881721609974034046619110156574512579758056298112036521461813656945,705972881841122691141564733692817249615171230043938962594717285747,421287938664849875623562245848129352146891337688580282961939807605,345595288472596220469103296939255176294789482987055991486541063425833561275769,231612009389685456193648560354821247864069774564615980456002590543884439567748,304685907207265508742708613,304682365432403356508798342,3451243454911004758016220935634453557879307854130408756674096245554573,2535607095438789163129284377998,6277679483068732554080220509348286937386593791555323346320,70000434428399715090045423097951557974330722842063202233512810054245041614037118067556192238424243623,190000305306460722370629458007784313722475542067944801474706478257732527326946950127074733,3451281297297488173944664521299752414382777878874699461361539145317806,6277847113287717154534013161367387855382876041774433090992,76737569385639497440628476127742092881314434929283488829193651,421299188236590514229315267805892310325548601390503232721361616313,6277772272711649684423997522116776634918610559703465639356,3451241805188112464999653114249803817399382275922904757090848636452292,30923274914919023255881650927254704938676423437732251429226333818470415843,28272154980699751883638553952156677355609368780200091020404396206037712356,3451243456518604855315372926065693363979121399086447788912651101584869,6277847101595481026653408982872742802525468090861742243302,28272640312401330090597972685150514137601929625500103547192731857363189230,6277772272711649684423996467322502249520275823903242501615,421292558734332750897422038465412460293402826101576003100106604017,93544713900517412335747168461026335636740612865522,3451281297297488173944664833510185193811501860374755278438588149448191]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 621600616501417780450996784070850661483869756710535843554540545289990938937353490952806400924640488003464841273686445523952544052174341268290372271448997637970237868578608628923446145428865409431290090183111777421364338473438559906657446548961220974226262595513984332443474225451885651298545081875968829045280431364607569113931317694208593989582674587622634635767473857389832838755577494278840226806209560833713955888611596440465088559005292139712826077930565844710456527306039040601826404511432958650653217881756811388909042113721394519313535890168790761208016783436890889152628375348883023943937659033513802672025767892929383882709275115742605804948365309125903628338306987582950086128329911188550631097569017017052420709306916847751857811128707410980580019696357176257989242973844642477912894797661019036178973049377434437956465882100992841324613300541758331641675144920405084932631924311482637567247063151256547386954739295801820925277832595386331240037133484960392795612435913998610714002167620698141426050431850022013189492222244379642465704179881785495326740379014622533818059762283590912044236896162153101126533363169795995329982991258646058835295750882421762275908914867601764560805748182695681630134132967581563431516755261492202918420400782325693289497670132366250163017678499235550089263109299525098663480448773666323203042737951982385962082503039877162685946170132866440590731083169594662821439328024250807173821868398454312235340696348024538665007965066762060958711916360528635704235076295888228713697274764985220729508393726464755044314444006092571209050352535373436422293470783746097539317390836076163920998439524456677145837672599186439569307785798410654415895847580533396703111505235655205382025673847377078588917919901069422358530670028713874331916946144969380078159019797445468883285909275230770035882696827697806141819189487327103254655328238781717080999807725339028370997718584100874300609833065905287750374537594435279347685684183058665860768555261201057505192258880842561812397435883811018068793842346582810435847014636703664504330549624273785007272588616550172179174935245101707935669738944450744587317642631763188615886713946726216802841777606715590771993493374771907193633830199063471565158703171213536101002319520923040439650498742246146695572048808076684271301740644434001047494203979848683292458591066041944828801479432542489074629824377487892239463529604621251336117383018637094291270731503868772471611918227512301257904442228080019744272338843705518026999357917456000093358961078283912562382863912042534974173278784743647087773911842148802962047429452795547080746019004355840743037731223245169363636223388589813172416268370586545997630192783423720790952444233809797969927442403742427026557182402624272158882633093752591037194375680325957427857090306104419680140630768125697015434148998781847410629793706124658111509451617441174463200874082244069885666436945294976881400336969609692206693388959430027026337418222589396727998634905726290794310622149049312549758643930886447458339103460039407793495214102849523517414390617877417628554545732586931820674286519756049053783166122632028538958534159163112780896264662841518512416101207276613564113765877892269011136323102186759771576581946655404355086117373120508065158495140007642859052311562878142745409698087392515936737033180008640111463263535236040655402486688976382074632)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [766340219020616948414320736739057777900724728806817349,28272869427514355970317893535650497256306943764728737472210341264716512840,30923274824415268217888814484919061902633268642356193170077424862414257766,766340219020616948414320736739057777900724747060428392,93544713900517412335747168461026335546579048775318,3451282950234428209946297836438816649413485719377094798733201751981720,8544734533078567005494280823620758628007339023675371730585270817436664988775614992862057962585762,51426750325299057082954375713882977581171792253144886840442532,51426750325299057082954375713882977581174154120946661310381734,2009112175197563940494472963299579006172840,6277859085909130158400353872950240369326434326374457327346,167502848877123225835438427289580519162,6277775265867002938113172948469039652467773897099932122901,21371255176447424741525242656923543719203697510554362173398804314443527134872662753054,6277679483068732554071579066636105660582858622066486460353,2020507968048919313711403286466,421287938664849875623562245848129352265731159623498579802351517635,1897366487754774934217463370172493062182853700378856415171251893143814547853328328,208512920451989911375690301555008876873111336010872843051285776929890589129245811996451675671603004852698799812364121235740835839]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 353646189763428271760639930125393866064761369783266822629471490294739011600292138670812129448836726846853951442519291445074309007306344730734950015657857702388102238428796640179340381177998825548579552810232162654786753885214223301325781467828899054944608495829232892808521055499186094663453929422822191595150144337767610854344870506717195238991127736800576530579622016018951046789472393966139057063923952167834703365823522253447969994867514053695671837117163817195982834412636516924952986840358472849289247905060055718280092036619438241831378626522281979987106430815972037580977595471516353415887245232520523764244676275046511222368674007792635991875547328320573303472562346997074022514711032768433316686592857028441998328866419557883724967876966197185064565565984552337558937573299352406845642602272313972724586121449405123652221607579825884165296025663185169992739106907153446590225780110615331516193501176153584303973245887871143394499178719108775355946714452962153231507454544457639305535782748851531931488608306842594517808600256797535356474266160546576500720183046015263821770707265886270363153431104059900215659463892652019209430164241745082637372232097927970578407355611633012798214030939118866653758523756304231525592427112484179420641308695080521708138353368989313493586822993955636068778130184519571692405618031937805371035952044411513574322475401897042570743444832546733379057612877065106714319687695986401763164454052193864764905776481936429104650445285602802107840627158867495439985782767456042177625375593397647716417587670143492585203828884019414645044096893817337901367759491981432543984692624226464723899150697747257786631950647864244021711352600763378995372961410485732343687265407435753553084034928004247636699318819513671294687298428731677612196111117546791633066623022603957373057171471956466040765482549102656519785225250860662433507373659018079220429740132659574840472982509876882391036744142059686854801805309123931840649563278043659058661173646764125026495895371555659523664006323506585815051844495882771945269941208145049596922657299923524182549389822706859274662074337609604590184644594451494381407454026633155613719519405488547449641394039818572044157189748520455985245398730661076638664934922167572738483044706064295547511530569389787457455899071397334438317913278778377065740247348552154659764906154439029213106598348420291999364046843697229752030951773466731000365393834073376843424733859292390409584983778693815056676146840851563194277947772372507906752383356127494010226148613540770231971702416594707678522451529549399569685271448618209997708966185632370258750828107476106148592860007468024348902576426781305593129944657721571596981900080486511472115452284722056854245642848973524920914830233020115339754229778035482537003941556235184106899793418160546827039434105794653026328316177936346220)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [766340219020616948414320607979991080932770147326017790,766329988509155632093893182186162066951632555798217099,766338392143570284785672853373950185578995577410339216,51428197183685995742190162942926278830472101068280207892595199]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 933556191247268960997661672798766840763995795128362867298866076156982548251116118971485341342286583641280866432324456091283430952890804778919401623263574936029053076226332651081464128562299468624512619786025683915068340460423043567817624390775720283535288430090823135468880373883173257794599373533151340673491204460765612592636544688688749240967787032368875527046831762412158125549558704309405275474015312846258215003500345149536584830418705291902630587667300476584814393610546729122808825760430128941728501269407940947059615185678501633576023327934292306454049534246259309515263393694907037846594095893832966768874083647171082154068297690932672737170739340464887733864491907932531891045401794328570849051938710473156262967676160218251975316029563050279516087286151222038757481586482581480097318784306156985040510701798864458212218489290947425166767288809758602434385342055441779344022202826897944498661425030298412181468702050813262749782654618237381845604238051628997191620587884390155315268772184019522279088381673600277073243559845780016280743240590588151439705624827824449211973128440645853277873361030551234955267125369496074955340715412183361496989039271852921386343252469754922039548567077700702555331648082451009824453967036549721368853838117628322792150331306564301899614910769810496649748593367377380791571612119767144418857038733989931665405218608714684212661456750279030846151377529322417961521371694591841111101889781539839405094471668407106919487937661589358010278371972979149769265956331880322749300793928130687218652454469887125506461110629560831868142953509230512055256694346048927573002513400248281893787733149583215228754847847798421219551408264681198852111046852622293811477145090034119950098438941371405477133943606927314051991777575116154344053094772846086225151361853317858121852727437074528919518001622086614122504107199419955554131348413917967526515344955225708124586623899531486934196682402370932464387098581899009241685898438627368799430284198080635512151391713704839534564504771857846003620288472346454670123401429126939160880330825947547424683442966298994603329811546932899733026344716906628430585111849825535778170473385618299196045040140196593365788334315998313225751568024713461290847141155858319425074179258863829661376487349118071471339429880316589571166410916651599251787634217786873442622085416047605532058761944112499825103186310570925095527016072533651832847686085405915249905469379844443488450740408913903358954046642860986468537662618651606234490835676959347704508608492029393758651871339309275251146444620715302207923478818699408597998667732864697014521482994836964839172842281755353072189570927366929044554587234739595950715375331371416775279980071165468933990226512740968372592445466445615197331327155938583220842150555244073746078278915584120020534184)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [11419032458559254435516011775027628850900419364,11419032458559254435516011775027628849021371217,231605493601892367430767033976433010170858858145423450814591260058613348877163,93544713900517412335747168461026335680735841928092,934078010593114832589353436509972247653213914957898567929505370309484136902472614782378198992529397171182,1682768779067429073526600360658671017219179104198064430624623626199690121723444471113699738623]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 8491701280977533404226414348579205934724365488659212602786769958093409680322235812138662972085481320341269574796066527116866849312696602218979840644452660531270129940957440196735850221033602419392419572555197022439127011043404079108952653875933821135775633004625644933767961163115861661821028503833087215000317096596199369180321173780819349822942727686241657761701712777134290049298434289789813217869746197359826705023137297415303769708213978340381632746252808264681463012540833370328815159928448603378963805271988455984502006179373931113466004397603275666638473054121360473097067854630984468617469486866500311840270931012652858765302992843899419367456303017784199919023476051849182365471085323807448094436541830898921604434895603788507063589167717418440926597083255367275945483651873671484596249734093801255023797191103830302447073549655664048474661250852412774926606511194777814671954249646952263885740380753640621657087877657523639719349276386519355671710260204495947323629906750911377834084809526715366901691457856728607189288127270407592025480498611436179051716117907304075572384143252652445244954335087541006703880576331184300416476899160318540518283645751732456310893295114226095786111256206245371814378845282092497221836436650391471207074664398564562446896377769307072066207061329195672337659554936290759078579724576895856730835658831028846133995874737874325322938824405018746970379891900119674781757480611499090151714799211334806268376994002358637325699587586470711369556867560353387007950338918900834755307394200470196824040550322731482967745450351507916739447137150791590933183126803673765399133626637139841745397706821117771617473917239378747349621646780814436151524084219257408452673229123144419847622542188981001652715783551327312165682532203722763676036084810807645979460831721203952058765006364980314043949780189990953063388097903358975345997516590980025289233046139954567494551011760358313258426722490908346890527019739814154265634930353047536552661043817672745529884349181928747785150405247240892387588146691514559434331577453315386869461839300482367744068162691494446086674036253431542043196474912132037654296289889507586996198936684510947422587880671631496238525923125340101514459032292210744344935885186046718646212154907199512429432598255772886685777413818476813151386840958440927072391969645193815965708061777927901909775701360632648584929474509211439475888819974400207176780026897068280344493955302061957039530792191257856789904168154406929640169789170250333451656797714999041440133752473386546062526632208856307883170097455522034530720894568464371946272255074920092003150547268712362011181364406089631037154064526052278454922116143047066157262139367566134597562485373767346646323672045460785616978671589600894617690561211205747704)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [1393924860663971488710450656131302349390956]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 109 s26 17408 (Replay.Compact.unpack 109 17408 11877012092692233495397682024693481566791880004222158120653859100143594822997378345630971958141957287563375191822177144312307878923974608186969859143310290360743227133211974328119417612420298643500458414035791427659013177602903842354256029297364821938310915243968600808826274563435088445667036011207586887601976718491984794564688012713036159967988573090302894820096702937962488819946499000294325370946186185144819424771826201537984235503908055387498086919299920042588124718873569042486510016196218027314729884688658948235312452659016298289771715879147754724001048554399401)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195436627847391192387788052020093273003949045377957172535623680 := by
  have h := step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))) 17516
  rw [show get s27 17516 = 115792089237316195436627847391192387788052020093273003949045377957172535623680 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have bit8 : assign z 63 = true := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 62 = false := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195436627847391192387788052020093273003949045377957172535623680 : Nat).testBit i → i=41 ∨ i=124 ∨ i=127 ∨ i=157 ∨ i=168 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195436627847391192387788052020093273003949045377957172535623680 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195436627847391192387788052020093273003949045377957172535623680 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195436627847391192387788052020093273003949045377957172535623680 : Nat).testBit i.val → i.val=41 ∨ i.val=124 ∨ i.val=127 ∨ i.val=157 ∨ i.val=168 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
