import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 20341837570051) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 7231862348606289805445)))))) (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (leaf 22541666230281) (.fork (leaf 40134926016521) (leaf 40134926082057))))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 92919001325701) (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828)))) (.fork (.fork (leaf 7379454317793297612932) (.fork (leaf 41232558546947) (leaf 111609893707907))) (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827)))))))
def trieLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 81000834017453136196747268)) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 95118293049477)))) (.fork (.fork (leaf 112711552966797) (.fork (leaf 25840603766799) (leaf 7600842263877932630150))) (.fork (leaf 7600842271574514024582) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140))))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 6493974569610265067656)) (.fork (leaf 7674638247921714299016) (.fork (leaf 7674638256168252850316) (leaf 14844950634499)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008611373187))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 7748434236364146507923)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 46732801122323)) (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 86321931657363)))) (.fork (.fork (leaf 99516071190675) (.fork (leaf 99516339626131) (leaf 117108525670547))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 117108257235077) (.fork (leaf 99516339626117) (leaf 117108525670533))) (.fork (leaf 117110136348821) (.fork (leaf 7822230218758660702340) (leaf 1237015)))) (.fork (.fork (leaf 47830836387863) (.fork (leaf 84023517546404981246148614) (leaf 100615582834835))) (.fork (leaf 100615985504407) (.fork (leaf 118209782161559) (leaf 100615985488019)))))))
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (.fork (leaf 1253401) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 101715631349911) (.fork (leaf 119309428007063) (leaf 6789122479188201341064))))) (.fork (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 1269787) (.fork (leaf 50029859659795) (leaf 87421711769747)))) (.fork (.fork (leaf 102815008792731) (.fork (leaf 102814874558611) (leaf 120409073885339))) (.fork (leaf 102815008776339) (.fork (leaf 120409073901723) (leaf 120409073868947)))))) (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 88521223397525)) (.fork (leaf 88521223397517) (.fork (leaf 121506840682651) (leaf 86322065875085)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 6936696433977169445004))) (.fork (leaf 8117414157133615939732) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316))))) (.fork (.fork (.fork (leaf 8117414157133615890572) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582))) (.fork (leaf 122606218076311) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104910)))) (.fork (.fork (leaf 1318945) (.fork (leaf 18144022437905) (leaf 53328528793625))) (.fork (leaf 53328528793617) (.fork (leaf 88521357631641) (leaf 88521357631633)))))))
def trieLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123705863954589) (leaf 88521223381137)) (.fork (leaf 123705863938201) (.fork (leaf 123705863938193) (leaf 8265006124671624741008)))) (.fork (.fork (leaf 1335331) (.fork (leaf 87650737709102135901454371) (leaf 94019318472835))) (.fork (leaf 94019452690563) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))))) (.fork (.fork (.fork (leaf 1351717) (leaf 55528894275619)) (.fork (leaf 55528894308389) (.fork (leaf 95119098552483) (leaf 99517413499043)))) (.fork (.fork (leaf 125905692565667) (.fork (leaf 125906229436579) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 125905424130181) (leaf 99517413499013)))))) (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 8412526037914533249156) (.fork (leaf 1368103) (leaf 25841275035683)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 100616656707747) (leaf 127005875314855))) (.fork (leaf 127005875298467) (.fork (leaf 8486285992611741450374) (leaf 1384489))))) (.fork (.fork (.fork (leaf 57728185999369) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 101716705222823)))) (.fork (.fork (leaf 101716168335497) (.fork (leaf 128105521160359) (leaf 8560118009301034123428))) (.fork (leaf 8560118005452542083208) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)))))))
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1400875) (leaf 102816082665643)) (.fork (leaf 102815948431523) (.fork (leaf 129205167038635) (leaf 8633859947400709554314)))) (.fork (.fork (leaf 97318390292645) (.fork (leaf 97318390292621) (leaf 130304007577771))) (.fork (leaf 95119232770189) (.fork (leaf 130303739125925) (leaf 130303739125901))))) (.fork (.fork (.fork (leaf 97318390243469) (leaf 8707709976289488486564)) (.fork (leaf 8707709976289488486540) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 131403384971431) (.fork (leaf 1450033) (leaf 26941189333009)))))) (.fork (.fork (.fork (.fork (leaf 132503030849709) (leaf 132503030833321)) (.fork (leaf 132503030833297) (.fork (leaf 132503030800529) (leaf 63225475784739)))) (.fork (.fork (leaf 133602945179827) (.fork (leaf 133603213615283) (leaf 133602810945699))) (.fork (leaf 133602810945683) (.fork (leaf 133603213631667) (leaf 133602945163427))))) (.fork (.fork (.fork (leaf 133602945163411) (.fork (leaf 133603213598883) (leaf 133603213598867))) (.fork (leaf 1482805) (.fork (leaf 33538930286613) (leaf 33538661720085)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 101716973625493) (leaf 6936804533563976614036)))))))
def trieLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002857884217955877012) (.fork (leaf 9002857885867424645268) (leaf 1499191)))) (.fork (.fork (leaf 105015777091751) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))) (.fork (leaf 9076653869361651925142) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))))) (.fork (.fork (.fork (leaf 9076653868811560468630) (leaf 31339638497305)) (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 66524279021593)))) (.fork (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 136901614297241)))))) (.fork (.fork (.fork (.fork (leaf 136901614182553) (leaf 9150449853405299277976)) (.fork (leaf 1531963) (.fork (leaf 105015911211163) (leaf 138001528610971)))) (.fork (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))) (.fork (leaf 9224227824150619963546) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882))))) (.fork (.fork (.fork (leaf 95507501207548606221221916) (.fork (leaf 69823216607263) (leaf 105015911309487))) (.fork (leaf 105015911309471) (.fork (leaf 140200551866551) (leaf 105015911243935)))) (.fork (.fork (leaf 140200551866543) (.fork (leaf 140200551866527) (leaf 1613893))) (.fork (leaf 55531042054213) (.fork (leaf 55531042086981) (leaf 55531042021381)))))))
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117111747322053) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (leaf 8412634141899923931268) (.fork (leaf 70) (leaf 198))))) (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)) (.fork (leaf 15503909063) (.fork (leaf 14430036103) (leaf 15503777927)))) (.fork (.fork (leaf 69521130762156212991049862) (.fork (leaf 48933703852103) (leaf 44535120453641))) (.fork (leaf 57730333745223) (.fork (leaf 57729259986953) (leaf 114912455614661)))))) (.fork (.fork (.fork (.fork (leaf 128106595147973) (leaf 119310502125705)) (.fork (leaf 74) (.fork (leaf 202) (leaf 817072465783336024931681452042)))) (.fork (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155))))) (.fork (.fork (.fork (leaf 70730204155725631133859978) (.fork (leaf 44535388921925) (leaf 44535388921869))) (.fork (leaf 51132458688581) (.fork (leaf 59929625469003) (leaf 114912724082885)))) (.fork (.fork (leaf 114912724082829) (.fork (leaf 121509793849541) (leaf 112713566560397))) (.fork (leaf 121509793849485) (.fork (leaf 8707854109071898083468) (leaf 44535523139655)))))))
def trieLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 101553901350691461298487368)) (.fork (leaf 101553901283135817486237712) (.fork (leaf 132505178579145) (leaf 132506252353741)))) (.fork (.fork (leaf 132505178579089) (.fork (leaf 132506252353737) (leaf 132505178546321))) (.fork (leaf 132506252353681) (.fork (leaf 63227757764691) (leaf 63227623530515))))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (.fork (leaf 133605361377491) (leaf 133605361344659)))) (.fork (.fork (leaf 8043744303020015894674) (.fork (leaf 48933972254741) (leaf 102762974726248130400632900))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))))) (.fork (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)))) (.fork (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (leaf 1761367) (.fork (leaf 119311441748167) (leaf 135804250415303))))) (.fork (.fork (.fork (leaf 119311441649815) (.fork (leaf 122609976631495) (leaf 118211661586583))) (.fork (leaf 122609976533143) (.fork (leaf 135804116066455) (leaf 9076798002144061571222)))) (.fork (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 48934106603545))) (.fork (leaf 66526426882073) (.fork (leaf 53332287332425) (leaf 66526963769429)))))))
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769369) (leaf 66526426767385)))) (.fork (.fork (leaf 123709622509781) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033))))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 104576584825608357357961242)))))) (.fork (.fork (.fork (.fork (leaf 122610379350219) (leaf 122610245001371)) (.fork (leaf 120410684874907) (.fork (leaf 9224371956933029675162) (leaf 1810525)))) (.fork (.fork (leaf 68725987057749) (.fork (leaf 68725718556749) (leaf 123709890978005))) (.fork (leaf 123709890977949) (.fork (leaf 121510733455517) (leaf 139103053766813))))) (.fork (.fork (.fork (leaf 123709890928845) (.fork (leaf 123709890928797) (leaf 123709890863261))) (.fork (leaf 139103322218653) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 1826911) (leaf 53332690034719))) (.fork (leaf 69825498701855) (.fork (leaf 69825364451359) (leaf 69825364418591)))))))
def trieRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123710025195735) (leaf 140202833862875)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202699612375)))) (.fork (.fork (leaf 9371954918371161194702) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118))) (.fork (leaf 9371954918370892693662) (.fork (leaf 9371950412022486253726) (leaf 1843297))))) (.fork (.fork (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 123710025179297) (leaf 123710025113761)))) (.fork (.fork (leaf 123709622460577) (.fork (leaf 9445746397716005191888) (leaf 9445746397716005191840))) (.fork (leaf 9445746397716005126304) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)))))) (.fork (.fork (.fork (.fork (leaf 63228831637603) (leaf 63228697403427)) (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387)))) (.fork (.fork (leaf 133606435250403) (.fork (leaf 133606435217571) (leaf 8634112179769926238370))) (.fork (leaf 1876069) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756))))) (.fork (.fork (.fork (leaf 107598678058756990325784612) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))) (.fork (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (leaf 61029808136231) (.fork (leaf 108203214782563847118798886) (leaf 131407277777095)))))))
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128108608413863) (leaf 131407143297191)) (.fork (leaf 1908841) (.fork (leaf 57731273498665) (leaf 66527500754985)))) (.fork (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225))) (.fork (leaf 132506789404901) (.fork (leaf 136904835916005) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 136905372803301)) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899593)))) (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (leaf 1925227) (.fork (leaf 61030211084363) (leaf 131407546245323)))))) (.fork (.fork (.fork (.fork (leaf 130307900137643) (leaf 131407411765419)) (.fork (leaf 129207851638955) (.fork (leaf 9224444023324234498218) (leaf 1941613)))) (.fork (.fork (leaf 68726792478821) (.fork (leaf 68726792429645) (leaf 110016382146554406048989228))) (.fork (leaf 132507057873125) (.fork (leaf 132507057873069) (leaf 130307900350637))))) (.fork (.fork (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091565))) (.fork (leaf 132507057627309) (.fork (leaf 139104127590573) (leaf 130307497500845)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (leaf 132507192090855) (.fork (leaf 140203907735787) (leaf 140203907735783)))))))
def trieRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 9372022478413690945710)) (.fork (leaf 132507192074449) (.fork (leaf 132507192074417) (leaf 132507191877809)))) (.fork (.fork (leaf 132507057856721) (.fork (leaf 132506789224625) (leaf 9445818464107210014928))) (.fork (leaf 9445818464107210014896) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288))))) (.fork (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395)))) (.fork (.fork (leaf 7852679267) (.fork (leaf 7852679251) (leaf 7852679219))) (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979)))))) (.fork (.fork (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330419)))) (.fork (.fork (leaf 7718199347) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515))))) (.fork (.fork (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731)))) (.fork (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309182643))) (.fork (leaf 75566940623010503428030642) (.fork (leaf 68727597867123) (leaf 66528306159717)))))))
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 68727329415221)))) (.fork (.fork (leaf 64329148571733) (.fork (leaf 64329148571701) (leaf 64329148440629))) (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661))))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576181) (.fork (leaf 134706483732693) (leaf 134706483732661)))) (.fork (.fork (leaf 134706483601589) (.fork (leaf 9298276040562678857908) (leaf 69827109511283))) (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 69826975260775)))))) (.fork (.fork (.fork (.fork (leaf 69826975260759) (leaf 136905775538407)) (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204310421735)))) (.fork (.fork (leaf 140204310421687) (.fork (leaf 135805995376823) (leaf 135805995245751))) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)))) (.fork (.fork (leaf 9187586568371679461560) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672))) (.fork (leaf 69827377979507) (.fork (leaf 139105067229371) (leaf 140204578857195)))))))
def trieRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 70926889492541)))) (.fork (.fork (leaf 114852675792889672658419804) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (leaf 9445872513900345131196) (.fork (leaf 9445872513899808129212) (leaf 9445872510601273245884))))) (.fork (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)))) (.fork (.fork (leaf 9445881521099734106302) (.fork (leaf 9445881521099733975230) (leaf 70927023841401))) (.fork (leaf 70927023841377) (.fork (leaf 70927023808609) (leaf 3187075)))))) (.fork (.fork (.fork (.fork (leaf 3195139) (leaf 3252619)) (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023)))) (.fork (.fork (leaf 3514795) (.fork (leaf 3178765) (leaf 3326221))) (.fork (leaf 3375377) (.fork (leaf 3457297) (leaf 3490065))))) (.fork (.fork (.fork (leaf 3277079) (.fork (leaf 3408153) (leaf 3473689))) (.fork (leaf 3490073) (.fork (leaf 3522841) (leaf 3359007)))) (.fork (.fork (leaf 3408159) (.fork (leaf 3440927) (leaf 3473695))) (.fork (leaf 3490079) (.fork (leaf 3522847) (leaf 3391779)))))))
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375401) (leaf 3408169)) (.fork (leaf 3424553) (.fork (leaf 3457321) (leaf 3506473)))) (.fork (.fork (leaf 3359023) (.fork (leaf 3457327) (leaf 3506479))) (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565))))) (.fork (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3178813) (.fork (leaf 3195197) (leaf 3350935)))) (.fork (.fork (leaf 3547567) (.fork (leaf 3162439) (leaf 3211591))) (.fork (leaf 3227975) (.fork (leaf 3260743) (leaf 3342663)))))) (.fork (.fork (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3293515) (.fork (leaf 3178833) (leaf 3244369)))) (.fork (.fork (leaf 3391829) (.fork (leaf 3473749) (leaf 3490133))) (.fork (leaf 3539291) (.fork (leaf 3318163) (leaf 3375457))))) (.fork (.fork (.fork (leaf 3408225) (.fork (leaf 3440993) (leaf 3490145))) (.fork (leaf 3514795) (.fork (leaf 3391845) (leaf 3424613)))) (.fork (.fork (leaf 3457381) (.fork (leaf 3457383) (leaf 3309933))) (.fork (leaf 3285391) (.fork (leaf 3482023) (leaf 3375481)))))))
def trieRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553)))) (.fork (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847))) (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479))))) (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (.fork (leaf 3539325) (leaf 3359103)))) (.fork (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3441023))) (.fork (leaf 3473791) (.fork (leaf 3506559) (leaf 3539327)))))) (.fork (.fork (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 10201653272) (.fork (leaf 12885426183) (leaf 12886007872)))) (.fork (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 105562780467216))) (.fork (leaf 105563317338136) (.fork (leaf 105563719991326) (leaf 105564659515436))))) (.fork (.fork (.fork (leaf 105564793733166) (.fork (leaf 105565196386356) (leaf 116560312827956))) (.fork (leaf 12885549120) (.fork (leaf 13893107776) (leaf 116561118134336)))) (.fork (.fork (leaf 123158187999296) (.fork (leaf 125357211287616) (leaf 131954281152576))) (.fork (leaf 136352327729216) (.fork (leaf 138551351017536) (leaf 139650862661696)))))))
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
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 8] (by decide)),⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨(m.upC 0 1 [2, 16] (by decide)),⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 5 (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [11, 13, 1] (by decide)),⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [13, 25, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)),⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨(m.upC 11 1 [10, 15, 27] (by decide)),⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [14, 8, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 28] (by decide)),⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 13 (by decide)),(m.upC 13 1 [12, 15, 9] (by decide))⟩,⟨(m.upC 13 1 [12, 15, 5] (by decide)),⟨(m.upC 13 1 [12, 15, 45] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)),⟨(m.upC 13 1 [12, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩,⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 47] (by decide)),⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.sepC 16 (by decide)),⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)),⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 0 [27, 3, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [18, 27, 3] (by decide)),⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 20 (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 17] (by decide)),⟨(m.upC 21 1 [20, 23, 5] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩⟩,⟨(m.upC 21 1 [20, 17, 5] (by decide)),⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 7, 55] (by decide)),⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩,⟨(m.sepC 25 (by decide)),⟨(m.upC 25 0 [27, 29, 9] (by decide)),(m.upC 25 0 [29, 17, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩⟩,⟨⟨(m.upC 26 1 [27, 30, 18] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 59] (by decide)),⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩,⟨(m.upC 27 1 [26, 19, 11] (by decide)),⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [30, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 29 0 [28, 31, 25, 21, 13] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩,⟨(m.upC 30 1 [28, 26, 14] (by decide)),⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 39 (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩,⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨(m.sepC 42 (by decide)),⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩,⟨⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩⟩⟩⟩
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
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.sepC 44 (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨(m.upC 45 1 [44, 47, 13] (by decide)),⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩,⟨(m.upC 45 1 [47, 61, 13] (by decide)),⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩,⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),⟨(m.upC 47 1 [46, 43, 15] (by decide)),(m.upC 47 1 [46, 39, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 1 [43, 39, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨(m.sepC 49 (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩,⟨(m.sepC 52 (by decide)),⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩,⟨(m.upC 54 1 [55, 52, 50] (by decide)),⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 39] (by decide)),⟨(m.upC 55 1 [54, 51, 23] (by decide)),(m.upC 55 1 [54, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)),⟨(m.upC 55 1 [51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩,⟨(m.sepC 59 (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.upC 61 0 [63, 53, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 0 1 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨(m.conC 10 (by decide)),⟨(m.bitC 5 0 (by decide)),(m.bitC 5 5 (by decide))⟩⟩,⟨(m.bitC 7 0 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 7 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 10 3 (by decide)),⟨(m.bitC 11 1 (by decide)),(m.bitC 11 3 (by decide))⟩⟩,⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 11 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 14 1 (by decide)),⟨(m.bitC 14 2 (by decide)),(m.bitC 14 3 (by decide))⟩⟩,⟨(m.bitC 14 4 (by decide)),⟨(m.bitC 14 5 (by decide)),(m.bitC 16 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),⟨(m.bitC 19 3 (by decide)),(m.bitC 19 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 22 0 (by decide)),⟨(m.bitC 22 3 (by decide)),(m.bitC 22 4 (by decide))⟩⟩,⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 29 0 (by decide)),⟨(m.bitC 29 1 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 3 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 4 (by decide)),⟨(m.bitC 39 0 (by decide)),(m.bitC 39 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 3 (by decide)),(m.bitC 41 4 (by decide))⟩⟩,⟨(m.bitC 44 5 (by decide)),⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨(m.conC 10 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 50 3 (by decide)),(m.bitC 53 4 (by decide))⟩⟩,⟨(m.conC 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨⟨⟨⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨(m.bitC 61 0 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩,⟨⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩,⟨(m.bitC 62 3 (by decide)),⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 31 0 (by decide)),⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩⟩,⟨(m.pairC 11 0 31 0 (by decide)),⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 21 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 31 0 (by decide)),⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩,⟨(m.pairC 31 0 38 0 (by decide)),⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 47 0 (by decide)),⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩⟩,⟨(m.pairC 31 0 59 0 (by decide)),⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,39464374274,43759341571,39464439812,43759407109,43759800328,81367350284298,362875617185803,433244361363468,327692318838797,362876690927630,362878838411279,433247582588944,433251877556241,59379802542100,340889143185430,464034445496343,393666775060504,376077273894938,376077810765851,499224186818588,57720213534,62015639583,57718050848,62013018145,195734815412259,178140479787044,230921334984741,230917037920294,459649822396455,477242006474793,58794086444,63089053741,63089512495,178141555494963,178141553659956,204529834561589,239718501879862,459650896138295,459650894303288,486039175204921,450852653797434,486039173369915,21745864765,32174977212080062009406,490439906529346,490439904563268,490441517404230,490440978436167,481642737930312,34536448719079703908425,244119231500362,525629111111755,512434432610380,525628572143693,244120844341326,525630184984655,521231599505488,525629646016593,516831405510738,31410196564,33021464663,31947067480,31946543193,31945494618,33020809307,33020285020,26576785502,22281818207,66311589984,67385331809,65774129250,65773604963,65772556388,67385397349,66311000166,66310475879,66309427304,67384741993,67384217706,67383169131,60941766764,56645750893,302267762492004626020765806,274910391472239,266113223659633,266113222611058,274909317206131,274909315633269,257312835670134,257312834621559,257308539654264,547622564827258,547622564302971,547622563254396,556418657849469,556418656276606,538822176313471,538822175264896,538817880297601,279308438048898,266113761120387,266113760596100,279307900653701,279307900129414,547623101763719,547623101239432,547623100190857,560817241297034,560817239724171,543220758712460,543216463745165,279309511921806,556420267085967,560818314645649,560818313597074,552017925607571,552013630640276,3723878398533908715133967536278,295012731564574974149791896,3367337155829698736959615799457,2416152742,10469216424,36780085418,40538181806,44833149104,116561923903675,402469848453308,411265941475517,398071264547006,398071264022719,411266478346432,402469311058113,402469310533826,411265404080323,411265403556036,31289353326164871090373,33650536567599693697222,191337842970825,186939257491658,472847183614155,481643276636364,468448598134989,481643813507278,481642737668303,226526510551248,222127925072081,508035851194578,516831944216787,503637265715412,516831405248726,111947714778,110876397787,461828554846755158853521629,473913975381508598435877086,113021456607,102823137514,113023684844,2436495720376259463441191375085,297423793991242605182685422,308311653576219430940381424,28042366043830084112626,267200943162201960253231351,308304126367774272855937272,27747218134252147839226,37783417958417406103804,2991065041759606170366186557693,470287788290532664729211138,67797605706495997883648211980384342279,301055294375075096216506635,302266581756288517379789068,309521760077484981921517840,461828407236833154376339729,3535697001172510454354219766036,309522645521242297663721753,111948763418,309522645683343297752043805,256320609110236662459961641,111950074154,37634727005355653271852,301050276302176920407773485,114095001902,284125610047548079492993328,295012731672674566863458609,3723878399419406515654096589106,2079960525695456527984223686963,2535609513438380752900200042805,36749283289814641971514,114094805307,301058836456188620449812803,309521760131547963826409796,372358007887384040822149446,115170382151,30992789678531565930422283925426506,297423793991242607867564367,479958604479581744309408081,70457359891139638563532955323616923988,110873776469,115168022870,2832560357779561272978568679771,302259497341767518455140700,24502240263406274219370601326874973,3733780710070000138491606798686,303466651661380148934578528,3723877189608053071699988222305,101209379170,3723878398533908723922275438948,3763492480676610742045980365157,3773381488715303467134850044264,298640689452888005488021868,113021063533,257528946742000473762337135,33650104151658132509042,2476177510334501825987165655411,114094018932,110873252213,295005647186089369313841526,2476107384224474260752938897783,302259202175810550217937273,24015403004543193405155310282772858,3723878399419406482655862362491,116241764733,2535607095586795566837647446398,34831632655246777520512,111949287809,2466271563903663596975080739202,285340734711801393967174020,32470161148251430588807,454574999821002989960434057,3783299521304906568672933286282,3793203040733890019316626395531,116241961356,277154422952952319776017004200585204113,2436495720376259463439580762514,28337117550869238256020,2476109802223759500190170059157,166172485690399667443894345174160052632,23909772878986988360089,32321614270791040504219,297431911243254763545629084,3793203037191682791817545257375,32026394321216353145249,470287197922664710911758755,30506011840789780536690616122511780,2466254643221995685269370573221,2515763782460643948986347032999,2515764992124333326563903803816,2515764992124405384157941731753,2515783127635229254868411617706,278084522940520851268702635,2218658173032152683010557219244,2387030109256474025168583266733,2466258271770738362762127217070,2515764992124405432545580159407,170161387157173928150219507070226403760,2278072040624667082946726859185,170161387127454901184551946952273564082,2466254643222374073399976661428,3763492480381408751883483222454,33945143970446965805495,34535439789602838221240,29517817271173190390201,31583672463447323906490,29517529023204852634043,29517817253581004345788,302259202175839138057458109,406215605132538870822867390,336094070185619924984598975,324003336069812544786796992,308303831273901293110202817,308303831273901288814711234,406215605402765844656951747,253902021276796855387787716,279289906697023172663087557,1257898213499503969488221245894,3723878398533908715125376586183,84415795567524424396280674722102874568,696981374102595161235098419262847787504073,493256788495342665231176138,4278468278593876283036271448523,4209138803052015969734732485069,115167760846,115168219599,4129886453165805148516367045073,113023029714,105505526227,475112864947218479671546325,475123491568991181428036055,484794307758040261008232921,489630601404366731524510171,109798920668,282920816586847326348251613,282920816586847324200767966,282920816586847320442671583,282920816586847328495735264,282920816586847322590155233,282920816586847330643218914,34536232493511633539555,30255578934535570723300,34682797512225863111141,28337333750042583896552,28337333719256258318827,19797969280834683930549271726264813,295012731618624756815860206,3819512132756705776,302267467019820483630141938,302267467019816075650634228,156867889997223168684656616128699699702,2476164203885642158507327033847,2476167837747515523384649093624,264782796933714012697235962,2466254644403037751711425892860,411048357058066173695496702,504135645168392620147872255]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 58888857360054318240445910870519994089877658853965959878245312492855695862846010611536833628311234009778704280733569929178789075411289371885375000567778442775488425196372981777267063888705543190682332788218088957475409659008562028591167192830181628290685770347367652964988737006128724208081950511569719864791014205531740937108913379897726349798593903327301492614695027213465840642702139866847661681141008748478315673268042974585452199817682387511666426714119172543254203177350324069685914481065586626616786383623866089634247997654669036825415137911533939267045352532562661500410414129771716951170929029824639858918038595999126160531177157894868679509959603410852351441553726335233630331328870280908259838725013025952275742591256815931069142004485111274987992747942951018036757819635515644524683810477959097015695061432991560559979088922529287944572271402158209568748559190890825556821548588581663434501800611713757580185211720856184653480761022867683970993703999493473555901458808183841552721112353749562593508186393915303868372931324078316059417714289994419109189683272516906746288491073220980836155151413321798828362196072073544741046423800884171965654234534443623898356852090777562966949395652694737288638068838962692083588397589072298675836714194137740149089484798961374665393017109457547996482109842534308938840394710575557912444631080383632695882611201785821042890645305729883739953269165306914956873984228060268293966677770975358319329037597845947142785716946350669178541252514842133055336779429856489538690866542397523059745127609906184984034848851950425573340577334302633212977118498125583905975670194595542697923776608542539258063806001470125585936702608471523303102702058448985455293176221889010968659815977404716969094844274655238073614798963236883327147334994114632047699191193083531805095448477682563343722313045831470696882270022301776313804257613776688374649112813547297772960859724075260764831193030800624380974744669407831694564756465028315923534259098206283317841321855995797229350409644932391800506223747440482675507279410978837197445527196510998110661884940409275519658487772014064377986295277703549827381968040095029523381431518788941874177414176140064430122131787907769504368262940407468012354386249129913971255949348097465961605324413906566329584073030991573651080343971590024059611123734701500173038960472756055442470621860959554632180708141881658365942213914582694106844660220251962185652848641286291418652411949990003804297282390995405315081414225034607341519252270410086548745207650460012686600457497733599357532982581656281892079055015626698719072871523325992063111606463447011047401627326211361066637907472038282366163199974187587382187001886908097902966697685561231161788406443132816715680911503647687367809226742709442798398180477853817468717269847624323984416747758558232560105237440454393214640767435632627509751036927420130617290879573615187400332229595818322296456190299722733953783968245676293015997816216280028737354670939204480272278050877090496884782770167927622579384640451574065498544866089115177750364448257350185415556066448788222211361123795057678810709516869033132920304351646165955425438979784328847237680965450830138445874828553287286886506977690729451400174383458148812604595085021802882976623070284856692799508979191901320103659287645106616285788016968390616328844130172570347112483588153244436048918972469421401631355690493619689241933326979449861812577143221350807471745770189933500424910897348519870597228635956820286937696447574135776144613014304405610838727298818216863647771206788929484877562438769587959427355240619714454238033111972515420447398930665471977154428856399082577462846744912180010281571444752349330380434066221490372536104723657741802180866611997013224218799305741231649675456757567058628329097295885076295259537945589197087629166099457784985853378472036796933565952486912523298876928451302058138529415533254740017018090280560911061999136080025452386629772761238251371025549134112521216984322160167253029698182339487589187093649735688153883020066567516444267076277815895568799484557914140151972389923466438280721687934134382044336877912314507690056187899093115084486650421080408814090519956803139935636863448803432866252245048978666903177218715190033900581580660674838133748578163366568176755792193908562398383506055349310586569582887683176833873342420764252767671085151375589481690690399819006978)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [166173297343346817027320409715485774336,160190797717480926928280161294508757508,24015403004543045831202720606360081,2079965362136568718453262357020,36306615475246240862754,10304672454427731070294098092790310,4209129124560900398920000541223,37783526057994817868329,483583020178604684298752554,287759176754973586400645677,4107742508908417583,295011108088942715088802353,37045314008291889779251,28337495925805704811061,295012731672674566862410294,86238410041219892419962366927752985415036233060921,2337507670653596706381431476798,15578742729772703643040896451088967,36455018197933184127561,32322082735325394735693,28042438110221288936016,27156489905753658495571,1862070986719092325309359886940,31879811277092125315678,2337478651710892959462247535199,1274166735480272073760805750426476581229155,264782796933714014039347813,736385646435851453441022134830014390995975022057886316,285340734711810198651146861,259947093583189105867264623,2436561009897618968197820125809,276876482852898333780480626,77049926259,301058541308287839143498358,227305653569584767202923129,2228556853214911784722152952442,4143813095423578747,31289353326164872172156,2466267943767591090154230518402,493260478438632557954404997,4129890079943263992403891163782,696982703330798934589699265315005591982727,257528946742000473762337420,303470489268775985860317838,135596834322724938003780128137981989519,1045472393785732161168188804388404248711824,232136189759849295519191700,2386991415807583766335438623382,295010812923025336249750167,36749337333015270101656,2416735833167915194939288621723,309521760131583148199023263,36306507388855183970985,309521760131563365848552106,297423794045288006176936619,2466271568626570575564973413036,302267762492004611255800494,2515783127635283298063940063919,2228552016921805903403476587185,295005647204103770776638130,284125314881608709078586037,357850307612056555664675513,3723878398533872664338930373307,67797524626382444011397843746247807677,264782501767774641478079167,2268154009510857614275298366145,232140323415804269529699010,24015373314535170207209913720804036,140914395432104807003874669159294046918,475123491568997776618754764,276871759855834540557341389,33797822254624552358607,295005647150023189973275345,20284826335851861729320266833138386,22717170333583424771511195684868820,2386996253282290156061313077976,3882326258719940343936451810010,227305210955813388692919004,5709682301696517132684382637595283649372754660,232141061844209301687636711,33945143977044304171760,11419370059209180705282764206051896842902311725,3060255481682175350000681489198,232137076789023220387844925,4594082886394811198,37783417916627104863039,35126834603619243168576,33208084958790971986755,1901671767873459075158502282052,37634745028553745961797,291384330359841057743475526,272041074776381591135359815,309522645611327484350403401,279289021235282238562308939,2387033729982662171969127093068,2169124850849731419436969726797,1225162086959669580274461095535121117745998,2535609513437822187798076265295,2535602257226753569969767322448,1393956765868269497017710718872706927825746,33831970449157917228006705197618003,33832128924828120053757393903424340,1197921552703522932728223795431397799236437,37045548195469024039767,2169128477774349893546155840350,2337514925536680037839022494565,1743228743095197694121862140775,2268180609716298340578940162920,430393531643407235837727594,156867889997223168684656622728185385836,296213834703536110908838766,155537363669712743397447774189347935088,307102431815925334666122099,165508034357877941549763662685065450359,142243623378374542994087395796564579194,37634727007558166057851,155536227854774942888634960038787552125,2387033729982662174168150741904,232139437827973541247882130,1901701993380420958878332621739,253902021745186611139285932,1393964737828383401722134211399128792208301,5709682301696517132684382194459074923416294319,307095495515865831752831922,163512407106055497606972960848680129459,309521760077484977357624244,2535592584787088904016773518261,170161387157173929478655296354956350391,301050276284162521898816451,85080734143383198392956350007671034821,93547479481507397958255194180340862143845038560214,92815345749835000119780699085401423287716140815322,309521760077504764539868124,309521760167611957567558622,1862070986719092325310701671391,2228539928253725423486414689249,4090423489406832080061607646178,2703930645407206172174588515299,3050406366572054293003138372581,291384329783294536016401384,8563954436618376301135137823358614712854123498,421298585929092998720465151525289088849348887366637016860915143660,461828554846766162560095214,166838235523039387763835508649670710256,302259202175839142352950257,33507630127427615887603180897866738,2693850619857224027070871639028,309521759915375181712626678,1225144142057198021895732587841534763734007,186765945317449330905674259475242554363,15578683321949887404290549089309693,4209138803052015969735537791998,89162127075854955547728017654987002287203293336575]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 393430018560284569197153383116685024466149580911294702324197404221624910709425898099834769891200492841320613589631435502224920541901537901732511704111002290723872162760753460469286281964970926868093778754674663807593705360127703038120673278023308039973178759335262349803190290579619795842893224554097400555105128691355142312625699393593882991895859324196453923290546854165840571630372724014137653931849243297444728115506614656613660683417949159338486980191828429497305968789621904149115622457250645638488604864792157156032578674662585194732616798714983646322258802964788401212901247558926416063234101342856154603874861364992797620460931733938217577027530264977868070632699659452954073476568982125038491057581370230925623711090898696763796831109872067474910683141409980204077810215046172693528731884237440896024320284349873959964590317777075411173720261058599664296716366009751491685375779706923304750362533109840436190434963855696416425146683306398667530619081474650672703460283207899222894612097697217921077888688344482736247472667476427673806973979970929637502801753204590610505659311572063124944207753950597931469829613713386313936086498410614704770578979658367558165672733459937767361435385359887495380299181074635659906176694460652897670992466694664425566510183671838508213862717863425482612749995668298576204613139729948347804958359012381092401984201224881565367123156098098813408444692281692192821288345177348374377558789449255415310291218833654172937665156639813257656250598260731005783267362620254944969363517879693517534389240108209996015730084140836178940542915066742045892105764130734659137000609664322058326217576994592604830788614152377221541005025285624184467307857092500124621123325620325275527699359429597403374682427264504000981107677426445926739487899693810239341169516752438847816499495451860451317194661859462365591738281497487375987180936484590888402205114541522265207382043626980345966741175793829746426666176924414539287298422523779745004673657540566887873317329808532074324144440003815785330696476614364615266116774675978477884585825197019033879147009687393537004900180965888722797502652550491221113021107436390027746260405089173226965282810549913320824913963396627120205897698858347361026143903089320175494515354164522735077057353154010240365501671049008871842849307320224797363379285417371209550218307025240190699390117762196531376733941968695101415660178931947089153904397204833500999743801890179984668633388068621622583673608090782987515710739046933736575019043744320319039235916513787445860018398679113024683896360138252042888669356521857603161248811723276908541959516039780523210048467503113836718899155961398736952100318496927912357303309156675960286927943869253500822373958010642431125411499246629300816497982960477650710913939739912590344619112622448074936373192053813556172169022313817081113463212139125030639487506752912545443276709270908549609262759253518487470079918662150643951991437889786592751390005281537856957935568926317563492063989408140455251410112591155509136434165776440756558523113317014461977154604421621230408523284374665653459748542286479089778126155987020829003770767335821341498236371774747657510352020076202213487422212436585449890946832624066432689167850794483956526788090126733770276298135541090055153652485743431519945247943731036736434379648179254615934020943339778400641712191062980522439309298985399480957542261187338166512561449179820615087842258511038949791479154574309237253536219981543080144802835854866201871643683031434261235135289393896588988552690274992944101621222369591517002402308597003254834473061788258987087148868550996863817024272630451276397414984929267899711738)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [285341177433676756256199682,2842457833022835164153287349252,295010370147117773816501254,257529536695491077269885961,3892315606715947087957032309776,4011157856686458541390476350481,3852701531657929866203388449810,3892315612915062035000160424979,3892315612915062041595351143444,232140471368281353145553944,426764392713056352966677529,8564177683784798918624673400602329491743904795,295005647258153567938286623,308312980876996044913447969,2466273990020326920764349256741,162184315222353895374032518914072777767,11419364609377968146825804879554119413826327592,299841940706057737695695942,299841940201654579430200392,227305063381841007807861840,301050276284162521898292325,2337507670653596726175056696483,160191122354913103394714178018261079213,2436554964677522463775326409920,276872350007501119050224835,2535592584787088897419703751931,2337507665930563710560560649469,10526997206100239854966027213620522425197270402,1393962083348219533963760292871635090806147,264782354121709476276442500,20771653705709708188312414103541126,17363723556930486205332934054909319,301054999191141112865396104,19148862829528684590510480895776137,1045404594313766638322160378827955897505162,124236203214690940100156617822187967494631274517899,345599705576679450970248685269111218517635137925245470961431686599106299205004,20771653702081897117254876334658957,276871759963927531099919759,2466261898843615327814699455889,13470880679266367778733855908855084480144545170,270827720116710870238631315,155536227854774942888689003234315998619,11419027014041464830145055892501989625188095388,11419364609377805867747980109444574352332821917,20284756965271809218648416914838943,154206675261193696308501428277889602977,166173459780896683451999504693614679458,20203617475326897378009158395106727,2416730996874286876269943756200,309522645683363088960820650,307100218206544119268906411,3723878398533872699523302987180,280497946928776286155478445,30506011848043778176238358417937838,276877220794718876200474031,3723878398533656460770491012528,308303831273912283930990005,1393966071032137547139347535950150463657433,32026880723170248693210,421299389520735725034160823544304525343885653466064839766490224093,93547479481510058523656978082633803578448040433135,163512407106055497607063043837954627058,2535592585820268668738229016053,10973240797101630572086985925557503430237099510,11419370053892268722143100714436692791573616125,421299389520735725034160823544304525343885653613800943932984530431]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 14108883280781102068898807780028633670518585608085148112677451845200706817755514554551992439268700242302592189873669332523488213830910417778968771057047602502681901785685475034519921280741425191755867854914960571069565941357275431288893796949494966276859094283895534275835352822113049766315832075050459444326854217087632644797638460813234670254174446015765554560022828515203388212015905380282115789580628838902820964652038593017592612353837248740399185965847206489452875883734368280786315410360025942973019907293373605513884898284284161028170814383893166404042552897688529940268285068679959339739966053998352336452228783884287044146751935622711832666963503917237412265279879628982250574559308353212836595681750382922822592012040818874350631785390433145763580087407434905345604437082486679750150584867118711614862016114274682323549025464959145333402317839846755010236372100859003207260395602393480798279787329008552933222201011235204202802736260795299208923119236707132406132920851076993694517389527438396793833494953363133321262464975480219137315413951403819221738088571535532897230429363845100352623887657053358417301012447009472436466717233911766567672630911721119684883957166596152643126419995158123025983176774402708792627170854484026935570150902764915167802266932744658014214865693688556317793854052374568931626600885929202391276608397666825827981355763911786984942111280781283239565653131235550527567305072036409753866941255955399777972170389252713451288764748371485678194912911138414658846172079705206379792350445973732415082350939995637853138598019225660056849176278149148765848285712621688180142713027455190014939843186700527244416389874427176737516979761171562867469893243026745052293293991866085341904955572213615187815898258572772446814248512739159993845064902502848916201624957750007432753226846251102351926073380133898647920816198400080341073258909328218872998439692606081534807417830360497043154620882488489127310332190723945993563644913658696227404172614950295397368624306812496396545341992122436697258848317688992976587246292364025428544103695240986237137720510147914213761330923072507866862604318583786569276556494836331048543862429512663784772373295861522403687270778305355730548868717533512200871081132348411375305276831758007142330531945545271126351332212594372758451325524065303443547705029969132341431504945762250028983237071302731411649087704888835448597928980436377390089061820042129039175195450632004353212153105347893803513399830428229781498185844516380082965630185133498937044327721288958493013031963313497057736160757829342209491025279971137946069744272619982678479566894875865621756843672666928821069324465970091816885996901284578934406786894300973392861628238768568342126679519439646341360977288851329935042544561454212990999008987829866706539680105743065497044885415583468186283788608057656962499370108260269837923828224789877175971280548306631596735344756271800980633388929386012037975563608488029243059351859400555972276862234948966950111583029999759892383871848393090717567999266063910607706091767223304894836054569558108427361206026608791357366599685078031179202676644875590379497742573347063819005335782494011393447901858980808937341713110269675046836705623159148607085216216289958304501239172244876207004036221561010651360)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1393966071032137519333463370980119157937689,309522645521136743473452570,3723877190198438969443599291933,37783526022810445780513,30992789678531565876401078630061604,10304702164989264791711600574502440,696978715322273208254870365990496103863852,85080896155065975120181635654026565169,79734740531,37634745028553745438260,1393964737828383401719772217404202557937205,11419027014041464830128130635068726145977718326,286549217377184074394113602,276872350151616285113718339,19148496369050663838468216095905349,19148496369051549390322921769408070,19148496369051549390270145211274823,19067366733056565541563028217402952,19148496369051549282183754154382921,286543756636488918612973130,291379459914890260707153483,291386101679608872731809357,291379459914943037265286734,284125905177403645358380623,232139881036389398850442832,291386101247263308504241746,291386101787695263788701267,286550103253245176680158804,247858130048466844135069269,232136929016888057851680342,232141356775963674126194263,1393964737828383401719772217404202557937240,232136929088963244075652697,276872349863381510915495515,19554471397849644947996303708001884,475136182460442759760320096,86238410041219892419962356046387429068046752683617,160191121988451413201047150207471851106,1274166735480272073758887234979801500882532,1225162086959669580272542580088446037399141,2357321966164867800048237680230,1197921552703522923055636484761839100892775,19067366730638566166198817048106600,127620167996461131911213189365128107626,18580588900150926130054084406154859,160191121988451413348621129185427330670,149554783003381232082518597138470278768,19554471382127853062145411762230897,19148862829528684230178511718323828,232140471224124361615480437,276872349863344127520151158,10526997206100239854962399550591855588818687607,156867484368849016611632218903063959160,156867484091520222305033430161469871737,155536227854774942888508846030116492923,20689959498930699800160776639354492,160187552244745882390460400270497420925,473927257325489637652698752,479971886423562783526229633,470300479866645750128580226,484807589702021300225054340,470300479938712141333272198,475136183217170658032096903,493270070889756234952480393,127612865457386420790940138070851327627,1851263690213724078240344193877598519563917,42187464059653253292266685213514553041703345669393824557484668083239687822,127616192158830149749253019072460199568,127614975194466234899862878536487802514,51427510538870490343513086563030767066358518481647359029974684,6277847119133679091477527173821446340483541665316546451190,170161387127454904431341037914886772476,170161387127454905169210800863268837120,154206026224086379454813632982305609474,19797533476369583633666135802910467,33945864616762796939016,2466261898843615327806377957129,301058836402119036642301707,11419370053894946039826073508342352985760077580,3763492480381408760679576803085,19960010633063415109118804873713422,8564509849892149877580648666209347014816569103,301058836456188620181378832,39881383658228796870613430416479360785,93544669299027677778741905505506795311616341874450,301055737060904061247461139,169492148215240293500552862530090833684,3783299521305122719464814515990,2109681964609462905016877586199,232140471170105378160514841,2416750341606096287780224243483,33945864616762796939038,36750364191117461690149,36454369591613561247527,34536232493511633540931,232140471224124361615480653,1393966071031771084245983973917063255168854,10884075913310933051335554579268729427111319388,291386101481450489127507806,170161387127454905612310980793280239466,301058098604442271745054573,2317690958323325861345359828846,2466254644403037800105506772848,10750184329833817552242109726359007729800320883,257528946850093461888997236,295005647258146966304593783,18580588900150483408231524714157944,36749301304219056871289,2773112635984218767575747270523,20203528323086868904244343497299839,301056475002685020172195712,170161387176995478250344712992152622977,40195220295352101904415336723050225075336245712772,3909590726132733835,20771653702081897495618820637726631,1393965406418169383378602482667492711864232,291385511113582564570306474,291386101679666081696847788,10527149665894360944619353851074914579057612719,302259497341767511475591088,282921849910760229281208242,297423793991242603572074419,301056475146855194298423220,142243623378374543142021697936866416565,19148892559436278196900187464538040,11017815072221958190937327552187184912771979193,152212184289844637297502894512967915454,22068024277871707647563658317731776,2693845784153945568554172946370,4129890080385985850172920403907,232137667174925385668237253,162181394238423256199924188455881807815,162184477570773288781391506868415764425,17485831501983678296278473395778929369079912395,257532193476997654453524428,19554600179885932434627429448161229,127621141819553427879112864575088105422,11419337386787721629733581024380065924290844652,11419364609377968146825806798015503079619696621,2466267943767789303528985466862,421297581372010246709426628027968025807946661682939091785034766326,766338759660052625665930960224822411533350980357068793,478751154579643595139323898,86176760784960565674903416540571704717368920998234308716271615]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 17271240549324379981116536957468394177489734051031455849166854894999647966586097298302340292232252955133814182186906764949550599187721435604582600749832897838055420016527931190617774976338067884719860608995043058041958863186259509209646860779017128414126916499937674714774552097138699387461066649186771399111192202563498664038438313664167504923708359345494077763351318477276434948082055386926184302740177381088065232197074957611311906614284580271344510494298651383350198190721000459208891758680313064099294648187576866380587016964829610771452198100126015607647300791208423770151646201472285994288521553190860820087125625398875972142246903394342640711220285610015281149754727799511844828804868959412078937264425242324300893040963263243613170302253990276566481075799873299336285372944589660578829082321720821867307064707166236966165577127460311419367890772385010859310068294608761998314899068306507672313679143357571445280954377391122015472984808889085376302181150119669823960935527680921549304536850723093339977763733200753817556140114951975993102963581779493848886869723015287510897482992291477625855588885007763645417967177424588882873942558225345205921700052669822929571594421989072186382481286961540322767285215209808847571446025852042814568691588341603852070667165884371550859711940736422954073961222830345357242170717487605865449156122870491771482325313605469604721337173444545656441135345052933189840578130703533806495556539735344829959854828423434477082585595200651190312202337224352354558236978510339057840346129296025662657787629548019846844410877108338300506830002150580961060702892379511588050074094012134019793261038925453571101949491086250450102289015876397878657770808133991919841449934436220085916247124088509017595040740933588041257873838221983526329140198784430718037864031274393174819177387622871209927535377198379472009642474039112121892563409615016705994941160562061150297430749494398583366142098325336326931715793148558451807599855061158595589076620510131375532393730029576863785161989838070981127234558073045532469274429406989096668383140507511644367646012900676929345771280088180829942296460462634271308378321291743777848014430448930047515442741858717151060339489485819260134043410651509789374643807631190441657560338190954291581773727087003695268781020076304377586240229587070071188883233515135909136928899842629794246386646738081072280158106825212588380605052955905298064325013127888412484504710114236096572919487672778006286284441454734472842978738739867703787683918990096717615453140875249614211393095450192129910470728668982245934236650408109189193027996176849514777539348110453406982024498248929968441944062189130333804573131098918736435034961275105667330286067685396400323939108767088878765163515463733060944807343010963854931715732168063965820969097666337559891014235891159838863501795438323920755684438586383773263583697971301565768843412281261518684537303972391778901545792698707075199739710824463912711927813746977039318536793359177887316748701755119696634605101794055433383722037427078238166779130347217347221546319205121008712500780906158229413730064463678777610743742136980867847758241723129558891488883144784389841838860903240559850080584632691253135953163571915036016332875939651521396432790005989970245166250949596076625202336918403595514982258281907578550776381953363574650779982482190919667272552006823127270750589970064933846392879503693625959779959581552750370284748738187933984325123427322651892615652501062279895928038662626837020011421748284485341580609622238241875788773130814085721244416)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1328622551500202574362265596412996525365636,766338759660052607719649245198100758401572223837313498,2169128477774836288903786928603,19554540751509311605379132490258908,88065822441895189789531970931604754190275065158109,3763492480381408793662777596383,282921259470834682499701216,10750162565719553096384082131983741854978284005,10304702135972683361238519361870311,162181394238419629126885085028684274152,155536958021520674348968367304333466092,152212184270036387153145644299872246261,19797969284462789176591503024593398,162181394238423255904470058318042241527,1089031195451081914549997559290348968090106,2134500915769491979528246473447562137082364,257529536695491077269887485,2436545287220307378778097261054,160190797469892919070969850940714523135]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 428972101110219472952487875214159424981599817111756370406186966452305995799341605603492705257623406428883785715800118508364918707252705790091449596341885632949813881653522761124612500465945708486178380882186254565830528360070167782252656049223283987636237532737878155784078628305420260103455001840906077751729620067397890515093555878791742976841772455784266197525863953145671630483254407109148660821879540000924396420558462975534757621072725630264348876502518713784025555455029440420906816787125402081771894850435033337715089491107992549257847627206112448168932687383336277945077952711446432811992348938235765355767606760636259160414478326623567220139571451308274220661136152085888298849298146871769314987644009462942587487813497193690647818072351175652660288771758166516341973264738232464702491519794249131268966657331665499399339948305216853099316212539764270649867535089093551816606634874896303848074408666415717059979142443983027726744792152506380032299585503508143655980840158830407522419923220842935446761232632351190860007887027972631169016303558801281430065430457869469956359012733976423639149669625215168859278094868611714981550713236805538256984617788998216331311838306025840547895687012057755210088160034721780394915960306767006878458032309728851405959682992495808554691064421829576924769710947713194758584185852360788031167666066723727882116109361382678639387407989737457808147241958940457091477254777644038368295487124799378755456418733310830199850492430845330069822736485716537829192322302627157019426688721524361523967672955768882598587524728409786208578415036952894502231429161835090636568206812604825715102782008739969307680396556745872585538084658881888473856338782595615069608760945309227552622196271717775780054869875090021591294265892627996150075441233567963313056191819232278627128871782500909859105728014751362305205299944404738342034519771577513426479916291321669954219333712402944379516790627317978328636471299826428454948033493701858063742720502146615023477091590297211158935890208817429835948417717103372848627511191774077077443979663913966191848702078852691344443500817322194604832472951884445371876759774698875302896779755814325329409439412167184475827157565711363039524757221001671107090954781542860091980547812569997811253247384635265801113722780827946324328680938510579096453759337377347620467715195565419453998208997738645713394212581357170406357524705463210462218812154692367031109196053612920764569804324206918945700764324668197425046922598134474209948975320120327753799714575648993580882252820390615238880086021828166152816207635164968137855375937135235709991397713156024139631532339419815712464310341402874795123138889467429772070853064668263308726109061842221849540492387210972310314321625368834316857693782288992119916675501554343993885648982895429814885678143506077151948282836131318463071236)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [252695752418821783437711872,232139880567951265929501186,286549217142820971910404611,301056917940715560309365254,281713809678976314161240585,93547211785430797072558335974912449860844723149323,133602992210154540225401325360999569933,156864482255263037131804135680908859919,766338757474378127778955046911410447122047613313128978,286547593829342485469862420,301056917670499582667135511,84777309866303223889590357595768881194033236417050,9858089187678143806389654054761447270598973979,1339513580597145970206311195424099762444836,18662085013551253730998051965770467,11419027014041464830125708208636966607659506404,9813373359747259785677820040450796304888896231,93544669299027679888558198971772907486227012557568,6277772272346274280535788040599157780605252149340590611201,93546141169989519331231179790321751125377823316739,18580925650067413773194781372979973,504136972703367413351160582,33832327020622881808973414771333897,628634167622506078871802309801978549297645711749419522327955413771,766317930897634753645689264980622132071291688420940556,766317930897634753645689264980626707368262510050581261,766317930897634753645689264980627002588225283441335054,470665730119670298824925268266501418656479478587781799195408014095,766317930897634753645689116369786469384675702572817168,766317930897634753645689116409683530189152494132173585,766317930897634753645689116409683530189152494132435730,766317930897634753645689116402429975271464717473389332,3451189148037917379826813149665830351823552069594177860510935027587861,470665730119670298824925268276472089285176399220586418936014740246,628634167622506078871802309802643568854596142039093295752034949911,28272141500726619175541253687393273753573267827540350446095522518329236248,628634167622506078871802309802643568953633761557823421105550170905,3451189148037917379826813149682157922692712665256120152592663247100698,447628666317173414234755699710696077529187131818012006382225857307,1629771031055976229083077258286781782346216028364028104163734737398675955210873567476399414049,2268163684311957701234832448293,2268163684311957703420970146657,712554900045887587021705738102431942888941650835918039107653540706,1897363772552062848767612444087441197093805498828715957577806281214513984920918894,79098477787631419938278135422956739444,706454823832560954829944640241092096971067515462884214,421296576054923470084587337911803606287091299893521431461549349753,3525783811222792130969212164990,1393924196049983468334263112589174231047048,11419027014041464830125706141736912835455523754,6277787238123040548981670121773646827790792910220314319871]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 180978562318478591786818426065175186267120360372421945193766789214968285358365676342791073093659600885325407359153872737644851121528400166731204167418414248404839396912426888638612086549407946467736376415354833096755512503119838113585562668275839977597511233199820471831548844514370327028224605350687238271547476483724270451074082989806604418675513510833849210754694997008426217993181199789893911879940296139329870225063668084468669685815049722662034332340638055550243383504272560135362626721983480943365298061964986520676767656081063049825949210479414891257202707687322409154134090382258523824724894170319132473945583713885734278682796313088019488690643352895204894889083534836694177648053825722505877679595188961404324725203026808436012669744989284050361143695749682938848133060243186520566531991215923898439907682680230973053443651598862995143665300923011473234438994643920148551231248378673089807834912609426826717068949421838259489902144461584742075417543614815016433874331512900506710471401978217296640316734390978049396238022195293187342596429496397534407850526325806080701532342538062026319592221104045179574485789127033647346034898522380775685299431928501029316810564840844301990917621357332683130014259384494441838540578236139588408318250419114333674895738391214972858714229798470884707744285345598981131373573439749007559034495938637670909149502098362644471089175782925460647598066482287126033748734439686987154185689498993969490509411333160736360131695840527075577702296144733450022782653574786817722701085576456123835825711610370738412972072172300520044035529898662908646402460529662411477256765456097589364690180390640501374364939421265907066461298505383778522188048794106043640096293580955272364612293771890823606845821562865688930304868921377753873155635701375004136205900569417096919868198411717354223118783938174050293885975275285095136111670556036047074480939545991254631424271975164427504052405038882704244147964943369635072352879578838489311389845374536479659758726741647695682219337664550570585806217874823764899614647881824817625295305634524856268020438787311227882676400947847309051494703925771404848844728105176211876413437569370172334566119907262775480028684524651880224828064564513887997345274194745719644221591907156262698924533322868821835075836542080732838886568669279443342445777390085365981576452787537624071239192298483452027642541173100756227551907419031608385316417125221017254052636329723926402094928253513591697007020883231671009335999389596208216955950634533665249324932398409306200558002112255439679884891270613102316878677174951287670078157269364220735697025205931806951311975087950652251733332784401239314506744703502451185607113273621175927303111155654695957427049367242206029388184324579535512939907485661544296597200481749806026558266047130983321030201614058330545597493056613323528065997453388978565274498679115746749260265650868884928279738421064562745918845507278338767393997418574025952855639611692562839872248042973677326816534699153901817731262851905294245215100639747045173700472081785283620562784059876178577992381183890574398209991002352505509687102466606597347148523067235487324608238051344204434942)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [11419027014041464830125712193133686528922656118,11419027014041464830125706142313399976038014366,3451282953449015469192190763681424834794256527085183153897191872175538,5223319557797692340099667538628978560472727160012227878335,93545918162537534024999764433581746499531792752092,1897350198307722001095761887723127614319007332138107256101942814112263939488685535,4697586928799992129766759465855512355043883978779440902036169463594386283828705466690214719149701303381040639]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 246205258659904947853143519433258592646387488733101449878464414933793234428890901602048206837140200573299934730319153320169187493304501311562913146412979364678381570555053890645203497643670321952954069466497315749911536149893484383144354541870973905895729523563428178713186917086979465729053877355659546297601987476848871989227094760953677375371535721729420755869294414891355437303144648583996979347228169975102192991805666208793329436306936435745717239720798009331068158723094893817620624793900754875108820235488480865931278055315356094944033400685585956628278933578420223420545663937724534600697634679386043506126649916108176759990844370180642144212791153242585010425603225726009511167146725158383521703011704166241599767528015158320412365005534081174139423777935958767055104204819023770818337248136041476843137656237124846920146890919190945406599982522476645525861053465017457571391828800729202079632207090736140578464438731022269494558427183891819895397100933790860781956082930748561780784403772457777333730325800940226903778408322730511301609433482161730645019975842581667784559220270989357276915389104890144229499210774722891522717765257273170156942119013622825496050577624715710980050338566894498662676633061577561308096793676651400819321543660542203095559010579001188703788762417976977964560589220787862382738586726042461044173524858749333847419913450441882756980796990610523158174220673691929772170119700704872126911454218384567884905618819204662914294274903175875259024079685548763738119862433612373218549440798326948268621611522221478270791635729137978085966454832415859932016645431377244335977945637262887193110871281017082081425726670551853139947897983385988260019725183940012287337209145046928585031795828936735556937560616907966675574851958748581267103581739120946647547489253749157968018541037416234462323601828813962245492574415675649841054530398238141369450460939303725535840221157788291489897877215023509630655673212448171335999491090617365410503781218144754012681184732291369657362728030501722823527491020327835166397496720761236045676869673593364855523400066151852447756030873699602964790768343773497025527046494660184072024906783953015277417271229409529820705112371791870480512337046044070610894257821410679460703149815394992103602487179917603695315235808931065723276407707658274820161099005468004456334384047116406413524181293921243998960685155547323956970778120071671849599937062538241261213706513206557781754636411109114230021091138525679753169509230822381041679689572837484288423095264997854361736403682288810593726139133422936609747711363051501643894807900697579537074202475869017806809826212899459733339066670018580251811703332980772623479677402081306312314885573483556148773459138976332593374903525102269374819217)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1393924196049983499771204363004992095034998]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 119 s7 7680 (Replay.Compact.unpack 119 7680 217265709829298388464071710049943168989224508954235845642936219919024120599449730350273602910361296504219099489929809589604348863248669460312726535629547621680015315534505995752017721123056258091236253394808065244567071571222352441677977000796340309198013917956227700834827703272455951733197700889657802931086843851364316011433344247473421920551533080999503541738824577593874076264657154888438991499486309379485068570066766019373864558570712543944417997964514660389303114206162768405244943756116354710823405682621341789096004620198828216220210406572511271097842110250086767346633887774546171183004298321752711661905772)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430448824996276704754248614180563470794474095860091375845376 := by
  have h := step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))) 7798
  rw [show get s8 7798 = 115792089237316195430448824996276704754248614180563470794474095860091375845376 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have bit6 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195430448824996276704754248614180563470794474095860091375845376 : Nat).testBit i → i=41 ∨ i=44 ∨ i=64 ∨ i=112 ∨ i=157 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430448824996276704754248614180563470794474095860091375845376 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430448824996276704754248614180563470794474095860091375845376 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430448824996276704754248614180563470794474095860091375845376 : Nat).testBit i.val → i.val=41 ∨ i.val=44 ∨ i.val=64 ∨ i.val=112 ∨ i.val=157 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
