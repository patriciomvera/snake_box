import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 1275158531))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (leaf 1089541) (.fork (leaf 11545744547843) (leaf 37934023614467))) (.fork (.fork (leaf 20342374440963) (leaf 37935634227203)) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (.fork (leaf 90719709601923) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (leaf 39033266823171))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39034206347267) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 79791760605864921497911300) (leaf 84122371432581)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (.fork (leaf 92919001391241) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 7379382255801213173892))))) (.fork (.fork (.fork (leaf 41232558546947) (.fork (leaf 41233498071043) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 24740152582149)))) (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 112709673787525)) (.fork (leaf 7527046286980775231620) (leaf 25840603766799))) (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 44532435656717) (.fork (leaf 114909770817679) (leaf 114910844690577))) (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)))) (.fork (.fork (leaf 1204243) (.fork (leaf 12645793161219) (leaf 14844816416771))) (.fork (.fork (leaf 82814444134824463330082835) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 116008611373187) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (leaf 46730922074131)))) (.fork (.fork (leaf 46732801122323) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 83418980732527781374738436) (leaf 99516071190675))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117108257235091) (.fork (leaf 117110136283283) (leaf 99516071190661))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (leaf 7822122132367603810436)))) (.fork (.fork (leaf 47830433718291) (.fork (leaf 84023517546408279781031942) (leaf 87421443301523))) (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118209782161559) (leaf 100615985488019))))) (.fork (.fork (.fork (leaf 118209782145171) (.fork (leaf 118209782210711) (leaf 7895918115861830975622))) (.fork (.fork (leaf 1253401) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (leaf 84122774184073)))) (.fork (.fork (.fork (leaf 101715094462613) (leaf 101715631349911)) (.fork (leaf 101715094462601) (leaf 119309428007063))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 85232590957989897477251082) (.fork (leaf 102815008776339) (leaf 120409073901723))) (.fork (.fork (leaf 120409073868947) (leaf 8043492070650799079562)) (.fork (leaf 1302559) (leaf 52229017165851)))) (.fork (.fork (leaf 86441664369572614550798358) (.fork (leaf 88521357615247) (leaf 122606218076311))) (.fork (.fork (leaf 122608365592727) (leaf 7010483411371519295630)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))))) (.fork (.fork (.fork (leaf 8191210140077751713934) (.fork (leaf 1318945) (leaf 35736342749209))) (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 53330676293663) (leaf 35736342700049)))) (.fork (.fork (leaf 53330676293657) (.fork (leaf 88521357598865) (leaf 123705863954585))) (.fork (.fork (leaf 123705863954577) (leaf 123705863905425)) (.fork (leaf 7084274890716363292816) (leaf 8265006124671624773776))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8265006124671490523280) (.fork (leaf 91820295217283) (leaf 94019318472835))) (.fork (.fork (leaf 94019452690563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29140078338083) (leaf 55528894275619))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528894275589) (leaf 99517145063587))))) (.fork (.fork (.fork (leaf 125905424130211) (.fork (leaf 125906229436579) (leaf 125905692598437))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (leaf 125906229436549)))) (.fork (.fork (.fork (leaf 6641602578041397330052) (leaf 8412490009117514285188)) (.fork (leaf 8412526040113556504708) (leaf 96218610196643))) (.fork (.fork (leaf 100616656707747) (leaf 100617059377319)) (.fork (leaf 127005338443943) (leaf 127005875314855))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100617059360931) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (.fork (leaf 8486285992611741450374) (leaf 97318121824421)) (.fork (leaf 101716168335525) (leaf 92919941079177)))) (.fork (.fork (leaf 101716705222823) (.fork (leaf 128105521160359) (leaf 101716705222793))) (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208))))) (.fork (.fork (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 25841543503907) (leaf 102815948431523)) (.fork (leaf 102816082649251) (leaf 129205167055019)))) (.fork (.fork (leaf 129205167022243) (.fork (leaf 8633859947400709554314) (leaf 1417261))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103915728511147) (.fork (leaf 103915460059301) (leaf 103915460059277))) (.fork (.fork (leaf 130304812884139) (leaf 1433647)) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 97318524510375) (.fork (leaf 131403384971431) (leaf 7010555477762724118670))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))))) (.fork (.fork (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 62125695688749))) (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 97318524493969) (leaf 132503030849705)))) (.fork (.fork (.fork (leaf 132503030849681) (leaf 132503030833321)) (.fork (leaf 132503030800529) (leaf 1466419))) (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 133602945179827) (leaf 133603213615283))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133603213631667))) (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598883) (leaf 133603213598867)))) (.fork (.fork (leaf 1482805) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)) (.fork (leaf 103916265447589) (leaf 103916265447573))))) (.fork (.fork (.fork (leaf 134702859493557) (.fork (leaf 103915996881045) (leaf 134702859460773))) (.fork (.fork (leaf 9002839869819446395028) (leaf 1499191)) (.fork (leaf 101717107859607) (leaf 135801968320663)))) (.fork (.fork (leaf 7010591510958326464662) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))) (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (leaf 1515577))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897))) (.fork (.fork (leaf 66524816023577) (leaf 101717107974313)) (.fork (leaf 101717107974297) (leaf 136901614297269)))) (.fork (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 136901614297241))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 136901614182553))))) (.fork (.fork (.fork (leaf 9150449853405299277976) (.fork (leaf 105016045559979) (leaf 105016045559963))) (.fork (.fork (leaf 103916399583387) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (leaf 68723570860077)))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 68723839311917)) (.fork (leaf 68723570810925) (leaf 103916399665325))) (.fork (.fork (leaf 139100906021045) (leaf 139100906021037)) (.fork (leaf 9298023808193998979228) (leaf 1564735))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 69823216607263) (leaf 105015911309487)) (.fork (leaf 105015911309471) (leaf 140200551866551)))) (.fork (.fork (leaf 105015911243935) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 140200551768223))))) (.fork (.fork (.fork (leaf 96716463925156082222497824) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))) (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228420168508112928)) (.fork (leaf 55531042054213) (leaf 55531042086981)))) (.fork (.fork (leaf 55531042021381) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (leaf 125908377215173))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 7822338331541218279556) (leaf 8412670172895966150788)))) (.fork (.fork (leaf 70) (.fork (leaf 198) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (leaf 15503909063))))) (.fork (.fork (.fork (leaf 14430036103) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 57729259987013) (leaf 57729796874311)))) (.fork (.fork (.fork (leaf 57730333745223) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (leaf 114912455614601))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128106595147913))) (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 817072465783336024931681452042)))) (.fork (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))))) (.fork (.fork (.fork (leaf 1679437) (.fork (leaf 51132727140427) (leaf 42336231399437))) (.fork (.fork (leaf 59929625469003) (leaf 114912724082885)) (.fork (leaf 130306155323595) (leaf 121509793849541)))) (.fork (.fork (leaf 130305886871749) (.fork (leaf 130306960629963) (leaf 130305886871693))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 1712209))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62127843385361) (.fork (leaf 101553310987325458780586000) (leaf 123709085556937))) (.fork (.fork (leaf 132505178579145) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132506252353737)))) (.fork (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (.fork (leaf 8855378520966094717072) (leaf 1728595)) (.fork (leaf 63227757764691) (leaf 63228026200147))))) (.fork (.fork (.fork (leaf 63227623530515) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605092909203)) (.fork (leaf 8043744303020015894674) (leaf 1744981)))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (.fork (leaf 117112149942421) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 52232775721031) (leaf 103367511432038939215151126)) (.fork (leaf 122610110881991) (leaf 119311441649815)))) (.fork (.fork (leaf 122609976631495) (.fork (leaf 118211661586583) (leaf 122609976533143))) (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 66526963769431) (.fork (leaf 66526426882073) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865689)) (.fork (leaf 66526963769369) (leaf 66526426767385)))) (.fork (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 9150593986187843240136))) (.fork (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088)) (.fork (leaf 9150593986187708924056) (leaf 1794139))))) (.fork (.fork (.fork (leaf 52233044189259) (.fork (leaf 122610379350219) (leaf 121510733373595))) (.fork (.fork (leaf 122610245066955) (leaf 122610245001371)) (.fork (leaf 120410684874907) (leaf 9224371956933029675162)))) (.fork (.fork (.fork (leaf 1810525) (leaf 68725987057749)) (.fork (leaf 68725718556749) (leaf 105181121531399715726917660))) (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 139103053766869) (leaf 123709890928845))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103322218709) (.fork (leaf 139103322218701) (leaf 139103053717709))) (.fork (.fork (leaf 8265136760400524181660) (leaf 9298167940976811278492)) (.fork (leaf 1826911) (leaf 69825498701915)))) (.fork (.fork (leaf 69825498701855) (.fork (leaf 69825364451359) (leaf 69825364418591))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 123710025195735)) (.fork (leaf 140202833862875) (leaf 123710025195679))))) (.fork (.fork (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (.fork (leaf 140202699612375) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702)))) (.fork (.fork (leaf 8265145767599913156766) (.fork (leaf 9371950412022486253726) (leaf 1843297))) (.fork (.fork (leaf 53332690051161) (leaf 53332690051105)) (.fork (leaf 53332690018337) (leaf 53332555800609))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471083827036192) (leaf 123710025212065))) (.fork (.fork (leaf 9445746397716005191888) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)))) (.fork (.fork (leaf 9445746396616225063072) (.fork (leaf 63229100073059) (leaf 133606166798563))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435217571) (leaf 8634112179769926238370))))) (.fork (.fork (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598678076771388835266596) (leaf 125909316706469))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))) (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (leaf 61029942616135))) (.fork (.fork (leaf 57731273252903) (leaf 131407277777095)) (.fork (leaf 135805324288199) (leaf 128108608413863))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407143526599) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66527500755045) (leaf 66528037642343)))) (.fork (.fork (leaf 66528037642341) (.fork (leaf 66528037642313) (leaf 108807456308923179341512744))) (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 128108608659625) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (.fork (leaf 136904835670185) (leaf 8855486620552901755048)) (.fork (leaf 1925227) (leaf 61030211084363))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407546245323) (.fork (leaf 130307900137643) (leaf 131407411962059))) (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 9224444023324234498218) (leaf 1941613)))) (.fork (.fork (leaf 68726792478821) (.fork (leaf 59930565189677) (leaf 68726792478765))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662957)) (.fork (leaf 68727060930605) (leaf 68726792429613))))) (.fork (.fork (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 132507057873125))) (.fork (.fork (leaf 139104396091627) (leaf 132507057873069)) (.fork (leaf 139104127639781) (leaf 139104396091621)))) (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (leaf 132507057627309))) (.fork (.fork (leaf 139104127590605) (leaf 9298240007368016167084)) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298240007367613317292) (.fork (leaf 1957999) (leaf 62129856897071))) (.fork (.fork (leaf 69826572574767) (leaf 69826438291503)) (.fork (leaf 140203907735787) (leaf 132507192090799)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (.fork (leaf 140203773485287) (leaf 131407411994799)) (.fork (leaf 140203773485231) (leaf 140203773452463))))) (.fork (.fork (.fork (leaf 9372026984762366017742) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102))) (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946225) (leaf 62129856913457)))) (.fork (.fork (leaf 62129722695729) (.fork (leaf 111225898279995991999184944) (leaf 111225898279994892218925104))) (.fork (.fork (leaf 132507192107217) (leaf 132507192107185)) (.fork (leaf 132507057856721) (leaf 9445818464107210014928))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445818464107210014896) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288))) (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242)))) (.fork (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679251))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))))) (.fork (.fork (.fork (leaf 7986896947) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (.fork (leaf 7718330419) (leaf 916112505662633731795905560626)) (.fork (leaf 16577896691) (leaf 16443662563)))) (.fork (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16309313747) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 66528306159669)))) (.fork (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 68727329415221))) (.fork (.fork (leaf 64329148571701) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))))) (.fork (.fork (.fork (leaf 136905641320629) (.fork (leaf 139104664576229) (leaf 139104664576213))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 9298276040562678857908)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 66528440377447))) (.fork (.fork (leaf 66528440377431) (leaf 69826975260759)) (.fork (leaf 140204444672243) (leaf 136905775538407))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751)))) (.fork (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 136905775325369))))) (.fork (.fork (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 69827377979507)))) (.fork (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 69827243696235))) (.fork (.fork (leaf 69827243696219) (leaf 140204713140467)) (.fork (leaf 139105067229403) (leaf 139105067229371))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204578857195) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (leaf 114852675792889672658419772)))) (.fork (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 9445872513900345131228) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))))) (.fork (.fork (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))) (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)))) (.fork (.fork (leaf 9445881518900173848766) (.fork (leaf 9408965512754617893054) (leaf 70927023841401))) (.fork (.fork (leaf 70927023841393) (leaf 70927023841345)) (.fork (leaf 70927023808625) (leaf 70927023808609))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023808577) (.fork (leaf 70927023743041) (leaf 70927023611969))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889590849) (leaf 70926889525313)))) (.fork (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857))) (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 3162371) (leaf 3187075))))) (.fork (.fork (.fork (leaf 3195139) (.fork (leaf 3219847) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479)))) (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3326217) (leaf 3178765)) (.fork (leaf 3391763) (leaf 3178773))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3326231) (.fork (leaf 3490073) (leaf 3522841))) (.fork (.fork (leaf 3277083) (leaf 3359007)) (.fork (leaf 3391789) (leaf 3457325)))) (.fork (.fork (leaf 3359023) (.fork (leaf 3375413) (leaf 3391797))) (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (leaf 3350935))))) (.fork (.fork (.fork (leaf 3375425) (.fork (leaf 3408193) (leaf 3440961))) (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3547567)))) (.fork (.fork (leaf 3178821) (.fork (leaf 3195205) (leaf 3342661))) (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3293511))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3342663) (.fork (leaf 3162443) (leaf 3195211))) (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3342667) (leaf 3178833)))) (.fork (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3490133))) (.fork (.fork (leaf 3490135) (leaf 3178841)) (.fork (leaf 3178845) (leaf 3211615))))) (.fork (.fork (.fork (leaf 3318163) (.fork (leaf 3408225) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3178857)))) (.fork (.fork (.fork (leaf 3309929) (leaf 3285391)) (.fork (leaf 3408241) (leaf 3441009))) (.fork (.fork (leaf 3457393) (leaf 3359091)) (.fork (leaf 3252619) (leaf 3375481))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251))) (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075)))) (.fork (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869))) (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3539325))))) (.fork (.fork (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 10469212167) (leaf 10470088732)))) (.fork (.fork (leaf 11275395112) (.fork (leaf 11678048302) (leaf 12080701492))) (.fork (.fork (leaf 15301927012) (leaf 16644104312)) (.fork (leaf 16912539772) (leaf 17046757502))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 10469212171) (.fork (leaf 10470121500) (leaf 11275427880))) (.fork (.fork (leaf 11678081070) (leaf 12080734260)) (.fork (leaf 15033524320) (leaf 15301959780)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 16912572540) (leaf 17046790270))) (.fork (.fork (leaf 83572547584016) (leaf 85771570872336)) (.fork (leaf 92368640737296) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 98965710602256) (.fork (leaf 136349106503696) (leaf 139647641436176))) (.fork (.fork (leaf 85772107743256) (leaf 92369177608216)) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (leaf 136349643374616))) (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 86871887822876) (leaf 92369446043676))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95667980976156) (.fork (leaf 98966515908636) (leaf 10469629980))) (.fork (.fork (leaf 13892812828) (leaf 116558702215196)) (.fork (leaf 123155772080156) (leaf 125354795368476)))) (.fork (.fork (leaf 131951865233436) (.fork (leaf 136349911810076) (leaf 138548935098396))) (.fork (.fork (leaf 139648446742556) (leaf 95668115193886)) (.fork (leaf 98966650126366) (leaf 123155906297886))))) (.fork (.fork (.fork (leaf 136350046027806) (.fork (leaf 139648580960286) (leaf 95668786282536))) (.fork (.fork (leaf 98967321215016) (leaf 13892911144)) (.fork (leaf 116559507521576) (leaf 123156577386536)))) (.fork (.fork (leaf 125355600674856) (.fork (leaf 131952670539816) (leaf 136350717116456))) (.fork (.fork (leaf 138549740404776) (leaf 98967723868206)) (.fork (leaf 116559910174766) (leaf 123156980039726))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125356003328046) (.fork (leaf 131953073193006) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 116560312827956) (leaf 123157382692916)))) (.fork (.fork (leaf 125356405981236) (.fork (leaf 131953475846196) (leaf 136351522422836))) (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 123159530176596) (leaf 125358553464916))))) (.fork (.fork (.fork (leaf 138552693194836) (.fork (leaf 125359358771296) (leaf 131956428636256))) (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [4, 8] (by decide))⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 1 (by decide)),⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)),⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 7 0 [5, 15, 39] (by decide)),⟨(m.upC 7 1 [6, 15, 39] (by decide)),(m.upC 7 1 [15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.sepC 8 (by decide)),⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 42] (by decide)),⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 9, 27] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 12 0 [13, 14, 4, 28, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.upC 14 1 [15, 12, 6] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide)),(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)),⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩,⟨⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [18, 23, 27] (by decide)),⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 21 1 [20, 23, 29] (by decide)),⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 29, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)),⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.sepC 25 (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [27, 29, 57] (by decide)),⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.upC 26 1 [18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 27 0 [25, 31, 11] (by decide)),⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),⟨(m.upC 28 1 [29, 30, 20] (by decide)),(m.upC 28 1 [29, 30, 12] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩,⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 2] (by decide)),⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 39 0 [35, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩,⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 0 [53, 51, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩⟩⟩,⟨⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩,⟨⟨(m.sepC 59 (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)),⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 1 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 3 5 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 8 1 (by decide)),(m.bitC 9 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 10 5 (by decide)),⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩,⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 22 0 (by decide)),⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 0 (by decide)),⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨(m.bitC 33 0 (by decide)),⟨(m.bitC 33 1 (by decide)),(m.bitC 33 5 (by decide))⟩⟩,⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩,⟨⟨(m.bitC 42 4 (by decide)),(m.bitC 43 0 (by decide))⟩,⟨(m.bitC 45 0 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 4 (by decide)),⟨(m.bitC 47 1 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 51 4 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.bitC 56 0 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 13 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 19 0 (by decide)),⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 4 0 13 0 (by decide)),⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩,⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 25 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 13 0 22 0 (by decide)),⟨(m.pairC 13 0 25 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩,⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 13 0 55 0 (by decide)),⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 59 0 (by decide)),⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 49 0 (by decide)),⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 49 0 (by decide)),⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 61 0 (by decide)),⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100638208,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,46182978195467,151736094461964,81369497767949,151742536912910,327691245096975,362875617185808,327692318838802,362876690927635,362878838411284,433251877556245,50583172648983,59379265671192,332092513292313,340888606314522,340889143185435,464034445496348,393666775060509,464035519238174,367281180872735,376077273894944,376077810765857,499223113076770,499224186818595,57720213541,62015180838,53959954471,62015639592,57718050857,62013018154,178140481753132,230917039886381,230919187501102,230921334984751,459649822396464,477242008440881,512426380529714,477244156055604,512428528144437,459649820430390,512430675628087,477242006474808,512426378563641,398961164933269543421546555,58794086460,63089053757,55033827390,63089512511,63086891072,34536232497912903700546,204530908565571,169343313154116,239718501879877,459650896138310,521224621297735,486039175204936,521223547293769,521227842523210,521223545458763,21745864781,25503961167,29798928465,32174977212080062009426,208931102888019,490440443531348,477245765029973,490439906529366,472846644777047,490439904563288,543216462696537,208932176760922,490441517404251,486042931925084,490440980271197,490440978436190,481642737930335,34536448719079703908448,244119770468449,230925091967074,525629111111779,543221297156196,512434432610405,525628574109798,543222907768935,525628572143720,244120844341353,525630184984682,521231599505515,525629647851628,525629646016621,516831405510766,31947657327,33021399152,31409672305,31408623730,33021464691,31946543221,31945494646,33020285047,33019236472,26576785529,3664450022650534889795930886266,66311590011,65774129276,65773604989,65772556414,67385397375,66311000192,66310475905,66309427330,67384742019,67384217732,60941766789,302267762492004626020765830,274910391472263,266113224183944,266113223659657,266113222611082,274909317206155,274909316681868,274909315633293,257312834621582,556419732115599,547622564827280,547622563254418,556418657849491,556418657325204,538822176313493,538822175264918,538817880297623,279308438048920,266113761120409,266113760596122,279307900129435,560817778692252,547623101763741,547623101239454,547623100190879,560817241297056,560817240772769,560817239724194,543220758712483,543216463745188,279309511921829,274910928015526,274910927491239,274910926442664,279308974526633,279308974002346,560818852565163,556420268134572,556420267085997,560818315169966,560818314645679,560818313597104,552017925607601,552013630640306,4107749085576597684,18986355933254229854498149997875383,3723878398533908715133967536313,290175846595386507745562811,295012731564574974149791933,311907879299243541086212287,23909610725211147210944,2416152770,6174249155,36780085445,38390698183,40538181833,44833149131,3490025677,7248122063,37853958353,38390829267,41612054741,45907022039,116561923903704,116561923379417,402469848453338,411265941475547,398071264547036,398071264022749,411266478346462,402469311058143,402469310533856,411265404080353,411265403556066,391704363136410020340699363,391706724319651455163306212,31289353326164871090405,33650680691583862575334,394124871286943072905269479,33945864629959086248168,191337842970857,200133935993066,186939257491691,472847183614188,481643276636397,468448598135022,472846644646127,235322603573488,508035851194609,516831944216818,503637265715443,516831405248756,25962752079892577304348280902127862,305892768649057683332468985,257527913381994995692802299,2079965361398734984301899256061,111947714814,110876397825,114094936322,473913975381508598435877123,2476177510334555939557612818692,494455678061052546466844934,2535607095586705494856107430151,295012731600610359648588041,2060145022143449308805405741322,2476152119350389026210031046924,113021456653,116243075342,301056917940763964056211728,2060145021258005580073207730450,291385511383846930658562324,36750364204313750999318,20771653705709708026163038458679575,228513546299462681098326297,278084965896596592349352219,31288614639056880046365,3268312835528038054057002471711,291386101679666085457367329,102823137572,102286266662,113023684903,297423793991242605182685481,308311653576219430940381483,28042366043830084112685,229723062631056051436032302,102284431665,3773395991840173693419877044530,696981374102783336584288512231770890441011,110337495348,478750269027835068952154421,102285480247,3819501137640591673,295004909280271238586569021,301050571450086497807700286,308304126367774272855937344,2525627403204806843238224007489,113022505282,2535609513438380717716632736067,37783417958417406103877,309521760131528172886528326,3783299521305122794240196153671,170161387127468202615645079795671437648,470287788290532664729211218,20771653705709708188292620749050198,8600633083084023788327799076557144,470277161668759962972721497,67797605706495997883648211980384342365,309522645683378482124132702,299846663739403247293075807,2535602259293131225968621687136,309522645683402684265075041,27009186215327559356770,105505788259,3723877189608053071708579172709,309521760077484981921517927,170161387157184808187556202357419348333,461828407236833154376339824,309522645521242297663721847,10304702164991478401066422056653176,111948763513,301056475002715806500065660,309522645683343297752043901,309522645665370692764242304,10304702166201142054406405964435844,20771653702081897369456455469699467,37783526058004213338509,20771653682737313368193502722331028,111950074261,3793203041324257920268678074775,102284038552,309522645737421677652578713,2535602259293131203978389131674,284130628156466261864092059,3525797111177821447951515521436,37634727005355653271965,295012731672674566863458718,3723878399419406515654096589215,3179178735880328632802003259810,2357267556681259363553881133475,15416443855789556075619715643904422,2535609513290608606741472973225,302259054529800367040696746,2535609513438380752900200042924,34536232493505190302126,297430878405763610013012399,3050428136091370625695795515824,2535609513438380695724521132467,2436495720376259463441191571892,36749283289814641971640,309522645611292299977789882,2535609513438380711117683921339,309521760131528172617109949,295011697718145550341771710,696981374102783336584288512231770889916864,37192671561568915329474,302266581756288516842918339,37192960000856571285958,37488324078818037895627,309522645611314291016176076,37193104116044647141841,3525793483219698919142050632146,5397422868257550026249611619783533401472405976,29856974740725743986936139547644377,30830530399284500837764638853992922,3773395991840173693417729036763,70456386216624323759461067773664432607,309521760131547963826409952,372358007887384040822149602,2535602259293131199580342620643,115170382308,2436495720376259463445487063525,297423351269384840449135079,461828554846790351815905769,30992789678531565930422283925426666,3783298311641415349487571767787,30992789678531565930457468298039789,30506011840789780536677421177147887,301058541254246842370396658,297423793991242607867564532,101210690037,479958604479581744309408247,400169500385016218778800632,70457359891139638563532955323616924155,110873776636,696975387951878086046353748768250269405693,3060266366442401038075685769726,115168023039]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 80277133478605282579946558439563379619481417313623186512500146036014663529636025285137398924015297745288722796915728323626866768622059493073687444639890525205420353166128549126285263410045080159133545804021567683997923656996146339089322738135710980521559564245997382049221149065531191120035707373243886052179711632798260290037720819793043678756107352555566278743702070434016204739901383007869005414520046316878034453482067853713958698432694309048904436417061573057218504819508076045512318782356428671083794159735715406435580425377979709132061664417655841767371007813977155076386989770031144106775791627155827322076668183327700125586559015824937781148679360072859702549290087858946877740301625105975713919552199470691610000963818866009383429900119259408158837470596039577255900051782997752263326444992468261936739382365931760253018495753922520221066556654607352275591674866972978040286463916324921651959979902857416644011697489477815137910836138126958209947284044247313337488299050144093452205919817641068582758036023233641042654190196300252935553414146657284407722167509155995633650618372506184021031089564503814232554240039788196373127979850367907713848931754712816043000496460375881019613080350559702013278347274498552863402769191475619126388348367560553910994678121883506266763279322916334464196712561088270939986615289629999204275210041510916597758821451947485647716288288006225236609793700306778365380819882373136360426552328007758882798663572463578901884292188511086909856190970249843042355869620518809265993994499089524031706362399453595201102721505731446458089523162974966621538905194278924959446311948137618606292585723410594706079995473804673655174936452335659389574234826542532368104195963665691429237166236619147976487144004009846449666566137257571345725783731509825320151297122128416466102853589106602869496018809624114485934701866934959292816891788275811422545525473071168316340850857312717393429361984389639489534310877537032137763249585712064849989194506362238798134663846102518120006996920332448668478184331149783987137504174187134325532777605620869269055902702295476143234805764113788419371970627840170423203402895247903347689926732734628268223395234606250465491616030926628707387629274003308283009786620009134407569567945490142969605672392201009974207521167052899624510645456239026200738868014614220538460387663465540915936931050067987174057663139411823478720612819188271171197657153321178666942019202671438779410472030525182010768865646748301025946584383798188451447328081746554810089750909278423254642336099259307748916708145646900602440323398168664617006407453975034429407128753370412207455826340807598434475430531534620473204820288916808473294604809268017306150080353352506561410437314574493268755667569483638708449766497031436854175987074396272948578216595530644706401009891567957255857055740912301617094125711509764765484602891870592690313964495861957102013555326572363147469124864242755006383841662999570154085481066590784532001139809243720127580846903123773445033143578220601088046574315369057166058216429018453256142808229384227454902927097031456774644852075291663503100798147569153078859098532184294605970687674625831122162766728368597933419448559315190018473941561863984099125074384758342819436515548691272315398753840180078488605814191457819557667561457490170405769750313019147849603727702096328980354100260994149030668801246322405446668864135145623395617352909130307621009995243263323232629341517196937318365193146714035627619655385494885950968102889141860300968398566934592352220401640557120776703791035131779705661529638210521904065874697574606510839134153245610044651272598016619360896788636098051163817975002841782712016406575029811730991135560130720669091366757933757011108372733504925888117587038861602752834629212052969422855357254131507276400795675167439287967293808582250494488566074868969547173276652532018189070798987511105621229019138270928291868906556151006165231808180618790883992188300045256426659777496564029858419054898794374473321212351331348586281172166231425802927679040258986743732823590321112632326237388189000070608086181717427977281614158984827892119899991821928818769598867387002175813759205765841779742314368392411360819108810723909082030726611236041048710300369050940303670533186346040577833372497159360295288546812493826)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3733781910583005487027845075456,3773381483992360453135567294977,114097164809,696981374102783355927101626065835537732107,2535602259293131190784249074188,1257898213499594034883698889231,3723878398533908688737902826003,3763492480676610742045980365333,2436495720376259463445486866966,115169989143,25962752021863695313052498836361752,301050571432061101766021657,696982703330828645146361929322973008728606,25962752096817538850997489246409249,111947452962,309521760167611944681116196,3763492480381408776077034000933,36749337333016075899432,257527470516024240295744041,2476177510334501825987165655594,309522350517430315079471659,110873252396,571742174032912832430850755511723606807085,2268127411667032521142139195951,461828554846790343225610800,2416716485041508486718147039793,372366714822651027402134066,116241764915,36749283289818937463350,2505862680440541867432095126074,163514598081719703039442565708676731453,305893801864919384413311551,2505873560773080431897114186306,34831632655246777520708,1328621887211119427156409596718410164474440,3050424501049698372594478256714,111949288011,285340734711801393967174221,696981374102783355927101626065837685215823,83086648750900355681845256572353122897,3723878399124258614864468775510,32470161148251430589016,454574999821002989960434267,29856974723800339718409370964759132,37192743583977506771552,85080896283817780883480220993607144033,2436495720376259463439580762733,302267467254038449236808303,188614860271684261275112048,29856974733472189105270564448539249,33649779844097590301299,85080409535713575534610490663407587957,36601258895891119215223,20284846164662158320711406885868154,4540129834176254591,23909772878986988360320,32321614270791040504450,20609295381579976222024048692826757,3763492480381300700669818606214,83086648750900355681845256565642007176,270822406301289403860783753,696982703574187872805471228394173193687690,297431911243254763545629323,2436488466673677744489534001804,304672329250560597161808525,37191554706249824998031,3773395996563116707419159270032,3763492480676610709047746138769,32026394321216353145491,37486702611429177889429,436437274973455094019986070,470287197922664710911759000,459410703171527897864082074,680637185043761743939122031412482794525341,11330139853836081800205657275473718019600814757,2466254643221347166923028042406,2515763782460643874219018293928,2377097571032919136386000229033,2377133843235266624492458087082,301058983453555100071367339,278084522940441686430323372,2218658173032152608243228480173,2387030109256473946003744887470,2466258271770738283597288837807,2515764992124405432535915303600,170161387157173928150219427905388024497,2278072040624018564600384328370,1393962083348219515827363953210204632257203,170161386968984067865109814170153259700,170161387157173929478096770836324029109,170161387127454899856350289872584315574,2387030107042054009225672004281,2466254643222373994235138282171,3763492480381408751883483222717,85080409446555291025279223808734007998,30108185147923100734143,32173968282603196322496,33945143970446965805761,34535439789602838221506,31583672463447323906755,36750039967126250623685,340930363831959589909009094,336094070185633119124132551,319167042423459685991584456,324003335781555780356018889,423138205676134613663027914,272040779628476411782599371,253902021312832249476518604,2317670402008572980256427610829,406213243949297436000260814,308303240906033340366492367,279289906697023172663087824,297423793973223807016080082,1257898213499540007081870234323,1257898213499503969488221246164,3723878398533908715125376586453,3783298311641415378067088446167,2476177509596668168808595821272,493256788495342665231176409,493257378863210619048628954,4090301396164705704361229619932,4248752881947676631531862561502,4129867110352403048884752454368,113023029985,475112864947218479671546595,475123491568991181428036325,484794898125908214825685735,109799248616,109798789865,282920816586768161509872362,282920816586768159362388715,282920816586768155604292332,282920816586783554941096685,282920816586768157751775982,282920816586768158288646895,282920816586801147127141104,2495970040015913402349822808819,34536232493501968683764,30255578934535570723573,34682797512225863111414,25680714368654209061625,23319495072034088424188,25680678313468911031039,309522645737428285192540929,37783417951811477476099,32470161148247404024581,20284796639806441709928708836299529,1198451700629332496592531133197,2416677798529620899475105157903,35420883269812655395601,272040779628483008852366098,1723408403692193909041206792982,166173459780896683451945461498086232856,291385954105665107338072857,278084522940465881591714586,35569448322215824233244,285340734711818994744169245,3819512132756706081,2416739461273719756116578145062,34240472021809630516009,2317670402008627025684533744426,20447046011897116604632826269274924,308312981777792936201655085,25680461966938727682863,249913038346299138246847887147439756082,155537688445777277235920120474265064244,302267467019816075650634550,2416739461273719753907621892921,27156778182317086839611,1881891329073773311748234580797,155536227646769579642156153874609476414,2436525944407211570107343934271,34978161647371867460416,2416739461273719729718365950785,2436488466673677744489534296900,2466254644403037672546587513670,411048357058066173695497033,160190797717480926928280161294508757837,696981374102783355927101626065837685740366,250569863037254002317148130494045098835,304675872664733013758579541,277153449228916991009379161167478526809,2387020430027524740010880537434,2535592584787088904005767172955,24989077562165678022353925388538719,309520579431788082558931808,2218658173474874466012257719137,14604939473534092629258219501261668,1812561850579875405708351378279,36601637270827585770345,163513705180270131314024230653755331434,3921925832277013384419533460332,32173968282603196486509,34535493832798366831470,36306615475246240863088,275659880251032605258060657,37783526057994817868659,26043881727984345999176293940335481,2535588952401153197015162557306,317311739751245410837715791247498266083292263993185151,2832520458062155433599218324353,26043881727981984815934859117728658,22392978635996709780170508754621332,309522645611320897482625942,2307797108824511213115429229471,2436553755900015493231129432992,18662045389796670932001409809126305,85080896432399607344587011642351162275,85080734133499023252970383310096602021,2218658173031143797527308800934,1393956766192847460915329800310937283859367,4549820300882864026717566634855085872714486696,2831163636525122303552369261923577744428555692203681583048414979829871676884194228,158193547863025361476930837198251365303,2436495720228595432264582239160,2238421686427551918456736682937,93546855044315598919847161296110470506455239627710,295012731672674566862410687,5397335738024849505672120249802769003003909057,32911838036754411623362,295010370201160965587342275,2228552016921805888008971621317,265995560126495510560412614,309522645467177112707240903,1388516896887678726222996641882120607732683,1350403942564537833399225782042702287705048,164178806342230369147424784305559049187,2159163297520647770226830480357,144902403591351316127886677234905125862,15172846946064592977805315045987305,298634195532309352269353963,2436495720228595419067758449646,277154422952952319775224271699652514800,2436525944407193544710496949233,19960020536583729518288184865166322,297428959638095568348845049,696982703574217583366856150860193460917242,2357267556533577324573147829243,309522645611320887280112636,24989077512599129068293971209982973,2535592586705766480249178592254,286547889409815368251872255]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 48793340095080783781964064890159777482738290281577908352340462136489512206789397770739879042577057504776924676729416096504658934235472976790864862128909094442633533837628865755411379020187034200907628930594660754741967469666705682204179849236139483283706241312675235312450434786562773014577352803996104747156010891457854846435843886529570497526685547057216951710954222935961368492376930939304918227533506519174232494731820957217920720382163341222505341872135080468436634830182737275711206177550686491489011711520369952347617311067180831489465049145734935671133859058105894990231813906504066785046103204190974552093209203832219803844241837211232378121059693843879525661488441577138967374535488147703172320241362330477480499474243227038671275500401971199272094277750813533892132513706346849292937817341125815920189589269629741201072890754050658079589010008065193552264644926258122240165358649902901921672282862802022999396086968283537909976773020425706827191042060929166191209541088968406876643972750187788197227447172855771859126295962100919384246742179127321592011706749138181732648050658219355761641322505955254464310352759703495671013836596829461270040619208725680094882043910053579517233357948656978645650767745546018160969242088711393082532986917128480690338203691183022079845076385861348458812238082454279378720637143395453421814707626590579446361640893257489911799713070824146806557928834682628640483417033076071629856784557744666438588348848697711020444713130617218698286375658815882184941604347191897490254358423991179957586310488762479981190094947984492032517730962556378856885879877207042335164458335149336161502876967985539248051569717056604573977169963655206813634445804142163242586952436979060471780391348776409873099179994222700685646881191859682881209709979403059009144153292907906548488282708362359024140343946657315203714366672267645787523807134744251167299719809906014356004577109015584061318917640550812356916250658453907672932205251224613789608551849379669773878013519346689925151776075737975578190742035704303848695989173838085532890130047247406696851006232718794172112422326629860148659304783449568664493660124864908062858120774238742957008318433400129996835516653714861186579268545576051907164047617275483893121637389947502876764676876641978649350258247851623397777329750841719021017574164618454217133655782039888064658913427071331535522603042255441572717969007780664386657770878283491728139198729846173843951318838577724029153158353828322430153855630430007980842278138967416829071331595850766285039645586256611645904245824039692079093004193297301369369642662984354835324289965597385314515303092944424534002135088742801102182872179704259800933919804048674791149857825353565306552929730471414959785844559699412770698826305154480900870658233114195100455622105735150571732110669890262278034919246145548814664390497055438983829371126967289077487156960293828203797897860399192433072595347222749570672900241028870540953919756825805580524998825163483197472434809248444938703592058571184295546306742761256275752580877971533907331861917020061089849146110277469751913812935101909615982002432654671799511280563365208358016808529197106536997555316703418592216715679572130346395142634016370961947597594402095784573739892985726066924212635721346408171451499943508782448221922848467083002952693675027532649407656381922246930454554064274271184172577251283599437401205698593930241656870502716328837372733627487983780036597611114166512709642634243008646452136624548984511232777431786243391046339514616417808375266686812002350469689350838664013154934626499449942486476616306415172739315131236140119129418711223949967306902583207747299142934014594579977164693112238705972263610356236879057059408723086143422012623316016840923545594234566543983469405225395494181774826376544555117477587598923893709928945645519319622435879914359618191632781629088644087482587472640393135313757638054694788360529553235116690090)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [34978918342278345528320,309522645467163914541175810,1361289658887129437629985866436475190383623,290166990302589734903616520,309522645467177111901934601,10142403264407387126731452154549258,1285060426603059688532028570113119282402315,85080734113695610434880810926968804368,10259567930148825944368897178533389917207008277,34535439789602837730326,1393965405119976311994013767152588662117399,2416720116099134423836301366296,285340734711810198651147289,85080734113695610434880810926969328668,259947093583189105867265054,2436561009897618968197820126240,42187625898326715601497396024038274244984581974650645068136770827124085801,461828554846816746537980971,29856974740725743986936139279143980,309522350427382521721099309,1361292982525234388692270779564035243086896,229723062631075845329589298,1393962083753946968706122509025764141044793,36602375944750834127931,170161387157184803759436836566828192832,4143813095423579201,273244834714925284021343298,3050424501049698372593137062980,309522645611314290210870341,2218658173032098565047700034630,3050424501049698372587767829577,1065681701128784267321395332142932783121537472054203477,276868955662456577206391897,3423140386208715867,309521759915285021760066653,2278081712620871291992487629923,2466267943767591010989392139365,1393949454384046702454935504988622505776230,222466703393909317098968168,93547479481516041509951680116586976238307868808298,2535609513438380730910772794475,11419370059878419459031375159457140913300444269,658865096222845462188230499495441822291054,35273309543754053522543,3763492480676610709049088316528,3723877189608053051911195858034,2227012519653604516969650643044061765899379,20203587747838630844136437937214580,309521760167585557207356533,299849025120701881922098294,2357317124706043034587751715959,270822407868612443466765432,2386991415807583766335438623866,2297859734160186512994514539643,11017880379184799049899801206492120752510080125,80427462424200768616662332784906343551,549939509884731427354822205739844720661634,3763491271455481086042254513285,37634781048553328579718,170161873994446090742926733858180764810,164838876416803102332665157564029080716,1604558906218305766707298178190,2060145022143431281212756726927,308303093296051953671115920,23909790886787887797393,170156356436161060409876254653904983192,44214974365898902536844484252674918008472383722655,162184964378319172181372838478873498792,2535609513438380704522493203625,42187625997047748386792712247613078403943112760223003508726775935498654920,305892768721132856131065035,766340218842205540312171928341033976949333014438876538,2387032521352242679496432883068,1393956766030370299385647292303201979471229,93547390278526606350949765435367394486700850681216,1897367392932773617538423902451276311682470485960409670254144206508961627804407252,231610794628395362478139779443522349282014484532932496888138603380184760325628,93547390278521953322787868978923436717212783482367]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2672507423416618343046503224066636187490510301800515969874677654470631161965329404640616947198247352193844614227311238111096591796969985438482196515424825105279036883521310818597635015337462159249559470803171936637948791511803742736559334061616925425337657726887312689281943142212466232751492084243998410513442913937706187537336713879257724594035315909521254436292612553035155046501541158074215684411092416997844438509345855622681763943306877290917660920814800967662465113140082090857162036656024971018255896505196601849760030765622803867414816108239461787261829390133575437294765314068460537045975485716241042695766658061207375428278941492409063656416553644033629831232058949314794324366649177741618765651390163288374367008067731460953758249377173567781361487683588668228288713941132933951090664417919858736425014954459641073045384369751480996399582125556788290574443962328188711549969771420899601116819798095699311737993406031008885025253308586534072052733325814597235278858932914041901403759835662165322898852053514387000220743495208692265343078269140691149906598884840430516568735687954036931554760110476662000779901613120144591560297341822820060614627932131128960708189589925390104446900759450013057579993647331794494325513201188325924379015303072057817205859442731759920551919551155288485015138335482281299433156530250806147154040968794449459432593087163599714439159687496585483641847886700449700751924838214075275739357611926761070409584588569539229015285684996282438082332039767548848721907780114495351992954398969059479044217395142937639151386516795018355820310187574323397710321246363524424002928626649026369659824948189296405341981933107936570987519742414971278799013517015632720978645164698159497144503552115500715235155709616475964112342702916804931013315755854768062478714688692208653242148234374468396509305299396436772885607143996882692133714759515323426558061421677739553221659128004381884975545886400285305728937121495849296712342692980665094988880463996450979603038810431451654510714134956928965400490921819611182570252230554878456166419252659249543770761257691108132806183108867026584964303001540867172261457816857227042688692272184024328208207482602491223968927437538051772709695309396550047640615215769504492803429281440096633092582730520864673584829758985913718959208890212132036789680570727012020586282750522922762039300504249777433603222108554179718758964710066249955483431739427630353178466226675794667966589447527307273758373590725302588384869971436589557341639366683026443619580132588665483650119541741142088949207841068154598693908015649385774441268211338810127849907980899494644532074969725395926215092925012024401917968523564902310937716051501665404681567648407409396775672971239483023983861062239799251026981570072725084087831260357056386351850723447584123153045924158702385069356550728556794230526623908769385083397338239844153337222009949302468900579737674475898423511709874797175884406729606435807261165103001409227022113933694621090992528986386083827578873285887629356698537511583505384127702172829978756734666290246354401015615198549859025906581800)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [44214974365894249751705042562472903095274088568741,309522645521213711166445478,766340218976020903199743975719018742922104243470866348,20528274686733089239515555171276718,44215465025844759823644332524198955799596689987514,2535573241236033225207296071611,31072868811685220892782295904988743092351461777531513750457574639075726492732260974845920121629888316993525883273073360312319]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 42729156617882199284259610805022409249014898132202667188107481897483755228186091377140426228378310655690895186812510920713361754826735858211630832202396963763875037058562149700557300898384510054867259985608565993213684822162853270675669389493456021262076435447807137598289479233175278209247243120454615114436279398035021550304744110675544642218267012553369645805119810352399127074118229779125939217363237701401446708315713185200623459480190581315053691341492952328104710142163069946073629346529646356779612667757183579786195507379733004342048989298072378253200718347511900324935465186295097795166830021688384304448139912362594912720597566643001710557763340328289527014540503583832697744900431762275347865108785745613748244073658468800688133864996819007852116298288373361799223771417378574250218316531590043583596462055572083647299092281509217865480797109173944044235944746984088901952379147635362436946632782788852944028423851862513069282382234783485431681847605724065112143513514213186574708222851449200803677839306444450993567947942324769195449105200723185466659251523412432250555444509307067537307456370487149112065247284712856762905174640742902003093323469730372433002124506071756055745321530335782721489282477905625243349643077215160512461396209506284855022705144620263214063609561427625305477261322130391322395710256814726321690039064486377890195269998863660974534090370349512443110885670798782246811757740166377361052036635394761757223686973984502155217442628035766443058551951975348877214766437747764997055716680427294124432632427974357963416768344038658281042296579695419285323251401351118335855185804603486918629125872732332129209142953952876689612888019548618219963863816276615125334841519112004144336848973027477928395631889988882442889989733489432816003667850299103866692429824546261088474590410737078586471836453329508473349542512478941960170084530682480253497707147272165574637218025421061914100781202292326679450207166232956183468794405613444500618915485979721334047913463661023905295836509008952820347358412767080950594618957991010897850790595567102042228469622229768008364111462753565850406906689020633883683697281705667535186385393978190275048243362561446404462995913937149081631193609273547165283339244956902418455289339384837264445147973953336876639033347436374541256725705907753037919955548067261357247944756635509268622448390109742249925328366444175248585039513762449855895874944364558781489969783929576001446514339225696462744828932660459654636457548568665909221057339492420319953558784101608124526276386317332892493693409889356603925151438217162749470772274407805126505889280852844511233376336574657076330524089606510268855076122840833474447942129731488604787982725236092767284995581178546044615943774029458808162815624962414883183296412380192285178758765799078556602116)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2535609513438380717724418381895,297423351251352848142473359,628644615024774798034516373711024846781207508401625700175086229667,766340218976020903199744163928225382488062039121860987,766340220893901325156542552713280209811905663355197950,2218658172441802754688994384383]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 191251859542745792068827643388920241530930423170847622746210988394000386345281699541669109761556193616321854753152188479366182015060272613121305805510887477034473293135241506752910130954025908560760480924763101758500475486415379568452730427751423957726592891204970781004805570160827185064449121963273159652950742468118015819671260020400766800609393773710956065766855338049834047895954519494407810597070333483328743446968551586510221425570466647434722251242072685815513814519509301363895761424528567972187174882918505910354678799464699557453144139471170089426163636946604552382430286809636929414918272540168797862851752221494874555239220353370539327030631352870546662536020666817714121351640221361328334527851677246288618968999749721919022772423833087582522320674843925299628034647920113903111143868578623765170650434534939986634010953519339436953830276327680492382777225070838683266858824687631602010174116945827592448987223024814150257983736433471127901886015939131105437518070372016609811015745797220018463993538831228148576020507608795216167383845445893038974176821801483029657595468450470473775842581648721434608004564087222875111205348999949946482214406638987005987705446743305504119957542441305250058571171955977283484625141412295190258820431350167634837253730354825146259463454027730233332921408858137560239181069963157860227994989168196015572979541024411558319889331187143280428095280640964117297423509562434241867724482459443879987757317994771473476743023631866589396821502581336184622105948971730531955394754865836452910510675272088289832832581904387973968946840043220138176240497601477480596514337984006384105166913002178949617832519904690114340183784915151718220737287606647568459098682640456362629257392250117588291303465941829527722220706255656636108530125916487514088005374449144992814018224086861272771993953952621988855563653193703121322905397234816194016066594142033401339163297764639924599972517827525175796269148417089549476220612962885513815867734015297895111702746979758959227668491972981638997169492262304813860433835376686238202836764286710324447268917158070116093165724195130927598564803551390312150451277337081160436745990393735336010720266898334971405972769163954879814413887208408286617116712155934394128419938580310531873694546444446427736107530162061178899700700770828437866780523039538498919647290000204893614455651616458311078921399180972543940454878409881041908075398198887478687067867583505480726554947760199940862967124376950099369889307898151265678329090374891898416016315257943439773383751477711100657860540015211939246372047204787736135313751465852764464572711246934100779402810967650398806998728543119951059754168549428145979744634950304394364957912802716180824722691210877951609820867988825283495593022242775266457666137000789148)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3451278015931178885373532334022766764035301851194674176746276103526956,2535607094700991517154474826285,93547390011721301660124997036013030141858428099288,93547479525076172403208081895146531324040768789212,309521760131583148199025377,3050406367162404153156858977070,93547390011721301660124997037046047809986162990048,93547390213170456881613168336772866948056803580899,11419359166854344964542109588458790669977000935,124238924575360617808908053886873806972120487042035,2535609513438380717715827432436,2535609512847994848568916417525,7847122533249675590807873685039402786675215910018734758904,766340220760227524388260746834966278094475884906814460,6277865081356586083008811708867237497972820308209183890431]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 348864128678330533172250886555606342325287482901451353202465333886560467011214282069262481460829943056711257051271694349350772401234930736506674481499554324186451282545720133885270794170355497460994547680160128836650119042007745035713461204296030270968164938505827207154583149193078099428656389942939437356970824844549318686474029489744574276676921236628141076542438621858451347622225800593815604712704553849491687489427105183528877184834379499648117285841621874760496904009129731623965152179352996682611090235989808582810315091695893931010892389806779435673414882371156165882979813017120247094934505733724520627378883794444982806781830403658430348310232461982563230017363714557177915476181066283345577915731164871331169315227522308262200294624926338051553635625767899787175607577996797395444295560643398981386264461830889721188798644405399700979138691175221049148896069972653497850950452096404859331320482241669370111387920563183050116143159548188436978710114177321035493427649822706535313070368864273588528910519603097015808964253976734720750896866487865045637885750908228391444485210773055327836268683330915653694208676506789835412461605289385015980895837557968542744680844570054854820354774555540326630524051041563531346530140074038682413108629996263572521370033700097771359023687239188434143233987432558833614073917446704822021004426698029532511952005005093398007648201262985542983900201882057756000453606549819842660424694610467520070815488057502538661359446881140761414706162184718872379050296915503561057253359458674418468184807310312270598182016230551995395663694572938833392691338290286432208075718619133618489796212168374414436403898394237647957730894855261179751752409807983473112282821259684885608835977601447799612346942902572987469015628904130601791523584526792863664228563040675366359595229955054140311858498437424769406596395153636117767240183866175023845803564443898111906774593516729576924453881983128445822903817940438753499193695162141177093076880574802027996626141306298248770533674396741557417480555171794332588437009218565566612953724688305144502820441346384619637796244671930011733831894686660956870703473653388443842072480212585406976594389769744450901431047734980720266506035318105434556171883069841413039299688350987343602626032914216515615111414645656286953252305939923540030829318553503797394913267277177039352826811859578957003737234333763656688772419015560121532061411168653466182335632077227867693785514154966138144601080749128098146495753956637764129375522855698202353924342180155048933814838159329250848868292920443263945904335431799848236982228128005141885655102691318730417312927011115155282445625828922342612957378887404436106726030626387255891319681061133631642768156490600205871637460362665333322608778783441666856318356400022926956301905033298750346905356752597846139643392141971638)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [20771713134087214659384079620971620,11419359132290197956558227176238834045149912189,203121970107112593835695230,11151712112846314364934975364545932863846325377,37635789863667294772357,36306507388855183973511,166173459731331928607828339608989146250,297423794045288006176939147,2476149696628070683185024572557,2535609513438380704521687899278,20203657036208627144682502389767312,2535607094700991528149591104657,93547479530524013749996750303131734337581097032851,25680714304861597834389,2466258269556318346819215957143,2436525943521749829172438277272,302267762492004611255803033,2228552016921805903403476589723,93547211899800235206907577170228227767210003537059,17687865733289146659803410784459941,257528356446190115056557222,3723878398533872664338930375848,2505882025615091047742397357226,2436545286334863663240038784171,34978125583382422363308,1328614575402279006251232184760380370590893,307104349142302925967629486,2525695103493445145635467238575,2535602259293131190783443770544,308312833285020260097531057,270830672082147016885279923,11419027014706078828016956923274631816810470589,19797899940475415060339222150618306,2377133843234203759587235863748,36601078573765005843660,243021246520722781740604622,2476177510334736138526879456463,3723878398533818590357076352378,754365772826956247164691143681297561354501754903731580,273244834714931881091112317,20284826335851861729320266833141118,37634654943364911504767,36602663981589582617985,32616690140372225662339,37192960029470452227461,32174977212080062176646,3050406367162404153155515981191,51428270671624536635256768584002436222078250411542623667756496,36602375751210209680850,15543241087266612998686005094196549366723697428502391842226651731059901274553897065983]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1555353987863426257939719898323001601885890464367224132740145600680100055238942408413621191917939016639395362125362420875674561475233128310786929886414353561366098976893373617889933179865626883185977202370343225509026413498516898019205775112407122197364475625740639792821434880236556596984158666273288409489110858856842167066399349567750165905202370668287384587027401785596287165344553739133429429115646958704795979165380111298600491461267065935888216668427316741478442873874956358648264882205537622252093094126768847282842055244996301149975461543296446220248863188013404294695366104723272733128868149618754334172254253927862624776601712388907226916010581187674333654374160327075407370299312227407965230544312857483803555459866578222093859421703623877031878384271819543038225555297902779449764830661931139722806848325489129806442445860133799427203796593813264410808017408492721750296348308104557742490892413289404183385121672201847540697283238878871970345370123235176563741755156510340929838125263925936885806387356516063918729831053169233279506351026947066453096245426686072989490087337680899688130110825540138064061816836830469060700691014314715579109832216808148354031140051185006925753906947051433277576412012847304102029741595367733437817485495127254211407581133327306620025027983917294909664629986534793175597051139616160712069664295798736051165517182296170822240251317653486542675611752330747866033586602849435907243953924116382052922409833127806233018771510408938088298963026328826116162323081848138263088572111357899667055302053922657443805220762805743118595916947646124526046635200866193092548488459731268862419685816612179639349210279510364079091086603726138954099625142728120695998147342615948740473953036616069400328764019789727669572237562836771623873205567427817163500381421153318126483578131418907072995445113899829384814617646478305217804463568216325491644649336257854771459010661248482266686968058820939507802159763890029969302235666460604609736949363827777949379204557835027709648582015395596115467615552791065547395630998778138412477264277378322090516335466284664165182069444750800019109061074763230105285098927789747603640229865716469872498833583656334945935424707685616616379522502133467382795662172528017918740961679232055186670906292087958585733501695557501707100142787739250998806384779452016442171185065710705720989627727823319750135797792427256788030153464205396711823547529592778134911172920546573739370526998116536251098666980764907164651220231121290671994749208741651435770318548343385790273753248373633636066329617322539172323742399673828715130642296046257553228727083347409798844746498024167929080627807150558986526775820935151926295141175600671316285749105141148032996509581097883667847839152742997653419629690068831233937896370311453987556656573892189314910274985915696257291070050554708236823455572675337175861817370436734649129196039080580928260546615326989291040139596470262410649730295234481528806770773056205550050635728)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [309522350157142350796529194,33945143977044304174689,20771713121989249041579839826304740,163513705180270131314024230651876188115,4017553956854800342,93547479214702095782617563180066712356021863325688,37488324131594596032508,2307798318193863333446559866877,221259843537527143557636094,4594082886394814463]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 368813993646440815111966937244130281281990013530572263137786049537293804143270844021281463260040659434354490662313215215161074197236983237443785660219080219571525084135270634057313563707071777599204352649928473707592256086802970619313995687555394615663863387963679076332312407121528477992718396671443745037103489231407749232766108422116013447330742025340584308779776142996018355512107938586875628556162213647969141025438561647632443124898357790182988339029764206817400096359476267378257929730436259108843521324961585532135419198529699344154402947809001691403429675485660251242272477633896708685301393461270409104595068098194020743645130270767439574596860758112902862407883322264896492588700985979727938419620465235658591905391607527726501212236143727608454689832065742611011574674075418225709232927889798435956595840981092698933453354313132491631361546416447629722371384579221201313102483130673004366029897665602772340436344772336845672601527900773461433991947404535295333919559385469657113330011830829399895936622745215507772929235619725381770481963820352101121921520769131590500495052631561839597147254086705316113560527019673018019039542056951120266275081720854678638918184158463125366850137047905260964182843904955725192066689625235822939768127142552053572712056948929825155687843258950566760216277156998936685189959113336202915315533499711211174633209008528310751975556534696485338332605883950843077125700248116440775621302090717047029109660242993915022064370530575092849324102763502184957982173580185657230240950235394154957455376679347534490745323133104999134524252837118679254487259748308211817218210275160070713159031475346760097210420225861600280734210959673763786349300854733247699407261762822159902699042811985116202619027203814220149906558215050631191962991806680967655463155382587712536424425565741069014554128174495857446966096691615981547980130428557966154409640845461771528413593163855426556146664422676218873959761350627320388712201415001985325757144428475571222010825938048278665677327402136445705306161832532385290693710013903485196037548987212650498671438892460250580389064672793369092177380591874883185928783495312665668446191452366684180790405539055541305849262135818238361625857076618392766152914955054958958420226025972051736266730064012469557791230782488119812781736485017395042104523444201372153931959395183014893851905574077164890111414080351626614557828273338741401537077178090444124064021841637325832350031755861460397841912109994239489598779026939686443423901750031733710485142394694679892325311395507237733613618086822934123928277338202241468985586696253520349648917380666902379744888761931367859603029344013452035083197592490589348497187660123715996050133740342741835140000633012948994223085423838919018726910671362389515410570895539143272271238645035956178969034069214455100217004321417326368824267293952066421015416)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3927605124642086912,281713661888771788001648642,37783417958408547639299,2525689065948707416133776318469,2387032527107626828289685725192,19960278086147424687326398017052682,295004614078322860752019467,2535609513881102575493447622670,309522645611327484350406671,459410555597559907776634896,279289021235282238562312213,291384329711228145885454360,1238086335987229865071686885401,3783298311641415384663353434139,2268167311384726566704895467548,33832327020622881016240913838645279,10385831800987052239343518724792352,20284846158609854566378692655390753,1312253104594410628840993462077486409850916,19960169089388443691848181800869925,85080896432395979681468193672747458599,169496691514600756586147933799960256553,691534197289090749127813928426111381807148,276871612173769171545464877,16552139934422512410727821809164335,2139382856949714265776266059825,10304702164991035156725125017772082,2476177510334213606610425716789,308311653576219420471173179,36601583168240442187838,285340734711847580704874560,309522645611292308568744001,2387025266911683102404143882306,37634727007558166061124,25962752096817538851017276697387077,37486918810581583503434,270825949751560991858008140,163512407106055497606972960848680132685,309521760077484977357627471,2535609513438380717723344642128,2535609513438434796092506742874,2436547711122496689609221283931,1339504275514120314093336072836346551312477,309521760077504764539871327,1312253104513261183385758214297299018719328,276871169560024183193870433,162184639830051325739460424228714717282,253902021709162212166836327,275668145617477685215928424,191033303629931729860305005,2218579583702166693220635779182,305892768721132859352686704,1339503611224640976504080513083081382502514,849412585440368900802466848523251121004660,18243686587591431418082624043614464056018280566,6958513139126598181903083223097701277492256888,295009779797226828402892922,28558900526089675608296524681814140,191033302783254999914651775,2466273990020326920764349259904,309522645683327902709424266,170161711735153546822488256557863542925,84568940071167465324315983302302028277805724303648663812579472,37635645818847963881628,3763492480381408787072150282399,304685907621590061551493283,10527198677854284392668885936435605905565687977,299836627539363550102167727,31436548934595548848305,4107749086650343615,160191122354913103394209757267808362700,696982703574217560394166525173456816283869,257528799204034895367741668,3825483055347323281070230066113280890452743019013804859624,257528208872217734170648810,302259054529800367040471277,297423793973223808626893039,297422760919513692418056433,31338430794094410944875973737767286659651998662396132132266229,466979008825040026677786605558324281185314102087393537,37783526016212301488387,2535602251027890870688748019972,35126762546024131371269,31731696813386354172166,309522645737428272843038983,309522645052762382226628872,20771653705709708188312404438688009,259946060457416992473522442,295004613916182279050862859,1257880076069948437562737533196,1257898213499882300444222693645,152878501950683989444595891082940522767,10304702158946406058651975116923152,10142413171556249846133802480869649,26043881727983312981501561618964754,20771653702081896955120884990746899,18256159472128042125131809941233941,754365772826831021924111456507273681739424327910859031,81853548186593037870064481060550849173017295069464,88063681319885046007711031458710537396011471347994,4468072241212072220,2476177510334555939558418129181,33060384707480843723038,309522645665335493895430431,164844231250270890557362369942523748643,3723878398533872721526152503589,286547594045645034651263270,295005056854223827994550578,259947093583189105867465012,309521760131525973862293816,30911660040108546434440618560201017,28272950384702914185423813626637918253361854229661093283747709820792086863,298640689669089370341253456,92815345869614391166580439444587842927812330529106,273244834823031467629715795,299847252377682207286141268,257528356446190116398080365,766317930942236244042913057758328079309055744810033519,10883765568480735634637458069083190346751287668,2416730996874286876269943759221,2416739461273719729719708131702,295005499576081594338943351,19797929612346304102956218670293371,309522645683363088960823691,766335469095699577765259843496185761754112760298217949,309522350517465499452088800,766317930942236244044616809913072462881847415912931826,92815345869614391166570532296610657326187554939379,51426725811357810239955655844751939468265855020661747387081214,2495905959715647601767597613567]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 267817975589067525512657234180488708414919947633520359248144628543991853762936044306823545565130087186812946077023967303764994364539243978360273611335160640910262354997833289509579900856968278382966921851751619307517488110585920770013340317875672651666122659251163653840267752890802345904849388954877459250623826733457029952126105007304792777397651072060836432758560811699417379376422574413714685521582946491070415728920199003467403320885065787959410347561964878846615830718779522329609820820052119347141754904741845937559845503832734601235579261542593968870713487708918667700887365619923260259781982062748204191635793948699803422579150609420514251209378171990908347824049528661899768137956519818270704995959333445091220776324312802598457107066721040434419033269914864641559782396385489590339747468482219449053726223189807809522084669599494901309076070403011649701170638648004741454802761156549923235346439714990603929787210503999525963304375842914673044034078232394489867155551335474061494930320026903726953824814414731868843120941529860791775922983668895756248824535183914534722182496519599008713552476824693772671183651564708141097068693537097768600917862732500643679845619563860061403620880133730248051603835401711214774657130593336600168306335819755177944434969343651141671842380045259667136739411462406299551296668487753082342003164361095490633137286043383827373727380455153447451826143898175987067260019549827733882540080528792065130252577780120288553630253948738947752121041990029457092488858523892851468229755766225053188875720972948590522806866688509673144972862832346677620564851949164876629602387228806517589807496838772957027275596086449886200046259969100879190398893649175944943710950669602739116328241791574378216826849994460825985295487837945287037380880755559584581454084276576658531496748744310365866687412297304247029946620398159338612442077011344055218271880308948184067958943316912481327192519261365005273512105261358148458099104180108512260870444634656002388621889845869859272152436602555304040085934462041352690732106303675475564901497562792197283702964014345255649151886997437500562384778886329018850499543188926458830259616622588038900603005411845735260723709690572688913164155943706744770619810646750472878638652583549538732806342641689079987170329167362990837691199643948032323847647429906586673916377987861126212121820977186346037534279123972357014311432302238065941496785314304337441121471761657516862983966860385726742318999709280764667464489307046932684030602782917248338805702999438328829516663907785601189283996427405233738918691302580031160459705477178304755169635085663748860370479382489324022682501863559981803191297607419176800847796273419813994885402055030776438056626830112556300861583699885065104261213432993091923097177871355633409802043061331017646514265978762430071361233913856880563885332261843231769378120081758489601321197475669905779741543825263186803507030817486777567483375316945388034794282257184408570556503574848954665248934065699453952338489210382298271167353006993066991024642100508284771059935267352309939820391416310905141553029956086295588162934050104332102612594318464874282676919525832285106746068585330272685639632667397428365653577569181540178050888906951492624333843861633850100734892577424992621992655850631966372699096242467022565682845172302212855355169790278392135153598050445535859221416605352523465549362927201430075904164262385560241529952818039700661650898408488047254860672805665876874471772956404856314718481208319107571075578869840825077982775276823664329511120707787053185849107907129304233858107273671780121023833741081307504455870289297213939854982768482241078682484373018)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [304676020473101509591966208,2387028896198043255503705383437,222469359995293901565764110,93544669304472197759144660362035076821822936588818,307093872112330767941444119,5709671416650001251754816520731342321277641240,1897311299071446528980241561785752248379766625295121851959097841282957000926175772,19797929608717460338546900405559842,2387025266911773189790659453475,37191878787283050471973,299847254161309967449891368,1132576038193868484915195230697409452712491,167502525319324692124102191981284434478,297423793991242609478181423,2525699947904433569438148829744,191033303774046917936161331,31731822944967077962293,85080734143383199721626390246577939004,276871612317917347922944574,20446986576275353113437286687449673,2525618940281203519462140944970,2357267558304716979222925648460,32026880723170248696668,31140950614475461436253,93547479481510056414256667532400628259485236732884,309522645521136743473456085,270825063190952745406735318,2069065681615862216261681366424210197324759,1339506269924288856628132007906351757796318,164843744809155253914886086218228835319,2208752234274979763305977881592,170161873400159912434469964320013689852,279289906697023172663288830,3723878399419406447471489754111]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 37637936613982403554384810342085831551744495555111726311261195176136885933071196050254272031998999555895428041990271827969259333380754970855262380215950881811977404855863831150566313432327501227865055524424627882701545450327440045901727663100055432126190495515848246979263448767919415862861248709210128779638820474165511634381566800864544845058382537422427964483555829220607030898876950735251215957731019064424319032289171318976435165703168059336872781864670332561932182449689894237970556024231034258687162491940736195879291058022374127835838703263827126329456471541492226871400108018440786408530546534734584674395900664381906616169406058902859047846649455159173901787551055462518714939613506808525383672986923008376901273833970695485496995808972734580828754908363894285912703442055843598538499476108647479357193340257755953074489736170607494367203451708566235879681173810739319508396967305153439494685985100275546857346908531544852554325060600699793579515187869607974573194716503320171670701024652664972572348151586864186391017301706208275070207933151252323959929015207903092399170535562566862793642261792389445695164031949246266176376377604968211050963035961086551752575760700552351191287653224260807699609998224265343706705120921515153525536092653501588009526901405423127509396114058966843057906120573874702366970361658877936651107235904415580519459032988809704811622109087610865965844623867160237987385602550721523622060906600292749161663019968311883303806761936935067831241224218805150993458008511955361794370920176150526285537712928685527100211168115168528429474230274356501913219599016101417086565168319479256015088440255564552634683393997859419307321752222595039684410531245577965652220751266002396814551347582224869312872197211315679994128545220276448645816706999749474612703051034882763508427171464502375064283499568030447707317912857576938636702154341204398207466107453228936553260032286447311939091757835247064143990366761931676326596243091645966605517283646384647008286325277149777394337259788491924445981074447235119516202410625380788985045072069441212136002329444678132626348047313136840217349664975238946122216127560025880769603323707887342669267353264574424041433483067244543370931585090082475699187089611490731361285580237031267032056049503683798807035736819503432685150945610743018499302038400498414401455037918397070172278728205487380992715513166837985566758895437640252153470960788217990013603362075829473923699374768989016077843123989214326741238001594713163694756235738573455194034215877328580552408668848033442675141636949389293814988199654274212140626433901770995811725950817274208455995677353849729488530762846159160208827272458937038132776596972307404192963209822418321217496923752613164055870237616135180027411971426932932492001998454593534770497240873208063987786810028952780877092763140367054639067246539130534617127473926650902262307835139291666257570699914747226142494474150658735327937211032649651334446650480782697065456104058116766198707541023710087469879551856464)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [37783526022810445784065,83086648750900355681845256570205643779,37783417923224175551494,257527913670269359289574410,226096285172231957805474827,85080734143383199721572292067951682583,304677644146900954252747802,34535439787401395217436,275661653156333624854225949,304677644146900954252747808,34977837320018503050275,152878501950716630884501387035215275060,103689925955632301895366345899813774392,57004139652063299433443398268718696713600031925306,34535439787402737394748,210377886208024209373013067,152215023827184312238058231641702212759,93544669304472197759362541449156136394941336004005,766325238584238261444832387953112982745394829528540588,162184639830034396645680959728705971632,170161387038323221750205428349486900661,14317927847324904254923858316646093473595565494,6958529480656470540057106054500625900047738299,20771653682732590100922531973047740,2535592586705766480248910161341,270822703088575216857523646,19797889998264751588655474400470463,37487819466751489385926,33797732176031713469895,31879811257309774587336,31436548934596890371529,302267762221753456221332938,1257893372483076767402978747853,3486192698523052831414101714382,2535602256783509215467315275215,291380788206617160766236117,1393962082374148834315056185921754975053276,2387030107042054009230235411934,152877447324839575794104331273291834849,309521760167585556402054626,14317927834031001179414994650882482255185094128,3783299521305122719464814519794,309521760131561158234908147,280504588423245939216590326,33945864616753132086777,36750364191107796837883,218840516320954376820499964,36454369571815103014398,2317687329478804759325543638527]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 5062705203848454828381826979492827780567177172757912639433139271798357843016720622523722480749027510496415077532807877958121208349668592768775346422124132312481542789559691083533735681425542930732632889142093127480007635240898048165717480788295994808257550591632568497400246257366747447668593784156612144734421547282376808113626110768368551740881246552317285707554233625861350341596719576354173080107423013158490902785650488917442185706796384343419643534562054607421706531236954422035545547258036399724698515244236447386792918480667378467706817278507158923818835252048570962676418898033595000651207285050552783689227372795250404650172596538607146535008926697346933513708994619334798257859572626151322137248893929529979732556841002595656222973170936219641995469464786737511937939453626817570641429167550845123047429979476017066940706835766978241938039254608917731444767566099321335429294779517178230450140067551608250144448669783360904862047758465821404926233506632495383888291499998892524726725235941564831750721853159391167574962586023435429384933869061003839566302008957263459951376563354341032426645241561192948394459483509849473632996312739471608415326704119364334472727142549542786929683298413183574155244017142313251799833463571503729760471007414507787269597989985727969596822122192530989466820854698378391742416858782011093292380738506521082874647779192297244417888432804656137945799401969209000074825167219310530033003669056164206070875104735429760826597243346929099781943297059665157486004647063552586094221452577723875158206893855310085446977104202960307429521472912774662536136559734701985051592051644574441682469275220729089004536717318704179962145599265111410741431069571686348196141468345674971136260864637818256813462159387645979613646629974578540226828433424593765880143156073415886598891122802561527407737012633172212662354313013557839322658429576960723513286473711041984576653546266678371650609158418658014948164907431867550650228124907341598640196710249196600316354582332396727126061197089729924701994526223677951619245195097567933765004990685251134378662147008579261297722113573614795876597366549307507749191519803344267740434953835625951818591608128043824076467654896750032123862650374344275124261257254013678466585007194476485712521195632225743073854699071830519343654229472596662717504933243546334236809406502217721940987672586824956733884805285338649620601338596078856755577784853891547518509835377780542745248415387390898380950970815887876499403010592221588024685686776600700675183638402732965754770773349783706558161452993609129166056623354710963652735022647864894927057695146305767271107289176813029113645172340021163457034545802221724792180965513591286249655372637321964607545172462190958825094361340912841309801951150596195702676499064016962392943415058425708364568713040047710071273827499944590946511099024407819199053546411790205720487283992159994248315189213433395732679834094817128943279447797129170050692806107671309284621181349660538121418247431510308954644669099535865050524150398157310900071804008359375412518215229539044795449857093234459915885943693730590449333284178177889047148624762301891860885017113023254622373275040499190)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [34536232493501968688645,2505873561068372577624974566927,20203548128917243214931428000015893,64482214517932279534014322887235009916750632089169926948791845,297428516934256602317956647,162180664002340791215323953455094965804,270832296386490006026200632,170161873994417072833907209797783922244,278086146560290297763210825,257525109368818199826409035,163510459935312423832568265031564535372,256724425065221414094647224883582425722271647367067067164738233936,17282405734701847131815417668838993,281713513450128059401119318,217629966953473944232961635,84416120086082913803378940003683935875,37193104124863022016137,257527913382010391804913290,10385851615280202795499763614623378,20284846146524433545214508183234222,2367224277700580852878193600191,20771544752475598581775229837518529,20771524945434970015690831451530946,308311357329262189065676483,308311358410126099634595524,308311358338068505596667589,214005698558268983091275462,288967953919617763564725959,272039155990619984778634952,766338758946249090283011886197731799910345470215333577,20771544714997274860243238981084874,18255842526834626502712636761581260,20771713057915737862072940857534158,754365770552144119977599508381399949557638648719779535,299847253152285948957173456,16308879773406439554280334918821585,93547479416151251004105734479646804218232773158610,164842446299156711568855973828886406867,20771713057915590144005162836829908,152211535163591127849389467253307483861,281711299840839214254925527,154205377177074333361311459647379351258,1393946130421413285757331802786306636785372,1393964742534358035231750112592326134998756,11419027014706078828020588423099958573979805414,154209028357472142614161265270209783527,154205863954912074556499510133024237296,1339513576864816123311208301865100668446454,149552997923518875142054992592608569079,2367219441554580536592465536762,1339503610007627072015264815574843013342977,132938216032259360084288571514117039877,670544265674134398031569930539072073547965592272512838,93547211605759713415139894978577427661334422366119,218839483141150066235811752,3825492035178713828177423542809160355826456352767775385513,15173054939335924514965405270157229,1339484334416875763322532939646960183158702,6277865082452221612920924706102013594124379900975917180856,2416723743319369188481472014265,11419337354218715016496565520263958411984381883,2535609504140086687503584405438,6277865067104536339075332207424871490433224088679481223154,6277865067104536339075332207424900506128634365676438300668,231612340997088704127083976214266661286551061573201044013677112673619913091071]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 65506967216004852080103875613098173347140031869344758668262420480369557343978098188903935062541793136323495485506912391571031388677225382111135475137765807834426510488853828475336291560861277095869025977636682620738281258966191381687361191565936541172490058945436084369383424812370806342975231718609855133841480524006921043748154041241323077140226312870886217431285665827172510087877372906625026563451844620616247476568132170478944450689493824076768995589735424817335047276376611642451914567095734239369323574034384678221667275593753204047467078525555922532433443460625492203785418280382869249861769037535799126154969235119078509832701658507245019801803384471184113283253451373419238111676789060114921894978686573382163846118516282617381634166865951347237520626573894752148147056709765283851751972546314070253402715950022520522966999326128388410311359689504017784902192412138150865425024664955943765345502917530903094110727935972763637903237524712919068686490582648373163336004583010941625711048035939900885474154440415128337024575820333483963410888043356883157524372207141973935255645251497138075977998945890698440825646448275606527709492649335874309257268889811599498774858628000421310278840894188095708181676298143550583497237870181557591641591521902786598353689374175893667645805503843078023128115378338592078237768838768988840855454751847111241588782024257972717142463799188754133480367511344617284204307460849491379073087594887714602506139736365084667068580665305199643545494717107835150368549855616008317727565755790187393146134260167813844998655440278084832245048628030730331129244022846923036168030677830674886478307145842095204138715887672150579276407769533139277195305360037400036085190129157176961382949116871571679295492405371432659442086138669931964517224234931130461910074720231427870876425702085515187929620539214772705870456855242131216543916421798823537183608618335783620653512328857154115291620844629463403963610931695309958546842328804975238445611454310236262996130203789545470504450939067859022135509995877242333577806134989130563132882607276960215639320205624934535988315076531364919124639844911439475432375488313915839188465498714505274388842479485637997716887384995931752580999844257623617957177726094261233067786566983525592778541057787573468975610723233272520713616420921595778008673765230858964986733459491153763365258503511109237236322161424197110371521029137510309027009852091995552725006026038226258234042216329881847843304919638696414023406484315561961835880227601741828272687594289149469934670692829143586627266638149468134843863993924332215656268391076206405137739991745985639649484882813585142305944662037594476367187751610353167885997113375019439618656682306677165640603091355764975715776392730599443591554297318613641573449285523153245479625277684846264029796259135570688946659826724195408421021751650937276803676875796571044969210491590802061635759438332175514944796899201529344247156134116678363747373791687769381476297720745520505002779118063437218337563348157730105428137373239069929909399988435303587658046285537141456266025851355193650934946107424447414388424142602577409639584256105968341288231072750954260296416180120576697537526423207740055287419477135115325330421840621165552387184887734171575001952374093657714302658103076191918399864116859661148921208523696)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [11419027014706078828016957218422536996163299693,11419027014706078828016948216195256243788327280,11419206700410919562709429897456048215067339123,51426725808363923957460997431808036585989126369708669630556533,86603250216328981916635760473479532272186737699194,10259377374017273569941831287561113913028127100,132938216061971130690827075689252792701,18580846421901357319646277689813376,6277856080696209985323126167973441193884876895929840314754,1361283676712061772126766497270489234155919,93544669304472197759293213178260234871993667561872,766329623089150254153587048563907183674488307466512785,93544669304472197759114935305493304736858097199506,93544669304472197759114944965388733052929549674900,93546096568499786883982787956088714892902017149333,11419027014706078828016948216051130057911839128,3451284598551764623757783250123196045119611077926388930049125963934106,231605383187432437619584747184111678727874193997310603679776553797809548863906,18580499760003845741785634285955493,299836037099438003320269224,3451189148238784635358821469496262093189318438831770357993468567529899,6277676490278799311206189909303564871101228922461372688815,2317695794469326098457391147441,11419337354218715016496565520263958411984382387,287751944694438015379024308,132938216061971130690484795520502868405,6277676490278799311213501718104330582689024497338683369910,1257898210547538438770956183991,152878501940810694637094555626691766712,33797732151842458151362,18580499760002960171969317666957769,93544669304472197759114914742243566957370348022219,51426725808363923957330309729185319540627716050880666664741326,628634167622509072027155558047302179365125522699300568663369591247,11419027014706078828016948216375400228883147217,11419027014706078828016948216375400228883147218,421299187329248384099138472523925641592949710657149012481110059491,1393946128230675364075408603945441424189932,231605383187432437619584750177997916604700013121297832713391955453157472872944,855652491178725193539387211583648506673092830933649237542399893357599913831407029512915159936499522087423]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 135307386278053794527853353129293601603835630713652875352420547817895004682280340344362798566742581644046045441709800250379534010673491630339640605555088499324817557974184601331769526233517900817885518413939501870398536528584347392436522281739784377636704994822084115451674931891629542807083155467497771351919411715720706604670145424710585812460014378046159198562243828908704230053711039846112836354950055306768970382063567805866611713670381145103392396139016259815537652974574003482542863176500953984884178934231586258367246304742602451287327208539555771447805216409719099623820580243374289544096546053131454205169830270300614083825468627559950933862031883663032575671239465009895712883306482080432430279088313245974041280025572056420454233760665530500271513675868297578524494420983538692662278435351624014812869875051377109500426827076225374772702309335175680488188817507096691897444731339199440262277081010644925221652109198628150303332047804778310188598593618988290911550895863781409877889432756280834312293443337762742872709050930844953113196256520470569079381093253218595490924851604950900591008902664169138686621547599483816963716198249054842376759964213308094218550067919226647534488764493874359053150969520586327176265836600668538291890624775894223557670968977368783183413514762542738972689402419382729377478905155505656331588115482483693814892069775537732406538657357338977363152029293726704768835767493234152275789820528195788422669418410289816350879923144396167627060567676952896364312116653940568594462964364478303427049334431125883592314110025575830957380954631756951761733014211110121901180029478524089566952161715494722365245101525831063390011024412909488209848493425944236041520410943761425275926434491700372688124224387245886931838020357036059468842963799600151505319057102226029332328036215751524835656909311179631510764759533422080068192815361446275859514254734006005120559306875028547826940065946691398938237010146668108773601273810614644712175724744516279192976691889796896241418323614894534487454480515658361668962547545187934270204037508125636344351591024575937519718991206062863161459263457081015751140551969654884838111733320880670787805719224403241431751194974419650274870944766024892264004993132331744576592305257962201207492021072439104678113583010992002207428543091945361189846667296226373554593714239437896615319083401611710835712590689167148756453077177028653313511692416764030058084896292405724465914957542127763152970873356012238599986250493491154949182051522405989884743431175982155817684267503070237283122822339575986942918053712735023412474521822802131128493727354867326961279017055024142524110810459051086633585212024620380254307965335208950414446157751673834185360137831328072215060483200141894614912193575589723734873020471821070449630480582743958581570148682610606520721805672386098637043122235607270831225703146818202381304917424266148433737100740103599038364054628143576922662740865892272486580233591918984987409631827291117980435614294376821003587138586187422706290704262451294641084821301898041624136)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1393924196131113138185662624029678962092897]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 354 s13 10752 (Replay.Compact.unpack 354 10752 430525358798491962804719999394490884063522017175523748328287463200452804250265400494548357400269791698656638466773918432766366568097389939099938982493338148343896161012921508910512908786271212683843488566045906760588068924267586420523632724641389362207417664315599015435766862837209508068166184668758379401843973320471582103751414669766932947602727273378241169461096529829384205859326461294471540417117324540569430804988106283036395008766650096977946563105627095401297099022576353972838053274825809091823140856798653018840457583325728300625223668272360764499224144782763194816688728366804819652301097766623525387300037408347484003797389949765401391885296181027007869866986973469669377068312811627539666447043527758041490412226607486593048811104611145925503229191834120998341107346865952362529121703009107540981879928795432948087713963693379582062070038258764869640754015543170694000227673554046791547152072657630995917226690710391670476333560090904765202816915126763171041911735962053606309904419461315709664160694032369516382804370680492494107550122570800485792934462807748558532486939513032208331172964378834795340582740782397309887467584990409663053884212314440270473943157901040044657139896392521659155665946574715850958932219703505439349848555568005377104886857869810695393272158049740728824039916671566899996768802240042659925509382404175973426699390290657282709370781906580221722408771107723330631533577230598507268073634418790564698778578651359521811650294004108798318723456806637126541450874737297514230233502077309155161908997891151296206539630794192459271293068337940065538664845495816828301953760233936975327264017925852221067053926049286695383070436791973205837485762502064874083374808793353091848868432905663911593528024119201686326937645679681298716814917651162021250671243888023709018754319431592875517244399911848202007345928568613092542312319381232291260344208019451248275266826777202546446403179295164702616542348898161728057947361162998900631356)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430841143854647028449655164394829361108626543616712205402112 := by
  have h := step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))) 11105
  rw [show get s14 11105 = 115792089237316195430841143854647028449655164394829361108626543616712205402112 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have bit3 : assign z 94 = true := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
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
  have choices : ∀ i : Nat, (115792089237316195430841143854647028449655164394829361108626543616712205402112 : Nat).testBit i → i=28 ∨ i=40 ∨ i=45 ∨ i=65 ∨ i=156 ∨ i=183 ∨ i=187 ∨ i=189 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430841143854647028449655164394829361108626543616712205402112 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430841143854647028449655164394829361108626543616712205402112 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430841143854647028449655164394829361108626543616712205402112 : Nat).testBit i.val → i.val=28 ∨ i.val=40 ∨ i.val=45 ∨ i.val=65 ∨ i.val=156 ∨ i.val=183 ∨ i.val=187 ∨ i.val=189 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
