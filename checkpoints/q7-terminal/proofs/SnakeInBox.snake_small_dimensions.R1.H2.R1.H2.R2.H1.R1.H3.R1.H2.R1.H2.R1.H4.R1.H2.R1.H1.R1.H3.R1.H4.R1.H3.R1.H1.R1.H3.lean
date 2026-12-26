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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (leaf 2348851203))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (leaf 20341569134595))) (.fork (.fork (leaf 37933755179011) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (leaf 90718904295555)))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 7231862348606289805445) (leaf 39033266823171)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 40133315338245)))) (.fork (.fork (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404)) (.fork (leaf 79791760605869320014209030) (leaf 92919001325701))) (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))))) (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 7379382255801213173892)) (.fork (leaf 41232558546947) (leaf 41233498071043))) (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003)))) (.fork (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740957921293) (leaf 24740957888517))) (.fork (.fork (leaf 42334217805837) (leaf 112709673787525)) (.fork (leaf 6346382602072256233604) (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (.fork (leaf 1187857) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849055752)))) (.fork (.fork (.fork (leaf 88520417976457) (leaf 97317584773261)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 12645793161219) (.fork (leaf 14844816416771) (leaf 82814444134824463330082835)))))) (.fork (.fork (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 116008477155459) (leaf 85222285795459))) (.fork (.fork (leaf 116008611373187) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 7748434236364146507923)))) (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496403)) (.fork (leaf 29138736029715) (leaf 29139004465171))) (.fork (.fork (leaf 46731190509587) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661)))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (leaf 6641530511650192507012))) (.fork (.fork (leaf 7822122132367603810436) (leaf 7822230220957885309074)) (.fork (leaf 7822230220957683957892) (.fork (leaf 7822230220957885309060) (leaf 1237015)))))) (.fork (.fork (.fork (.fork (leaf 17044108140563) (leaf 47830836387863)) (.fork (leaf 30238650327059) (leaf 47832447049751))) (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301523) (leaf 100615582834835)))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 118209782161559) (leaf 100615985488019))) (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (.fork (leaf 1253401) (leaf 84628054252200188107210772)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 88520954929301)) (.fork (leaf 84122774184073) (leaf 101715094462613))) (.fork (.fork (leaf 119307280507029) (leaf 101715631349911)) (.fork (leaf 119307817394327) (leaf 119309428007063)))) (.fork (.fork (.fork (leaf 119309428007061) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (leaf 7969822186296669536392))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (.fork (leaf 17044376608787) (leaf 50029859676187)))))) (.fork (.fork (.fork (.fork (leaf 50029725442067) (leaf 85232590957989897410068490)) (.fork (leaf 102815008776339) (leaf 120409073901723))) (.fork (.fork (leaf 120409073868947) (leaf 8043492070650799079562)) (.fork (leaf 15944730714125) (leaf 51129237069845)))) (.fork (.fork (.fork (leaf 51129237020685) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))) (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 34636831121435)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52229017165851) (leaf 34636696870935)) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358))) (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615247) (leaf 122606352326811)))) (.fork (.fork (.fork (leaf 88521357582479) (leaf 122606352326807)) (.fork (leaf 122606218076311) (leaf 122606218076303))) (.fork (.fork (leaf 122606218043535) (leaf 122608365592727)) (.fork (leaf 7010483411371519295630) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843072142)))))) (.fork (.fork (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470681) (leaf 18144022470673))) (.fork (.fork (leaf 53328528793629) (leaf 53328528793617)) (.fork (leaf 18143888220177) (leaf 53328528777241)))) (.fork (.fork (.fork (leaf 53328528777233) (leaf 53328528744465)) (.fork (leaf 88521357598865) (leaf 123705863954585))) (.fork (.fork (leaf 123705863954577) (leaf 123705863905425)) (.fork (leaf 7084274890716363292816) (.fork (leaf 8265006124671624773776) (leaf 1335331)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 23641983311875) (leaf 87650737709102135901454371)) (.fork (leaf 91820295217283) (leaf 94019318472835))) (.fork (.fork (leaf 94019452690563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755)))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078338083)) (.fork (leaf 55528357404707) (leaf 55528894275619))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528894275589) (.fork (leaf 88255274414891845003001860) (leaf 99517145063587)))))) (.fork (.fork (.fork (.fork (leaf 125905424130211) (leaf 125906229436579)) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 125906229436549) (leaf 6641602578041397330052)))) (.fork (.fork (.fork (leaf 8412526040113556504708) (leaf 1368103)) (.fork (leaf 30239724199971) (leaf 56628003266595))) (.fork (.fork (leaf 56628540137507) (leaf 56628540203047)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 96218610196643) (leaf 100616656707747)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 127005338443943)) (.fork (leaf 127005875314855) (leaf 100617059360931))) (.fork (.fork (leaf 127005875298467) (leaf 127005875364007)) (.fork (leaf 8486285992611741450374) (leaf 97318121824421)))) (.fork (.fork (.fork (leaf 101716168335525) (leaf 92919941079177)) (.fork (leaf 128104447402149) (leaf 101716705222823))) (.fork (.fork (leaf 128105521160359) (leaf 128104447402121)) (.fork (leaf 101716705222821) (.fork (leaf 128104984289445) (leaf 128105521160357)))))) (.fork (.fork (.fork (.fork (leaf 128104447385737) (leaf 101716705222793)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))) (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)))) (.fork (.fork (.fork (leaf 1400875) (leaf 25841543503907)) (.fork (leaf 58827026571307) (leaf 58826892337187))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 102816082649251)) (.fork (leaf 129205167055019) (.fork (leaf 129205167022243) (leaf 8633859947400709554314)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))) (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 103915728511147) (leaf 103915460059301)))) (.fork (.fork (.fork (leaf 130304812884139) (leaf 1433647)) (.fork (leaf 26941189349415) (leaf 61026184060971))) (.fork (.fork (leaf 61026184060967) (leaf 61026049777679)) (.fork (leaf 97318524510375) (leaf 131403519221931))))) (.fork (.fork (.fork (.fork (leaf 131404458762415) (leaf 131403384971431)) (.fork (leaf 131403384971407) (leaf 8781505959783715651750))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 26941189365777) (leaf 62125695688749)))) (.fork (.fork (.fork (leaf 62125695688721) (leaf 62125695672337)) (.fork (leaf 97318524493969) (leaf 132503030849705))) (.fork (.fork (leaf 132503030849681) (leaf 132503030833321)) (.fork (leaf 132503030800529) (.fork (leaf 7084346957107568115856) (leaf 8855301943827497320592)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63225610018867) (leaf 63225878454323)) (.fork (leaf 63225475784739) (leaf 63225475784723))) (.fork (.fork (leaf 63225610002467) (leaf 63225610002451)) (.fork (leaf 133602945179827) (leaf 133603213615283)))) (.fork (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213631667) (leaf 133602945163427))) (.fork (.fork (leaf 133602945163411) (leaf 133603213598883)) (.fork (leaf 133603213598867) (.fork (leaf 1482805) (leaf 31339638579221)))))) (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 103916265447589) (leaf 103916265447573)))) (.fork (.fork (.fork (leaf 134702859493557) (leaf 103915996881045)) (.fork (leaf 134702859460757) (leaf 9002839869819446395028))) (.fork (.fork (leaf 1499191) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 101717107859607)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105015642742935) (leaf 135802505322663)) (.fork (leaf 135801968320663) (leaf 7010591510958326464662))) (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)))) (.fork (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 66524279136309) (leaf 66524279119897))) (.fork (.fork (leaf 94298575369917379513745432) (leaf 101717107974313)) (.fork (leaf 101717107974297) (.fork (leaf 136901614297269) (leaf 101717107875993)))))) (.fork (.fork (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 101716973658265) (leaf 136901614280873))) (.fork (.fork (leaf 136901614182553) (leaf 9150449853405299277976)) (.fork (leaf 1531963) (leaf 105016045559979)))) (.fork (.fork (.fork (leaf 105016045559963) (leaf 138001528627387)) (.fork (leaf 103916399583387) (leaf 9224227823600260169882))) (.fork (.fork (leaf 1548349) (leaf 33539064504349)) (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 68723570745373)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103916399665325) (leaf 139100906021045)) (.fork (leaf 139100906021037) (leaf 9298023808193998979228))) (.fork (.fork (leaf 1564735) (leaf 34638307647519)) (.fork (leaf 69823216672799) (leaf 69823216607263)))) (.fork (.fork (.fork (leaf 96111964126363120197550110) (leaf 105015911309487)) (.fork (leaf 105015911309471) (leaf 140200551866551))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (.fork (leaf 105015642808479) (leaf 140200551833775)))))) (.fork (.fork (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 1613893) (leaf 55531042054213))) (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 125908377182341)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 5839069255) (leaf 807167736395659413314345648134)) (.fork (leaf 14430052551) (leaf 15503794375)))) (.fork (.fork (.fork (leaf 13490512007) (leaf 15503909063)) (.fork (leaf 14430036103) (leaf 15503777927))) (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 48933166964805) (.fork (leaf 57729259987013) (leaf 40136939708425)))))) (.fork (.fork (.fork (.fork (leaf 57729796874311) (leaf 44535120453641)) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119311039013063) (leaf 128107132035271)))) (.fork (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 14698520779) (leaf 15772262603)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 44535388921925) (leaf 51132458688581)))) (.fork (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 8707854109071898083468)))))) (.fork (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 1712209))) (.fork (.fork (leaf 62128917192781) (leaf 53331750395921)) (.fork (leaf 62128917192777) (leaf 62128917192721)))) (.fork (.fork (.fork (leaf 101553901350691461298487368) (leaf 101553901283135817486237712)) (.fork (leaf 123709085556937) (leaf 132505178579145))) (.fork (.fork (leaf 132506252353741) (leaf 132505178579089)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132506252353681) (leaf 1728595)) (.fork (leaf 63227757764691) (leaf 63228026200147))) (.fork (.fork (leaf 63227623530515) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475)))) (.fork (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (leaf 8043744303020015894674))) (.fork (.fork (leaf 1744981) (leaf 48933972369477)) (.fork (leaf 51133264076869) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))))) (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (leaf 121510599237843))) (.fork (.fork (leaf 119311307530437) (leaf 121510330785989)) (.fork (leaf 121510330785941) (leaf 117112149942421)))) (.fork (.fork (.fork (leaf 121510599237781) (leaf 134704738771141)) (.fork (leaf 121510330671253) (leaf 9003002018649834406084))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 48934106488855)) (.fork (leaf 52232641372183) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (leaf 119311441649815)))) (.fork (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 135804653068487) (leaf 122609976533143))) (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 48934106603545)))))) (.fork (.fork (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 66526426882073) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417)))) (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 123709622493337)) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 8265118743802991411352)) (.fork (leaf 9150593986187843240088) (leaf 9150593986187708924056))) (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 104576584825608357357961242) (leaf 122610379350219))))) (.fork (.fork (.fork (.fork (leaf 121510733439179) (leaf 121510733373595)) (.fork (leaf 122610245066955) (leaf 122610245001371))) (.fork (.fork (leaf 120410684874907) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 53332555816989)))) (.fork (.fork (.fork (leaf 51133398294557) (leaf 68725987057749)) (.fork (leaf 53332555767837) (leaf 53332555702301))) (.fork (.fork (leaf 68725987057693) (leaf 51132995575837)) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 123709890978005)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (.fork (leaf 139103322218701) (leaf 139103053717709)) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811278492)))) (.fork (.fork (.fork (leaf 9298154428528259072156) (leaf 1826911)) (.fork (leaf 69825498701915) (leaf 53332690034719))) (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701855) (.fork (leaf 69825364451359) (leaf 69825364418591)))))) (.fork (.fork (.fork (.fork (leaf 105785658223678075989245982) (leaf 123710025195735)) (.fork (leaf 140202833862875) (leaf 123710025195679))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 140202699612375)))) (.fork (.fork (.fork (leaf 122610245099679) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))) (.fork (.fork (leaf 8265145767599913156766) (leaf 9371954918370892693662)) (.fork (leaf 9371950412022486253726) (.fork (leaf 1843297) (leaf 53332690051153)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025212113)) (.fork (leaf 123710025212065) (leaf 9445746397716005191888)))) (.fork (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072))) (.fork (.fork (leaf 1859683) (leaf 63228831637603)) (.fork (leaf 63229100073059) (.fork (leaf 63228697403427) (leaf 133606166798563)))))) (.fork (.fork (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435250403) (leaf 133606435217571))) (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 57731139264581) (leaf 59930430971973)))) (.fork (.fork (.fork (leaf 57731139018789) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612))) (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 128108474425541) (leaf 128108474425509)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 125909316706469) (leaf 134706081079461))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))) (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 61029942616135) (leaf 57731273252903))) (.fork (.fork (leaf 108203214782563847118798886) (leaf 128108608643271)) (.fork (leaf 131407277777095) (.fork (leaf 135805324288199) (leaf 128108608413863)))))) (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))) (.fork (.fork (leaf 1908841) (leaf 62129454243941)) (.fork (leaf 66527500755045) (leaf 66528037642343)))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66527500738633) (leaf 66528037642313))) (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 128108608659625) (.fork (leaf 136905372803303) (leaf 132506789404841)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904835915945) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 136904835899593))) (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 1925227) (leaf 59930564976683))) (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (.fork (leaf 130307900137643) (leaf 131407411962059)))))) (.fork (.fork (.fork (.fork (leaf 138004750229707) (leaf 131407411765419)) (.fork (leaf 129207851638955) (leaf 9224444023324234498218))) (.fork (.fork (leaf 1941613) (leaf 62129722712109)) (.fork (leaf 59930565189677) (leaf 68726792478765)))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (leaf 68727060930605))) (.fork (.fork (leaf 62129722466349) (leaf 68726792429613)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 132507057873125)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104396091627) (leaf 132507057873069)) (.fork (leaf 139104127639781) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (leaf 132507057627309)))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 9298240007368016167084)) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))) (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826572574827) (.fork (leaf 69826572574823) (leaf 69826572574767)))))) (.fork (.fork (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 110620845065368920025317422) (leaf 110621361578709332567638062))) (.fork (.fork (leaf 132507192090855) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 140203907735783)))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773485287) (leaf 140203773485231))) (.fork (.fork (leaf 140203773452463) (leaf 8855513644349823500462)) (.fork (leaf 9372026984762365821102) (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856913457)) (.fork (leaf 62129856716849) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104)) (.fork (leaf 132507192107185) (leaf 132507192074417)))) (.fork (.fork (.fork (leaf 132507057660081) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088))) (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (.fork (leaf 114) (leaf 242)))))) (.fork (.fork (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679251))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979)))) (.fork (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))) (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243)))) (.fork (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 68727597867123)))))) (.fork (.fork (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 68727329415269))) (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (leaf 64329148571701)))) (.fork (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (.fork (leaf 134706483732693) (leaf 134706483732661)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 134706483601589) (leaf 2023543)) (.fork (leaf 69827109511283) (leaf 66528440377447))) (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 69826975260775) (leaf 69826975260759)))) (.fork (.fork (.fork (leaf 69826975260727) (leaf 65428660084791)) (.fork (leaf 140204444672243) (leaf 136905775538407))) (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 140204310421687)))))) (.fork (.fork (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (leaf 66528305946681))) (.fork (.fork (leaf 70926621024345) (leaf 70926621024313)) (.fork (leaf 70926620893241) (leaf 66527500640313)))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775456441) (.fork (leaf 136905641238745) (leaf 9445854497302812360888)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672))) (.fork (.fork (leaf 69827377979507) (leaf 69827243696235)) (.fork (leaf 69827243696219) (leaf 140204713140467)))) (.fork (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 2072701)))))) (.fork (.fork (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 139104664395965) (leaf 139104127525053)))) (.fork (.fork (.fork (leaf 9445872513900345131228) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (leaf 70927023841401))) (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023808625) (leaf 70927023808609)))) (.fork (.fork (.fork (leaf 70927023743073) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889525345))) (.fork (.fork (leaf 70926621089889) (leaf 116061638510497148122693696)) (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139)))))) (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3424517) (leaf 3449251)))) (.fork (.fork (.fork (leaf 3482023) (leaf 3490053)) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3178761) (leaf 3211529)) (.fork (leaf 3326217) (.fork (leaf 3408145) (leaf 3440913)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457297) (leaf 3490065)) (.fork (leaf 3358995) (leaf 3490067))) (.fork (.fork (leaf 3211543) (leaf 3227927)) (.fork (leaf 3277079) (leaf 3326231)))) (.fork (.fork (.fork (leaf 3408153) (leaf 3490073)) (.fork (leaf 3522841) (leaf 3244315))) (.fork (.fork (leaf 3375389) (leaf 3391773)) (.fork (leaf 3440925) (.fork (leaf 3473693) (leaf 3490077)))))) (.fork (.fork (.fork (.fork (leaf 3522845) (leaf 3359007)) (.fork (leaf 3440927) (leaf 3522847))) (.fork (.fork (leaf 3359011) (leaf 3391779)) (.fork (leaf 3326245) (leaf 3211559)))) (.fork (.fork (.fork (leaf 3326247) (leaf 3326251)) (.fork (leaf 3375405) (leaf 3391789))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3506477) (.fork (leaf 3522861) (leaf 3375413)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (leaf 3506485))) (.fork (.fork (leaf 3522869) (leaf 3359031)) (.fork (leaf 3408183) (leaf 3326265)))) (.fork (.fork (.fork (leaf 3244351) (leaf 3350935)) (.fork (leaf 3547567) (leaf 3178821))) (.fork (.fork (leaf 3195205) (leaf 3227973)) (.fork (leaf 3342661) (.fork (leaf 3162439) (leaf 3211591)))))) (.fork (.fork (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3342663) (leaf 3162443))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3342667) (leaf 3178833)))) (.fork (.fork (.fork (leaf 3211601) (leaf 3244369)) (.fork (leaf 3391829) (leaf 3424597))) (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3424599) (.fork (leaf 3539287) (leaf 3178841)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3359067) (leaf 3490139)) (.fork (leaf 3539291) (leaf 3244383))) (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3440993) (leaf 3490145)))) (.fork (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3506533) (leaf 3539301)) (.fork (leaf 3408231) (.fork (leaf 3424615) (leaf 3457383)))))) (.fork (.fork (.fork (.fork (leaf 3441003) (leaf 3457387)) (.fork (leaf 3539307) (leaf 3162479))) (.fork (.fork (leaf 3244399) (leaf 3285391)) (.fork (leaf 3375473) (leaf 3408241)))) (.fork (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3359091))) (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (.fork (leaf 3473791) (leaf 3506559)))))) (.fork (.fork (.fork (.fork (leaf 3539327) (leaf 3178881)) (.fork (leaf 3244417) (leaf 3342721))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 12080701492) (leaf 12885426183)))) (.fork (.fork (.fork (leaf 12886007872) (leaf 14227767303)) (.fork (leaf 14228185172) (leaf 16107233392))) (.fork (.fork (leaf 11275427880) (leaf 12080734260)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 14228217940)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15033524320) (leaf 83572547584016)) (.fork (leaf 105562780467216) (leaf 136349106503696))) (.fork (.fork (leaf 105563317338136) (leaf 116558433779736)) (.fork (leaf 136349643374616) (leaf 105563719991326)))) (.fork (.fork (.fork (leaf 105564391079976) (leaf 13892911144)) (.fork (leaf 105564793733166) (leaf 105565196386356))) (.fork (.fork (leaf 116560312827956) (leaf 136351522422836)) (.fork (leaf 12885549120) (.fork (leaf 13893107776) (leaf 116561118134336)))))) (.fork (.fork (.fork (.fork (leaf 123158187999296) (leaf 125357211287616)) (.fork (leaf 131954281152576) (leaf 136352327729216))) (.fork (.fork (leaf 138551351017536) (leaf 139650862661696)) (.fork (leaf 14227767375) (leaf 123159530176596)))) (.fork (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 139652204838996) (leaf 136354475212896))) (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 139654083887216)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 8] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)),⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [5, 3, 15] (by decide)),(m.upC 7 1 [5, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 15] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 9, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [9, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 0 [13, 8, 44] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 12, 10] (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [12, 10, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 6] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [15, 10, 6] (by decide)),(m.upC 14 1 [15, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide)),⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [16, 22, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [16, 26, 50] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 27] (by decide)),⟨(m.upC 19 1 [17, 23, 51] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.upC 19 1 [23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.sepC 21 (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 29] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [23, 20, 18] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [23, 18, 54] (by decide)),(m.upC 22 0 [18, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),⟨(m.sepC 25 (by decide)),(m.upC 25 0 [24, 27, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [27, 29, 57] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.sepC 26 (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 26 1 [30, 18, 10] (by decide)),(m.upC 26 1 [30, 18, 58] (by decide))⟩,⟨(m.upC 26 1 [18, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 25, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩,⟨⟨(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),(m.upC 28 1 [29, 30, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [29, 30, 12] (by decide)),(m.upC 28 1 [29, 30, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 13] (by decide)),⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 30 0 [31, 28, 26, 22, 14] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 42] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 43] (by decide)),⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 43, 33] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 45] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [40, 45, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [43, 45, 9] (by decide)),(m.upC 41 1 [43, 33, 57] (by decide))⟩,⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 39] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩,⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [48, 51, 33] (by decide)),(m.upC 49 0 [51, 53, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 49 0 [51, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 51, 53] (by decide)),⟨(m.upC 49 1 [48, 51, 33] (by decide)),(m.upC 49 1 [48, 51, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 23] (by decide)),(m.upC 55 1 [54, 51, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [53, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.upC 59 0 [57, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 0 [63, 51, 43] (by decide)),(m.upC 59 0 [63, 51, 27] (by decide))⟩,⟨(m.upC 59 0 [63, 43, 27] (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [58, 51, 27] (by decide)),⟨(m.upC 59 1 [57, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [57, 45, 29] (by decide)),(m.upC 61 1 [53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 1 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.bitC 1 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 3 1 (by decide))⟩,⟨(m.bitC 3 5 (by decide)),⟨(m.bitC 7 1 (by decide)),(m.bitC 7 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 7 4 (by decide))⟩,⟨(m.bitC 8 0 (by decide)),(m.bitC 8 4 (by decide))⟩⟩,⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 10 2 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 12 2 (by decide))⟩⟩,⟨⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),⟨(m.bitC 13 3 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 2 (by decide)),(m.bitC 14 5 (by decide))⟩⟩,⟨⟨(m.bitC 16 0 (by decide)),(m.bitC 16 1 (by decide))⟩,⟨(m.bitC 17 5 (by decide)),(m.bitC 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 4 (by decide)),⟨(m.bitC 21 5 (by decide)),(m.bitC 25 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩,⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 26 1 (by decide)),(m.bitC 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 30 2 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩,⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 33 5 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 39 1 (by decide)),(m.bitC 39 2 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 42 2 (by decide)),⟨(m.bitC 42 5 (by decide)),(m.bitC 43 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 44 0 (by decide)),(m.bitC 44 4 (by decide))⟩,⟨(m.bitC 44 5 (by decide)),(m.bitC 46 2 (by decide))⟩⟩,⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩,⟨⟨(m.bitC 49 4 (by decide)),(m.bitC 49 5 (by decide))⟩,⟨(m.bitC 50 1 (by decide)),⟨(m.bitC 50 2 (by decide)),(m.bitC 50 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 52 2 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.bitC 52 5 (by decide)),(m.bitC 54 0 (by decide))⟩⟩,⟨⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 56 0 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 5 (by decide)),(m.bitC 63 0 (by decide))⟩,⟨(m.bitC 63 2 (by decide)),(m.bitC 63 5 (by decide))⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 0 31 0 (by decide)),⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 31 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩,⟨(m.pairC 31 0 38 0 (by decide)),⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩,⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,9395408897,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,28589718409229,46181904453646,81366276542479,151735020720144,151742536912913,362875617185810,433244361363475,327692318838804,362876690927637,433245435105302,362878838411287,433247582588952,433251877556249,50583172648988,59379265671197,332092513292318,340888606314527,464033908625440,340889143185441,464034445496354,393666775060515,464035519238180,94567933251621,367281180872742,376077273894951,376077810765864,499223113076777,499224186818602,23356280875,57720213549,62015180846,53959954479,62015639600,57718050865,62013018162,195732667797556,230917039886389,160547220000822,230919187501111,178140479787064,459649822396473,477242008440890,512426380529723,442056560644156,477244156055613,512428528144446,459649820430399,512430675628096,512426378563649,398961164933269543421546563,58794086468,63089053765,55033827398,63089512519,63086891080,34536232497912903700554,178141555494987,204529834561612,459650896138317,486040249208910,486039175204943,521223547293776,450852653797457,521227842523218,486039173369939,521223545458772,21745864790,25503961176,29798928474,32174977212080062009435,195736424386652,208930563919965,477245766996062,490440443531359,543217001664608,477245765029985,490439906529378,472846644777059,543218612277348,490439904563301,543216462696550,204533591281767,208931637792872,490441517404265,486042933760106,486042931925099,490440980271212,490440978436205,481642737930350,34536448719079703908463,244119770468464,230925091967089,512434434576498,525629111111795,543221297156212,512434432610421,525628574109814,543222907768951,525628572143736,239722258862201,244120305373306,525630184984699,521231599505532,525629647851645,552019000922238,525629646016639,516831405510784,31947657345,33021399170,31410196611,31409672324,31408623749,33021464710,31947067527,31946543240,31945494665,33020809354,33020285067,33019236492,26577834125,26576785550,22281818255,3664450022650534889795930886288,66311590033,67385331858,65774129299,65773605012,65772556437,67385397398,66311000215,66310475928,66309427353,67384742042,67384217755,67383169180,60941766813,60940718238,56645750943,302267762492004626020765856,274910391472289,266113224183970,266113223659683,266113222611108,274909317206181,274909316681894,274909315633319,257312835670184,257312834621609,257308539654314,556419732115627,547622564827308,547622564303021,547622563254446,556418657849519,556418657325232,538822176313521,538822175264946,538817880297651,279308438048948,266113761120437,266113760596150,266113759547575,279307900653752,279307900129465,279307899080890,261707123101883,560817778692284,547623101763773,547623101239486,547623100190911,560817241297088,560817240772801,560817239724226,543220758712515,543216463745220,279309511921861,279308974526662,279308974002375,560818852565192,556420268658889,556420268134602,556420267086027,560818315169996,560818314645709,560818313597134,552017925607631,552013630640336,3723878398533908715133967536338,295012731564574974149791956,3367337155829698736959615799509,1851340786573205404646491160354512563736790,311907879299243541086212312,23909610725211147210969,2416152795,6174249180,10469216477,36780085471,38390698209,40538181859,44833149157,3490025703,7248122089,11543089387,37853958381,38390829295,41612054769,45907022067,120960507810036,129756600832245,116561923903734,116561923379447,120959970414840,120959969890553,402469848453370,411265941475579,398071264547068,398071264022781,411266478346494,402469311058175,402469310533888,411265404080385,411265403556098,391704363136410020340699395,391706724319651455163306244,31289353326164871090437,33650536567599693697286,394124871286943072905269511,33945864629959086248200,191337842970889,200133935993098,186939257491723,472847183614220,481643276636429,468448598135054,481643813507343,472846644646160,481642737668369,226526510551314,235322603573523,222127925072148,508035851194645,516831944216854,503637265715479,516832481087768,516831405248793,101210296603,2476177510334501902959153615132,305892768649057683332469022,257527913381994995692802336,2079965361398734984301899256098,111947714851,110876397860,658865096222756303902982649870322852565286,20203726429766389912307142815322412,295012141304800008190693677,114094936366,25070127922850040749885475932115249,461828554846755158853521715,473913975381508598435877172,2476177510334555939557612818741,494455678061052546466844983,2535607095586705494856107430200,2297839181240535331792960917817,24339961177119318538449310005236027,2416735834053376898483818205500,295012731600610359648588094,2476152119350389026202514690367,2476152119350389026210031046976,2476177510334592010144664064321,113021456706,82956423491,116241895748,102822875461,696982703006230876627884922821027457634633,3060342537476944929574579081546,301056917940763964056211788,24989077512599129068293972283920717,2416744296976998214624686018895,2060145021258005580073207730512,85080409585215455019622469322819801431,291385511383846930658562393,36750364204313750999387,228513546299462681098326365,295010370147117758516138335,85080409585223917500413821525277938016,278084965896596592349352290,31288614639056880046436,3268312835528038054057002471782,291386101679666085457367400,102823137642,2416750342639168027681126224237,102286266734,113023684975,110874038640,297423793991242605182685554,308311653576219430940381556,28042366043830084112758,229723062631056051436032375,478750269027835068952154490,3723878398533872666537954611579,102285480317,3819501137640591743,3070237586602510439716137668992,112486027649,101211738498,295004909280271238586569094,301050571450086497807700359,308304126367774272855937416,2525627403204806843238224007561,113022505354,2535609513438380717716632736139,37783417958417406103949,3783299521305122794240196153742,470287788290532664729211282,105505984915,20771653705709708188292620749050262,470277161668759962972721559,67797605706495997883648211980384342427,309522645683378482124132764,302266286590364541470970270,2416744297419774144189433155999,309522645683402684265075104,27009186215327559356833,302266581756288517379789218,105505788323,3723877189608053071708579172773,461828407236833154376339880,309522645521242297663721903,10304702164991478401066422056653232,111948763569,301056475002715806500065716,309522645683343297752043957,309522645611327497235796407,309522645665370692764242360,10304702166201142054406405964435900,37783526058004213338559,111412810176,102286004673,111950074306,102284038595,25151356591633120091278263918105029,2535592586410618522293267632582,309522645737421677652578761,2535602259293131203978389131722,284130628156466261864092107,3525797111177821447951515521484,37634727005355653272013,9817300338970708342938067867996624,295012731672674566863458769,3723878399419406515654096589266,308303240906033340366393812,101211345366,309522645665377284733538775,302259054529800367040696794,2535609513438380752900200042972,34536232493505190302174,297430878405763610013012447,3050428136091370625695795515872,309522645665335495506235876,2535609513438380695726400180709,2535609513438380695724521132518,2436495720376259463441191571943,36749283289814641971691,309522645611292299977789933,37634654943360616010224,2535609513438380711117683921393,309522645683349892941976050,309521760131528172617110004,295011697718145550341771765,302266581756288516842918390,309522645611314291016176119,691534197451538212190534726467527252087291,555392668548685884668290331002590109766141,3525793483219698919142050632190,101212262911]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 74316287353009685616010665109182997075130832903021069989393578076356807354551797322944701691277790739388083895733609586218658005423755403601612709124096952309414276348700224565328651186622940423334562529211146286467830904312722720040714727540327181608518487371566125966366875361085640220721041518391707784096718542872151247537118689649347060262739884845012460309649394554923878656865677549126271241269675094386535482914136704394820750716680633354040599342915190017023074801090717332546678361041372992582813412697195498166726173430271991029539302938794712340598170187853179592159485462756987836887405614108941931437541777200905696122057398751966076577720040632235803678044601284349161832854065434646491923543179969967451011382194335789870508818987467687410186774440452058910458137902791332047892615379818997831751427626936749294979643553891202675369587382020062040662326635535990862484760931604489108800711697692206258230703289458370680488243505230863687260807939490820498849802464398568766413233438561260999205997357703982349937468262633787742145418684443307105294264282862241925174537035346417334583223384757381756468639236839828723980784570841744947840686873311773179802093197768604926635879929001011510431532503725880939740833993422712871869029552814899095348121792730826518422104603983814633567219329462248774524796854652468852533780660740390976352993010570868789483106009043124901627273603502562431174468188166395343917514436031418691104549250379549546610201734119563925108509770656360483578940314765338803850350034393356486676533162515773418351688527077357743017310244471137040911353267104582532183692770933829193588013040405970007997990511864924365583253400492336929191359590521183832488891354407926258339039048179836884041373498431263455700026708294092799303723919281768412279399328982214352321718757454944302391792547578870985869234688497647377806912265999031212677416466895693209883897059655736935314342737258961161809897775395990457310397739584418814450684986283132531285760506839810959305441816704473826609520527373392423203019155844337883253431154473640119673952132057898610815306043391674030523725287916851044475404421174895332359203505781726870701101284321398670935914603134317000001290302915973102966002811031509814027655990621304677180895094232090677709825390699221287248971912107806989898472768532997968454801343962832167589301036925252741357338096947723045131238098121069557868800064307194036365711506647266224606479373692803221539179286372894287938476105845233985547865395584771719460197790090632555628035570332898063121898243658487371137153068746117853350896377600131272911156194701837562500094638780109533006346355463830343395166311484802800722734465246817788796910019423056395927153328585232335522175669034646022152963129516186409242600352077220332902297851586560927971023389570908704592923900727046737068516845329614466992840627112405617512994038232452634803710841419959100110369031365385312853598152716941306996516300820958413786807080312741607013396591160268338531970223368381581267103016700902224563293739465629919504531392801481925023945133851343971617846034252199494106730087522779098088227740093652214707614799105747991799233905474952623265643248788256759189174972629128188817154835113964077324478794075904613542239997074005254466817792741509489353150644625973871283884214142912670931465846064015041270697748233050077393903930854169087088347783412116343238884458215175799704490383420159243364191367479013845470450685690645701796724248587080686617745013337198136798873269345697291468653226541373762431614221699525055754326285910957074304225903878767696461041750759045890007274017224696188711386053527340493373720389389682642825308655923618529653794783034556337511581122220001274459517168352010414997685535063498412685378434263249903495573962829668079443089140063873008381118513597885789688835969027690855448657817527544281659112036597459518254522941316331463707629326179006194678747737722751902393743412903715553781475094791852925410809254416171461372124702900033509654480979036083037434378262610889921094701514347074473861432587208376930853202005304222145767856029647736116260826354771110910166059684001993060730149516766696783334312227766259596911138734634125980908601045026184044919963425996812022864112601429352326052492942433889452043033740816003058651997544237235651512754664598308310747878050981578486593795471916420188532003720945425014199139060741805441026)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [5397422868257550026249611619783533401472406020,29856974740725743986936139547644421,696982703330798953933988280747377105998346,99062551053,301058836456188620449813007,24989077542822864908519858592584208,70456386216624323759461067773664432660,23041728506159402222755218484400661,111946928662,372358007887384040822149656,2535602259293131199580342620697,115170382362,2773248033166826051060619678235,297423351269384840449135134,3050356800613450082208637424163,30992789678531565930422283925426724,30992789678531565876414272769593894,116242420263,3773371812585659403319759999529,479948568225676996370371119,297423793991242607867564596,479958604479581744309408310,70457359891139638563532955323616924218,115168023099,116242682428,2832560357779561272978568680000,1938453072505124126963317885607733932200513,3783299521304960605267365433926,114097164871,115168154185,4129908222390964493305439720012,1257898213499594034883698889295,3723877189608053071699988222544,27585315141253940271372237661835858,3723878398533908688737902826071,3763492480676610742045980365401,3060299007143878265344639767131,3783299521305122741453168022112,102283252321,3773352469772257303686535320162,2436495720376259463445486867043,115169989220,4248750463800889492696113746533,5174208487369903609687018976162391751464751722,301050571432061101766021740,3763492480381408725488492253806,111947453039,36749337333016075899506,257527470516024240295744115,2476177510334501825987165655668,114094019189,110873252470,28558900526089675536221329599468151,241814238730091270764696184,109799772793,2268127411667032521142139196027,461828554846790343225610876,2416716485041508486718147039869,249922448552422044946299815446302036609,1822468994867658184605565194882,29856974723799011120428926998319748,372366714822651027402134149,116241764998,36749283289818937463433,23041728506159402222755220095013514,163514598081719703039442622885966910093,305893801864919384413311631,2505873560773080511061952565906,34831632655246777520788,1328621887211119427156409920999575716369048,111949288089,3733767407458171298338078069406,285340734711801393967174304,189424401348636873194902144500269453990,691534197289090745499707799550777822417580,3733733552221550857218802979502,658865096222756303902391921652823510094511,32470161148251430589106,454574999821002989960434356,29856974723800339718409370964759221,37192743583977506771639,3783299521304906568672933286584,696981374102783361978372380764608531010234,116241961659,114096771781,28337117550869238256328,302267467254038449236808394,295011108088938300936131275,29856974733472189105270564448539340,85080409535713575534448343484636205773,20284846164662158320711406885868240,15578703124155107335238112896848597,1383075706306169614376799877192346519999193,32321614270791040504539,232139437269527187454071517,2436488466673677744489534001886,34240472037204135482080,3793203037191682791817545257699,3773395996563116707419159270116,3763492480676610709047746138853,301058836672403184003355366,32026394321216353145576,470287197922664710911759082,459410703171527897864082156,295012731564574974148907760,10304702164986902995967419068748530,680637185043761743939122031412482794525427,33060384698677232177909,3773395998924588214418801169144,295010370093067964573192953,374785156793719442012574459,2466254643221995685269370573564,28558900523671824005096054224491261,2515763782460643948986347033343,2515764992124333326563903804160,2515784337298990690040006316801,2515784337298918632445968388866,2515783127635229254868411618051,2377133843235266664079709704964,301058983453634264909746949,278084522940520851268702982,2218658173032152683010557219591,2387030109256474025168583267080,2466258271770738362762127217417,2515764992124405432545580159754,2278072040624667082946726859531,170161387157173929478240947597052220172,2387030107042468368978693591823,2466254643222374073399976661777,30108185147923100734226,32173968282603196322579,33945143970446965805844,34535439789602838221589,31583672463447323906838,25385530408289024742167,30108185147923906335512,36750039967126250623769,319167042423477280056840986,406215605132538870822867739,340930363831959589640278812,360275538129070279925764893,442483380261475680100225822,442485446314837330269508383,336094070185619924984599328,336094070185633119124132641,319167042423477278177628962,319167042423459685991584547,355439244338615427194229540,423142632894712303955415845,20203726411630141056451534640911143,285340291935918021595534120,272040779628476411782599465,253902021312832249476518698,406215605402765844656952107,454574999821002981101966124,308303240906033340366492461,279289906697023172663087918,297423793973223807016080176,1257898213499540007081870234417,1198400920284492276967687263026,1257898213499503969488221246259,3723878398533908715125376586548,3763492480381408787059264885557,2476177509596668168808595821367,84415795567524424396280674722102874936,67796956609947007405797159546214552377,454574852247050402700890939,10385831787687244639828752843969346,493256788495342665231176515,493257378863210619048629060,4278463442890525758129441542981,4278468278593876283036271448902,4120007120223468589941995541319,4159626037183951283645597422408,4278468280955347790035913347913,4090253029095270880087980479307,4090272371908672979719595070285,4090301392622498481251604566863,4090301396164705704361229620049,4209138803052015969734732485459,4209143638755366494641562391381,115167761238,4248692427096181505826641580888,4248709354123799555275068379994,4248757717651027156438692467548,4129886453165805148516367045470,113023030111,4169464264581917168233097630561,4169524719433412293938318611299,4169524721794883800937960510309,104433423206,475112864947218479671546728,475123491568991181428036458,106578023275,106579530604,484794307758040261008233326,109799248751,109798790000,109799707505,109799904114,109800362867,282920816586847326348252020,282920816586847324200768373,282920816586847320442671990,282920816586847328495735671,282920816586847322590155640,282920816586847323127026553,282920816586847330643219322,34536232493511633539965,30255578934535570723710,34682797512225863111551,28337333750042583896962,28337045488880106607493,28337333719256258319240,309522645737428285192541066,37783417951811477476236,32470161148247404024718,20284796639806441709977091107197842,2505885652097600298778958631827,2416677798529620899475105158037,18661797771563159662425473600721814,166173459780896683451945461498086232984,305893801810869576514278297,291385954105665107338072986,2476177510334501916163226276766,3070237586602510439716138193823,285340734711818994744169376,2099778444294981667034041947042,308303093296032159240262566,3819512132756706216,2416739461273719756116578145197,34240472021809630516144,2317670402747001198388252251057,20447046011897116604632826269275059,308312981777792936201655220,1225164080801683048971092456887859493737398,2387034944959824541282809680824,37192960029468036305850,302267467019820483630142396,302267467019816075650634686,3723878398533872701730917553087,2416739461273719753907621893058,27156778182317086839748,295012141268764605508916165,2436525944407211570107343934406,34978161647371867460551,2416739461273719729718365950920,11151717557364347468139342801340338598374806474,2436488466673677744489534297035,2466254644403037751711425893325,282914765478284221047968718,411048357058066173695497168,166173297343346817027320409715485774801,297428516934256593191146451,225978171401102459143189713112776971220,373576969906822835255120853,309522645611320888086336470,277153854956322717085961296525457658843,279811905220486822755186768686405522397,304684285551311819914482654,3763492480676610673863373525983,309522645467100146088776672,2238416850724273468736130880481,277153449228916991009379161167478526947,85080896402689043596913945956034843622,2387020430027524740010880537575,10304702164988673919436088834692073,2416745504574418062178744144874,2416730997464582686614689027051,3842681951956134581177951196140,5709682307679990462751960078178052320597382126,24989077562165678022353925388538863,2436545287220307378776486646768,279289906678997778227237875,2218658173474874540779586458612,392916535835196397548016629,28337567983399742739447,1901697160333869913147228951549,163513705180270131314024230653755331582,23041728506159402222755218484007935]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 24188335681001607519224025345646015978969474286393030291376641951775999866190864474291558806372265135595083568368251920483878102444582399900473867327439754296398296806993728550593701186988258861708346380268018758485056387472983081745031717129800659402754309550776014784367145952944340212635733138707211123040402447954854535098783297077321220563752327849305825682969885744576210880083595376128828373061072043267933829841165206642566491710466431018226104932305244270636621438303164631704260735371188696941176995135559503705596107640278939820001229435091451842260463051715611203190133074221396664795267559515504884060786957122213110426216991399988267658406278192173421876161656342979251067975668053085908741791723003259547402494460977888784799118467788834567941360130004365786721104866270327169688354779098634475175920429243314661688890130856477595244931488662039176607936349941089970710683007467528097851792427159460664471068446252803290205717400480197926197810341062563740628602666973337459177806736859389339355099111387489991905395122645870282855906407240211131440380449084780236702147125785626625508039158286355722179993225700484264695483274536347902960446481805091253736258735108328975113384884747886727183283178611023595590928588609388426431410098459290721378541506999526416967270520482543013567215289930139109278274232825943662167031118605069507714357225740801486933057147172437506176799364364651328582627631813677073261492348922769112063342796999712963247483329399485731367887474569767231478971593491099579273702737309064010052070159145298690851489112640274299919152710727905321436021766942993887630603792511478064514656200140543226675926942364651440792601411829573191723795488258790152533469353748490301394141129865052971965303693762712655145933901862732932228187065546227157397216573733813591472400495347074510580793508410471877860113278390860924369315521596856200564324162587856688209172229220631697847341156658690629452770225447931558850576806051089254856114851499057532688309726239405719586565296896180135544491681140024963359828612849152448453789888150338036369814176877296377315305274465198427098381898401145476351174745050192128408212019607358170882739463280290149682871323084612374195109637419800701437785736947471233859143948643572946602160102447081722443832070391125065993166001442697311010873632607103613049057619338885854131824678290853071106952371744872186460806909398530963327804076710122785869335488727406214756449258529314437908064061072766627483054439088660906236389217274681290118534063006316311858777862919964371745987882992935738793304011984265418797029269763809143071687169063415813610917668799697303457592531121959426481064592197664567569129839515052053219337256985747666178427791724961146254282405726349012505853165568094948510788363240711963330821664992929538586912820786697384882808804985749310178532526528882002305433383488475575841439766484109405184247047711991113041353314959466766824847436068875795619693098238722725933817753837114803218016843565797563974266825085801770838736797415069020028017154086699979830444340334766038948678295681864726553647247811554992845515841104533892464881900720993093003397093308838329860633167875390980041480966014851854539231225929379631225044386322064112808331628832573513714179779809262904893428517621405547924446073081680043542236248099082192397778785371043319297796720697845598436859882290985266466237263878146874927449392012904555135224756777914497074643048483690981204597419596974912872353580331186430780900432829389082245707373727298447648469147010513309622789884467006505887220341460565946693611139729687516263945655898541406158647778735804186370756695726496234329969652023349146294714376042716440395175537241156773473207370784201418611627749805224024271290842867528772859856417368414244199181579032079850442111758990498418206320907789641686227956186141041324086782103410521424045732419469133156488008368886669096653499141810637163184129919151454407215970569114583198536396918399301099226398813946154776598124305723273623348873896061933246349709)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [17769470778161000238398614088029185,3921925832277013384419533460483,32173968282603196486660,80427868072397680304756257846635303944,5174273840196140618334971227265175119138001929,82955899914,61149356139072222536005628373580256268,277153449228916991009307096971806905360,34535493832798366831633,10304672454427731070294098092790806,80426732138609165279380033112810230813,658865095573719212305854200108931993080865,305890702469599640033039394,3060328028448395935792596390948,37783526057994817868840,2292346735076584550212145894468149568476202,2535591377779136125314677609515,2268127411667122595333709861934,22717170333585195676965467746669615,2307797108824925572868450817084,4107742508908418109,2436553755900015493231129433150,2297837972314715717163786212416,85080896432399607344587011642351162434,2218658173031756291474678879301,2228535091960079097015898346568,158193710270861040181265948287959045195,2238416850724183394544560215116,28337495925805704811598,1339506268788147101443603272236979265868880,291386101679666081696846931,2297896001934901052658784932948,256320609110236663533704277,295012731672674566862410838,2535592584787124932802786137175,32911838036754411623512,2436538037945628872629344212057,2416724951802412882353000191066,3367337155829644656380692010075,295010370201160965587342428,85080409585200949090504828480282989669,265995560126495510560412774,1388516896887678726222996641882120607732842,276876482852898336196400235,164178806342241250217923298087833441389,15578742729772703643040896451089521,1350403944430539332438731522341208832808052,298634195694498312483771512,2436495720228595419067758449785,1361274370087642351887255617601463289648257,1344952781555640321785227748073507641103492,1339506269842911637459223167849955852293253,297428959638095568348845192,309522645611320887280112777,2535592586705766480249178592395,295010370201167567220511884,34978918342278345528462,19797899952564673418709661704131728,276876482834883922386097299,1361289658887129440048280389664088835232919,31879811277092125316249,10142403264407387126731452154549402,85080734004727865674330674356862456987,1285060426603059688532029074533869735122076,33208084954392925541534,166173459780896682270957469025534219423,37192905966481298560161,10385811996363685016678019982038179,58490900147502390790198005455315539108,34535439789602837730469,2416720116099134423836301366438,285340734711810198651147431,259947093583189105867265193,2436561009897618968197820126379,309518217906306064357266605,30992789678531565876414268742538414,29856974740725743986936139279144111,502932032605588156948681905,304684728399065841694839987,10348711026563363692348696702363771761456059574,29856964820279730287453196325000376,2535573241236033231802486789305,309522350427382521721099450,1361292982525234388692270779564035243087037,34536448719079704204478,229723062631075845329589439,36602375944750834128068,2297877871589705892966401479877,4143813095423579334,461828407020607583086941383,273244834714925284021343432,3050424501049698372593137063114,31289353326164872172747,2218658173032098639815028774092,4050661917871631396599383659726,3050424501049698372587767829711,3423140386208715989,309521759915285021760066775,305892768649057679571948761,305892768721132865795921115,3763488853161210035830299432157,257529537037775644066321631,85080571794990405781694210867874370788,10304672454430092956116870290117861,2278081712621519810338830161126,2466267943767591090154230519016,455773889440793453876876521,31288920883831541241067,4129890079943263992403891164396,2535609513438380730910772794605,658865096222845462188230499495441822291182,696982703330798934589699265315005591983343,2535592586410672580881959851249,303470489268775985860318451,24339485792427016597706669793252597,295012141268764580006499574,2227012519653604516969650643044061765899511,34535439789602838320376,80808416505,2822654423304230979103673423098,309521760167585557207356667,85080734054267234995057582657896977660,85080409446566169586263853060223276287,24989127097901136677734560738088192,301058836456188616423281921,37634781048553328579842,631635859755516942799583184777927449515269,24339961197672090435516342991754502,170161873994446090742926733858180764938,36749337333015270102283,309522350427382521722148108,1901671769201714720458137408782,308303093296051953671116047,2416735833167915194939288622354,20528215254729396253992505972135187,2535609513438380717724418381076,297423351251352848142472469,28272869506508217428979976880314516224665637908090304637876703962001839388,309521760131583148199023904,3050406367162404153156858975521,3050387024349290319090063021346,2535609513438380717715827430691,20771713134087214659384079620969767,3050387024349290319090063152425,11151712112846314364934975364545932863846323500,37635789863667294770480,36306507388855183971634,1393962083753946968701547770598058430043445,2476167837747515523384649159990,23041778062448813709110373809427767,2416724952687964710671736804664,23041728506159402168703226862933306,166173459731331928607828339608989144381,20771693325836921989582109919155519,2436557382677474330519436203328,1938474340153056681988588876679491552417090,1546370692859918862853756888927043240727875,2535592584787088910602568504647,297423794045288006176937288,2476149696628070683185024570698,302264220284781517201020236,2535609513438380704521687897421,238184952586128548187149646,2228552017806835285576793920848,2099763938661282206735015777618,305893211515041631793321300,170161387157165462127401047161573479769,20771693325834560806340675096548700,2535607094700991528149591102813,2476144861367676229619079419230,31288416254140858668383,307102579966384845933778274,51428246235525059204285660044616963356759042920896166265525662,2466258269556732706572237542816,2436525943521749829172438275489,302267762492004611255801250,493671858133208324219337674613453370904007656660679965088390714791,2228552016921805903403476587945,256318840042486368486102442,170161387176995477069626962895728022958,295010370201167567222085039,74445774203715786664649797383481398705,257528356446190115056555442,3723878398533872664338930374068,34805427028982903952681496392340917,658863766021046400477284489219673850254775,67797524626382444011397843746247808441,3367337155682124784364033807803,21418937649326357709934685665236412,2505882025615091126907235734974,17931749874120247487606912100472260,20771574459410206982190074934859213,2436545286334863663240038782414,34978125583382422361551,27585225986602111447124855753577937,1328614575402279006254626475759527662720466,162184964348604985494857252019271505363,281709381649664939238495701,33507511276721658901699567054591446,2525695103493445145635467236823,33832128924828120125821589575046616,33060384707474399073754,2535609513438380711118757664219,1355847134777367443422545915224913008924124,19797899940475415060339222150616545,2377133843234582070754981975523,299841940201654579430594021,243021246520722781740602855,4090301392622498481252409873896,34481304688683962324103680413308393,3208861485036234814373688153581,10385831803404314033131170755810810,137396319570205280004133041961406701464441058006524,46935029830694454655330239780489317979018932493569177521208279282506470911]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 323074297793414279509389701858127196954485050854652933953763702461487583591889138107950833237525522683952790145451040799205709375055340840431915395164720093668467409906286906063647214364420240782564110922897173638333460851936477779540652572516430243420889163707735179157724129684747400389468714676057278038007455437308545637439873993208751455688536677324364137930420666746419788976254751976077832773242341570349429488288399565811953927598433926749586838293064137725798428550727882548464310752669258837990343658407319045989185977290437544511267218887213026324507872698127801057407536731525311315795673349242973250567075101964362820351090135779200932793727223974358725312227139587374685919304857931045297968198437856994342858793234718198569368008984829088830334774717076809896193932997464056662252342426765608739950798350282948353618580171887087825247694802667007950686945055737102020555653793269430071312790033940369635292956534697208056729819989858775465648847589770843643419570074181929278809790375041141970133978321120861301232369004373511563409658550039959323366103536191794089067955923088447374246186741494433508842980911382441414807540810740194545646109344736103504807597949226206420027470076937162578359725369619982359599762149886663492498975922358073387421319600546377076423945736954921160436252748344759559352781905388739861674805476534963441941112910127468589786916641216405796251697560546170976296913336301091536028326474488077498430575232171038993991276405844727720041274343156337346314860953183493354957428477546213091669278762817144928274106803272526641317748439381614705918836241834133615153411661801374487136260909847780166082602864551587456979906977542796204003363227779818934706378273490239357550771900002737726636850857297457674192173687340212479502414825723716560007658906783455766143214413444563870149592673235824947212376836145763226243035494453926180710512738863426557988772102751906852784319014177409750762631982370527349852604159246122706781222227041917723108152007098687742776538745763408603428340880139264489510009306184245354201790118849195084347709823642202866664607567656122582287622789812963257266306438876113882985743323877170094787124567766083811328570147277300331352850640695916112190979052934665330480319782199720900484407743214376676500030010346417746568011002353693524963131348253500445665283417964168656172041808164599731929569997806592916357930027930855702141295525558752316682967106400356636914162871155353783159915812442889908146525512261917103012647628866280496052258998806320444708472900631537879604184656555963349088400565058949380949204989675325105268753528420389606454496836199133385216688881159105253452221359944917594062592052802837947342879911718363262133803358751305526446607154884481169504081456774106761419966860166316553716266376031789277480000850092312927435811093393561835689662184024458976791619419189990611408600717833012381401658974863627473100699539227117991295434805020324880751347003043280467939633025238605357583119067695057166764991380646594797247445769188401877242898265602344349478372492260197582963841374391493123509066056897655852734069155725646138540008137586055116234894106314234948900124439564980398100044376189084601877685748969615299304491630003627078880902030165420113671875205176456587479720398544774249265784121571649082389647506302487561507149628180444163976922299455928532189519859209812078213513938084907609671779385832898189426575098229905501887910514932769226180704407210623898963381132384384644189352111985669903261845891485894529451092928235374028703597221018904388084919859179899121947277153469198438909492069195393717396661644193297962047248105504667735336620478969047774069996898283943155181316755233443490)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [23123185018779166221138430469641844,279812878904870586479869875017007011453,3723878398533818590357076350596,6277856101159507720084947956345044430286161476477644609165,273244834714931881091110542,20284826335851861729320266833139343,37634654943364911502992,307095494705136548119058065,3050430544645670673623737472659,32616690140372225660565,5709682301696517132684382637595283649372755611,37192960029470452225693,32174977212080062174878,30698553024673011177120,3050406367162404153155515979425,290177470341320526220236655,1388511583789115419097755909067700927731574,309522350157142350796527500,11062509097488693951017125307846814380531062671,766340949726839568651203077571113591512539978783430605,33945143977044304173006,1393966071680808190353320825641015392344035,93547479525074174748111500351098061486963378100223]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2614790318571346699862364027881030688996574283570695156580168753102883885182855687073915408735342003853316318677460615972957257399613786330841086366352126727809076169372748692145807907721818692112836240765038811400844834718766680612595182866326294500444685089588894997902585161162194351390645170317467765989239593997985612064838190740498354311716794748482638528458130937238061022406054425805589839785358091052905390428946824424213985628356663991556140408167189935586162962199639320203585542863300226749114470233428039505197094075949725545576633783398976693626841931730818147159340126743569939977862675597704581994888541036931084762207909668637012027868227028152072716504122212253179931375771927147438992940243555208869479189173064178051321747528003297617028837153381036085671835631151094156920795662344093512384135728889233889084055044415486108566075761995998781663792291341264202304404515056100346680494610207365630624747678954549699563902632059383677097464665146696005548907281480319312697870890377633302547761419100722040358336996981894815986128964069301998880336911607192253902187911610017229104779345308926229684694688118658395407985006286101843318693548837105007120321618596702640085093798327274810938075971824115152872992178445643002632320508743523492719118319409018909750173267414687696768544413153758650582877968930006811452501703085760341440127743876087882109988371567175648481205170142925800781548225288250137947292251135964870209810424193345807795448803571547383390134368627234510105683940075891749039948419018095257893320554488197434212914459331567325411254434548825332081175340475594830795244250489611673958805498030428294723212766495624320517524264100090385992614827707562570608152121271820336897398192355903065046392488186480914446229641191363654248653555829940397039034047796924405330200626919410831110637147621514130141239921221463794901345607962543805903318052108026515135503169139492917859385842509137022435510520681000741240847015295468403947941390647552662136969596993625203629646729893990435472001536543044617925144775209773857459997617506803838111188974920354234910454438505461393135450121228608100185492359624552349774979361541649102600014626974524468046426456994444022589873954187606897197195642220849671541463784155986404945551723594398781855086261561565354932632676840809163127092025615289668465092443348672126045553629429638027678376758088031408641241209657782789544580323340332139932893874400393983457161950730960593660619702620439709836168071461125024191649535804636766504255389482241928760149458635715626395760123520685457820050240236478501392736448869027882807713715440220998259210272546415122050295148886132090131861987440613779802425924343705874131954585654170555081484852065692049413675286025487355108749152614129169519149301207505648802126227271749218109201350462166762050749316082399949637695783864752313460584510461066627192)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [11419370059213156097181579632702400077412440064,170161873895341973220460052578425640978,304685908918776304995670089,2505875977444038076224491624644,4017553956854798538,93547479214702095782617563180066694341623353874767,307104351286161486278302034,2307798318193863412611398244692,680645826161727554313344410589044968659285,232140766624200333775739222,4594082886394812759,3927605124642085208,29518339688731844581723,35421856179289668884828,37783417958408547637597,2525689065948707464516047214943,2387032527107716926675613653346,19960278086147424687383575307229542,295004614078322860752017767,20041358196074371364461795717683560,297430878387744801109088617,276871021877967608932833642,291385954105702490733386093,2535609513881102575493447620974,272040041236183747312163183,309522645611327484350404976,309522645611279105838258545,308312390563164690628417906,259946208121428378947197301,279289021235282238562310518,291384329711228145885452665,264782796915679820830972282,2971186666095715317053902723451,164178806342241250217761168495342524796,2169124850849731419436969728381,2268179400643084937144448981374,1238086335987229865071686883711,170161387157184804940586969613832558976,2535609513437822187798076266881,3050430545678742395942117087618,132938378350957311183242123299696679301,2268167311384726566704895465862,10304702164991478743359784409110920,10385792185693475230774514389129610,33832128924828120053757393903425931,1263270388984785606976159265425265105312140,20284846158609854566378692655389069,10385792168770284373316627180755343,10385792185695245956060604315507089,34156845569442210263649387090319762,19960169089388443691848181800868243,80427868161551126159978609706995718548,84415795567515960144007297550290393493,80427868112026271033429461185101339030,169496691514600756586147933799960254871,236630168396478300087043061359214991768,305890702577699229794441626,658865096222756300276205136945853451868572,279812960034517467256709745548062235042,23041728506159402204740819974920611,1198451699891823006217954695590,276871612173769171545463207,276871612173775768615229864,2060175245436675725923904264617,2505877188731221047675273091499,2139417916241367092773257386413,2228535088418015971499210840495,2505892904176598281485359749553,2535607094701207700931704887731,309521759915375181981063604,2268180609716298340578940164533,309521759915322405422930358,430393531643407235837729208,19797890041790804217986280237177275,2476177510334213606610425715133,34536502762275232356798,290170534041230236980910529,232136190786685404796590531,372367009952535204732901829,1938418523693103515270380496212275793893835,1065605694123323202886403400936096342299163153603369423,1328615239042711351141929650579851876243922,281711742977052348728220115,144236816255699510408233278015553935829,308311653576219420471171543,3783299521305050719057461844441,37340209683300512242139,2535609513438380704520614156764,285340734711847580704872925,61151628056158386069895997406646704606,309522645611292308568742367,276871169560024181851691488,2535592586705766480247299545570,150218342226820857967099706199779580387,309522645737445878182713829,165508034357877941549763662685065452006,3367308141019678070733075487209,142243623378374542994087395796564580844,631635859755516942799583328910709858900461,37634727007558166059502,696978715322273227605948756215245447371247,299841940706251253621758449,3819448340680710643,307095495515865831752833526,163512407106055497606972960848680131063,308312981777786339131890168,2307781386147956292213910673914,19554580372846190014905901355571708,291385954105731089848113663]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 7346944004333776392468589957874163587052947025938175737173083909501619988412271068588349660634165339094221154953637136749315219719365120755686676987741018285561536684853659169562967999105513469218526656154040423479385268308535245030712149415496373008320176544436035554285401146511026328055598373324783686478122401138421589006259884151577539732400213766432605315888840942174038608795450225447978890719417400526034879019192535384488845806561578979457853354077826474348587807781779366230067326880350749515829037656515048597783780904323178915100833808473868176134374189930168110095147198505935365319423192074650729561299902386301429696924869874606674561257782740400480999256550541832096859709956754325689561613287455561089691936239646272876681932148309984182371572800449353930684084726177409247865530701798752517647210517799430668303004912243338718236600304041606381362495602135446645272982233315977108409457771039597917487992966985974312935711448673044879425048836169910209932821488429067819106778521585732940387873590126192470040880260090835476508847379665341808377861224285694955148405911583420250095452353191120945567008145599758273124844347141091130235321386414351293091928444271566487044644642928147676946885656607368853430916925600816907493950605382948460069621284812193968862851641002706306128642483937536804012494293542376374808343432978170992354281342744650728562353428003095892871167424323570368470979967118495954334289768449340181494175058485762598955283921187072648410727355153059965317881831471760158255309245641276908852950720267528290414333440920387509497225136005114318236855137677070166627570112244995273308328739086646826589467499925993466808431128176006221646601904263903476106041698279593921111055271476072832948385350373494960689947797773931969177469793731698244014419897028899113803172252443067212106795351104243594034756915387848273244044622841536972746718927297710121587527979433865576995040691972179110705104298247208798820985905775228966474878925975210472129498778189757990731754065883507614217398735281922899195053008356967070269583533745937735810195938186564842694475678768916048773617403953111555924138461208348855885819371803687571165209387409804733037993233406481178093191859786178366976312848382561596044404727289236209318180469669429256436811290333553394040111773264184721422272846508714548388121370677877337447015474339216550365099641155764347157841548496383733650024789540058853084597429349049505105116929398172725425543455374961311678825373844430552445989360512085695928736410405435443581865739093321755114555143564082815724406024398462769476321883511740098607493464071845864421949906897324057528230731483810798504834972825521465536828750644044866879054404430510293935467303886013026523592675953957287993736365620247543862764041036615315541279794483355321893444085203976971513714857451985951677375065369339436172277564833698231817096795505124450050927136689342323915236613948866762644632189302577301077790582216109364992217630648600939066448755650832895335778733376697685540523244921252305414513174474392229635993432895977814971988901688219208054754938851103707466375562731353962806839433817984514151714812990336688795231192697389307759029679639729047748070174499424219300223889911552862299374584)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [23041411559657060924858603296430592,2535609513438380717723344640513,473913974660849086315436548,85080896283817784868445319669868370440,2535609513438434796092506741258,279811905220486822755186775288039217689,61151384419650298246720488980674386460,1339504275514120314093336072836346551310878,309522350535468914121021984,3763488853161210035821708483105,279812878904908069673603906664735578658,3060318349957226315183655623203,162184639830051325739460424228714715684,1393966071680808192771763265145388060908069,28558900518836120726630940724337195,461828554846766162560096814,3367314186239072009213235206703,17039707665120274088873382851348301961787218480,494463352555136346871110193,3486193907448908450652113345075,4090275999424091667344141687349,253902021709162212166834742,19797969280835569518415182232164919,29856974723799454220641849069541951,3723878398533872686337485445699,3050387024349236269293706844741,34683914569881133914695,3783299521305122741461758974537,295010370147117773816502859,295012731672674566859299405,305892768721132859352685135,20365847024664745532887587247626834,1045415228786829455761797949068030960081492,1045415228137732917650324074786775141325397,3892315606715947087957032311382,3852701525458814919160260336215,3922026173857911161597739407961,3852701531657929866203388451418,3892315612915062035000160426587,4050771931744475763144120212060,3931929687973079256753804286557,32129238419872409224308235301198430,18243686611517535381830027159321738590411758175,1045417887567339584087673761923824240171616,1045417888541014099398050326985730058033762,1045415228705749342203498732358870035995235,8564166793420803048093654938728425091928103525,8729669328988292655387088162016963122824259387315957406310,84415795567524424396280674721834375783,295009779797226828402891369,28558900526089675608294316799990379,8564177683784798918624673400602329491743906413,3723877189607782855722345994862,290170533230531735378205295,3525799527258447132141183703664,2208736510122649265711853345394,61151384419650298246720495578549459572,32911838045551578389110,30505942512520507732433790361705079,2292226439374860453044721189430931254844039,5709682301696517112872505862614483629014391433,297423351251339651318585994,10304662521891426120983331533134476,8564177691761140488618896877114587521797528205,32616690140372225727118,2416724952245188803124070226575,20771693327045110696104533168233105,4040782583748739252703300098707,10385792160306032874743317551553173,2535592586410618531096072559254,309522645683327902709422743,162184315222353895374032518914072779419,305894244460641159907744412,170161711735153546822488335722701920926,302264220284781517737892514,1393966072005891250714438844252835603815076,309522350427382523064326824,61871822847584039994730934048174569593124309636803080646498987,31436620943808122165934,28558900509164714169720502517013172,17282514680680630446739420717521591,37635645818847963880124,156867484309427894726150206678531840701,475120244689819433395428031,502931884887518183662230212,156867727846897155285727877211539643080,31436548934595548846794,85080734143368687593267697174912047820,85080734143368687593267697176254225107,30992789678531565876379096182627028,2436498138227898598116036319962,160191122354913103394714178018261080799,257528799204034895367740131,257528356446190115055901412,302259054529800367040469735,297423793973223808626891497,297422760919513692418054891,1350403942564537838235371818403174439131885,162183666145628870042725544627421125359,37783526016212301486833,2535602251323164881062425795314,2535592584787088897419703753459,19797810808792586675075819711535860,2535609512109836822241314642685,31436512846421143689982,35126762546024131369727,31731696813386354170624,37340155633507915406081,309522645737428272843037442,33208012896797813873411,264782354121709476276443908,309522645052762382226627333,272037974534283957713115910,305891440447448977056439047,17363723556930486205332934054910728,454574852247034997724977929,259946060457416992473520906,1257898213499882300444222692107,154207811155368126830118547035684608780,2535607094258377719380438391565,162184477422205975481192584299027634958,2387033736919700929538910526223,152878502029946001881809438293377424144,10304662521891426120934952484346641,10385792168770284481455795869621010,236623354943004590835308113878462896915,71786750255154611560057517348058438420,2466261898843615327814699457302,18256159483010440717150310149135128,6277856101159507611191267147027676260907030748114499443482,165506167989909960657036322374332455708,9817854989305323991041999526206238,309522645611285702908025631,10750004659414530742772284650541872218858593057,298637885547795384210627363,88064038137256063600734378833785194520983415823141,4468072241212070695,2476177510334555939558418127656,270827720116710870238632746,290170533230544937033931563,19797979183146072394007623774640940,170161711725236722125543041313559026477,307102579389785553017772846,3723878398533872721526152502064,286547594045691218167339825,2535573241235889101223127456572,20447016290455841378974566117940031,295005056854223827994549057,4044307961255114455027606929605663479953927654720903976010629800663877,259947093583189105867463495,251482546468226288100481865,166173459780896683451999504693614680906,222469359995307095705197387,2297839181240535336194228263756,309521760131525973862292303,760343313363892000081722630224128610141525158578363223,127621060650298511802404366147105594217,1546370693509470987077466575958852003044202,16876708009309730823519814302210924,1328614574428545077074591631208203300117357,3451287888757679963254833934106516534980775333602427417883374305319805,232135009168202183385455489,9456561437232544067942531163206655629841046406,4697649647121534045472022010003844151760901591183233312140203384674783506956836308967005903526632115542072319]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 144445442389866045658385839792448070760261909512553384954251354726017997645657882097346417241785152408598472780133135411374539004590609439713905090393971521592230164623348729802739195938714712543587333093198069552199169725917896170272640531216220108136287926730492450957747317039174190658813261420037865612980104032168928268287160269602473129015172583088784522827446741508352775515980735436339426594084968066534131678120153983637323764511963191635792975076785333501079171726012788825812903535975556645611717665906478858442963672716313941298965054969289494895432144343969122931216774546418001615223949593738407205331407016575195302126854751394300756623037132879913537381121430805125215601140386028433652084341094760055350135835218956899315805321556597366776483578604618427445031294051118787605944344727247087413659791502497739438445655259559254376128077414949490779534854982738633089917966004817455360526359395705410009562900804551156519864888856543293393254768069846113831077443641915867690577642108754153194031260048646632947204461597149359397841114396945537296110460571309354714146108207444244835652049193116562885075108879475393995629072701410061721219455179810966354029269888835333442935002704514654873230836011026113612031164549754690044955489896004885714018620508368432533273906304318338369713402466897214754484310906264333656572006071334137144835786692151354848219163133792853091553521209582562028691751293523279910783284124477368727792998086737769142007120595119383198463426228988977993854927984712676754705766252922136924066306857884127405370775539726495154848351047664142033696908603880343932566541269329590961127416019101474425908192692842779229676129044070781885707929747803762634829571605389345745332263617654865930015680080076288779171874474823801973716044175687614305707766912416213051281324763622491153150937620302193442708337409636965164165198644585515882410408164733211551815468137142655410879700390726146973658261371446861366056393378752039843102806001319848620939916959211102849164975113625548256849169574708051057009690525608072026235913773127560117436190256686354632021824205277231790293326105890618103568480443484835182307590278371401325572544989065839135078441169898477322679661309107493506068375687943095255826595082573554339538409368056695562225867870924091055444600873315441337186136868215054818256578453611584810480248419892163895454340964905999525060845770041729664969447966707378691849145129358005608235768718399100638803938759621640816385878270240813590268872472974576596736037389072022843343181536914593231515505226654149181848584936014782590268092342327881188468946540118771227328531996466436324265309018198916952627770524072318982808048736550915421984282919324556394737220968591377776239593561147682381823751446100382132683731876164314615666342955670855349589760983810605789557486721186258038398937288032955964289040342213699192895115023931261144153694738738960725809054965918628867732487601927126617920439722236501304669486087293553044691021820720658950619751164190108387449468964177731325519042594087006647552885337730818669160016600334785496165117284836704485857763190458739255901154762077747416052587012318004729796663758871979801301010741235916534814685684391797162263979742143092932323538196794307786717969889380011099388810511993720376764319951306582154290794249022713064976674059383262884343706276024145608744865914270503141702866282357599538342236217648327420848720477128117338791949473091739909403055344078155276393345962146148856781042861290706005761751712434083127116321137954890519970902805242192037201773768525404663506162413877796920615766418)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [298640689669089370341252125,3367308141019678094922330577950,33797804220431612353567,162184396292547006478831984024659958816,304677644146900954252745762,307102579389785554091514918,273244834823031467629714471,2109692848188682590625582423099,24340010752750362258767647353642045,70160509291814863739544217032265012178360382790720,699378006488970927140152129851788232155826767128329454353442348099,232135009168210984311364676,1851340784626054464984206805778353072544837,13885349975921855463720841273448363605816867098850126768617789676213387566085381227692755593763937,257528356446190116398079074,2386991415807944093889389042918,231612009659331003621477467346777706871149803826585870654024634531374164778253,232140471296223759107628303,93547211888876636778753195139148924819112305106237,6277847101230150224255596968239662923400720760170232061246,51426725808363923957428332321346614005025364929490436794260873,51427902773919505949106256731301073408964381197173728222289336,6277865060162269746390655855118887341086466292269320150458,421287737846643181485716770801802436656227002619300563528304205275,15543070592455945951116587247861060294994983652376547985447707942516101947821644488191]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 696196185591974688450323070022657870246790422199934840243823824782784402029273241628094011847354394154689159301985963607226831775111272935435009664996006525058928432193557061022328062642165140847559933559279551690043401813527903291090660576207792543426838379054315207621426903179059106996999135768754076485365740665699522189268031336168005841274269136276741610139609128444042244925965177396204278134676925978223286372282440751890026761408765783762429682430809763288014225730687001077837067588971196592005283000948284867888000990134848606745650796720921940683220056018493518778556211874305322791390106251478999014804703678582521066680795103201092739961619258275551300117797152774434832601701447357991235404389700261448487709488195971103435468932291604253218073975706781106913406836743325043917139120386347953302632611417595403238351011311103515293769367702141569210070673231867795510320785071921626798614971259616054671026839763229043467577118299459954566271752051053311130752882890086441035804412158453319272499342529609436219895663389315151645806416957026631478180379701935538875047696277050530615347937382409463509435983233524167733944051454788075333182960029761132339900038312371197413479149356652161728909473361739531831054013948626783877614992289475853198052793576676374849004423143149859635126039820718120179879280282123788201974496027988838433050241205618439289959653557129884806693743412903217492884666248864271655735353307821178283672136736017429009731290984968192578237491314295207305275234153530057931145485880597983202266341168907250559056031968176663078964259366696658205297472668150457561652150520077561563703262521075234447723999245621383547748364614653607061545864716382640832110819632607010106326511953131550947486134370819321554710419911988980921618415854971794775543759890411989265929101948580644354931824915227855654159338335159994875720801755885529195990459277572983794795996231125184420975604584389077840466340011333392682135341895249116825118992309578823736583843728166274440305379615371187351877090730975489572278137397205082001643217814074095478936928532417046548604968265428852800961388207938475984268804931856941515245879399319776884429573399455318102911198057271904339846327843424748956425431544218927520187634351040414928105930130382659752240426184413399895275973675808227153670129045190854193740888548892549798447209800666115193910546953052618393921278345865408031432799246304208547859236779987335999473813153358384451517734596733147126348774927123003385256711368430233899532778136714275073496831204505538063722485643199899613560868241990336639278904929874766888927542021882047518481120255609355154372177999678984703753579446324668507026656263334637629095917299045705680912505372441855920416696670746965827043148738502014374655455476669833021334407202030422266049220767496929345020543270946099548952290648127018328770954875006453)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2416730996874286876269943758355,70156806839923882990356278285335117566760517246512,2416739461273719729719708130867,295005499576081594338942516,85373291807730593356068049417017867971049097861900091798003310,5665004582732921550186603573237286253338599033,3783299521305122776650426031739,5709682303027043301730011855023843929941483134,2268149173217211279009762254463,309522645683363088960822913,473909547334149812540022402,290175256731939309749280457,691528879728139837669263077435703552417485,92815345869615722666225907009190956585825083596572,2387028896198043255503705382688,93544669304472197759144660361887502869233260207907,309522645377118313494060842,2367221851732320216593109098284,2535573241531181121590555877165,307100218206544119268908846,20203726411630141056462537541820208,1263279692931679371526087973231215791349553,305893801810840989211926323,302263925118853128750178100,307100218206544118195167030,19797929608717460338546900405559098,23041728506160583048569716004265788,167502525319324692124102191981284433727,297423793973223811311673153,280497946928776286155480898,297423793991242609478180675,2525699947904433569438148828996,20284846164660682256897749648842565,31731822944967077961544,696981374102832860234769138515367879941967,276871612317917347922943825,2525629820908836084483007717211,2387034944959824541289252134748,28272990826267416113305014072370939476765750505798344832518295443895394303]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 40925858445373993418023131682148400415022182899136599919851630763188379031484220340712835817698515949312036122919042633410214330637744141988913500488839907706145756979089874207054034515207516406980115797086014959933369828410687399408627985269509336997626156240875296305702833453799597383738741880896382251529585414613334089181291277811934503812504521743598994907860757144976752163049858460917030392880175976541882665004513819538724546269441292014874122753471465793930789551283024557918087851036131678278434916114226559950096218769885992977391448337512289734947562817988856070736071133876744037205624565117195449525442586812439506905059995817780227565239226409637521307396301572835936242800138324187595884675661885670016745546282119069095730725291312496806232182385956423023490943803666157953009741510965115549742780511471970327176398451156440236098442578359122135966534708546062170476912747975026620624596992575294193514746572224910693375667127239724248653158485968635979699021511768019056287830509677567162309642064642140931440773037370500218349794535247558682467595450975192032426113847241435228489838660994010874335079987476178037969925122604222559507711802909717372272620361039431213722081951560793910110712128879380743816203931022998235175977085083192707586077810268762021355996745489802825084391911941437226998576260178700820606930954647274909399689680269599325582419113611861137565549507066398959672745549587129515584815540806365748307048596074762904164669722252858679019814275222286790128447952872596359949676429147633949620553786011909956719761438466364888572162626762747418869049625252927325257476467409223516381587397711531574196618428838611366556439428257087293036092954487426702494452048727453289149530978342733849106820063232876286952355732295400452520575056602810400840397513874301086743366900153299904971934346774900213582111854236979469539911454918139963604361857619542602992441893071117284528611799750089196236724800104033640877093435382280355872152817881623673601569322716317380624821131681835206286816017146280899133091584263823445234775707808570825423886224038205600814212549201070995513084828655118430413653377425093259373466797244095458394719010491145645517016020255653915953617923009133256964959429381044437436132670634156141987175224563891445893556702054897432981505794037678501466310158718007424872951661091174011274964128140782605704826666282708956973490898272245849780853906852500354768075097117588339016138649630052454719763226595915163738100755466825143298552800275724881016767955953770507380518015890172500363707711946326611712327364231387702495730727994726026502919249410961111660087311975910499959224596542626478144057399633395188649566233851534234283380487471903460943918233495830644492931861814782516023447829448378076156207473539641146479945484411219600610697903579856067762046832596407324821196440736468479114072925899355677192481209443326383600940746350435886555928479089731098615610889688394197643450748870369418110146021012572439720824467921225927292479092727378637056)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [33945342142024709742674,32026880723170248695915,31140950614475461435500,34535710009978527064290,93547479481510056414256667532400628301268021158116,2476177509301538271429877997798,20284846164661863190820631143325927,309522645521136743473455336,1393966071032078092166210362582073963585781,19797890041791246993900453969010934,85080896313541645766305691673683796216,28558900509164714061609924083753211,23041778061239887655308564011524354,2971186667128732985183248457988,2208752234275538216257379639557,1393966067056398993680259463266605144744201,2535592584787088871020418605322,279289906697023172663288076,3723878399419406447471489753357,291385954213817473924833551,37783526022810445783313,166173459780907564964967657078699663638,30992789678531565876401078630064407,103022634471677679171782095022972641560,2505867516734332337680407634201,20771653642838923983805648532939034,309522350283232149005574427,257527913670269359289573660,257528208872184745869025565,226096285172231957805474078,295012731564574960190136608,2292222449743672630152914331697530260070691,18422353867429172723648597384252500375158006052,34156647478486546852604745595625765,236623192436021264718125644604373082408,696981374102832860234769138482382531109161,257528208872237526721667370,3050387023758976494331505844524,3050406367162404157555710796077,85080409535713575534448354480558088494,473911613621687650901106991,304677644146900954252747056,30107896884559181422897,217631442927400348351373618,34535439787401395216691,232139881090491989481660724,290170534095339424681730357,30107896891158667108662,475136182460442759760322876,470300479181984243061498173,494478995574276826555621694,479971885738901276459147583,304677644146900954252747072,2099763938070932333387689926979,11151712112846314364934975364545932863573762372,766339856098572719736932123577272978367055550712029509,766339856098572706444246477803472241615991085715988808,34978161645170424455498,34977837320018503049547,1263279692931679371525645197321452721185101,10973240797101630572086985925539460442811179342,1125538957013644744832532052337196576047737834228719959,152878502029946006309082059179198259544,15577900838654786720336648629002585,127614163531601055678312773031934697818,493270070439323704448000347,473927257325489637652701532,479971886423562783526232413,470300479866645750128583006,484807589702021300225057120,478762960676014545556218209,470300479938712141333274978,475136183217170658032099683,3922026174300831204135430168932,15577940457572337426774320805454181,15577940472081513693895267054526822,4044307961255114455027606929594766467870739062353742647884886774522222,15577900837447484358381668963328368,127616029879760787607634872989960806769,1065633463011266193284556660402461023484152852896686450,921962005609036087911129549693175211114711743388524916,127616192158830149749253019072460202358,4040868419843187223391062991223,127614975214273275823504801724095734136,60264884848223842010313375735204991476347883262073214295220602,1272161182876387139500201484814552190291458146564481404,127613190015554160474871156413774831998,579256173829015874126038783817210027125018444740264878498226774400,2416734624242149630103517405570,34156746505225290970786595963871619,34535439787402737394052,304677641894839427003228563,1393966067056369278283170181249429394432405,6277844119766943884576531161282005134539024994521708405186,3451287885743567724500337623113858017172395799007473496492003172459000,15421802051231064351831751698243852605854124172518692709733817175985136342271823618559]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 15959430011041913090350234422551610457639964320852919399511554315083650490993271534772079295085276410406634399046866617089794425139162103540044216282241493295177177539938144073989293944257057960672333232929625512440914756824134716202589649465928346489511924386040352430649787139084832090672870722093553291028831534457848130778471479564500968639238581466558577981545236955381001992384896205821660468032955973062680190404383991444906673853043391111513725968056774123634282266009398205470173660904884253610662181030171601511416386044838482427185792785809685933167736942405634468384213339745552325846749041307936958632146925957653785497660585642114646689590117839149282854524960930353241540338878887986190311531817585921104252639725441875216084715388402093173266335804979987031346647440844769531539922409533484020343631452176848436799904990695492041715337156047945292465719557767094445218541827261157577094892167252300521690767721301886513735755049181178815988029498829392959987250634695333812549884404660068108640353853524874689784992236682329398356020770972586986301759396768820662454421831135774413361570635154832575430941520463328024523760564616016792239806564663679164379155755611949831487399849311256905212432215051737958640414646500856520195967110443108180087897149429821904394506039724036283814722045021388574453664417390666835393234535327516905056122428651733337290286648806049834194988892488515613127834310274302042763263054474799877921943814604818108650189042372620036397919357374773619067502027767376544192537015721057789007979933481493453830526739962672816247227341034762122425949242206308933665040927642604855380173742501583681786032385177976207028916241642831937741493080947816586604518756992415833732381481690734236338875882193987886876073504306553434279293368339278385777083717178766476440820039884243462042475101943665634999830806960038302446169087432007681676644810012146713059074834989288105730738359619656705105052079166297997540407742076485859524439753593822087153100300875651837005040710617529497251904257256172858367767086950629946032810273421386051902074656270790790997989448726602355825507016023894920270651220441083489272315414801702111540454235638159105179163952320241123728754705757993732393056503758607252779442761890690310399347583750813855204496565239376246372828304082851952812343877736401051015792171932994496586393291846633042472466295927379488442143016751640809866564641873071826151518734325715040068620375666453402510411022536970715419552471787328356674125838119039492194897299234144188220625476591970710268470904834247593080911538059274311043086625491486430698042437973625502137930266070586042393187722617622581914101091743892042161042640373258544862911520002368005336630009118658913376301968569953895192487973931030895295693122620800608411962688670796119865365517489771866880944434177480516562179870777834519700832750461131518089374108730317136793655659171366406532352087171167186542283496336377586091938074349140563583510807985807272415014143598626546641036364034467562357894980179744337792149260592700257827046008632188511461136989772707336841230176530708364771604877027658445220522513265497610910392501228879842365752808882946879613795689717787898786492108967637528992301569592966136141406889191044905217589690266540305932108792)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [93544669304472197759362541449156118380542826553872,38569357697237297625291332709152845998441872005373035826160168,127614163769315770942289491918337090089,479955947968277950094254634,127614163670260012813214046738741010992,3922026174891271129682211676725,392929226726647975880303158,34805288373654612761776108930769463,10304583307029900516083011270189626,162184639830034396645680959728705970748,127614163452351130285776161856374841917,380875690648612671134071811336408650362042946069205786221236064773866202636862,18256070345282983071697371538661953,2971342618559409222554455777860,3050356800613450082207563686470,1377629194755591236724185251129220162789960,295012731564574978445976137,19797810808792143628950065310081610,37340443892466804990540,1532028121918775838730313562562033032624730489972835939087554482298682763391534659830446072404,1065687541961631483606607740951063230391115315319284317,2535592586705766480248910160478,270827720638989863851303529,170161387127415005894634888052086940276,3783299521305050683868794790517,24339891873029890508270741239014007,33945864616762796941950,270827720116697672877875840,33797732176031713469058,31436548934596890370692,302267762221753456221332101,276876482852898336198140550,309522350535453520957973128,2812710998254018736017188758153,2535602256783509215467315274378,34156647478486546852598143961932427,279812310759717196690323006113727816332,10973240797101630611707111811769702385456685709,137394892213579680765689947795067941405478154445454,11329998260472631148445881274816175637263262356,301058836456188620181381781,696982702843813119293798148640189428179606,1328619227943772031500840053561825533797020,2268149173217211279009762812573,1383067062104277129093367626186890690044579,10304662521891426229021343541240486,2387030107042468368983256998568,34387865826016434922154,280496766211048174051828395,152877447344653870125252154419914482350,127614163670260012813105925155257983664,309521760167585556402053809,127614163670274521694351237299176612531,499301269460948690666627764,3783299521305122719464814518966,20284846164661568042922043758977719,309521760131561158234907321,280504588423245939216589500,33945864616762796942015,36454819997761696735941,20041199720407858049692826419077836,270827720044578493034308301,309520579377813059704038095,7356553320718434519687504871884099470827724185669857092305,3723869935610197326985517900498,305892030851352330064143059,2535573241531181121590287442644,36750364191117461693143,232140471296223759107629790,36454369591613561250528,168167382755658457489975755738896671457,305893801954967178574832358,2535592586705766442863904203495,164176939994121418006511519848099488497,12668358732483435236403707635035471379588883189,23041778044314926414897535674622710,301056327482821820817908471,1344948128933344516610576950574570678952697,34536232493511633543930,1393956765138023519500501265801823294071550,2278081712621916259063003357951,29856974723799011426673701659517697,1143455502731183454441776784789545631528675838464566018,11419359170842029060850088216931018742110888711,305893211515041631793324808,2436553755900015493228981953289,309522645683363088961086218,23041659202071155018391145358697228,85080896392775852466333774888106894096,5709682303027043301730011855113918122049315601,20771653705707346554660436861526803,2505873561363520493809108525844,2317700629729882789383268999957,2505873561068372577634639422231,2466254644403037800105506775832,34805427035030336991898036299473689,301056475002731210129548059,20203558051784798244775939197117212,10884075913310527343707851960012788206877549343,8564488069162778962367662628944408542424605475,2387030109404047977767654925092,10259502601251370464773184372633177853186286374,272037975092747905303880489,32616654078583680443178,1045427858481307711296718567406825912083243,162184964378319172772299240758690456364,162185370066125327062785836501350490928,301056917940763960295826226,1916611204244436970792642747167368417289012,170161711646008562710493877278934573879,2535607094258197599580034999096,11419370061872261660652451980706650376865063743,2387037363106611702120870585152,301056917670499597967958859,2515763782460589905790818591564,32174923050122514113360,270832296386564773354939219,766338758321828224724154438234734197015370974037451607,307103760846235939496797016,766335469943144230192588479943860585378576748189229914,307103760558005563345085292,6277859080793829831696979082634835365273043965198134584270,20771693316163154627787617409704913,1312278360575278510621425255210550323225556,93547390278529264969269979054324938656525571859423,1043088754617719898283024474246218564260874236488334739219326019360731326790187972654025810934,14936053289731675145994966610544768619511979077660752322305574729703051614435693700095]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2929587665722625902282443891387271714745795638488662111873543136582078010257642719917845116759195844433559426331082773917990068822792669411937196407864938385111511697413835222720210856925292497578547619839093605871098416459657767331035740743999152235243106209327274741592449310956792516205853863800369450563053332864540091281784496620255233037670284031675889455881298816568372653824545703084549039129992128965664025451309081656101868488208059070432779699150041220266169090234779656468944587402241596072272316460926000492142971887846942613667472444277119107495636552467006757588025168180309793561635007738375086833249228888221589766494427527146236111429494025392260649117793139115597413164369565470966412081351329698822463836530086717001075614749397859806770919688327687931080975938075008874089547938447480068562459489225587986677248796052589351879795001556097046136299127232171737948029381326582453147186531843394851373980303941481088828849903793934829305579792403623043064518124426652909738583442711604570734264723131705479360585895853423473043281307248815215531155792591689550394232125212843414991213086028924468572898526649681624856024082497631845148925024402603066294926182682688716757955851777767509523178265212561478032774004877080793432116554329226067028275615184023736079351367880559671481042111070063239865760814134004344628871220057417809346590370490843589269193095048995248956844792729973644177361134874631806260522729104668838008698363856224427806527754784684202369307100914010700797925048867538799417753390791925358708872119232531872093033234182792595407757184292348365848282726156149008280088863259747509267347826041428014852345236560623853507540992075423858707131158731946993918765119594798844886149795602037061079392215502671510980032785776469769889927155432020812762087745531533770747134181574152636941204813924390247107432389631326623409808258496169039503730380432331168268679821260285203127567373598537539952692565507940927155869539096463548307616652836258372773047940710996034545471891379142804596764715905537996299705648747668458037017592605546549784059504612700463993670893756734394104278328239397589765808406589940447746237002893660978725222783641831100560764439490589616483768270660356604390078144127275399687704705330339298451792028937977814401916513567113763645490305383974134933452703076213846234558705139165078939091541496239641875405153847058632099471520153638121958435524175369497854406434889651875037677286286030431340494775782697206174426061179265497024839415952030353928164733215165404035093435456468938105092741850453319762950013956881443713517778470697179290957975340486408549901767075647216509696115810822789711533728356504776204825920175472407342156055597034387800114660778206372765531335868503327456169561388319674212319168918869919477387103894090883587940328327579504586811944649059943396949402506413897292463421917918015477521117754554727294572290470225468925149333879214337827001525807117279287021857875657762897833840387912024226121363654507345491911164129994837729841305201295086909727573388354061785979742306055064166299868197585133704964999600947692475535457606869163934078672924827165088641155436438452329262269699142785448485856695110732929855042256335040509311100700996639499526101121299487663013585213062657508166617331029568327136747262947395037100625755855473991704663658588968017647229169118448450773905170253781)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [5263476818994392836648084941240071403140949144,93545516749124625087781108036858701285810827601059,20771653709336485052612970624853161,2535602254422253916438451463340,170161387157175133533975978598580888749,6866253562329629153639882986821892024511872683933952517299,170161873994417072833943271585253172405,2278086547882454810227791373494,19148892559436278196900187464541369,11017815072221958190938535887656943788689368250,278086146560290307428066491,257529536695482281176868029,1143455502731183456435861761287048111644763196685427920,163510622254011585923719047870001718481,276875449691088621100901589,9679683231407135293246174208535386468493829335,10883961592393515176935653098496457722015261914,2693845784153945568554172949724,1045427857994480343859085291175541022991583,2832481768008691151386056271073,1045427857994480340232307688251654090597603,6130727549039081084663511098223884274162265892540074337518,89162127092199142659202523788638188597794278122737,276876482798848541182436594,152212184260128029954776365501509543158,2307797108825069738643456795895,11374665109682405154050474024944055231610627326,17282514677053410103883984028050687,301058836402145420894840064,9655496677275328908412272786711812,170161386642136465275227773209457730824,281713513864487812422706441,10385831803404314033098185406981386,2297896008576269410524477957388,20041140299284644023675157152277775,138255290126095239829295029126491546899,473915451301185078440502548,127614975164743583222915950165960434965,170161711576683920953522681025149281560,1263271719511053698690475646754448039388442,3486308755401735835818900071709,15577900838656557824017485021881630,35049261689694742664409618054456609,257529537037775644066325796,26566248156187234837797,139581970548240167778537205173176538089241284912428,162183341567628693137008206865257899310,3070196483124643542324197958959,18661797771563159716468668592301361,1383075040069103486712565381982068866458935,28558900489821015503961362915042617,766338757474383572296826019680235752628611997783467340,20284846146524433545214508183233869,10214977356039682403258874383018677429946295643,2317695794469326204028762203484,20284826335856732030056890752542045,37044737459567378572638,2169103090184600058136874722655,1176157438439027450944571241924357982791009,1901694739825431200318865024354,378422117575933932850914659,2287990063768978781201242531172,2515783127634544668126258144630,2515783127044248857767552492919,2367224277700905151633784055160,232139881090439204602029433,20771544752475598870049586455520634,20771544757314843923370255388255611,20771524945434970303965188069533052,20771544757314844211635815912056189,301056917274132237923657086,308311357635548745169905023,308311358410205264472974720,305893211623070826770736513,308311358338147670435046786,305893211514984435713844613,232139881108508578425087366,281709381793815301483144583,281713514026667976542922120,272039155990699149617014153,272039155828466208938665354,232139881108455801866954123,232139881000369410810062220,20528096412485771998985362654373261,1328621222029194257541211750999499858781582,20528066698293033762295662835148175,20771693325829690703619498538444176,766339856098420259943865897452845911172003272156161425,2327604146206774641489642268050,18256070323517890667673397472798099,307100218206544116047685012,232139437828081297414202773,170161711586566885986520914227554690454,170161873419966953063036022318579066263,766339856098311366263055995801162261118228737498588568,170161711675719122472751383146485786010,170160494612300657682253632730604512667,156867971265543508688106223113831720348,19148862845247819802993957906949533,170159439808144518242739642991279875486,20528066682576998107303284540712351,93547479416151251004105734479646804260015557584288,170159439808130009804162217988629472673,20771713063960809682045636934903202,93547479383484143617396732944429194509899408614819,1383035154872094735512829270078831052596644,20771693325829690703619498538444197,20771693325829690703619498538444198,11419359170841623373020961236476456070702704039,305893211316826052109542824,20771515041914656020911993760261545,11419206705730752618904156228476586174057555370,2307778971690590025703906878891,307103759981406268281595308,20771693296818570590451874561795501,170161711487537727472986688580730496430,170160494612300657682253632730604512687,1393953442635971234255861840186426110518704,162184964348595311136460916043357889969,281711300255198967276512690,170161711487544981027399942411187660211,10883809125953172968797675041132681910848333236,11419206703736585868947532676568262677182293429,170160007824566649727988502188437546422,1393953442473603002983908793137735510533559,170161711735163216163099988497472169400,154206026224094842821282887910694069689,18824344281917986357102609252230586,1393946130421413306309956414137721289713083,15578703124154517507980249475851708,1225144141651371536230944862937715230909885,127620736082219999725084368461275080126,20771693327044077426245821416875456,124238924613477565415021330500529384516667891951045,4129911850349087022102288147910,281713514260855157166187976,1393964742534457083734110066594524107384266,1393964742534358035231750112671490973377996,6277865071854416660400766529089885874987455095755112359389,93544669304472197759144660361887412797240712799710,766340952269140856166859102522328622116739741178045925,2278072040772619423672109639142,766340949726839568651203107314316564508929691814372839,1219699619318030950772357344876628433348072,20689959497721183342413838567089642,21371462625199267570450388793580114431359413617188872887304348388002144575225156216319]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 61210028668307691177613073733104587381061452408183486501053303891622921781245536070230608927550433962485624499656207246578511859266990445440993225621380043385821772826450900197884989759752481003190244418523682653095250414800900172823838029566356696372856993611545268116389818336439354439703154575811759493608944806150012256850964644657232639744103420837695523039522026284054317195866426711710843993936490191361153117600417544598480288732713115224589838557845960055505404162192098425195521373180636582744821121037741917636276863062672331355102619154671190279391312575257851009145822851482317793191549772069082478014394604670464391262750887879618959251513715286099800229159299667469514848875419875423583511538589332363572145849426233045851879903072290389634641147416805608616912182904264531523574891715259137864393406623530041165197476149824944007820773690934244137896726173040990741440253754876442901411239388228666680713506402020387714582840147617466168290038016733024659606858096145692868905686324564125766117343882639810705634049327581370251765931367100504528608817246918764895024739152437895414470425501167576102612454201327019381273849924881597970367411511335150766065365706187618871086792944909767662813009718733246544818528433383147108429001386124588173448346249410600739369220644875033598125807529539104518586685001297519366728950709960520583567474311385322072266913914650858592873827682296764514740250144240607449742956399544464639775079655788623305071617034305377091824709372862213068743483767310975132995897400076232786546907124164080987102980881550642389492144448193412994485903262340124597365276779524660421354669947918810317488204685408406173831941073571734736137356385079839723212519605044201925845358027380460785670280438700124234960991886186571716159784366931766424271365717018240951477671539307417241103002736929731130498249892380245487842846492401047999474464031598159575990308566648885255428305623657308472567015370541425246972814968584610059529752169926007170896432465217692244864271142870587015760047199696695031820938796068308677964503205534028280364111424674109399641858851618602102139691405397859411184603640204590763575719096718064413903275450629006529063031993595360566684421493848825550592742605362470428981675698651266783540904418546282849177593883748255472437956845925347553323137429275533962967019923085770920000173321164664123886045692130346463869910532387087259041886524535540237388955381111278744023177470327701045091478776740145205722503179401251220219824501864182601697698718299474245090877327429382600656607856866073619795003637377990009054628905230405507493020974319081323623296526502570732412264633400730600747506604466040228920934283058253503212253019026135010949558904460266131524438630003966569236705700159364578002785092925852621225468105599536894940815237223465600601249123010963338529809910948261935946745020922131144663880221397068275534053650244818666638640377341698903917911056384359624400050844064027648693557842206267878551848497647785957974012209296290332966601214394699915462684349363315607230169084619444160735309728776695026687126800829633384969653787157680184889629870539261826254453142943733678388735791582158500247641037394145376383307507618309058579631810590136162759827338411197528549301415292704777706075709874215715565951355418480589242720150764218359711179912648704310495443006842012201400352901718309404395860289277081141983221759058852008434281105496663627505707536568421168)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [20528096412484591407375645996492395,232135010050949497161688684,18580846421902980633142356317578872,154209028357472144237690945126067611257,2307798319964750843696910444154,305894244352561382026782331,15879459189946625249776053808479131221819008636,6130718568842404510864169448735121497587184156329721112191,93547479214702095782617566810828649905432141145729,4278474325141597772667568858754,3525793483219680904740319929988,154206026283515965592424922625614030477,1339513577595002690590849740588904322442899,85080896392741996492780444898810439317,256320610137154151704962710,814208413159539446518349348261805634617961653341660825,170160494542962717298256576415331788442,149553728228927189481316511582632552091,2367219441554904835348055991964,36750094003724708783775,132938378350958520847093678841813542563,93547211605759713415139894978577409646935912916644,499305107032317927720134312,20771653705709264871911314071496365,10200865052604898397733976203745923807545127810081169516208,1383075040393938994132938748310602558383793,232140471170096582067496626,20771693301656340156448225863149239,1551764695848003534099956531090337271785147,170159439808148143691330319044497647292,170159926635467216174263571892079175357,15578742755162507290432899148424897,10884010601031585976279825414829134669454255813,163513705497222679170080038151276996294,4248712981639218249496684766920,2416723743319369188481472014035,1393966071680808192771763247071591226681046,1350389321056485097616539351563469281208036,93547479318149929330875457002194052586755073156974,170161873419966953063036022305425106810,696978712644440504751394697443645699270529,6277865082451953982200470855684253503849115230606170433511,766340950618885711475593009884740318177596488314431487]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 634917361234993690847391778390601897126301883144390067877898082782014824070896301930257169076989756793256427218080712337269398982210671953262275250447444874150769579822891065070640106269013120081590204051244245846852546216882762592117792526312015607338771395635276855230732653803266676241217237763088901939411007911376504678256488038007694088115698408538453371809408218630442831907649653901830078112105243510132756137198094876586540130539415434097539620942923141176699814119288904421975530936325223853601034157364635080845727255526027357789956206875056574488626005770362732050043997027594397432764491333656787729842249616168187683019832608830862948136946349902957909731776669841137046193915360543339613175533471732428108545128335584703728187580406881841198754738248223507746499083656754994841599078541080152285138726894337111532971488964672704158738336539381479319665518969544030242002988763600976649507471920060658920296069172023410364564588850428674848005126843854152634956922707219391926957495826627712510202755920340068289079505167263962840612275700823475206292362379224277441748963384464840242039096912147932757822746629067117495465007238665307964818765424139589220338739823151588187965584148705286470783155847914423345683602179981426168007782181609183303022078168055712272111070747576302712772253067804892786934233927247816551518943682184486274820941792148914451049170846648563132195891465002823811958893436420260011164590918701364105880333718663095074726672873443771734906375307165064232035684536214874571975324623367312407742746013925288444698325187692996068853118202079855335807010842927765126998555910848428905351785529335864690104761365319569690878190424462961739816838516970031101030811786009965531549710022089799163678505816878431809289014396159033823024929282932619315549461772503879958085224862545754247460280782180618586780960675382830723005897590662702139039669983503319201997277874675393963724050993201916118970209200476724574669675804725067158529549208725029479556285013837764200411365582649335589682956916459050074530718042428623514890510036334160472290737334272020815425157581462209552217229404379004798323756927387197419227108219667781563439607024755311901256124663588112205138081499425631384633218076904662568569839128903331712591224223810400030201144501138481667797174794015232435039897881366379797103770367393330194639919197107813565995239627177581755120733710343423215658945458201569125169901026818297581077351201367850710568762001787259294573017946073054376994850536154415570809033874186411552208292413500936107211917055172496403397926383041512031872515944359028816799650420293755716547748264056692922514025941787078962259997043788198226145046209395697976343947725261338617736032083717509964884011399520964609693112521364139658993832737350593523515720139214263762284853603286060175066472113542486710017549765233450170005117950807479115943548122186053945466297227960287777353499822205239558175469025381445466567548264569641626896959376)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [11062411096161989970016210907707303511939524697,93547479546819679901746104449581788780903311255661,11419370021325939426589058004208257463223232666,3451223707651088853414339288401454913707481348177892808223822497884576,232139437827973541248018849,11419359154224650595231343345338743225113913762,54640601636440480550835251905709433984765933691797603220597158,11419027014706078828016957218404522597653850535,287144239879220356423263423633149569453,8564488069162778962367662628944404144109660590,3931929687973421589707434305968,1829538788661862260409382746227136337947058,15543204014798708588562679961880894380670257219888068639258663028990735755191430588861,2476175087612057426159769201086,2416744297862550051749718403521,18779476128124294589774916313937557851185228228,2535602254422253914239428209093,170161711725236722125561055717168785863,745380823994949494875600669898207294958994474025789905,5709682301697815305945095982120036869661141459,23041728536384761556603573106813397,430395450176852902573910488,1328595298837625391610817869395761572096473,7356553326199199464149581998926380889080499465769812371930,10259388265047100432485725463608998448810961372,168167139396458611053819938841993161181,1377626535569432921160978983993820818975202,1682441102953463015569633340165081523169765,165504464217977187797361694319480056294,3451289524619432047364309916095594117473387434250379641072306172504573,5615665350272231366866652401094266233762803446538558024191]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 59990734930955840786419744389430141778052679317581961797354959930193234074249280195136107832559732850606878343070523588428892524463876144607329378734414022321005064932939261181910017376231750942979871916381079748028323781221554200881831718445394522946546852241046159805784246868035818724210925643076273538373490582696811928099338572106510953489105243860984115990966787543787367292387536142711630458109414073275423346012455874224256867907426437431687948018850873048868358566986906953466645008796768390493698279235709073678137717205564229862974517503786924307405223490420192274190226750688516679326979606882500230275191729670001219515651199062129575527897254857690369010275018515584337181698184131777003939269791718274135413258358718592879042505614824581512159876180487767794046802967290310453503447015573130712283104942369093293609554336351846215228143414306586959618643684244001886378052932154978615086727266393658805969755782909868000231342814282579764155768756573048190140696211376879477963446887729135464710023172695183386893900407937397616323146960508491381434750168128455950215271750090372499515854463504056770859754014602766003179611897439954713200565311316556250750776118006123854605210983100663768842906023352962555863867377950559772314458957990112086042323994602283786157241534728879015079550889349036015444674722673949418298542566813174037489594363065053759882943050694949156145591564907774098644633708192741373048406396026210281269300509087448859885648582886907995692258853639607923714512554341613583487913612436887463686059057492983991489129667972181669410724735108041551748073663109561891142337040952689249598462930939178374253641982623114031959602506861520921787054001484177662294352585477286388707704523377008146309083235623066111479106245408541744952715167568514108553024564239019327332256432828448817538646479717798786176289780360998833638630853012347320214750699278053251791547356930053336793039251190256484819258604899854210613538031659777779683929366258593539073100540044242559485135163874554412255906305666546746912158536151515842044998417552030353575452642595995534334326034016172464155999150890201978455165595469227470987660973118912539077571715598817842394167777946783483479449582421361189200579578294031584935294661035715241732475350166486942291991108680880517223381489542977696147351353869889702643124652573341640485208612899115829300647837518358111876454560688601588011837735771205585665012413045820935625931232161425195167600399293691237002434354461761902521577392365183132968199115831038601974905211112561107735364295625234956428256968822820929236507969958074715631679119858409487406068782577875652409263745529989951026264634403504762347293040269186041766048139059112645003745964539951277723905293269033660368017549853050703962787530116368558470843646879316788563233652673305992813388963569446231850568094879429948299229262028265)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [401549918765299405840162741876289331642478779914081299670795987546,46806778925131554573301462022974618103331027465192491242138219,51426725808363923957401109067378733047056648585615443971975824,618761141774405239079106001179162865122993056984344173414287420059,132938378350962147772216547311561484956,421299789931014981220491680971674291422730648357562076183439125166,84415795379304339637605097185131408062,20041358196077470579637541043972962,6277859073851563239012302892825778685268214528757203905434,51428221643739850339828057821605208965018094628191304388881359,438398428726459862057894465321784629719943107417102500368119374754762027990487170898564136083194338160869738019433468,15578643634109248324600854647057407]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 20798412787787858527562545248902040912324514612734739902292712008299500712157917854935237281954481909437318862190074947013446245606551177639500875204701494835009532048563223679802176456194424220104244409349848449852031583439685390287808247896626105111241732479695960907916458497778941405336522663086284751943327695166368657743838827453344758576464896009266677183260940023442353955423815099110411251555069378831602316043421276046369231405990605834424897269492079263634586205007049165515300926029611296264913889192344117483192598723384051358642137928050503956171230912420582597150662382905484116388915120487714470984069318942732134409987571506076240177287926744787690196791593647525744898201835008197673910363463672946558478818452574733765817828948091513602254240657896649066442760253824984088496716894841009746855795494617607556627834739813921826679193490111910509715887852692735351474618808302263397916102000952645292251262018700466564757673733000745258944872764076569878955229257920959443009644469226773714487951889871231866117802581564998405716127995593884908643790182135056667647343999596801011804453397382692372258377887584765894176026019139355759905416776513539137656454965763371262399204462075288273651305844693291781041165996810922518961308086837830950996885817947044876092721088999398159404810314587484313324781660344005660604790005268756790335699334698653188293259958051310066930167794300957593104708296752429157096608205552466040998107850105472031401942088655302335976188186328798061873686470846448520629946276508599496409527449585574832050605858066310677259859845904012427651805750708114235217249614450794556040611060581388369476238968254530241063090744581344231803108570347827051122916413430192928367550308082146788228417680278887273271607589879210771827356087205138973582181608669518532848342073737705091793446180929071927481745921726893801032501150938901676794370861559644914182904765867585129650575814087691780221229547621832484610807711357885890134383614625292080023807140790729838359908531085988036002576830718905056962683877111048470702378036945117504453154232183399439939309372964472956857701706391912306718781645364898048511224207228248828575843670897353533792333804398220683720879597712913741640394788384549000695046713578561029736547703591010967225282189001022383484256613087460293608756242339993843148483292108955926786522098449144863760669852840265778883724526138426521465949533113306428640264741965967857710230422942604317334581202061523229368690473481980673001555427352196614288925603478114718610073400044126728530230434483986180218904214639785225907845430252306619640754341502833298662357930956503670021649965737747768274014082410352453239502827954290426202673300615884016488642519916833954588235488729527421869782350280912693820400648199523554422055287052980304092992)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [11419027014706078828020588423081944175470357663,2505885650621572507310127459489,11285522018585428446139204355615511535522163884,295011698492808666714123437,170161711556881717356112336488862067893,93544669304472197759114906279615057543992844397751,93544669304472197759293213178260216857595158113473,766327430836694257799209693517847907145023979271400642,766329623089150254153587048563907183656473908957064387,766317930942236244043075317067809948270397684540419268,6277751320258846106201949328121968148172067526312882777287,93546096568499786883982787955941140940312340769992,421290951771771556773976260072524289316038006862049675467721452745,11419027014706078828016948068477177468235459786,51427534974989698135780247404701149270851467614170466390813899,6277676490278799311206189909125302714222451893506430381261,19311161739785215169201447395929295,93545516749124625087781108040695624053142414339281,37783490024808343317714,2446427047164985207846250491091,2535602256783437157868979104980,37340155633507913837781,20771693325834560806309912662518998,297430878387744798961609943,127615705381019007726632168358139079896,152878502029944797088402782934519524569,51428221703602957404901841350983839606262843654290305578872026,10304662541236600490123030164843739,1328608592821474020621880139935701079698652,10385851610442138243741011269168349,421291956500377057301555083462370192098529301815693072255446592734,1328614575321238522494210215934316895022303,164844231270081557963657577983120190688,16771837428415488374714377196798035795081211105,90988870116570983261181663162023036522833246596322,696982702843971594964000974377687752781027,628634167622509072027155558046637159709149560525779337691081387237,479956242719760796774640870,232141947360030813906283754,288961608239590436782484715,288967954225796567529434348,2535588957566403742007214222573,6277772283674071635827188396371602057334043001469057019119,2367224272092770590698816679152,2367224277700905151637542153457,34093708813911246154995,522274697893261446858845428,1285058432436388985455629214868030910541046,10385792145795233564399451903831288,18580588894105411372123428577357049,309522350535444721640582394,766317930942236244042668757644260468488309161348476155,231605383187432437619584750177997604350708434623639940282051967825769690737916,766317930942236244042669381567250374731203057093094653,766317930942236244042669381567250374875318245168950526,766317930942236244042668985426436622781854576873811199,766317930942236244042669381604731207516173847109741824,766317930942236244042669381607149649451213464164805889,93544669304472197759114878474321080295735264455938,470665730119673291980278516499194543196957192106869718787570478339,470665730119673291980278516499194543196957192106869718787570740484,470665730119673291980278516499194543196957192106869718786496736517,93544669304472197759114838576965037826381862972678,766317930942236244042668757624916179508813217676111111,93544669304472197759114838576965037826381863234824,766317930942236244042669381604730617220363488404090121,93544669304472197759114871220766162607959142411530,766317930942236244042668757644258992622647287156026635,93544669304472197759114838576965037817585233145100,766317930942236244042668757622497589801653832858053901,766317930942236244042668985426435146952232497232719118,421287737822117265058449761155971579583246381144410075493709262095,628634167622509072027155558047302179365137611809796661575873899792,628634167622509072027155558047302179276002302203646322707536981265,421287737822117265058449897301487111430558468781337650154435128594,6277676490278799311206190801868254849914734703947241401619,3451189148238784635358821558699242886419375078892622649222908875681044,421287737822117265058449897304147514652292495744616412115205270805,470665730119673291980278516521129482425285445248497688111485594902,76737569289857064456439887456864798499106377497771036407409943,5149771101163594318046458331523499453359415349111147558245673682775320,705972881816605756008439109596920297315936681883598231904121892121,57052578247684433581050851822845533956469697738534985914690842,28272141502372123732859466574462554620564250230835798401610030447588191515,628634167622509072027155558047302179246295368038526255975124348188,421287737822117265058449897301487111430558468781481776340580347165,3451189148238784635358821558693795046046884922533084527313529953234206,231605383187432437619584714253190474036966497644989269170293469060368981077280,28272141502372123732859466574462587287671150092664071516140560329076550945,421287737822117265058449897301487111430558469666781365692493606178,421287737822117265058449897296171092061648147667273820652302150947,5675490061173031794042465125665917131609337984755384831273906301775140,628634167622509072027155558047302179365125522551726616073693211941,470665730119673291980278516479255960832540733647393749266195754279,28272141502372123732859462919147272994528184330526919947647586207621590312,510157839495382236991997776875918657331308947724861654924325203241,579269030902872890762506482570579230019483087565007397185347562794,246086461770799287398821202600534677188581741394328428443302900191672097975595,5823977114272160704720102414354287527684740737619161584937990381022508,10127496851972735812275999824790842979971422119181595618605,86178330299878632325248914745961198652237751130904437145054510,4745371901156334721126453105218204991226320076903891354045861562592559,510157839495382236991997776898515533259652517564136291958474255664,130089346144045516719658412369343649590618891496753,192982786982122999247514955341579818125107523907170597769419080519247330202834570414927165,11748971755482425374837820057549741454783614820097687355647834829816837558558804687981705817500991,340178136221230596750775236366858676854284658977136818871820113325819234790723,146896894968793071845748444816874810692,170159439530814513534167307791238180165,127611729563191437644693633708683570502,163510622254010376702751543454636977480,127621060660204453215350142267950116181,42187652884605072040086666276025570358127446443859037709710791010727931223,91354825628434349714041193250822181683243991969116,2297839181092961383601331023198,86780932066475753678577150533996807258834864978400967425568099,231605383187432437619584750177997381256133529074745709720594243311576298728804,2535602256783869521033714216295,54642171181295948167737908682062001702617752269536357932871017,421287737822117265058449902749994937574825477907612117277254397420,2608795791721446682939826735025899185009062393577977326765125015203797895512993267,10259388261059091896860713845989387382437195252,6991157208692061478717899689452033283225188976221932314371661064887333698956792275839276699974890496830746111]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 51413084709349225425258992625972462482189510271196050853673446973847701842677083167071315682279040378011078591882574680960691032719163923600192673302532550470517167525731328194816124980514143902995142894553239940687679349781540668981699788836615520672328416923398899653867178758551879017500056896452876364766951323595238605417896116823889672411755002815945308449408551326974610705063543504760736118866381495323329736185622618667200650385343778259311369955930093696135035473424771232052854080884161783235797251175311770821277839987211853658866026916209275025244130549951711194286611724384071221090813063443583483517692822072847055750202856140984863566873784960739482808681644779159015245460538706203536737251515297953090292753820296209608739397329078033883465971768803217258561326550576319992497865015926584957365204441833207975913477343346463714384139466093460053508226029865303820031093674424501073911295318884542478092848210656487038189969303440009962947031422674790497695964248779108593259494881099202125803156951865909371696984054898031165717783440967565753556891073431403963228989726235538723954295047702309161733481966974388418526750700213618809623609333698192422953084897656060010261677882815341876767894895882380281386756848258768200849437876262886508814614890172609569092364765463250038341680675350091964346888757506023351410992810104911367606408214968565325785370074018577544340228346017257289778768502985775188898668776123518622860581577615614440134131385327394394846256378680082858232474970300542213998557517331448771670582686046341536472434136030292253749561201414023326983702397776044118239691592384829291209315417252548128036643625514507931390358709465263836066395747083351044819011508177897552124717139248923881556452103457930590274703820580387003013727973390416068719436787521563094939259953456304154322128840856187734316242262763043926774917587127304796134844063029104378276471606969404409632359584960449207992593036494558496284120914376886468327306407129440752275206390877273812244549092560344945108038428173114803957979015971706185720084116711627955940829362474535000802458037315606283584098352523644493816204319764045082156304150869548105121874218687764729600913706786388852898366140755352056679377164648695873292941987324428142755145236715814327611645573900171877851301126107227038694618918904056853147140597005073398178500096040881612356750372130862258776917364868049114959304745869691837244482211908511377325383200813154091363269447028924159598640853105570118976825023155427098927955608820289454914190474979028706428017606853457742998768495124639556489138052616182933842853682992654933698109514654090817809232482147127829491836101564889363267946069067306032365403351364077904822234224314495836688129329190982143960154523466692165842675263146541004282072890556432801402527813626544528572600529627088079000999274358546259272606565094078316933463510681020518823039847482656210024013883958248869855135626569677193727643677798345056619051378967487433522682224832034665196805824712650232881719601577225628322168191224111586464966820406819492833653717585640528767798532653073051139926415800023634109165952913773522461989270107973648363107968154187997388832269392811052242463590320431913896354617476740576239858135779853023671716001757591159148916549319416511936701405251605967902248022275849716625)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2297888751922082545584111922803,170160007596745785438565926647235620469,15577890950852574271802042950495863,379971064951446138357325154019022590823209408072875177757525634591505248726662,1393964740505938774017878806535055207313034,57052578247684433581050851822845533956469697738534987525303947,1393964742047491060968185275242673279610508,1393964742534457083733076958854403825086093,11419027014706078828047184791113466017313894033,19797899936848342291484760625655447,3451284593328382296355523104565493952807341851373058503404811258343065,1377620553394256291543318514600877785886367,92451130262393450290341799060920493365978625748640,411052636774753270959320741,766317930942236244042669351915926944653174675770093222,93544669304472197759114838579621495100176837029543,11419353687772327221542811762227100738349084328,736405378715251183514381747283717840674703543900319401,421287737822117265058449848276898548090539354055561107494681882367,51427633054704313552667179015840847888988628951255621418528696,421295170793304362397627936857366322959951273097813022341096976360,11151701216499413012370858687776190381317697520,6204290328156666227376946226528033255891565748932684296177,28272640320624634566749127137161583965700015489038611350448370541661040639]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 215954346217038223883174180219442748367925882783630310395981146794341623908287050479041476123585402803280756074761427507933348921195674293989695091758517012723552137465191359901180997491242409178583751109154224122430905731977556700547546676903912776807201522492862394506607274784133592734479928698239812921994491170809128286840595409021857547344226700251609555871937192244509516379400479143791840506642804900802530675702817204339196168939246299272442273401295702547694846293488744480291625396864370800464433962280130309509449526026062990941851133578336453698972237554317781835424935569496822360124843187090134331820908829076640100254026903239796190145170229800443353652626807468296924601724897304714994065854934232058833944846572552904944549483788594452686398004764696643679476642148251201757502939887570057569051843830188992947304232109584435931900584974076273686675649214468704860357579233197094303628162713212217682379330795832959511817248358074187201295384557768876944508050429377455495468643540836673075706161509757516560570199494386581909945415643666935587536299783114609685242455711114534274658659356197027619678517236540474272390135493891558340747779251477025557624796912590574933170004641051311294013867065379258051605098502913923528696840967652715642091528641727414906973223057792494523671496079148177138336145630454364466772141101922699711856753126965887595669516510347095357782614408183608570696931740429454061904295754629938920261086746418749575364275864313665935740127948167244257372857998430203079990940060642658756036456900866522636158866574607071199402978480963635737506062063820031521065771086810458193544328878690364899800922200103728153405360784161431107727922743583716260221908470881539028351094046374931069266145410837991364055667683821987901879712179828609438428439933072439425576368681102236034899824283819525688925093924713927100615833262804553825807881751473597487999796151906830815016563625754173027897106135526485509433866425211094834818656292282361774998530994844617219096801325618150870765333099237233483440030563228730164672353142165779310228439314965042855618577459499733162201437495219098116858609670328261711942535657628064323658391927049095399769002014718933566158524583468789310704472252919464031233369180594289280112868379481372787878451783136534275664466670373084346310654686673867850416295313318380336245922268957842407077361616634422135815279319765265147066685521722513493326185523215870076888997797859892312302903253040862376259043383076882356047560612994138473228658867664924450219974987745310006887055652200373541271739442003790366488248285552839147368071040419619504162047175276015660275212900435176385229649407174699355783503433093390988810075887337017087959647262079444132369064104111212539130706600996050244189548719369281467802434680721106809593758460449511980546106205294410644897530482863867427608350589)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [4179213021146171285438445788352639247976285683832821032453535804797084,93546319575951772190214203325520421726028894744734,93546319733844784445822251298983812061039676010784,93547211807208868636628036051026667746766246293814,15543226269498576699605195822254843471013469187078380994060844526200111873787458892287]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2046340525747761673284862988518785135395329889337966803791746799465790698868573067433983183755542165959086556515827977177723665869557462637195762583671417141681034855442137973825762837792585462385355161409920611822542935059697855455738207932030772474080395507145326937486019028804555702861310895206283983270488655975051092114034840649869330632930664093087021598602871408300522777468595092450497638078800716949914643913900814003628168592910684596490309420206571621788803415663686931143111807673317727469807812955619508173860343401550471730088139171163498863591210122062706715990802401655291992632619989729100555176231266780364376246841467774296696421072750177112466992400633202354002160446396295787160189978438553061234606580990288864826177825459473626843636774046033281432252960624719753440177294859844207703360901133496307313851195638196778045317437214358836686658658963281370376316846067991454841440074606686282087349946878329488607399659971703522905439709785692591799699471785067759831267377199381850193861763937048608823677554333604390195730817819372786320413305148949429560022483794158025838573947438357146211768032876622990481370905645271979487937782161136838424085972564341460167839922057733126289212064079580266023674894057473975885738165172240422661074445779025905909233749823412286272927709050425628290194745505181672862408466308058154557111925841798208520127504731437932559733241476267783499002730625005596895639475714338376033259975018007089362195678089965771120385063810853001180783403346305329101862263334837805617231118612314241207819398043573297327234154144569427719718621860522275650360858117404847680638093637414428645761462254618842503606197783787494019261921332785013160532587276009658107646214361361737576929112190151933926778260146034427825286233270070047959083661814317716304400697000134087219346863260286289829033259555116433496606051209190145260347767476869416191403921209401505582097828361681793442725364188076628408161733821463894246961065645290794688041115291195920711091170250148587857390579983299956517879841649030303802248271945101481899051118601494889146961115579206465727682998258936455974594583852557494379967526734260862573699916137917193083898158116456640653557091955147374905341144639117138480907923489837875560779135068264263080325427433657237128146329380868422877872218395321846273052065701041766906444194394959281708542206387214348915874153362687858826482464361216673835328800251448473039811730042191687956190559828212680169514832921452301810828133379662471021656267853526276095316223645647737868398059479358333824240690784762974299608506843510714461078003468393372299278087279911380203090395498126425593636667743744490852935302902570473323154929368862345981602305370742949178484448282194145960688451921555384281568852055257854422000435740301780718494923515635540737936635019337088399144724334124)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [11419228463861300316188257240371565847647269385,11419027014706078828016961055327289929240589084,93547167004269316353893581677649694023127447548819,43734762904072845080023530270301729923650216546324376554710818576543953831,2379230188536017665277715166413819279614702516608981314496429383764701769132730875232552906277955345810705646415649819330310518518717,113745582667723857738673791213839024999849039325207858646065678063606625811139774377877681541634503679]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 527264130107164927306837015678421496949351302861201983659924389973020609778275013118345684132373147458229252222264758635340496270905260373831664676586000637560565383275532734671693203508128852864466035938337597236010494197198530263003636385156192227042750473895046848704313245687459418761759527925827794415592508825738410927376163177758098333626963889560072695962894496265669062876062684510431224225026715430994937442654713650864516064495066979796499371231473654576452855569160103327994770778626671680099359039505646895759065469167698073280966390874388206764383770414718685773076855575640953137048001167013529210963563837936641153301906445158269491774148419077701841957883085727471782241388601384491534295856085224901740683911654752109462796718864156037158583828375543984828660690908864940459920966131852866277408416091318921045463013983439380097571230107515579741536703883422080209177142165332401176454781225076120707552482153307591638474737436450743015590088823254359261194596678959786764280017242032538208703007612307632834346297099279840974121271258108862544524823771847203657912990648682334630042503140129887740074387798404555159567402085945394328844405470064957229815510347691683038799541977780426975518713869499917267068324419195710740005969128345606106465786011072394535219614017223654047399545270472790429838296293925624433047202796222705431453162543726151366047821833715195193819684127674793961830218365246071906745158732138728155664748517128564973829340804186236907045149143045831692208841186725925297875072666271285341245363172421909209120873479737625358657861761909884269531344732899296784372756949536832150657289224882541085708871766510789576293261677039373432791375205711007372392389368049450140463697488671520541248781193895096030803893296687488584839922116203308770813356995014625073241424421974053813064864933467779103504375069400338670821036133272150309718830106947301931901908610349777485380053433507489047869814188003149879224264334875882537062710405702708162627173653641029917262878705579649730022902537090647349236958902503449678196237808434705387756389093114538254595712517343640686888095255217260691674989820139043370799226025361739970577032078472776015319165708542676096399971367792437794412031344465440935841675810690701981901172564737434197680832429445007653834693051021156303046083428064598137054476687790300900867906948432618839243412866950107108741262802424816701720787983441868369413690731605114996468023127096518876175885616655749599233192934983586004878326834151494704380880027906591897721902090351056709811197692089550338587403093086641850756506158232429386367417164245305504110478678043779160663801976800063133832250904880971224021818097863989854399276855201972789037058302112709757252977880)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [766338392098974239571096221121440180911834470997210188,766338392098974239571096221120231255092219841822504179,766338392098974239571096221074292073946863933183669631,1747931053441050257870684534553367306127913334331702914928986602264693961441045467325228266887,29420117869631890242734440556712935415650057921084173995236241411679924930494107603992127358373453548985130187557729162900991]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 104441145133680985444518040715243735104875641649665421840298648304821350445111482983504011724942190481000995095111919181735345502687418955950320230080293196636568041697418175914604675544079838189586075596494818893515781283078894875072982192181441438249458961009104315808667627983680713602009887379423540293232777254200366872252632182564132929373394345770188993251039937308814527832895808709244392087231775274006689201809490269051292951275012260102519048447455882401456785997033144839110612290618346870850272450643539757927444762897621937959802066624979425148734567417071327685920936314398049828301346247968960073963964973133712199916745532817499207807330546978589332212727763466583165251033356684713011326973652494406040232432998026601449726097636415421518776841021720585051273166594672778665805025241613834399687559036692688351984849343712810231879289011681457402435411579228862400360183135694485286155111976430326739395675378933960814175568265283287809868294121402166491333216083824854395724155291930240779442945868111801981710379177118426077089326108542632868565429553724544603299667991612517976352983084974591067704430674428632927620079693823857104621876530361687884072138160521837729456726481189530763474413486085330275012126170982963680508328295503353047165697609528300750134023658733495149697601044317056643190930698913385324362599269775784151639867169387998854641610417823649568069548230076659110883184489591004733273538679400196638504912284831106955271116136849533927555645209834203367816751014998473239072574830522019201093652137227846787847388422011421609351353920300939302717723774720722724358703117945043794728939662950506362474544247605672444000018650907807843539255654974415548174063278956900386590683668202998688487995810648268554077257848945472576419264594720485327710511990276044530258846552572911352064946581210870849605974203261585367167065971588433220379530200175470459636245857906462115398798332344073633160520503250236791278904632401230651634921246701364933155182482657288247869377023239134500614159765688805280235629309292983468858656540638619552841669642336582946475235544232486163053458826504760791837362702992164843639746108472611564850617270380449585077000049203414019357973749153583731287209739622991828192604438786602469933720935075671541549945685390248625424656248777302862885653287494504583574910986652183706087797692838891210752661186326205483424443972742710098075071396679842752062944026718342510192677222911515933186145332733851423182668585470093720876266499247618415362836316777314016749282864432138705666434084874900367968604621668412671848670380731378159019194173940914684417932138982389680860392331613193660043532537936226659868061907273276988212364)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [93547167004269316353893581670418408216646717978288,170161711487537727472374174842152302257,93547167004269316353893604653585946662437852722868,51428099029130804302450943271193400321118581133152853863085931,6459164096049126642215992794460384938664802782457231600416384119066912692487122000482645628972361281137948526,508512336311281797830187928353492499123049669684464492282304935821,679644808899466459333959602683978057329764647042334361432843827086,1551772674055822628668537171617201852659600,21156292831703414089644483459377783487842115031572712385244728892574864754929915681513955527817505396055852983211329178974207]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 13885322229035532076190011316010685813259699180848718038195763370882144686294271116695973966704387739860253635538098535508723972094085221274891420851987527387350416441654730742320069115802149356692242819767859574089590445765476514283983425878847854766495126561966251763108059366819978413632347271336351397085264725900493805344108891326964483598817591010130988757979089281437441941566382663453254833715834811976024881093680245262488766828613333243529301765072941405418234850494780181696751777011942892538589918033792659109151076563026453712294267395957605339429920717738694892773215569191464104617295413074028752743540851402185675513699837753302826640139894125414333024063256051215924314896155495394773179369529124008399258869434697433968911310805667434429516617561386577982175462926140724616836473390856007868969494190703388310424469614836125453152311622055815870972598461239183468797652907233747380675735155156873646808586467574239450912139550345953446345127294061691356587993563780441802827852948424677644346250648566747678626434854060831976701693562459627032817077431433405983091403389062250068233468463954465283940255104107324848573748896817291605168565129692235679452210902700239205090830720516986388788413328909290611526575141426004043265912905478813421328580266840599202816080211406209313105624387300107756291190874795539713341326881686239158056134879724443644730291094206803986524539122378733217032466303902614802785005730533948555813439253746087472313555786226706585149466091373475110107858345637693113199108445319100632241722440930214298319271550034955925325766000320435926162112038911759454191541919498133570148625681703004880206341907890875774036636278952091770547893949441776650974241204689861231783101021896335269636638651087862005611254040556887878133613065226240880489939050839681255694585320715368091819558956729944488159880752996829678361336364672024869628073969599297187049528778718457024165390417836107501559666986659719933492744091334985245906460240594963431027713417299449558254064584129318595696319934437056792490781445315911742992663051280239902188998448554207876559531823608394527101313499197530064255635178993423486528037194401748858222909857602332730785082068275602659377701688540482718485133646219600819115893567576023184432978798012506042071187494274275238853927804008540100284789003120527605708044233156474467280065207870413004931149653623001772019615832770664400690495044901871939693327659119621626452112657460021149970016151728826871048109029354740296403928670938392803274966953326194291895076048926172203983004059822352071508358060813327128161495037327516708623106527720610904697589122341379560846928583513327439968121300535763288669017449901410561355053366669422081469469515343994702612)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1393924196131113138185662606015280452647413]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 502 s20 14336 (Replay.Compact.unpack 502 14336 2038272639675437799936483611525685646574631014452531448145512258299339083734564018166072548256159332985749687464329394198420249181361664426686340835846156826662415160075035641036102590692023394106153257033390519633347976506282613450810268073061665235832833349097256992835677146985778768399425642035204601481508308389155189678857730444503558878002008322134785329081473968084565862560879163735424943580797568630167723819538607645299442756518208838801354250071965224313751478484717151218668171441465032093401125036247057423677944673404081386210060714173290813364791876430724978879363472201724548784017706765957355343839583918833038684866928927245963715472954251162870026704722054142808238138294468472901450734215500705128393470411626704270830941184794332778739556015827947749817323567832782223329614477517856932772171409281853741710394166123309202592375774726101572821320104338555557553242449863370494951726918123411898908224524767996804352143071714582067220796172723791196937445366290060841019795222295431265530499400691094777234079687030721992740557561647033209873525928824889879556500858354648643884806201110926490725786539721753780137589651201016944204982112194754520824387336082425418162284964648809452151422516862632055545200264734404165756167505845245401890034702629320407763401485103357715277307121489644499267043094597265115780190886908655785860801486344335777808986272489958527160518589242217308303451784450534355283862630081200151030906751562497659299840106349359735446936585166638659563372146540166542175257862942641515167351243682628323768011852409623929371141800066370015852339311487801251917377636540593588653785105536664764234157098430332612114292009392212277446804018236544185136726802163780076836895493535459761430140738310700594588675048709388915166739097983321863023463638217658801139247938544866504684944451785280476472185343264538053290424476113805569144911748323394948866481528878919718233876523353804311318051126895578774260800235264711203504046102712103717438956903198103072767261250172160181927107010441642720114208760366875622629273032947721810535924742740657208394819297188559222709525858928888813891902588492551581452868458967226618357693663572140752575840776183277377564657191847742275956138739418838294620530135510963217351850739773609855925765159890977232793649634499165941273537248647589496450946263396155254438458899942428630942825252171292552449422816261185378972468300555384705829153874971386229307756103418988015522242700185514703200172409463636820249514240041147204583164656960685679693471954351990016525251776717610602599155991575559983349763642628394374802330607475761099782458004305555471692803778350208583070559437022712456694128058)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430841143854647028449655164394829361108608096872638764285952 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))) 14837
  rw [show get s21 14837 = 115792089237316195430841143854647028449655164394829361108608096872638764285952 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have choices : ∀ i : Nat, (115792089237316195430841143854647028449655164394829361108608096872638764285952 : Nat).testBit i → i=29 ∨ i=40 ∨ i=45 ∨ i=64 ∨ i=156 ∨ i=183 ∨ i=187 ∨ i=189 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430841143854647028449655164394829361108608096872638764285952 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430841143854647028449655164394829361108608096872638764285952 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430841143854647028449655164394829361108608096872638764285952 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=45 ∨ i.val=64 ∨ i.val=156 ∨ i.val=183 ∨ i.val=187 ∨ i.val=189 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
