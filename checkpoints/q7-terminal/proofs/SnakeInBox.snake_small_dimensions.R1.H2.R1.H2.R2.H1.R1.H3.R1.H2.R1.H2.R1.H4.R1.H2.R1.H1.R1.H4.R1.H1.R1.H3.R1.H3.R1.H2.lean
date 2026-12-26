import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719172731011))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7231862348606289805445) (.fork (leaf 39033266823171) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 79791760605864921497911300))) (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 110511187370117) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 7379454313395251101828) (.fork (leaf 41232558546947) (leaf 41232692764675))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635)))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 81000833945388945089052676))) (.fork (.fork (leaf 86321394720901) (leaf 95118293082253)) (.fork (leaf 95118293049477) (leaf 112711552835717))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 112711552966797) (.fork (leaf 7527046280383705464964) (leaf 1171471))) (.fork (.fork (leaf 25840603766799) (leaf 81605370723237347941498886)) (.fork (leaf 96217938927759) (leaf 7600770206283894702214)))) (.fork (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 44533509398543))) (.fork (.fork (leaf 114908697059469) (leaf 97316511015049)) (.fork (leaf 114908697059465) (leaf 114909770817679))))) (.fork (.fork (.fork (leaf 7674638247921714299016) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 12645793161219) (leaf 14844816416771)))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 116008477155459))) (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 98416693764227) (leaf 116008879808643))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 29138736029715))) (.fork (.fork (leaf 46732801122323) (leaf 29139004497941)) (.fork (leaf 29138736029701) (leaf 46732801155093)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 86321931657363) (leaf 99516071190675))) (.fork (.fork (leaf 117108257235091) (leaf 117108525670547)) (.fork (leaf 86321931657349) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117))) (.fork (.fork (leaf 117108525670533) (leaf 1237015)) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)))) (.fork (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118208171548823) (leaf 118209782161559))) (.fork (.fork (leaf 100615985488019) (leaf 118209782145171)) (.fork (leaf 118209782210711) (leaf 7895918115861830975622))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1253401) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 88520954929301)) (.fork (leaf 101715094462613) (leaf 119307280507029)))) (.fork (.fork (leaf 101715631349911) (.fork (leaf 119307817394327) (leaf 101715094462601))) (.fork (.fork (leaf 119309428007063) (leaf 101715094446217)) (.fork (leaf 101715631349897) (leaf 119309428072601))))) (.fork (.fork (.fork (leaf 7969714099905612644488) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 17044376608787)))) (.fork (.fork (.fork (leaf 50029859676187) (leaf 85232590957988797898440714)) (.fork (leaf 87421711769747) (leaf 102815008792731))) (.fork (.fork (leaf 102814874558611) (leaf 120409073885339)) (.fork (leaf 102815008776339) (leaf 120409073901723))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 120409073868947) (.fork (leaf 1286173) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 88521223397517) (leaf 103914654638235)) (.fork (leaf 121506840682651) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (.fork (leaf 121508719730843) (leaf 88521223348365)) (.fork (leaf 121506840682637) (leaf 6936696433977169445004))))) (.fork (.fork (.fork (leaf 8117288054694580748428) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724))) (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)))) (.fork (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 122606352326807) (leaf 122608365609119))) (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122606218043535) (leaf 7010483411371519295630))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 1318945))) (.fork (.fork (leaf 53328528793629) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 35736342749201)))) (.fork (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 88521357631641)) (.fork (leaf 88521357631633) (leaf 88521357598865))))) (.fork (.fork (.fork (leaf 88521223381137) (.fork (leaf 8265006124671624741008) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 124805644050563)) (.fork (leaf 94019452690563) (leaf 124805778268291)))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 29140078338083) (leaf 55528894275619))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528894275589) (leaf 99517413499043))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125905692565667) (.fork (leaf 99517413499013) (leaf 125905692565637))) (.fork (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906)) (.fork (leaf 8412526037914533249156) (leaf 8412526040113757855876)))) (.fork (.fork (leaf 100617059360931) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (.fork (leaf 8486285992611741450374) (leaf 1400875)) (.fork (leaf 25841543503907) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 102816082665643) (.fork (leaf 102815948431523) (leaf 129205167038635))) (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 129205167022243) (leaf 8633859947400709554314)))) (.fork (.fork (.fork (leaf 1417261) (leaf 59926672416805)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 97318390292645) (leaf 103915728511147))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 97318390292621) (.fork (leaf 103915460059301) (leaf 95119232770189))) (.fork (.fork (leaf 130304812884139) (leaf 103915728511141)) (.fork (leaf 103915460010125) (leaf 8707709976289488486540)))) (.fork (.fork (leaf 8707709974640019669132) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (.fork (leaf 61026184060943) (leaf 61026049810447)) (.fork (leaf 91277957943850287122169870) (leaf 97318524510375))))) (.fork (.fork (.fork (leaf 96218744414351) (.fork (leaf 131403384971431) (leaf 7010555477762724118670))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 1450033)))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416622097) (leaf 35737416605713))) (.fork (.fork (leaf 132503030849709) (leaf 132503030849681)) (.fork (leaf 132503030833297) (leaf 7084346957107568115856))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1466419) (.fork (leaf 63225475784739) (leaf 63225475784723))) (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945683) (leaf 133603213631667)))) (.fork (.fork (leaf 133602945163427) (.fork (leaf 133602945163411) (leaf 133603213598883))) (.fork (.fork (leaf 133603213598867) (leaf 1482805)) (.fork (leaf 29140480991253) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025196665124454420))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 101716973625493)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)))) (.fork (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857885867424645268) (leaf 1499191))) (.fork (.fork (leaf 101717107859607) (leaf 105015642742935)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076653869361651925142) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))) (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 66524279119897) (.fork (leaf 66524816023577) (leaf 101717107974297))) (.fork (.fork (leaf 136901614297269) (leaf 136901614297241)) (.fork (leaf 9150449853405299277976) (leaf 1531963))))) (.fork (.fork (.fork (leaf 103916399583387) (.fork (leaf 105015911211163) (leaf 7010609527555859234970))) (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)))) (.fork (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 35738221977645) (leaf 68723839311925))) (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 68723570810909) (leaf 103916399665325))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103916399665309) (.fork (leaf 139100906021045) (leaf 103916399599773))) (.fork (.fork (leaf 139100906021037) (leaf 139100906021021)) (.fork (leaf 103915996946589) (leaf 139100905906333)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 69823216607263)) (.fork (leaf 105015911309487) (leaf 105015911309471))))) (.fork (.fork (.fork (leaf 140200551866551) (.fork (leaf 105015911243935) (leaf 140200551866527))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 140200551768223)))) (.fork (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704))) (.fork (.fork (leaf 96718788228420168508112928) (leaf 1613893)) (.fork (leaf 55531042086981) (leaf 97926090784102505085681668))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 125908377215173))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236)) (.fork (leaf 8412670172895966150788) (leaf 70))))) (.fork (.fork (.fork (leaf 198) (.fork (leaf 5839069255) (leaf 6912811079))) (.fork (.fork (leaf 4899528711) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)))) (.fork (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (leaf 15503909063))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57729259987013) (.fork (leaf 57729796874311) (leaf 44535120453641))) (.fork (.fork (leaf 114912455614661) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 119311039013063)))) (.fork (.fork (leaf 114912455614601) (.fork (leaf 128107668906183) (leaf 119310502125705))) (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202))))) (.fork (.fork (.fork (leaf 6107537483) (.fork (leaf 7181279307) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772377291)))) (.fork (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 51132727140427))) (.fork (.fork (leaf 59928820162635) (leaf 42336231399437)) (.fork (leaf 59929625469003) (leaf 51132458688525))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114912724082885) (.fork (leaf 121510062301387) (leaf 121509793849541))) (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485)))) (.fork (.fork (leaf 130305886871693) (.fork (leaf 8707854109071898083468) (leaf 44535523139655))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 1712209))))) (.fork (.fork (.fork (leaf 53331750395921) (.fork (leaf 101553901283135817486237712) (leaf 132505178579145))) (.fork (.fork (leaf 132505178579089) (leaf 132505178546321)) (.fork (leaf 8265082710607389065360) (leaf 102157552558725185994768402)))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361377491))) (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (leaf 1744981))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 48933972254741) (.fork (leaf 51132995510293) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974726246480931749908) (leaf 121510330785989)) (.fork (leaf 121510599237829) (leaf 134704738771141)))) (.fork (.fork (leaf 134705007206597) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))))) (.fork (.fork (.fork (leaf 1761367) (.fork (leaf 48934106488855) (leaf 119311441748167))) (.fork (.fork (leaf 122610110881991) (leaf 135804250415303)) (.fork (leaf 119311441649815) (leaf 122609976631495)))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 135804116066455) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 66526963769431) (leaf 53332287348761))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526426882073) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 66526963769369)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043033))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136903761928345))))) (.fork (.fork (.fork (leaf 9150593986187843240136) (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088))) (.fork (.fork (leaf 9150593986187708924056) (leaf 1794139)) (.fork (leaf 122610379350219) (leaf 121510733439179)))) (.fork (.fork (leaf 121510733373595) (.fork (leaf 122610245066955) (leaf 122610245001371))) (.fork (.fork (leaf 120410684874907) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 53332555817045))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725987057755) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)))) (.fork (.fork (leaf 139103053766869) (.fork (leaf 121510733455517) (leaf 139103053766813))) (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (leaf 9298167940976811344076))))) (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 69825498701915) (leaf 69825498701911))) (.fork (.fork (leaf 69825498701855) (leaf 140202699612375)) (.fork (leaf 122610245099679) (leaf 140202699612319)))) (.fork (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118))) (.fork (.fork (leaf 9371954918370892693662) (leaf 53332690051161)) (.fork (leaf 53332555800609) (leaf 106390194929471084095537184))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 1859683) (leaf 106993846205060452603936802)) (.fork (leaf 133606166798563) (leaf 133606435234019)))) (.fork (.fork (leaf 133606032564387) (.fork (leaf 133606435250403) (leaf 133606435217571))) (.fork (.fork (leaf 8634112179769926238370) (leaf 107598678076773038304280612)) (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596))))) (.fork (.fork (.fork (leaf 128108474425541) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (.fork (leaf 134705812644037) (leaf 134706081079493)) (.fork (leaf 134706081079461) (leaf 9003074085041039229124)))) (.fork (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003074085041038983332) (leaf 61029942616135))) (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 127008828350631) (leaf 135805726941383))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407143297191) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 66527500755045) (leaf 66527500738633)) (.fork (leaf 108807456308923179341512744) (leaf 108807751488355205487591464)))) (.fork (.fork (leaf 132506789404901) (.fork (leaf 136904835916005) (leaf 136905372803303))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 9150634525732254580904) (.fork (leaf 61030211084363) (leaf 130307900334283))) (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 138004750229707) (leaf 131407411765419)))) (.fork (.fork (.fork (leaf 129207851638955) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 68726792478821))) (.fork (.fork (leaf 68726792478765) (leaf 68726792429645)) (.fork (leaf 68726792429613) (leaf 59930162339885))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68726792233005) (.fork (leaf 110016382146554406048989228) (leaf 132507057873125))) (.fork (.fork (leaf 139104396091627) (leaf 132507057873069)) (.fork (leaf 132507057823949) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 139104127590573) (leaf 9298240007368016167116)) (.fork (leaf 9298226494919463764140) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826438324327) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 132507192090855) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 140203907735783)))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773452463) (leaf 9372022478413690945710))) (.fork (.fork (leaf 141303419363565) (leaf 141303419363561)) (.fork (leaf 141303419363537) (leaf 141303419363505))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303419347153) (.fork (leaf 141303419314385) (leaf 141303419117745))) (.fork (.fork (leaf 8892402629997261095088) (leaf 114)) (.fork (leaf 242) (leaf 7986913395)))) (.fork (.fork (leaf 8255348851) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))))) (.fork (.fork (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)) (.fork (leaf 16846332147) (leaf 16443662563)))) (.fork (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (leaf 66528306159717)))) (.fork (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269))) (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (leaf 64329148571701))))) (.fork (.fork (.fork (leaf 64329148440629) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181)))) (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 9298276040562678857908))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 69826975260775))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69826975260759) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751)))) (.fork (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 141303956283625))))) (.fork (.fork (.fork (leaf 141303956283609) (.fork (leaf 141303956185305) (leaf 9187586568371679461560))) (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443)))) (.fork (.fork (.fork (leaf 69827243696235) (leaf 69827243696187)) (.fork (leaf 139105067229371) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 138005018534075))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (leaf 9335178535360133824700)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243532351) (leaf 115457138711704186634747998))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 141304358887647))))) (.fork (.fork (.fork (leaf 9408965512754617893054) (.fork (leaf 2105473) (leaf 70927023841377))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808609)) (.fork (leaf 70927023808577) (leaf 70927023611969)))) (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889394241) (leaf 70926620958785))) (.fork (.fork (leaf 141304359002353) (leaf 141304358969585)) (.fork (leaf 141304224751857) (leaf 9482770506747171569856))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9482770506746634698944) (.fork (leaf 9482761497348356702400) (leaf 3162371))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3227907) (leaf 3252619)))) (.fork (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3293443))) (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251))))) (.fork (.fork (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3178761) (leaf 3178765)) (.fork (leaf 3326223) (leaf 3211543)))) (.fork (.fork (.fork (leaf 3227927) (leaf 3277079)) (.fork (leaf 3408153) (leaf 3490073))) (.fork (.fork (leaf 3522841) (leaf 3244315)) (.fork (leaf 3277083) (leaf 3326235))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3522845) (.fork (leaf 3359007) (leaf 3522847))) (.fork (.fork (leaf 3244331) (leaf 3391789)) (.fork (leaf 3440941) (leaf 3457325)))) (.fork (.fork (leaf 3359023) (.fork (leaf 3391797) (leaf 3424565))) (.fork (.fork (leaf 3506485) (leaf 3522869)) (.fork (leaf 3350935) (leaf 3375425))))) (.fork (.fork (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3506497))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3342661) (leaf 3162439)))) (.fork (.fork (.fork (leaf 3211591) (leaf 3293511)) (.fork (leaf 3342663) (leaf 3162443))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3293515))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3342667) (.fork (leaf 3342673) (leaf 3277139))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (leaf 3342685)))) (.fork (.fork (leaf 3318163) (.fork (leaf 3375457) (leaf 3408225))) (.fork (.fork (leaf 3440993) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3309923))))) (.fork (.fork (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3539301))) (.fork (.fork (leaf 3178857) (leaf 3211625)) (.fork (leaf 3309929) (leaf 3309933)))) (.fork (.fork (.fork (leaf 3285391) (leaf 3359091)) (.fork (leaf 3252619) (leaf 3375481))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3506553))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 67) (leaf 195))))) (.fork (.fork (.fork (leaf 1138823) (.fork (leaf 10604306462) (leaf 11274616839))) (.fork (.fork (leaf 11275395112) (leaf 11543085063)) (.fork (leaf 12886007872) (leaf 14228185172)))) (.fork (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (leaf 16912449543))) (.fork (.fork (leaf 16912539772) (leaf 17046757502)) (.fork (leaf 11274616843) (leaf 11275427880))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 11678081070) (.fork (leaf 16912572540) (leaf 17046790270))) (.fork (.fork (leaf 86871082516496) (leaf 92368640737296)) (.fork (leaf 94567664025616) (leaf 95667175669776)))) (.fork (.fork (leaf 105562780467216) (.fork (leaf 116557896908816) (leaf 123154966773776))) (.fork (.fork (leaf 125353990062096) (leaf 136349106503696)) (.fork (leaf 139647641436176) (leaf 86871619387416))))) (.fork (.fork (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (.fork (leaf 105563317338136) (leaf 10201194520)) (.fork (leaf 116558433779736) (leaf 123155503644696)))) (.fork (.fork (.fork (leaf 125354526933016) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 92369580261406))) (.fork (.fork (leaf 94568603549726) (leaf 95668115193886)) (.fork (leaf 105563719991326) (leaf 116558836432926))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123155906297886) (.fork (leaf 125354929586206) (leaf 136350046027806))) (.fork (.fork (leaf 139648580960286) (leaf 94569274638376)) (.fork (leaf 95668786282536) (leaf 105564391079976)))) (.fork (.fork (leaf 11274936360) (.fork (leaf 13892911144) (leaf 116559507521576))) (.fork (.fork (leaf 123156577386536) (leaf 125355600674856)) (.fork (leaf 131952670539816) (leaf 136350717116456))))) (.fork (.fork (.fork (leaf 138549740404776) (.fork (leaf 139649252048936) (leaf 95669054717996))) (.fork (.fork (leaf 105564659515436) (leaf 11543371820)) (.fork (leaf 123156845821996) (leaf 125355869110316)))) (.fork (.fork (.fork (leaf 136350985551916) (leaf 138550008840236)) (.fork (leaf 139649520484396) (leaf 105564793733166))) (.fork (.fork (leaf 11677589550) (leaf 116559910174766)) (.fork (leaf 123156980039726) (leaf 125356003328046))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (.fork (leaf 12885549120) (leaf 116561118134336)) (.fork (leaf 123158187999296) (leaf 125357211287616)))) (.fork (.fork (leaf 136352327729216) (.fork (leaf 138551351017536) (leaf 139650862661696))) (.fork (.fork (leaf 15033172047) (leaf 15301640271)) (.fork (leaf 16643981391) (leaf 16912449615))))) (.fork (.fork (.fork (leaf 17046683727) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 136353669906516) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 136354475212896)))) (.fork (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 136354743648356) (leaf 138553766936676))) (.fork (.fork (leaf 138554572243056) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.upC 7 0 [6, 23, 39] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [6, 5, 39] (by decide)),(m.upC 7 1 [6, 3, 23] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.upC 7 1 [6, 15, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.sepC 11 (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 15] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 27] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [10, 15, 27] (by decide)),⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.upC 11 1 [9, 3, 27] (by decide))⟩,⟨(m.upC 11 1 [15, 3, 27] (by decide)),(m.upC 11 1 [15, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),⟨(m.sepC 13 (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 15, 5] (by decide)),(m.upC 13 1 [12, 15, 29] (by decide))⟩,⟨(m.upC 13 1 [12, 15, 45] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 1 [12, 9, 29] (by decide)),⟨(m.upC 13 1 [12, 5, 29] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 29, 45] (by decide)),(m.upC 13 1 [15, 9, 5] (by decide))⟩,⟨(m.upC 13 1 [15, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 46] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)),⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [13, 11, 7] (by decide)),⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 17] (by decide)),(m.upC 21 1 [20, 23, 29] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 21 1 [20, 23, 5] (by decide)),⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [23, 17, 29] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨⟨(m.upC 22 0 [23, 6, 54] (by decide)),(m.upC 22 0 [20, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)),⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.sepC 24 (by decide)),⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.upC 25 0 [24, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩,⟨⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.upC 26 1 [30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)),⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 29 1 [28, 25, 13] (by decide)),⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 13] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩⟩⟩,⟨⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 42] (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 0 [37, 44] (by decide)),⟨(m.upC 36 0 [37, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [37, 47, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 41 0 [43, 33, 9] (by decide)),⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [43, 45, 33] (by decide)),(m.upC 41 1 [43, 33, 57] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 1 [45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 42 (by decide)),⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.sepC 48 (by decide)),(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩,⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)),⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [51, 57, 33] (by decide)),(m.upC 49 1 [53, 57, 33] (by decide))⟩,⟨(m.upC 49 1 [53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [52, 50, 62] (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩,⟨(m.upC 55 1 [54, 63, 39] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)),⟨(m.upC 55 1 [51, 63, 39] (by decide)),(m.upC 55 1 [63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩,⟨⟨(m.sepC 59 (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [57, 63, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [57, 63, 43] (by decide)),⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 61 (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.sepC 62 (by decide)),⟨(m.upC 62 0 [60, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),(m.bitC 10 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 10 2 (by decide)),(m.bitC 10 3 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),(m.bitC 11 4 (by decide))⟩⟩,⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 12 2 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 13 5 (by decide)),⟨(m.bitC 14 0 (by decide)),(m.bitC 14 5 (by decide))⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 22 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩,⟨⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 4 (by decide))⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 39 5 (by decide)),(m.bitC 40 3 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 45 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 4 (by decide)),⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩,⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 1 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 49 5 (by decide))⟩⟩,⟨⟨(m.bitC 51 0 (by decide)),(m.bitC 51 1 (by decide))⟩,⟨(m.bitC 51 4 (by decide)),(m.bitC 53 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 56 0 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 4 1 (by decide)),⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩,⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩,⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 31 0 (by decide)),⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 19 0 (by decide)),⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 14 0 47 0 (by decide)),⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩,⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 38 0 (by decide)),⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩,⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 61 0 (by decide)),⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 31 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩,⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 22 0 59 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩,⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 59 0 (by decide)),⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,151736094461965,310099059052559,327691245096976,362875617185809,433244361363474,362876690927635,433245435105300,362878838411285,433247582588950,433251877556247,50583172648985,59379265671194,59379802542107,332092513292316,464033908625438,340889143185439,464034445496352,393666775060513,367281180872739,376077273894948,499222576205861,376077810765862,499223113076775,499224186818600,23356280873,27651248170,19596021803,23354118188,27649085485,57720213551,62015180848,53959954481,62015639602,57718050867,62013018164,230917039886390,178140479787064,459649822396473,512426380529722,442056560644155,477244156055612,459649820430397,512430675628094,477242006474815,512426378563648,24430153793,28725121090,398961164933269543421546564,58794086469,63089053766,55033827399,63089512520,63086891081,34536232497912903700555,204530908565580,239715280654413,169343313154126,239718501879887,204529832726608,459650896138321,486040249208914,486039175204947,521223547293780,450852653797461,521227842523222,486039173369943,521223545458776,21745864794,25503961180,29798928478,21206896736,408630210234900743977504865,32174977212080062009442,195736424386659,477245766996068,490440443531365,543217001664614,477245765029991,490439906529384,472846644777065,490439904563306,543216462696555,490441517404268,486042933760109,486042931925102,490440980271215,490440978436208,481642737930353,427975384820241810414702706,34536448719079703908467,244119770468468,512434432610421,525628574109814,508035312357495,543222907768952,525628572143737,244120844341370,521231601340539,521231599505532,525629647851645,552019000922238,525629646016639,516831405510784,31947657345,33021399170,31408623747,33021464708,31947067525,31946543238,31945494663,33020809352,33020285065,33019236490,26576785547,22281818252,3664450022650534889795930886285,67385331854,65774129295,65773605008,65772556433,67385397394,66310475923,66309427348,67384742037,67384217750,67383169175,60941766808,60940718233,56645750938,302267762492004626020765851,274910391472284,266113224183965,266113223659678,266113222611103,274909317206176,274909316681889,274909315633314,257312835670179,257312834621604,257308539654309,547622564827302,547622564303015,547622563254440,556418657325226,556418656276651,538822176313516,538822175264941,538817880297646,279308438048943,266113761120432,266113760596145,279307900653746,279307900129459,547623101239476,547623100190901,560817240772790,560817239724215,543220758712504,543216463745209,279309511921850,274910928015547,274910927491260,279308974526653,279308972953790,556420267086015,560818315169984,560818314645697,560818313597122,552017925607619,552013630640324,4107749085576597702,3723878398533908715133967536328,2476109802223759511185823535307,33588581533914097254983533853282515,311907879299243541086212309,23909610725211147210966,2416152792,4026765530,6174249179,36780085469,38390698207,40538181857,44833149155,4026896615,7248122089,11543089387,37853958381,38390829295,41612054769,45907022067,116561923903732,116561923379445,402469848453366,411265941475575,411266478346488,402469311058169,402469310533882,411265404080379,411265403556092,391704363136410020340699389,31289353326164871090430,33650536567599693697279,33650680682787769553152,33650680691583862575361,394124871286943072905269506,33945864629959086248195,472847183614212,481643276636421,468448598135046,481643813507335,472846644646152,481642737668361,508035851194634,503637265715468,516832481087757,516831405248782,25962752060549764190503219527389456,2525699939344351588937154597138,111947714835,25962752096817538851017276966015252,110876397846,139587144321126226558567657786004550357399794487576,114094936345,461828554846755158853521691,494455678061052546466844957,113021456672,116241895714,116243075363,301056917940763964056211749,291385511383846930658562343,228513546299462681098326313,278084965896596592349352235,291386101679666085457367341,113023684912,297423793991242605182685490,308311653576219430940381492,28042366043830084112694,229723062631056051436032311,102284431672,478750269027835068952154426,484784271504135513069195580,102285480254,232141652212086051597979967,308304126367774272855937346,113022505283,27747218134252147839301,8600633083084023788327799076557132,470277161668759962972721485,67797605706495997883648211980384342353,301055294375075096216506708,102283776342,302266581756288517379789146,3723877189608053071708579172700,70456386216624327301416111297609929053,111948763489,301056475002715806500065636,111950074213,102284038502,37634727005355653271911,284125610047548079492993385,295012731672674566863458666,270827278439754185189626220,1881880445346907620353327534445,3179184781543543384335481311600,302259054529800367040696691,34536232493505190302069,2466237713242430244858865783160,24339961177118580650671964993720697,2466273982050450724810612576635,36749283289814641971582,308303240906033336071000447,696981374102783336584288512231770889916801,3763492480381408740881655828866,302266581756288516842918275,37488324078818037895560,33650104160455031427466,2357267558304590876233798455691,308312391481982579375968652,301058836456188620449812878,70456386216624323759461067773664432530,372358007887384040822149524,115170382229,461828554846790351815905687,3783298311641415349487571767704,30830520495764186554687255288385946,30506011840789780536677421177147804,2436528362258832773967503987102,4129908215306549972306515071391,479948568225676996370370977,30506011848043778176238361639555490,101210689955,70457359891139638563532955323616924070,110873776551,3733781910583005487027845075369,116242682282,23204007592447390939370031166296492,23204007592447390939370032240038317,308312981777792938081489326,302259497341767518455140783,195868859424670205243167153,303466651661380148934578610,3723877189608053071699988222387,101209379252,3723878398533908688737902825910,3733780710070000138483015848375,459410555597551108461859258,3763492480676610742045980365243,2436495720376259463445486866876,115169989053,3773381488715303467134850044351,5709671416650001142840271284790201343992959426,30506011840789780536692826153062851,3060318349957280364977865232836,25962752021863695313052498836361670,25962752096817538850997489246409161,111947452874,86177649099,3179160593728676871368181158348,3723985993964926174641589588429,162184964378319173067663356096038965710,2079965361398698948907810525647,33650104151658132509137,2476177510334501825987165655506,110873252307,86177190356,295005647186089369313841621,2476107384224474260752938897878,305885979634683029876969944,571742174032912832430850755511723606807001,28558900526089675536221329599467994,2416716485041508486718147039707,2436488466673677744486849548764,372366714822651027402133981,3733781910583041515824864039390,116241764831,388084079850297972158829024,305895129976429694563029474,163514598081719703039442570109407990245,34831632655246777520615,3050424501049698372594478256617,111949287914,2466271563903663596975080739307,696981374102783355927101626065837685215729,83086648750900355681845256572353122803,287123632921345234632269049637967237622,691534197289090753966468613826046449029627,279811905062011152552361017997699715583]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 7322687356751209613229390633107600070849567205698620882174670310790879391471507345897043239366731507349812759944297875046294096228270357610537736122839415819760011489569638890481138367676153826849016626253736675052811748674337555138958661945008268464116694859757755478125575934144363674219260517466618314835118033580511859158776722067308348176434632050216534185005676943538713612034020151713399127663490672705479055927826451356231048059664166733402289973577224289930707857853460169993960130884931389270040458438691597584707197809008727635636357544393487074790861432436325715043027248708545053538920070949465452864820326912386199128423483717397940306619015756640768071867500293026698338790833124338546426690866266621702617469569198186496740017999833745950337031447606205619251588732606316739504910972438368021887494586560677602326496805305236877701339846284738756783305139126665193037388542095316230942782788664612422968582328759564267825681008014821329508440424336790878479275304901684289904766139180522545778881182617320504986122587688168442068880082227215086520251644386070962775675970806857211921220815663996080750294274344067017330082223976100019087487980532154113403481195883540797756100931387261921038933718674152748674349488280964454510301645739584648125471029720712072970584505228225698390941379645050249026363974339398296157518029785130483404571278847614674330293385443229696934755585394995071762736928451401632856727019274631898112140899702184463399046688651560835540551310475720536191151543308584733036804219515558379558518197349578299062897139095588403669856978908420511284738165663190630444027398603067502778011339453690058892065670438316929678333969888472006735109340653560970209281270204344029861018470223578106901492791933540229381666584419739368119852803859189156324333026552166940533621928554995860641349621099535984712496655524970760343744583552787274531325246403568946625862188297835120271718241253444965167757912804380412296420596048988640249374867613677837464205502968237618738573820980056903871629191947375243770172194792858775619352366722131688739631852343873960534995744483220120862569009733667255342422356061994953675643553850474373272601777298123692165437703174488730903160347123202327403134070026760009769159505261209581472874376414286781776164695981244472039493249907642134203760587194157203057804697709679924090904076803856519415692721101832449458662573847356246288234386787841843590226433410200121293823430486367744215699256796010141407179180888210357154603005928728147797282046219908633267066521246132079571194697908486262685443759360146083500000331917627345289715550973753660303431785148419554132201366679200662623579826684690879658712278820972308977567260331337391640963588935277841253708993472627173438343289017115434104107360080033577930015779165015568527296349844824615464491266339807549769111263114657021563245941498019189466939652376778301378480099595935270554706884867931192533192644356945485219670257908791252060902998744733290964133675412353591937497096351739989913531970411640855703701215476530153712283884140012542787133953394830209535511621505459204532030489674915090009196155936178390950851298407102403336443615758458904872757811045930104471291853991154555640441233773632242883455063056867005605109035301970665184639398811549815963347884372386020185470189537475142764301571462057750995740444503760259676401378575749403011405770874800079977156948001016160423030475056083531832250033877617432346523268606990150419919044408728994013908213640106044465622266454961492998683642018551543584758596752272499516431595883379939706366864479996715629959363105757905337627174786905108411122523847110893257971931051067503943610672761730736677308234508844367116924538477139155821476336467288860215549915196388435159657262001481490067363761273032912146608490131578776958473794432959935264030832451875651313562064855120473668739446301369380090560159739474960511107408490533792170842477929453288347623804461146059932173891489735304429692302226801056143530900730315401559514068727185281450559405424090785221122052983719395628428880628805291543974751407024243870606805890495732209158660691325847774776362225108264642805586227773143518245116467447544632551947222793214290993255903940325124859730121685655993014791264687396014439023121132932264256235917824090101531193770950893864482589155472180575626594048142093224665781251279708608685400671859507202)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [696981372074324490308988527741520248082954,23204334447303388507430738125689355,489630011036498777707057679,32470161148251430588945,454574999821002989960434195,3783299521304906568672933286422,85080896283817780883480220993607143959,116241961496,101209575961,3763492480381354750475570647578,2436495720376259463439580762651,302267467254038449236808221,20284846164662158320711406885868064,2476109802223759500190170059297,23909772878986988360228,32321614270791040504358,256314707179050564649095719,83086648750900355681845256565642007081,696970071039894946381681397786508253991466,3773395996563116707419159269934,3763492480676610709047746138671,32026394321216353145393,37486702611429177889331,470287197922664710911758901,459410703171527897864081975,33060384698677232177721,2466254643221563339705142219322,2515764992124333273787344884284,2515764992124405331381382812221,2515783127635229215284381618750,278084522940468074709783103,2218658173032152630233998299712,2387030109256473972392024347201,2218641246004390487587191788100,2278072040624234737382498505285,3763492480381408751883483222599,33945143970446965805641,34535439789602838221386,31583672463447323906635,29517817253581004345932,30108185121534821667405,302259202175839138057458254,406215605132538870822867535,340930363831955191593767504,360275538129070279925764689,336094070185619924984599122,336094070185633119124132435,319167042423459685991584340,308303831273901288814711381,253902021276796855387787862,297422908529495076428681815,3723878398533908715125376586328,3763491271455481050856539722329,8600633083084024328786146398638683,35049271596843900279592537636475484,696981374102595161235098419262847787504221,454574852247050402700890719,493256788495342665231176288,493257378863210619048628833,483583611051007752809288290,488421675800973269150012003,4090301396164705704361229619813,113023029862,475112864947218479671546472,475123491568991181428036202,106578023019,484794898125908214825685613,489619974782594029768020591,489630601404366731524510321,109799379570,282920816586794549789332084,282920816586794547641848437,282920816586794543883752054,282920816586794551936815735,282920816586794546031235704,282920816586794546568106617,282920816586801150348759674,282920816586794544420622971,30255578934535570723454,34682797512225863111295,25680894517037350785669,24795270626727871910536,25680894486251025207947,20284796639806441709928712057918095,24795342688717003559576,295012731618624756815860377,304671740017678920721666714,3819512132756705950,2416735833167861145145346495135,2317670402008789161868189242016,308312981777792936201654945,270825064199759061132022435,249913038346299138246847887147439755942,302267467019816075650634410,1881891329073773311748234580652,156867889997223168094090578797234754222,264782796933714012697236147,34978161647371867460276,2060145019929785945975989375669,2179001772729533281170834887350,166173297343346817027320409715485774520,308312391481967185406956217,460609592719251970575700672,2436545287220307378776486646466,2218658173474874488003027538627,163513705180270131314024230653755331268,17769470778161000238398614088028870,34535493832798366831303,36306615475246240862921,275660472618516384740184779,286549955535124646797251277,10304672454428764718536550725423822,299847992103104139846980303,307100218566825491315856082,37191734672094974874324,26043881727984345999176293940335322,2832520458062155433599218324189,26043881727981984815934859117728483,155537525879453838332747405843781391076,20447055915424219487700910005818086,287759176754973586400645863,4107742508908417768,2218658173031323945910450524905,166172485690398457189837095243128574698,37045314008291889779436,1388516896887678726222996641882120607732465,1350403942564537833399225782042702287704818,307094757591989314265682676,302259054529806964110562037,1361255759516408360197053730528824851632887,15172906370813698856760166757700347,1350403944430539332438731522341208832807678,298634195532335740548813568,277154422952952319775224271699652514562,213351479115644139779936092778275443459,29518339723916216668932,302259054529800367040795402,286547741313379242513240851,11240887867063642683024572968393436269821301525,295010370201167567220511510,34978918342278345528088,2476109802076023400422259462937,25962752060549764262578405214032667,2476144860924882312057794302752,308303683537808117436683041,28042438110221288936227,4120019211105230403093096338212,680641837260320210849177688211651086848807,1361287663909043520254777381361671472124713,4120019202840044132796371833642,16771031613852458794095020976425969903772373805,1862070986719092325309359887151,31879811277092125315889,2218658172441028135552818615090,37192905966481298559796,2218641245414040634032957690677,264782796933714014039348023,2416720116099134423836301366072,85080734113695610434880810926969328443,259947093583189105867264829,1328615239529489181626027965923220266423102,461828554846816746537980736,301058541308287839143498562,691536856231969060364920366684918390985541,2515764992124459475734665368390,36602375944750834127688,34093618750726335107914,20852842772501821809555395412169548,207960034568794951560467277,167500902667128020416826783050263827280,4143813095423578961,3050424501049698372593137062739,2218658173032098587038469854036,4050661917871631396599383659350,3050424501049698372587767829335,18243686561005654557808087485114705637470835548,1065681701128784267321395332142932783121537472054203235,3423140386208715621,37193104124837518545767,23041728536384761700718761183351656,2466267943767591037377671598954,261155133526676654541411180,493260478438632557954405230,27599482034482358162287,33060024492055870608244,32617663014660034663286,3763492480676610709049088316279,1023693656958577940088492220387077054010235,1023693656958577937670197859300049675359100,3723877189608053051911195857790,2227012519653604516969650643044061765899135,34535439789602838320000,85080409446566169586263853060223275907,10527215014066920793858266673559794637409096583,1328622551581698688971666662986171261653896,2386996251510862224852137546633,3050435381382074904257051628426,36749337333015270101899,369472147035022,2505892906980809517703680070544,28558900518836120726619945607926673,7367990149743350674,1663987281658921707677504770964,5709649621959030277442704766348045897815593878,2387032521352242679496432882584,64481527938966921497869624522338571712732813491945415402263466,17039446328262478808116511819330506884757197739,4120019202840080170391631827884,3050406367162404153156858975149,203121970107112593835692975,37635789863667294770099,36306507388855183971253,2476167837747515523384649159606,297428369414349415783273400,2436557382677474330519436202937,28558890586300848794977315641627578,297423794045288006176936891,34979170576848733148092,25680714304861597832126,302267762492004611255800767,35049241881443712377145271124759488,305893063778893483495560130,36158464879360094442436,17687925161664587275744380991050694,2387036154918913922263687664584,284125314881608709078586313,9813351581010432760213386237824565919777821643,257528356446190115056554956,3723878398533872664338930373582,124297260395041990661473296509381645264,264782501767774641478079442,2505882025615091074130676814804,745385576194940383405391461225181657185387553234359254,2476109802076023411421133738967,1355847134777367443422545482879348780569560,226094366260204621716722650,13630789516704225927292148277973980,36601078573765005841374,24339961177119318538453712347698144,20284826335851861729320266833138662,2386996253282290156061313078248,227305210955813388692919274,5709682301696517132684382637595283649372754928,32174977212080062174193,83084944741267384262372136243547476983,308303831273912289031689209,169496854189833902513244153460304745471]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 47348562904909037586711695910975276306577399795927640715343743068698118526416907704104587882221597422867789638188907020481436648915938625750303173014631399969430740606621005796275304261450907916288185468977932784005780015562904672477441068633148776777601296308019793511316681481652731288311293451730657454397995483186374752087554432498150994360930215395457548917611140224338000233049097586495885380956954465442861038097396895383318321870331887499124765991743484548840445086723268031966691848316968522024368314285810499217277515113930618848845609835312078021247958725450724910081604010507101456284946897881174412785858402591627817132299408783712383941948502924626231933313279739194239843809219966511026489335954653485014559666652004252603871747172486407282497757330251998799158580373114625997597938989738780708736555640634702633198381221842973955053235222694761172835488350493970210554211972578716076076282665915053680325604254952031383577857726278860445021911737402259031816547580023310133400316537796991118116189077686412531198060137771569559645744290511488738344265126487125406772691131490478651498853972866306276810956105012757873073470997207869414893349872014147227698367477800284421563315591963893119044201933756092251592422204186365442000366259125371273910997580258608624238613998406278840098266538956395067041176310478801370676566040187903913172640001020244643398177717254771196908430534707513936347571021416984653854110498636988246101989408966294771259381583348077998315837943190952794626419102428855226990646721587433288191237848997191067623680293902084769701547412375755482431591219582460279099797153233178309313863738705054221237060364882072406897449553017234406636510194657142573466164145763431358853742441269911642750923261501094368921343734840572332903361572569543556502366789331466181552141167343141554450679387418840690366605534151479992952740759992809632312241533840996009979148246554154643799626605725511774735121233714977180441085084133768920363467364346817275138186055006456605972528846933825040489667831649810323307236116768741873154744815508784683341732906313950322236303355975767402833367281544912143060294529901239412908636736662517254638670466488170266566365700949269234102265499139560810720547234135761400477800609111352596036576292357239399579060414120637132894124685750167130322065125857478925652070821296262475116544453759787315317834472760004638933759143469750833679369730634383845441750737824760315979557242285013363215849180970070673122445813119834107486794379575988370975059822341445568531086300966662578732724817945443059411461670090235367926385401826091296944540191969039683531208372212438021773096524723510330531943144174365304393510706244338379503587984440952599911187074545413960930968513073867912158335265989379752705352622161749716000140479760360111497841723385222895149082026566581240616604319496373169772999959878368965406840072139391337550010989592640338034316587274984702286389750133612628501586583559616832981924673513421597894179558505357493680000960347799309820803354882151175552907233246482604640525127565947496889901021411400285192193222341898000533621493482782845660820753293463780298644295969413859719444627516937815539404412609141076948838398037071598586370377396428256221203902167627191927424672863495714993946044544270662860528355483938676312162514189161909267047096646183082000274449068909782015849449569525675637274336678818244669099770703541721323437788339222283413866831819209788618244329387222184278268919511277512731055904946977622304690565794270712031963522543629918411916589738085635302877303840280842905507736941488376764407306000449673562838231343540749948838419380142046790916345281104546233164382334051240177796266658539713522516566997564140233375722896376039522245668543332663182105291435217072227232246484915586865689525491031023341309140474076941657030227077894585511284327218109213837500012544504400429292537650169011291034018778653)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2525680596383591735890014737409,33945143977044304172034,34535439789602838385667,3549205980934083591,4594082886394811400,3927605124642083849,37635645810052944598026,2387034943335700362080709514251,2525689065948707416136997934093,2218655753852095626085670327310,2387032527107626828292907340818,37045295993893917234197,1663987280330666062377869644822,27156868263103848158231,37634745028553745962008,19960278086147424687330798748308505,276876482798848542256010266,264782354121762259545855003,459410555597559907776631836,2169124850849731419436969727005,124297260395039572367040145290895299614,10304553583165017636569135665091616,1312287004208619690570958978662070807172129,33832327020622881016240913838642210,10385831800987052239343518724789283,1197918894166263069152842245457553657173028,10142205168611741242949953351455781,19960169089388443691848181800866854,83086161774936595842370646887915394088,166172810535768285987940306368754324521,169496691514600756586147933799960253482,84416120006802767036113277992681083947,3179183572322485750752964514860,691534197289090749127813928426111381804078,37045548195469024039984,6866412216730419910959883594036433905282833476157209449524,696981374102595161235098419262841076454458,696982703573979861394791368157268372231227,2387032521352242677289356563518,2268180609716298287802381243457,1677063050133865967326420423569042050389058,212794558696989149895103556,299839283726515924628968518,2476177510334213606610425713736,2505892903733876423708277281883,156867889997223168094144632988953220191,10884075942557275600637191778385363013408658530,307102431437616368896447589,1328615239042711351138387875717699641545832,308311653576219420471170154,1399410589795486789484453142734697555498093,2505873560772323853564369966191,28337297648655785432177,2505885649293406934004113478770,165508034357877941549331317120837096563,142243623358559037671174720148808668278,25962752096817538851017276697384055,155536227815159650196889953791322100857,203123447468136687799112826,203123447468130090729346171,36601799341020408353978,299841940489869561345348894,769333376514938183281096691140337510501505968786117956,33059411971728812840265,2387033729982662174168150742355,232139438260495027335861595,769333376514938183281096691140337805775511937705317768,171958508424740259489901941371141167110067870906783371844530804871233019347592157199567279441360309114014694494331415814249977343]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 189467840588686599312156985571104304383772440446494330088621904543265870025540918461706492684023354175808716514712185438780843588136491219889153731191541679260741997742661961919134032316742835784442970124721671110340296037890849677574598399699122120873225306724977596981707212364047705173608375355794240122878037196413416001549657994941115878468877887013714832731961761148596064639273497335321458924289264684212847510963272021712189042778093918611676204271652213090453027053429232425443892203235545088193498751910376020964218463578704300885899977734343105823436173450565965587520154588610297924445774320580858401493056212110343898639256214738632375008459200070556208541308853938599446228098443268834383234996499918029857023507611020472798188421052610603696003087811656360602557088060216861338243893949133550989244584583983643043869622256179796259781528305664315947747607983640741863700356864147242551703017427328732825325950870154371868938069445472189227377236000433395664076778796808465310914346671562665139087098020741322513768948525724504433165688743805610697884251480990330324255475615538202326360092416409337779322163923230942190836771056775057590481549808549262903046280039472306211753141908028820314679646965645862566525894649795247011217211337598826756891613482367411452591935284303996463612619631266364053221670485839066112142836554682367507532702291056634289742303944115803080731762373394929771202480765612393938453595736737020648559863669274799498883160970295139052359930310266669488632318298821650348144876377590549343208332804732980354079464491925114493359391261497640301547757537907954009223362777704202956812260137453995944953489855843708902457482235087766814722278300425595436644458794610326617650772368039567700390004640347313744992613102217463746406581667115086534726674039350243601461878386837619992437684615990539201358669552533361937245427657396694534408443146459724529120054101159129278012458381452904506445352634304615041576036705313654379894210197771433688164011933934950919885224361467339083800170601203582701056320951858689422900051680428350733776169850934284977802263025809498701886521542975115971145369987843030819441222569883927095036405774595544834048314594093938329167903288479426525672339490472018786103278442015377034190654445644811226360387446806357129329114122365221013722619394164882937052785352370999032370628623329479013660394047446379057713377923651461906136403824071324268459715266321811526392295879000482706115052649313172985982272460984189629502029571059349426182114778852685441309586719537700488897497428809399915986862205949667781791712828873337972822059484490039221791327971910220948771465840115221313514498939591407074540660766914799467058195964601982103509362684613545914255765096457369325867834934380210609268669422847243612202266802198502471442449327360219632567884153894305375386809024888374630057035562387235524426448264734331620655300973051938470313862334130440498662526499412494053167098891543698709193569927257751174521349572539526184859555817045812290129312143880322271629979614300463600341782601450553260427342868146914461762312)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2169066817982630898791155373647,1852161422218433069928047449680,1355837825962051556914609976451709145454161,37487243104964090762840,23319422911065019684442,163512407106055497606972960848680130139,19554580372846190014905901355570782,291385954105731089848112737,299847992103141523242325602,2981114375553048459934852585059,169491823686778277580633139152470414952,2525699947904559663630645040752,305895130102515090966091382,4278471909355921905637561996920,28558900526089675518206931089725050,461828554846766162560095869,302259202175839142352950911,2060155902623273661480957253250,301049538324314381729175172,3723878398533872686337485444742,3050387024349236269293706843784,1812555803146926324958976579209,295010370147117773816501899,93912765595280593095190109469925822304839837947532,89162350121429201720390110081205525352897519556240,914746799889189085788320324952079732971155,3892286588954501474704605451924,3852672507697369305907833476757,3971514751468765812298149402262,4011128832725897981094921377431,4040839403409636916887861597848,3921997159638240410497545672345,4011128842466787790290282616474,3892286598695391283899966690971,4050742913983030149891693352604,3931900670211633643501377427101,18243686595566799392792119281109381603924317854,914749458669699214114196137807873013061279,33183686025096262285889276093863584,18243686595566799798841288312948624033281414818,28558900526089675608294316799989413,295005647258153567938287276,308312980876996044913448621,28558900526089675608296524681811631,2139382853850607218198875575988,2466273990020326920764349257397,23041778053986333115929757148321464,162184315222353895374032518914072778425,18012919148377662056769283984922298,20690444833085301362595939105380027,769322778442393051634653749257142805668747819420489404,37635645818847963879106,10304702135968403554446448228341463,696981372966463282975253967034955984934617,31436548934595548845796,4107749086650341100,1355806588373983868078873846835461120857843,10884075942557275561019482562698302264179955670,31436548886215157979096,308303683627880109984094170,160191122354913103394281832454032725983,3486222926243858164775181653989,7552640919702045787658964781530517482934796002523858802663,502895776268746819076542077066179230188908804988671979,3763492480381156550302202992623,10437935793404823728946753104966368243311974388,1350403942564537838235371818387781276342261,9220415127086767925684013318102978579678056257451813181430,2436554964677522463775326410743,769327164374579962298395011117093588077097272848160760,1285030514753858680028364045002065166211066,921953237446683983492639817489986156980167635290494971,769322779646660517604334168647238256501554689990727676,232138552528357799176181757,264782354121709476276443134,305890112173789270858405887]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 208478297828606671197348225234284341917927846794591588366341670728007857644716380714177541847257898772230655897738888232400038836223143744324023767995285997937933415325647097229320158046869129501657905505138785456690060380012762460493079527928079700539157735719608164331921902074362842625481158507952833626829511897871721089919829496713151846957867348651603164422272729970211832596772582168901603378357799855070284936124466363289221773166953899172390402603920668867928759083795827923143161696662350374989636606412609351787318446346505286155494950818483094187556487952418691780164412049456595266352329059367528181054208196938352231223551347265642658489395304371695127921316609253785782615506081462871226138612824618238570264592275917067310323315662991109756590397080418963356574102865769745038436519901153496907771776281122787952849743466216975032582233959225229291903730605562620991252386026917335488819888078087603417901255865503843238447931064253780882339981101258615192686310747385128834307856683994999529790274558493710267565416742624116549673508078576964406849552202697669996755544600959270611585482378328639702615382636605805250181657621655328977544662060890733648047722040048034878924685948181506999538266902785155793049311234833942610980255681579384633957275396718948701392185765303872355517897968975164881405005861563571238613202652101816636069561634139090989671394724638463109107147450209310074399359070513147880973727177365592166869710946195729524756170631049978908337220286037264022266563553297464353771411875941294804126448814154248343499804469401711399530858275094071897112756177471875221881265079082142719054493450221942581608073359942539717297209338328050117563181481927485639765922595125387483883750125163814707210202267255604012912262987323437137441863026978037156460287539296548740640366920876665099652160330879898780349891013985990921581317653176067415650106101927842626893308617584130684167697395794170234368750631310800231927947039753922244310030965120039494062589725054202142164622238693519387689681238352214519796532620369932256674835888171000913111947066840688581148816739342591952892569394881521774673197073337113360090298384822609143512543472635315707381228026566550016796577765566675936957527257300318682140973440311822110554022661215269154161011069444880163821728889973820272367260131413584815523399847817008772214076239544420647477674353691984437469908105915237701834657631719586955315078808167429322193404995679192592976272491090959169456090962381567367231042013576081799662329420153928024163357533543454400586932864628962652092668297761370035871523227710172449045099828843248697499998691299855532244273183098478498961782985756042999962153526375522496917364357687823234447198354649416959427592685097689838639589928507795924804388625143045320285334363638483337751329162994678584213625146303657475954965500971438308045559926934388595200857077489898594602143874374992683317068819141847972344215739305719490427147892443839549391128726293855976183699352850975701716230544896273373756358747901845627918445616688886316684061789287167604902299305181749945033609812719812884364246116574610959897943371020363402133234394927036414939389391949540133612839095940223152509924457353899318709332216480)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [20689909975282433071356830071134208,17363723554511601278219570327590913,1257880076069948437562737530883,160191284693422927431077191344746403844,146230252492236415730088210694038362117,162184477422205975480760238734799280134,2387033736919700929538910525447,2198842669479695075289219241992,10142205125085246017967721440155657,10304702149267915897954249730955274,2227012523872751763698230002549306710759435,1125538955943208975303224281994992502348034689881806860,93911471977831183060870819001116065145110817675277,2466261898843615275038140536847,160190554318697226955419162601738999825,10304702135972683325216325318252565,112543119783722686014720138396286607072905763428375,960864256860510642330929247496545179493412313508288539,295005499630151183516178460,3763488853160777663870545041437,252570520346424086221646654370213009438,1372184677047283867656652486919145144260639,155536227834943719758981676160710350883,154208947208025482438221193285231319078,18986355933256738845934364793247794,36749859820935689574456,93911471977831183060920349907809129325555554195517,1285060426521840917223159052494453521684547,86239034614556544972368269259655990789195521333319,286547594045645037872879688,166173459780896683451999504693614680139,30911660040108546434440618560198732,3367348036162021218834153347149,166168672528053819742415013560416147539,1238062155109366094078000535637,20203617475326897377956381836187738,1881894954818214494106166958171,221259253295808386007865437,11463802731668845588485207692745063506052913249,222469359995293901565761634,2525627403647438611418224433254,2981114375552940355938724452455,308303683483742931675682922,307104350853815922052733036,15603912416773044551532067672498180991280527062190771508206899259609211509879134754946,20690494353107233696647783283693699,18422615200298553850285640030299149463544993926,11374741344233143026665970424520516869722544265,1350403942564537838235371818387785034733706,297423793991242609478178955,41524370744070352541207943740672581849260808493692975649459448802947897487,31583672463447324006544,1361292982525184873510027553890273642748050,169491742517507646205815209297888680088,85080734143383199721626390246577936538,308310325320554328553396380,425574948528828354851739805,19229834001948184766542715505776800,5122918107470359522621387646501264484753991320801274764205511969806504,93180676682899245567497386014869644254709806274741,10750244244123709965335285512261153885634435254,169491742517507646206013409467498240185,19554303001731214255016497054390458,2357267558304716979222925646012,2387034944959824495108957673665,763344508180630834655385001966659083182212726268369112,6302385006721303286496977620473679493310779843041075403050,92085665541178271826701184531981679656011383970108,15603949495577304436482583243728670891992016466286070178817541066604436240133296232777,51629137975060916523108467901341944347017987521292890293934499,51629137975060916523146594812964728802119824247129733451749822,634612517704753367771255767274291369608602144341989826,1904778989944442852034979906341101971498782131540144869590439954782932269169646079]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2999930409823889693875453969710928714664700868349665705236791786912048975763716439366074514787160601142224881087851284860501728806108599781732353243733985335131487166893487938839379404964971446167350815031669539975707223937689099986675933861460878496591262670091417806139702259953216657412836370971054447436727855979997124905129780285120443630231328800839048171882314929203042959322899649957378704828619927622582481607612351862462255020491102182679185142346670950600896511566115324198956080939450501637500828936685023148609132845464774633275039325503130012050234967265823976473673471263841912620064017676269729937376925651871938138219415432591656829614114814981163288125111450777367592608314605110123458710958438561741561009262472622985708230486257576684354731761434856534156615516757099392458197443404580680278921140340000866844479460340847067416855207609524905096069842330025074352527446691937289198488680702921306636101834546116936539069056536495316269924336989637634507014630640366359075319775632257821536506071081500959257330638924138573252622729003885624245833173282273776184835777285435191555576816395729759580050435007636994018201676003101499752673666794403610547473947450644650297948139898977706454013344806921791682841319124921385517696192472895366492316713025126427427139673260711725320400963769069534074537348876659462112587421739757336911098168515032634560123386280660526067010708938814203357256136306621308011305305854612314259106173685922195543123311077838445727101088781802942705047183101408328435856305629649044813004383672164666956413539060140051002660506288214473220601799009439556274829006558167135668905944276790826499921388100769068464523300250256249114227774940082304516859879140798195067424121846580002749440017414601084014639144750862942470140203492276086488731153720565644371838671872779136639426780241172198939464123341233080110493218655351943244267083372391791749295327367141650013865332440835962779129838400753346066652041666190311852407213322320550334355546928820876094278045927883800717499071524029354141594869330734562269952130490786852527793060942265531490833858476397046982974653726993064180901379782071679332201786537532377884839350979469893326002116142729420826701108791389616437130726794489370054675750519677104907017884190911271731689265292330640951395756402379070769255957855601426960419284943287366514620680852120174445482551937774123388448934252446610621621037857204917442263264598178102650792779587894229037175346505371726053107750167203081026969176055421664262605354870975414474992625328273564633488761550885109543333095389817128975428249653231457937747081766203501171587684994460039861041560406309322058954639378262343363281317811701594863337409309044355759622820146310944354507982828229213125783509893818373330765698516194409816884172040364121175684188164827779006029310042065985184312864884900380796645456333568454256104140822418618999385565806869255052006922116532368996362602176801016007325650523487040790300952574946621151193154794418266656887858745571170090635564450158440506586419832156536796820362028486090466220903368611252926808803320002301438220706)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [32026880723170248694317,163512407106055497607063043837954628144,10973240797101630572086985925557503430237100593,769334107756503947422177657397041682120955938219498063,299844891680778949317237465,163514598081719703038884139149313710908,769334107265784092589963088436728453737160786155150233,169493851927738642009697675746630441885,3464772798805671998448042964439394081635763226525237729679078203857883,6302385006721080104817097056154342236694652919011263912951,232516966694258535145564272671756312264142499080955418513006616754041595894778,1889953080166737921562805710005178869224579764734905767035351500546302085874064383]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 368214212673226200333747945957195269519022022515021148330415331751049694802330055535052792325820004442960993672693028975207920417176484047447156977402971784335832487120619384005716236331793295126394370646409953993113554602114067236423167930328601118669671956073290970715353730694996642348731144939902890074504098101294632899073010449470567580003264763184106340664119701357070574733261043001358479403318675861762664159567523459708376635332846166533919788139290350678047282242168926467188428747750580479870470652277105178423840682111776133989406547389472267676369582816394002817283819857111897581816858781906600415434966867409786515930854075958809133803630557317382391252524533906595017725820617116351913619570118758137811323511759786063352749167824673573674318408489288321421860439603488402915059362037636346221087633392309984560273690328164500381126973597618942824522382199936906549476947306799326734588748500961009190999750598799713365681577413593058679316679755248031736624757579776982149522772646452536507992808110266679318079118485965730830013161971295696311491222586071738370320142698467147238032061270408297230320745709017110755663818446134557062357050652984649111536322235267963865926615183147193931636900293636732943160072701513795723428481164460361477670412230313370712303432173010477948734919061753103333251319880229521490448684826870219909889472158293458322369376105329032241703161169888028033979018077641903265596433512896275295205276115430802403377089073534719626260475410355598657196344246066711374236532525346319276129767567112605429382757534793552159916870468214915527177295712457869752392371259340810023005371885539250874664223625981072134878763083408509091109799417414009994811656494734756727910703214190991733247057686626666714429309886230732570034123846234086818836276408173347891971330535929113907029446238239350297416487494021220262670252862591093702228343396766159587246446433175484988220953351233114224428211627382761917210770512174257239765866340961572284076537846850477263147146335385985251225935909551603690344733781657024168813492575338003858487315794900150919612232294540050227139961646779977985836956685939916609424339828489028756413726367736548572661152441089971551520047217976288280414701961459346687969604145263529453170636134343648702527217996861742095650211446247811341667595445081690246031100681671395638319087563759221027111621400012241457461386919077977780943639899847191921763367313577692649280541202815891950065069758489882504671257582513814139452398571795603640360322688863724772257595792103632971074457384320930890229958125422308428642498609115077585323744912458516504977706839987201778704214085906255566104188399539898173962528294806699421883430603370943447617236779749006908272030983333157393997372906595255306511493739289047631340885894239723794464161422772449994918628174012392869884406598402979201682116)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [769334107265756848732555792985171720210088505017376005,1388500948666985787409017577980732267306249,270825064560115206143384914,682503002643188548241974171343595546871951171251510617,10225313145530185295268273125464844929575709548187312397673,276470479605872496460837679155723195646785094771729914160516111722,70273774162013141396378991490663489508520455755646376357626982960467363878781962193964669463530872196,92085665562964318677417836913749490758582625803659,6302385006721704699910551171690227137272705181675917942246,3464772801015604128168097873257336565112058546965162598890573682449903,275658405808684140006940144,2265031102197162983129027134719499951152627,64484298831607591590576500051304483575001567052648211021045247]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 277450312548689440324878338931282572653967698866689403882902989719680507815883353882815846010672131723653655458036517665891079790474713354957140854670518931875524527196330847397100028467984747939762996689891042182788910305584077228317592268641100378809201065439275918185977925978811222161844474515390895485931725500414699184403578293470828811847842096775037461574383768496747836452822031259488224332312447024336965009031357310232269884313269703368325956982454720779093564963302155706748735017059849245401494879422439585847342953955402016459485521745001843938282090724546298582632072477219919972657815184473485920682822406887128229089586673564912080826117895766965467997569146511847915038150887820567126218605653537343243705457932761003125730173707142250226082934419846159757398941866136662309728255567447250152206645138129764280934178979318667760815940585490264715178793448253489788386558364650905572505080201948881672321478618190476097745389506947577294932614854669981043920994259427208556534127104996629751275768297410434222951982930608923751540163356816671809697988852380501804313742474752268599473971782754141184734574209329355786796717294405301008494408083289490791434170941108426262688897428394821449238180287260894784456911553325110565808366118487935578210673961217322097599077748134184428374076968367228777426671549371737018623018619392126490795337244426772015228711949291766890386153815554273830452757583017993273620144683710849294357250023742321684205306218825466489698713092628432595800760007941211198655299926558552030609929515821808477305686273624400322705465969876026220857237602923801523246490353465257650543134784474597586040767680219306643582360051686064740717232913799361043355562936740018558964763571855943982840321756520058216410671695415847024138933726466947881820795302757683791292398442501546074070559216531816143436270421757664778380081936346106991873277521844960658681683657828858467522807652738432238227817673164547021920857387550046896629026415937859025404442431054381069174972826142330570046629137416696892488873182409324881640630827528338347770600309005153763411597704579750322369651290215590347109126349145700232898611673028326292249150360603262796289639997507658828022307526281203525939745511271982177226512432310981986129690952449005255351723532400801689016321642303382145458901991480953776713209191575206382856451316145570096724465058292280886347440236657557283796921359310934357184740983730176796351766231176825452069508893200736506186824338811048843753542961939968839943298429827757033862344372615981755894068401992181209789330379058123290556203119147224454909128090580902972984393345550881350738855683511014140160047711491582610124980076547622081857545715475061531894588967944650645374251049622823292644894200456906496230737988880328206921301754566342211965917710360681861107012)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [769334107265833093250799703575467179680630960777600788,19960278077684647973476277436030742,11107023481580862471867529877155352060460539693,279289906697023172663287599,37339579100173347757875,1881894955851250196423620632372,502895776670176563544843740024484532113797711155896136,37634745028553745440585,20689909975281695003380498881060682,93911471977831183060870821425609378900039949360971,369446644588369,228514579263063391565258578,228514579497274761444335451,218840368746951182229184348,19148456733208446805330909457555293,19148456740462296942981457896546142,19067346923597937600145199618858847,33650104151658129170272,34535439787401395216225,30107680711777067638626,218840368747017152926850915,291386101679556090804838244,284125167019403718385999718,291386101247210526577270631,291386101787642481861730152,247854588273604686532321129,203122709346136952289894250,226094366440605892532772715,93912765595280593095190103423672599975529809190764,203122709418212138513866605,276868808088519353312747374,155537525879447792523003648965841526639,470296936974776526600019827,484804046810152076696493940,489639750088610593395318645,494475453367069110094143350,479968343531693559997669239,19311191457601483733341884688637816,2227012523872900316502944248182297559080826,4050742922985383579820468281212,275659880251032605258063742,146230252442715186200460403279880527743,19067327115347054868698093550051200,28336450831186203680641,160191121948815571131587991878788980610,19797483953931865983953867141029763,1285030514753828967048979134728434368126852,86239034614556544972368269259655918724972201385861,18986355933256000886086199391035270,270825063190952745406734215,1742357384172405302994385885069646136057736,10973240797101630572086985925539460442811178889,160187227716283866765454394886238510986,436447014025566909708246923,36602159508052907958157,2466273990020272877568820813710,13630888574881387629948059094622097,111663752279013594183406598375925227410,111663752279013596839953944164252065683,470296938091783597893885844,493266528736527943417995157,478759418901152393321521046,475132641442308505797402520,13630829135621776633729820454428569,493266529114894082717786011,1677023169155756920795442411818930538323869,2416734624242149630103517405089,34535439787402737393570,232139438260286119052844964,30830530399284500837718460707807141,287758586387105632583098278,25962752060549764190501019967266727,111664239245047244425017193807754829737,3050356800613450082207563685803,165508439887172154468256854746114301875,2436557382677474330521583984564,6302367047788960729703959829323098380322853178196773576653,5909997300936407531585912618219320276967022470470176907222,92812847881217945905585377430434538329549579755483,51628990855490089524027841748698930747458256750155799020707809,688505758098003329168635555603197989492180181413273593,7945219049350791857311381994695479272710962568116881658510831020671447994101341608018037440489076700295077887]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 196266681618743059839892191594325926075397350453194224141550705567337148296253125996425073672627632693224332128647850926519649087325116268925123853323310540121069419508195699159310507630647562211451225915677601681896890997338690103822219703027788284607959734610496137925653102199037396312248177161988267801701599771178573547789979701457717026502735968964709100793632220441460971352859551236064155074225616928709028910003935345230547807410229885668747227776771823537477618314413106534932725526911370931424637927223972274686741245091112296015109808965897891117401320550458390459399810933212764824800669291411636988726060122835756862009105789262807141341472177360895519073338212168442992823471495345641573611242603135856179983397013078194844760371750307931578303659040672470559757081314536781763057452213525572490934870829043174172016816832766968407977795144848593853162904909335232905456686602189756975092873874736023494004259293271016364262949866876068146228795894989004513463502125108262735813483496992022973561766397631698663903423508127120140051366775570530867662745696962031138506051522588902592954110667972257989575414886795991851231456534772248985176993748557872487907897798663191992637108130021823233858562448312518462145885388734492972887088115657941641782559148729630991826453658714562671553837617674316899413897005888758656139369067124322635960015795491411897724545691953234496687181941188009690435579238779129405625905223204364376529482295793134187405445875599886251368356544604940545273630777793481546840331623446690482978318207820302062513181716559103053094824262365788823719155563541688841645244754217600976309318674051147397315759517398565476499153397965786324776031113071423321172399802515498573197364987948819779550203593720675078334719069206992369401064836808717676559774071446217824437423853815606659651696128591454699343106489959768801383742737070174484412470515648155869157649508768094777396924071496499668121318179400119700713964188666427415140904233925367488419753407334947583769578534457851875966440166012146510881692160507918778863725990678625548925187113151433250630899706242120898581449078627615618296092954047232846836100591262978735793086625500994762045007109925108441521965304266540303846725647673444900962530963288139725218217594798201606103843537055416181398323918836511499041713977145496064427975511589490192936686687967939312982122318683221189459265391692940909347096471839433240212878000550359084249479332031870899651911384935349652905362336065926710539950155654862898360877186967936108073319816590658579557217740248688876704589421254434743033077358801164811952236839671484822035101722029904488777836094500960954156318109548820203082102972245723004252573739351561159870963507664704214982999640563069845997449234328932987153540220323200983012313513584994205356963779344024537713159158149806608597984745339567710612180276064796229333347037269697188002984046807877373905173548854541296721270826504537363352381489515447876577710568820747948928265718451973530483550986124958894737774503904179454488097956978989612215002007051029643808422599218403941309913166720027194718644497419016567551375313469)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2466261898843615275029819039915,301058836402119036642304173,3486192698523052831414101713070,19960010633063415109118804873715887,914762088851014711590039154093854508753074,10973240797101630611707111811769702385456685237,1260179791962932002343100627015932626963373623253704890,169491823686778276842655289813031461052,2317687324166160469476964049089,33945864616756353704136,4314014406414307542439746219014807788781751207266758841745182003568844,20852763512899266268910113212244183,34536232493505190306008,5709682305021128614982271691762444252172263650,301056475002731203686310116,470648051692188193651483899917719071208779025425471160500934484200,301056475002632243613278442,37192094951266923749620,270832296386511996796018933,32470161148235592409352,302259497341767511475593481,11151701220486367040981608068366988617798918415,135596672063448107314551116444671942929,585859886702704322476261047658499897247055209787545281289981010204,14317993181539352956266599513174202989807444257,1245112348821723974913603737088087924276617952210728839042107048216163624411963701,696978713618045688164392671673345446289719,203123447504174285474505016,19797483952722940164315048710512960,2416734624242149627904492609858,769331914254901287732879192899840249343032779624161603,2270475617633979135543969536739852451357010,37193104124863022014804,282921259470781905940783445,10385851615280202795499763614622043,310731571484824760218820956,19797969284462788744245933428187486,914764083017616094856842591297707904377187,76740609689152123325471802795590190021370076380908698570334566,252695751986476219209359719,310729210013352949244502376,310729209581007385016934761,310729210085410543282430314,288967954928450468375175531,286549216710475402313998700,286545674935613250080088429,286550102154190940372476270,301056917940662783750447471,308311358410152487914054000,301056917976691580769411441,308311358338094893876126066,310731571556882354256748915,310731276336919580865995124,252695752581001947557142901,310729209004546632713511286,214005698540230395326374263,1399410589633207689896656484276558036738424,156199705988197485879369029912089600377,156199705988196275920117415989461918074,156867971265543505441443237343930884475,156864157558443595196343363675696144764,310731571556882354256748925,2287990063621260711210505216382,93912854825505244624978129587384079199825349058943,93912854798261387217682678030650552127544211284352,93912854874505905461593268326110022669999971508609,310731571484824760218820994,286547593396996915873456515,305893211316773275550622084,19311181543195081347220308560716165,286549217611318491344019846,10527215014066352866605295750247895894043402631,301056917670446806108217736,1350403942564537833399225727999505953956239,93912854798261387217682669566841649251832900624788,305894244352561382026781077,36750094003724708782487,3486193909219849949115162042777,406215605348722648052933018,502896872974728844905796059712367405353592727259816357,111663752387969247915107373349583004070,11062421990519836482704572960341127273557270952,1339484334416875763322533155819742297334185,696981372966463275720665887550667765031339,93912854836394280366448160418212066637641931825580,422945897874809352649871314920202294561341511496422177891652215246,414716969115530221359994708304978686191608237055970187618924077529,15603949483814520021827484928991092223413473161757915725106643709609060189018164306431]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 269119332116096334588524109473054417869999781463747362557357390992488793822599310059499258256060611864809307593603200245632075030762641537701845636014660976873294296275500681155555571385918062696672426030161461419479010614360852505156399744369832370040845644154054494554505988373413843080241225288666687114394373707872560362821614055015236038890232073725332858849687447883560163577222542244667394373888634284118098862700111293250606893143505120317584666481028562742521733178367522482422848953986407258236595768315544515048072837856408385521434410946023573983391194946323649348402202946761276409442639075561533719156780673027337972053296247486107453433731730760293343952764687592611712255956948809209999392485908863997048183443282930809192472031244608483199660121083325289048163192326846971358006934335389821126254036758655561773122235796958757714233341674132937139870741132309223905854356332472216933811630558063636978033674592798492028919256651950227597454421021830910765429971701312306740260889701779302745618912269343655267948221154233665773873171694051298753080906582515435416861097944180131810227197649888462768006187973402245888951729901064836830824917271288789294849944128947832238345816371800734817031834588019246919935641793714524300092835328714702332477064826966250817262532507312048995633715817965917769794858008347955812801319750570944748914651792189032780514204462792083907465800730673244457715758872715083409374705786614182284498462025336476329418899512706810000754738049857182768047581668580222677503938480215091517936707234460252823870081825239546201365781954087401937441604871018840856602922683188254617744800748501460678842489537684190387230109797958394325212750623940414908441845135453848515459519433806368337474166888210693875300311654115175736707749996676333534986010628129780878205458615195456490194149605303340323551936873694895458606848611554013840243679843475972957303065118603141145093159142265842109063751224117166678973016353352814976483124739029305701459919060758233900208602114150820307984878461193001746559353059625576487393385980337804537676056814511268115807894497361606851630249403402196864197068134588791326500654722493554751074753434952733971785134391780732674491873476453685174432743183270123585147788465348246411133868567846784308285013220688954133665933528657141994829560141478693226097478064686674025573542343631846721733320072696418507770122814802721396553251497356901729038748896600201079884649895506512070707212496206389343368990937901862156071797142351173875029529756864496033300567412723186381461335113257519268328139173045456009577385409832542425900812414791472957977683417604176235829499074594973710002496545312922571747013960384173707415364281194173595466896462122393615602401429075386311533077711245615714691129232914701624747353619216564640626763230885780430905533414593101824907728192480698182596458907299178843256415751309018352473048482067253165709941260664416275106825634783808787086968828560866615817079371377748735047954076410039267283024177088132591089157057348892286173806737831029925737146462552101258596111842437195399866100929457360918413114663666134017088809852584393601550494724114006678765916817766687684015717812233579572715432802737581461934308083608996231764887095163840159091121458461)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [93912854798261387217682669566546411274661000389456,11463971532990891994346028999822471993283060696,3723878399419406489255348446169,2270475617390312883045723338802774441501658,769322778442393051634653749257142805704776615365419996,8729597494721673059657740495116725454121053747648041493474,797427328036164207257750562068478927015318155919586215157585371104776793784269036579576543400609821828073,1556484488238166365690904867533956780475297844594531399771698325379392059680320630589907805183]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 741886453876792765111982884606128617604662636651727911079237105563752265877802196806227213223030212069843776009970244478762983539126681082141892549141129835172978429236510184125794386924830392432229723567995583000795848711858895949431806596896155988449366350441522027173057049800414605560136931219253383399665273869831179116485846786088131091739062227559724608612266914210709857654448291143727948172766655190452125267026168720213446497105476128188284864244057015289882190886005693533513863566870609483844333246583607153487971619364441841260673425865138105220302305248892267821530222657214763963120088961737609621856461394031681000149063600103686628117403103994582794880318638005183173549385394234099414748078351546004408199569566009366658479560802214757214929259182942228350865099641138117065998221331759965529657635029658122384859129721139348942824801117060244703299682158838802375835578570877394434990153467187187517350960645311457672804936020577439117438806780025584132442658549550860037678185536591782426075144047633411624308503491933487184912374825169775749585946744432567242652817318663362004095065084479333286736682779995702204688393071443277081910189597316064072928870456448572039430415656616593053650892798758574157973880072293057325004721971982899399313587040749298067322598671627420633869498250840329723233305057751567123267663964577754273770673959558828342260801851983155768469579271904360625152602425295041721270213997704164015038373818639269179968042220966723427567523199288091113365035376607502753569497108825850654847766580185637854361333243343886216198765049588057463828149304865951278078627769751956814486008014405749993748779831625425948334223581063858715693573557382153155808520232834073818256040178641383497172779646173307459303353354618659569999635183595878056807394882554073736746704310168930983670886753411791111321023416115949130594342645991980652127343180517656113213812512572365395597863596450582256669377267622592840077986359264621277001954278677810648362345097340005075353957592692226365291993790053218819396430797498680537932161834942861992737249621794727889285799219731636649006014476169269360467552909446101828645725420571738764109264876941303830398170672396814560346863786082772712568901284262967634547781599245972502664481905710712670495815637572590067811151693824653670567820619231863164874922940554462454226681937122726290376300099337400748159084280621775207793202777574844132290490629511527322723452435306005333021020148014293885874683201958370375489966961236125788129322840373910840883666797264397819385127116642208465447405936303502398111100957641285181282318000522716349082021007669644435291218703885151349308417786115106590806414329915233769461598052983948567724737770560043999376271230578950034396077188888800294947561147794779447942670716454819845106101941210717058364299607191226902089415216746532)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [93912542587828607788958688066489873518305444373644,11330134397353536242894949537223349496542668021,93911471977831183060870819001116065127516215715295,93912765595280593095190103423672600001920504178144,51628500406018754767455978760506005900669361270902796330477049,27831198160476919899715993126394725187832114301248483707033196139100743167]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1018813514492781120005077400207297799348600938366208361859293697051304188170484133949231226232223797381490950860511377241833353086678883754005082098002381018805166646249555384009690418481619753351831657418815553438631227268457119053479076720623921853645735825769262830204362692102738415937631698738965554949120363341200847165183044411824780804791449973199519412566055058746866821390953205193888206527410960023285350145682563789625499825211676975418110747838878061316528286088545219813675488149129622698241095914337297784999160715138398359181401226367339857449190934353979849632781473952625576117391975616498414099324397169448591723648593808680013140668934110483254213513157446736196511021612073225309488786368979285700416288773629985524470363476669007484020495269116095963246964771627379197950657382338781023636521504917279311263849411491002507644934277121110072420006852486432268551334224052081446530718255121748203964734675270529487909683931086460879791734336321392053033538819205929110728487645452883824292367922425111457598473441622421288921528775096637518912330909221328557519589312007880093115298439491677393830066483602659035694263881682007401835556853195937054786015577812891993077851230520462451642962903913189007819760720360613238680407457533168692263428176400679298427651507309553423017385072880462265069094675614973076784424535742414335246402156230383914808649346093327212951061275014563372362916340667867198614393331849571936727629597603747305686475797589882328412315962424184628043293010044517337802378391686972440080127355431445993715383045587597219111933396716230716006570599580105374540990335447652681687358958626799373768332913490283233872865293144458881272949483735539701336720826334474066394465689233607449635569303602034278685989658708760461186507870178963126646131276320304888335914619617925274482869540931424465535049780946430327869158418801149495407401677838285673880057520453420968908158331823284905680427357573068077467606319750079915010867786642693077597298108811493752563698909393619228082397601193701374645594642412654635078973378101790721679519732463614014896048470970920580226229730200951744977028307022056828210372784587676278179147215215521453540380425700558695077616305631327817843582747012837743002828821760379860908305084244254736425109193883330511833339767162870623394359354853697282971400021718899311127668484091851769831941448272271211482345427690459959437127428122024494190398907484981052446712841930257555308846995256787737696423791791531877305029225004108070054447846302327135210311146728593871659032970493092496623310254138947387023544497749681791877906728621364742195682773895764166333763668549248428166880354252392647992644613420226888503938654884167026225854973537023004365579641968626304257943934208081870929401577723146757887466407336)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1399389981893169627500635668651995791894220]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 205 s11 9728 (Replay.Compact.unpack 205 9728 4878181363880003336863395687807179550474551407783450480713030817897333190279942195963772776693637981890662224165632082719019220445255773498628245041242876954060268464558503079339161047685524246872972403362880347034487037442305246740181900251667365602219598960615419527125205522209199374470646717135903700988141366291005768776574456535966297216613586348185295135330104007436454030126571103409608672534366366322057190575187053318915315538556728561726751247394123046429632996233562426185187303718288820042471947199659378592517241390468978433655143287635480034869922753550131233636958251445213908790279794970563568477629255849059643663648651164917400982441229252724172168432961344129298654306907229765638983605948290370685680326670183509008586957543498157994427364876058625396493154317627514689855916555199221490197948850532708738868793321164118192058863382781463905094229679087539910264519851218517169616674824386352789901157822144880138437830819858880888207327567266162271631109745490549110902690291888457108269003680813700471080879398555502851880978964486991190629554086251333246549215843190064)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520778131315314379303509639741034017280815870410181692096512 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))) 9932
  rw [show get s12 9932 = 231584178501592337520778131315314379303509639741034017280815870410181692096512 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have bit1 : assign z 128 = true := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 112 = false := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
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
  have bit7 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178501592337520778131315314379303509639741034017280815870410181692096512 : Nat).testBit i → i=40 ∨ i=53 ∨ i=112 ∨ i=157 ∨ i=168 ∨ i=183 ∨ i=187 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520778131315314379303509639741034017280815870410181692096512 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520778131315314379303509639741034017280815870410181692096512 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520778131315314379303509639741034017280815870410181692096512 : Nat).testBit i.val → i.val=40 ∨ i.val=53 ∨ i.val=112 ∨ i.val=157 ∨ i.val=168 ∨ i.val=183 ∨ i.val=187 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
