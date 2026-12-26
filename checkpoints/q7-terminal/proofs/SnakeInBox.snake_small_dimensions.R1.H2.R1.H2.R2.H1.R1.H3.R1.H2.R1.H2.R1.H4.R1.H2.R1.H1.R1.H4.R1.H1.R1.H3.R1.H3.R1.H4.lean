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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 11545744547843)))))) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))) (.fork (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 1105927) (.fork (leaf 39033266823171) (leaf 39033669476355)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 7379382255801213173892)))) (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (.fork (leaf 41233498071043) (leaf 41234571812867)))))) (.fork (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085)))) (.fork (.fork (leaf 24740957888517) (leaf 42334217805837)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 95118293049477)))) (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 7527046280383705464964) (leaf 25840603766799)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (.fork (leaf 1187857) (leaf 44533509398543)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 114908697059469) (leaf 114909770817679)) (.fork (leaf 114910844690577) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)))) (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (.fork (leaf 7674638256168252833928) (leaf 1204243)))))) (.fork (.fork (.fork (.fork (leaf 12645793161219) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 83023128322179) (leaf 85222151577731)))) (.fork (.fork (leaf 98416291111043) (leaf 116008477155459)) (.fork (leaf 85222285795459) (.fork (leaf 116008611373187) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (.fork (leaf 29138736029715) (leaf 29139004465171)))) (.fork (.fork (leaf 46732801122323) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 46732801155093) (leaf 46732801187861)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 86321931657363) (.fork (leaf 117108257235091) (leaf 117108525670547)))) (.fork (.fork (leaf 86321931657349) (leaf 117108525703317)) (.fork (leaf 117108257235077) (.fork (leaf 117108525670533) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140563) (leaf 47830836387863)) (.fork (leaf 47830836371475) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 118207768879251) (.fork (leaf 100615985504407) (leaf 118208171548823)))))) (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118208171532435) (.fork (leaf 118209782145171) (leaf 118209782210711)))) (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 88520954929301) (leaf 84122774184073)))) (.fork (.fork (leaf 101715094462613) (leaf 119307280507029)) (.fork (leaf 101715631349911) (.fork (leaf 119307817394327) (leaf 101715094462601)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119307280507017) (leaf 119309428007063)) (.fork (leaf 101715631349909) (leaf 119309428072601))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))))) (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 17044376608787) (.fork (leaf 32437673615379) (leaf 50031738740763)))) (.fork (.fork (leaf 85232590957988797898440714) (leaf 87421711769747)) (.fork (leaf 102815008792731) (.fork (leaf 120407194837147) (leaf 102814874558611)))))) (.fork (.fork (.fork (.fork (leaf 120407060603027) (leaf 120409073885339)) (.fork (leaf 102815008776339) (.fork (leaf 120409073901723) (leaf 120409073868947)))) (.fork (.fork (leaf 1286173) (leaf 88521223397517)) (.fork (leaf 103914654638235) (.fork (leaf 121506840682651) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 103914386186389) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 88521223348365)))) (.fork (.fork (leaf 103914654638229) (leaf 103914654638221)) (.fork (leaf 121506840682637) (.fork (leaf 121508719763613) (leaf 103914386137229)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121508719730837) (leaf 121508719730829)) (.fork (leaf 6936696433977169445004) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732)))) (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)) (.fork (leaf 8117414157133615890572) (.fork (leaf 1302559) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664234464075638292494)) (.fork (leaf 86441664369572614550798358) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 88521357582479) (leaf 122606352326807)) (.fork (leaf 122608365609119) (.fork (leaf 122606218076311) (leaf 122606218043535)))))) (.fork (.fork (.fork (.fork (leaf 122608365592719) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)))) (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (.fork (leaf 35736342749213) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 53330676293661)))) (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 88521357631641) (leaf 88521357631633)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 88521357598865) (leaf 88521223381137)) (.fork (leaf 8265006124671624741008) (leaf 1335331))) (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 87650737709102135901454371) (.fork (leaf 91820295217283) (leaf 94019318472835))))) (.fork (.fork (.fork (leaf 94019452690563) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 29140078338083)))) (.fork (.fork (leaf 55528894275619) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)))))) (.fork (.fork (.fork (.fork (leaf 95119098552483) (leaf 99517145063587)) (.fork (leaf 125905424130211) (.fork (leaf 125905692565667) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 8412526040113556504708))))) (.fork (.fork (.fork (leaf 1368103) (leaf 88859811120682653817520134)) (.fork (leaf 96218610196643) (.fork (leaf 100616656707747) (leaf 127004935774371)))) (.fork (.fork (leaf 100617059377319) (leaf 127005338443943)) (.fork (leaf 127005875314855) (.fork (leaf 100617059360931) (leaf 127005338427555)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 127005875298467) (leaf 127005875364007)) (.fork (leaf 97318121824421) (.fork (leaf 101716168335525) (leaf 92919941079177)))) (.fork (.fork (leaf 101716705222823) (leaf 97318121824393)) (.fork (leaf 101716168335497) (.fork (leaf 128105521160359) (leaf 128104447402121))))) (.fork (.fork (.fork (leaf 101716705222821) (leaf 101716168319113)) (.fork (leaf 128104447385737) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)))) (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 1400875)))))) (.fork (.fork (.fork (.fork (leaf 25841543503907) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 102815948431523) (.fork (leaf 129204227498147) (leaf 129205167038635))))) (.fork (.fork (.fork (leaf 102816082649251) (leaf 129204361715875)) (.fork (leaf 129205167055019) (.fork (leaf 129205167022243) (leaf 8633859947400709554314)))) (.fork (.fork (leaf 1417261) (leaf 59926672416805)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 130304007577771) (leaf 103915460059301))) (.fork (.fork (leaf 95119232770189) (leaf 130303739125925)) (.fork (leaf 130304812884139) (.fork (leaf 130303739125901) (leaf 103915460010125))))) (.fork (.fork (.fork (leaf 130303739076749) (leaf 130304812884109)) (.fork (leaf 6936768500368374268044) (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)))) (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (.fork (leaf 1433647) (leaf 61026184060943)))))) (.fork (.fork (.fork (.fork (leaf 61026049810471) (leaf 61026049810447)) (.fork (leaf 61026049777679) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 91277957943849737030778894) (.fork (leaf 97318524510375) (leaf 131403384971431))))) (.fork (.fork (.fork (leaf 131403384971407) (leaf 105015105872015)) (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)))) (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 26941189365777)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35737416622097) (leaf 35737416605713)) (.fork (leaf 97318524526761) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 97318524493969)) (.fork (leaf 132503030849705) (.fork (leaf 132503030849681) (leaf 97318390276241))))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 132503030833297)) (.fork (leaf 132503030800529) (.fork (leaf 1466419) (leaf 63225610018867)))) (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (.fork (leaf 133603213631667) (leaf 133602945163427)))))) (.fork (.fork (.fork (.fork (leaf 133602945163411) (leaf 133603213598883)) (.fork (leaf 133603213598867) (.fork (leaf 1482805) (leaf 29140480991253)))) (.fork (.fork (leaf 33538661720085) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 9002857885867424759956) (.fork (leaf 1499191) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 105015777091751)) (.fork (leaf 105015642742935) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 101717107974313)) (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 136901614297241)))) (.fork (.fork (leaf 136901614182553) (leaf 1531963)) (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 105016045559979)))))) (.fork (.fork (.fork (.fork (leaf 105016045559963) (leaf 103916399648939)) (.fork (leaf 103916399583387) (.fork (leaf 105015911276699) (leaf 105015911211163)))) (.fork (.fork (leaf 102816351084699) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))))) (.fork (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (.fork (leaf 35738222026805) (leaf 33539064504365)))) (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 68723839311917) (leaf 68723839311901)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 68723570810909)) (.fork (leaf 103916399665325) (.fork (leaf 103916399665309) (leaf 103916399599773)))) (.fork (.fork (leaf 139100906021037) (leaf 139100906021021)) (.fork (leaf 139100905906333) (.fork (leaf 1564735) (leaf 35738356244511))))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 69823216705583)))) (.fork (.fork (leaf 69823216607263) (leaf 105015911309487)) (.fork (leaf 105015911309471) (.fork (leaf 140200551866551) (leaf 105015911243935)))))) (.fork (.fork (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 105015642808479) (.fork (leaf 140200551833775) (leaf 140200551833759)))) (.fork (.fork (leaf 140200551768223) (leaf 35738356162593)) (.fork (leaf 96716463925156082222497824) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))))) (.fork (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)) (.fork (leaf 96718788228420168508112928) (.fork (leaf 1613893) (leaf 55531042054213)))) (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 8412670170696942895236) (.fork (leaf 70) (leaf 198)))) (.fork (.fork (leaf 5302198343) (leaf 5839069255)) (.fork (leaf 6912811079) (.fork (leaf 4899528711) (leaf 5839118407)))))) (.fork (.fork (.fork (.fork (leaf 6912925767) (leaf 5839052807)) (.fork (leaf 6912794631) (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (.fork (leaf 14430101703) (leaf 15503843527))))) (.fork (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 1646665)))) (.fork (.fork (leaf 57729259987013) (leaf 40136939708425)) (.fork (leaf 57729796874311) (.fork (leaf 44535120453641) (leaf 57730333745223)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 114912455614661)) (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385)))) (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128106595147913))))) (.fork (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (.fork (leaf 6107537483) (leaf 7181279307)))) (.fork (.fork (leaf 6107553867) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (.fork (leaf 14698520779) (leaf 15772262603)))))) (.fork (.fork (.fork (.fork (leaf 13758980235) (leaf 14698537163)) (.fork (leaf 15772278987) (.fork (leaf 15772377291) (leaf 14698504331)))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (.fork (leaf 51132727140427) (leaf 59928820162635))))) (.fork (.fork (.fork (leaf 44535388921869) (leaf 51132458688581)) (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 51132458688525)))) (.fork (.fork (leaf 114912724082885) (leaf 114912724082829)) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (leaf 1695823))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 114912858300615))))) (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (.fork (leaf 1712209) (leaf 53331750395921)))) (.fork (.fork (leaf 101553901283135817486237712) (leaf 132505178579145)) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 8855446076609906966728)))))) (.fork (.fork (.fork (.fork (leaf 8265082710607389065360) (leaf 8855446076609906933904)) (.fork (leaf 1728595) (.fork (leaf 63227757764691) (leaf 63228026200147)))) (.fork (.fork (leaf 102157552558725185994768402) (leaf 133605092925651)) (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605361377491))))) (.fork (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (.fork (leaf 1744981) (leaf 51133264076821)))) (.fork (.fork (leaf 48933972254741) (leaf 51132995510293)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 121510599237843)) (.fork (leaf 121510599237829) (.fork (leaf 134705007239381) (leaf 9003002018649834406084)))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))))) (.fork (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 48934106488855) (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)))) (.fork (.fork (leaf 122610110881991) (leaf 135804250415303)) (.fork (leaf 119311441649815) (.fork (leaf 122609976631495) (leaf 118211661586583)))))) (.fork (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 53332287348821)))) (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 53332287348761) (.fork (leaf 66526426882073) (leaf 53332287332425))))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526963769417)))) (.fork (.fork (leaf 66526963769369) (leaf 103971162662587912732344344)) (.fork (leaf 103972048106303450790821912) (.fork (leaf 136903762043093) (leaf 119311441764505)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136903761928345) (leaf 9150593986187843240136)) (.fork (leaf 8265118743802991411352) (.fork (leaf 9150593986187843240088) (leaf 9150593986187843141784))))) (.fork (.fork (.fork (leaf 9150593986187708924056) (leaf 1794139)) (.fork (leaf 52233044189259) (.fork (leaf 51133398212635) (leaf 122610379350219)))) (.fork (.fork (leaf 121510733439179) (leaf 121510733373595)) (.fork (leaf 122610245066955) (.fork (leaf 122610245001371) (leaf 120410684874907)))))) (.fork (.fork (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 53332555817045) (.fork (leaf 68725987057755) (leaf 68725718605909)))) (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 68725987057741) (.fork (leaf 68725987057693) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 68725718556701) (leaf 105180088500219139439820828)) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053766869) (leaf 121510733455517)))) (.fork (.fork (leaf 139103053766813) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 9298167940976811344076)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 53332690034719) (leaf 69825498701911))) (.fork (.fork (leaf 53332690001951) (leaf 69825498701855)) (.fork (leaf 69825364451359) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022))))) (.fork (.fork (.fork (leaf 140202699612375) (leaf 122610245099679)) (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 9371954918371161194702)))) (.fork (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118)) (.fork (leaf 9371954918370892693662) (.fork (leaf 53332690051161) (leaf 53332690051105)))))) (.fork (.fork (.fork (.fork (leaf 53332690018337) (leaf 53332555800657)) (.fork (leaf 53332555800609) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 63229100073059) (.fork (leaf 63228697403427) (leaf 106993846205060452603936802))))) (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (.fork (leaf 133606435250403) (leaf 133606166782115)))) (.fork (.fork (leaf 133606435217571) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (.fork (leaf 59930430971941) (leaf 59930162274341)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076771388835266596) (leaf 128108474425541))) (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705812644037) (.fork (leaf 134706081079493) (leaf 134706081079461))))) (.fork (.fork (.fork (leaf 134705543946405) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 61029942616135) (.fork (leaf 57731273252903) (leaf 128108608643271)))))) (.fork (.fork (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 135805726941383) (.fork (leaf 131407143297191) (leaf 9076870068535266394278)))) (.fork (.fork (leaf 1908841) (leaf 66527500755045)) (.fork (leaf 66527500738633) (.fork (leaf 108807456308923179341512744) (leaf 108807751488355205487591464))))) (.fork (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 128108608659625) (.fork (leaf 136905372803303) (leaf 132506789404841)))) (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899593)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (leaf 136904835670185) (leaf 9150666052579048063176)) (.fork (leaf 61030211084363) (.fork (leaf 59930564976683) (leaf 61030076604459))))) (.fork (.fork (.fork (leaf 109412288176133265261609002) (leaf 130307900334283)) (.fork (leaf 130307900137643) (.fork (leaf 131407411962059) (leaf 131407411765419)))) (.fork (.fork (leaf 129207851638955) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68726792478821)))))) (.fork (.fork (.fork (.fork (leaf 59930565189677) (leaf 68726792478765)) (.fork (leaf 68726792429645) (.fork (leaf 68726792429613) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (leaf 110016382146554406048989228)) (.fork (leaf 110016824881924623630434348) (.fork (leaf 132507057873125) (leaf 139104396091627))))) (.fork (.fork (.fork (leaf 132507057873069) (leaf 139104127639781)) (.fork (leaf 130307900350637) (.fork (leaf 139104127639725) (leaf 139104396091621)))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 139104127393965) (leaf 9298240007368016167084))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (.fork (leaf 1957999) (leaf 69826438324271))))) (.fork (.fork (.fork (leaf 69826438291503) (leaf 132507192090855)) (.fork (leaf 140203907735787) (.fork (leaf 132507192090799) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773485287) (.fork (leaf 140203773485231) (leaf 140203773452463)))))) (.fork (.fork (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)) (.fork (leaf 9372026984762097385646) (.fork (leaf 9372022478413690945710) (leaf 141303419363565)))) (.fork (.fork (leaf 141303419363561) (leaf 141303419363537)) (.fork (leaf 141303419363505) (.fork (leaf 141303419347177) (leaf 141303419347153))))) (.fork (.fork (.fork (leaf 141303419347121) (leaf 141303419314385)) (.fork (leaf 141303419314353) (.fork (leaf 141303419117745) (leaf 8892402629997261095088)))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679219)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451)))) (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (.fork (leaf 7718330419) (leaf 7718199347))))) (.fork (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547)))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243)))))) (.fork (.fork (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715)))) (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (.fork (leaf 68727597867123) (leaf 66528306159717))))) (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 68727329415221)))) (.fork (.fork (leaf 64329148571733) (leaf 64329148571701)) (.fork (leaf 64329148440629) (.fork (leaf 139104933028083) (leaf 136905641320677)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905641320661) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 134706483732693))) (.fork (.fork (leaf 9298276040562678857908) (leaf 2023543)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431))))) (.fork (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538407) (leaf 136905775538391)))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (.fork (leaf 140204310421687) (leaf 135805995376823)))))) (.fork (.fork (.fork (.fork (leaf 135805995245751) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956283609) (.fork (leaf 141303956185273) (leaf 9187586568371679461560))))) (.fork (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (.fork (leaf 68727732068443) (leaf 68727732068411)))) (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 69827243696187) (.fork (leaf 139105067229419) (leaf 139105067229403)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 138005018665147)))) (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))))) (.fork (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 141304224719085) (.fork (leaf 141304224653533) (leaf 141304224522429)))) (.fork (.fork (leaf 9335178535360133824700) (leaf 2089087)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)))))) (.fork (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358887647) (leaf 141304358887615)))) (.fork (.fork (leaf 141304358756543) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (.fork (leaf 70927023841401) (leaf 70927023841377))))) (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023611969) (leaf 70926889590881)))) (.fork (.fork (leaf 70926889590849) (leaf 70926889394241)) (.fork (leaf 70926620958785) (.fork (leaf 141304359002361) (leaf 141304359002353)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304358969585) (leaf 141304224751857)) (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944))) (.fork (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400)) (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139))))) (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3293443)))) (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023)))))) (.fork (.fork (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (.fork (leaf 3178761) (leaf 3326217)))) (.fork (.fork (leaf 3178765) (leaf 3244301)) (.fork (leaf 3326221) (.fork (leaf 3375377) (leaf 3457297))))) (.fork (.fork (.fork (leaf 3178773) (leaf 3277077)) (.fork (leaf 3211543) (.fork (leaf 3227927) (leaf 3277079)))) (.fork (.fork (leaf 3326231) (leaf 3375385)) (.fork (leaf 3408153) (.fork (leaf 3424537) (leaf 3490073)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522841) (leaf 3195163)) (.fork (leaf 3244315) (.fork (leaf 3277083) (leaf 3326235)))) (.fork (.fork (leaf 3359007) (leaf 3408159)) (.fork (leaf 3440927) (.fork (leaf 3473695) (leaf 3490079))))) (.fork (.fork (.fork (leaf 3522847) (leaf 3391779)) (.fork (leaf 3178789) (.fork (leaf 3326247) (leaf 3244331)))) (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (.fork (leaf 3359023) (leaf 3457327)))))) (.fork (.fork (.fork (.fork (leaf 3506479) (leaf 3391797)) (.fork (leaf 3424565) (.fork (leaf 3473717) (leaf 3506485)))) (.fork (.fork (leaf 3522869) (leaf 3359031)) (.fork (leaf 3359035) (.fork (leaf 3350935) (leaf 3375425))))) (.fork (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (.fork (leaf 3506497) (leaf 3522881)))) (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3227973) (.fork (leaf 3342661) (leaf 3162439)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (leaf 3293511))) (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3260747))))) (.fork (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3342673) (.fork (leaf 3277139) (leaf 3391829)))) (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3539285) (.fork (leaf 3424599) (leaf 3178841)))))) (.fork (.fork (.fork (.fork (leaf 3227993) (leaf 3178845)) (.fork (leaf 3277149) (.fork (leaf 3342685) (leaf 3211615)))) (.fork (.fork (leaf 3244383) (leaf 3318163)) (.fork (leaf 3342687) (.fork (leaf 3375457) (leaf 3408225))))) (.fork (.fork (.fork (leaf 3440993) (leaf 3490145)) (.fork (leaf 3514795) (.fork (leaf 3539297) (leaf 3309923)))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (.fork (leaf 3178857) (leaf 3211625)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3309929) (leaf 3391851)) (.fork (leaf 3309933) (.fork (leaf 3285391) (leaf 3482023)))) (.fork (.fork (leaf 3359091) (leaf 3252619)) (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633))))) (.fork (.fork (.fork (leaf 3449251) (leaf 3506553)) (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847)))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789)))))) (.fork (.fork (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255)))) (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3506559) (.fork (leaf 3539327) (leaf 67))))) (.fork (.fork (.fork (leaf 195) (leaf 90119)) (.fork (leaf 1138695) (.fork (leaf 1105931) (leaf 1138823)))) (.fork (.fork (leaf 9663807495) (leaf 9664782352)) (.fork (leaf 10200743943) (.fork (leaf 10201653272) (leaf 10603446279)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10604306462) (leaf 11543085063)) (.fork (leaf 11543830572) (leaf 11677319175))) (.fork (.fork (leaf 11678048302) (leaf 12885426183)) (.fork (leaf 12886007872) (.fork (leaf 647175) (leaf 1695751))))) (.fork (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14227767303) (.fork (leaf 14228185172) (leaf 15033171975)))) (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 15301927012) (.fork (leaf 16107044871) (leaf 16107233392)))))) (.fork (.fork (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (.fork (leaf 16912539772) (leaf 17046683655)))) (.fork (.fork (leaf 17046757502) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 10200743947) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (leaf 12885426187)) (.fork (leaf 12886040640) (.fork (leaf 1695755) (leaf 1138767)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1695883) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270)))) (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 105562780467216)))))) (.fork (.fork (.fork (.fork (leaf 9664323600) (leaf 13892714512)) (.fork (leaf 116557896908816) (.fork (leaf 123154966773776) (leaf 125353990062096)))) (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (.fork (leaf 139647641436176) (leaf 86871619387416))))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 105563317338136) (.fork (leaf 10201194520) (leaf 13892780056)))) (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (.fork (leaf 131951596797976) (leaf 136349643374616)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 94568603549726) (leaf 95668115193886))) (.fork (.fork (leaf 105563719991326) (leaf 10603847710)) (.fork (leaf 13892829214) (.fork (leaf 116558836432926) (leaf 123155906297886))))) (.fork (.fork (.fork (leaf 125354929586206) (leaf 131951999451166)) (.fork (leaf 136350046027806) (.fork (leaf 138549069316126) (leaf 139648580960286)))) (.fork (.fork (leaf 95669054717996) (leaf 105564659515436)) (.fork (leaf 11543371820) (.fork (leaf 13892943916) (leaf 116559775957036)))))) (.fork (.fork (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 131952938975276) (.fork (leaf 136350985551916) (leaf 138550008840236)))) (.fork (.fork (leaf 139649520484396) (leaf 105564793733166)) (.fork (leaf 11677589550) (.fork (leaf 13892960302) (leaf 116559910174766))))) (.fork (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 138550143057966)))) (.fork (.fork (leaf 139649654702126) (leaf 12885549120)) (.fork (leaf 13893107776) (.fork (leaf 116561118134336) (leaf 123158187999296)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125357211287616) (leaf 131954281152576)) (.fork (leaf 136352327729216) (.fork (leaf 138551351017536) (leaf 139650862661696)))) (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (.fork (leaf 15034081376) (leaf 15301640271))))) (.fork (.fork (.fork (leaf 15302516836) (leaf 16107044943)) (.fork (leaf 16107823216) (.fork (leaf 16643981391) (leaf 16644694136)))) (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (.fork (leaf 17047347326) (leaf 123159530176596)))))) (.fork (.fork (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 139652204838996)))) (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩,⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [13, 21, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.sepC 7 (by decide)),(m.upC 7 0 [6, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [6, 5, 39] (by decide)),(m.upC 7 1 [6, 15, 39] (by decide))⟩,⟨(m.upC 7 1 [15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 0 [8, 14, 42] (by decide)),⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 42] (by decide)),⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 42] (by decide)),⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.upC 11 1 [10, 9, 15] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 27] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 27] (by decide)),⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [9, 15, 27] (by decide)),(m.upC 11 1 [15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 8] (by decide)),⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 28] (by decide)),⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.sepC 13 (by decide)),(m.upC 13 1 [12, 15, 5] (by decide))⟩,⟨(m.upC 13 1 [12, 15, 29] (by decide)),⟨(m.upC 13 1 [12, 15, 45] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [12, 9, 29] (by decide)),(m.upC 13 1 [12, 5, 29] (by decide))⟩,⟨(m.upC 13 1 [12, 5, 45] (by decide)),⟨(m.upC 13 1 [12, 29, 45] (by decide)),(m.upC 13 1 [15, 9, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 1 [15, 9, 29] (by decide)),(m.upC 13 1 [15, 5, 29] (by decide))⟩,⟨(m.upC 13 1 [15, 5, 45] (by decide)),⟨(m.upC 13 1 [15, 29, 45] (by decide)),(m.upC 13 1 [9, 5, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 13 1 [9, 29, 45] (by decide)),(m.upC 13 1 [5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [15, 10, 6] (by decide)),(m.upC 14 1 [15, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 30, 46] (by decide)),⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 1 [6, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [7, 31, 47] (by decide)),⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩,⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 49] (by decide)),⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 23] (by decide)),⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 3] (by decide)),⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [17, 23, 27] (by decide)),(m.upC 19 1 [17, 27, 3] (by decide))⟩,⟨(m.upC 19 1 [17, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 53] (by decide)),⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.upC 21 1 [29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.upC 22 0 [20, 6, 54] (by decide))⟩,⟨(m.upC 22 0 [18, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)),⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.upC 22 1 [18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),⟨(m.sepC 25 (by decide)),(m.upC 25 0 [24, 17, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 25 0 [29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),⟨(m.sepC 26 (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.upC 26 1 [27, 30, 18] (by decide))⟩,⟨(m.upC 26 1 [30, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 31] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 11] (by decide)),⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 11] (by decide)),⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.upC 28 1 [29, 30, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 28 1 [29, 30, 12] (by decide)),(m.upC 28 1 [29, 24, 20] (by decide))⟩,⟨(m.upC 28 1 [29, 20, 12] (by decide)),⟨(m.upC 28 1 [30, 24, 12] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 28 1 [24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 61] (by decide)),⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 21] (by decide)),⟨(m.upC 29 1 [28, 25, 13] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [21, 13, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 14] (by decide)),⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.upC 31 0 [30, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 37, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 34 0 [35, 38] (by decide)),(m.upC 34 0 [35, 42] (by decide))⟩,⟨(m.upC 34 0 [35, 50] (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [38, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 51] (by decide)),⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),⟨(m.upC 36 0 [37, 44] (by decide)),(m.upC 36 0 [37, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 0 [38, 44] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩,⟨(m.upC 36 1 [38, 52] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))⟩,⟨(m.sepC 40 (by decide)),⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 45] (by decide))⟩,⟨(m.upC 41 1 [43, 45, 33] (by decide)),⟨(m.upC 41 1 [43, 45, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 41] (by decide)),⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.upC 49 0 [53, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 57, 33] (by decide)),⟨(m.upC 49 1 [53, 57, 33] (by decide)),(m.upC 49 1 [53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩,⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.lowC 53 0 [52, 55, 61, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [54, 51, 63] (by decide)),(m.upC 55 1 [54, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [54, 63, 23] (by decide)),⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [51, 63, 23] (by decide)),⟨(m.upC 55 1 [63, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 41, 25] (by decide)),⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [57, 63, 43] (by decide)),⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 57, 53] (by decide)),⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.upC 62 0 [60, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 62 1 [63, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 3 0 (by decide)),(m.bitC 3 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 5 0 (by decide)),(m.bitC 5 2 (by decide))⟩,⟨(m.bitC 5 5 (by decide)),⟨(m.bitC 7 0 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 9 0 (by decide)),(m.bitC 9 3 (by decide))⟩,⟨(m.bitC 10 1 (by decide)),⟨(m.bitC 10 2 (by decide)),(m.bitC 10 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 10 5 (by decide)),(m.bitC 11 0 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 12 1 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩,⟨(m.bitC 14 2 (by decide)),⟨(m.bitC 14 3 (by decide)),(m.bitC 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 16 1 (by decide))⟩,⟨(m.bitC 17 0 (by decide)),⟨(m.bitC 18 5 (by decide)),(m.bitC 20 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),⟨(m.bitC 22 0 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 22 4 (by decide)),(m.bitC 25 1 (by decide))⟩,⟨(m.bitC 25 2 (by decide)),⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 5 (by decide)),⟨(m.bitC 40 3 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),⟨(m.bitC 42 2 (by decide)),(m.bitC 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 43 2 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 45 3 (by decide)),⟨(m.bitC 45 5 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),⟨(m.bitC 47 5 (by decide)),(m.bitC 48 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 51 0 (by decide)),(m.bitC 51 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 51 4 (by decide)),(m.bitC 52 1 (by decide))⟩,⟨(m.bitC 53 4 (by decide)),⟨(m.conC 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨(m.bitC 56 0 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩,⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩,⟨(m.pairC 2 1 31 0 (by decide)),⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 21 0 (by decide)),⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩,⟨(m.pairC 4 1 31 0 (by decide)),⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 21 0 (by decide)),⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩,⟨(m.pairC 7 0 41 0 (by decide)),⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 31 0 (by decide)),⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 31 0 (by decide))⟩,⟨(m.pairC 21 0 38 0 (by decide)),⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩,⟨(m.pairC 31 0 38 1 (by decide)),⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩,⟨(m.pairC 31 0 59 0 (by decide)),⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,46182978195470,151736094461967,81369497767952,151738241945617,327691245096978,362875617185811,433244361363476,362876690927637,433245435105302,362878838411287,433247582588952,433251877556249,50583172648988,59379265671197,59379802542110,332092513292319,340888606314528,393665164447777,464033908625442,340889143185443,464034445496356,393666775060517,464035519238182,94567933251623,94568470122536,367281180872745,376077273894954,376077810765867,499224186818604,21208797229,23356280878,27651248175,19596021808,23356477489,27651706930,23354118195,27649085492,55572729910,57720213559,62015180856,53959954489,57720410170,62015377467,62015639612,57718050877,62013018174,230917039886400,160547220000833,230919187501122,178140479787075,230921334984772,230917037920325,459649822396486,477242008440903,512426380529736,442056560644169,477244156055626,512428528144459,512430675628108,477242006474829,512426378563662,24430153807,28725121104,24430219345,398961164933269543421546579,55572861012,58794086485,63089053782,55033827415,58794152024,63089119321,63089512538,63086891099,34536232497912903700573,204530908565598,239715280654431,178141553660000,204529834561633,169343313154146,239718501879907,204529832726628,459650896138341,459650894303334,486039175204967,521223547293800,450852653797481,486039173369962,521223545458795,21745864813,25503961199,29798928497,21206896755,56109797493,59867893879,64162861177,55570829435,408630210234900743977504892,32174977212080062009469,208931102888062,195736424386687,477245766996096,490440443531393,543217001664642,477245765030019,490439906529412,472846644777093,490439904563334,543216462696583,208932176760968,204533591281801,490441517404298,486042933760139,486042931925132,490440980271245,490440978436238,481642737930383,427975384820241810414702736,34536448719079703908497,244119770468498,230925091967123,512434434576532,512434432610453,525628574109846,543222907768983,525628572143768,244120844341401,239722258862234,244120305373339,521231601340572,521231599505565,525629647851678,525629646016671,516831405510816,552017925083297,31947657378,33021399203,31408623780,33021464741,31947067558,31946543271,31945494696,33020809385,33020285098,33019236523,26577834156,26576785581,22281818286,3664450022650534889795930886319,66311590064,67385331889,65774129330,65773605043,65772556468,67385397429,66311000246,66310475959,67384742073,67384217786,67383169211,60941766844,60940718269,56645750974,302267762492004626020765887,274910391472320,266113224184001,266113223659714,266113222611139,274909317206212,274909316681925,274909315633350,257312835670215,257312834621640,257308539654345,556419732115658,547622564827339,547622564303052,556418657849549,556418657325262,538822176313551,279308438048976,266113761120465,266113760596178,279307900653779,279307900129492,560817778692309,547623101763798,547623101239511,547623100190936,560817241297113,560817240772826,560817239724251,543220758712540,543216463745245,279309511921886,274910928015583,274910927491296,274910926442721,279308974526690,279308974002403,279308972953828,556420268658917,556420268134630,556420267086055,560818315170024,560818314645737,560818313597162,552017925607659,552013630640364,2317670402008590994683928187119,3723878398533908715133967536369,35421892403824187412724,295012731564574974149791990,2525699939344351588941450088696,164844231220559118622442062485594804485,2476109802223759511185823535368,3367337155829698736959615799561,33588581533914097254983533853282573,311907879299243541086212367,23909610725211147211024,2416152850,4026765588,6174249237,10469216534,36780085528,38390698266,40538181916,44833149214,3490025760,4026896674,7248122148,11543089446,37853958440,38390829354,41612054828,45907022126,120960507810095,129756600832304,116561923903793,116561923379506,411266478346547,402469311058228,402469310533941,411265404080438,411265403556151,391704363136410020340699448,391706724319651455163306297,31289353326164871090490,33650536567599693697339,33650680682787769553212,394124871286943072905269565,33945864629959086248254,191337842970943,200133935993152,472847183614273,481643276636482,468448598135107,481643813507396,472846644646213,481642737668422,235322603573575,222127925072200,508035851194697,516831944216906,503637265715531,516832481087820,508035312226637,516831405248846,25962752060549764190503219527389520,2525699939344351588937154498897,2525699939344351588937154597202,2357267556681259372349974155603,110874169685,37635807919851809476951,2079965361398734984301899256153,111947714906,86177911132,110876397917,3050432971794649084212494340446,139587144321126226558567657786004550357399794487647,114094936416,4209126706414113260082641113441,461828554846805744978694499,461828554846755158853521765,473913975381508598435877222,494455678061052546466845032,115708039529,2297839181240535331792960917866,3723878398829110705291095970155,295012731600610359648588141,4100197654363700845708936089966,2139382855178826834701491671407,2476177510334592010144664064368,113021456753,82956423538,116243075443,301056917940763964056211829,4100197654363700845708936614262,2416744296976998214624686018936,291385511383846930658562426,36750364204313750999420,295010370147117758516138366,278084965896596592349352320,3268312835528038054057002471810,291386101679666085457367428,3060342529211794655077981491589,102823137671,2416750342639168027681126224265,102286266762,113023685003,110874038668,297423793991242605182685582,308311653576219430940381584,28042366043830084112786,229723062631056051436032403,30550979072081988686232,102284431769,3773395991840173693419877044634,696981374102783336584288512231770890441115,30551231273664879989150,110337495455,1862087914042038434918423728545,66464969889521584183671066191439466917,478750269027835068952154534,484784271504135513069195688,102285480362,3819501137640591788,232141652212086051597980077,112486027694,101211738543,696981373615926277934134157719443315626417,301050571450086497807700403,308304126367774272855937460,2525627403204806843238224007605,2198811231504886504404969623990,162185370026511246986551563982979010999,3783299521305122794240196153784,8600633083084024076584563507335613,2466236504464184582819367489985,470287788290532664729211331,105505984964,8600633083084023788327799076557254,470277161668759962972721607,67797605706495997883648211980384342475,301055294375075096216506830,2139382857244862184151906390479,102283776464,2416744297419774144189433156054,1121696972879479797573877312588531775771099,83086648552810605844948581005076337117,27009186215327559356894,302266581756288517379789279,3723877189608053071708579172833,70456386216624327301416111297609929186,461828407236833154376339941,3763492480381354750471275680232,10304702164991478401066422056653291,111948763628,302259497323744320362975725,301056475002715806500065775,10304702166201142054406405964435955,3050424501049752422387882791412,111950074357,102284038646,25475964356764217491936660864537080,37634727005355653272057,193449531919818659144962554,114095002107,112487010812,284125610047548079492993534,295012731672674566863458815]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1950833710725843771404783952273634468188096149147555656709970716444843448142190061791010059684329564317166860518225409081762275343606858111128328185174620243806889085197373125392171989709737916317569050602811426111319351774503639315674259744132326222211305484928236844624567581561447605405729274302249477980736937873775616144379007807315717921240054902998848296522612703896066448314167957216821010658624549380056073249786337993050387699081654541516164864765526255150501915316889211527448678140096486892371155335552545238506246032746490703294533349252256159070676692445431225205496163744168653561704778802538209354655827190597793357878068507707383908998475343046573361524262302741976522513860722115791176544920872487305218212244341804761474552517246815462688139777813691490381553978533103993104361206582119357332023349998239148973848147423853000125624061408633703003693963056631876507291770766931649057889063332936752578888104833171905595706518520747106465157696922575041858173879379234744779407276520185775199217518390009090585012367440995371953286778669117200124803597491759435385054449768880125967527901224181176657588054439437489141876625669443492396380310219876424385959609818546988127631677781340859799192202660996334268081906923031605079935243859148597189848661444145891408984368032834919276186630607219181505921317211890282686190052967291527211326318724715648970303893595062543043406965451588608598574940984928896599408783938796037579448162190154575132072946487234385896488895845182496642857385235408141203761905174745648647459786754036888146323560608776069739680824385715336075886613492963140484154518770610454076494773950406276647669851038883096967171894653257395969192062945835669063582386383076929144562719150586860786051957358738650134572549320169033657534902977609526461700327390234908324095358372762406990838036740539569545222633852236926691107563982304530138148315119588030562626174705938599452511625279006456481984908133305669866013609524019461930559348595166248280098784116388292110714319669500650697105147380301810838989819068402418248223954981379235778571027051742560894635540191484377166428328361526874801640539508160199751380403396333832956587798964036279773206162528584833835407486282579912474659931573078979415859057909842044293609727725757389060476627994541150166164702490565762314388970800910372376927098533243847588841944674363210967037678985894825540258114802596308403079461950683554874902830118839536708399222589177733158551793928700760478184728790574877118479126325066108146515779893250515944348570487406600574810698859616153637644274561745763874594819976769288167676159079231279740563707963666964383937548647365174592519989299627534510668823879505952750907138793051163651306257080899991143149376549457295717198687747924649919722809812233615723078799936717939085106043994320634989579921845953419970893193306375812879462981989492974952668598693371839194542331334184612790212717101852980868783377423354012367959543433288811217174010071739843202082160906136886740066785081826396458306549317200512597229862097072362877852255746538040746193536404942156308323989021455491319134414123277450041557172663540979842852823017788064124080168142198831274538446312635848792416955126156002163710180256650532012980859411752115435103613665595293667393709971442454234961077104804829055574129369900840535112673665957261605980602811203764643424035330308619702951802962670236570906878608320214725508630846729066728293943052996050779185854481845560422069768066860777462847615229081017318924370670869770036258346259443040211116013033489174142685311191811012778772045717396470048093862764158405846301120687276536267720593396480537399539735434487207870785999065722300320227492791764377177790701640460202713952829861806446020825012657253440688567175970154354977386322796593105284091117884855083331990837456109837424078653859986143242699194032648247040435949649391961938927260591334869244077924698112169650160810666169608971661622094538849108189496591264440187487722054116264990688817586040792379964995854170159046367844768167278084406820344949082988553857389334539718546808196240223013599688485476707745800721435924608045551344844705900281405135397427677133860132826160263481889650259264773962813696961639006001880068159762000058490854968924735983441509560278800958712684167174714552603308549998752309010617514882099268699084925484562630770299357442441494545002668228610)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3723878399419406515654096589312,270827278439754185189626369,3179178735880328632802003259908,2357267556681259363553881133573,1881880445346907620353327534598,270832000265732524266361352,299841498110505285383361033,3179184781543543384335481311756,2218609808767145331504047919630,2079960525695456527984223687183,2377066133794935306396789117458,2466266734841771506305476989462,302259054529800367040696855,1733320387077744279796490441241,297430878405763610013012506,3050428136091370625695795515931,2466237713242430244858865783324,3773381483992360453135567819293,2357267557714277038278685790752,24339961177118580650671964993720865,2436495720376259463441191572002,36749283289814641971750,302259202175839138057359912,308303240906033336071000617,1733320387077744297390018794026,696981374102783336584288512231770889916972,2495908377567178661045159596590,3763492480381408740881655829039,302266581756288516842918448,304684728327017044555895346,37488324078818037895735,307100217846256132972483129,37193104116044647141950,3733781915305984538622387294783,195869154644657168963539521,33060294626684686799427,16877015031739133515244394089550404,308312391481982579375968837,86177976902,301058836456188620449813070,291381673758449879160754771,250274653576205597506572896,4594126867935236708,250271259014801328384217702,24989077542822864908519858592584295,3773395991840173693417729036904,70456386216624323759461067773664432800,30551177281039104840354,372358007887384040822149797,115170382505,94768239274,16877015031739133515261986275332780,2050233037134693367833318298288,2436495720376259463445487063729,297423351269384840449135283,461828554846790351815905973,30992789678531565930422283925426871,3783298311641415349487571767992,30830520495764186554687255288386234,30506011840789780536677421177148092,4129908215306549972306515071679,479948568225676996370371265,301058541254246842370396868,2050258427971232355771149751055,30506011848043778176238361639555857,16771287521476720231313729480168054542522815260,1140467830730087381990378971354265331249443365431808813,250273620792726850219021137,769322779111442634833928123425663263634155343118504794,297423793991242607867564892,101210690401,165508439986256928292328162179840643948,769322779111442634833928123425662230454357628798276511,1677082991392825034818968873553816969843622,250275244286140389312664487,769331914254982958824578253734521216026570000376173545,479958604479581744309408747,70457359891139638563532955323616924655,76740511726170566685478748403331434632718422845995726985466875,110873777148,3179163011875464010202855445502,3278199430290478623502253626367]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 101768093734214490749428563722377718698341748484628138273763881940442106805567500562881209900282307501103637499244984449916800147405562523934204977453185422293792080872301165722173251402020611702877800693740618645399494089956060665686230928862855969526398016890628576519036061892350089184380546407175233889072038705597810316815190488768708709323322654312175893772795704422920262993042569033425478941098723100505477008657796995252679135673990751636404201963649670818206018732524084374989161162901221810502328228423427127396497098680093980609125651067832186438444483987740752800500807888462610648581214659683791500808782741762016846111488671316320941894243074877050448940789644788991395461818866983198038345975151552804602971137303749424598010983404092221028076068377210573973432767941774263795643799259047646900498621218084675123048731118497834028649901608158943167886097689875218758035601225269888741588177246464041823884904545945210528899982178214745347900288583752633567028151023148715696876372187188260236061509111954034957112083642660751661543318863679026039971964677805336172877792591408333007998507400979090159486083217565102500984185356444601455239225894113725483504611609806719958398327906283975399143290752617329734723942749109284370831229237256880769749222954044347970633320309362697632056209590934131592959320242681290587300785899278570349891591706574427171544643911025139746334188216046483799901820414833541105006065139152082295777863542311378891211221944119623806969285204721316955881872066464926794726681656868542051847564410359852663481141574102824073487811170831674821134732142020921761033573541939877843111960152614058002535501433010557146868312736610252624142840226413107628753712263548524954743212690001240059900909380294758016077986747487296294077576846174198492266566325821813035636664153354893143067858493816023914410052866376810198776619022885479085059349196352613387244537193553779201953990749206062756959159415812301007622218589792036118210139663841700404716825581412365426851109322103376062234641097621118653355876538896499851203612959067130779492248482163691337051689345026663894193250927505221721613901832002962779198534651627365409677182647065083157507090522924947775497944078254279626073243462879552864890544741745902424148459749519993382576038852029457575323261752230989394882638393681207163535456216417324029929131255836614821724342383533335717217403386851916881289273575747556619753276846838576381628944566880491143682907623937755268716550425753886123105122889278189720542537893494976321482694472506515551262310917732536762098726207357081001930331405873927712642133352605357509170957512344436384993656668248403881273839062419452033395592555838007604441563268387651426574288442710928086474176943368548745791918802682971738244135107828490607761183750974114444517980736958709685603967433645337139577842929922653655743763068508531704038911735335569541482723675945360103611313603584421683761737805248011207442755796911732896094507001159304164095552753306502184365068546484656333832384959216575881733151055030535839126957255638128630636259235901774211288567418643991145530676253100606973411262991542)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [93912810349238759807631294891287523132722820846680,696975387951878086046353748768250269406371,3060266366442401038075685770404,11463802741638461264508244792004929338096653561,2050237872838043883944055117052,115168023805,3060294170850303987673679402239,3733781910583005487027845076224,30830520495764186410572067213317378,116242683139,3773381483992360453135567295748,23204007592447390939370031166297349,30550546640744313820422,2069136130293713324952186114881470130984205,2832560357779561272978568680720,23204007592447390939370032240039185,308312981777792938081490195,37635861965243678430485,302259497341767518455141654,3773395996563116707417011787032,455783925748717205942375706,3733780710070000138491606799643,37635771961429442106653,1257898213499594034883698890016,195868859424670205243168033,3723877189608053071699988223266,101209380131,30830530399284500837703066202314020,3723878398533908688737902826790,3733780710070000138483015849255,3109858930269051490465220039977,2505848168459973328318717629738,459410555597551108461860140,3763492480676610742045980366125,2436495720376259463445486867758,115169989935,3773381488715303467134850045233,5709671416650001142840271284790201343992960308,30506011840789780536692826153063733,3060318349957280364977865233718,25962752021863695313052498836362551,3169340499331282292443806963000,9367738247823555503598480029703544266689314613725429208379,250275982030031238493869380,301050571432061101766022483,301058098658470069819184470,93912720993800165649629746909944745500815895729631,25962752060549764298616000473765348,2436488466673677724694029637093,5136274681824526701844035998645241608709490201486112417362017429132799]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3302594581739766378643756281029030576775129631484729156646857966459484819399722691622555812644323468824186029540104933900122315715296274763473983407297471359071559269508647061020797130251903453533318885494496707225995349640815146153325201926661286735207500489051875965129776371904690668138063994205482525481640174609240667565221297726774613942361230935565551134084692570389324531654748457789129942014513810773974571250065377312023173190190011224218883699508534012009358054517750346086668032432844740578288364971770126624392399218759080772514846401536545254752772270740282512846797172139700796247588163995754672990177924416694735370564429244236184820824519028453784641432624214088919928289416586942616644101436603438658356528198725944305311453079252995620008412757540976806871728795793879423125342019547720581841083444893913973034061560873733245545553110124585097798564139342225703854212869799729649306803128669826288933492922274725948720891291454667420190017519690034963149954780929328166123249674923721374815152126801523603175729827922138247744801056677069652623662127165949486877690658607639220596741429598893442972191057511432084273190754192739365314034846208849153007803785222586406479006002379688857958798650983225984743428926812931722420065736536728473508496639958700451853167218044252439445406668558224316162016472154430301067279374627856518546120304145127254565449415602433590133184603350446097750719602314226985121327535611113487649184687012329893216986727837631052102979844097239468225310568670356200913009038547568294999636993377529309949060281477696088906057308761050774973122541570639694446875092451460003001230176813719854035997800472318033856308585452636595190811281725080153982415905212221681044791118899488775851419896269524440544906746233351398409760837754603290424630785018733766071394378856939259735095991709602007930449730203599842799323012818168534116084042225774141131385163968149178984350661064746953702392789783873197094655130628285071386011233640699809197818072416500217030715455269252018310625515195915592374572918571026819690005033143219759918883190778509983052822103944496887916598119153851434513173868482622564095490222261356730508949952918936337773865774685238485528423461855757715808728590301846853858014840338416364562645499116493121161030538404865078003664258425792672385275042144099935167190380176235818977809465458908990252090000556920568544977005551642423970802132604046799013039715671021206329640373370614970116200977025283690803163324217911662380337062776809888334555225491313953540288120276474017232405717322339931667620125510822661323424239393609859012328730628659989923603874413549579172973131916391335697715138815083956792640817675594413328725464979009856215601147670566478851730408635451782811867423668565243746468772416546171637586458494033511868760723573237498239996803719335202840083974077959819757279831250587782958878522829330121952752112593761391043648855984644991480576051751128012608801227024)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3783299521305122734857977960036,102821303920,3793203032468739777818262509169,696982703330828645146361929322973008729716,250273177998804856796092031,11463955199438496783398441346585982215294457533,250273620792746638210930370,2416735833167861145130045183683,3763492480381408725488492254916,2466271570988042082564615313093,25962752096817538850997489246410439,111947454152,3179160593728676871368181159626,374776154674522877107836620,2079965361398698948907810526931,3050424501787622185336264857300,2476177510334501825987165656829,80427948944520380696730340090217371391,114094020356,113020540677,3179136414621700494063458064135,5068892916510053498324096603390278378219331546792367229054882319865611,110873253644,86177191693,3179143669062061910572315121422,2476107384224474260752938899221,305885979634683029876971287,302259202175810550217938713,571742174032912832430850755511723606808351,28558900526089675536221329599469344,241814238730091270764697377,461828554846790343225612066,1822468994867658184605565196067,11463802741638461244696366541699002757218473850,372366714822651027402135419,372367305118461386107787132,11463802741638461244696366393908778416228439942,3733781910583041515824864040839,2466199027616526871086307973001,116241766282,5397335743342004957008384139956039195459458955,11463802741638461244696366393908778414617827218,36749283289818937464725,250275244286382310327588762,2831210691307887130202625864802791665834282178799873554515527682328642989940021188,25962752021863695313052503131985861,957903624513240038748483444602442140762835822988138443,325693633980784487162423310389694637537593694293044878868668503182796502865878,7847146492012462397427576378183206017129151061919586555866,528258591277862631376236142195666690192502748396204912392548292586,93911472059502274516552633498901019171271319656434,3120279326606275261952282090280803036525699880400508307526830533840306354930325503]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 89985352199882945206766666322822967072252630459644967713373675457579532025810682344969542992606414416435122328734285512157383877777614953527021006379319227004604456336244141724192402009259277998850987168321786213422603142741979410176328775999192768257707545197788562026758812010928869583112359438327919542948421539696827280355264448923363480153974444415835099648927301261841200041592254324829632268624605923646773211565888125806356702427986744236727438637026833927557218389801579350317056258067588106710229738526439218860343016441181687809953361522128632341183535118687763572991753509691016146341648077419975856671692008838817954276756490094324137085225717148311982116051664517779922192764882886576351496378061749005338561056054834908673893648651939538222506824032755386825406685034710224675262629700031235390524190620071261057066720740047159112347102169656753040202206680748790222470136326939743238914412436359925624446503658938005542000686512771784693056467455100087224802938021080699627343072346530257278942469136862876670025931466220020002586383635527595113239020260339385114730402009483087508856627268729725680680340271586153217265754738749254451936898577648845078536702252463209943150257619345315060674449899266541495689836532559573452002305553587597915916508536321083543975454899724506662780414669285398269810890679321999696688739016698217472865333198572762145393917506942017987835953725540858780953458172800307921982154417463574397017128975827692667763513170636969094254503791540650023776350053074635685759078281896770149688410814922592226104631812499648889886373836428388412082642958193005405878290421552822465669107065506604843653799604701545681263467853760699100176516228845261196308815552097287037442853730926534632283814608737215076407206322506943013453868860647204022762468219072776877450210728290638305312210307231458064612206817083894961731220420587575830894358153138538176266660787999227173171636179758352351824255697357456626597888676218714118891094073847798783461313514201857446242141148880739292830115195554030040437828091634170166931265376076121491168830481549817054669674562986376552607511270006776488534507024537648289337543588977587841392216209904591691050437217908925255062798829128458961452352554636037564875195886974988947520581712191456165378531264744275668704443854150628801443023791788486303720451169331695849135022058238955035534874033813472856883848052606940807607082958974980973744513850424928744630311313015954913538846481900085913243912078340969281195224296000840273188667119906343860803083086438438152505673414879520204422919721777876145963313727965097014418171300255999565274746639339080368137072754426114359474474584295939593525915433879799349995523946655467692439659055973292365363440044842931167800064789223534892540689556546913344792220091910954487744895386194599695589253814341626400621207680311004514662737138236136099062983034304163496108752145943676545938423268158216462525840066528395155182269107932797)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [67797605706496000835523644320311875843,305895129976429694563031301,11463802741638461244696366393908778413543659790,3464757989264803248125348478813665613372632677332009637747423884613905,305893801864919384413313299,34831632655246777522453,3050424501049698372594478258455,111949289752,297428516934256594264889630,285340734711801393967175968,696981374102783355927101626065837685217570,83086648750900355681845256572353124644,691534197289090753966468613826046449031468,680645824944624516937202231289189549873461,301057360662648111433390390,696981372074324490308988527741520248084796,23204334447303388507430738125691198,3733733552221550857218802981183,489630011036498777707059522,3723878399124258614864468777285,32470161148251430590791,454574999821002989960436044,3783299521304906568672933288271,85080896283817780883480220993607145808,116241963346,101209577811,3763492480381354750475570649428,114096773461,2436495720376259463439580764502,23909826915584906828120,28337117550869238258010,302267467254038449236810076,33649779844097590303070,35420667275173707651424,36601258895891119216994,20284846164662158320711406885869925,23909718829193849739623,2476109802223759500190170061160,2505820363166608626787749042537,166172485690399667443894345174160054636,5709671412661668118378207550603078585323886957,34684040540910610684271,3464771153100419061204357775001042747053650276663914149544027688802674,33059484033738884520308,3773371812585659403318149388661,4540129834176256375,23909772878986988362104,32321614270791040506234,256314707179050564649097595,83086648750900355681845256565642008957,25962752021863695313034906650057086,696970071039894946381681397786508253993343,156867403239209395441178988403123952000,2436488466673677744489534003585,37191554706249824999811,34240472037204135483781,102822353287,3793203037191682791817545259400,3773395996563116707419159271817,3763492480676610709047746140554,32026394321216353147276,37486702611429177891214,301050571432061103376734607,436437274973455094019987856,470287197922664710911760786,459410703171527897864083860,295010370147117757173963157,33060384698677232179607,5709671416650001142840272022768066078206073240,51628990822562457322605160916236695381648778782025375905225113,6302322144247012275083209025621312606914924440915736271258,6302382007354300410763902662133630177337989446772026775963,6302382007354300432541974145073691838993964322405192309148,6302340103178730362026622878343927720015895513265608071581,51629113452142761337384315291807965457544162952807715234388382,51629113449147779107083962486679064314100319974777795470694815,51628770170146625147979690216944982644843189377214426343807392,6302367049981213082237858907028198206211140481295936919969,6302385008913332604372917793907422623896886013395025009058,6302310171625420832586843373109969047722199299397092907427,6302340103178730383810011678954952126186622487946878785956,6302292212328104383303897191955171523547464547747543390629,51628794672114519737969237701887955360702386568928903583504806,51628990831543750571743107570307430600277889767536543084583335,6302382007354300432556596058715148994471234931104960223656,6302292207212224155556927930504095792985119620343232993705,51628524925956544166598794251501720882496273263328843072281002,3464721778320869572215075676051170043098129829912930671084471864727979,51629088923229160256869410482875705046328452326014264856549808,51628990852497299546156262708593660046931239024000492465559985,6302343099623131398289537034433217883919067934417468266932,51628990822562457322719499114916777385112681730199954249750966,30830530399284500837729461193284023,3763492480381408751883483224504,20203716526246517828588604154878393,85080409446555291025279223808734009786,34535439789602838223291,31583672463447323908540,29517529023204852636093,30108185121534821669310,232141652212086035491199423,36750039967126250625472,36750112020318482078145,308303831273912288226482628,302259202175839138057460165,406215605132538870822869446,360275538129065881879255495,340930363831955191593769416,360275538129070279925766601,336094070185619924984601034,336094070185633119124134347,319167042423477278177630668,319167042423459685991586253,324003335781555780356020686,423138205676134613663029711,285340291935918021595535824,308303831273901288814713297,253902021312832249476520402,282918750245189330402220499,379621450313938522672110036,253902021276796855387789781,308303240906033340366494166,279289906697023172663089623,422943085929442217039634478459692577738724712184005330696230148579,1257898213499540007081870236132,1257898213499503969488221247973,3763491271455336935668464654822,3723878398533908715125376588263,3783298311641415378067088447976,8600633083084024328786146398640618,35049271596843900279592537636477419,696981374102595161235098419262847787506156,454574852247050402700892654,493256788495342665231178223,493257378863210619048630768,483583611051007752809290225,488421675800973269150013938,4090301396164705704361229621748,115168221685,4129886453165805148516367047159,4129915476241102157048018442745,113023031802,4169524719433412293938318612988,105504414205,475112864947218479671548415]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 308443222393262105030016961507352509118312271984984798302015195427149806563878245801177908240028226056926557167511998817992635110751046762558239454472574988006583646768158238891980507943200883287246281251450159225521523920960971671991882336827727318105263141234988424707076900750004800161246843407544880976160376732745076845309766684916098032843315519715477001565805422446644145073173307529797883712603922368219539969527601656026602637287218771170635800614261817214283950842228747573853185263900957975554904921668157439681785510749869000729739040518437585951202957236280088512828299935271215485682956647057124581592737673616620668983957024639824279626584493353149547219977055067534937677763310248744108250739409510115878394449378472893093728793767966942467757708346300894250644338116898013287214684611610347533904614617133697005525070350965311800373857593944864493528530936752993014471588667387027267287244550545327757199698571036524668115648191766050268079792066518158088159270603284770313036703539291536992564673118716785084710188782204331489639898356056113979422954610545161319585323898324735962765699105096532055039948765739502273217436916732576274965185455906502239570200323305937628399724046058658258112230640658998687802882943910987616507596749814116882188619935609015241888463470086745504117017902944517399965075836558187910120078583111641603231358732635772924398454736567307641183531212178761783964165553215983408400073715403984545175614374694351682576923403649805917528581763710977059553796929003155957566782419736188592434043983732419366618551826243530528242185277806784492655554006715324595115246323795161027971497520960787111934441012674011604162969005895987251538015445822458377026480071775751942458453087923349732672651728756348846961268157670010600441943755292073276614007250698020131754533589193469931498751948532869427003225393671860724783922808300856845281389997837047924376426738071735243407861274545283153062217696369711982797373002105505763037656888023441564913197464809440755553288498837557547723456738547086140801387401110030310419358118408684665919029637348054946452856835577456382108179905878364983924971205717796894511424395742887471335183140001852369136338865026951988186122694115744174403866424121667196326311101946878236335618433559888495603849309632018503978834046786554521366751073034869463940540569038510293793372805401503116980807401438869645522189072671863646017860092229444180953855939166270403215215500623953974071082319415835397684543076243707130590732119484563381013646179235324834060938920025813816391839799649448517597442457520990284869854695210759475733152730921037226047854576495398146472493751672655857407927251700681455694494729925992007360380314135554306984608531447215140585210937789784898789771469539135106794595569943669527266420197429788654367614377704126067828523217378317349200256582177392834760805641329970263252365111066959367131859342161473435901593178415651651725024866675060625410144271667690070460666602995214435131135111290527598233286720746874424039584427475159924614147222215252286090916881114441842476977195397738687264300135470699621025277374483887711588103479681303988279695616525090255485227076943819524121897511584742073825881514221544851267852886683696433774120076045482030745810610123410669901886849765671183872401833234916383758902536325189494250658651842372240155069418228982685500681150991322189036)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [475123491568991181428038145,106578024962,106579532291,106580187652,484794307758040261008235014,484794898125908214825687560,489619974782594029768022538,489630601404366731524512268,109799381517,109799250446,109798791695,109798922768,6302322144247012275083209025621312606915230685690397465105,6302322144247012275083209025621312606915086570502321609234,6302322144247012275083209025621312606914834368923188861459,6302322144247012275083209025621312607800710430025474906644,6302322144247012275083209025621312606914455936808627051029,6302322144247012275083209025621312606914978484111264717334,6302322144247012275083209025621312606915014512908283681303,6302322144247012275083209025621315026537793374821882796568,6302322144247012275083209025621312606914455936808626919961,6302322144247012275083209025621312606914870397720207825434,6302322144247012275083209025621312606914455993986722306587,51628623005671524557481648337889792877058790744695544507996700,51629113434178348051395414224828166703791872184062488643639839,6302322144247012275083209025621312606914456031370117650977,51628966314606424926065011823513560274110244677020367960939042,51629064394321040342951946757723297893897996348381781749406243,51628623005671524557481648337889822600917917609583064082815524,30255578934535570725413,34682797512225863113254,769322778442393051635140645985498383138650558599273001,769322778442393051634734888853491048335709127482546732,769322778442393051635140645984287538857652263631198767,37339633152164432026161,422944893955448308706315736277510965838431598759110249642567408181,1198451700629332496592531135033,2505892906980683546669371759162,4169536812676645655879899421243,290167876593017188353743423,2080038451905889861829583647234448985889345,51628377710592687136727631232637475523559750208119141678979653,166173459780896683451945461498086234694,305893801810869576514280007,291385954105665107338074696,6302310171625420832586843373109969049198353156459575122508,295012731618624756815862349,2416750342639167902335458449998,304671740017678920721668687,2505892906980809614469024881232,51628377770457621257303040639989761148684070171725946825218642,302264220284781501363100243,2060145022143449308805405612628,30506962616218127946426125511301718,3819512132756707928,2416735833167861145145346497113,2525695107773648276458404780634,2416739461273719756116578146908,34240472021809630517854,6302322144246387788880112324706487300068526866781563001439,20447046011897116604632826269276769,308312981777792936201656930,34240327906621554661988,28383135660396857387252538303495181518476191745714216132502379148073245285,25680461966938727684711,270825064199759061132024425,3773396000105323926129932507754,51628794684087141151005772479295481571975833275013116764363373,37192960029468036307567,249913038346299138246847887147439757938,302267467019816075650636409,2416739461273719753907621894780,27156778182317086841470,3464741532812815929417001073997820007847707376828218949818349975247488,2476164203885642158507327036033,2179039251643550627919248628354,2129510768264001333967905725062,51628377710592687136716742196896005492728922220681324559342215,2476109802223759500195002423944,308312981921943310526552715,2436525944407211570107343936142,264782796933714012697238160,308303831273901288814615185,34978161647371867462290,2416739461273719729718365952659,388084079814264776556419732,2436488466673677744489534298773,2179001772729533281170834889366,290175256731989884867222170,166173297343346817027320409715485776539,160190797717480926928280161294508759711,696981374102783355927101626065837685742240,308312391481967185406958241,166172485670591416561234960056685763236,277154422952952319775224271699651992232,91546622642,85080409565402373451361176314947869371,2337483489923144791385045080764,51629113434178348185248886076848520691744907763422832301972158,10304702164988674459872449950358211,3842681951956134581177951197893,460609592719251970575702726,24989077562165678022353925388540615,2436545287220307378776486648520,6302292212328238187775088375694020737857100437916579273417,28337567983399742741195,17769470778161000238398614088030925,2079965362136568718453262359246,30992789678531565876379088396982991,34535493832798366833360,36306615475246240864978,82955770579,10304672454428764718536550725425876,10304672454427731070294098092792533,2337458098201018016701543389910,307100218566825491315858136,37191734672094974876378,26043881727984345999176293940337376,317309547632615659758158690172641915485339541842369253,3050424501049698372588841573095,483583020178604684298754794,2832520458062155433599218326252,26043881727981984815934859117730546,1125473186273193690495435806302118689965776031868656379,117291216067217618419757989511375169434893341104911,51628623005672254773055203775992976293980880037355494814522128,422945295689956376278911074796611613085752095393540623263901948690,380168002392596665094567311982422365111180523290696473,2069121502376488532258625379062502541663004,6302319152918803731445222267057233827621790871962751605534,2436553755900015493231129434911,2297837972314715717163786214176,1747774652626075553698970056363680423975745,6302292212328104263521180641138153853598956040268054534978,154205295978110067628972771087208684356,6302292209038922752699501972746778574461574191915902180165,166172485690398457189837095243128576838,2238416850724183394544560216903,696982703249649489134464017534816590240584,696982703249649489134168797521465664576330,37045314008291889781580,2436495720228595432264582241101,5397357526731373475494443725714463767805500239,2297896001934901052658784934736,295012731672674566862412625,19554580314809042693171859540843351,83086567492464192736482687775843294041,32911838036754411625306,304682365396367954632743771,2179005401573027461312218012509,2337507670653596706381431479135,295010370201160965587344224,3464741531808479636784970657568968569720646846514116068710444344548200,85080409585200949090504828480282991473,307094757591989314265684851,302259054529806964110564212,3464721783543761510025186610777579507443780605059626504460429803395957,51628377710592687136700403990742426294913932915967078591372152,36455018197933184129914,28383162633512784452453941294485783746895643939484804640309313861848406908,769331183504126181747780558426066751879253675748891518,34831632655242214120320,2436495720228595419067758451585,3464754697251131633725906469216174390769719306573886984336111438142338,277154422952952319775224271699652516743,422944090290239807561384965302402754742388318346095074442227227531,51628524925955447103712272487081295723233167567970633610697612,213351479115644139779936092778275445645,2357267556533577324573147831182,25962752021863400093072131648691087,422945898438839553995181135351632089674304663528013449141429738384,24989077512599129068293971209984917,302259054529800367040797590,20447154954256206821151155791469465,286547741313379242513243035,295010370201167567220513692,2476109802076023400422259465117,25962752060549764262578405214034847,295010370129103360006691745,276876482834883922386099106,14280529874316782128285604215364516,114321721037147482059984202967483030437,308303683537808117436685222,252563705030938630862013134181615442855,28042438110221288938409,4120019211105230403093096340394,680641837260320210849177688211651086850989,4120019202840044132796371835822,227305653569578170133060527,290167581445112009000983473,3464764571283007992064755214811813432577053351248491424204967256529845,168822178809387606603971444087015480247,1990819170132204683243821603768,31879811277092125318074,2337478651710892959462247537595,6302292212327925857559592396153021567852846910970044619708,696982703574168047623575859793126546119614,2476146074573644942872926821311,37192905966481298561985,209169109619915558012525506,6302292207212045733261786073313917260996957276726311001027,2357323175976059072650696006599,85080734113695610434880810926968806346,264782796933714014039350220,85080896402689043596751803175309974477,85080734113695610434880810926969330640,2268172147088005049414071229396,259947093583189105867267030,2297859734160186512993977932759,2436561009897618968197820128217,461828554846816746537982939,290175846667452899757824989,2991065034675804242282220559326,2297896001934901068053290818527,3464734948785668812154305144082571823849188267565022285325024240081890,301058541308287839143500772,691536856231969060364920366684918390987751,307098446706524521676905449,307090477604956506113711083,229723062631075845329591276,301050571432054504695733229,36602375944750834129903,227305653569584767202925552,305895130084535885419650034,268414002169590742817283061,20852842772501821809555395412171766,2436487257009826217531498339320,167500902667128020416826783050263829499,102820191228,4143813095423581181,273244834714925284021345278,24989077512599129068293976579218431]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 246402757610341510069439024340281225086440258810737164221545085783021400776686456932634739176606707158282619685482891066984622656136711140078710133703884559001886323155533385489573998528150244948540660397115412803457605630486909053657275865613158746809893074996752826699222679846501874198643315528224893714271493744021144893560912557569721663529529560470321287985556121508936830384183752496566223025442657055142959952013796565374066528182332196621661024191291527733275219032524720679964122998668157320028768228638518344492711824207466722652545089707515295765735780792332445311174518370468267284515361621140619692352869842648477785421644852055520792784858702916424093381895716541980138885973896026178388395329896026374605062256905185192835288664329322977162837273067205078002291317471861447867155583182976780793981445668267163578944640143358940925069473401517966268587310967153032662192345910628429172109784733894146821547549572282103318645894285594489964195539393823634419513002621245526542819484083408712278955250881480423631999616325931178174694194427703247836780848676010882622669881766001126882034919398423427285158803105012988439014995938591780192962829377414351736021296921967756750349358018037019240991140564497800526049252277421674791691503147423030398829283488356219468106040545193237032226200494293490552818390150324703383981755609113253289027971076973043817129403053663535037953708343894859188810483874647928118215000856336512466978883014515705288485134926906419092266149320738353680195020468553541443778496741193118686029694244232535229205394881406562880946184073977714342578138281377018579801901837388560702781619399926761850553730834601707332543404904125956409152846254751735441680402862895423948169140457031249728238683376026430097526571220762947524774667036613113350514308342448640069556124564847389895050645435603970295594552843101776827905944599092148183152887724491174711701765361424920031238032822525077277670358044357140622463098802779427289189865247938533121951809400910955979993555354681394109671280349590287423064490548134763107232941673056652306394574139114798398131577019106188978070815338626379325573697917597397772767563664262695839994198904478774308898132154617934651317411028033765840070823081165177728195058550903999465009210517579507316919058035052459962014355033381703576260446264629243052894648566126602802142621695181093715673594838381790863893791558445319200502720172098119382023945860012552802239592876725480797125892214085787960714938397162466790739914018821601945429528116174601555648499151292010218707542432124787989992319162053698533325675118249790137194066288887687116606351311050790474316904558462583377957027851148784530979490052821229675819549898971442419040173857093856739755086614506329326513511511633175812543075475241219880837428497525112734120510155568316606737871528570571247996272688165558306280900415167533182901244568657035439681191779828055894056396429314437972008200334084397226846017993596791247952145195580057996462715623174596230928503405535049747975297558098391150102241653710506211986103736472128527210361821007038441900182824769494609943776431692615082012860576227491193312341144911388271661612939407641582724752826655767332970224564637996441375646533888897967454296513455343938155534234014642077676254752852639402347061181070555737718755200395859006458610669275741294774009335214326298537609288945238854618810702291255675427475023773927018620793853223084653165473325477620649778837860437675635780801988508741666939454703662845108698312877764651161577858963416701597424533031127113724530314668067871622573710412096723672622941733960352952374735204816141300838100437075521269798331837557386937399246403622377222921589359621730625509484953002528712880287401574088107950432554564844803988903539261207281303680339445956942)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3050424501049698372593137064960,6302292212328104366970343579750125277305483391022669241345,4050661917871631396599383661571,3050424501049698372587767831556,18243686561005654557808087485114705637470837769,1065681701128784267321395332142932783121537472054205456,388084079850297963568536593,3423140386208717843,37193104124837518547989,51628990855490454899409951885074806584334187044598997801245719,94767127576,23204334450932379557535878146890778,6302376030908774502414362751611556909426090998649484221468,493260478438632557954407454,27599482034482358164511,2416716488878863553430177356833,33060024492055870610470,4129890079943263992403891166247,162184639830034395465161396604795722794,34241282748907394604076,696982703330798934589699265315005591985197,3763492480676610709049088318511,769332645005785290722181702172561124263249754413341745,422939670205178287641329108499391714391585218921381301109564644404,3723877189608053051911195860022,422945496557211908652695517541873155691450031227550613867336768568,3464741530803358652562143773787586808844640386511789957228008194710587,2227012519653604516969650643044061765901372,34535439789602838322237,3464772798604976382410400063801927726140694358345167016395732747033666,85080409446566169586263853060223278149,2386991415807583766335438625863,3464759634769017173581830346364316965856097395471515123534639595265098,374183153098463745821511475211967241250153042697919566,301058836456188616423283791,28383270488110199274443158550089393440993177243217188085212609330650815568,549939509884731427354822205739844720663635,577178715886279451109385750502753301634133,85080896432393560500852723380489985110,2386996251510862224852137548888,3050435381382074904257051630683,36749337333015270104175,81345354864,2466267935355065087440246283381,6302382007354300410763902662133630177190379465385331399799,28558900518836120726619945607928952,25962752060549764298615998326021242,305895129976429699126926508,2456268905473147156973986946237,769322778442393051634897257069045341981928194980453571,51628377710592687136700403990580147200163758609959439622741189,44214974365898902536844484252674918008472383724743,5709649621959030277442704766348045897815596233,74445287386268799915788224592718535882,2297829508800906652854201261259,4288379048182855850182652730572,308303093242002159461768397,297423351251352848142474446,64481527938966921497869624522338571712732813491945415402265824,17039446328262478808116511819330506884757200097,2476167837747515529981718928610,4120019202840080170391631830243,3050406367162404153156858977508,3464762926782958611970787719808581180111861121528091981769293467753702,28383337892912175496855462880686800859479860295818429687170345679684115687,3050387024349290319090063023336,11151712112846314364934975364545932863846325483,2476177510334501924960393043180,37635789863667294772464,36306507388855183973618,19554233678300153756698561294376179,301058097577522590191426804,297428369414349415783275766,2416724952687964710671736806647,2436557382677474330519436205304,1938474340153056681988588876679491552419066,28558890586300848794977315641629947,297423794045288006176939260,2466271568626570575564973415677,302264220284781517201022206,422945496459108248794452601093527096811254879021822154768376929536,422944692793920703757730061712061163267634560345697156893710228737,51628377710592687136754855816401051746912876304294796055551234,422945697718706586699875418258736376539018510729401978540596141316,388084079850313365321620742,34979170576848733150471,165508358440621088918065079992240741640,166173459780896683008791194393155673353,2476144861367676229619079421194,25680714304861597834508,6302367044865957427802948883605517107500061977216252386574,51628990804599505805971423491957278325512503986408884930878738,2436525943521749829172438277395,422944692965566190644300942403174835831361430108928695920271564055,302267762492004611255803160,1941294314267947965133415947546,301057360662648111432375579,35049241881443712377145271124761884,84415795567531677508404396564602952990,2377054044537694143155753458975,4413800345921789220,6302292212326944619326339178049309480590071463290263051557,295010370201167567222086950,422939670842708405262951839325197437936460468054046221631533358376,284125314881608709078588713,3464721783543761510025552164669107706730786030915573533675539032972586,3464721783945201769973466516036516494539518911969832204466889558334764,3723878398533872664338930375982,1677080336669519942585983218470039012908338,22717170344465970757331703403486516,51628377710592687136749411963225563122751354006263078319299896,264782501767774641478081850,304677643480106497984961852,51629088935206531817955995793685687950616311135985287273127230,297422908529501671079779653,305889374159862760184126799,17931749874120247487606912100474195,28383405307587178866969719333951612395132110957963348089417418044911918426,3464754697251131633725906469237955785647306039512681006176485900557659,2436545286334863663240038784348,28383405273031583163224392448697237775379682266172162179885186509050223968,127827007810605806868834502923052704296812359091087669166279148859393047423895386631445861,15603942059549987462334050329111134677054196238252542548462668122255639259820351298939,2089868882451284141403470929283,28383405287843735772274064053634723427675329409139834493543407763577904519,3464771149885856318902732626192082667044402388516090289487978687634935,2816342249102718870590681531627684147621090337161709170070375673459133323029978623]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 643402876080458933013651494102334681823402725727363765972232241707344618135459133454454353070338367741524986982768830472163309918677946864282954556310858214874033790583899342126177955723797734190845329721221872521852903770867132241332652299530251926053254040759873079154286009360397337436008917195580814863760167602522884431692053844911867973160344359097336288074078618259619423038003362431419097063828552879658515888635509876711904481201236230025381048501061913156220022044344396845833132531766830161049189384241413552073582332545393779553299876472098779984338139677003789292960862969470463409046239655264113593638060256650198873560909896084813754603370306827140250210775333418043210968075912743794420801354077357230638197321144058968614428925208485542127071158354524424980499402443431064860488744734421271349687177830126475032836565011083368595011744075992779627576990487294902937310964984955510693104888972057781389547783565994738561128612272067014373205357907220659518682046515437380678703151369975714237657796993389542627248401043812668746410313240098563690205425130130165002423514486552694471692038097010420063435771319331565731728342417260655827898829956045595475976279201467253760941470419451643320669981533173126745855885453508274124126576663949853469828015962072252427889249266922575039726398061381339613319075818902014613279265773846076286351409923445132808673942826720836195222732000652271635061037498971346636258875108894651803132023896011031926681029357704025977084307967112912782027559414015107075773679461809011682749329320913714771487870078743318969855769625714757029156363552510877008056926860782785573031499521119039053659028968418445307434058263107038080344861470986928640561632646050645764590289690343736202103807679773765143132688825302231550384584472593733370958180702271794032819806188030792764808091819285126038375552173365481087437324214162153425808085003196386180749116692813928783621775288494711770406348987228395611659123475676963925504282866291661984944284613998796171693850468396538026270679107155112169200921471216174451764187163882601397733087091761648833790843954628612728082441037034928660613495990133317757076158759533280852112981311323517847317061377331692656543162858670952848262258748613527508949263079630574465914939991794371214033708234273626015707816013894641930391251161326443902358372108300387361050790891014642556954968450316106105192992023022440112965537333409222186085150821970331751734022496761340599195129774567135216263026035684606122949128253878498131129578888871218241321513758656424105739961373280270487840500731730704546022106627256492411357074161422786444211976698083390690226604953677394668464165808486020294642252294982662881654361719490185084176106619573013286173470142245277925061915181126124558025499936102881167673193328021509594245722589252155857009991309515044304920328238050207943981867603943533989364846352367780159603505076846252451450220502595514035883110303463834509461122610249467430228319257089199304324337017026667772684013990831033060156712427713439844915641663716063909328309110911464391775065570086444056542208036541341951596564229141377226182549580757064704025473478045062632830235140796815339885898683039575863576741183060691130182502294010750567020534543132248282195516893511348322234454778484063791429301257092142482628)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [51629113404242043478805883915151147930678088943441863429594832,13471011354342784740519850506596333034716733143,24501794604991983818438259325312729,696978715159736605054662801764389818605339,51629113404242043478811331092613729067810999420684735125659559,281709381649664939238498271,422945697007550820178377806486740995072185646229945920184699330537,51629113431185192385865954731074829320162806294310135931346924,127827493411130809213153963385097691756259286908409104197369793251647644108681205626052607]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 528006067889837632815536596179022327554071674657223319746485614490001836194264386278067956924670892238678477877422043813529305449443493236084573626946613946579853275149204102264590198610011133533019055122614876889069524637564345886737362676684599251452563856980222811391987749070472050689841162272492917978108414447998637537816646895811973820985687867241804376344193743459816115743267207365460416543523916768500077674332660140865139134436477499806328066663047878798221100272591566031880347977888837180496179079160493032434754060670152333099397466914779279173951979071495121312120246001024536582574264858135141161164183348247563259016598454492036274310396812496680241831561978567647490859968894016901410646790168231810019424290967907901017890141569431650325793512753818819324551121611282347934409074843496812516019185274538465243454631184506432646826585981222031722090580070630742555064887474934609339387347972958795217593929614128085655390377897228666801608297791117202197512574486047953359022464117271992487122554481987955713664449043061146456582320777675783357471242265063539850409520545515292963787795579244102550159268585039461123867920124795576828762642248997302385198244607815421909389387816665091540201415284853313185479181082185085834201879420786102430472051595734581084241300891826368700372871533182097242294616534244142368577878975421739134142453858977547763780084160926907382556551279529374058147321311991164078998555947680146352114149548690681767313439085215045551822879846237737498272344433042704624617572902562310572177735376970351980802626857611630285322873910235580914935934721684474073663360506404612353048606065191948815472071586951983122469259677873692224399103963518386988760547805443220523382842256640674778940251628766557088370181888891140478009595477987334118344410506673708597419638308723402265426038347846473160802519249210854017987855622189213390994495045076461303510823537241100727747022480671427703957160490038143822445143620740346746274072734420414599086098502230831996006629061132170656780018042956521579921557619829722095248429169485286996730622370029542459803776506348845770208817908171395028272173284704656422235458015808137033601309830074664352742546914711430073979935481969827709541997842104656480237119030698100683580485580792880113695305017453572862189339879749058479074410641378813881093874697695368974238990246397240218301708423437979050508626817209791741153335459392182547638955188054760335980655323353255879173192826793675047158298792069294139383810976534805865789110353566083148850556727000210102860067271850832982476835311636220624520819390190154543196260163891005031628878930399851306997231815224565330169275551831192070681248924589327000805798278359201124105777670945802951964723871177320395973807173329250912090104440779079749819397006588464279620562020140725033371337)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [6302382007353765073096421376361214439748927878127718506592,81849667454010906777416687803055242044370350973029,226094366260204621716725864,1904773562742534361960404619208949380724781277351563677701352096446075296007069803,223678285760878498477252716,28383216540236859035346318774266619320807264217582971432154496642655199343,16633566694164501952319993097527408,36601078573765005844594,1822468997524277513190264512628,24339961177119318538453712347701366,20284826335851861729320266833141894,1350399949444092111796741794921110823542989,25962752021863400093087526690988238,308303831273912283930992847,2386996253282290156061313081553,5709682301696517132684382637595283649372758231,37192960029470452228313,3050406367162404153155515982043,37635663597914204381413,2525680596383591735890014740717,2436495720228595432264582242542,304682365846738904432779504,34535439789602838388977,3060255481682175350000681492722,3464721781534794700590363935600339766368263907725927818804956002263283,549954795844384059348931729188500370235636,270827720891334403118473462,37193104116061560676602,307103759657210868664344829,769332645005785290722181702172561123957004979752149247,4594082886394814720,3927605124642087169,6302319153284179157111501608813201282043149028376270086403,29518339688731844583684,37635645810052944601349,51628794684085314006208605680246531815554302581712628831494406,51629137975063108998620916901862096427154192370114124376711432,37340443892473248227593,51629088923230987401666577281924694431339087442290883396116746,6302343100354105278852152507116637066926092566960291455245,51628377710592687136700403990580058062436300964506501012267278,37634745028553745965327,422944090486426177749676327965561877053444295572788866192013271312,276876482798848542256013585,297430878387744801109090578,291385954105702490733388053,459410555597559907776635158,259946208121428378947199258,279289021235282238562312475,308311652477198167364378910,264782796915679820830974239,454574999820965605759787296,2387033729835088219379450683681,2486073775323033812326495166754,422942081519589799412227863472774483608477398255847421995786707235,2169124850849731419436969730340,51628377710592687136749411963144393865419344192082206814118181,51628377734539757152085029090776845175314536386859631197298984,165508358440621089361813861834698563881,2990941722028486155076035453227,10304553583165017636569135665094956,33832327020622881016240913838645550,13955288212542417243650415401247023,10385792185693475230774514389131568,20608176124192823071773857920721201,422941277927938087421179827158517068340965364692995836044740141362,10385831800987052239343518724792627,19797929666752245540180834546458932,51628794645162601018122238051676414146377671412274283152679223,422939670891748262936214174317540435352203915082958356447696789816,10304672454427730908151317367923001,10142205168611741242949953351459130,84415876746671973370733302711711670587,84415795379343029543531424819310108988,83086161774936595842370646887915397437,84416120006802767036113277992681087294,236630168396478300087043061359214993727,70456386216586847059251190246918005056,67131287827721168169719828957738574145,85080409288071160260177547784528470338,169496854308714830139764693340192055619,14317775398827192630992840816747663542198673732,3464772798604608487698890106330775318081947209754484656650644563960133,305890702577699229794443590,299849172784728667197677895,3179183572322485750752964518216,691534197289090749127813928426111381807434,37045548195469024043340,211586961295173613380837709,6866412216730419910959883594036433905282833476157209452881,276871612173775768615231827,2773168248785530329362929557844,2070078766931676542412538519893,696981374102595161235098419262841076457819,696982703573979861394791368157268372234588,9317956058758073430759218042018397655946250032988809208163,76337109623497718657709129788471994581515032386769010393489765,28383337892912175496834509696463376171508446169329984404954139366631154022,51629088923230987401666577281924694431339088217039764091838824,305886274782577213576651114,2139417916241367092773257388396,2337514925536680037839022498159,305886274782577214113620336,51628377710592687136733077080304133613135491020688229592736114,3179184782133857213492353769843,15603719709788310451724233070625483314426271025169382638842725943044167021519816630653,461847149182795861154799999,696982703574088819461061451322748981092736,3464762922363143272657021778558675298807792781112857865073075053404545,51628500415009914044648506990921355624350389306678829129146754,212794558696989149895106948,280504588657422124186739077,1862074615858022673997233529223,19797890041790804217986280237179274,25962752021863695295038106232693131,265991427046897935565857165,1267796893830737750308275659150,299839283726515924628971920,2476177510334213606610425717138,308312981921837736203886996,290170534041230249865814422,2436488466673623688094765654423,1350389322679107626046644106750268573065631,137752239000742619627779823237392694635347325788593,2505892903733876423708277285298,28336937351888429031860,1822460533715320677875035840949,28383391783185222415616759804793322837878277997437154036685422136592179643,3464741532812815929417001073997820007847737092225602947166412635120061,296213834703536110908842431,232515751838598752456189303013134698676175531324855641323844167016355638550978,422939670818188476609142295314416706742992505718148601276517327301,2525695107773648283055474549190,2525695110135119790055116448199,308311653576219420471173577,1399410589795486789484453142734697555501516,422942884865952414857922826779673861291597118332767513654481658321,232515309897620347610496387521353245718574882566304070060195913360184337244628,2505855422014873001692840206805,6302379017852745890004005632887698254990526777387851719127,51628377710592687136722186715010129434270555067802029904896473,308308849382854663074554330,1743219071688496655301708259803,28337297648655785435613,10304702164988674333771660383986142,2337458098201018027696659276256,3464762924773967288592891012266622174070552642355933824653387600503265,422939670744652637717550337015362694759786704749313897876734353892,37634727007558166061541,25962752096817538851017276697387494,51629088923229160256869410482875744674917557938070441877053928,51629088914249694330978151682459471148059243667889939237052905,51628623005666408766511327341458194438444773788986776397029867,51628377710592687136711297679025270488196349721105818316972524,51628377710592687136711297679025270488195906999248049287733741,51629088935201780510218191616586944626576487098126092503097842,8578353805669614246920626553454730431116886169378827122461974524517651264002777916270684644057599]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1426454165710045615187325255474651728474058249541791851508718363684127307488785029586690828941894954428440574662271331876281550822914831912667829084341098530874298701635249875819619912873156774637609471842490739810083086522025180045118123391555798707708801422725761038263124284408553227849683343561310939823730116205241721565520880530507699491653136727122855608174085660309233122902610118503975330291707376757176851008187066992540232749816757712904797434449605467987315876487919756702346250352905481734708810190800675456833890027445792427730608964611206698531064256800350234014762032638880620114803868259829794260525662181409222145850095764361972651385536401035234311756690399950489281778858174917984763916281372667492072713070524362170748192937790011202039560172966737424794560443862169014976951630539928017263428208327009321868285522342383935674599010318516838024447402826693217747052705333402741130865368336022808041418181757667331030152833768611286998392200376769561053196474022200177660560052938699917382839662345055564943522087241488719902724680250640088645036616302315842497832934321228073745003905143602617616028979831806914804204071436144987152442752787323500759629689464432709858248363276004954486790444490193247105211920652795643964314829395537679555367848845516281195306640867868382909129714307096543755816634226025304675263840475877742317446382372374264763333903718663926802178695795474985011077977011993989288652657772273206369441764137111275648311524466088917864816379349200469285931312129327303773629147885941550753876771829742722052007918564502626569989008537287897653926995185225111815686442154191480750765022332747011900436495013651797516862482949170191105810162658156991115071177968262784236651232193417034847870497349631469426243038696207885577279792740336863290784833509258276486555332722339007535605010875466563517281188907360576109339722497967055152494903673823684780463670252184665152524783168081237323595855952152093137220984359307721338789673152931368350748454580018031492138784225954310799558911516582843079025716956211269366934774437959344770076263043341414350144768577867646303299203294728271080491629459935265660760349355585069128767087281808923712591330639600865756909542814624928541940621598508779606474779195279106703859416746628864159502938277992855378533235093269680436196601526747785598992106697606072353661144097400151627919218989433791669040256395094745311228653417890528243742928416970494214099564139647670562359432606536221860608187160039710329858894289628224884655488257594405194494051221799351648663896467460596786369358355329988175143160440342892712971482435864067696756462011027990024231628711326103885395456314675676590883938104887967583124114725421362384716298081965643830042487977934210658584352396090397941941855741726179823768824353221520825142350281171307807445919502280287181887446099382186429992899781293309077582322695096585169987565832394625127852636340554109846793168090531280994991919823367063608652512530518290059073263839441540600574924122843705456176568873708473079462346224244716601736704777246785372350430532686417520344330956766408975474237574027901118380226877496709498382985911198408895497378205018540953222464694907948923269972423094083042077571198763918850555828771775144419888780678331751425888416958473140160545208155818974408040988055009678854871780553584983081980524157617389767087106685601478468217752706298495529400558479471471183676436375345705514511983887413392178110505986038141945384)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [383170293067758537530661591540716057559544356265402896,36601799341020408357420,32322569069099636367956,23319278795876943831720,33059411971728812843691,37488252021223999972016,28558900518836120726630953609339614,769333376514938183281096691140337658003302008378106758,22433835080338885354376,6302379018948871960107841175617961261647541781859214304177,6302379014197564363864452110572267624329309999700278256617,422945898585959124090537389282463531640089421038323929283730613236,422939670205175293024072755057766280727595539682723712115194209271,28383391822677331153795586829335960865249517218301108432198371954323104767]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 18418190193085996444452908437569186600367776975950025595057519722435832296695027758999183787524774807393959890411345691552375228533201315388571936105744039179590207100340489520249646815320289397578832813145429232484511216357515548671683796026579083206120816683075277140460776399968140628358687394469307893437849823234127766666899767653660061471916098938598490375479645341692217984261960279476976308795510809345484123211471836288574872060189697839684119658505741120440559309285483167178142134120273166766597334065331670573959039528156144925051228500662295050413929090047836512349237755168794963307726711012513841317459755206375369753766946164489642908698419024885918268987332473635128722245685651835887638987416092753837141657825860204878805800921165945953460888795063426156435853475942001456990560104555460802845656137524105180474929467799654323013776861888700436089530475817839134695653685374215621644862090321557772202849593363324585260113161102050748605703198172190382827402224671816557591059775420387028821749874045735013837467503659811948843250317473827994191465653656908678857343158131187006119405357662983642784326281763147099777685858303064392453408287939030353824743202249057393197822451959418304345646476490809885067354534262227065304524879204351373892149274067473778097657975674299514635181538424844691540392488631470871495545842812982435921587034746608952725306958978385010818134478953173791875971439992082455917293750256788801723545064094321516284191787199035044276133523385080876536123324331005039530466618563842058168632085501268180452182372968272380291416510327319514119830439070453427075392482476417958366475915833817427201852197466633984954999117231711706013149395686831519650899331129450378978192107141901040914530313527235085980953933354260152131983410537991936910442692833034475875268937286450951580789062808902448475099983017445784929989665606164998234836583033950848751935544954022110419291556187348901321659403225429885722855027201360841605856538191578631715822229603306819798899203702917857538843241260340947845584095833082688318457351822933272074205524620449839048819007490956828783453905912941198127617933629400411801831921959524239598556754461883707036822454310447706523408342398068459860606303840070776751930069789209756011943736083643316105605028025328351406140246029004887549067692843330724104454785803691068265946333683322006251329249495933367815360098367377461692401484983066786268623861346242142723343520004486592082298299889371062992116166675084424405137927631641634172353189158742271069118417065221732589201573669373561788859718902961872139359606130039818031747585347492777339752332747875460799206603089178565246041317147898508286611112958634056554861955352949585048811822107240150961390207153048006259305978132569690413328634593413913686520504001261225872464890247132324033972354398836428365754273449)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [6302292201000083878993078329959139463890849683043710673971,253902021745186611139290243,5709682301696517132684382194459074923416298632,28383337869873905706088882400726872478185616613540764940311470723957007501,37487243104964090766512,23319422911065019688122,163512407106055497606972960848680133819,3464721781534794700590363935600339766611652822969747863892323017696502,93912765595280593095190109470073396257429514364193,769322778442393051634734878895561987215049077034329381,6302379017852745890004005632887695835367189433936086574374,308312981777786339131893031,291385954105731089848116522,2832519253416520878227651765548,310730685590652502401885486,5709682301697571530745411503067556399972754736,51628990831541922267301743270203397297154960724096470777865521,297422760703314519340655923,2466199027616472814692344636724,227305653569578170133161269,1822452069906255648387078726967,3464762926782664366838438019568007302550608848530772288026183998907705,25962752060549764262578407898850626,3793203037191682791815397778760,1355845140529606680952472286009100484781387,279289021235262444668560731,769331914433481477216382285770738791654861039268537775,2981114375553048459934852588976,6302385000508270876689982210927940413589031776741863204277,1852167466109120750239638463929,4238861446611476676781947233722,3496097423040212474247213229503,20203132144792725090142870560941505,77050193346,37931100034753611802051,6302292201000083878994407557905352363247520735684251198917,85080734143383198392956350007671039430,1399389976618534754776894793352020333274575,15603719709787979113963237538142301773373862229303224421869601026457922007747556386266,8578337507392449790990017540658958214081609625347170240737862304119330433983539723388909733127664,127827189854295012183177808496650798250853439840253622011505738628919586192017645535340031]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1338861713721557650200937906547664547056845118607815670258951397820585692144706027618413626052398565878804391726968436814571157571914064590340998330794650746813236104063288692876840997627767063894626512814977122400513474434851417046667192845349208319166841558383132022905574500287603103142270376011459193817075911693717151485887066669754540603325148110435865590562621689406869133803346727232319209994945872978442480174642453925803690001857866614036282637375305028823672423076103474068269710318123327271844285701912940902061653441714629928713388205123053501920791982086299953582327004739861243137586153392946185652647781529724278344853102053545562679864771624010347563236633501444183745671152148872713440821633829567684422720829542885176343456098365162229218436271919146181537074590226080202802558141968255932500973184875635930857989001567841657674406092689481154200002095692967059728026565929698007374861830185684331016044161286687706750057584885962730376151673728926761003528363509035505817906691927066212513858407967042387494007903834083461150884873611742090039023259757188403598811911067539208275889891394607755742317596938975975937758722030289716652629994626328292326291310267649790135636617787156269791219889194569526659033889173773119492283298694696946721710823377406961484625377548759809709008783879195353262649909735848657953897136411432968008253024562443127867656776914625455664847451600230316778318403519900611705934140580642677471692347333512540539991073874470277303767725794147560740146454479410575666800823293427614539510947406891712145783642569004520062070862544604249009403775064371264110193919933522932432636098260088001631287590639510315692736416704366514344271469122501504424624628422383826057997766560297347429141822473654856060615917387943788880106341468469228562449332411625112633947203709895749488916358269594083139920315210091237484830943286263676059241382995195041638130934392385975926780775813742391442041061720391549167705230655914391508190389546172117173635300427126239460939515444437915295878255813190970058623835167920723201180244013090234551495567317479252737837004358088368172897392192075230363135865255656552735684788731274867056337599840535792229081831471287415757926507679646622369327836624695830962088962387581943752425743021407830012415024721100324998298648100317876228963926927035208095245523838141524769580761529298236093189020985584892707833777282059962266103829328979347176255544861401183634310261410919256280921306278106703933984708058122255731481969626702246513391916669080621891409566699137124842636880403337134841452439285542695362896925707405206761957639325881232927131559136469392649467170162845694758880730363468529899586308439297853842204298413199058796050894247276333530424840972635103071596933486917889262740011305741186403772947137780640001026382049354654286986601149670272115313054330952875883874432473398868101342736307886422114084957776596704463804029164602319679336875601217285801501097182992012883787952)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [296214573077765996479424046,3842681952546502449131768653376,10304702164988673757277914946905719,2525699947904559663630645044856,2505892906980809632061210928762,305895130102515090966095483,4278471909355921905637562001068,302264220266753909519624037,2386991415807799945715159050172,81344899005,11463802731668845588486416323416764156291164145,769328625876217293201313175174541697313068894697826291,28558900526089675518206931089729525,422945496557211908652695517541873155721173890354415501386911590391,51629137975063108998620916901862096430780969828958011900831736,461828554846766162560100346,1862055270388235384555915585531,302259202175839142352955388,2693850619857224027070871644158,494463352555136346871113727]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 501092867026605722848425751979390946108212993925805191448389745160633254782797218147907026303292220644011032504779270964976377550084971644954711997457284866094231718746324890275634269394449724748568779584840187881836866852815132694216786140311280754043901953459380409461032184735946675290691615210980429066657299173347104614089375228986682433154574870397074124224020932510310541901086644479667690593073608214379766997867727506536861881809808125258025883022915474908392152037963981654807226864532705497055735384456533077810276031991727555340465635436854848379945615831946572908082279145761929388627101266839181313583697056748228486711797255109535337829026985388153124217989683263230624907791424138967549331014969113904874226330355620118096637348288879514775084681629283846255876260121366575481022673988350923618559162002043561341860970113847099707428039490941564445189511233046051925185936570569963660962053040692663587829172509682714905423420268979344705994434787497765317301064623134138864482766811271463718564782266430269106008181026951631831004991821821042078472084439163835956687349390742980408632087667644709919886834489913688485646914580682636947517964252935082785655170435376132216661840229622173228365421471136985615103761623823089525294612705976858743614590869665907467146552779823109815924484392590309826895874958804176422193163023586903633355818406317470874294820384836913808325491350260704090926327583034098279756852341087740356453348511803407629687382759358831214316546953825971996954040233169580431235313658254161844009861282319573910852541275089939575076013720866827142748253979042970684603223331850456395102727152955269050159307513597986695658346004110634218977016174880694031283186849481891491451517499903317606419398346710577490732666751257510429279198389946786014931903918052164146675647695820377809817055810166780114431416092021053143279660745391547781312559911994331323301372994766593830004873204188758864770564105504202593297930509338047838418485424211633099329091435251243669282419832861330579917721814770171501503517157503541148954715848558281473709123141307894891365904337411492817265172077721450847684169254016045366565513586178033924651707672973496083912678162923817909302888419273941365860370419461550324817482437750119611101405272460395150414588974417372113463139637566980670003458346653029576250995724708862215899249152379855609822653106117575330364364910267448894552798877735707437294437418787393139989631012618509929080459543389040239241789680408130687108013098164503366141344625770211356667313189221346807732149065881981311790958750289838247434466937283507752173171298028860103650444420017401269350139000550737823039220819297297672866565388227912323870224881626247261251654904150670446311038564300087273363893942732069265758753453468349331105771453664724672706999110247159048897543301935019660437092)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3723878398533872686337485449217,285341177433676756256204802,45749042318667342391300,1812555803146926324958976583685,3783299521305122741461758978055,2198811232685460106325825202186,295010370147117773816506380,28383000840915056416521082970671459055745295322380353989135701497132230672,51629088956157523164520155405477265995058648788275959377963026,28383000808003960835697677081775389578495935040756905230706798297402714131,78947133716423897369877879534387525240714987672909232063260692,78143664694294402232106898488216943939453886176017835645610005,80554071760682887645419841626728687843237190666692024898562070,81357540782812382783190822672899269144498292163583421316212759,81960142549409504136519058457527205184524566216217889093199896,79549735483021018723206115319015461280741261725543699840247833,80554071760682887645419841626728687907317638596657945362311194,81357540782812382783190822672899269208578740093549341779961883,78143664694294402232106898488216944003534334105983756109359132,78947133716423897369877879534387525304795435602875152527009821,82161009804941877920961803719069850445759393660474817733863454,79750602738553392507648860580558106541976089169800628480911391,290413231791265025296509808519182633051944673325064254128003720923157008427040,1904750941136227919184161756441682482536916108564264309307404627370633157899659298,45169180348123860828676714106913937824954346082948855944212920790765742115,28383000808003960835697677081775411359225874012002479889621456847900911652,82161009804941877920961803719069850503789751571488859633166373,127825671862583124901532902266644259152659420711764433228553975932000899088139092173662250,28383000808003960835697677081775411367202215641438382008892353745594296363,1531978879875396119998772690586119624290427467545154688382659170764647355885373307331740379183,37340209683285479630898,28558900526089675608294316799993908,232513542619168447166035370659385068718054479682019880706877438473533122619449,56377825827973983316026,3464738239794244001168765724100314554336435644109998077867846902753339,2337458097758224101338476226622,308303093241988962637883455,2337458099824367543779434047553,285334240449001960394369097,308312980876996044913453130,28558900526089675608296524681816140,28383000808003960835697677082176857447882910128536579106020187612849055823,84415795567515961177601501204367517777,28383230043253684950073640765825383885254484298902965938092534999333218386,297423351251339651318589523,51628990864466631153108660424700208943863832922583655114877021,85080896283817785163665322033730824286,2466273990020326920764349261919,1822460534305670535827316451424,301049538324314384410585185,2476177510334664072136748509282,31732093114755835897955,2386991416988733892787251751013,4040782583748739252703300102249,2379065194834043087229008351389141571753786182569165931200699267712389663655405681,162184315222353895374032518914072782962,422943085733237878785239806416700215471635614312644330213797537909,3549170796561999990,302264220284781517737896057,27156904261108635740283,422945898291728959710792548008627318816845035932677233668940638332,232513542619168447166035370653904169914682014514427795778482822745164395718781,31436620943808122169471,2139382855178826834700145502336,3464721778320796003449648053619453472218921812873037743160682760906882,631603954388920033909855359428586725714052,28383162636802587971148510203133727959484955963469331481376779500120189067,2297839180797813474023931685004,28383000808003960835697677081775291555238916577404563372339203557189363854,696981374102595161235836397127579852613776,308312833789489383155116177,212792345033652725940267154,37635645818847963883672,33059303885337755953318,2297839181240535331790813046951,28383000808004563535585897380226458740807060182149655840779475647890466989,304685907117057158766307502,304671740017608549830666415,3464741532411204035958109586489536878476049573466737917449245692274873,10304702135968403554446448228346045,51628990840523216631384392383200053202070487073795440601475264,28558900523671824005078462306887873,696981372966463282975253967034955984939202,259945322245334287285594321,30992789678531565876379096182630610,1604554069186609381551642421459,1904761801283066279231364081630743934354745585171509514567561803950407713815800023,31436548886215157983468,2337507670653596726175056701677,252573441568105699873661650736127027457,3783299521305122723869572933891,696982703574217560394166525173456816285973,1904750941136227919184161756435696172142673616810880723323784773352076658071513374,3763492480381156550302202997026,20122368936631224314107737525561635,20122586818915908034979266218961210,28383230039961269568471104597862359826660905655546517500153900680730650945,2436495720818981314615835306308,1047147903898280959193357535373289298125348039845228844762991675969990837149306082071296289093,15603719709787979113956653108794827731331408617574403822009316884139358588619004520785,2436554964677522463775326415187,301053965632928879660018006,2387036154918914045417848613207,37635303532075701676378,2109697680940103650995024865627,696981374021465522821229679394197735483740,2282726176588596012636597291861914693921546445032666741704598140674140588791245149,35126762546024131373406,31731696813386354174304,36750166096499361032545,51628672060496801686062971615328916447649892260831321310636386,264782354121709476276447587,287751354254497071139170660,227303882646116099047172453,769334106507357284087256478621257620642790125612575079,301049538270257989645085032,51628377776446855190130656373945641450169275482045587324676457,221258367852090647583959403,454574852247034997724981612,308303093242002159461673325,259946060457416992473524590,422944692965566190645282202417159128780699779664675482895008409967,425564321925098646422989168,1257880076069948437562737535345,51628573965812754812155739954754190876917453226791977302108530,51628377794402864083332556710862911728104703839158858977388915,422939670597509118724409660107463350376832937136514882109858654580,422939670205175293023849682246307461337108053128442029613333621109,3464731657776529649813566979922468322324094041778694516211827176909174,10304672454427731124352693495114103,10142205125085246017967721440160120,10385851615280202633383372511422841,10304702149267915897954249730959738,5513815960464338480063075452504142800573119832196833926380203710556539,6302367047423585173349312439644949103878892681316233652605,3464762923568592070989047809870230076741383511143680382285283469830526,85080896432375420562882314982115387775,28383391801286777029631078642107780344946583781515648017827497341730695565,165508440006055502898292060618570377614,84415795567515961472821514555293182351,2786699488504505026772010986629420052348477733853441804728734132848678761199249808,51628990840523947605384737715223553624415446877484412021516690,167502849996279049641658146160770853270,422943085855867462378213034502902331392794554809133630581086890392,51628990804599504958532216912052218062515205879135377730840986,3464738239794881570200696254629530725329812303333787497709217433004444,10304702135972683325216325318257054,148883677782597999560405806020672301473,278653097728100099198803380354237455129380778327385385669487902677415063923107,2379065194834043087229008351389141571753764402503840997453200583864816678960572839,7850782543742163672717024169863427083123501481,23071475821357121313181246740821148931803833414560696919350428837020874142926871079340,3763488853160777663870545045933,2545513032424336043826134100398,2416735833167861145132461107631,210375525024800368884132273,33060024428309432412595,307095494650952598994856372,28383000808003960835697677081775411366537601564315340311759477858422172087,6302322144246387788880112324746113471469334926205159483840,51628990804602063523039733366186627340112630572286728836753857,290170533644843099149216197,110348280337824833009084591246181799307020939504072,669752798192495387308341656812273738721737,290167730046105242083797450,19554233678300153738653375117044172,422941679662419220615350002009197032833329303478557394402268162510,304684728327155587585944015,33060384707474399078865,3464772801216201694417197723192331942445084456558496856773217020553694,93911471977831183060920351116734948940184728906207,6302331123713072036150738469060927235380666140871426845152,3464730012271996848536178679175024151797673319354621461471831832930788,308310325320560923475487205,232139437972073337234860518,232139142824168157881969128,10142205174656370341023099225156074,1219712916790592715958150311037638016412141,2416720116099134412852191734255,259947093583189105867467248,166173459780896683451999504693614684659,2297839181240535336194228267508,422940876193427022673610936214169974723186060670755334317627681269,30911660040108546434440618560203254,210374344433162057138317815,16876708009309730823519814302214649,28383230041606774125708492789205824522385416365376387063063726046064159231]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 12425857460365694358317162187294341714285055712365999035645701734881494239170793466181575533158338488685993863929286538160851959166975714392803951982671643243827473714565150134927688523269457706760941572758034183741430244620072373741277951574542200759354426817831918756890196777935625465534442979571274486845433684002058023222799034050354905488471054107644339569940556005367152195919872776053071835471902510952703456804465193867630651296471463185535616527653527472786277535503041216337693984157963600947699257834121977999134222602208796493092741506350348418063693258965536864177682535903812791521429164755179487075979359754039649397700476796391467296434342730351973069412882195183069960969713557114168230406704458549016666391149160397489544277271650201645901906598664188150850341725815754033909503060318746020693397369145365386485209794352272661779841436660457283243925522110101538069770213572028156365310012931721274494207097049168677271699734643725408195265396989582488175322601906534794281089118343435178236942037209862550268395079845291203799616664490220723520018025509288612294797110291869535955383187471445276896810810288141707649781717971380096067137908474811302939225432380748591826124381845194410383403091764399665646889540344899902935195438407969909990187099204995091600811014625224210251773046425085070705757665843249750118361094395799094787647462563325638593479896511042186065017782755692349315213840094771556495004936885864532224216210709218979866817346014083319245855957790586065412115143493184433144721042324895134633095644855019692043571332740893267017496343782239266890042757811747616688213667099613089520891952216803695432771523279850965284861490379948477571691302168645955819125837049479746727192787801964184542712651875713259032204629522295597590479619391753617794176318339187217596080504733246647847895374964932347827712690279870084893882767429418064814564272341620853819360803221539666006644084650376971795706907682417800732351446841048127309085069638281130824644328163559269799392283412063700123748124865819015483652174434978169980202735379920542044467914011711569166292326617838877990390955075070862767166326819979298653316331025013322625334397858145714383933146616232267633153821849843709264097339138572447036605607042291994730976220113432925597083614620298754566347325482598599154862380475680024799462392792080676839736607903545862692658907153676325486074624346585160054829418085997294014907856847536428202189134905999163647952177770368905073857754550446274683621869564852885336437601137798938199451023613219065441707256533338357381196596695758152300619431735988316287860517487518244938504557707380503698491898476228010887541084421743803243405615638183890609585197189037922719359951771000090879399625490390160855696353660495377967307724645248547190795136159537291617512713742071588859757927330307853225045775746349483748995357849603722904015116972910039356128930300848460915620193754320174470101834495014994521248790307752972786836015734580535924824755024382475174142048111252933329993162281769534044618243096965667011250733093247476985474252037528257254412490916370657726788465333756722836489512134228035556994794466122023612226825518476425353726118797530828753868455631695632546885862690981001512565506617580374242949296413571940555399145842425378141423367760222310817963388920790760900563619361221784560005168299116246209878298795426754089489333367982513732089854423058999611718258092406061014378790408019777752728151586649791553729250843384820691493779220337332644418902536489655331253157290654748004738059038236075315858689123827979786327586132983630479800049970793832000441238390107234803070829303067272704098715634497806661271376601102386437199505139558186349770125489318847930646064804632522340347894570166)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2297893584083135722607916263938,33797804220431612357123,28383351381112830991507898022492982499613719088306439688387827277891906054,1901671768758992858270928644638,478745840692228314718415462,3464749758326684703008684538805214840003733119441958543315499811613288,299847253584602912997943914,268409131580566560356215404,51628990840521388327062810799646817097481714908854990541073013,3464772795389947746496016978321460163275992019178803909722734251485820,299849024472060377393965694,422944692671216286530688254697343228935621779502483043092641622664,270827720530973847981828748,1238062155109366094078000540359,2386991415660262021921964731093,3464762923568714700571544522989615684034033919514076742670322706426584,2545513033014703918377827085017,307095495119478693920680668,1881894954818214500703236729566,307103759260823715799804640,1904750941136227919184161756396782959450344324352608859913285433046041670361164516,2268149173217211279009762257643,3464734949790250354961630497571154118911132938873440413540656897764077,3464754695844987279223363375031675587259894839243909664154698921552622,3464771149885929878687232508759536892504969970820731213394604178287347,93911471977831183060880724945923661951037651299074,328834907061401578908134148,51628377710592687136700403990580058066062782915027493131397893,2525627403647438611418224438024,2981114375552940355938724457225,26043881732820639573445169344817930,252573441607618231214372233678394141451,15603912416773044551532067672522700919934381283924505060641304206547111335834072394531,10385831803403281015463050269535014,232515420514334187111125924660017880970456932761715878222895806227877471726377,5709671416650001182430174320750046927195122474,15603719709787979113956653511240419720926987810169021567062193232854932805068598291244,307100218206544118195170094,4558181610442861360,2386991415808124235677608487730,18422615200298553850285640030299149463544998707,302259497341767516307958580,11374741344233143026665970424520516869722549047,84416119897888222538150001747999337274,3179184781838330948760569817915,20852803126980523401078909984090942,308313423580830612897835839,280497946928776286155483968,297423793991242609478183745,340167645135424328017575475123955165951159662824242007011088917932109687171909,31583672463447324011334,425574947808184233476795207,51629137954107001905617147958380601108738810588291601846774600,51629137924163754977221056497888986150874812065649470261701452,85080734143383199721626390246577941326,28383230043253684950073639669342316738652428032421018461954746574452304719,186110094350560027158496717833534417749,1350402616338675437877422097699664854395737,425574948528828354851744602,232137076788919857973078876,12683730930702882216870950624046576768480132867434674801717670417270495323904234917532283678436196,310730538305150212678527845,6302385000508270871242804748277464130778748297341675252584,2357267558304716979222925650794,19489302076080480970580036414579868711183358511046984622434922182354959325930377653104,51628794684087141151005772479295481574395455981817436325555057,15603949490148777419662100878206732844653732394245623828784719460658689686777623751546,6302385006721303286496977620473680702236599457670250113997,232516966545955787595415897516110853850395808005795909168685272747834749496292,233961328246978938381718503426056268774,670544265763468047918879622066325865591432156888345580,256320610803686895212604398,90623093402730331249475168290093471855687245671411,64313610598335804806897861999521176694530398432244,6179764378841642654581004851449752304142247408101702773752,92084595040061234005221469610975555819449856568318,696981372074324490308398177870373827947519]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 674806260083526085912441257931256085661962807813260182558420939768608626475822476986124817637359344226819039689914914938600384975475607938830043509897360312087998878776461036744513113437953313412913830714077148003101720772231622930760292924044785164248963503016252122923030330332969969288470621316556726649793903377391742473758593710695725937962354013799984071974254437914061228776149712671030493191698832695462562255197811195914997877442743286953205984519980590614986218202593975057820719268674463655199366764094052936350706270448814908558081053233324850171190228388513801883362592915993131795615696134619363380509980762891449042307558539520779755950500532263500238626695137648699022235641297902960709488673625351444000797379912227286997706326120962829009309674988372293538944767811707527232960321096483117534276418872555357913433260155086305808810491682864404570717701699340366954139199070635795749448939571565184439710427308090839076384825369006579136330702081024580733244375425558852195892102135380783841900155734096753292643330694631940293772903575949902782136629458893407938415576393717312148232757165961181918356264927219323723963400059809910139677457190224562280706637584234729217531682482163037271475705809605972921600429752309813018602793666887780798780804446941968755375785243103400161306216594215676184093248710713882971461850196475946737549880279192238990406349296650282331666700966267750076492717113210879207184573550079650486419918838283043808589147860482981307033835247360179245766232423798749711220638863450626367709852090346136418878795924448418065844793037136674461857113025743027618078866081989936237438254097363990529621191896704441812566866152345968765656352296681921085129158785853037288104608650465077115484318530917450191813373495316562801577231040586217656242696872348150578531117381428648260294207015583753083465210973017114692768405080975223840761806388370666357462704239671307867917583378493158678604832821263824410294892949984645231469611645047063229616474778439435845481893481498018275454373520972592335239035106422022737467039396511400820909812231584955053847374078017586900601119748787800504571662883232603443957719757737767101741721333843879628359534885023641449832149306984050265431275726143689226662660318119221455497456508111616388229077611874812655959837541713827332738825163288681991850999192473019287730369429525798230165796585092157382014385905403199508473761928906754145483129112089766390438109172174522766099334288863539010377040705093586786954275041365932168406714288130243977684688783922748927196081850944512738449788370387352910178810033500182954000224703270716469536149440639293459492228896026016697358120527364027047715154661449233342525366864919967213336089574333232747016622134871859568083229510479440865208171007742723797262164459683287888865457585740629777256458611076129728948191880264057933397370930406249026800329978786384676849627564221846891344608792288727766404227254346654598953642365699286764721965101678377057426221355516000062753467999692780907804615809769393946341398976883018717696106473947038386635226457996774351000002607266157169466417611512301334254693008100977474)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [212694653929521725426691159793784597658,32026880723170248699111,163512407106055497607063043837954632937,10973240797101630572086985925557503430237105386,28383418785919829557427409681491376896889260314099536976846248531115388168,34535710009978527067448,287133694214766172141049007438925540667,299844891680778949317242195,422944090486426177749676327965561877053451549570428411736090750310,769334107265784092589963088436728601311113375831567789,769334107265756848732555792985171867784041094693793239,6302385000509653664453079143280168790834746795237490044379,1339493639012846258942569356162181660356061,3179143669062061910571241385439,2270515502262327715239166976312189195300322,70273774162013141396378991490663502988493789306446345037280326545860247600802654312763513732913442301,270825064560115206143389183]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 273879058213733811705590037750919271859367363986506473714185861949408780755678594826391509153538742643450165500852999676760106826562323539779829729470120432712807734248317392832619197800960299388500724425993374725174410387883214810816532750335931852268081301973196712938357149334935976076434986543173318207993781219230959567608090268839202999425414064862437531753102544770673430537129952010498552448550399789135361485616582315262196394613797943904685648518977720098745660050654786600815654967720834704064450355719510898454361960969860310397660966442774478213753487112399296853803669601767675731847305931603242546824996806519408447742568025811621949204194285465327753697257106316120597794155156564260557753736863700842067976144893410217297328092223782869845071560102754521072450247437754271628937486217756539665961998388801688744290561492014097249002249970448198847123761819284227917627608462312816405705706298749116780539718554961383549112485581386876430179219778042298016003386550034847689585651895153676100168462891369766771935454500617331808760556860919391472450302993629646156747755606818445007399676362055849886762289100583728088392993658829095302431559303812261570238076443692608188364634593172877490519184322910279316427433896658731877688264642558408468348641090332958352084135754446001908740391777040728513897699723677802580725769990444074538702286571354264474911228218398229877351955072807005676503060512736294276066601991648866894821890181319288478114147702607815534371422323464033128334350988634161014767746005312626162266371313137869158083357457578514757985675484285577963023176836759159415234909084835291189075073397949458879997739915080445206674667657670574597652245503572495131023049229457301787751995897343321810053087094852938237241142842970389088896817778412824106597057011039520004941889563819579470534731660329959212046274234860358500760867958140351273200177454144168536637078020345958158393250862534145759959294257091964924758129486820290745756258474924557288244717680854761186231487280374241808846187898750781187672152870390445006223636881505700168293398177630928797074642799299234471999478325209490341082673434528647864220539330503598203269862148527449722468239921712000660100463025520283187991742842862235836809877809063736389790434389919098856433376861943583197741444322493296214488599977426735452128058027580430766113791352472448293700107935626637709698890677721796078594058497412480966561932177600278908002039017846919318052895591924113585243371515993482468767605008293517205803718276809230505815042295745473255165323866950146594564661112213099973850429881177133539696372500708522262253061528344788689246485847289347709512075429424396739336061525273907515426374090912770976153203022827574095854486742826711831605510927843772901581357461311608535208198393873778431610736731600476424932151121952367450200346557)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [189001529928557537797580773300806852052330158863822562985554384241470423217485909023993364,25317308752757668183338422135050425432572259125951708422337008090487495444706562878998,270824769051853881242332723,6302385006721704699910551171690228346198524796305092652685,422945898291725966554458001637695517559859340575651093194653052589,173989602888848297709028218795431887487476153934799297276970102403246662632873409777845193246384945370177913122812203521507864283,422945898291725966554458001637695517520231961133764449992768237410,46773628212524385550025231023449312197206785273700,696981373615856914604979621026630468972390,754365772291531459417643020890258205507044182204952427,308303683627871313890946946,92085665562964318677615936343699627385796905578371,575684125768015735895897850761156681346892029483865569339826348136427360630345976521346713186381891645439]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 10622103796670868320643305410885885199913116198602846388531496765765932481608978725917423030826376905279076353898556060985546047712687345192883545783117019209387485792575301652178355936368563494340218332688016378159611900876119149861480877603102442176263211235199383566402744355468961085593204623274338504363867882050115812984918895680412333126684327547970247099471246335997080844663939448398798609678889301428631552389091972630260227469896884040938334584850019728709878370944879052515878337911888276597316041017160548771210931944905375565494832053866810710977043768694117742872397984778173598532653042848686721588036022645482486671708836981742800207198842105665354961626457754096751639961504237899167930094141169108221447503356034272674333795752417557779347313991251335003197035380204680309414693629025076507679135405092215195889165456036018985212151040792050662650560839648014574992734027301803072639910510238634014228662055747277539826801833468213896367651377795760386456927048458161481905827023538242572741795678657684290237344298536192020006535051257111587707894417923866919270995703432297702395262891769063515025622479627111108641528621034657221799874780446623443204703097507698069500316225836967602107466148003632273569837564612477052134873720226826223150492042143101003513373713446196809088393112605130694188181209351621070581024831045297082087075721764589044963741035080534295128442987973434947937155022327245207905437893516203291182041984293010672621064331721097931020686112183792558134680104081429170735156414713942642862023163163358244283184863379584087609064462521656919991062995577337952250377687804004828500119241601521659461047264243950828884727818028300443229883678857435908018981259845043427634124764730853116745985677302769184584364904205300172914661601816486123006867999043817220675009760689914882225229384302295942388636822706951285119314363569623943740479846998556534362287506508588362753419153468644275351185380366541574069368878689589373560096354403955436554129490007855919575193594204291743196715542817180396354926358661994860651717909924424091441245198794645457742243538675202301629710228847423884675253844210178952532943053520751879764590240188975472557807993919206690584437319713232662808318031397860277741384916557341015755668762399611374217146906481036344309194098422820032533697011831797322931581874265053384825869675415764802422752633622059370744026574434878282211173670363727463580816162476962031618896791311360743449294686422271032188930693916505943165135674883642501020150595716807206551732398490421019746844818670452983244994009216511924552877889804509948471257836477600573401165260003067619057149951300156666191649846587017544445594598085293381901831200209038092740562247204962244530160641731457920969462072677711457784860658486367129778687279860291470556153618936307045545862127012615461244480810666)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [769334107265833093250799703575467327254583550454018232,769334107265756869335995415467193594890615304234479801,19797890041791246993900453969014999,51628917295703762808987982396971983103843664086734019878990040,232513542619168447166035370653903456165596461383526717600071704049742925410521,3464769509604289096045746816398504065824442182122682755673426377322715,1822468994867730253194719408348,279289906697023172663292126,51628623005666408766511327341458184530088756227486060505215199,295009337021345648611602656,3723878399419406447471489757409,17039076246625870066642097822871778,227305653713693358209020132,37634745028551598256358,51628623005672621085123060088629691912185383729518313139876072,166173459780907564964967657078699667693,232513542619168447166035370659751023952198908006622189989875943937083361669359,3464730012272144030966191233684036073133282606020577696014195563442419,51628377773450776610556731810880858363265338111660179378680053,1699015830420765431271105840954800843363212101365623699522077319104608102658273973297396625661,30992789678531565876365894257455358,691536856232048340511687632346929394364671,10304662507381364878620179015971074,422943085733172027540412745406346769835104887816955252983580602628,37339579100173347762438,287759176754980183470485767,2139382853407813291839349600524,494463352555142944209481997,226096285172231957805478158,232513542619168447166035370659751113204202962437994845475031911317224617619750,3090491791108113791911428483282522635812021564953340283402555947767491970174497063,1699015829934823979072785237035685419203660698487256953296596861280687747945433516550754873647,305892915628477941418537264,1904750941136227919184161756444681119368830670952051357591444837660855075405508929,162184315222357522151095008639450755395,232513542619168447166035370658654719318254431291272421601662370854732346634698,232513542619168447166035376656657706604014416107985617356814304818161152963039,6302304185314669680158626989073533175511959529198212887022,51628990816576145501033297388041152563005922164827364894454267,310731571484833556311978492,8578337504904619203715009351877181549304373056840080160297990797228564609485616106717749552591359]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 617506267208141483490907459942371216523472969081404512684621179762799252410107578076973278210663721915952100979971274066765905573764667412558118930224417100206570392045600512002019700725005441446488449467883379523711230433204513301678023117678376529028536314094152817366648273738666610541867116415503550138381261499314442976742372614487405728573214879015655224906599418766650355230604276716902631785230270165609853983916996271757546492453601377680988187798177243841769920325053815037728030725872012021230389763042668713590375691264959384214929735062850542714657239723057881863443859973582817060706441880501744366676066094095875412934074507612155666204229681975834496884516948774176367460414929040678955977819142131894898678504074927581664991873575503445693121746687382527765030673968449081403394615412492747611757715060859017935364046336842137895231668625410804708228771785657727668141944148830874608239442606377619333968099306996751892543822589499467416001420181079888432984787942581542174462588084101404225670423165048729195686706658899664803074801851831351023234318009890202810661832266788812743882414377813434493336047784178984781249444025778317563009196087672039288166892029839837419112673998001942796082679893959304069719492637305440406873811600138859998233916812530399244199537922250794787781244574346285786884918635884535357336932966386507912377086229286779047242204475864822281921029567220120044112600895898314961314533760369184796748475888410644222249805733247522500951259961573569166666784426903652059555893041002752024919437278932418946342211964893907324474091306144996447970374913422108151177631814978865650399054053136614941431624643401490731833983275793939840561880011926405021969233151904189627738675652127777257901574816088254434956664172319826144476662196231669006870562742881604555809802068049278390743182052677417537862706990002265233668808340330281388379761875055695833463173887238855030748958073800922220065045462278087208172412582222144602918551183008975106142384665359389802674215263996604260167092283452757677274576792102834472091752418413963283107908071615783176488653254191708548754445253267716817591782948026122580504115824885773025294954463342037649161373368701888558872619105570670710359999811941086790790620592891258535424805910048371184661960112492395240672480146649734395608122735287567316585562010925896810699498184129412120831425606547577286435693822425782918757277922599628327999028564464323160350689498341659115462979214764999215546399326927381353803497336837564501139399297420646400775979251697586564885507942554540986649452469598982372250176764200656982031984661255934774212751487019185712762433054054188800660195643389965545296414783784568591061961254122709227807077820123861907664747759087769518218284790110006571926221003428163227899659070392667570045273624360917838302522033425101825077968389259047080859244858609092596038231940937380285131652422350871760236628)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [769324241371305300492558593845116471088947533897282238,10304702164988673973479291074097869,769334107801001977354698043833585839854674051975099101,84415795567515961472821507958223418144,308310915688428879440491297,769333375979720298516361735745898271098970590583993158,769322778442393051634978386708669169216682882007053127,769322778442393051634978386707455373456632793510720331,769322778442398498812197569040336129381557108416459626,33832327020622881016240913838125931,6302352080550692676905252845289221114803865692630693458872,6302340103177972065905157774537642968746821420034095854523,422943688335019449356466028320317143723441328885328064387583587280,6302292201000083878993742943907478046134771168871825290202,51628990864466631153092324211739497159030805295106013820892159]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 805530465113226669385532430024122804305955259942671927299827903145004513406724197287826478297993382321984317910406856136475110069134097522521975217576675104807846189435033664716453676825313467498237699664206846768460347349462365454536451017282841783874606278833243736348858177571765046225933215281385117418200946556553687677503341393183911812981375885113135220456360316222081244247332911828011205088884690310824577122015461538728871955644153578155031298636205102488908057393176183247778585693833996996960371981338732190679877431972302479910887239620709878092941131101650681583170731993845218232995684508146577431224606385268367514353211671393944982425334604629272044615428176102106146222957877092653028709644936477184128132764274898611864764640516777759341632028897184597539534055182268349910479303102107970897257660710929635763914224004733304959121100669909830179945871722824458445002933042829198480805735032224680387220345958547582827816442729621038102255791659682971580699147663361755494179278037177771854794744372024425489450094424941375019347510690702437486561566556142032495539599228604077502806499436713814829460834783374292944167360872449453240147479858895852969910161550878650237020994613672415857594444260244217887250746731897739193263630436868359304980952530142625013284546771021597884343318584917308003003352056919343686525649160235024657239059599178557699966488025941011322300251106267483461465899532216426193214570301983113464268907528030277617323055739168871636742260236270576493128175071220138830491443545085194279528363539458889044868922299645043473066970870526854450960858713605250688287757756496738614619544724996349926289376369239740069217586210186354799798324975984974882886856655945215442749662685839265176817837544168454377689269974070342643574830211537732688743461087408577740872296745931364873090953519058135353845616647299220636797674711590933729324968462980655986755450961923491261452830771558640414702066294366812484211042132505150926148922028168502682697241864027418255796941977516614313957587122820086408370963085539630389438000953015884041099019352245075117821583111682690274652834166366637130567534094305853406418648353589499935146988393160042252928184382770237362553954323862010969678802056516721673786524801643154897262175236039909859847505272430230527760198377405378901569673104206052535361468807158886889084305888350897385142802692345031498098234394110890119902279719722120183926118066060615432298971383531477380596674577506402367885294071085836845273197946641925873179720640691076518206623668279473672210933102324604517880083292833378267426587890683087159319071407923318975871985400526920661194787252325096203606814215350963734024110688942160083293655431018725718165303460989679281705424287221570404579872940436735570446503423325833228543180740855621164885075495488872)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [93911471977831183060910447596124707215128468403484,34015270759908672311767069779332188037868842548780613734253974012515988766,19960000754931576289883107172824354,85080734143383199721572292067951686947,85080896155065975120181635654026573094,28383000808003960835697677082355263406147192500090639063165739383436555560,2416735833167969238120587769130,6302385009278707970146177162990976398140594249055826359595,2525623776427347999349089088813,51628794645162601018116784227748810533197034759993544417719606,93912765595280593095190104632598419590158983902519,6302292201000083878991748534006354742621181706264897631546,422945897874749480773439572554988623715358880504617467514382955835,37634745028553745446214,1230505017230052767860786573727413654916833245802084586535526735060429268079865778979710678389,93912765595280593095190104632598419590158983902595,769322778442393051634734878895557412350443607350818225,422939670205175293389849615920343603662535283725586293918597920178,33058889503594502141365,2773131982339269646157919532471,1904750941136227919184161756444681119547285640509290627787868949019627034055226826,10304662544862787743228544013284833,85080896155033330728815108903802222056,6302292201000083878991748128001594824907361267323190359542,163510216536476732373942796411681879544,6302292201000083878991748209487759970828250496681652762106,7847140490719669071064072455894949103476603715563481708031]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 23137156549861515186229503406331699762273293075675869723818736779046395581020525606309871101781336816272222583886922771011608902331109270273781729092663379540775438445866794036617953862195697010971239970336114879224763082680794591579712880685404297316281948323459285846220848150510163166491329870725721222684624593075423440809880585129187179034657908208286542895915693305794059078402418520792054614886090430490749529345310958514854979328117222539506202122620078392736763077150033601278205382236811140673692943771383829710275281373608790686114602998613738618646499326103464017915254282342715365974292496140081313479607896846731937837631526642056784432286196187956466443581696108337980844344540449491987828595140812085327785461629727603950707324846973277229697453690044723454307844405377382691765336428526312029302138811837650366724162870025895182360957845886045776482878612285801543493337903011772705035914180078343014207926104575841556937253482599936814204257320236379458769977553367504570620027798415507043078572805592018295313145732398703472939875158935076141035861492486125067872689006657858363863023770602349695431317271525941682168709432796009499281493240043196046397953835465327808389663333601010159029395340814269823293647569289225245016138879981923037798106952248138613724537744260888274593073741738928544919461319562287415789689895197460825782353913529710926725477398302452097688685095349077610951821071275958758347702053147634736446243927161555943656260801927534052936565719765759007844909833977564048153510344236723091515534994293071341534411078897423844081666971867361625169382692748390755060931093129816047512696674267541879548178195334021784870326273215428956150534730385724452078894763296336220131322304143303914465412794395337953192323338031167256540124031144791708563330338850463140073758602653279628610964444499069795329057505673619250288023898205972661437010864770181908686557115233962694769659039074252216006767104904875716854546145350133823933647704108632452748443800771787624762868651927775146045469171339657121892486169826442673171344651933068474245058146152315260622768194420238264158356624241586612997037362486958504646317142886232166902157799106884357626873109741572347669337196998575407150905018695015417213906522351248570224057123085251414106222233655982897241817459892925903290910174399427420399448426046368880009126039846283358338038681302746432192628913935728578178070304507585714524087717214244019114521624753341730057848122795921522141403889870100058673654913255273033359100570946319781563491676060493187335503253759453943813716322552708386013871193610580206179542393150638698734092555521608304631232459586582692396076923531454203854874378640321235782820169868392392400519686463669595233400132420325996671515011166851155036940734658643693446348151141849979265099687122080925692810425026898030559149784751529438155229852058098456982234730106)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [769334106507357284087256438992665563966013321856169666,3793161928547610526921207002945,93911471977831183060880724945923661942239142360942,93911471977832512613533724893881451269535892256707,11463802731668845588486416323416764156291037124,3486193911581033170746695661510,93912765595280593095190104632598419590158983903175,47818763463360415867097478882313057266151074966607474336293610117861226448,232516855888782281637662531123564501290624340067860548351965387139839213975542,175073383165715139639160306004229121088912131909311739151230572497425747280987699897448447]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 31444113662801962658443735402316351089119748595975527855069825754299802058115998374579347874465164182349709937860176967729717463611350909832599948608387579785330266521242474722741932876873206950112852402504776949759741130206235834912622883729994797659726891552410566399983015757325955804588770521257514118694903378616245308698169619374041862732854890543917494143883619598139302493631588605989472988765829995346325205568668807412465697086605338191163112081245433422547140118874928063352655414740653154727478128314505445416005380817243233543093809140847325934169424416970231333262766645522119584794661505686535065892857774231789748427551048323007876092148210640700505034561243289900124458669179131217752974734203654744287186856629142293829246824801941889619060769731176240561262002287673350033261271384858504510462591535021892152954683517292426810501538916057536420082478810020279061268047864409550768646227232776066399452086599222310350081512475956212660200149850764037696492547784607140509141904245965652738380043907126147530450139629062653640671615402921326012009786188777533951361858738073794445442219790386204708604565577998388858444789752431489039802146762874658478150126206581489813753909908855028722062757535086290176277889416465007656738409593094050830831249413269381189129195840217238424197449692131546181656621248360746687371203370996225011359790749483714402003736450936959733290091835063128126071850572128850694511612446533133918233481901541492617071560128029135325178327131260020512669411770480488148431036323951710774557877709671184562953163011746834430749386215325682232065614900296205538177758338843343913578272910133811548274481924838944688853944087088834144776367848931571467757563190936432655184195337115753964472098661936038508929340922387997366040728696605047996594080463858186001014290258389232435324874656770219175564321016372809484917184608551465476289418802598796169651886360754114543801598361807473221509344535860411672140841571216375636793899304059997718852148887041187610738121842181905567479501804411768188570616079696207027574160113139999211923111224965000764211198387420508593211873670697320454298581636802793855909306504085690720437609575674562431081624115907300298304249017840459380848435490504311691103084616571478636419892487825540239302249014551354798487856108202988798705485783565516949218795533226054374208459153349072510441753660696261399004406367600705139265004135243788824283538542719714050557626649146361214175925834931033274475162921854609787675293309307742534263889640221603202307541214909629294856810696052029929860140114727031069556405877308891693452818108075778590698395939847604174004841047373141324585058792804534854414120435648648059461748773682496867383617707708606121138979540646932820852998916701140355017580181135843149974660870358096207782745154376251745002716562139452220912267592314742640293566744041)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [24989077562166415892116873770612799,769334107265756848732555792987589719423270353043208378,6302385000508270876689982210947747454217237443425271560445,769322778442403943330068393187434371922655809444788478,422942081396894366037044374193619314830146590834187327257055607039,422942081396894366037044374197607079996665819620490151651588716800,422942081396894366037044374197607079996657354630995655222866753793,51628647525590678026618087572133604450912317759004695283906818,422942081396894366037044374197606998817501338452898748437896640771,34535439787401395222788,275661653156333624854231301,30107680711777067645190,422942081396894365671490520787680245148985189010979353092984944903,769322778442393051634734958185388721137499864093178120,769324606746714633218288115050928004032117333602613513,6302343101084856097517603966218472227957618180259377854730,769328991251626625927042805338424370423972411643017483,769322778442393051635384094335162272339175943112505612,6302343096333325319594334661391808078150606360764516415757,769326798999170629572665440390053410301189732586240270,6302331123711912304837628249968402021131042452919236704527,6302343101084632986619779116021763977909011037386781767952,6302343101085123706459986333696170656576889960597449619729,769322779022239652045476681056856046577546558239422738,769322778442393051634734878930626297066778276471781651,769322778442393051635221795444251801843615568330242324,769322778442393051634897257076299191633060238875441429,93912765595280593095190104632598419590158983903510,769322778442393051634734878935463180936857510581909783,769322778442393051634734958178131624444949936811030808,6302307178469086275324216238497209469227913620487320910105,93911471977832512613533724893881451269535892257050,51628377710593052690591930195700590877383831475499858356615451,166172485690399667443894345171471874333,9637101283743151534408920841600039702235716268665677691170,9539021569127734647473986631862419914484116964845927151907,9833260712973985308278789261075279277738914876305178769700,9931340427589402195213723470812899065490514180124929308965,10029420142204819082148657680550518853242113483944679848230,9735180998358568421343855051337659489987315572485428230439,6302343100719257506504997672268962626187462807367256914216,6302292201000083878991748128318547380880560969791764183337,232513542619168447166035370659385068669057142158723670569751541427079242922282,290175845820747581702453547,5513815960464338480063075452504142800897747324578717766627553807481132,10029420142204819082148657680550518860325897408629011200302,290158726161244713561536815,51628377710592687136749409304363804510137960950572481808447792,51628377794402864083332554052082322365571536459306043983542578,51628647525590677937409659601278647961258870353986163519535412,422939670205175293023849682246972075285463565942080765376626080053,165508358440621088918065079992240748854,51628377710593052690591930195700580973863517192457659163621687,167502849996206510107624234128409147704,28336450831186203687225,6302355068954738339798217399482373424740994889926791412026,6302370034731504608244099805215060439479116166676031486267,51628647540568147831841237881776482042700002503521459357628733,51628672045519331791631393334587693459424911667884924693920062,51628672045519331791631393334100796763720367833663693793802559,51628672045519331791631393334100866102871448537765714358188352,422941277927872236176397389407991211243660899108733417339785328961,422942081519589801970792387325441822167972667605671614373959055683,34978161645170424461636,6302322144246387788880112324706492135771030576417566112069,270825063190952745406740806,3464721778320796000451376596896397894926625558765205489787500434176327,10973240797101630572086985925539460442811185480,6302343096333325325041511474896223812950497868527399352649,8852463566819816438929447163699081400222921838107673377099,11463802731668845588486416323416821334386424219,186112041659878626689416888997833357727,36602159508052907964832,422945697007493948399655129803744581226290225411836876043903580582,422940876193424029518257687978816933877452885516393226490984282535,2466273990020272877568820820392,51628377710592687136700400663858828780003307115839298989210027,422939670205175293023849682238331281818381668250915627149520157100,3464721778320796000451376596896412519436732363883520888093684770421165,3464721778320796000451376596896412519436732363882930376084155671919022,3464721778320796000451376596896412519436732369929478151740141490223535,9612581355089297312675187289165634762529768865508600592816,9735180998358568421343855051337659497219267995283288766897,9539021569127734647473986631862419921716069387643787688370,9833260712973985308278789261075279284970867299103039306164,10004900213550964860414924128116113914126533957536439351733,9710661069704714199610121498903254550871736046077187733942,9833260712973985308278789261075279285561235175851875908023,9931340427589402195213723470812899073312834479671626447288,9539021569127734647473986631862419922306437264392624290233,9637101283743151534408920841600039710058036568212374829498,422939670205175293023849682238331606376554243638053037619011533243,3464721778320796000451376596896412519436504573244295417311520537098684,1904750941136227919184161756435696172008803794122281966849204423321852958566660542,10004900213550964860414924128116132049932685868610968893888,422939670205175293023849682238331606495413417241513186195716454849,22828264234593452811222861566932791833436898403542558675746011298368050680789365701059,343791780194001217382866840672808124598917862989912854648659579196366737521093,41966082510264948623603767019241292843819691328366813873283350988828326346,34015270718762219140478928265898148624920047000537314466184323092473231820,3464721778320796000451376596978084276885606045752764773782217215457742,28383000808003960835697677082355263414124751341505061437507962153475520976,4152254726411403703671744173083267437359404240956684409198014404278738,81960142549409504136519058457527294323463163704927457975220691,41525058277018443148911163011631668394036259261570003698870128912385227221,3464721778320796000451376596896401884476723358531408314259974794656216,290413231791265025296509808519182633030166603789433586032119587216070534117850,2816342263349257972800445158791644156758936626670100733422550648052522836449606108,3464721778320796000451376596983538764777823722926766949920621110147550,46051916347564962385765142489709297356188618614574374335026057726713969120,28383000808003960835697677082489149561059931977868843508357332492341983714,422939670205175293023849682246972075196298029353715480419852335588,6302340103177972065905157531029845584388876595533509310949,2416734624242149630103517411815,2525685431496448285460685863401,34156746505225290970786595963877866,34535439787402737400299,1904750941136227919184161805571340297964720191671023140494804861183077810552715761,92085665541178270365921982667565519034531421010418,30830530399284500837718460707813875,252573928623278292400632431446867753461,287758586387105632583105014,3464721778320796000451376596896409861467647410203956432104972704561655,3464721778320796000451376596896412519923678598952662722404000774109688,6302292208307815094885625078074192639078381706945221638649,56520576812378556248263683324784645224209375330279534327423801477410243322269947810158296019293492293538184051199]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 41624039327860987882361357728014666746286441731449112087848974524938306320776242453813933294170465725373671362867358791529506910920119201521215794103206484430388852771757580324580883451262116506124560844482639955063964910204915800468970497753261392675440823510019654251227958318205598811811573223506764432363574172835598222565120228197856848784549630743127377434241356539971545951585247083020746141282057143580857324662677500195440695420496621002849840816268913374656666879309809410149161263506159549803679775275957140446016929995929165417690018313329452046847468145893155980115533527353333107203735836471953491604669834275162574696984627110993209129822064144692094482845350543863926338739103721399316922174792857101130421054645138047844044875270828643875205945381171497647515243283107220014963215905941771837887673345375767780171603618235074222826421599078540812088309651176122164577210657564895684314509041207376534565842736245175882486319401496916483597169209853396799205502695530850640315332457850565153392997817189142097293597265502795775613934499424924462526930272487023243311914881251496539945691263705924108822947456401604017586108964452430546416650927226170305003872178044144530020599269047565649639523575063408234486047310628096696114398550371368094926530039897500397175375235995765559268957170151546094029324967010271016293768309520875495999340778403573227412926691983340152101645487987972856219504294882616458012236480278563387035634767000153270889092315123201604027316528041447736964275496140874608315434616845988141153742014975238283301550871766635089785295117245791134944253551661311212736313535366188879691885202781149939421589881780068150287415655547237871681190005559386405386613769505833371962671697557321652332324863926706092059520310392388166463066590552248297081885163569134810333484087886898484246072172313815370294569232128558811702405583145552152633548982632618188282809447089010279778466150782642729218792305308721520986421356076981961396068065163860488845251936594515708434892099495503019326066361445569258434233261856495492234665290933001709462700826299838732949589387983770421865391092105195385811965628355993099828929043828270330392786946994720506986236767194635070271294306404964327300584755671869504201529683172253749968233533528479589650635296551566563583327198464347434369918111524406838472749311528332003370498668052691888922719683121761294963862196527640179789292711122981225623234308409742820371547093139830072041736244488776891660932894547205113134760303340397892425571692246633660274777144085736427917291246949668898664227610953275554293160878276862434934657795034881826606683701840066236500264860653497118629235722274770855463850601975333764194691756856893083897203324361587492800026584902888894190842402326426053437866891778856686742822398649333234595889260846367993628420831097048438023819319894530205608958157705241382390410146289091075329547763236565351996642194569603957039940087472732280200196872078842778677828882864362743155735122015676236550050438657283052946698880480297466344974702004987906716512083668036576300552398635958821668186095260188898976606816047535578599083473349406288903316878984859226641016844362796018972784909059282258464655360757168284748111932853378588531446622141651050663694595650995113741053647259169932540808430424273503242036593712086399456180735026032105350229607069172374656218599697571267369613709608488364)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [25962752060549764190501019967273505,769322779334450084824905405038353593637497766960970277,1257898209957242648199701641774,422939670205175293023849682238331849923954832167182357226098801200,3050356800613450082207563692595,3464771152296778414551755507529797503191773103300834330209294056962618,301049538270257990450395707,295012731564574978445982269,6302292210865442965661882647591055965242809534513983797823,6302382007352917617553628267081404289670572325775386884674,168831915257431469141022581931340970588,6302382017950454944800509893938197797142117909755052964457,25962752021863400093065534578932334,3464771155711325488412610799783811727577168363480208405126661165333131,166172485670591416561270988852358986380,21614711294386582533559877784080807542464479446932993800818870913717641383507986627221,422939670891748262936214174314881005696028339970128221829458049689,422941277927872236176397389412643914877100175926417789919675300507,6302367047788960582682038169255303523201857835717121817265,291380788044465580995558066,1904778086202304015979226348713716860983134480687409509903068142255755659824085686,3783299521305050683868794796727,24339891873029890508270741239020217,297431321127621364546648763,24339961177118580614623372737952444,37192095100820371061438,140913745681838842119676931588005608127,6302310171625420832586843373109969047722433486577716181696,6302310171625420832586843373109969047722181284998583433921,6302310171625420832586843373109969048608057346100869479106,6302310171625420832586843373109969047722505544171754109636,51629064382348418751509450392070786550338803695297857143978693,6302310171625420832586843373109969047721802947445512223430,51628966302633803334622515457861048930551052023936443355511495,34683752310534458981065,6302292201000083878993078329909567445603459261779002997454,37189807122656219544271,6302343098892603641521249588912952234209809547304358918864,6302340103177972065905157531109113646473549263074160294609,276876482906941517497285330,301058836402119036642310867,308303683645916501410691796,280504588657459513487669973,1257893372483076767402978753238,3486192698523052831414101719767,19960010633063415109118804873722584,422939670205175293023849682246972805511640092465484758160824384219,28383000808003960835697677814533411450685353489174618189368787702264380124,232513542619168447166035370659385648591889439989644466487351265020025152420573,164842852383184686497463024529152031454,85080734004695224972493117330371525343,10973240797101630611707111811769702385456691936,3120134565952866737939862655444742355137705535084655809894138093932596078744222437,301058836456188620181388006,39881383658228796870613430416479369959,2268149173217211279009762818793,422939670842777249663132203029376291079169807064898424587773295355,5621571819771113572481096495336750272135165431226879080903289091177287,6302292201000083878991748534026175083500159305555727629184,28383000808003960835697677814533416896532776827678429341201178924979895171,232513542619168447367245968064523228109528748370268077509240611645834961107859,6302343099623131398289537034433217883919374179192129469332,422943085733237878785239806416700215471635614312950574988458736533,422941880529638834394010755566967083974474020762061127890681215898,28383000808003960835697677082444466392924788382149107302126378455279844251,422939670744667603494182779202677675573888082293519486468882709405,422939670867294185161633171073933768064749443511636914392203017119,301058541290275639657806753,28383000808003960835712647245276944029957703392989261881260311859206306726,6302292201000083878991748534006354742621181715064481397731,1047160340257719163301262533353311628089487684176408147925715381152105785461898529966199192561,28383337859994450487372988814442929476353159301556367477558065215163907071]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 167338321554719980817335774150285670163388420496133739207510005621661555156255127224046463495622770991436810769626668861383445475472387200608708184710240645343554172408997838288660728316816972913387403982495347656633896800100231217314356643376593776883802031821500216601966673415613850557786512603470313880047802105734481430806865718262138215825631666936941758538862656078337351613624429338318772383220856944158235857348356809860083798339941819543050210872256360679277168529327036416083717238230568885593632663543110047675644035162875039626334919855795711792453831828332610404307199553396727768219645667279401192691768632557322718083627002243418094520645886990861686475298873785756157438587317321619413624085639086998575540338748204120604167401021230065292941278961376797923072398298680528812117561160262848532964762984185208915685783046447644136745852207069930207682621525692638447678590533764029568226052344540679242538161606330578540692386738808473331312354223660660628771515812919689395259296380238205437457399390530472052698270796871200832289522653133224596396737045257833696153617319320795396640170820444073210471904303894653894575975298255717628064941430065179093140402269040658644406332542504974686056709674434717948522363537825420205786610798630504806451715835245297382245242587914170269952714132018821575867288334478175754376814328536169064672191752634055959670430708818149729066814176408085876161949036960795187158426831995154267633115193925657848444507242030029834731558522976412425588701732198614042624349991641514592069062476428214329263718301108996789137913579477370291203294101023990738208966527221784225617146314595649341812142651679838775852490663306883182724481232406915022291328899499644153990975467354452922168809473702419018487914311547396116798274986299552334702575826280474644759001487313163654242339568448169364993716443913421753354067211446297654809514711336310722047232311143598829197159865494140497298233437466752840446594808652012001479394229502919733872955538138602187302809412237935636710459204219400197833642509431293592840839279270703583120278262637167493998108773175863667535411321528445940093365590049426235932561706110984754614248750565158191507249799174058647361395653764038093225704976504071593249827409158798341313001322909408286389483566241288074387594636499636484032972564541460547006365768384952821444021363222363284646726890732952656560015512583275470622300053491628905838234473771445697360440064065801277650657156903876511045501913994288915237145033429504841733327438660847260028443728083423323670499036536476120953644265569567290185045906309452738895171196780925861926866920281500172334627948315989285775012691003881397858322251889246100989587206875676414047177161639973235562569308481443842076374697584656178409334796113911285849901053568552143604333008831684057045835345263794129668381265882268415067647378888143713202876018786086377650345131164735349663968949395910494552447092458546146744714082359760493310755714890651512307016751188971695850001391929828308620409258565561996708038725734042869744849467292446257281134492988603945534583054117355430518490836372127262265404798009068381276)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [278653097728100099198803380354237633535345025028431420891660664148013104282634,232516303749074538392559524367916478270285082215532079902755094595757539605541,6302385000508270876689982210888317869851162305540868291676,51629137999004331044691172495216378035843955054472650149870697,6302367041576151349107745861398239712059678852340191083629,51628377710592687136700400663858888204751970272936381671292014,46773628239752292383868226116718351374027879922801,3464721778320796000451376596896415843723765460566364941734619367226623,769322778442393051634734928467572600417624720003054883,35450833958894656408265357485251699137638452676785768491845173423784115505,3783299521305122719464814525747,18600585601120942587113599606697196462533655868,305895129976396709213683005,36602375933722696138048,275668147256842928113237314,769324972122243753977886153944088018520727887314959685,304684728399037254392528198,769322778442393051635708553462863110701866681386679624,93912497986343528045383368948494476499366108740938,6302382017950231763120629329539609402517763395681768455499,6302379020410953591059081517783897454909217590985301966160,51628966353517443358631658007387014415844714374895012442029486,232513542619168447166035376656657751216396507772341691954932234031137159396784,14273783760237689138258588106486316309147041201,20852763512899266268910113212251572,769326433623902865610743289260414136586237296973725109,1862087911828140880508190342582,51628990822562457322724943632787512400528096066192434221301175,6302292209038922752699501972746778575347432238619678752184,110354525014776092593427474556013909635699277807034,6302343101084633057398511435576964378290929383194569751997,6302292201000083878991748128308603954650117561099664244158,769333376202727769775879593858361308028221354904141250,6302367047789362170338128892221045725626731768573301374403,6302310171624796368161818155135205402531776600896085179844,6302379018949095141805002109609948050700572197545273736645,3464749759933990641988319424676926078483698788420229386328006615907786,6302322144247146155791607699293942334709207327131835841998,51628377710592687136733075750264821630981946658637940370718197,84416120086082913803342902408424963575,2521056175667376202777014817009270286484746199607544787127674226884095]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 4851027422714358596904625945144134463577559031751160683760451359487714896610038815076218821594193520588759564344312588624989712163584879587241291251302473650393564253499321197600581603941865892313050461352993070439739512571940694210324422443625487828588054195389988123127813883473374222221559077541956798249945402375230260682355102274502999459688245851609114280512759253289071596299494849650144938065853038296809348043299178530913107000502486348032741876316065128046283332011068415483820032565340851974905605621912448009427556435192560660220668278422921078939547855959914996015252680582461368812776908911554510436938109158556096998092306320072482451212867614790985886309272070164693784145570942296220077618185237593573682837432152146519467318831260427263211147187320799680304459284734003577355375730327602865958403700472016743077721437603160935941753968838174027166542377179535233103984166739372791226481262187458912352200303970480993522497885600594710814877397476903197006881117247155749468258954200108008319602536340221402887762102981744263940910326273679654829881178562728616340713385508400206029315863831481108299545041260631782337815551922198439647555226383492176709388027253055074433486598250542705235409762410982320940720336429474040604859638425615521128891174437840934066660262765149876374196918877971200782703742676760002322985358436841240445207293872216189365238228093431243614659640982300080522472100641229788347595610284890853237076624637214430516293534737420869081887234248101901264153654465620493336759103651379767049620090475080415492218814313681331472834846191395729511032647799175390491584705483072408224195567758741037699679392865421676466271434853175730353439756922026626603338908738278208180537979070234863653584276492485916631965930201858409893727459040219997111117445387906502085845919577148363922285256614287112153320256124846224459790415242616473418188762357348728586932282386019279695355291047720916246430547055854329790871103276537543164903408181791812917378025459805132136001586577236764343028469969875253802855874383296313292335874331823100862356302316139171548310573820986176697709450189263655184338539154186364712741194253558520129051940634340895809422049507209341259669412012143548003814005405371596502649031058881332840843713093308206988776853958966559687333904602172868662233643420119494074056026064150418761481683565761417255765066618991052401575663909971373640815155833342822722012403236779712556885666444863049719424014733407524303308200163591923946584493091683192631125472890684107115607024406232931735500253065749335994708834416742244933003955548906619945037522226061487751911817349767210486467251442119872551098183101669885436943348678731621515504960128428944887758589295600649971722432359919672225636448427024311757156400355726711206046356726850606045575058993975439719681378612954234223665543641217745843594066993436240118423364499924966445391754895080787881577845997207849314174154044189192168567051965504506037953154428837919484756422597)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [6302292201000083878991748290617446749403638506156909674022,422939670205175293023849682238331281818381668251113798731558960679,769322778442393051634734898757012542651795944430648875,5709682305021128614982271691762444252172271163,769333375756538618635797337150252157303555286343892556,2971186667128732985179490139726,232516856225834272127314194458289020584211737257942415877781797917337315982951,6302367043769831216152282606801364426893637858124199378537,6302367046693057536377698844585257357406886413409163951723,9546239214675465211661946606980532969137071463262582811583807783589115100209006356097278107270794,769322778442393051634734878943921381182858083168960258,7969746135281064456515039276060503318280848403276615663363,51628794645162601018116788881020866535668671647710425956761348,422943085733172027540457374119997798754364748405476819483623702277,51628794645162601018116792204658812984462172094309595658600199,70159126455017872998844341213748784133522611552011,276875449727126210991505164,696981374102783342633197795423546388791053,51628990819570398407926032923835591219193671917150965622652686,769324241371305300492558564120042958168302924703481615,3464762926782590798073010441743228969511112304552552603352564334083857,6302367043769831216138325307157799729205173142770857295634,6302292208307815094885625078074198683707479806481790156564,307104349664727064778850070,3909590726132743965,422942081396894367133170602195784187470264962990111013179846049567,769331914656488943823602158643251600036580264978431777,37192094951266923757347,769322779825169928355517726124776898625785677724532516,37488252021240913510182,168167464004140318298998057034499407657,769328991653214282017765751273586167470540953113345837,6302343101084856097534884335851499215329081133347097558831,32470161148235592417073,302259497341767511475601202,297423793991242603572084531,422939670744652637717550337016028444721184280922266265822449385268,422942081593164555170846080093611789720978180944757544436326743863,51628377773450776610556729816470907694552007650827268236001080,6302292208673190504218350807674671349432618077442572304185,2297874244812247170029719928634,23071475821357121313181246740821148932169208883795749651760235209163529387351852269379,302263925118857541829082948,51628990852494009740077567506058299924666671765939313031003981,93912185775905431298988424703923330750354430377807,1742405241573313085080604090019103802113874,3050424504739119251528302051163,1047147903898280959193357535373289298125318103906700610693462213725069659143774847278066188156,23204334446100956482164211436699518,2832481768008691151386056277888,769328625876217295860093823961828249585867969399111554,422945295665397524912068761241425562930108312369805324070410829705,28383216540234448309493912812651872532383336520118457488751808012826329082,262667947567573545312613813655251086870720077357742194145363392816513831540961081740814510379468441864681632919106345198498037759]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 4985512518441334554860715746352760838150047870764602418323172110457067746580253984703766349058445190282393595953210872203696018231262162588547664572083955428532132311654013071893102784671360785395959152215336541208094297044980789982069884078828051211631885684015853666021558196396744655235710158932379797835974373059412194524766386058926578856200515057398451671600103893833011069390250467262220346719480548214472667852595724229682839446493922206433286329383764081334648182604418581601439227865591130678864922868219076985416001938594907424178591209341862931662988274567005113704744541482728873725200235607675477074035058697736331792971360727159706244969235182174422606546796384850199342754313502543003933335567553142892344645363055639152787755148712995772583482519396685782032432469556615414525035314170383954028208895038072760794968916693092770438546316928136585286719024326357525995817613419293973932999336183949023414232747048503600236757644184615603867656894267912724697562428381494440523239359503591262471947015512643362472190545130917707809328755695462248784862143259617330881539813633350239151003926697009855122763607079306423857130098427324238248566220531252971486490924213319692224245415026273273604848443003352238634584214820199950508268797866759041857416714005214330761196483570863706551902244941855124288643180269635515360173127141729555229149542645475990246752628630392128240530621574671192113459025622737991024918760711593299155306382218158030160086171402772844179142755857159021308276364448988369098983628566803318976756208964897616722361124669490124781286434148863520024376446233978092988457561833269144666524692871995427896802177712093567551476097451551735854648517646881396754247186284980479002788360172803173792403483996892306902799363797943883567932464029284421734089847795783879380741034142959648775716686027368547814535108204392472258478798177143251237160578838564536507631279451588167568580787639268423162916056703977843834032040330075375147708825089118088177540322366972373303962493260016641136669507856359326414565445541217778857900292927087231598460030047349657680973580903604247588335657377129965223600244795121610100458636472614276485871227435777911485316509052373102730830358147148122206495647630310137632279037624495664643777109798325157057158958306459649141463931653402578829583695090371824458767325817202528952824432911551443661482881054649507539092406815209338693203999095762142934613514243628362665368899906717622145303275948130535536363469509000784209961544845322522018761012114561573429274020975286267539592703495805681386239527688451094015961567445714554933111279838495621055631739904436483841189500133116561298758144393584483606969934511363785307843778151816069010561363564672822635462122335556794989281083735978712077872287086245490877876890446751448449971016569249236190531614978301295697642867877604164076922595558253640552956123666034039783279952281454532083371367635229513223118430306659457875795516532192901076)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [769328625876217293201313175174539926227479434976575589,11882650236721534887557194209514081529210628645504198859143313407802870734568612692681730149597289,35450833958894656408265357485251786258565259241706097994813182976323272909,170823972399068558044529208829634461947,575675648168712656685437587822519634815732387247105846247524445472796139141397525502799528279387401077139,110354346587033774409510710776866018016647541670300,6302340103177972065905157531029850420092803554802215961087]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 19560010512620905126342197841816376045801400966158383739977171392111324534126167179199125458799765858228112250914687627563263389440472526852227106241015975035327323502062080802302215027265092694665485549088574934208827952920210051849906797157438417348141128332898633184138362305357947941251991484557192419150228273735746076178622957831769647171713218364366790373837411176680872439772598913939431254221739630516757252171950373080011884765147186852706480643933587870461613332643353515246943532441421379941216229445584755060529802495010920386465644113828571252364498125527570322234205387465910807631301685901314361424515118704105671146204917792201159682111866824799907987366792639759387313454196803667687750529785298692657788825925389102481788504150557092861789482764190030413244285653746049643235646572947207141282126079902883803572983910282863010046793624118639546055102487590680805676100861598060603125383194685732968707575284366575504462208395228978950037216121992168865090210127922753800433718798311287569860288955437100366347577801361897546395283731816073148294568081684184193660621641788990314314788414750628798179630784039240367492073614040977238695822894902141774231813078291449540990389878628842361885450427537587109618925551129581436918865193071754245451850580878655833926053686664560209246917841237427163928389925642516868552813179500129466957434283824062295954800702658945036742194717755069264835304102789869149676795428482773856490150506752425118337777497103938362080690609755813181724587118824666482762202686738482847494979947677793676862453173136885877759508606900038044222969153956538708088397505208760792643054679960844781861170200824939255768201866900032803353361569385612550151928066494783342371477045513459458291264717658083066677434404732494982486643065015050120093988136537534327505209918372281432189336152638692541181347984981761778170805593968250301796031371471186190545903107143525382176227043301527223447128872075035052821183409799843531297818965729720520202758726877654369707682215634327158579748557151646308081285903167084905420280858474425691406217685924271940448787941265588330593726996941560844778810560801562444195008494236035324473414483400073387707778544852145381688630706664723303714605748687727748010695068180775533978831766366669205370866847366099742739536553345986516692880933971404466192933782170081072422800961542508549657607621056169407084868558979068441182517767086805059117146589971527862066102762654934719847691441142219960383349662885828404040803961990601217348685455551369739722448326461670781681961599248858128095640848883733122530412550490005098697844833481986735250992172139963869508497121841117315121016568228705203176524430311374119890068774957081837919444268424542268318244124494736507032884702908574281557732)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [696978713618045688164392671673345446298115,232516414514104286064488584170936275855036890827755179732377650538839371170343,769322778442393051634734928467573633741537622399140464,6302307178469086275324216725314655247051694298730975216244,696981371668389068341547059902327607149177,6302328130556559051148451606513060514221195246885898830458,11463889865222830969114797937490640958588732072,93911471977831183060880722527334152950031336620713,769322778442393051634734977985174171832835715968025259,20609394366009710620387681975124652,19960040339997728289533482445882030,6302382007352917617553628267081371643507255399689730933425,2416734624242149627904492618419,769331914254901287732879192901049175162647408798876343,257532193476997654453535416,93911873592716509277559902015927656624508762342073,51628549445876062609725705460948013994788466755880345757041338,6302328132384863487068233839761830621936527965807780840123,1254941987822703312598167427791829173782349904696460011442865956371962406961193619461459722949,310731423892980938812867270,5621571819771113572481096495325841962425368478382656992928934818267859,51629113404235101122999322763930616327585881630837187067986665,289508606498550349677291434997201527114844095102083642220867284646031811986179,769322778442398498812197598750897072230683705995444996,1742414546169283596416675044592205144539909,1742414546169283596416676143470514222940934,232513542619168447166035370659385648542881468399032698834549550014357889139474,84416120086082913803378940003683943188,422943085929442217039768293819919502947604757321628658681848808213,3763492480381408793662777606935,769326433623919205145881475338781806634525793109426968,3464749758326856405367350992159231622378801881955062335357520027337501,769322778442393051634734878943923152916965889231569694,10304702135972683361238519361880864,422944693088150865579177917296880815699853175738816492519682229025,3464734948785129358757047414068378951484540655137445142443609698878244,60668924606755339347891605052419763208036484157031342838072101,151550166658241963561844463319507190569,769322778442393051634734878943921380966656711068500778,4449958886924632876,2387028893689268060276178305838,10385851615280202795499763614630704,93912854934395602039678437895811527530580853146417,6302292201000083878991748534006363207906184525589024883506,422945697620599931858911443502429481261762938295517382677001159480,85080734083962077393206224299293131579,51629064439218369482025971294559045110438951518599055431451473,51629064364377793414555859285483597580021200331391407586821043,3464741532411204035950070212419731737517257541456336580223706745553850,3464721783945716700448184421550195849369460423094816062599179671978941,422943688629297510069742811325980119211120958465285829756403860414,6302292207577064276220173619021907724895099567925961704383,422939670401349690589880563759484856400654388948655184119365649346,422943688457634058403306259487262872735277518245534222599876527046,20284826335856732030056890752549831,6302298199003026514256686795047693740070757812238583874504,6302292201000128502270187992061784226141090753941763015626,28383000808003960835697677082489138672024677394607222449281841912072684491,3464721783142247678318323774565410886285619068019897291742135908058061,2436545287220307378778097271758,2287990063768978781201242538959,3464721778320796000451376596983537435549887377271389405080060785640400,41524370744070352541207942644100328040796733966245174114397241406017815509,422939670205175293023849687712760839326764076922641150621439181795,422944692671216286530688238356478862743854975644527300805592400895]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 47949080101016960090707527078511403178256616512201555380733391768616676313050640867761238277237553035341151463632742816059923766998050751963626373997310806349365958791206530667609279203061186810942623234002409338799215450865805786858544170447344261744186533477815659015047912845815998359277897148394270558398047945527175805409083681527096792426452958490882570109898578983375224707511977976984910929445295990445534828909588969437886353857384039319701102864752015642264100563302672973095039824306204743110066254666602356455815884402347106672021368961540232527132513011376172434028981976458316215275728170797108842704702892884850162101490713293724213725137368199425005239361810187351449032315242384104663525636359791853728160661018580956230712445825934438040508450671783907009894000677716029321960732701000145938325571672417515076293506776129897304626245992147048061227006879328225834307738591703428265271304929700938554425238229360639512270498140661420501925479679817535516850479448275848297805422349441503522011969222404389467750371245012858711106984041453604625656421896067648553784429671044562254421763364722100210876432367085191470748521337417890662502824220519393421087630550534486845766992474737458236214351089355243686369239318954007933851735652072900406664544143596099020502837283267926068704565637658959910734529485172409299165380506580122355453002189356325906165726234819745822735664024702726386871086641321063522625311885363864891233964584881670947243775082610345333023267350687254457948280531928130297312669658973591312263947300446826941577693734985595647731128955782517550224749480538607383649858110645792332121703312280928386451212963667255628777595147506385764047847049169648618851286560537379446671038637934727747756544001173308705147652040304168259849967533683303122341073087204209402859353001188980110278208207087638745749879462899960481386485720098217421475755809357839347497159402824353360080192858654096025000578668560250842567193828286360848731278378595187781950525448664228329533888324524280326095019268927086237892168203994937251458192574749259966090946598780024092192453670514557155304063257502175505023169650335661770268531685244995301690500127140331460889156969827893213765606385392188033471651405203525772021837368513987984687355022555064329757145396838162406619663504859357734768351722749643957132984654907330085798924565619553097826190102514265504781226907910377042075495345997799738967784889997936302181146410718991613596653238583361382690117060239360554804182719327431153831593090806773834323918950681827359339543492710277797590145372311926120074721798488608936717781846207391124372761500275474230863945369546046742042057590646410403389529079241834505161340468954258687203582117624889656368670991143638580016932176763264313873754455136182114454496785617206345175443971565653120595062964682221908778226807435683629006827335214212864820782060957335462233015888252545024408108111481048050352868106390201430346201227898168783845474954212472797632489307039764579669296484640782568017646645215637)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [28383000808003960860259516855250551955381666021021468472402222321306453165,769322778442393051634734888853488243872033823974704347,769322779200716395689435868069284155239192734018585820,93912141223436963127977662106202903280479999640797,93912052020456169005485095963329812687033975719134,93912141174426333081394136498430181257353274606815,93912141245215034610917723767858878156113165173984,93912051971434240115249585162791949968378021823713,769328260991636715631664266029799944894692230612403426,51628721121309120361260435100638334437666721031233026573747427,769327529973170974904688920999312079350995437973947620,93911471977831183060959965197696122426124433376485,769322778442393051635384094335162272339175943112508646,769327529750060077079838724291062030743852565377860839,769331914656516173059095812644908034524210107837072616,93912587238340933740440492820568356247710119249129,769334107176613778903065005963078212182833379555951851,769334107176592000831582065901416556207957746390418668,93912854956173673522618499557467502406214018680045,769333376336559465550259001462026496988416655817458926,93912765731414807917185871752938436937134829225199,93911471977831183060959972453022738322653313254640,769322779200694617617952928007622499264317100853052658,93912141174415034237742151305665040561824045745395,93911471977831183060959965197696717031020034278644,51629015366440373667751180704656484790210659998218300144502005,3464734948785742371940266706747768371965117319956313166409424360981750,769327164374579962298394971489710309195622545853007095,422945898512429272971778138114360236772258357902050655364762060024,51629088923229160256869410482875705047538116015391842413528313,6302364051710604054331055851641960820365159049764959175930,93912854934395602039678437895811527530580853146875,93912854934395602039678437895811527530580853146876,93912854956173673522618499557467502406214018680061,93912765731414807917185871752938436937134829225214,51628868240879947360275723715437881177336683090438798009713919,422939670425869618147430102523486731315136457408091862780723086592,769325337720714978550311615479318331542362482955011329,93912854825505244624978129587531653152415025480962,93912854798261387217682678030798126080133887706371,93912854874505905461593268326257596622589647930628,51628917268765364406523099928077325107201641330905477490689285,93912854934395602039678437895811527530580853146886,769327529750130855812158279491462412662198373165843719,769333376336532238973221339030201808308400933519508744,769326068248471746837757135744968041106994370725561609,6302292201000083878999725037914857587407316252654826702090,51628377737532912371517913522299788551308642045292102083167499,6302292201000083878996401399968408793906869653485124863244,769331914656488943823602158643251600036580264978433294,93911873565487273783905900359493168994665903703311,422945496728818484519629613121494192116540467115052326258532861200,422939670916331049314032984129998424508547432448908813519688058129,51628990804600966460153211602496557132155977178858071426090258,51628573980782186492297826865105492246684259786199386926892307,51628573965804716330126634449217607824286344264823459554805012,6302292201000083878996401399958505273591883919999274075413,769322778442393051634734938371093947952522227554206998,6302292201000083878997731114791541798991008630297758811415,2638514562303049625678696018564551701960996026236937719816848708024340957637526810,6179764405150813292115511479244305510247272094887771325798,93912854798261387217682670775767468866462075340169,422944894151631680987499901986550459432748372063889934330350552460,4327494379747882862337079771148899690090785546100709513835961526306189,51629088908265210635398131399518961744324349699446247643170194,28383324412940047125047800028503658718000251930391869437822740264740210071,305894244352561382026790296,51628966323585889826094766242575529194880057519051318624535962,422942683998660962792843849022799528850983796426278565553032676763,51628377710593052690591926207529756362671407283912980817003935,6302367046693057536363741544941692659718421698055821870497,301050128710196735666800036,36750094003724708791717,28383270479881270294430796598384919574051201909389055939011636016715154856,2942298726919937330503541484328125949309702378301457806849114503029091440857335212,84416120086082913803270827221932492205,3486193909219849949115162052015,769333010381129285910067786230253641922177949917726128,51629039904325767165993495514248785223052882799300589502350770,1219712916790592719588765359181603856696759,3464772800613820619150582783084890574370364041162683476491195225753016,51628966284663177997668920362778556369567107577748641261831609,406215605348722648052942266,35450833958894656408265357485251786258565259241736321730653430849643759079,6302382017950231763120629329539609402517763318715954513385,8578357879244304410114356028289405688707476108923410948053206738968509377879224223362932106348024,1047162827056182081637684191974882171369016101143746589300343283537758233633978543057239295487]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 169706708351001127107293222937753707748101595977229722981741092438186374680781260744753798476050849261713132839844869611295273559292439956246790468874380876807418210815484932038857749452359097450976940350085729133548092990228539412354467276971567130266126661034026227283551709158262969067578718437005800943939538271998130489974469048136094462021187999541335682417722651569277502933359574081193322810303556495668950020265630333509466584116061008820089661261811667697654381982114416232746776879221921821889241368731069358799628924173223878005732271119500712819403058764119983197189814940490491310912811758237158084094371382798328785618496864160880211256514440473613818939841914756523432707864593420974347758943245514201347466645168443399519439316322196057095771264960847597805858143146990419450803170534480458636062053706954508417788363195545817787999643651089107693625863993558786687498566650550691294298771035220302555687913185211726320895113746777131793033987068202406062649200440790269173644479510542490154457075192724024026098101017687820447210739458651524191484112633100721137652499511014623763887168694098602262639918086299712903577845525563316186593454092586978187650309486964809671910398632276579643737253222664328896048393530291047768950662566388836864976364826328770110006389035940029686481704264692494848233007154161372978156935135475665962870180450245379225058047643866417434167587334118622620867177910116238029245423903218009520208328615395370771295797779637066418414983686034891050771607160064158665429102311475611632467810065136289167644700685264166961056289089490542663453688415054160320540949903078346316920016826672152925098163305438857164108042653489444201288106896820144927105799396906940454240334964283428216299486262765853461076255887052649959508038564157479866216588298641494145988218227661079813224036474815245918867077271471056239964221854664419332283299407554052626435138247734931884494860248189785463803378678407973289069469180535127752951149377962506568509965071441304665557350589077947901314466952973714083940969111586037478288209556916848152021666428644225869408338079188791162575346999347391105878504571553451469625745591490260295602813911379413055280568282956149795418238078323884524900369653183286849026576426925921984564527397901348818122969362018323186423599244505078078004473553336119869988762478821504830428990010298369593832779565944316065426268063636427533690334982344374243052204517546532397700662119308855830736527177173842893515179990925978139792931311938129533950763290189103097030220967739206860554717743722071009529673369809678459943806879945695522112677635882532939476795255776493992998602626978221669520625839944781813930606621887717414637755493169371175271037527914591603116790860480052447294850607027581174703239255265080771060724774143716757640379955350251956071179079114413864220611997189485024026524427983471713250223166448413038800771534499087518506499863549807432719034386918176820028421145543812163385020182721165544114358866227894437429381587679470859354766520870674954795098205194796393486751192151455527585945600481559669532587143330182406217471633509776344556199365437269453794897195009907891396015774637948735890940871508797230249)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [689923958851863470227302496036101134848548447654081395050853627018525792870362337853930818916559582545595,93911471977831183060940158157068295061809724147391,93911471977831183060940158157067556341726047389376,93912810196770990156436387704035217218205916612293,3464769508399281737247973122333035889930916166646932009568204028659398,157531286753413244287170806126264895175,696981372966463275720665887550667765040841,414716969115530221359994708304978686191608237055970187618924087030,93181702620642162666096615197474578009474440021822,51629138002005526084328548755835117326354238954133247034148863]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 38007970673214567268594292941696392950076898995756016818964146213466952180394870238932983708805774753198704883743664417052841609481775451557421719125264875262630728220013744809330617861560499965293031445931407041930070833535652958661761924871780994941568913136566518714681911789909490004570752820591875556201834002771171212721692894173754003973083295228953299276233571611276011371089866234096023692222730568984296781745949748471080060224916692992672822556548355383313310484218196450108325208679083762848385819424344380890927744191750637043773127162124872424212435690036222172887757867765268022686973023591963520967457678247836765078845341281386397927830739429778898386315097694852696428500667184224316925969823544728189328356322305417771286474254225868472197321005487826109199279069162247519372793941359866299305983622898938880375858257113126305843710739068888231052226586630134252446311545237088310836097836438816203450439651537061289805068051306801599085195288127923497703839841502316912944233213461268880685322645459835463934460575025093715764868544388773421079880622563270332574887327180032242482510495094140778857450602934765271953467516855081808649433007042842087952922781326958523282917407004609036061388327708542448776075103215991133521817055376416177755376587907767563269367498668871746831395806008451777676451440554998073945795378867223057183580851358653190272333092781027439415705417087687128255003056313418461241680057822930731624570538175253579129248976246667241142572620452765345009113303867917225937648659593478074051770712924908437076446149547248652750555854400850863466834307226729157577497268731216388133425542338012864630262992860100149585715377236458327117211148805416941975837928507136030012964089084904854748427831359927923026668425074908437180789137153372055804500918657828325153504335164796989346668302744921229091129452568417100357321620528052571720079188947352883183559930299612053850279983783652161209464180463916734309628611129664620908089023091832265597806607154558933007707664366840057284398264483064495632388252427792605492147795472961652556532020669909280151961337587127091867602143131451564797232186192283336332806641085420147675774452764106006774142793961372712678492806123874097562579377627046267252666012119844485517364265431597726430733846498483892790383294323408765380914904878450898149452554211977600691082564308660979307329615443018641829431220498968546438737479802729670542113178562901517239520349423085451001528855371336009238963409958186642298190557715777763061448693265245354450760356389031941920715875750607437590308841063060878450171836635551667172254704376588829732657548753855881022079737285498104386081633968902104326803382870374334736047152580444493193728823223243112799925302856480276605237335712177177487288721449755112343430632230023557820504974317440178250463579600)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [769323510620486635041099462284885615180623333303797852,93912854798261387217682670775472230889290175105307,11463971532990891994346029147396424582959483184,3723878399419406489255348455756,257528799204030498663418190,6302325140325948731699710554077207913578585818021200415069,422939670720156654306388323990296195543882000969265912193526024557,575682211322795555387716603768777643705914390963524803601408050377078695422896959577104067324220535425417,127827432836138508793937677360871858940949350813534610886332109374461883416829703048415631,422942081396894366037044374197607079996664610694670537022414014864,3464721778320796000451376641742930148570028599170370150452552784431506,769322778442393051634734878910071458792094821145397651,6302292201000083878991748777444800888262693101805344410004,51628377710593052690591926207124108170598373875434035791284635,5621571819771113572481096495325839967528540910128620301871965845375388,11463802731668845588486416323669095481286609342,769322778442393051634734878895557412386472404370573759,3464761276858046498053355893641623174413035049412901541647256187095539,51629088899283917207832445085720301340210907951273288368671231]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 11368384900066681975582516083777798263114154606220944997243512196432282588769097483761238105565339447532586273555204968835872727771440587328843134505715269205231034261859153398648900730855722782439788277268216598914529723248036481567506424535377007997591560168899047974420105062946432771815683601643264230821695672294607874801643716224693906616029745966227880690903975079787424110864533434553698349066156481218872397770147719255932427760329609316163858964808469418001353954333497711669048392751827428627596719534406346152449598146711971033264132857554772645734420072317182001554041869095679589085230293752931756363790577585924925938561137985080406455813111375741971627092589954367180572519995199492674326697003234577075819090331363883396266026770041877555462157830815154498554166518506798581549949592721844701322998086861809309043372077296057808607106553138122204928006271601916116795175159471561071581147258578109117118454663919419470655464194547621462607498465031803735970666551505594164581430332565529026928318783915824537455227150054764301883408110557218466231834540424366341439340129781102386844828961925652046751188224203343953789151202880609013857061720202347447333258167162583911028494865999735539430616770343652540082138033909438444539762853065216672015623804674833033276344761234244516389118942743800355155164524227628884047956691359687725843989146640547458715557054399028451046093633209603932659024061194591136764536892438151717697943501246777394331148430320439717298034390676315657353747747037625613002703498729072996697155239404514200025007459297563503203572437929264385180979743728720815144201704170303006357291259106611357397987171173560526564178679325859252094827146472165733010043717629903895183976768977358379232311159323594617749749393416509881396182215548125002631646163168161976837429081006742692122221165667706411855449962145392989665423818273071114226595779109676449674458592927409375509670199841810488881337914543153227401527887764592555309141093965335984519050513549724493935271826647008974496533156287172421082276573553405356166736838924381831734025648429321847464140700994047872036510527913434995132949542011147027611890311426011896729672406637095308935637417446267044310687412954664969410575916353005588228341435953164557983921965761859335299654990199830675622818633725482375902931393441787972784149984614967025323989845646836864533453423311972313172373399854534403095672881284358435126483615064985282498599929407458237317309308916657760580470489736253546996273440014821105335901414580668063162646490817616397304156261137965125461208359348992908017023320195578420598281510820137311534446571219192222638872020431840419736394856601574399581889255263632582529316614339744329052589547067769365112591275701012642286481389826061386571141668641349791923372915920719899430548995748722733426969935120324225102002706295372661672)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [21614096176952372141898197875168068568253787915093857173802704511050432884957847931522,1974334442947946669855724533238921615572109814938118209468687352184252170329672313013847921217308575741520204546909979412790138981001,422939670720108761993680730657858984998812291163877886976303516483,769331548879491955007149582544205358721487543498722301,18601070166536049604642630567756377560771087359]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 217898943505757696855176535257442129637801856572846304634004597161560681601087965932379090811950468167974385369142329079223438127315920741988571467200130606084554715049260808569257863391014968172550426322994562747365810854264877246499350112125251100528938784636619319157485223512783034963689038389816700912935471912855155039380836631379751113534241208675692221637009732590992826335396892736353576904358237081428120108040268347358874151419708034061769433990034236390122007083124210117265186535631923258448984836392942649405340166786202924831763245463373300497425092884431940245830890409152822236459854259643795549430958260526234285955576531366968000338185206719259600606455073258557990689675363085475940794646459843125586877729185810449861214280722646925483461657245569053774542071112021826939730366665623208906561947143388015675709172363884064312537022925815772217424209252872135339300977325648695417241562131127374245377198293611466326602363884488572360199409723515024558918927170871808027750223952136623273005554234878064105992322179885138198830367480123788235369290354450791604220176600344968780601274815485796048954351538636029358402669406829207251863710680454527821342915994444288324474049665469156528598654274792689172965005098958675452382874741664034536917618023257710864061542871409056850276009255116441114310622062540206587259203592988414677014499826598530099436671513706806429666214423957952716204577566686565345780729837459260493502232844114085868769574836239025780785007995846214516836929903295706269071158541481162636241954287141267402136813206249335555641923288016662103323132885022973052970359165884266272597535300872165633625878647657321668800728761386529843025223472370067413390025125246031512170657547338628757381615119426269441153873121061799892941426526348932496334481818974444715735528920184530533011712741447862747476351510484697008274523213893588480826406638371432773457217903173628951080617369592011048489771424840081949303646870217983795771081150216288544636690970907923379186161131080390117372865250469008747901085626427059263477533070039239112449272884088461767367943882617785315112747595705060457739262874271086525246864292023730693031526698540850904729694053258750274086942668692248785391535471848919946762398235557494507869049969795463385057599477609538548337281697275413750921177706580312554949400521527922415913381615660912333087102755330995772410254447465850757976756204847989348319559544749762487674944943335235469003433480157589353082033753888722940059363321634266865270476337605689940241837299693075848228167405527214372098407919348501172222539366440261663757823088884238994768382795419526173558858039086336852326740987817556006787555619525163573933856793191177868593509919779434689417616862425148884486880662034369347099104649953943061922678)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [5709682301696273456530777796160423772669627394,769322778442393051635221775622703473146345261142133771,769322778442393051634734968081654890207043929532288019,2476175087612057426159769209877,6302292201000083878991748209487809548593653609179968195609,51628672045519331791631393334668823096630592529966084524363035,93912542587828607788958689275415693132934619090205,1904776276950640024201605353082818444796862507026000628197453144426105661285191167]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1381690541776176601597956232787488559566948170996854441698943168274809320703348766094700356278649842158709951801618892980840760318093340925694802561551988209305205109517404938549597336759302587849514495148988687792721638991064616947747376778396040162008820666060135075326795417888220628906024889931437242755891867910417812894169603873745935629573578805045953870784510057830318411940045710085807026530270784864898710652412974767470798705416512997667686092244547825909271986261551755326972412183706005737489655053736551764386817148689200934362208338880491575040373171571258697898270960309144170972635137306817438205384174122616967091967867209836465234276146439592503311813327063665909249373255670054174282560622531466657806112181957108139039407815510115708416677048495664258174033987686076736712620509571482948739149547872919629215488199013292678647315633466655197413984765277484160793271127996216431868590730801506511466228937932872910833353197315212184995932706832124492468904620595464910825444960285305223230167472170474693112409297389360181899769356092284196816953889500004650102103150798192031916194279757095054285254848032251574009365938463461693844916883539846658122576988555312979881066765750308306279565533466582297235853232959655972134302108653121648398560877330043917254224736626349826768638994485455010925990571563913221811180903931248059984731974196709215587070219222521941690208618798865486110170897190414317209209357470150955976441769774180650625665124328446401191610406415561334795412274830535164713928184849997320164457478036896324713119360686552821365986051714774842456573690990562535374378140804201579414061858185939546957793258563417789294653323187001632651260206565439884711441279229435474454853011581463355616323982340492293344972552289837217292482926078170548933739308018604186060047743555368829464725645762181838515343379196004135631543028830105160075619479193721319942751404072279931428569074390034231441478481200571975222194995136208727869242765335934047083802283811485170028852654939212508560377199707777516732923332516179723084844079825161715294037397396247024050242876991564229576258896453648554724253607119703658568157695409855463798809824023604272002689599821689957412065559103615021525778363169066014534077911791771868307331001116858853996533422317324361153324576675951503140641971636550387588696631753016858328901629676223798933013569774671179840866650750534062750583227079309063962238141018751741122637731120961132445413471142347080736037558774982783046892316456112342938619484774641445375279054947991635382519039537626260822569404364711746665612145748520531430808173939269990543212458023388498070082273767277387779748882871222513928191918033315626473010856131089804339636663254677734186131108092773236447579982241338466281835291416495788087747866146074710548265173453)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [93911471977831183060880722521430348169715408719645,51628623005662024038564648093287863655452629563857233551576866,422945697620599931858911443502429481261762938295517382677001162540,23192892627121229380113713109997618863834448519659160691812998760007844034462496902968,46773717415497865997893809079955547256299849764665,93912765595280593095190104632598419616549678894906,769322778442393051634734878913698236250965099364503490,6302307178469086275324216238417969213028234585302432501753,2379065195276186220798605442964772497520174959070009576593972947989347989219201023]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 83815088582604616684075543220573352223315845697308933366390954140594297497841412080033161921009860240211777178008223660690141318874280481851477802076889576903438478481211670923171408743958664617411445522437017465693256332508330302597406969877270348688572430809374606145293168292055820800544022393412032804261420556243761042864355624819817812420435721473662287222079894137402266987809827615050480630624608934506762194134436609116404897501041264669007315582912792732427930731551280589567909681262943084765125375990277232165792661679902601711121818529216193889443164463298895881894809671598330217534668344939875500972814727426151447885305189043123685819823816896938976954624587029499743729219865073646440522427045756676842049655929675942720512587750881615525002845137126248555867975610217948179396251937702526172192916891012704803739617750103442593514747277109998083049609869149920249178344577504147305039197351514032821910441014016324708006023617437374622703974892394765649389836742812875911339832412970928141966643113726901519332692053988809048942939018512801862867279480987243739879446406599087691869367960245836803214512859340481982032888003166298335907720014322664769975984605676190245348023101793280355696464548472125707704315675544477813170636497079137357346382019092684585102140214517381572706560833122634211825983349365831184981117855668114078643637006259924511519500032188967694015024939864398906874774212066764349722152965572344849054126803220023227313430946162909571080049056186178149856566411321571667181115704792345100943265852987615127890610188244563080868446049238653837709496511278077737829331910631854522946963964254177095418978928929394312620181527354036097187793291438536043198723770722333738311821887598253763336198960608103151722811882030273304598323315270356845946874599072129726430346375018501820650496967509957429715443767956783984855642028619004111440673538094854246885772466443838643902486605206685186450105007315369347060709297416895706328557055517207193192755643648384419327206346550138974647874365626428432061144888986170269092326522848471651046865423099003395630097868542749478092694812836104681005301628184663321585297844758909319440675815797458721292704967028945168691813580982029061155838683729761755573152943485045044053399316526158344919399104847517485790682957509481716687200976256765916584997827342254855694576032532639952947301788601384505278461729619098577939832926786235033895196728911766459275383295765433738480382529911271913911259859855296596653775780446326344138496765522205451807373141757256014934444134916668627754535828744597584224366692025387731610447791811237871543344735124089803012709542793696826910677101427931181518629236027744672670212978130176628789506877978319958962989124170440030635686738254610832557992)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [93911471977831183060930254636753831875625436336365,769322778442393051634734878945135177789584902685217007,769322778442393051634734938371093947357917331953307890,628634369274411300790334928137572968845144139783838746743324037365,769322778442393051634734878913698236269045468571652347,470665931771575520743457886612066103144855373451617108844173807868,769322778442393051634734878895555641210782358625046781,769322778442393051634734878895562134572782699739140350,769322778442393051634734878895560658833256800290722048,470665931771575520743457886612067320267737270612749935666518348034,341072270832590860794322114460483548114481824613806409105963860909318923145477,422939670205175293023849682248302358115123647777552375107078115590,5675491713105414852070430525499874576577829979578015449611362032636167,422939670205175293023849682248302358025973829290985487581328494856,51628696565447985645853127068383526689180612993913591713517855,422939670916331049314032984129998424439208282696370284806211391784,93911471977831183060880722521430312140919195062570,618761341930484064537405113042228946934976574253463935602597843243,769322778442393051634734958178133542906333602604405043,4071374886409951784287743127876677650149341180921205730762941570535734,93911471977831183060880722523202082277521471328572,51628377710593052690591930860314519440365192833222784534729031,93912542587828607788958689275415837351476787958088,11463802731668845588486416323416858717781774665,93912720993790196033943821561162090595962873729354,93911471977831183060930254636753273299527391269195,93911650558020666564033027846684787275440193818956,93911472086724863870227710575970681426464277287245,93911471977831183060880722527334152950031336624462,93911471977831183060880722526153561329313925058895,93911471977832512613533724893881667572062794043728,422939670205175293023849682238331606376554244376157000944572780881,93911471977831183060979772238325048928237797003602,769322778442393051634734878945135178330146602757673305,232513542619168447166035370659385648591892102259075662598316549650779537461613,232516745811380930762530313081324563185505487321463902143616687930285845664122,422945496459093271324335162063260968197485395757579919316720308604,370023495997116597630066464929775457208956439901377345402600620967822103204226,422939670205175293024340413005461701626500923862683412836029583830,127825671862583124901532902272268910148406812415342601663130973957248676351925843548230122,3464769509604166400609812845377922251528140068707400428734045614264821,575675648168712656685437587822520407865244766227349596768072778816706201521222992674735741399492156936703]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 5617785097883290642159784598119162860277545896544155298740328768890276515149562606970774971525418209655489569508559051111281837260155128389702298982576626207556450092593223795793032282768080220219349650071742666912769148581149394736904491683422386635961152928990578554210345169742621440951660097665990032731572464318778704879417663087974063874453333244634047957482521533608149645735392241565714059198184159004384841036738426530218324817178271309287112131056605838674011282947901104009201837484820589553938470507780571213893457744747361735232564802279115688982252243729777754325724693195639674718633638441862349343377903880823062443037856247162169123648484753856212351193402477686902479890683763351170468937227562734096989097763913345727840798660756098024375462864646448544080714461604303335051542290042914495998299280530134372741513970143919999101340832649476956906933898462608298829992263447019069694762709852284797242958219798963822545249943350048548074125452950263098109825447457066314687786013784185410997481587860109860787226056250755719739673618133811306374135559834917974106770868603236115740082278298387294868934640005242954330631918378563916839662203930758220012493444751033060824399420534179235007561389107456394034027353466308758234598645667361349787043647864102734751183687398222683798776813079655434023763474558496015541288898937275853250067756551756599851855741437822992161906649533465236384028287953213065078344807775739437088964968207953997904620569043769764583505373615349011713784003520291605157189321454737705918638969873444930300267876961564898412362095045830750534867342635929043288955250182982059366142512416513555894620536014365875183553853441800173315958692784780288949868647828479635046593106533737299484829804341839787405402932586598136184127211298307215682679554262906206973501983559949739587029338981640772347728197086338232359696781044748245073619782922794005661351073937423270675906636720558872345384226208728526307869366030608376975813960594972699777305584141125137606766540724508072265220162671513850859822371083727710450971803251380895048680785135734019776518495150548021586130448121249262348132495201348953492084514650861504968877617846436618432025860826114192794798618643341888130086544415465768204209586584605967171792520701574997910389946055374320213211484516105532262275391245548787503878545836975667997581806634402784863229245632686375308013129332053325633610411529547279650662481225795510524130572079986824385607737948828646200700411231146597213279059228527474847158884286688608933319460664893253431781006589691982458036326217398510330397478231440933820722042146387440465123325376179895996412821731048738734231696084251764518192835514091820653200711592881605690494167107898743640482161163123947594279164518169482267855513383614828353742433399199202069125459381908871657078982803073248381997997728305448686755396784491178548605806725097824044762414515351849370363302136390294724724997668079357710029733507237190148693371931015971397201154537169168248610537)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [1399389981893169627500783242604585468318482]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 275 s33 20992 (Replay.Compact.unpack 275 20992 2193332749131020397476333723486341019570638550206002232114983739959659475006240203703104277270748547172124251384025396661518205329524586272066965107286902089765678425071804476017224504773329693604915554934001139424564750952954068970862904216202130659800356416068696738756394046906695346935679316236257989964282432120215766933763870390340170854368364910613879301652751305080880891935363841855512038290844002256715209716507574654834230675809634168427946876227723155876437414155285935818081422040217030743439880721153993381593101507131892044362122485742070119973140891091916033580593241473600708373980473452543517593380169403450845289789320896857893566497361587888207761889244038792084957523069123044953186010763193029458601325718690720772216559356423146935189800688922268771789234877675676552251045803877051855436330011935186143229500557382628989202013799293775860991229774623461569763463477583194402171778097570709737272030618258388265834637729749165154227478396885701596424438313416878156220057726379228717882594083678843292233461911379255770376974886113411360068675400848137714922363056055892020639869682829648356538398254700897677645282449903968439481400734982651656751104495997488332987026589215324642516826663923928411971986080598840140039557895788273249692152505250137942244533940579252046865619250399340910449939162383296949780317825183441752844463053111188135984372685133334762006484071275032361562612527349482814740560633347578546222971812931260212370444504089580)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520778131689458798460220786801177334456184323442100423098368 := by
  have h := step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))) 21266
  rw [show get s34 21266 = 231584178501592337520778131689458798460220786801177334456184323442100423098368 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have bit8 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178501592337520778131689458798460220786801177334456184323442100423098368 : Nat).testBit i → i=40 ∨ i=53 ∨ i=112 ∨ i=157 ∨ i=169 ∨ i=183 ∨ i=187 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520778131689458798460220786801177334456184323442100423098368 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520778131689458798460220786801177334456184323442100423098368 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520778131689458798460220786801177334456184323442100423098368 : Nat).testBit i.val → i.val=40 ∨ i.val=53 ∨ i.val=112 ∨ i.val=157 ∨ i.val=169 ∨ i.val=183 ∨ i.val=187 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
