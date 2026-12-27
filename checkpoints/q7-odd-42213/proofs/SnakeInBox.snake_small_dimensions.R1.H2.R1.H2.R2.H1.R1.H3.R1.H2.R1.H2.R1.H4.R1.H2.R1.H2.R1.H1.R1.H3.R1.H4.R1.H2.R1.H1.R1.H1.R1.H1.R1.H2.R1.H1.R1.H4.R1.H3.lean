import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib
namespace Q7.Orbit003456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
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
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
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
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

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
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2600730 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3244399) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863954585) (lf 1153027620096835744) (lf 15570862244)) (node (node (lf 92919001325701) (lf 86871887822876) (lf 92919001325701) (lf 92919001325701)) (lf 1044931881915941000) (lf 1695949) (lf 62129722499121)) (node (node (lf 14295670917) (lf 11274838056) (lf 14295670917) (lf 14295670917)) (lf 132503030849681) (lf 123709085556937) (lf 3162371)) (node (node (lf 102815008776339) (lf 117661166649416) (lf 102815008776339) (lf 102815008776339)) (lf 68723839311901) (lf 105181121531399715324264476) (lf 3506485))) (node (node (node (lf 1122437) (lf 3187075) (lf 1122437) (lf 1122437)) (lf 319523) (lf 117111478853765) (lf 66527500509225)) (node (node (lf 95118293049477) (lf 10603487262) (lf 95118293049477) (lf 95118293049477)) (lf 7315365933) (lf 14027432133) (lf 9445818463007429755056)) (node (node (lf 47830836371475) (lf 116560312827956) (lf 47830836371475) (lf 47830836371475)) (lf 12148170899) (lf 14698602707) (lf 3326223)) (node (node (lf 12684861595) (lf 15772336214) (lf 12684861595) (lf 12684861595)) (lf 139101174472861) (lf 8265136760400524181660) (lf 3522881))) (node (node (node (lf 9597689991) (lf 98965710602256) (lf 9597689991) (lf 9597689991)) (lf 12148056197) (lf 118210990497927) (lf 1958123)) (node (node (lf 1187857) (lf 138549069316126) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 7449731143) (lf 16577650871)) (node (node (lf 118209782161559) (lf 15772074038) (lf 118209782161559) (lf 118209782161559)) (lf 170428463505430) (lf 1540282755446259734) (lf 3375389)) (node (node (lf 8191075032088930599054) (lf 138554572243056) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 4228341791) (lf 123710025195735) (lf 3244363))) (node (node (node (lf 22541666164741) (lf 10939990040) (lf 22541666164741) (lf 22541666164741)) (lf 6715398561535624495238) (lf 12101532526851584983048) (lf 9298240007368015970476)) (node (node (lf 10403111059) (lf 14362001443) (lf 10403111059) (lf 10403111059)) (lf 62126769446959) (lf 62127843434569) (lf 1153060609606779068)) (node (node (lf 153933775577110) (lf 13423370312) (lf 153933775577110) (lf 153933775577110)) (lf 12685107379) (lf 9224371956933029675162) (lf 3424553)) (node (lf 35736342732825) (lf 11806208975238779502624) (lf 12986944728738600452128) (lf 3178845)))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (lf 106113677893785) (lf 1614019) (lf 16040927399)) (node (node (lf 110511187435657) (lf 100066027552796) (lf 110511187435657) (lf 110511187435657)) (lf 1532077) (lf 1695939) (lf 13577312605488510795824)) (node (node (lf 954862087519223940) (lf 117659019165736) (lf 954862087519223940) (lf 954862087519223940)) (lf 106114751766673) (lf 123709085556881) (lf 3252619)) (node (node (lf 981886983818403986) (lf 131954818023496) (lf 981886983818403986) (lf 981886983818403986)) (lf 95509714830349899919622172) (lf 139103053766869) (lf 3424567))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (lf 1351717) (lf 13758931077) (lf 1908905)) (node (node (lf 918828892453707908) (lf 100066161770526) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906250925) (lf 14832738501) (lf 2056403)) (node (node (lf 47832447049751) (lf 15772057652) (lf 47832447049751) (lf 47832447049751)) (lf 6863008549520194945170) (lf 1744981) (lf 3490067)) (node (node (lf 14832378013) (lf 15033262176) (lf 14832378013) (lf 14832378013)) (lf 139100905906333) (lf 6510338139) (lf 3342661))) (node (node (node (lf 10134610055) (lf 13087408144) (lf 10134610055) (lf 10134610055)) (lf 30239321546759) (lf 13893165191) (lf 68727060930605)) (node (node (lf 7674566190327676371080) (lf 12080930868) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819243183) (lf 14966989007) (lf 16846119099)) (node (node (lf 100615985488007) (lf 12885450816) (lf 100615985488007) (lf 100615985488007)) (lf 135802505322663) (lf 1108003719927611542) (lf 3490079)) (node (lf 8191210140077751713934) (lf 106115691405471) (lf 123710025097375) (lf 3359055))) (node (node (node (lf 40133852274697) (lf 105563317338136) (lf 40133852274697) (lf 40133852274697)) (lf 57727112241161) (lf 128107132035271) (lf 7449731119)) (node (node (lf 14295441555) (lf 1925155) (lf 14295441555) (lf 14295441555)) (lf 62126769446957) (lf 62128917192781) (lf 25636487262)) (node (node (lf 10805780631) (lf 14362894422) (lf 10805780631) (lf 10805780631)) (lf 16845889723) (lf 53332555816989) (lf 3162411)) (node (lf 53330676293661) (lf 1441187618913386528) (lf 141302345490641) (lf 3318163)))) (node (node (node (node (lf 1335443) (lf 3539313) (lf 1335443) (lf 1335443)) (lf 123708011454621) (lf 46734412161093) (lf 135255904026790)) (node (node (lf 7379454313395251101828) (lf 109961632350236) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1925295) (lf 1925339) (lf 132507192107185)) (node (node (lf 47830433718291) (lf 131952670539816) (lf 47830433718291) (lf 47830433718291)) (lf 132504104607913) (lf 132505178546321) (lf 3350935)) (node (node (lf 51131384602653) (lf 123159530176596) (lf 51131384602653) (lf 51131384602653)) (lf 139101174472891) (lf 139103322218709) (lf 3391803))) (node (node (node (lf 13221798021) (lf 3506559) (lf 13221798021) (lf 13221798021)) (lf 10773132750418740527108) (lf 47834058006599) (lf 16175145161)) (node (node (lf 113809185431687) (lf 109961766567966) (lf 113809185431687) (lf 113809185431687)) (lf 12684992653) (lf 14832738445) (lf 1024121)) (node (node (lf 87421443301523) (lf 105565330604086) (lf 87421443301523) (lf 87421443301523)) (lf 12685058227) (lf 14832804037) (lf 3408153)) (node (node (lf 34636831121431) (lf 138553498501216) (lf 34636831121431) (lf 34636831121431)) (lf 35738356244535) (lf 53332690001951) (lf 3375433))) (node (node (node (lf 13355901063) (lf 123154966773776) (lf 13355901063) (lf 13355901063)) (lf 96218610196615) (lf 44535120453701) (lf 16175177933)) (node (node (lf 7674638256168252833928) (lf 12886237248) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452263) (lf 16040714439) (lf 68726792364093)) (node (node (lf 6715326495144419672198) (lf 117660629778496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1107989974220161174) (lf 6376104027) (lf 3309861)) (node (lf 35736342749213) (lf 105015911309471) (lf 1008928926708908190) (lf 3359063))) (node (node (node (lf 84122371432583) (lf 116558433779736) (lf 84122371432583) (lf 84122371432583)) (lf 10920940892388331929608) (lf 8560226109437932765320) (lf 132507191861423)) (node (node (lf 12147990681) (lf 16107462768) (lf 12147990681) (lf 12147990681)) (lf 62126769446929) (lf 62128917192721) (lf 141304224686305)) (node (node (lf 1269787) (lf 1597547) (lf 1269787) (lf 1269787)) (lf 1548349) (lf 68725987057741) (lf 3326251)) (node (lf 53330676293649) (lf 141300197744817) (lf 9445746397716005126304) (lf 3473761)))) (node (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (lf 123708011454609) (lf 11953868503918561476612) (lf 1908841)) (node (node (lf 86321394720901) (lf 15771861020) (lf 86321394720901) (lf 86321394720901)) (lf 3288703013) (lf 6241787981) (lf 9445818464107210014896)) (node (node (lf 30238247673863) (lf 105565196386356) (lf 30238247673863) (lf 30238247673863)) (lf 8855301943827497320616) (lf 8855378520966094717072) (lf 3383707)) (node (node (lf 10478164998020239958028) (lf 14228062292) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 106115557138589) (lf 139103053717709) (lf 3408193))) (node (node (node (lf 4764803079) (lf 86871082516496) (lf 4764803079) (lf 4764803079)) (lf 12148088997) (lf 118211393167559) (lf 1925227)) (node (node (lf 113810124955783) (lf 10604077086) (lf 113810124955783) (lf 113810124955783)) (lf 1433647) (lf 5436465223) (lf 1024053)) (node (node (lf 100615985504407) (lf 116560447045686) (lf 100615985504407) (lf 100615985504407)) (lf 1499191) (lf 188022797295686) (lf 3522841)) (node (node (lf 105014032031887) (lf 1925240) (lf 105014032031887) (lf 105014032031887)) (lf 4362592311) (lf 6376087639) (lf 3490121))) (node (node (node (lf 22541666164743) (lf 138548129792016) (lf 22541666164743) (lf 22541666164743)) (lf 11342766215) (lf 57729259986953) (lf 16980484301)) (node (node (lf 1237139) (lf 13422362659) (lf 1237139) (lf 1237139)) (lf 8781505959783715618958) (lf 16040714383) (lf 139105067180221)) (node (node (lf 1253401) (lf 131954281152576) (lf 1253401) (lf 1253401)) (lf 4228358203) (lf 14967070931) (lf 3309863)) (node (lf 53328528793625) (lf 1581121) (lf 53332689952801) (lf 3490135))) (node (node (node (lf 110511187370119) (lf 15771828248) (lf 110511187370119) (lf 110511187370119)) (lf 1044931881915957412) (lf 647245) (lf 62129856946257)) (node (node (lf 14295670937) (lf 16912769148) (lf 14295670937) (lf 14295670937)) (lf 97318524493969) (lf 114912858284177) (lf 141304157569248)) (node (node (lf 10404369013426501148690) (lf 1597560) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 68723570860085) (lf 105180088500219139439820828) (lf 3375413)) (node (lf 106113677910173) (lf 1153027620231151792) (lf 15906709669) (lf 3228009))))) (node (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (lf 106113677910161) (lf 1597507) (lf 15839297700)) (node (node (lf 110511187370117) (lf 10940022812) (lf 110511187370117) (lf 110511187370117)) (lf 385069) (lf 1679555) (lf 62129454063665)) (node (node (lf 810733705035399300) (lf 13087604776) (lf 810733705035399300) (lf 810733705035399300)) (lf 106114751766697) (lf 132505178579145) (lf 3187075)) (node (node (lf 120407194820755) (lf 123158724870216) (lf 120407194820755) (lf 120407194820755)) (lf 33538661785629) (lf 123709890978005) (lf 3522869))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (lf 1351843) (lf 13490495621) (lf 1621361843598065704)) (node (node (lf 112711552835717) (lf 10940039198) (lf 112711552835717) (lf 112711552835717)) (lf 7315234829) (lf 14832771277) (lf 2056439)) (node (node (lf 47832446984211) (lf 117659824472116) (lf 47832446984211) (lf 47832446984211)) (lf 12550856883) (lf 14430134419) (lf 3457297)) (node (node (lf 121506572230797) (lf 131955757547606) (lf 121506572230797) (lf 121506572230797)) (lf 103915996946589) (lf 9298167940976811278492) (lf 3547567))) (node (node (node (lf 10134560903) (lf 100065222246416) (lf 10134560903) (lf 10134560903)) (lf 6641602578041397330052) (lf 13490512007) (lf 2056427)) (node (node (lf 82209907429036952849072136) (lf 11274616867) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4228243471) (lf 5302181903) (lf 25233924200)) (node (node (lf 100615985488019) (lf 131953610063926) (lf 100615985488019) (lf 100615985488019)) (lf 170427993604118) (lf 1108007568553951430) (lf 3391773)) (node (node (lf 8191210140627843104918) (lf 16912449656) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228309039) (lf 123710025195679) (lf 3260747))) (node (node (node (lf 40133852209157) (lf 92369177608216) (lf 40133852209157) (lf 40133852209157)) (lf 1384489) (lf 12101532530700077023240) (lf 1957999)) (node (node (lf 14161207443) (lf 14362632278) (lf 14161207443) (lf 14161207443)) (lf 35737416605737) (lf 62128917192783) (lf 1139548160517701820)) (node (node (lf 153933305790472) (lf 14227767363) (lf 153933305790472) (lf 153933305790472)) (lf 12685107355) (lf 1810525) (lf 3457321)) (node (lf 53328528777241) (lf 1441187619047702576) (lf 1585320401457250336) (lf 3277149)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (lf 123705863938201) (lf 1630403) (lf 15637995687)) (node (node (lf 110512261177481) (lf 105563585773596) (lf 110512261177481) (lf 110512261177481)) (lf 1925293) (lf 1794255) (lf 13577312605488242360368)) (node (node (lf 1237015) (lf 123156577386536) (lf 1237015) (lf 1237015)) (lf 132504104607917) (lf 132505178579089) (lf 3260675)) (node (node (lf 1286173) (lf 13422755912) (lf 1286173) (lf 1286173)) (lf 95509714816837451367415836) (lf 121510733455517) (lf 3473719))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (lf 29140078370853) (lf 14295801989) (lf 16175145161)) (node (node (lf 9961593105864873598982) (lf 105563719991326) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12684992677) (lf 15906480325) (lf 2056371)) (node (node (lf 47832446984199) (lf 131953475846196) (lf 47832446984199) (lf 47832446984199)) (lf 1482805) (lf 6241820741) (lf 3211543)) (node (node (lf 14832345229) (lf 15772418144) (lf 14832345229) (lf 14832345229)) (lf 7084401006900703232156) (lf 53332690034719) (lf 3227975))) (node (node (node (lf 11208351879) (lf 109960827043856) (lf 11208351879) (lf 11208351879)) (lf 10846892702916925472774) (lf 14430036103) (lf 62129722466349)) (node (node (lf 7674638247921714299016) (lf 12214255651) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040468655) (lf 16040730831) (lf 1135045110511911098)) (node (node (lf 118208171532423) (lf 13087801408) (lf 118208171532423) (lf 118208171532423)) (lf 135801968320663) (lf 1108007568553853078) (lf 3244321)) (node (lf 1318945) (lf 106115691372719) (lf 122610245099679) (lf 3178833))) (node (node (node (lf 40134926016521) (lf 10201096216) (lf 40134926016521) (lf 40134926016521)) (lf 10920688686960707141640) (lf 128106595131529) (lf 13503521126143666798638)) (node (node (lf 12147990675) (lf 1335403) (lf 12147990675) (lf 12147990675)) (lf 35737416572945) (lf 62128917192777) (lf 25636487230)) (node (node (lf 10268893321) (lf 15033172035) (lf 10268893321) (lf 10268893321)) (lf 12550824091) (lf 53332555767885) (lf 3244331)) (node (lf 35736342700049) (lf 106115691421873) (lf 1153045214564942032) (lf 3375457)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (lf 106113677861009) (lf 42336097181701) (lf 130857454583974)) (node (node (lf 24740957921293) (lf 116558702215196) (lf 24740957921293) (lf 24740957921293)) (lf 1925307) (lf 1053962173398220994) (lf 141303419363537)) (node (node (lf 17044108140551) (lf 11275272232) (lf 17044108140551) (lf 17044108140551)) (lf 132503030800529) (lf 132506252353681) (lf 3449251)) (node (node (lf 10478020867438799962124) (lf 14227955796) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 139100906021045) (lf 123709890928797) (lf 3277117))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (lf 99517413531813) (lf 47833655336967) (lf 16175145129)) (node (node (lf 96217938927759) (lf 116558836432926) (lf 96217938927759) (lf 96217938927759)) (lf 15906349229) (lf 15906480269) (lf 991317)) (node (node (lf 100615582834835) (lf 12214362166) (lf 100615582834835) (lf 100615582834835)) (lf 12148170917) (lf 120960574963908) (lf 3424537)) (node (node (lf 86441664369572614550798358) (lf 16107044971) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4362592315) (lf 6510338127) (lf 3408201))) (node (node (node (lf 13356032135) (lf 15771762704) (lf 13356032135) (lf 13356032135)) (lf 11745435815) (lf 40136939708425) (lf 16175177901)) (node (node (lf 1204243) (lf 1597475) (lf 1204243) (lf 1204243)) (lf 12819226767) (lf 13893165199) (lf 1711436585126035516)) (node (node (lf 7895918115861830975622) (lf 123158187999296) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1107986125593821334) (lf 6241869851) (lf 3162407)) (node (lf 53328528793629) (lf 105015642808479) (lf 1004422578034032798) (lf 3408215))) (node (node (node (lf 92918464454791) (lf 117657945423896) (lf 92918464454791) (lf 92918464454791)) (lf 10920940892388331913224) (lf 1044945627757707400) (lf 16040714415)) (node (node (lf 14295474329) (lf 983075) (lf 14295474329) (lf 14295474329)) (lf 91880723694654925561987088) (lf 101553901283135817486237712) (lf 141304224686273)) (node (node (lf 32437673631771) (lf 16107044931) (lf 32437673631771) (lf 32437673631771)) (lf 35738222026805) (lf 53332555702301) (lf 3178801)) (node (lf 87045020344130017658339344) (lf 141300197744801) (lf 1153045214564843680) (lf 3490145)))) (node (node (node (node (lf 4630618117) (lf 3473785) (lf 4630618117) (lf 4630618117)) (lf 8264866511433774596240) (lf 117111747322053) (lf 66528037642313)) (node (node (lf 112709673787525) (lf 131951865233436) (lf 112709673787525) (lf 112709673787525)) (lf 4094042157) (lf 5436448781) (lf 8892402629997261095088)) (node (node (lf 47830433718279) (lf 12080144436) (lf 47830433718279) (lf 47830433718279)) (lf 8855234388183685070992) (lf 14430150867) (lf 3178761)) (node (node (lf 10805813403) (lf 138552693194836) (lf 10805813403) (lf 10805813403)) (lf 139101174472885) (lf 121510330736797) (lf 3440961))) (node (node (node (lf 2617434119) (lf 9663963152) (lf 2617434119) (lf 2617434119)) (lf 11342749829) (lf 13893181639) (lf 893035)) (node (node (lf 113811198828687) (lf 15771877406) (lf 113811198828687) (lf 113811198828687)) (lf 3288719399) (lf 6376005711) (lf 696373)) (node (node (lf 118208171548823) (lf 117659958689846) (lf 118208171548823) (lf 118208171548823)) (lf 34638307581975) (lf 188022797295638) (lf 3244315)) (node (node (lf 122608365592731) (lf 16912449643) (lf 122608365592731) (lf 122608365592731)) (lf 4362592303) (lf 6376087583) (lf 3539273))) (node (node (node (lf 40133852209159) (lf 85772107743256) (lf 40133852209159) (lf 40133852209159)) (lf 12282355879) (lf 57729796874249) (lf 16980484269)) (node (node (lf 1269907) (lf 13423108168) (lf 1269907) (lf 1269907)) (lf 1450033) (lf 8781650092566125265038) (lf 141304224653501)) (node (node (lf 18143619768329) (lf 12885884992) (lf 18143619768329) (lf 18143619768329)) (lf 4094124059) (lf 16846151899) (lf 3326247)) (node (lf 53328528793617) (lf 35738356260897) (lf 1585320401457348688) (lf 3539287))) (node (node (node (lf 110512261111943) (lf 131951596797976) (lf 110512261111943) (lf 110512261111943)) (lf 8560081976655523119240) (lf 745549) (lf 62129856913489)) (node (node (lf 12147990661) (lf 98967321215016) (lf 12147990661) (lf 12147990661)) (lf 132503030849705) (lf 132506252353743) (lf 141304157569216)) (node (node (lf 87421711769747) (lf 16912449603) (lf 87421711769747) (lf 87421711769747)) (lf 35738221977645) (lf 105181121531399715726983196) (lf 3391797)) (node (lf 123705863954589) (lf 1153027620231151776) (lf 15906414757) (lf 3309933))))) (node (node (node (node (node (lf 1204357) (lf 3309935) (lf 1204357) (lf 1204357)) (lf 123705863954577) (lf 565315) (lf 129757942939812)) (node (node (lf 110512261111941) (lf 92369446043676) (lf 110512261111941) (lf 110512261111941)) (lf 10994736881380318609442) (lf 1794253) (lf 13577312605488510992464)) (node (node (lf 954848893111255172) (lf 109962437656616) (lf 954848893111255172) (lf 954848893111255172)) (lf 97318390276241) (lf 114912724066449) (lf 3195139)) (node (node (lf 120409073901723) (lf 13422649416) (lf 120409073901723) (lf 120409073901723)) (lf 68723570810925) (lf 139103322218715) (lf 3359031))) (node (node (node (lf 13221568645) (lf 3391869) (lf 13221568645) (lf 13221568645)) (lf 1368227) (lf 14295867589) (lf 1974505)) (node (node (lf 112711552966797) (lf 92369580261406) (lf 112711552966797) (lf 112711552966797)) (lf 11879686309) (lf 15906513101) (lf 2023635)) (node (node (lf 30238650327047) (lf 123157382692916) (lf 30238650327047) (lf 30238650327047)) (lf 12282388627) (lf 14698569875) (lf 3522833)) (node (node (lf 10805813389) (lf 14362280022) (lf 10805813389) (lf 10805813389)) (lf 139100905971885) (lf 1826911) (lf 3178821))) (node (node (node (lf 11208302727) (lf 105562780467216) (lf 11208302727) (lf 11208302727)) (lf 1368103) (lf 14430101703) (lf 1941613)) (node (node (lf 82209907429036952849055752) (lf 11275624488) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7449600047) (lf 100949364644900102929432590) (lf 16980599003)) (node (node (lf 118208171532435) (lf 12214796342) (lf 118208171532435) (lf 118208171532435)) (lf 1396149973036613654) (lf 999917328870719638) (lf 3440925)) (node (lf 8191210140627843104910) (lf 4228309023) (lf 123710025162959) (lf 3293515))) (node (node (node (lf 40134925950981) (lf 98966247473176) (lf 40134925950981) (lf 40134925950981)) (lf 26940786663461) (lf 12101532530700077006856) (lf 7584211023)) (node (node (lf 14161240211) (lf 15033172003) (lf 14161240211) (lf 14161240211)) (lf 62125695672361) (lf 53331750395977) (lf 1153060608667254972)) (node (node (lf 1261025489527685128) (lf 14228676692) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 16845873339) (lf 53332555817045) (lf 3506473)) (node (lf 35736342732817) (lf 1441187619047702560) (lf 1585320401323032608) (lf 3293533)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (lf 106113677893777) (lf 1728707) (lf 16040648871)) (node (node (lf 110512261243017) (lf 10469531676) (lf 110512261243017) (lf 110512261243017)) (lf 1433763) (lf 1925327) (lf 13577312604388730732592)) (node (node (lf 17044108140563) (lf 11275165736) (lf 17044108140563) (lf 17044108140563)) (lf 132503030833297) (lf 132506252353737) (lf 3293443)) (node (node (lf 33537319477275) (lf 138551887888456) (lf 33537319477275) (lf 33537319477275)) (lf 106115557187765) (lf 139103053766813) (lf 3506487))) (node (node (node (lf 1351813) (lf 3408255) (lf 1351813) (lf 1351813)) (lf 29139809902597) (lf 7822338331541218279556) (lf 16175145129)) (node (node (lf 87420906365063) (lf 10603749406) (lf 87420906365063) (lf 87420906365063)) (lf 11611185293) (lf 13758931085) (lf 1728691)) (node (node (lf 84022336846697872777953286) (lf 12080578612) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 169328817643556) (lf 186923151433796) (lf 3277079)) (node (node (lf 8117414157133615939724) (lf 131956428636256) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 9298023808194401632412) (lf 53332690001999) (lf 3293511))) (node (node (node (lf 13355835527) (lf 116557896908816) (lf 13355835527) (lf 13355835527)) (lf 10846928735012479320070) (lf 7896134315035445444742) (lf 13429788191944845393964)) (node (node (lf 7674638256168252850316) (lf 12215148598) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226791) (lf 14027448463) (lf 2072701)) (node (node (lf 118209782210711) (lf 109964048269376) (lf 118209782210711) (lf 118209782210711)) (lf 855784546461073558) (lf 9076798001593970114710) (lf 3178789)) (node (lf 18144022470681) (lf 106115691372703) (lf 122609976598687) (lf 3391829))) (node (node (node (lf 40134926082057) (lf 13087473688) (lf 40134926082057) (lf 40134926082057)) (lf 10920940892388331929636) (lf 1044949476249747652) (lf 16175194319)) (node (node (lf 14295474323) (lf 1925283) (lf 14295474323) (lf 14295474323)) (lf 62126769446953) (lf 53331750363153) (lf 25636356158)) (node (node (lf 88520954929289) (lf 15033983072) (lf 88520954929289) (lf 88520954929289)) (lf 16845856923) (lf 68725987057749) (lf 3260715)) (node (lf 53328528744465) (lf 106115691421857) (lf 1013431976714698912) (lf 3408225)))) (node (node (node (node (lf 873787397950718084) (lf 3375481) (lf 873787397950718084) (lf 873787397950718084)) (lf 123705863905425) (lf 46734143692805) (lf 135255501095078)) (node (node (lf 42333143965709) (lf 117658213859356) (lf 42333143965709) (lf 42333143965709)) (lf 1053944579064430754) (lf 1679437) (lf 141303419314353)) (node (node (lf 30238650343447) (lf 138549740404776) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607889) (lf 8855446076609906966728) (lf 3514795)) (node (node (lf 10478164982626875817996) (lf 15772319828) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 139100906021021) (lf 139103322218701) (lf 3350935))) (node (node (node (lf 1543577607) (lf 83572547584016) (lf 1543577607) (lf 1543577607)) (lf 11611218085) (lf 12027628456416746422278) (lf 15638012073)) (node (node (lf 113810124972175) (lf 117658348077086) (lf 113810124972175) (lf 113810124972175)) (lf 15906218125) (lf 8707854109071898083468) (lf 991285)) (node (node (lf 118207768879251) (lf 13087719478) (lf 118207768879251) (lf 118207768879251)) (lf 12685058213) (lf 1761367) (lf 3473689)) (node (node (lf 88521357615255) (lf 16108052592) (lf 88521357615255) (lf 88521357615255)) (lf 35738356211759) (lf 53332689936415) (lf 3424585))) (node (node (node (lf 7305658333200028598407) (lf 131951059927056) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 100616656707719) (lf 57729796874311) (lf 139104396091597)) (node (node (lf 1812127763) (lf 1335363) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 16040845519) (lf 141304224768237)) (node (node (lf 7896026202252887867526) (lf 12885778496) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1107989974220062870) (lf 1558297154291458074) (lf 3211559)) (node (lf 18144022437905) (lf 864796144299327662) (lf 1843297) (lf 3424599))) (node (node (node (lf 110510650499207) (lf 123155503644696) (lf 110510650499207) (lf 110510650499207)) (lf 128104984289447) (lf 1044949476249747592) (lf 1080995317913600174)) (node (node (lf 12147957893) (lf 1335416) (lf 12147957893) (lf 12147957893)) (lf 91882494582086001678942224) (lf 123709085573321) (lf 141304224555201)) (node (node (lf 50029859676187) (lf 16107724912) (lf 50029859676187) (lf 50029859676187)) (lf 35738222026781) (lf 68725987057693) (lf 3211569)) (node (lf 87046200935750735069642768) (lf 106115557105825) (lf 1153045214430625952) (lf 3514795)))) (node (node (node (node (lf 4630814725) (lf 3506553) (lf 4630814725) (lf 4630814725)) (lf 1335331) (lf 13758963909) (lf 66528037642281)) (node (node (lf 95118293082253) (lf 10469965852) (lf 95118293082253) (lf 95118293082253)) (lf 7315267629) (lf 6241755205) (lf 9445818464107209818288)) (node (node (lf 47832447000599) (lf 13087703092) (lf 47832447000599) (lf 47832447000599)) (lf 12282405043) (lf 14698586323) (lf 3293453)) (node (node (lf 103914654638235) (lf 123159664394326) (lf 103914654638235) (lf 103914654638235)) (lf 106115557073053) (lf 139103053717661) (lf 3473729))) (node (node (node (lf 4764917767) (lf 10939924496) (lf 4764917767) (lf 4764917767)) (lf 12148121765) (lf 113812943986823) (lf 909419)) (node (node (lf 927837190414786694) (lf 131951999451166) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228259887) (lf 7449747535) (lf 2023639)) (node (node (lf 100615582834823) (lf 123157516910646) (lf 100615582834823) (lf 100615582834823)) (lf 1396149973036613654) (lf 188022327394326) (lf 3277083)) (node (node (lf 122606218043535) (lf 16913358972) (lf 122606218043535) (lf 122606218043535)) (lf 4362592287) (lf 6376054863) (lf 3162443))) (node (node (node (lf 40134925950983) (lf 86871619387416) (lf 40134925950983) (lf 40134925950983)) (lf 11745419399) (lf 12101532530700077023300) (lf 15906480301)) (node (node (lf 1466515) (lf 14227767331) (lf 1466515) (lf 1466515)) (lf 35737416622121) (lf 1712209) (lf 1153060609606910172)) (node (node (lf 1261025489527685128) (lf 138551351017536) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1414164371881811994) (lf 14967070875) (lf 3375401)) (node (lf 53330676293663) (lf 35738356162593) (lf 12986944728738600452128) (lf 3391835))) (node (node (node (lf 92918464454789) (lf 10201530392) (lf 92918464454789) (lf 92918464454789)) (lf 1044928033423917192) (lf 745551) (lf 62129856913457)) (node (node (lf 14295474309) (lf 100066832859176) (lf 14295474309) (lf 14295474309)) (lf 106114751783057) (lf 123709085573265) (lf 141304157438144)) (node (node (lf 102815008792731) (lf 16913031292) (lf 102815008792731) (lf 102815008792731)) (lf 35738221977629) (lf 105181121531399715726917660) (lf 3424565)) (node (lf 88521357598865) (lf 9445602264933595480224) (lf 15839592644) (lf 3342701))))) (node (node (node (node (node (lf 1335429) (lf 3342703) (lf 1335429) (lf 1335429)) (lf 123708011454623) (lf 581699) (lf 16040927431)) (node (node (lf 92919001391241) (lf 98966515908636) (lf 92919001391241) (lf 92919001391241)) (lf 1433773) (lf 1925325) (lf 13577312605488510992432)) (node (node (lf 954862087250788484) (lf 116559507521576) (lf 954862087250788484) (lf 954862087250788484)) (lf 132503030833321) (lf 132506252353741) (lf 3227907)) (node (node (lf 837756402579759250) (lf 15772221512) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570810909) (lf 123709890977949) (lf 3408183))) (node (node (node (lf 1155205) (lf 3416479) (lf 1155205) (lf 1155205)) (lf 1466531) (lf 117111747289221) (lf 1908937)) (node (node (lf 774704907479523460) (lf 98966650126366) (lf 774704907479523460) (lf 774704907479523460)) (lf 11879686285) (lf 14027432077) (lf 2023603)) (node (node (lf 47830836371463) (lf 12080472116) (lf 47830836371463) (lf 47830836371463)) (lf 12550824083) (lf 8043744303020015894674) (lf 3391763)) (node (node (lf 12684894365) (lf 138552827412566) (lf 12684894365) (lf 12684894365)) (lf 139100905971869) (lf 53332690034775) (lf 3227973))) (node (node (node (lf 13355786375) (lf 9664225296) (lf 13355786375) (lf 13355786375)) (lf 30239724216359) (lf 118211393151111) (lf 68727060930637)) (node (node (lf 6493974569610265067656) (lf 12080021539) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702695) (lf 14027448519) (lf 16980598971)) (node (node (lf 118209782145171) (lf 138550679928886) (lf 118209782145171) (lf 118209782145171)) (lf 105015642742935) (lf 1108007568553951382) (lf 3522845)) (node (lf 8191210140627843072142) (lf 106115691405495) (lf 123710025162911) (lf 3342667))) (node (node (node (lf 22541666230281) (lf 100065759117336) (lf 22541666230281) (lf 22541666230281)) (lf 57727649128487) (lf 114912455614661) (lf 7584210991)) (node (node (lf 12147957907) (lf 15033720928) (lf 12147957907) (lf 12147957907)) (lf 35737416605713) (lf 62127843418185) (lf 7449862207)) (node (node (lf 153933775577096) (lf 14362001475) (lf 153933775577096) (lf 153933775577096)) (lf 12819325083) (lf 68725987057755) (lf 3522857)) (node (lf 53328528777233) (lf 1441187619047604256) (lf 123710025212065) (lf 3342685)))) (node (node (node (node (lf 1597575) (lf 3506545) (lf 1597575) (lf 1597575)) (lf 123705863938193) (lf 1613893) (lf 135255904026822)) (node (node (lf 6198790635083801870468) (lf 13087506460) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1532079) (lf 1794243) (lf 141303419363565)) (node (node (lf 30238247673875) (lf 15771959336) (lf 30238247673875) (lf 30238247673875)) (lf 106114751733905) (lf 123709085524113) (lf 3326211)) (node (node (lf 51129505521691) (lf 117661971955796) (lf 51129505521691) (lf 51129505521691)) (lf 106115557187741) (lf 123709890928845) (lf 3522871))) (node (node (node (lf 1613957) (lf 3441023) (lf 1613957) (lf 1613957)) (lf 10773096719422698307588) (lf 1630279) (lf 15638012073)) (node (node (lf 96216999387271) (lf 13087522846) (lf 96216999387271) (lf 96216999387271)) (lf 15906218149) (lf 15906611405) (lf 137455463973042)) (node (node (lf 84023517546408279781031942) (lf 138550545711156) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103915996995749) (lf 14295916741) (lf 3375385)) (node (node (lf 1302559) (lf 15033368672) (lf 1302559) (lf 1302559)) (lf 1564735) (lf 6510338135) (lf 3342663))) (node (node (node (lf 11208417415) (lf 117657408552976) (lf 11208417415) (lf 11208417415)) (lf 100617059377319) (lf 1646665) (lf 16980517101)) (node (node (lf 7674638256168252850312) (lf 12885426211) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11745419407) (lf 14966972615) (lf 8389500989)) (node (node (lf 118209782145159) (lf 116561118134336) (lf 118209782145159) (lf 118209782145159)) (lf 1107989974220161190) (lf 1794139) (lf 3227941)) (node (lf 18144022470673) (lf 106115691307167) (lf 1008928926708973774) (lf 3424597))) (node (node (node (lf 79791760605864921497911300) (lf 109961363914776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10920940888539839889416) (lf 936859236700815496) (lf 16175194287)) (node (node (lf 14295670931) (lf 16107044899) (lf 14295670931) (lf 14295670931)) (lf 62125695639569) (lf 62127843385361) (lf 210014103650366)) (node (node (lf 87971199107208) (lf 1925187) (lf 87971199107208) (lf 87971199107208)) (lf 9224227824150620029082) (lf 53332555767837) (lf 3309867)) (node (lf 53330676293657) (lf 141300197744829) (lf 1153045214564941984) (lf 3440993)))) (node (node (node (node (lf 1089541) (lf 3424633) (lf 1089541) (lf 1089541)) (lf 123708011454617) (lf 11953832472922519257092) (lf 135255903748262)) (node (node (lf 9887797121270329483268) (lf 123155772080156) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1417261) (lf 5436448837) (lf 9445818464107210014928)) (node (node (lf 47830836387863) (lf 100067638165556) (lf 47830836387863) (lf 47830836387863)) (lf 7084346957107568115856) (lf 8265082710607389065360) (lf 3547567)) (node (node (lf 10478164998020239958042) (lf 131955623329876) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 106115557138605) (lf 139103322218653) (lf 3375425))) (node (node (node (lf 2617319431) (lf 85771570872336) (lf 2617319431) (lf 2617319431)) (lf 99517145063557) (lf 12027664488512300269574) (lf 132506789159081)) (node (node (lf 96217938911367) (lf 123155906297886) (lf 96217938911367) (lf 96217938911367)) (lf 8707709976289488437388) (lf 1695823) (lf 1024085)) (node (node (lf 87421443301511) (lf 109963377180726) (lf 87421443301511) (lf 87421443301511)) (lf 103366241173668) (lf 52232641372183) (lf 3490073)) (node (node (lf 122606352326807) (lf 983147) (lf 122606352326807) (lf 122606352326807)) (lf 35738356211743) (lf 6510338079) (lf 3457353))) (node (node (node (lf 1122313) (lf 9664659472) (lf 1122313) (lf 1122313)) (lf 12282306727) (lf 44535120453641) (lf 139104396091565)) (node (node (lf 150634838016019) (lf 1597603) (lf 150634838016019) (lf 150634838016019)) (lf 16040452239) (lf 14966972559) (lf 139105067180253)) (node (node (lf 7896026205551422750854) (lf 15772155968) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9076653868811560468630) (lf 14967087323) (lf 3227943)) (node (lf 35736342749209) (lf 864796144299262110) (lf 53332690051153) (lf 3473751))) (node (node (node (lf 92919001325703) (lf 10201423896) (lf 92919001325703) (lf 92919001325703)) (lf 792726454291169416) (lf 1044949476249731208) (lf 1974385)) (node (node (lf 14295441541) (lf 16912449571) (lf 14295441541) (lf 14295441541)) (lf 106114751783081) (lf 132505178595529) (lf 141303419248833)) (node (node (lf 10404369013426501156891) (lf 983107) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 33539064504349) (lf 68725718556701) (lf 3244337)) (node (lf 88521357631633) (lf 869299194305052832) (lf 15906709701) (lf 3539297)))) (node (node (node (node (lf 9463472261) (lf 3539321) (lf 9463472261) (lf 9463472261)) (lf 303139) (lf 14295834821) (lf 62129453998121)) (node (node (lf 112710479126669) (lf 138548935098396) (lf 112710479126669) (lf 112710479126669)) (lf 4094009381) (lf 7315628109) (lf 9445818464106941382832)) (node (node (lf 30238650327059) (lf 109963242962996) (lf 30238650327059) (lf 30238650327059)) (lf 12550840499) (lf 14295916691) (lf 3211535)) (node (node (lf 10537361549) (lf 14362173526) (lf 10537361549) (lf 10537361549)) (lf 139101174472877) (lf 139103053652125) (lf 3506497))) (node (node (node (lf 4765048839) (lf 92368640737296) (lf 4765048839) (lf 4765048839)) (lf 11611185285) (lf 14430052551) (lf 1941739)) (node (node (lf 927837191354310790) (lf 10604183582) (lf 927837191354310790) (lf 927837191354310790)) (lf 7449485359) (lf 6375989319) (lf 2023607)) (node (node (lf 118207768879239) (lf 12214689846) (lf 118207768879239) (lf 118207768879239)) (lf 170428463505446) (lf 1540282755446259734) (lf 3293467)) (node (node (lf 7010483411371519295630) (lf 16107110512) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 4228341815) (lf 6376054815) (lf 3195211))) (node (node (node (lf 13745036271621) (lf 10200834072) (lf 13745036271621) (lf 13745036271621)) (lf 12282290311) (lf 12101424440460528091144) (lf 139104127393965)) (node (node (lf 1728659) (lf 14228414548) (lf 1728659) (lf 1728659)) (lf 62125695688745) (lf 53331750412361) (lf 1153060609606910140)) (node (node (lf 1261025489527685128) (lf 13422362691) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12819341499) (lf 14698569883) (lf 3408169)) (node (lf 18143888220177) (lf 35738221944865) (lf 1585320401457348640) (lf 3440987))) (node (node (node (lf 110510650499205) (lf 138548666662936) (lf 110510650499205) (lf 110510650499205)) (lf 1044931881915957384) (lf 12175328519692063703106) (lf 62129856716849)) (node (node (lf 14295670941) (lf 105564391079976) (lf 14295670941) (lf 14295670941)) (lf 132504104607919) (lf 132505178595473) (lf 141303352131776)) (node (node (lf 120407194837147) (lf 116561655005256) (lf 120407194837147) (lf 120407194837147)) (lf 35738221912093) (lf 105181121517887267174711324) (lf 3473717)) (node (lf 106113677910169) (lf 1153027620231053472) (lf 15839592612) (lf 3211631))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27160e883b707c9 0xdf4371859d1139 0x1a9c1aa49c786e2 0x20643f7434d869a) (w 0x27262ef83558e66 0x1bb24e5c31d06a1 0x1f4429f49cd878a 0x273e0b2872f0e32)) (q (w 0x1e124e8c82b0fa1 0x275639789d39056 0x27660b089d78682 0xcfa4edc5b71399) (w 0xa144eec3c3048e 0x1c243a6876b045e 0x438087070e06 0x277e35386108e9b))) (q (q (w 0x1b724f0c11d02c1 0x279636289e38c9e 0x66e0cd80db030d 0x14ec4f3c9d10e5d) (w 0x1c4c41786ec93d3 0x170c24949eb8faa 0x4a41a049ed8b92 0x27c6415882893df)) (q (w 0x27ce09881370029 0x16fc4fac9eb0a75 0x1a942a549f78252 0x171421c85458a8a) (w 0xc9419181888a97 0x1c6441486ee93f3 0x24ac327892e93f7 0x265c327899a93fb)))) (q (q (q (w 0x280635186dc93ff 0x26c44ae82071181 0x2816100816e9407 0x281e1e483cf0529) (w 0x9f2504c1ff02dd 0x209c3a14a0b8472 0x2052506c7ed0e87 0x256a507c8291056)) (q (w 0x28464d788bf040e 0x22da509c8270f31 0x1faa50ac21703fe 0x28664148a179056) (w 0x20a43764a1b8bc6 0x287e3cb8a1d8e32 0x178a3bec8190ef9 0x209c3e64a218fd6))) (q (q (w 0x289620f84729447 0x107c513c64f0bf9 0x28ae31a85fc9453 0x177450bca170fa1) (w 0x285e50b85388bbb 0x18524fdc9fb0fd5 0x1fd43f94a2d887e 0x178c518c79f145f)) (q (w 0x28d6509877a9467 0x152251bc6c106a1 0x1c544184a39887e 0x28f650d86ec9477) (w 0xfa251fc41b0a65 0x11042a24a419466 0x29161dc86ec9487 0xf9a523c82b0f2d))))) (q (q (q (q (w 0x292641487190f2e 0x1e5a096c72b0259 0x3e4449472b93a6 0xc0c14a4a4b910e) (w 0x293e1dc83e6949b 0xf9a528c50d0be9 0x28342f24a53875e 0x3e447d4a0d832a)) (q (w 0x3e448f4a55920e 0x20ac4044a5792fe 0x296e32786e494b3 0xcda52eca170bc5) (w 0x3e44cb4a5f8472 0x1fa43e24a619256 0x298e142847f0ede 0x14e2532c25506a5))) (q (q (w 0xe6c37044c38986 0x1c4c3e7852c94cf 0x6562b781950e8a 0x1dc614287110ee1) (w 0xd323e7c42f0a71 0x29ae1e68a6984aa 0xa52536c3a70dc1 0x16bc2f14a6f8d8e)) (q (w 0x1c543f985e294e3 0x3c4079892094e7 0x1e6c5274a4b9496 0xa52389c8170e26) (w 0x209c3bd4a75854a 0x1fcc51d8a4494ef 0x23d44bc80148fe7 0x167c32a86e492f3)))) (q (q (q (w 0x29ee220854894f3 0xd3253ec3250029 0x29243774a7f849e 0x292652486ec9503) (w 0x2a0e49282171231 0x2a164c88217129d 0x2a1e111822504f9 0x1e6c40bc819102d)) (q (w 0x2a2e32786969513 0x2a3635286ad06a5 0x17aa547c6c50ac1 0x193c34c4a918b2a) (w 0x1dbe3b782849527 0x29b2414ca591051 0x29f41a94a598b2e 0x29f612b86bf0886))) (q (q (w 0x133c2ab84a90925 0x1a8254ac5f30bea 0x14ea54bc657060e 0x1fac54cc7190fa2) (w 0x5254ec5e31537 0x4d4457c8a3115e 0x22d254fc13b027e 0x2a7c471896913e6)) (q (w 0x2a7e360835293e7 0x2a861128227119a 0x1002551c5af1539 0x2602552c2090742) (w 0xf92553c4450876 0x79c2f04aa98772 0xcf6395833c8bc3 0x1e14555c3b9067d)))))) (q (q (q (q (q (w 0x284c4124aad8e32 0x1d8440c879a904b 0x2abe2ae85ce8ec3 0x2ac60e381bf099e) (w 0x1aba559c41f0c01 0x16bc29c4ab58d92 0x2ae60ee885c956f 0x1e3438a87d90a71)) (q (w 0x1c561dc85af067e 0x20bc3eac8190fa9 0x7741de83e69577 0x1ed640c87b4957b) (w 0x2b062318abf8fde 0x20bc3c4c8190f11 0x20d2561c6ed067e 0xabc3304ac580d6))) (q (q (w 0xa52563c5fd0c02 0x1f02564c393074a 0x16342b04acb9026 0x19642fe4acd82fe) (w 0xe541d48294959f 0x2b4650c86ec872b 0x28f61de85b71479 0x71c0e0836707a9)) (q (w 0x1c3e388870e95a7 0x1f62388c3230d5d 0x2b5e3c68ad58fea 0xd4456cc3af0dd9) (w 0x2b76191829495b7 0xf9256fc6c50d5d 0x285c2ef4ae19462 0x2b8e27585e4942f)))) (q (q (q (w 0x1ee256bcad70685 0x1c5c39c47b98fea 0x592572c1670e73 0x13c42f14ae78216) (w 0x2bae26e85e495d3 0x1c1e38487070001 0x1c2616682c707f1 0x2bb616682c707f9)) (q (w 0x70a4e4c9c902cd 0x19c0b24aef82fa 0x2bce2908ab495e3 0xf9a57ac771100d) (w 0x137434d4af785b6 0x96c56e835095f3 0xc7419b4add844a 0x1d9e38b876695f7))) (q (q (w 0xa523c7c7170f1d 0xebc3754afd84a6 0x13ac30f846295ff 0x1e0a581c06d1603) (w 0x8f457d47178e2e 0x2c16275845c8f07 0x11fa3b5c76b0509 0xe3414a47c18f82)) (q (w 0x202e406880a960f 0x17943468b098fe2 0x1dec41387309617 0x4541e289d88ef7) (w 0x1ede40687b6961b 0x27415b4b0f8e6a 0x2c3e58781669623 0xf9a586c1d91619))))) (q (q (q (q (w 0x1a441f4b138f36 0x2c3c5804b1580da 0xd542f24b0f80da 0x17fa58cc167162f) (w 0x78c4454b1b8cb6 0x27540b24b1d83de 0x1cc258fc34513ab 0x1c040004b219446)) (q (w 0xf341fb47018e06 0x2c8e56b853c8e07 0x1cd43b1c80d0ec5 0x2c9e2178ab6964b) (w 0x2ca64f089e70a79 0x28ec3744b2b823a 0x15bc2ef47d98fb2 0x2cb6085853e9477))) (q (q (w 0xfda597c11902c9 0x4741a14b318406 0x2cd60bf84929667 0x1e6c399c8190e65) (w 0xf9c59bc1611033 0x2cee191836e9673 0x1f3259ec5af142d 0x45c45447cd9426)) (q (w 0x19ac1d98af49427 0x2bd637486ed058a 0xfa259fc06302cd 0x291c3e84b418f2e) (w 0x10ac30047d187d2 0x2d0e40c8164948f 0x177a5a2c06d02c9 0xd941d64b478b5e)))) (q (q (q (w 0x1e141a143658566 0x16942a343ad8e32 0x2d2604e80cc8e33 0x1bb25a5c30d0199) (w 0x24225a6c3bd0b6e 0xc943574b4f8b5e 0x2b943fb4b518a3e 0x2d1e3f58b4696a7)) (q (w 0x17925aac2ed1135 0x129c28a4b579462 0x1d725acc0cf018e 0x27da3c2c7851056) (w 0x7f40b749f7878a 0x2d7606d81c096b7 0x1aba5afc51b0a8d 0x14f21b5c36d06d6))) (q (q (w 0xbac1f4436d8216 0x2c1e1cb8b0696c3 0xb7c37488290d0d 0x19c4284b638cce) (w 0xcf619e83e696cb 0x71c0e184d31669 0x17b24f6c40b13da 0x12ac2ff4b358b8e)) (q (w 0x2cdc1f44b678c02 0xe040f083e8966f 0x16fc1de86ec96d3 0x1a7c252869896d7) (w 0x9c4592816696db 0x9c25b7c06d0c3e 0x2dce30f8b7180da 0x2dd6008800d02a5))))))) (q (q (q (q (q (q (w 0xffc1fd82fd160d 0x1aac152833696ef 0x57a5bcc2a90dbe 0x2cc067415f93ce) (w 0x5cc0ba8a6296f7 0x20a6414868a82eb 0x2df6002800302a5 0x150a5bfc5c50a85)) (q (w 0x15225c0c5210b82 0x1b040a38b838a46 0x2e1e0a38978970b 0x212a5c4c5bf1421) (w 0x2c1a5c5c06d00ce 0xa525c6c39b137a 0x180a1c7c38f073a 0x13bc4204b8f881e))) (q (q (w 0x14402983529723 0x36401689789727 0x134433a4b9595f6 0x2e66404868a972f) (w 0x27325cdc04502dd 0xf2c1c74b9d8b7e 0x6225cfc3ff0802 0x17d25d0c1bf0b86)) (q (w 0x281a5d1c5950a02 0x2e961fd84010616 0x2a825d3c5c70be5 0x17142f94aa18282) (w 0x10bc30b4ba989f6 0x2eb6010816e9757 0x281c5d7c2c707fd 0x281a5d8c397160e)))) (q (q (q (w 0x2ece1fd84010612 0xbf45dac0b305b1 0xe5c5838bb1140e 0xc2c14a4bb19766) (w 0xfec20083c70796 0x2ee612d834e976f 0x2eee29d89d11029 0x1b842c885970209)) (q (w 0x2ef6001800b0dea 0xdba5dfc3c70529 0x2aec29d4bc182fa 0x2f0e359899a9577) (w 0x193c36f4bc58d62 0x29d61648a74978f 0x18525cecabb1739 0x943004bc9808e))) (q (q (w 0x2f3627784649797 0xffa5e7c6bd0c2d 0x12942fa4bd18596 0x2f5625980a897a7) (w 0x5d2387c70f0001 0x73c0cb81990126 0x2f6635b899897af 0x2f6e31286bd0c29)) (q (w 0x11925eec2a90c05 0x97c1a94bdf80d6 0x2f8e4fb88be97c3 0x33a5f2c0b3038d) (w 0xb441a74be7815a 0x272c166835297d3 0x1b1c14a8beb863a 0x1afc5dc4bed8d46))))) (q (q (q (q (w 0x2fc635f89ca97df 0x55a5f9c44308e9 0x1e820abc0050006 0xb3c0e347a18f46) (w 0xd325fac3d3069a 0x2aec5b54bf7858e 0x4e445f8abb8b7e 0xabc3724bf98216)) (q (w 0x11402580c697f7 0x81c50383fe97fb 0x2a8619c8aa097ff 0x30061cf83910529) (w 0x300e1e58bf707fd 0xf9a602c3cd0699 0xe044484c079512 0x2b2c3d34c09931a))) (q (q (w 0x262220bc41708fe 0x1002565c6210c3a 0xca2605c3970616 0x190c3654329844e) (w 0x1136205844c8d97 0x10b2293c40d0a4d 0x894130442d8812 0x19d6320867484c3)) (q (w 0x90a330c63f0cc1 0x1b641b242438446 0x29d61118a7486cb 0x19325cbc641172d) (w 0x884126464d8c76 0x92e110824a849b 0x10da20cc4050831 0x101c21a4437880e)))) (q (q (q (w 0x19ae31e866a886b 0x8c2117c21f045d 0x5245354231843e 0x2de61d28b7894d7) (w 0x2b7254ac4091529 0x7ec4f64add8d7e 0x2ece1018bb293db 0x130a53ec40b14f9)) (q (w 0x80c5d844c38b7a 0x1d3610f874c9763 0x2386c70d0001 0x1c2c00047058e0a) (w 0x1c2e39380d68003 0xa1206bc72901ad 0x1db414247278ed2 0xd763c8835c850b))) (q (q (w 0x11fa394c7bd08fd 0x1f0c23f47698f7e 0x1e463e2847e8edb 0x131223fc7c708fd) (w 0x1f742aa44c58f92 0x15563ef85548f7b 0x1c2a262c82b0989 0x209c1ae470b904e)) (q (w 0x1ef641387bc86bb 0x1cda391c80d0e45 0x1fd43a447378fea 0x35e3fa80d68e93) (w 0x1c923a3c7a30e8d 0x20843a947258f46 0x1c9e41087268ea7 0x1c12394c8210e51)))))) (q (q (q (q (q (w 0x208c3b447059046 0x1d3e409874e8ed3 0x1e9a3abc8130ead 0x204c3d547a39026) (w 0x1eae40987f88f4f 0xa12000c8030001 0x200c3b642859006 0x1c763f4871c8edb)) (q (w 0x1eb239fc7e90e7d 0x1fa43f247ad8fd2 0x1c363f4870c8f7f 0x1c823c8c7e90f21) (w 0x1e543ad47218f2a 0x122624480148eb7 0x52206c40d0029 0x234c00a44098812))) (q (q (w 0x1f0e4b880148f2b 0x52201c4030029 0x120c00a440b8816 0x123e24780148907) (w 0x523e2c9030029 0x259400a47c792c2 0x1f764a580148f93 0x523efc97d0029)) (q (w 0x25a400a47e592ea 0x1fd649a80148fd3 0x523fcc86d0029 0x247400a480392da) (w 0x204e4248014901b 0x124a00ac88f0029 0x235c24940138026 0x2600484929043)))) (q (q (q (w 0x2082007c00f0925 0x8743ca449391da 0x1f0e47587c28f2b 0x1f12201c8d50805) (w 0x236c3e347c5918a 0x1f2646f87c88f8f 0x1f7a3eec8d10fb9 0x23c43f247df91f2)) (q (w 0x1fa647187e88fcb 0x1fe23fac8cd0fe9 0x239c40147f990c2 0x2036464880c9007) (w 0x52409c83d1025 0x2b741a640159106 0x208e0ee8a3c9043 0xedc4f7872b07c1))) (q (q (w 0x18c420f847687c3 0x4c4bc48278a1a 0x20ae4dc8009001e 0x20f609e81330811) (w 0x212609e813312f1 0x1852436c3b713dd 0x234e12b888f8d7e 0x20cc46bc78f0681)) (q (w 0x1b1c18383aa9207 0x193c37286dd0d42 0x2a241f2491d8c66 0x3a407b87c4926b) (w 0x143431b84749297 0x259627d85ea92c3 0x20321f0c37d07c1 0x18424b4c13d0266))))) (q (q (q (q (w 0xc245df496d84ae 0x25c620083fb05fa 0xbf44bac3cb07fd 0xd4a4bec9711802) (w 0x28f6360814f17fa 0x2b7630b86630dd5 0x2aa5dfc1ef15c5 0xb4c06347218e42)) (q (w 0xb419b4bfd8592 0x303e2758464981b 0x59c590cb210a59 0x29ba609c56f1823) (w 0x29be37286e10552 0xa5260ac6630d0d 0x1c1a60bc30905fa 0x16a43764c19821e))) (q (q (w 0x138c274847e9837 0x307e07587c8983b 0x1522610c6ab0dc5 0x16ac2ef4c238d52) (w 0x309619d82708b57 0xbb41f44c2782ca 0x18ec31e86869853 0x88410f826c9857)) (q (w 0x172c2908acc985b 0x305c42b4acd8d8a 0x309a617c8f51372 0x1cb2613c7670e72) (w 0x1932000c12f0002 0x177a097c7910ff6 0x16a460d872d9432 0x43c1a047fb8aca)))) (q (q (q (w 0x5341e683509863 0x22fc619c6c1063a 0x1d8c40d4c35928a 0x30e62d485de986f) (w 0x9341364c3b8aca 0x16ae2b285aa987b 0x1b8261fc10d02c1 0x2d40664c418d8e)) (q (w 0xe2c14287929887 0x30e62b48c388717 0x592622c4ad0151 0x7dc4454c47822a) (w 0x16dc3774c49908a 0x4042014c4b878a 0xee44a44c4d81de 0x314621e846e989f))) (q (q (w 0x20aa51fc599147d 0x1f72629c5cd0b96 0x3156004800f0026 0xd0a62bc6650dd1) (w 0x1fc0684c598492 0x1d45f340998132 0x316e04e80c697cf 0x13a42f24c5d815a)) (q (w 0xf061e086ec98bf 0x44e02c811302c9 0xd0260cc1191831 0x290a630c115078a) (w 0x52c53d4a438296 0x318e2e6854494f7 0x2f9e04c8be712f1 0x31960a2814b12f1)))))))) (q (q (q (q (q (q (q (w 0x1baa5c3c14f170d 0x1bba633c2bd057e 0x1f2a15ec2bd057e 0x25cc279c4f30e52) (w 0x10fc2a147cb9366 0xf4c5da4c698d7a 0x31ae276894c976b 0x89432082d11591)) (q (w 0x53c0a387de98db 0x31c6030816698df 0x9ba639c739103d 0x137c3e04c7580da) (w 0x31e61cd8afa98ef 0x251c49886f31285 0x25cc379894898f7 0x10dc2314c7d92f6))) (q (q (w 0x320631e86e898ff 0x1b0a641c3b30dd9 0x10fc3074c7398e6 0x321e0368462990b) (w 0x16cc2f184bd0dd1 0x322e01884089913 0x1192646c06d02cd 0x1645974c8f89da)) (q (w 0x324640e86c2965f 0x324e3b1881b0d85 0x1f7a64ac6c11395 0x31cc0b04c978202) (w 0x59c59282729933 0x32763dc881c9937 0x2e361cd88f91719 0x322a64fc25f06ad)))) (q (q (q (w 0x2a243614c8b8446 0xd5a651c3e91943 0x16942a24ca5829a 0x255c62a4ca78216) (w 0x32a62d986ec98ab 0x32ae459859d1101 0x13fc336844509b5 0x216226dc5cd016a)) (q (w 0xd5a656c8370b3a 0x4c2054caf848a 0x32ce403866a9963 0x32d616e82e30edd) (w 0x19bc65bc25b0c21 0x2400787e89973 0xfe265dc9a10026 0x2afc2324cbd8796))) (q (q (w 0x2f9a65fc5e3157f 0x1d841384be783ee 0xe0444e4cc187ce 0x1b045c385469987) (w 0x11040a78548998b 0x1e841f24cc78d82 0x2b0656085e49993 0x178a665c24504dd)) (q (w 0x20cc3764ccd96a6 0x33466418a62999f 0x334e399879b07c9 0x59a66ac9f11489) (w 0x16344154cd79032 0x1b1c3714cd98b3e 0x3194629854499b7 0x1e5c4e9834099bb))))) (q (q (q (q (w 0x1192670c3e719bf 0x185a671c7350f6e 0x8a46654ce5888a 0x1b142c486e09997) (w 0x33a624a882a99cf 0xff2675c6c51055 0x31a2676c3150406 0x198c3744c698a36)) (q (w 0x33c6217854499df 0x11d2679c66d1055 0x20aa67ac62b087e 0x20aa67bc4f70a06) (w 0x1b1c36f4cf994f2 0x1cb639686ec99f7 0x1c1a67eccd707cd 0x44e0898c3f18e2))) (q (q (w 0xd0261fc00f1915 0x34064e98cff8772 0x16a43c84d038e5e 0x16a43e04d058b66) (w 0x1e3c19f4d078b66 0x2ab6556875c9a13 0x592518ca310bbd 0xd4a592c271164a)) (q (w 0x1e6c122873315ce 0xf9a573c3e71982 0x178c3fb87a1184e 0x131c28a4c2785da) (w 0x2ddc16a8b069983 0x2dde1018bb31762 0xc2e18582ff0529 0x2ec61138223066d)))) (q (q (q (w 0x42c685c42f0a99 0x343e22585489a1b 0x5255fcabf0bb5 0x2202688c0ff0202) (w 0x344e07f8d110296 0x34564f88ad907ed 0x32c621c84411961 0x26d4009800f0fc9)) (q (w 0x34663c78c609a2f 0x150a68dc0ef0815 0x11d268ec4390b9a 0x3bc6884d1f80ea) (w 0x89c56f84929a23 0xb441304d218816 0x2c4a691c6150c1e 0x942364b138e66))) (q (q (w 0xee4670402588ea 0x3496021846e99c3 0x1ba2693c5230819 0x34a62ef8a199432) (w 0xc04695c0b30199 0x2ee61e98bb89a5b 0x22d2697c0ad018d 0x1e141374d31822a)) (q (w 0x34d626586749a67 0xd02647c069191d 0x9ea69bc115076e 0x10bc22e4d3980ae) (w 0x33c00f80cc9a77 0xb9e17383e89a7b 0xd3a2dac5b50bc5 0xda43654d3f849e)))))) (q (q (q (q (q (w 0x350e07185269a83 0x178a6a2ca2f1039 0x35260f68d4789da 0x2a26a5c12b0495) (w 0x7e06680cf003e 0xd3251dc1e91475 0x3426a6c2450216 0x13d42f94d4f8152)) (q (w 0x2f26a9c5c91aa3 0x170c0e181c105a6 0x12405f40bd8916 0x6ac05440bf89ae) (w 0x33c15380270962 0x2c04840278192 0x25d2048c16f0212 0x2edc1c88c010616))) (q (q (w 0x12c635f8be08357 0x177a5dbc0451791 0x35142f14bc99536 0x6ae37981aa97c3) (w 0x35560a08a8d0a91 0x10326abc4f10d19 0x4dc0b74d5980f2 0x357603881fd1ab7)) (q (w 0x357e3458b090bc9 0x3586038813f02dd 0x358e20784dd08e1 0x23ea6b2c65b0dc5) (w 0x8f42ff4d678d6a 0x186c4884d698ca6 0x2fa616a8be89ad7 0x35b60a181490f89)))) (q (q (q (w 0x1f126b7c51b0a91 0x1f126b8c10101de 0xd441a780d9009e 0x35d62b1872c9ae7) (w 0x1c3a6bbc11d0a75 0x11fc29d81110236 0x10c426184c49af3 0x14ca261c9d10cca)) (q (w 0x305c1fb44c58a36 0x107c2994d7b8406 0x35fe0348bcc9afb 0x360657d83c714e9) (w 0x1b923d8c7b108c5 0x12c0e34d838b22 0x8644be4d85869a 0x361e1d1878292fb))) (q (q (w 0xd4a6c4c14f1add 0x34942a54d8b8292 0x14c42c7800f09ea 0xcfa692c4410b06) (w 0x47429e4d8d8442 0x364601785329b1f 0x582609c1e31825 0x2c860f1856f1642)) (q (w 0xf9a6c9c1ef02c1 0x15bc2964d95876e 0x16bc1dc89ea9b2f 0x366e2038d8e9b33) (w 0x1f6a51dc5af1475 0xb5c0e348d791ae 0x16c40e98bc89b3b 0x258a6d0c1291b3f))))) (q (q (q (q (w 0x1ac44bd4da38d66 0x369e28685ea9b4b 0x2c126d4c6b51235 0x36ae20284070c36) (w 0x278a554c1e91551 0x35f44af4dad8de2 0x1b0c359861b12c6 0x36c621d860e9b5f)) (q (w 0x258c6d9c0f91235 0x117a6dac6b30d6a 0x32742304db780ae 0x4c00484029b73) (w 0x25ec2c889629b77 0x11826dec6b10d66 0x36fe20284070c42 0x90a6e0c6bd0a91))) (q (q (w 0xe843724dc3855e 0x28e635e8a389b8b 0x1b0a6e3c3a10dc1 0x18846df8dc9993a) (w 0x9a43614dbf80da 0x373662689629b97 0x363a6e7c59d0dc5 0x1b7a6e8c81513a2)) (q (w 0x20546d74dd3873e 0x101c6c78dbd13a2 0x171c35e85469b5f 0x2aca6d7cdaf12ce) (w 0x107c3024dd58472 0x193c2ff4dd792be 0x376e32c86e29bb3 0x235e08e88d71b35)))) (q (q (q (w 0x5826eec4fd0be5 0x133c2a449e793ce 0xedc3964ddf8a8e 0x279c2a04de183de) (w 0x1e645118d968a83 0x101c0f18b2893cf 0x337c1f24b29823a 0x378e17583e699bf)) (q (w 0x37962a180510a8d 0x379e0a584470a89 0x37a61db81dd07cd 0xedc0d987490f19) (w 0x15320d9c1151a6e 0x10b430047498296 0x37b602785489bd7 0x17f26f7c06902c9))) (q (q (w 0x101c55b4df1883e 0x37d62d78a449be7 0x36ae6d5861b1b91 0x28e26e4c51b147d) (w 0x1acc4bb4df78a36 0x37ee223854c9bf3 0x25da6d9c6b51b65 0x281c1fb4db59b6a)) (q (w 0x37fe35486e09bfb 0x2892700c8150d85 0x1b0c4b386190882 0x1fbc4e888171b36) (w 0x372c5914a258fd6 0x366c4e789d1102a 0x259a4e7c407023a 0x158c4e78dcb898a))))))) (q (q (q (q (q (q (w 0x173452149cf8bbe 0x38160ec85de9c07 0x11ca6d9cdb312ed 0x313c46b4e078886) (w 0x1af46f248d78dea 0x1a8c3548de4989f 0x6ce0eb81b29c13 0x17ba5e9cbd30dc9)) (q (w 0x290a705c6f5042e 0x9645ed4e0d8b8e 0x383e30d89730896 0x258a708c3110d41) (w 0x1032709c6b301f2 0x8c236851f008e 0x209c20f8d7d1566 0x23546df895f0a1a))) (q (q (w 0x193c6d248279b46 0x209c48082390bfe 0x209e3128e1310d6 0x36ea6d2c6c70615) (w 0x193c67d4dbb801e 0x209e6de882699f7 0x19826ddc96f1b75 0x34942994e15856a)) (q (w 0x1aa45334d258a36 0x25ec299894911ae 0x5843588dbd03c2 0x4746c787db0e72) (w 0x3fc4468d2512ce 0x107c4b78407189a 0x384c43586b312c6 0x17242f648d79266)))) (q (q (q (w 0x36f62e08a8e9a4b 0x22b2709c6f514cd 0x58408581151b5e 0xc3c2004daf83c2) (w 0xe6c37a82191c2f 0x146c4238daf1292 0x363c230896700d2 0x207439c89d10f72)) (q (w 0x1b0c480881f102a 0x2234358897b1b7e 0x101c07c80ff10d6 0x368c4af861b080a) (w 0x24cc413897311ae 0x211e1dc83e2904f 0x102a413c8271b51 0x10ec23648d79bca))) (q (q (w 0x386635486dc9b5f 0x386e25084a50a66 0x1982413c82712ed 0x91430b4e1d8566) (w 0x38861528b1a9c3f 0x28e2711c2ed0d15 0xee43754e258a46 0x286e50d86ee9c4f)) (q (w 0x3426cdcd991b35 0x296a714c50b013e 0x36fc4af4e2b874e 0x38b631986311202) (w 0x38be35084cb0d31 0x16641858dbb1c5a 0x2f1c52d8cfb0d8a 0x25dc4b788d50c9e))))) (q (q (q (q (w 0x36a246acdf912c6 0x25ec63e88d50736 0x1ac44a4867712ee 0x1ac44bb48d592ee) (w 0x38c630c86c29293 0x257a6e6cdf91b99 0x16944e74a399472 0x36fc4af841f1486)) (q (w 0x25dc6fc89631266 0x209c4b588d503de 0x38ce11c85fe939f 0x193c71689cf1202) (w 0x1ac469b897b115a 0x25dc499881d145e 0x273e4e98dcd11aa 0x186411c8e0f1bad))) (q (q (w 0x24046df8a389baf 0x22b4327814b1bae 0x1b0c3588d3712f6 0x235449989d3139e) (w 0x37e44b1851b12ee 0x37c44af48ad9b9a 0x193c6eb89011b7e 0x1b0c358861912f6)) (q (w 0x25dc6e688ad102a 0x259a456cdf912c6 0x235449988ad1b36 0x25dc6d4882712d6) (w 0x2894575846e915b 0x22340f18563083e 0x246c626843d0b3a 0x16642c48dbb0d6a)))) (q (q (q (w 0x1acc4b1894912f6 0x22b44b98dab12be 0x25dc413896b1266 0x1cdc30e8c9091ab) (w 0x15c03d81671202 0x36ac4af8c4d11aa 0x1ad448d88ad12e6 0x258c2ce888d03c6)) (q (w 0x25244bd89770d66 0x372a46ac82712d6 0x235407f888d1652 0x1ad44b1891b083e) (w 0x25cc6d5895f0d66 0x209c4b58933115a 0x107c236482792ee 0x223621c84f70c62))) (q (q (w 0x209e4138db310d5 0x328a456c6710d31 0x7a41f248d586fa 0x2526264846e9267) (w 0x273e09f854500f2 0x368a512c5b10bbd 0x1842413c977104e 0x107c2624a3984c2)) (q (w 0x313629085469653 0x17f2648c25706a5 0x11da6cdc6011b86 0x1e40b74da38a1a) (w 0x1a326d9c13d1b53 0x294c1ab4dbb8c8a 0x370e3788a5a94a7 0x2e5a6e5c6c106ad)))))) (q (q (q (q (q (w 0x14ca6e6c8d317d2 0x11c6aa4dd78b22 0x17426aac6c1008a 0x1b045af4df9890a) (w 0x38b61d78c9e9c1f 0x1b8a71ac9d106d9 0x2340b74e378ac6 0x38ee15682429c73)) (q (w 0xdba71ec31d06a5 0x36fc4354e3f8302 0x1fc2374dbf9b6a 0x2400987c89c83) (w 0x1f22721c995001e 0x349a722c0e701ea 0x1af42a285470896 0x391e16586749a4f))) (q (q (w 0x392611c831f066d 0xd3a526c2f71499 0x1af42264e4b8d7e 0x1c42726c6110c26) (w 0xf0c53147118d7e 0xc41214e4f877e 0x394e2fe82ab1ca3 0x2ae272ac3a71115)) (q (w 0xe5466d4ab983de 0x186c3614e57852a 0x3c00987f89cb3 0x2d7272dc8790012) (w 0x14846de4b5d81b2 0x359414a4dbd8b0a 0x39761e983d11592 0x3a1b3c3670311)))) (q (q (q (w 0xd0272fc4f50a02 0x398e4e98e61823a 0x345e4da80091a2d 0x9da732c1cd02c1) (w 0x702733c02d0042 0x76c2f1436786ce 0x18a44694e6989da 0x4ac62c822e9cd7)) (q (w 0x1dbc3b5870d0e9e 0x1d3e25c8434845f 0x14ea736c5af0a75 0x27bc094878d15aa) (w 0x39be4f88b6a93df 0x115429c4e718f2e 0x3643ca4e738bc6 0x334e66981609ceb))) (q (q (w 0x34fa738ce7107c9 0xbac67e4d3f8796 0x6940654cfd80ce 0x5042a440cb819e) (w 0x87c1108c74834b 0x31d431488c298eb 0x1d9c30c862711b2 0x53c5324e77903e)) (q (w 0x39e635888f294cb 0x31e273acc0d1ce9 0x1acc46e4e7b8472 0x39fe35988f29cfb) (w 0x3a0673f80f911b9 0x39dc3614e8390be 0x39de30c88f31d06 0x217a741c2ef1859))))) (q (q (q (q (w 0x23bc03381ab042e 0x87c1108e8304de 0x87437a897d1076 0x40473e4e8591d2) (w 0x23cc0778e7c9d0f 0x40473f88dc9d13 0xd4c12a8e890f2a 0x8413e4e7f863a)) (q (w 0x2aec4674237846e 0x9fc45083351b02 0x10c0a488e104fa 0xd1c11b8795029e) (w 0x3640858e7711d2 0x13c7438794868f 0x39fc06c8347069e 0x282a1a3c8f3063a))) (q (q (w 0xd2c11b87950086 0xd1e1a38e7701b2 0x2b241a5c6b111ed 0xcdc47988e9043a) (w 0xb2413c4795863a 0x39dc3ca824f069a 0x45c55d4347868e 0xd1e11c83468f2b)) (q (w 0x32da505c5a50a75 0x1afc18e8e7f97d2 0x1afc73f4e879cee 0x3a2621780549cff) (w 0x31d2745c7a71001 0x193c1a54c759926 0x23dc51488dc9927 0x39dc514c6b10d66)))) (q (q (q (w 0x1874477862111b2 0x3a3647983471186 0x5240b081d91141 0x23dc7428e7511ca) (w 0x23a410e8b071cf2 0x3a1c1a388c3063a 0x1b0c40f87670e72 0x3a0442f8e8d11e6)) (q (w 0x1bc41a54e8f8216 0x14ec2d788e51d23 0xbb447785110d42 0x39dc0858e8f119e) (w 0x30b416d881513a2 0x19c41d8c7511b2 0x1d9c1378e8110be 0x87c11086c3103e))) (q (q (w 0x23cc1a388c31d1a 0x23942d786e89d27 0x1a6c331881513e2 0x9bc033883b0a22) (w 0x23bc16d821f0442 0x207c3b38c2d05da 0x31d446c86c3119e 0x3a044798e8d10be)) (q (w 0x3a4473b83471186 0xbb447785110d42 0x30b416d8e77119e 0x19c41d8c7511b2) (w 0x1d9c1378e8110be 0x87c11086c3103e 0x23cc1a388c31d1a 0xd2e742834a9cef))))))))) (q (q (q (q (q (q (q (q (w 0x27c437683af17e1 0x23cc36188151d0b 0xd2c47285af1d1a 0x1d9c7498e770697) (w 0x230c74686c3103e 0xd2a73bc8f3068e 0x1b0c40f87671d1e 0x23cc1a388c31d1a)) (q (w 0xbb464988ee8697 0x30b473b834b119e 0x23cc361881f0ece 0xd2e1a388c31d1a) (w 0xf1c4e5814f1ce9 0x144467a4c93852a 0x33d646782ed11de 0x2c1c57d823d1925))) (q (q (w 0xc74474821d19ea 0x1b0474383471186 0x236441d834b11c2 0x3a0442f8c7500ce) (w 0x1d9c616826f00ae 0x87c11086c3103e 0x3a341a388c311e6 0xd1e0338166843f)) (q (w 0x30b21a5cd5502dd 0x3762649c61d05da 0x2aaa67ac6190472 0x2ab46494d558442) (w 0x2ab611086f111de 0x33d630d8cf511dd 0x2aac700c9d31c01 0x39f273bc2211ceb)))) (q (q (q (w 0x3a1e46c82391566 0x230c73b86190c36 0x23cc47788cf155a 0x87c46586f10dea) (w 0x39de2c88b28955b 0x3a362c88a0b0bd5 0x23bc30e8dd51185 0x238408e8e8d0a1a)) (q (w 0x35543c68ad51cee 0x232c740885f155a 0x186435988dd043e 0x33d431088c29bab) (w 0x1b0c6ea88d919eb 0x232c6aa89d3102a 0x1aa46be4dd5843e 0x233c556859114ce))) (q (q (w 0x3a3673e8e779baa 0x1aac63a8a5f1185 0x1acc46e859114ce 0x217c5568e8d11b2) (w 0x3754467839b1d02 0x33d473b88d894bf 0x94c13c4a5f94be 0x8e47248295149a)) (q (w 0x196c477861d1186 0xe6c474821d0c9e 0x297c73e4aad8c32 0x2b5c29d4a5f91e6) (w 0x31d611e8b1a95af 0x233a6eac1ff07f5 0x28a446c4e759cea 0x28a6361861919ea))))) (q (q (q (q (w 0x1b0c514861d11dd 0x39f61cd8bc69cef 0x87473e8da507f1 0x28a26d2c39b11d2) (w 0x363473ec9d3102a 0x87c4658da5075e 0x39f46aa4da591e6 0x87c4658da5119e)) (q (w 0x38046c64da591e6 0xfe436f83af155a 0x392419b8a4d0d56 0x232c474821d0472) (w 0x39f61cd88f3043e 0x30b41d782db07f1 0x207c3c787671b1a 0x39f44618e770c3a))) (q (q (w 0x23bc10f88cb0736 0x324a73ec8f31b4a 0x36944778e77186e 0x324e73e88cf11e6) (w 0x1b0c30c8cf51d0d 0x230c6aa89d3102a 0x232c73e88cf1926 0x17fa649c8f3043e)) (q (w 0x2cc267ac2390c6a 0x3a0c616883b05b6 0x80c574883a9663 0x1c64470483b8396) (w 0x217c1fb811d1076 0x3e452686a70d5a 0x230c11c8e49066e 0xf1408588a11662)))) (q (q (q (w 0x28bc6c68343075e 0x207c40e878f0ece 0x23cc35988dd0d86 0x23a410e82210736) (w 0x297c472821f1196 0x324c52f86fe843b 0x23ca10ec21d0cee 0x87447786f31cea)) (q (w 0x324c10f88cb0442 0x23cc51486fe843b 0x274c40a8c9314be 0x232c1ec82211556) (w 0x2ab467a421f843e 0x187430d88c311b2 0x324c37988ef11e6 0x88410f88ce8443))) (q (q (w 0x12ac216421d843a 0x88661b826e843f 0x37f238cc10b0a99 0xe34724483b83fe) (w 0x87473c88f690bf 0x1844268844c843b 0x2892461c8d31143 0x1ad447948cb83b2)) (q (w 0x236625285fc919f 0x9fa46ec323069d 0x15ac62f48e1861e 0x23a62d785da91cb) (w 0x2dea477c21307fd 0x13242fa48f385f2 0x28961de83e491ef 0x177a514c4990afd)))))) (q (q (q (q (q (w 0x32da52fc5af03de 0xc8c5e04aad8d7e 0x2dee26e85e29663 0xd34616c10b0a75) (w 0x13c45394c378b5e 0x317e09a8e2494e7 0x1a82018c0310859 0x2f4a649c6550a0e)) (q (w 0x198c57c4bd38b2a 0x87446788c695f3 0x21ae6da886a843b 0x385205fc1bd017d) (w 0x3e472241bd8966 0x233e35f8bb8918f 0x36225dcc4a31c35 0x1b045324cb78d82))) (q (q (w 0x27962c489e494cb 0x344a1f0c1d107c1 0x18ec0974cf581b2 0x25f637a897c825f) (w 0x2b7267ec1eb19f9 0x16f42614add8d46 0x7bc61344c389c2 0x244c0458856984f)) (q (w 0x244c03d89789a27 0x2e0e06c8b829aab 0x11fa6c4c23318f1 0x38aa6c6c5650ad6) (w 0x4c61f4da58b2e 0x2e2c562886e987f 0x1b142c68a6c958b 0x36d625586e49717)))) (q (q (q (w 0xc26fec50f0be9 0x27a40b040318952 0x38561ac833e93d3 0x1b0a70dc11d02c5) (w 0xe943724bbb9776 0x44429d4e258cae 0x346e0808d1a9c57 0x26e2722c1230685)) (q (w 0x16fc29d4e758d62 0x26c273cc1291cef 0x79c4404e7d8d62 0x76c41b4e819072) (w 0x204a740ce8103a6 0x214c00780090026 0x23de47b85ee9d07 0x1a2a743c5970dc5))) (q (q (w 0x4ba746c2bb0582 0x3a3e342868b053a 0x1512173c1eb05cd 0x349a748c043008e) (w 0x4400285c7028a 0x20a641486ee9d27 0x3a5635e843f1701 0x1ba2720c4211c81)) (q (w 0x8140e04e978b72 0x39de08b8e769d33 0x298a74dc7af0869 0x3a7610e85b90b7a) (w 0x3a7e28484fd0011 0x592750c65b0db9 0x177a751c11703ae 0x2bd2752c5e30932))))) (q (q (q (q (w 0x8740ba4af5843a 0x2f5e10e8bd682eb 0x1c12380c21d0e01 0x8743874705843a) (w 0x1c1e10e87068e1f 0x1dba386c21d0e19 0x8743b8476f843a 0x1dae10e876a8ee3)) (q (w 0xa12393c21d0e4d 0x8740004285843a 0x334610e8cd08003 0x32d2531c21d14c5) (w 0x8741c54cb5843a 0x44e10e81128717 0x35e260cc21d1831 0x8747274d79843a))) (q (q (w 0x87610e822e9c9f 0x8be38687590495 0x28a4753c76d0fc5 0x3aa655989809453) (w 0x14ea642c6271909 0x18a43084eab824e 0x33244194ead84ae 0x7741de8b4d1993)) (q (w 0x1bc380871a969b 0x1c6e275868a80df 0x200a757c11d13d1 0x26ac0098009001e) (w 0x3ace387847e9d63 0xf941f483b11969 0x1b040a385469d6b 0x12a46da4eb78a46)))) (q (q (q (w 0x1b9436285a09b6b 0x128c2374eb98dbe 0x3aee20d8d910042 0x3af613f802304f1) (w 0x184275fc2170be9 0x2bf2760c6a70c5e 0x3b0e3098afd844a 0x15e2707c1411c1d)) (q (w 0x14e22bcc7290fc2 0x1c1409647e18862 0x3b1608b89e8825b 0x3b1e143828f0755) (w 0x964764c44b0c29 0xafc3354ecb8d7a 0xd0439589c49d9b 0x104475943b7876e))) (q (q (w 0x2716017842c8e57 0x11ba648c6bf1921 0x2eaa767c4210042 0x95c30b4ed1848a) (w 0x3b5635a89b89da7 0x3b5e4da8311121d 0x1b7a76cc6b11379 0x26f276dc63f0c86)) (q (w 0xfc41f58edb1cea 0x321c7688b729dbb 0x186c76b4edf8c82 0x1afc7564ed78c42) (w 0x18fc3138df09dc3 0x3b96023844c9dc7 0x26e24b6c6bf12d9 0x14c3074ee78d66))))))) (q (q (q (q (q (q (w 0x3bae3208ee98c22 0x2652776cb930c2d 0x1e9c21a4eef8d66 0x112c3a44ef18f82) (w 0x3bce35a89288e93 0x37c277ac0d902dd 0x2e3a77bceef0c7e 0xe6c36f4b8f8452)) (q (w 0x1ac435a89bd1252 0x26e477cc63f0c86 0x3bf63798ed89df7 0x298a77fc73902c5) (w 0x1b0435746498c92 0x3c0618e86430a36 0x243c034830f10a5 0x26e476b8c8708c6))) (q (q (w 0x18bc315831a9e07 0x3a6e3878e9a9e0b 0x185c1ab842f1659 0x2e3c2304b2d8d7e) (w 0x18fc4c3806d04e6 0x3bca5c7c90f0c32 0x26e476e8e4b063a 0x2dcc31389869dbb)) (q (w 0x3b741228275121e 0x1d9c34a89b505b6 0x186477d86c3103e 0x12342488e5b1372) (w 0x386c4d04275890e 0x2e3c21786170d7a 0x261c5b9806d048a 0x190416d890f0c4e)))) (q (q (q (w 0x1d9c39c8695136a 0x1b0c40e87b9103e 0x9d44a086191df6 0x12342488e5b1372) (w 0x268213ac629090e 0x91435e89411666 0x10bc309860f11a6 0x3a0c4da84ef1e06)) (q (w 0x9d4320830f0622 0x20743dc881f0f1e 0x396c4dc8ed70d86 0x1a56243848d0922) (w 0x1b413982290bfd 0x207c3b38695121e 0x18fc16d8ed70d86 0x12342488e5b1372))) (q (q (w 0x261a34ac275090e 0x26e413a86951dee 0x1a567718eee84eb 0x2cce31f86430db9) (w 0x17f234ac695130d 0x14ea5c7c5ff1ca2 0x3b544944e838246 0x3b5407c89289daf)) (q (w 0x3b9c4ca427584ea 0x13c5cd427584ea 0x1440268ad29737 0x1a5c3788ed89dbb) (w 0x26e431f86410a26 0xa4414583170632 0x7746704ee384ea 0x7dc0c44efb8252))))) (q (q (q (q (w 0x22ec0e381c98392 0x2c027804b1df6 0xf5413089a10b9e 0x184c35f86bd1282) (w 0x123414986410c1e 0x3b8c4d582db0922 0x255c148828b062e 0x72476e404b84ea)) (q (w 0x12440058051009a 0x726148829307aa 0x7f4670811d10f1 0x9d44ab82db0396) (w 0xbc06d840a9dbb 0x7bc08e8ce09e07 0x16bc6cc853e99c3 0x42c78181c29e0f))) (q (q (w 0x21e404484771e0e 0x39342888edd19c2 0x173c12288bb0392 0x190429a87151df6) (w 0xb6c248848d11da 0xc5c18c8ee31356 0x12c21789570516 0xa4414983d51282)) (q (w 0x112c51c41c984ea 0x19040e489a10d7a 0x22ea0e4c04b0522 0x21e40a08abd16b6) (w 0x1d9c138805700da 0x1884361881f0f42 0x243c16d843f130e 0xc5c4dc8ee31356)))) (q (q (q (w 0x9d44ab82910516 0x1afc30882450096 0x2d6a149c6410392 0x285a1eac0890272) (w 0x7bc31f86431c6e 0x14e2248c95710f2 0x7bc24883710fa2 0x255c16d83d510f2)) (q (w 0xa2c18b85af085e 0x29221eac29104ea 0xf5445d83bd03ba 0x16bc28886970dfa) (w 0x3bac14989a1089a 0x123432081c90d7e 0x3b8c4d582db0c7e 0xa4414583170632))) (q (q (w 0x12e025827512ae 0x17c20e4cc070d85 0x189402542938b26 0x9d4148828b0632) (w 0x38ca13ac6290097 0x19044b643178c7e 0x1236684881e87ab 0xc5e35a83171251)) (q (w 0x12e13a89b90096 0x364213ac51b1bad 0xf9a248c5910a36 0x32237ec3bd03ae) (w 0x1afc76947158152 0x4e450247d18c82 0x25b618e834e91db 0x285e1b9837b0ee1)))))) (q (q (q (q (q (w 0xd5a51aca3507c5 0xf9a51cc3af0216 0x1a9c19b4b5b83de 0x38ce036827299c3) (w 0x1acc4948f011329 0x39364a08e378d6a 0x28826f6c0531bd9 0x8a41964a2189d6)) (q (w 0x23a627588e89da7 0x1c32518ca3107d1 0x335c1f44edd965e 0x4744818a449dc7) (w 0x2d4c57149038772 0x3bee0318c189dd7 0x255a783c02d0485 0x582784c9b91df2))) (q (q (w 0x5345af4f0b821e 0x3bf44ab4f0d8d82 0x3bf678489b9136a 0x7ac4d5851310a5) (w 0x18c434d4f0983de 0x261c025863f0c82 0xd1c4294f0f936a 0x207c39c8f0f0a22)) (q (w 0x3bf40f7890f0d86 0x39d44de86f11356 0x261c43c89b9136a 0x3c3c30c8ef69e1f) (w 0x179277bc9b9130e 0x3c3e2728465093a 0x2b963618ae5103d 0x3bdc788c06d0c42)))) (q (q (q (w 0x26d437889ab03de 0x26f44dc88791dfa 0x26e277bc90f1cea 0x14342898ac515ca) (w 0x3c2434c8619121e 0x190477b869d1dfa 0x21e44da804b0c7e 0x17942b18b329e27)) (q (w 0x26ac361881d145e 0x186426e8f091e26 0x190477b86990d3a 0x3bf44da804b0c7e) (w 0x39d44de89b910f2 0x26e431983169ceb 0x16c38287749def 0x26d23bac2f500c6))) (q (q (w 0x3bca4dace751dee 0x18fc3218e87074e 0x1baa77bc9b91ceb 0x3bdc44c4efd8766) (w 0x3bde43c89ab03c2 0x3a1a784c4b90a71 0x3c4e31f8643074e 0x190c37185911ddd)) (q (w 0xfa41b889b90c7e 0x207c3d089ab1dee 0xbb44dc861d0d86 0x26e476c89b5121e) (w 0x3be637a8ef89def 0x19943454f159372 0x18438644bb8976 0x1b42324f1782ce))))) (q (q (q (q (w 0x3c6e28785ec9e33 0x3bdc4ab8f151db1 0x307276cc9ab1372 0x9243834ef78ee2) (w 0xe846e74f158ed6 0x7bc0f189571132 0x1ba278ec63f0c86 0x26d42f186798cf2)) (q (w 0x3c7e43c89bd1e3a 0x2ca435e8edf130d 0x207c3b385e50ac6 0x1b0c40e8a2f0f72) (w 0x26e44da861d10f2 0x16740cc88989dbf 0x4bc59482a30542 0x13ac27485d7130e))) (q (q (w 0x207c3a3896f1dbe 0x16cc2d489bd1e3a 0x28bc78f85af1342 0x1b0c40a89f1103a) (w 0x26d44dc861d10f2 0x2e3476b42a3932a 0x17942b186e30baf 0xa8c176868112ae)) (q (w 0x190c77389951e3a 0x2074517863f0522 0x187443c8ed90d86 0x26f44dc89b5121e) (w 0x185c66586028547 0x321c78c842f081e 0x1af4642898700da 0x207c3b3863f0c82)))) (q (q (q (w 0x21e4361881d0f72 0x19064dc89b50c3a 0x2ccc37185d70dfd 0xa4432185df0ac6) (w 0x28bc2ea86770c7e 0x26d430e86c3103a 0x3b9c4ca8f1d1372 0x261a2ebc879137a)) (q (w 0x1a0634684eb18d2 0x2502320c6411341 0x298c37583bf1e1a 0xb9432084e90cfe) (w 0x268445d868105be 0x16a42d985af0b6e 0x3b9c4ca85d70b4a 0x27c44b786390546))) (q (q (w 0x1b0c40d880b102a 0x26d4487861d1db2 0xa8e4dc86b11372 0x1c3a2ebc2ed07c5) (w 0x1f42320c1110236 0xa8c340c539085e 0x26e4361881513a2 0xf523e8c3b91282)) (q (w 0xee44a087d10c32 0x39d444c43d58546 0x164459947d183c2 0x2cce77c8956921f) (w 0x332e4dc83b91c99 0xc5a726c6670ed5 0x27443404e759c62 0xa8c73a88150d03)))))))) (q (q (q (q (q (q (q (w 0x1a044a04ed79372 0xa8c73a88151cc6 0x2ccc1ea89b910f2 0x20521eac9bd1372) (w 0xa8c73a8681943a 0x26845998ccb1372 0x26f44d589b907aa 0x2cce028844c87ab)) (q (w 0xf564dc86b107a9 0x2682665cc1d0bc5 0x38de4dc8ed71c6e 0x21e408e8bbb1371) (w 0xa8c30c83169777 0x364405443179372 0x22c10183a101a2 0x13ac42986e3130e))) (q (q (w 0x178c574856309ba 0x265478e851b0bbe 0x255c1e28ee71176 0x20744d08a2f0772) (w 0x250418b86c31776 0x121c321828b1c6e 0x26d4151804b0c7e 0x26f443c89b907aa)) (q (w 0x26e434086c287ab 0x26e4358831707aa 0xf564e88d76862f 0x1a52340c6c3102a) (w 0x126434546958c36 0x18e40f083dd0af2 0x15e64da887912de 0x3a7424c849f0d09)))) (q (q (q (w 0xecc2bc83e905d2 0x25bc31c86e70776 0x202c40f87a1136a 0x16f44dc86c31036) (w 0xf922bcc3170b72 0x1e842bc896f8fa2 0x26e443c86c3103e 0x164431f86e306e2)) (q (w 0x243c37a89570c86 0x26ac4de8ee7132a 0x26e43e888788af3 0x1f4648786f512ae) (w 0x65c0b080d502f1 0x3b544948f131132 0xfa4174876f0e7e 0x18e41dd83b30fa2))) (q (q (w 0x1d1c39c87a1136a 0x26e443c86c3103e 0xdc418b85bf0b72 0x190c2c8863f0dc6) (w 0x25bc48786f512ae 0x1bd41b889570af2 0x26542c8890f0dc6 0x26f431f86431dce)) (q (w 0x1b0c40f87a11356 0x1dba2bcc9b910f2 0x1af4357463985c2 0x1b8c35a89290662) (w 0x3b9c4ca85910a36 0x18fc32185791342 0x15e64d589bd1372 0xc5a39fc56b0bc9))))) (q (q (q (q (w 0x3b6a3e8c5790b5e 0xee41f283710dfe 0x26d42ea867707b2 0x353a44cc8791e3a) (w 0x214c04581010406 0x2b8c26e84f1130e 0x16dc2b188bb0bca 0x255c5c68dcf0dc6)) (q (w 0x268478089411132 0xa44321828b0fa2 0xa8c025863f090e 0x28bc40f87a1062e) (w 0x26d44dc86c3103a 0x26f477389951e3a 0x26e477988790af2 0x1ac44da89b90d2a))) (q (q (w 0x1264346404b9372 0xeec1d9876e8517 0x12c07c8eee8523 0x165c6e2404b9372) (w 0x12c77942a38dea 0xc74648404b9372 0x121e25e8a62862f 0x179225ec1d30bc5)) (q (w 0x138c6c6457983d2 0x190e09587068c7f 0x11ba34ac9350d85 0xa8434647d189ba) (w 0x214e27585da8543 0x39b243cc1f11bc5 0x22ee40a889993a2 0x243e02c811b02c5)))) (q (q (q (w 0xa42494ccaf04d9 0x1c34148493586fe 0x255e14f876e9283 0x1ba24b7c6f114b1) (w 0x15f24c3c5390982 0x2e5a2bec76d0fc6 0x1d3c29c47e385ae 0x26561cd8e548e9f)) (q (w 0x9bc13982bb0499 0x31e401681049343 0x26d603382729357 0x23024dcc6f11b49) (w 0x26ca4dec947180a 0x5f40df4a598d0a 0xe241428792971b 0x18ac286846c8713))) (q (q (w 0x2eee03c87de8f27 0x32be32786310d41 0x1002118c23104d9 0x30aa6a7c39b0dea) (w 0x3c44454d7785da 0x2fb60258bec9b1b 0xfea6d2c25f0c29 0x1a8c56d4e3795b2)) (q (w 0xf2c112829495b7 0x12c1a88353078e 0x39d610b8d4e9cab 0x3b56115837b0659) (w 0x1bb276bc3cd07f5 0x196c3014ed9877e 0x3b7e05680549db7 0x2942773c3590dd9)))))) (q (q (q (q (q (w 0xe844984eef8416 0xb7c3b54ef39112 0x18c43024ef985ca 0x1d6c1264f018c9e) (w 0xff2786c43108fe 0xb0c0554f138742 0xdc476986028587 0x3bba769c64f14b6)) (q (w 0x1bcc4a94eef8b2e 0x127c1454f1d8de2 0xa471d428b8afa 0x12ec2a8828a893f) (w 0x89c112834e8517 0x15f602b82708977 0x38ee11583830659 0x249278fc12301ad))) (q (q (w 0x26c449e895318f2 0x2494378892a9e43 0x25e04b81929e47 0xd020c9c6250bf9) (w 0x641374f258246 0x3916722870f003a 0x24aa793c65b0485 0xa52794c9fd0326)) (q (w 0x12c54a42958096 0x281e0258a06952b 0xe52410c04b1041 0x12c56343958096) (w 0x2c1e0258b06958f 0x27b21c7c04b071d 0x12c5cf49ed8096 0x2e960258ba4973f)))) (q (q (q (w 0x2eca53ac04b14e9 0x12c5ff4bb38096 0x30060258c0097ff 0x22564c04b1591) (w 0x12c4b840098096 0x29be0258a6e92e3 0x3a60bc04b182d 0x12c009400f8096)) (q (w 0x2dde0258b768027 0x6aa185c04b0615 0x12c65841ab8096 0x35ee0258d7a9963) (w 0x36024bec04b12f9 0x12c72e4d818096 0x29360258a4c9cbb 0x395a72fc04b1cbd))) (q (q (w 0x12c74f4e578096 0x20ee025883a9d3f 0x3b0a61fc04b187d 0x12c57e4ec38096) (w 0x2bf614f8c3c8097 0x285443a820710b9 0x30f616d83f6942b 0xd32795c0091019)) (q (w 0xbb43464f2d8292 0x3cc61da876e9e5f 0x1f7a5dac66f1769 0x7e441b4f338026) (w 0x14f2624cc490406 0x18dc6d14f35885e 0x3c7954da3811a 0x4c3e24f2b8026))))) (q (q (q (q (w 0x29341ff4f378012 0x20ec11a82809e73 0x3cee42f8a4c9077 0xf1c5264f3d9a9e) (w 0x25d279fc40107f6 0x3cfc1c88c01149a 0x2e41b381c692eb 0x18a430040b9826e)) (q (w 0x240078f3286cf 0xdcc1bd876e9e67 0x258604689609e83 0x22ba7a1c25104f9) (w 0xd9a7a2c011000e 0x2dd41a94f478472 0x2e442324b75844a 0x3d262178e6a9723))) (q (q (w 0xa52534c13d14d1 0x39927a5c2fb060e 0x5f414a4f4d822e 0x3d4611c8afa9e9f) (w 0x3d4e1e983d10529 0x3d5610883a11e7d 0x59c2f180570fa1 0x4c00780148fa3)) (q (w 0x13742324f578012 0x3d6e1928c909eb3 0x3d7627e85091e65 0xa5279bc00f1e6d) (w 0x18bc4694f5f878e 0x3d8e06c880c9ec3 0x3d961118c7911f1 0x3d52796c2551e59)))) (q (q (q (w 0x29341404f558dea 0x3d9e11c885f0c6a 0x281a228c4511d1d 0x37542008f698606) (w 0xe445268bfe9bab 0xf2c7af4f6b873e 0x3db65d88f3c9ebf 0x24ac4fe86330d31)) (q (w 0x3dbe35f8bea93fb 0x1caa7b8cac915f5 0x524401472b882a 0x199c3754f738286) (w 0x2bec1198f529eeb 0x964314827c9eef 0x3dde5648f769ef3 0x1afc7358b971d59))) (q (q (w 0x170c2e48f2a9d5b 0x1bc427d85f09ef7 0x3d4c57782949efb 0x1bdc378895c95df) (w 0x3e0633386869eff 0x18445cb83d31b39 0x18b44694d9d91a6 0x3e163198a269f07)) (q (w 0x341128c051e89 0x29f653e8f609e8b 0x30f27c3c0770f8d 0x126422e4c3d875e) (w 0x3e2618583fc8933 0x3cfc5cf82f7071d 0x5240a189789e7f 0x228645086149f17))))))) (q (q (q (q (q (q (w 0x1a2a7c6cb970c21 0xb545cb4b099612 0x3d846488ec1069a 0xebc4f54ec184ae) (w 0x34fc5834f618a76 0xc09e81049a7f 0xc7469f4f8f81b2 0x3e46772827e9a7f)) (q (w 0x3647c788cf02a5 0xc5c18e853517f2 0x23d47a88ac9074e 0x2fe611c8c7912b6) (w 0xb246aa80d90699 0x18d411b827904fa 0x8de127823904c6 0x1acc35b8bf91385))) (q (q (w 0x8dc5644bf98a52 0x23d44e1898b1ea2 0x3e4e11a8b1a846f 0x24b27a4cf490a71) (w 0x25e25fcc6b317f2 0x18427cac131026e 0x3d47ca4f978cde 0x3e6e6d088be9f33)) (q (w 0x33e27cec5130be9 0x20aa67cc6c50b92 0x33e42f74f9f8b92 0x270c1d3896f0de2) (w 0x17247be496f83f6 0x2f60c180bc99f3 0x25e27bec6710d39 0x366429d4fa180ee)))) (q (q (q (w 0x3e8e08e8d998b5e 0x25e27d2cd131315 0x1cc62e4fa7808a 0x130c21887b098bb) (w 0x193c31985fe8f63 0x3eae32d82949f53 0xa527d6c2c9038d 0x12a42164faf9636)) (q (w 0xcdc3228c209f63 0x3cf610b8f3c9f67 0x3eba55dc1291575 0xa041638ac91c92) (w 0x23431a8faf84fa 0x1dc7bc4fb58472 0x39c11c80f512f2 0x7841dc8cd29ef3))) (q (q (w 0xe6c1d3895b113a 0xd9a669c87d06e2 0x4147438659085a 0x334c19b86ab0642) (w 0x8e435b89c30a52 0xd9a7dbc87d023a 0x3edc7dcc239005e 0x3d0a7dbc6b3128a)) (q (w 0xbc20482951aaa 0xcdc3008b1b0642 0x8e447a82631c92 0x3edc6698d558c6a) (w 0x21f408e86b71386 0xfda7a1c6b3128a 0x215c1d78a4d041a 0x364c6a486ed12b6))))) (q (q (q (q (w 0x1ce43f58831020a 0x1f6c4e88ad50642 0x3ee429d8e49066e 0x23d429485af19a6) (w 0x1acc43e811d0472 0x1fdc575846c9c93 0x2cac39c840f085e 0x22746c9856f1642)) (q (w 0xe6c1d3895b163a 0x39244c586351aaa 0x21f408e8f43135e 0x1adc4e189451ef2) (w 0x1fd2575cbf90d66 0x87c2ff4b2b8262 0x2042724c60117f3 0x198c30848118f42))) (q (q (w 0x2a1c7d74f438dd6 0xb2c3094f798472 0x18c333822e9f5f 0x3bfc3ed4fb78dd6) (w 0x17fc017821e9f73 0x3eee11c821f8c02 0x31727decb1313c1 0x191c3244c5d860a)) (q (w 0x192640883e68c8f 0x2462408c2f11081 0x24b27dfc8870742 0x2bae5758fc18d66) (w 0x20aa4b7c59712dd 0x2c4c0b24fc382fe 0xf9a7e2c06905e2 0x338c0b24fc785c2)))) (q (q (q (w 0x3f263db846299c7 0x3cfa7e2c1eb1f89 0x3d944684f3f8422 0x3f3611c8fa89f97) (w 0x16827e7c629043d 0x12c7cb4fd18aae 0x3caa7e9c6c7052a 0x2baa7eac5850b2a)) (q (w 0x3d2c7c84aeb8d76 0x3e0c19189df09a2 0x1f92648c2571922 0xb847c04f8380ee) (w 0x305660a86109f03 0x1a327c8c6630c25 0x20aa7ebc4dd05b6 0x4dc5954fd98a02))) (q (q (w 0x3f6e5c9840a9657 0x3f760a181490fbd 0x3f7e26e82db0d15 0x17927f0c32512f1) (w 0x23727f1c1ed09e2 0x368a46eca4d07e2 0x25862868961152a 0x7ac03482f11dc5)) (q (w 0x368e1e98356952b 0x25127f2c2571d5a 0x141c2fa4fe797c6 0x335e66b83e49fd3) (w 0xd4a7f5c1d702c1 0x89413c4fed8266 0x10bc7c84fef8446 0x7c417883e69f23)))))) (q (q (q (q (q (w 0x13c40f88a331fe3 0x3fd633b86fe9fe7 0x256c37a85af135d 0x3f9635f8fe49fef) (w 0x3fe62c285951055 0x20aa7fdc4cb1055 0x2e8c2f78d530b0a 0x113430b4ffd9316)) (q (w 0x26bc5d1898a9fff 0x354c2e1882aa003 0xec61d88f30a007 0xe7c1c88a071e71) (w 0x3ff2798c1ff1baa 0x3ce64d7887d0402 0x262c79c90012005 0x3ce64d7887d0402))) (q (q (w 0x22fa7fec2f714dd 0x3e5c14a50018f2a 0x1afc7a983570646 0x13ec2838c3ea007) (w 0x3ea448e8f850d8a 0x3d7c1fc50059b5a 0x40261888657200f 0x3faa805c1f115d1)) (q (w 0x3ea44784feb822e 0x281c1fd500d8446 0x10047b483faa01f 0x2f1a7b4c2071ed6) (w 0xb245374f6b8d46 0x404e16d8272a023 0x2c8e12484331645 0x2b4a026c04d0899)))) (q (q (q (w 0x405633984d509b2 0x2f7a5e6c06b1799 0x2de4503501789da 0x2bc26a7cd4f07f6) (w 0x20c46774af183da 0x45c0ec89e8a033 0xd1e0f68346a037 0x40760f68ae906aa)) (q (w 0x14ea80fc0d906a5 0x1d5c77c4fb99f72 0x305a4d0c9a104e6 0x80c4b883ff0722) (w 0x10143955021879a 0x408e0e689e88e57 0x406a812c1170b7e 0x13e423850278b62))) (q (q (w 0x403e103900ea053 0x281a815c66d0c25 0x40b636f83f90cae 0x17fc1cf839b1ca1) (w 0x2dc14a4e518bfa 0x1b9c2de8450a05f 0x10441a0853b0a7a 0x4ac1248ad688a3)) (q (w 0x16f635d892c8493 0x25e276bc1ff1dad 0x15bc44e503184be 0x38867108f5ea067) (w 0x10045bc8a071f35 0x3e6e1cd88f507f6 0x3ae62fe841d1d71 0x3e6c6d081ff117d))))) (q (q (q (q (w 0x395281ac0f1113a 0x1afc07a90379092 0x196c81a8945063a 0x3c444e856f1d72) (w 0x189c35d892d0736 0x1acc43e85291316 0x177429d4eb98baa 0x22fc42b812909da)) (q (w 0x3e6c0e581ff0426 0x3c444e856f0b5e 0x3d411e90368bbb 0x251418e8c790d7e) (w 0x3ae435d892d0bba 0x10022eec6b310fa 0x2ab2710c3fb1c42 0xe7c6008f5f17a2))) (q (q (w 0x27dc4a24bd19c42 0x3ce431388bf17a2 0x26bc10b88f51316 0x403c7f34e2190fa) (w 0x39d41fd8b791b02 0x85c35d892d0736 0x23d443e85dd135e 0x199c53145dd8d66)) (q (w 0x3e6e16386129d73 0x1a2c11e86630636 0x10bc322880b0bfe 0x176c59e8b0b0fe2) (w 0xb6c06084f103ce 0x132424087148183 0x25e405681c70b9e 0x61460680db1f2a)))) (q (q (q (w 0xc24363831f06de 0x30442b8c2f0112 0x26fc29a80f1113a 0xe6c37a89af0de6) (w 0x2fc2060c3f10c4e 0x367c4a287158216 0x3c444e8b0b9b42 0x26bc1f880c1117e)) (q (w 0x3c444e40c18dea 0x251445f8da11b3f 0x368647a8f5f140e 0x3061cd80c107ed) (w 0x42c0948bf11289 0x72c0ff8bc9117e 0x1bd44d78da10182 0x3063138c750d66))) (q (q (w 0x3047cac56f1b3d 0x2bac4c586bb125a 0x1bd44d78ff710fa 0x3092060c6b30bba) (w 0xfdc4a2805705b6 0x42c1d78bf102de 0x27444f8853b0dda 0x23a43fb87eb0ece)) (q (w 0xe6c3598f950d66 0x22fc2b78b0a984b 0x8240ff83f3113a 0x1aec4968c251617) (w 0x3fdc4df89af0182 0x244c2ee86f30dea 0x3063598aeb10fa 0x17762fe8f270c01)))))))))) (q (q (q (q (q (q (w 0x30964d786f51c41 0x36845f8816917a1 0x15bc81a8c75128a 0x186447a80f1113a) (w 0x2f4643e8c2502d3 0x309621182410c01 0x176c710c67b0dd1 0x274456a87eb1062)) (q (w 0x3f9e00c852c9e4f 0x8a43b38a2304d6 0x3a6c67087f70fda 0x199419d860f0bb6) (w 0x1ba437686630cf6 0x14ec0918ab70c32 0x358c2ed426b9e4e 0x20c45118a2f0a5a))) (q (q (w 0x110c03c826b105a 0x26bc07389790066 0x9ae30c898b184a 0x9ac4a2884917e1) (w 0xe6c6d083f705b6 0x309463a86f5135e 0x18644c586f3137e 0x19ee027861484d7)) (q (w 0x1bd44d78f9504d5 0x9ac7da891284d7 0x1bd47fb89af1616 0x304435898b17a2) (w 0x21f435d892d11ea 0x9046da842c84d7 0x26fc32785ff0bfa 0x2c2e22786190c3e)))) (q (q (q (w 0x244c79e8169135d 0xe6c47a85291616 0x187c7dd891282d3 0x5a25e8c44f0c32) (w 0x9ac5e889bf0de6 0x14a443e86bb125a 0x198c34c40c18182 0x30635980c082d3)) (q (w 0x107461f84f70d41 0x17fc2fe86c50616 0x18641118dd884d7 0x358e565890497a3) (w 0x3686442861d1135 0x9fc046816d1921 0x9fa0b6cfef04ae 0x9aa793ca87149a))) (q (q (w 0x9ae3278bc719f6 0x2a1e46d808d150d 0x3cf6431861d10f5 0x3e56495861d11f5) (w 0x3e4c526804b04f1 0x2182807c85f0472 0x19bc5494a87950e 0x2a4e1888fef1802)) (q (w 0x40d6211823b06cd 0x300a79ccf3917c5 0x2f5a81bc1ff0272 0x16f204ac199012a) (w 0x409c45f4bd78736 0x40e610881f9135e 0x2cee0be86c71675 0x185281dc2cb1559))))) (q (q (q (q (w 0x16bc4fa4f8d9f1a 0x3abc2d78b88a07b 0x10ec3094b898396 0x29bc4158aed0596) (w 0x2e2c15185970cb2 0x2082757c62711ea 0x25144d5903f81b2 0x14a41fd90391712)) (q (w 0x227281cc0c102b2 0x409420089af1d5e 0x251445f8b89204e 0x31d481c8f5f140e) (w 0x262c47a80c10c4e 0x27e25c4c6bb125a 0x3abe0e381bf0b86 0x40f25c4cbd71711))) (q (q (w 0x1c0c1d78945023a 0x80c47a8c2f1af6 0x604082470390ae 0xc7c1b78c0d02fa) (w 0x22fc38186c70792 0x564294901b203a 0xf347c58bf08303 0x3fdc0c085bc8e07)) (q (w 0x1bd44d786f3137e 0x24b20c0cb890182 0x244c31786bb201e 0x2f5c0c04b8991ea) (w 0x9aa0c0c98b1712 0x1434657426b8c62 0x18745e888f09713 0x2f5e5038f8897a3)))) (q (q (q (w 0x4c004800f0f8d 0x3e267fe83fc995f 0x309463a8f5f1ae5 0x241447e86bf063a) (w 0xf3425d4ffd8c32 0x60635981808977 0x3ff23bdc77b0659 0x19bc6004ffd918a)) (q (w 0x1acc2de501b8d32 0x4740368fb8a04f 0x14b422889bea073 0x274c4e8880b09f6) (w 0x1cbc39a882b1446 0x58c2b185850e62 0x28445e985ef0be6 0x16fc2d785b9135e))) (q (q (w 0xe6c36690390b4a 0x6040368977204e 0xc2a228c0c1023a 0x72c64d503d99f6) (w 0x3d7c1fc83fb05b6 0x1b447a839b047a 0x11444a28c790452 0x60406085291616)) (q (w 0x244a228d0270736 0x11462288aeb95d6 0x7640afc15f0a75 0x303438188bf022e) (w 0x1b481c8945063a 0x3fdc4d78aeb0736 0x60406084510dea 0x3152060c6b3204e)))))) (q (q (q (q (q (w 0x2f1c34c86c50cda 0x17f415582a51b6a 0x256432785ff171e 0x60630c82630c3a) (w 0x392a228c43b2055 0xd7e7a5836106be 0x1a5a1b0c41d159d 0xa5462a866f09ee)) (q (w 0x23445e38cfb0d8a 0x119c7cd47038c9e 0x2b2433786970d32 0x31d42fe841d0e06) (w 0x18644688621129a 0x19cc30847038c9e 0x1b1c62a82950096 0x2b3e46886a30d8a))) (q (q (w 0x30606086b312b5 0xa52585c58d0dc1 0x32e43728f9b8cae 0x1132815c6e10d8e) (w 0x33e430990030292 0x40e61ca81fb04b6 0x1a62820c66d1b61 0x41167cb9043858e)) (q (w 0x410a598cb310529 0x78444b504385a2 0x2e3c15285fea08f 0x1b142c686e2971f) (w 0x3e461228f90a093 0x198c825c2450c25 0x2adc377842f1556 0xa52826c9d113e2)))) (q (q (q (w 0x40e2827c6c71972 0x40e61ca83a90cde 0x17fa828cf53038d 0x13e406450538c4a) (w 0x13d42e485eaa0ab 0x41667a98820a0af 0x416e03381eb1935 0x2cc27d5c6c71f55)) (q (w 0x2cc6371865b1ea6 0x417632c859f0db9 0x250282fc7910521 0x1e8417683e718e2) (w 0x1647dc50618e72 0x1dc466550638236 0x178c320863e9997 0x28bc0b08c710bbe))) (q (q (w 0x18fe3cd879f0e66 0x3dea832c05902c9 0x354c7ea85ef1746 0x7bc0368ccc9fab) (w 0x41a638b8ed4a0cf 0x1b92587c1ef161d 0x3eae1ca86e11f56 0x368a835c4eb20cd)) (q (w 0x7847714da384b6 0x97c2264ee380da 0x41b633a86110c1e 0x1a2a837c2ab0c05) (w 0x19945cc50718dce 0x3d025ccc4e10986 0x398c397507385c2 0x41de2cb8faaa0eb))))) (q (q (w 0x167c282809f0969 0xcb283cc659083a 0x5ec0834a35946a 0x2c6c11f82ad035a) (w 0x8fe6928674820f 0x1802083c3a9020d 0x368a692c423005a 0x10b43014da38d7e)) (w 0x28605282ad0142 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,212945636025492529259076435972),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(15,515044718053547161499015979150),(18,1044949476249747589),(19,8154397717272777048200),(24,995412079304810661),(37,102266125492391),(38,963883583378350223),(55,178283314408939000453610389508),(72,35228598815930195896857139188342063236),(74,386578382959305066761281567925472439017489),(75,47193029724323313617888399344764321796),(76,62871559003799854209179781),(80,8707818075874684805261),(92,4503234736435614099234905578946695),(94,557139212270719283052967755910),(95,122607224676495),(96,139094060081216),(101,7674638254518985408648),(107,235846989168659),(131,42041541430483708663735227588113834136),(137,119996218070693340481052697),(150,163424406791147737239764647940),(151,37480722203628425615786028),(171,963870386419851397),(175,3468379716618840883208),(180,9445818463007429492847),(182,596757224529121660041373687961),(186,2150128559605231334346751075393563),(192,633901771756565764808546713641),(201,16175169732),(202,29319587378409656904007692),(205,102265387204763),(210,9076766473646994022553),(213,9335137974922383736992),(217,3468280650071825137689),(222,138554573168781),(228,4464580475937247068192),(270,421967749017640905964235219188644524998660),(271,127557577539748),(272,13909313428480787251208),(279,19948973304261589440970756),(280,6004316231097827095129925926305796),(283,6752323575427304980552),(287,594283460476730245492975599775),(289,810742502202318980),(292,423386197419958279),(293,1324083581899038726),(294,1324087980348203014),(304,819750800968704134),(309,77380587593315588282744994),(314,1139534415213011140),(322,1806001728584532012),(325,500916249433730844350698202408922258997276),(328,1819512527936544812),(329,77379554490085665703985309),(330,102266259734690),(336,111225344837124888237309997),(337,1139540463197888669),(350,210013029539887),(353,9961593115210722435078),(371,11806208974138261053457),(389,1085473625552068770),(395,100617462030486),(404,837769598330101906),(414,19647332212727234408218646),(419,1261061224729354257),(421,7932924198398115102855),(422,104465886920854),(426,2892057),(430,1878035133500973082),(431,72844754325297319917174946),(432,139103791849673),(434,1130533811484336284),(435,13154721956),(437,135254024609947),(438,188026622500934),(452,307041168638452088749129302044),(453,307041168527758110209454997532),(455,869298643609600157),(458,1139514621251829917),(470,227052842434582),(472,14905446628856175190060),(475,2398346975798534316054),(480,210013029621791),(490,1860038328989442073),(496,26296534901074886576562205),(513,80273342496835),(516,887298196832829572),(517,896305396087570564),(518,950348591616016516),(523,262470492037476336092465086468),(524,1459212463857246212),(534,954875284611965060),(538,1468216364308684806),(539,1468220762757849094),(550,963883583378350214),(552,1085495067438293158),(575,15053020595190753755202),(577,923326993851793540),(579,2251609936497483573855380341899308),(580,932334193106534532),(582,207262103035942),(583,986377388634980484),(584,1139534415213011077),(585,119860593524899),(588,99135754550044025355288644),(591,98967322140813),(600,100617260548231),(605,1107991623487479967),(606,12986944728737794744349),(609,1860048774350102601),(610,120960709206212),(621,1085485721589112977),(633,2271892346101135253292025345753104),(659,981902380739747986),(672,3468379737510031597590),(674,122060220711062),(677,1013428127551529110),(682,1891563526716874778),(700,12986944727638283395101),(702,10921089541962830520358),(725,12986944727088862855199),(730,12986944721041146249247),(734,12080578645),(747,11806425149670295044137),(750,9335097444174803566724),(752,106389051217826614903808017),(796,122105677222655503525879852),(799,436941336622101055791343068183721939304473),(800,15089828501747556081668),(801,119989097627488584571437060),(803,2535581007852476998544656895000622),(804,1661864000788758560),(806,1639378441399271468),(816,1135039063399170220),(821,1648379043718479918),(826,131957436039342),(828,1720437187378135121),(829,1108013064970756231),(832,4464580491881843449881),(842,4464580475937247166496),(869,138555311210682),(894,1441187618107940889),(896,1751936540138848260),(897,5192923329039571027673367584440361),(898,1769950938648330244),(899,1787965337157812228),(900,1153027620096827559),(901,229249919402003),(902,1823994134176776196),(903,1842008532686258180),(904,137453047865527),(905,1697892797337960480),(906,104465887043607),(907,3547445),(908,9076798001593970114583),(909,111225344864159682557190192),(910,3318029),(912,15089787958356128948230),(913,3481873),(914,3547409),(915,1751958533056086060),(916,14352044320389790793794),(917,262470492295739760873408970758),(918,436900847075967008),(921,3449113),(923,3514649),(924,3547417),(927,12986944723789992796192),(929,3416349),(931,3547421),(932,9076798001593969795207),(934,51509734935509093791482097238045409284),(935,103375185277573052230074374),(937,3186983),(939,3252519),(941,3350823),(944,2629929),(945,3481897),(947,3547433),(948,14499618272979467206722),(949,1783483730447679532),(950,14794766178158820032578),(951,1819512527466643500),(952,1842030525603495980),(954,152458630924802334858062705820768063848457),(957,154485410668580),(958,3449141),(961,103366375415981),(962,2548009),(964,3449143),(967,3547447),(968,14942340130748496445506),(969,1085491218744918212),(970,47833118138393),(976,3547457),(977,3252549),(979,3252551),(981,3252585),(982,3318087),(984,34155991718737759120728072),(986,3449161),(987,3481929),(988,3514697),(990,1878052727834763290),(991,3318109),(992,14610298737421724516418),(993,80273342496875),(994,756685010740740136),(995,900800198816596040),(996,954843394345042004),(997,594245072100710509292062048272),(998,2793793),(999,188029843783767),(1000,7140101487663216031230540560728089),(1002,3449175),(1004,23019241566),(1006,864771401797632064),(1007,1134987379439861884),(1008,1540282755446333513),(1009,131957435981967),(1010,1080944183911415920),(1012,963850593599782998),(1017,194070111068215),(1018,819735405523927094),(1020,684627416702812184),(1021,436899197338763296),(1025,1008886589873487968),(1029,3481969),(1030,810728206269186100),(1032,6641476447008549404721),(1033,657604719426961424),(1035,3449209),(1036,2629913),(1040,104465886970006),(1041,53331683188767),(1042,3121473),(1043,1491011),(1044,34156213156235533949059120),(1045,119860593524856),(1053,4705996929728359232140798472691848),(1054,7268841412844082880644),(1059,1441187618913443888),(1060,824242854582845560),(1065,12987016787982040137801),(1071,106115422920873),(1077,548888),(1078,1396163717603188767),(1084,11806353092076256960529),(1094,1085485721992159433),(1095,127556637876390),(1100,227055661408278),(1104,9076843037039816654982),(1110,77380144848956864486310063),(1111,711649014467035166),(1117,207264452108310),(1121,609136624922052027832320966790),(1123,99516071067732),(1125,12986944727638752878617),(1127,100617260753055),(1129,127556637876393),(1130,36573843258872980180303901),(1131,609133602644441524198700105860),(1132,127557376254148),(1134,636375536251859229494211821730),(1136,8560158537849188262024),(1138,12987016787981436035104),(1140,12987016787981905879113),(1142,1013410532143865992),(1143,9445602264932789985425),(1145,62870599741582824055120008),(1147,1153045214430617760),(1153,423386198091161625),(1159,1261055727171215367),(1166,5192923329040604166977722955145372),(1172,49186425787276915460773513363131277348),(1177,11806353092076257116189),(1178,14905446628856175239197),(1184,262463238002884740209226858500),(1188,8228180212511533465736),(1189,959359089875402792),(1195,14905446626656816316453),(1200,77380144799400223604736153),(1202,9445818456959444811983),(1204,6752319063033396625460),(1206,1107989974220185766),(1207,626470505960884272630296707192),(1208,77378373745326065200660625),(1210,77380587377132908953485472),(1212,80273342496888),(1214,9335065917328345809041),(1219,1720563080452825167),(1226,1139514621720789020),(1232,49183728018801822476074895379515113478),(1237,626461740068109465145184551058),(1242,89464347790445215033270289),(1244,1139543211976859805),(1246,76169447826614099730939934),(1250,116561924391109),(1251,626473226449950868908974514229),(1252,3579091739244308406280),(1253,1107989974220185750),(1254,210013029589023),(1255,64987400661665223802036359),(1256,3383639),(1257,3383607),(1258,1400637077976170504),(1259,154485544902678),(1260,279253415614423062),(1261,210013230915615),(1262,170427993677865),(1263,130857454428326),(1264,1261055728110796825),(1265,1153060609606951132),(1266,1153060609002791125),(1267,1445708812404686877),(1268,423386195876323350),(1269,23019110462),(1270,68009604521225754697244822),(1271,423386197889835039),(1272,3383679),(1273,689133764974657566),(1274,51682885484566),(1275,5838921759),(1276,981885336094474395),(1277,194071185047614),(1278,633897237842002364171157372980),(1279,1067469668241768532),(1280,1153060609405583580),(1281,9297884160865784561694),(1282,1013397337601654920),(1283,869299742987010207),(1284,869282149525799048),(1285,188031454339094),(1286,29319845686869884366176268),(1287,3137913),(1288,725145517147291678),(1289,6715326459403781218327),(1290,869283245211238424),(1291,15089914069593136472110),(1292,23690330206),(1293,4058720597062372016160),(1294,27716730942),(1295,21542715454),(1296,15200626076827186176032),(1297,3416405),(1298,1441187618913255455),(1299,139104396050628),(1300,20605184100368234344513846969725632540),(1301,129755862565033),(1302,1108013066112016550),(1303,3514721),(1304,29319919527907518755242016),(1305,1445708813008764960),(1306,2398355985748044677156),(1307,968378385771675798),(1308,9076622340864583655447),(1309,12986944724889839869981),(1310,532369531816794499237045960839),(1311,1139527817807634633),(1312,29319919473864323226796064),(1313,999917328266420359),(1314,210013029670967),(1315,127557644353669),(1316,423374103261872160),(1317,84118277095452),(1318,869296994543542434),(1319,1441187618577842208),(1320,9445818456959310438560),(1321,6490980194982786978697902001881120),(1322,756688855675338792),(1323,900804043751358516),(1324,111230030337156604477898832),(1325,1153060609002799292),(1326,3579091736498750930976),(1327,12986944727638753157145),(1328,1080948030725324852),(1329,262470492037476332793191841836),(1330,968374537145360519),(1331,9445872513898734166197),(1332,855784545856987271),(1333,869295344739147911),(1334,9445872513898734067869),(1335,77380587498732848208527522),(1336,1585320400987488288),(1337,15827815375333310595089),(1338,105015844151461),(1339,3416373),(1340,9445872508949925167261),(1341,9076766473647195152519),(1342,7416415369282653962372),(1343,855784546259771542),(1344,4058707070319363227680),(1345,6641553030194527731764),(1346,7822144650911939199040),(1347,1044928033221836824),(1348,3088705),(1349,9445872508952140120272),(1350,116010759012502),(1351,9335052421375286984858),(1352,9445872500154973159629),(1353,77380587593332630712983721),(1354,4169292959169311350801),(1355,77380587593332631719485609),(1356,227055460081686),(1357,194070111248406),(1358,3579091736498750619670),(1359,968374537145335958),(1360,118209782243481),(1361,436896997979717654),(1362,9445872482559699689625),(1363,113812808843336),(1364,11806353092076122857501),(1365,170428664832038),(1366,130857454461103),(1367,1008928926440472731),(1368,554661822473859659052858130574),(1369,127557644656804),(1370,1108005918950777010),(1371,188022998622278),(1372,711652310518341665),(1373,47833118335007),(1374,1441205211434975263),(1375,257520848090887012944982867976),(1376,257520848017045989606123896840),(1377,51681207705638),(1378,900803498021822473),(1379,1135039063063625924),(1380,1139514621721690274),(1381,1080973869852729385),(1382,1139531116677685405),(1383,626473528533791327169545576512),(1384,23690199102),(1385,549703412597448901392638066830),(1386,3514711),(1387,423386197419933718),(1388,25637150814),(1389,14094442976437827977310),(1390,1720513059653730366),(1391,1139545960353513650),(1392,1589806406750928928),(1393,12987016787981905764384),(1394,544992731664162824),(1395,334868258751133448624054164057341902921736),(1396,12987016787982039646225),(1397,65976536834088),(1398,9445602263833211363488),(1399,4503148070659668846165739286274198),(1400,10330613552982870114321),(1401,1108005919286321330),(1402,115456548321302839906803756),(1403,1441249191900200992),(1404,8892393620595224207441),(1405,103366375415972),(1406,49187399129975327171118280030715977734),(1407,25637150830),(1408,99136086609449551411879944),(1409,99136086609449551411879961),(1410,99136086640987943144570948),(1411,869298644079460514),(1412,13023910283276955811888),(1413,9445872513898667016349),(1414,53330005188633),(1415,34155733401264833905893401),(1416,71333560125763489279221905),(1417,1265547233580154912),(1418,756683907134595081),(1419,1265564827779727392),(1420,3579082725447983898632),(1421,139103791587492),(1422,864776896871931929),(1423,18740379517029239962648584),(1424,3579051193653321211926),(1425,3210062261837581434887),(1426,257506036793998641153001570312),(1427,188029843808343),(1428,120960709206217),(1429,6715330999293802741814),(1430,846822924968054183076010115159),(1431,10330424401798990340103),(1432,5132068666241372186226823731077277),(1433,963883583378350231),(1434,8302025743298779676831),(1435,2398346971950310694934),(1436,2398355979149565435926),(1437,76471568700152851494854813),(1438,436899747228860448),(1439,1261048029985841157),(1440,1855518784631472160),(1441,1445673074249875464),(1442,10330505466592283009046),(1443,1855536378965319712),(1444,62870636653085369849487502),(1445,72845455256526777146785932),(1446,53330676514847),(1447,963862685744357416),(1448,1126035161068527763),(1449,194065949990920),(1450,8855139752659871146012),(1451,1445708812874547232),(1452,4868332964281059952614886513688712),(1453,11806353092076257017881),(1454,999887088877985934),(1455,1108007568553975958),(1456,11806208974137992675345),(1457,4169450606599027941417),(1458,8264789916147530276873),(1459,15570935972),(1460,11806479192864883712025),(1461,210012559908895),(1462,9445818464106941358256),(1463,34154847844943360432537625),(1464,89464347903039054343880729),(1465,89464679944432381115809817),(1466,74356833937019841216233624),(1467,9445602259984048185489),(1468,1153060604975915181),(1469,1585381974309847072),(1470,963857191877664901),(1471,9076811512392852299974),(1472,1108009218089869510),(1473,135254360244371),(1474,118210789040275),(1475,968374535333118072),(1476,9445872508951267451056),(1477,1153060607526084765),(1478,57430876234641815261855886),(1479,1062977067489304744),(1480,6653076051937389574655468739395592),(1481,1107994922022486151),(1482,6936800029962537058424),(1483,131957435981998),(1484,4169432582853663203376),(1485,91819959591047),(1486,423386197419876374),(1487,77378373722804218773110941),(1488,37389060829265809130654960225495433358),(1489,9445872500153832251552),(1490,77380144655277888233537695),(1491,9445746393866908729503),(1492,9445818456958974943392),(1493,135255903486023),(1494,87971199107205),(1495,9445602264932722991264),(1496,12617949347),(1497,9445602263832338882705),(1498,72844532932842138297950353),(1499,135255500595335),(1500,1153060607123661005),(1501,76169742915970285777748092),(1502,76473782476078181724127367),(1503,106389641527147772022104089),(1504,75564874335441879278280861),(1505,138552693194873),(1506,16913170553),(1507,1153060609606951100),(1508,3579091739247999451158),(1509,127554355798149),(1510,99136086640974748669255697),(1511,130856313733286),(1512,1139500324043431977),(1513,9445872500153832145056),(1514,1067447680156934276),(1515,5192893603971370791764669741924511),(1516,14228103288),(1517,132505581174950),(1518,107764019208356),(1519,99135754491495030840434705),(1520,1697910392141512736),(1521,86869472370743),(1522,67102393539577835217404049),(1523,515043811359123902082040602744),(1524,1108016912255041711),(1525,1107986125795221654),(1526,76473819180408546650243222),(1527,104465887019183),(1528,104465887043734),(1529,1044949476249239687),(1530,8191178623676855869590),(1531,855784546394038422),(1532,8560244123286619062404),(1533,9445872497403912102053),(1534,7047444454062500708488),(1535,77379554359460933129224351),(1536,1139516821281816738),(1537,9445602261084432236694),(1538,869295344537821334),(1539,1697892797807722528),(1540,9298059818841827450941),(1541,9445818439364506919072),(1542,103366241173637),(1543,99136086640987943144554504),(1544,3394583752916427022344),(1545,3579051193653321211912),(1546,911198226411983091889030889520),(1547,869296994543485073),(1548,14647012062339038109700),(1549,210013231210558),(1550,123314603042287727034376258),(1551,7822234725106060394580),(1552,1139540462862303411),(1553,1130538760830238870),(1554,127556839186565),(1555,18777455051249496808386898365258080264),(1556,11806425149670160670752),(1557,1657386792460812336),(1558,188026622558295),(1559,869296994543140880),(1560,1396149973036507155),(1561,968380035039142047),(1562,7932969245937045520414),(1563,12618428730962988507223),(1564,1585320401255530525),(1565,1585320401255964704),(1566,869298092913451057),(1567,981897982156251301),(1568,1153060607593251003),(1569,62871780364728738858016908),(1570,887303695062114436),(1571,10330424396851120906248),(1572,725166955476254736),(1573,1720435537305067551),(1574,1108007568822427798),(1575,122060220809351),(1576,7674777890300112208007),(1577,1004420928095117432),(1578,981897982156210240),(1579,210014304976975),(1580,1396146123806261255),(1581,53199119357155448965939336),(1582,52292277418492987725455495),(1583,118210990121107),(1584,170427993546777),(1585,968387732626989206),(1586,968361341193584760),(1587,25635987503),(1588,122060220833993),(1589,7379562373944026071057),(1590,1139542110049312935),(1591,9298127387684947132540),(1592,1261030437799796741),(1593,18858582120),(1594,139103791653037),(1595,980480551227314684194674253890),(1596,1139516820879220900),(1597,9482446177196128600118),(1598,1157493281471881280),(1599,6653437518338606477285825278181382),(1600,25636462686),(1601,210013029670971),(1602,135255903887561),(1603,99135754491495030974652441),(1604,1720568578212225056),(1605,108312969494662),(1606,1261048030589878297),(1607,99135754568056224505602065),(1608,596757224529198225083329691798),(1609,77380587593332632860598448),(1610,968378385771700374),(1611,9298118379385845235836),(1612,544992731664162838),(1613,31433842382078812738494472),(1614,3088713),(1615,9076653868811560337543),(1616,21542936680),(1617,4464580475937112850464),(1618,74356870862035935812698271),(1619,118210788319255),(1620,210013231112254),(1621,9335047883681737981980),(1622,8154420226473410658320),(1623,981897982156275784),(1624,65894390187793823386845316),(1625,1837530228068040750),(1626,14905446628855839596585),(1627,968391031162069127),(1628,1108018015055044783),(1629,981902380337037398),(1630,9445602263833748308143),(1631,257520848090832965900827885576),(1632,8855446076609772716231),(1633,702630269400129597),(1634,8191322758107928494200),(1635,968389382095954055),(1636,1724914395572043808),(1637,479136350120297425260912114396912823926816),(1638,3579091732647238639624),(1639,28991799358),(1640,63472786966907651102848931733105393708),(1641,76471531775120261001961494),(1642,227055459901495),(1643,2398355985746635202568),(1644,1139532215585316984),(1645,1139540462862303419),(1646,7933018794881413316728),(1647,2398355985748178763798),(1648,135802303979684),(1649,257515709381282286892631638024),(1650,1108016364646949030),(1651,1153060607526346940),(1652,119860592836685),(1653,1139548708260118648),(1654,77380144655278989489987729),(1655,25637544030),(1656,122060220317767),(1657,1085498916467212408),(1658,7933059317931673108508),(1659,1085487370991116408),(1660,76473450434699699634307231),(1661,1153060609002537147),(1662,292768063391211537),(1663,170428664832022),(1664,227053513662486),(1665,154485746229270),(1666,14942340134597927993410),(1667,14610298741271156064322),(1668,238048428613670),(1669,9076798001593969721415),(1670,9076798001593969074199),(1671,1108003719927218311),(1672,117110136160284),(1673,905298849701363728),(1674,15237879902978077622366),(1675,1080983771162443888),(1676,238047958655001),(1677,959376134184910982),(1678,9076766473647598149791),(1679,8560226109437932347527),(1680,5132058759699407531524040141357188),(1681,9076843028242515689606),(1682,15570903173),(1683,999917325649100932),(1684,495449291633688608),(1685,62870636662092569238446220),(1686,72845455265533977341075596),(1687,53198639737299335484866695),(1688,7895918079571503816727),(1689,11474343210751126437896),(1690,131957436063918),(1691,1396151622303997977),(1692,8560081976655523119113),(1693,12101960385859286540356),(1694,7674638256168252850309),(1695,74356059200793093166407842),(1696,138555311210687),(1697,981902380739747991),(1698,3088737),(1699,12986944728737324990481),(1700,12986944728737324933137),(1701,88859257722867340760375319),(1702,104465885880343),(1703,5192923324203904674261184871137439),(1704,9445746397715132653728),(1705,9445746389468392456351),(1706,9334957828188375687288),(1707,111225344855152483302244369),(1708,63778253305456582278062212),(1709,720663361822457991),(1710,87421443252359),(1711,279807698175895011507852148768),(1712,968361891083722887),(1713,8855337967673156640840),(1714,1139548159443697837),(1715,98967321780264),(1716,132506721886381),(1717,8855193826645483528232),(1718,6752265023136403062824),(1719,1108003720128938134),(1720,959366237707616296),(1721,74355948493304303493087272),(1722,995348850271567904),(1723,13577312603838974795817),(1724,56826646987983072070380302455355416580),(1725,58337681405932862709162129),(1726,120960574963913),(1727,99136086640974748669124625),(1728,7121303503347090104497),(1729,9445872506202488479932),(1730,67102393575606632236368007),(1731,100617462063261),(1732,9334921796642577686697),(1733,9076622340864584441991),(1734,864790644525629468),(1735,1540278906014588953),(1736,120960574963845),(1737,1261061226339966998),(1738,11806208971389683367967),(1739,1531277205324726301),(1740,436896996973273110),(1741,1044942877770449028),(1742,40878629223162319856368404501244403862),(1743,99516070952988),(1744,8855193845888011018268),(1745,824256600089026710),(1746,1108013064971018375),(1747,9445818456959444811977),(1748,905311496300576903),(1749,544997683828957251),(1750,1139548160853287132),(1751,1044949476652425412),(1752,1108016365787799753),(1753,905324141154082951),(1754,1153060606586691772),(1755,12101681149487780249668),(1756,13909313446075121041416),(1757,13577871053491303743536),(1758,1139534415481462938),(1759,66525352976425),(1760,118211594469526),(1761,1139543211977179324),(1762,9445872506202152771741),(1763,9445872513898734166173),(1764,1139528917520589001),(1765,7932955736241568268438),(1766,74357793419942941401956521),(1767,9335178530960543547549),(1768,1697904892972556313),(1769,9445872513899807908013),(1770,633883637721648075729028767897),(1771,1139534415078768836),(1772,139104396050596),(1773,1139548159443837116),(1774,9445746397715132317841),(1775,1108003719927685270),(1776,29319919527907518419558425),(1777,11806208975237504303121),(1778,1108007568553951367),(1779,999917328669073543),(1780,11806353092075787255839),(1781,8560244125485843644548),(1782,1108003719927357575),(1783,10330505461644010897425),(1784,129757943079113),(1785,188022998622275),(1786,1720428389808480311),(1787,118211795820694),(1788,1008928925903593630),(1789,74357129229057803783684231),(1790,9445746396615218036881),(1791,1153060607593439420),(1792,20871848040),(1793,968387732828315783),(1794,12986944728738600050713),(1795,1044945627622998151),(1796,138003609215111),(1797,9335065933273747693721),(1798,1013428127148531847),(1799,999917329071923353),(1800,77380144848956864553558185),(1801,9335178524913699397813),(1802,1396149423549374502),(1803,9445602263832808652945),(1804,1153060608667254995),(1805,1261055728110739464),(1806,1135039063399170237),(1807,135255903748135),(1808,1720437187109699665),(1809,111225344864159681416273961),(1810,9445872508950931742893),(1811,210014103412791),(1812,72845344589573134576918664),(1813,1540282755445891091),(1814,9076622340863510503487),(1815,9445818463007429746864),(1816,25234841721),(1817,89464347903039054343864345),(1818,227059285286982),(1819,14094465499934194139230),(1820,905316444572688534),(1821,1387137825308483613),(1822,1107986125795147926),(1823,75564874335441879278280851),(1824,7859249834636969386117),(1825,981901280825409620),(1826,556753465871342752221904209435695251767302),(1827,131957436039345),(1828,1044951675205615748),(1829,104465887019174),(1830,14610330274165867102252),(1831,262470492037476332793527459884),(1832,9335115478365394935976),(1833,8707908141820388114597),(1834,9076667379610442629270),(1835,76473265944715673285705885),(1836,206716307120201),(1837,981897982155882520),(1838,626473225859556014000868442271),(1839,1013429776953188487),(1840,1396163717401862169),(1841,1860034479021023257),(1842,1261024940040331286),(1843,96768366002309),(1844,12986944728737324982289),(1845,13289054377),(1846,188022998622230),(1847,227054990139423),(1848,3210026236890128318495),(1849,871613154688737920649167183904),(1850,9335065917328211706009),(1851,188022327074841),(1852,188022327271455),(1853,1139516820879220905),(1854,138553498476640),(1855,127555631202479),(1856,711654512695975969),(1857,1540282755446136851),(1858,1860087263565889630),(1859,9335178530961348853917),(1860,6124994650490130194503),(1861,3006791),(1862,13577312602188096593959),(1863,61147003104704681136571173945312116802),(1864,122060220211335),(1865,123709487833235),(1866,123709756727497),(1867,210014103625815),(1868,68010268423848631332905102),(1869,23576710133423741717233668),(1870,262472003526792244406432153644),(1871,1013429776952729733),(1872,1153060609606779053),(1873,10330568530181138620424),(1874,1585320401457225760),(1875,12876304794493026664514),(1876,8560253137630484152392),(1877,1540282755445940231),(1878,131953677680809),(1879,4564012633351515192303627992744078),(1880,1008926177124515936),(1881,262470492037476332790507159556),(1882,1000352269719158943043713048608),(1883,122060220588179),(1884,2292187139941215097370564656316460),(1885,7859258844035449143429),(1886,1044931881915957381),(1887,9445746396615688069273),(1888,1080974423769817238),(1889,8781695123063431332009),(1890,423386195876372505),(1891,864795044384989340),(1892,1108013066111729799),(1893,127557778612359),(1894,1648379043718479921),(1895,959381083329708165),(1896,135255902707751),(1897,93096733982835397384241205),(1898,1387144422915153961),(1899,9445602263833748168857),(1900,210013029621815),(1901,139101375668388),(1902,8215069155850231684807248299835396),(1903,59847953106111429574983815),(1904,15973408937),(1905,22065294554938933353095193),(1906,963883583378350217),(1907,210013029638203),(1908,135255904026759),(1909,34155733486834873878650888),(1910,9076870041593674252423),(1911,77380587593328782958895257),(1912,262470492037476336092599304198),(1913,9334903781686459678748),(1914,87971199082632),(1915,2292174757820739162940200808988716),(1916,14610330271413866733609),(1917,119988581118654520838250505),(1918,210014103412795),(1919,238045945315336),(1920,1139543210366369956),(1921,896324638614970502),(1922,8597088059192209932432),(1923,98967590600869),(1924,1540282755446349903),(1925,1261038134381191187),(1926,144294679154188313281223648958407906746374),(1927,871608923411475771952847912968),(1928,544975689837969433),(1929,77380587377136757713928349),(1930,17613609726801645310645872814238875652),(1931,1002816059063685929618766970886),(1932,99135754491495030840434713),(1933,8302034753246343725201),(1934,1157564208629153856),(1935,1932092072588951571),(1936,67705896988974545163960372),(1937,9482765963555997745204),(1938,1396163717401862163),(1939,8560158547195238596744),(1940,882804491333533748),(1941,981897982156111924),(1942,855784545857036423),(1943,111225344855152482161532969),(1944,77380587377125211902304409),(1945,1135026966690889852),(1946,188029843726358),(1947,981897982156013608),(1948,633901769099856297131759820824),(1949,869294245764472994),(1950,8855193843688987762712),(1951,77379554359464781218594973),(1952,14905446628856040955950),(1953,1720510313156362302),(1954,869295344336420894),(1955,13154820265),(1956,1540331689216819287),(1957,1085469776657326242),(1958,1261055726500159513),(1959,6420241645857945133211),(1960,103366375415977),(1961,860288145685758111),(1962,76472859994753809337565341),(1963,981897982155915292),(1964,12102005421855090442248),(1965,100616656568467),(1966,9298172442926566744188),(1967,869299743725289634),(1968,105009669398550),(1969,810730955048255540),(1970,869295345544487036),(1971,7416460411876467294344),(1972,77380587521253594587480223),(1973,1153060609405624508),(1974,76472859994756558921998496),(1975,100617462079638),(1976,9334876759546322518178),(1977,8264965591174996852832),(1978,210014304714799),(1979,626455392838612595821153370271),(1980,1139538261221646472),(1981,8302039248048468779060),(1982,77380144848943670346776751),(1983,1157557610485874752),(1984,13577312604388730609711),(1985,72541784865505680842326128),(1986,139104395755689),(1987,60452526669359389095264328),(1988,5192923322692747408753946417971360),(1989,824246153117728888),(1990,1108017465299157158),(1991,954863736786706567),(1992,127550798487591),(1993,139103791587497),(1994,8855247895680609230900),(1995,1108018015054979238),(1996,815238953997361272),(1997,9335137999111840972962),(1998,9445818456959310102673),(1999,8302039255746660786296),(2000,6235688627930359955576),(2001,436896996973273113),(2002,617059124479590416),(2003,752181411314696312),(2004,139104395534500),(2005,9445872497402972487837),(2006,67101913924231918769062030),(2007,1044943977080807590),(2008,995412079304810628),(2009,9335043396581295685741),(2010,9334957824339279626393),(2011,519970233481413762000324896781683858153478),(2012,423386195406536712),(2013,1044951675205755049),(2014,26296534932601183479791641),(2015,9334903780586948034588),(2016,12080291892),(2017,7600977380114030616696),(2018,34154847921516098097430545),(2019,11806425149670294937632),(2020,15680200880999730036744),(2021,824258248550875200),(2022,139104395632809),(2023,116561655701668),(2024,8265145769249046364316),(2025,626473529050466816409858285730),(2026,633901772974145481704836685876),(2027,13577744987886713667688),(2028,8302016732800856170616),(2029,74356280534697629862477956),(2030,9297983259302731743356),(2031,13577744987886713684072),(2032,824257147093155960),(2033,12987016787981905371153),(2034,8855261411980271149206),(2035,1531274456545173509),(2036,9445818456959310471328),(2037,1261055728781877273),(2038,9076622340864584392851),(2039,127555161366691),(2040,11806425167262682431505),(2041,4169401061503622692881),(2042,141302278127729),(2043,9482765930569507987520),(2044,1139534415615606904),(2045,1076480171736399992),(2046,626455997227676842106085097512),(2047,74357719520362363369078918),(2048,711634717661208601),(2049,596757223385373982377452494998),(2050,5192923329040788688461655579107484),(2051,77378373745326066140283042),(2052,5192923329041231288720035847413922),(2053,12987016787982039916561),(2054,139099563647088),(2055,9335097442525603242146),(2056,77380587498734498214191266),(2057,10921269685947455537160),(2058,72240955538811803695046806),(2059,99135754568056224505733137),(2060,28724551774),(2061,5192923329041194570875023077540002),(2062,4169401061502011777041),(2063,1107986125593821331),(2064,77380587377132908483698833),(2065,3468379716069353529366),(2066,47830836420633),(2067,1474645),(2068,70125335395027397794472072),(2069,5192923330552536312848889981362338),(2070,5192923331761461956805540697096351),(2071,6862963503626974257287),(2072,824250550828695672),(2073,702627519077785685),(2074,13490266245),(2075,9445602261084432228505),(2076,2821372338368011576764731191132988880773701789),(2077,127555631194287),(2078,77380587593311189900599458),(2079,104465886970003),(2080,1108018015055241417),(2081,9445818463007429484711),(2082,77380329338918900200177839),(2083,8264843959344669401113),(2084,1139540462795194525),(2085,130857454583847),(2086,8377402759253773450245642115334199),(2087,626473529050466816410596507810),(2088,549700692145365843807275499662),(2089,16175169700),(2090,62569327476830355533693064),(2091,9445746396615621025951),(2092,824253300681728150),(2093,31434469602905265302347793),(2094,1153060609606656157),(2095,262470492037476332793661743148),(2096,589387837002604726374200388362633438445574),(2097,423386196480303111),(2098,10330361346455935041543),(2099,29319919473868721608794137),(2100,1950094376336465961),(2101,34155733495842075348115481),(2102,609139043437837106785461657774),(2103,129755526963373),(2104,111225344837133135849709616),(2105,122105677222655503727239217),(2106,1265559328208117785),(2107,9445872500151751557277),(2108,1139523419156750481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2600730,get4 s2600730 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2600730 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x296072855f0a4d 0xdba072c80b1e5d 0x2961918711014a 0x41dc14a86d50141) (w 0x3ffa050c6ab1b46 0x149e05d80b705ae 0x32122afc02b1889 0x4e45954c458d7a)) (q (w 0x114631584509657 0x3bba642c6f11925 0x18746bb4c938de2 0x3bbe10a8f1a9aef) (w 0x32e25c4c6f11711 0x18ac8204cb98d7e 0xfae1f58d809e37 0x3ca2096c86b0259))) (q (q (w 0x101c74d4d818d9a 0x2dd61138b749d37 0x2f3205ec00b0179 0x101420b4bcd8c3e) (w 0x105e2038ef0880b 0x375205cc00b0171 0x18ec3234dd583fe 0x3bc637990088c8f)) (q (w 0x149a794c629201d 0x1aac56d42cf859e 0x1ec627087b08a4f 0x60256dc62d1921) (w 0x10cc78647038e06 0x2bd66408af49923 0x3db2145cc2b0515 0x7dc62e4c2b8736)))) (q (q (q (w 0x2e624580b898bb 0x3242786c6f51ed1 0xe545984c91880e 0x3da60368e1a9663) (w 0x354a7b6c9d713c1 0x1947594d538402 0x1b1c7cd4fff89ce 0xe547cdc6e10dca)) (q (w 0x1b1c7c98294a013 0x1f5455b500f9662 0x1a40b35041905e 0x1afc6ce507b83d6) (w 0x1aac1ab4d9d84ae 0x170c7cf507d8d46 0x70c05d8fc29f3f 0x3a1c32c8f9f038e))) (q (q (w 0x403c12783d320fa 0xdf444e859703f6 0x2cca743c8f506e2 0x3b847358adb09a2) (w 0x3d4c052829495b7 0x368c63a8ac9209e 0x1894599c31d0d7e 0x16f447a85290a6a)) (q (w 0x3043ca88bf128a 0xdfc83087f69f87 0xa52807c1ef1476 0x6fc0be90619b46) (w 0x23d483c882b016a 0x41fe5c581f7063a 0xa5c83f906b1315 0xeec807889d0716))))) (q (q (q (q (w 0xfa442b83af06b2 0xbb480e863f07ce 0x4447e189bf0dfe 0x418c4f488bf0216) (w 0x1b3443e81ef0f2a 0xcac1ec8977136e 0x26bc2d789450b7a 0x18c4513463f8182)) (q (w 0x1fac0858e84944f 0x15bc0f48a3b1792 0x16bc2de80f1113a 0x113c11b4bc98182) (w 0x8de48985bd0d9a 0x14a4742c2391f9d 0x18fc48982370b7a 0x8de4a289af1792))) (q (q (w 0x22fc44e86cd12dd 0x18fe43e81d703c2 0x2b2467d8c750529 0x193c31886970596) (w 0x16f447a850d1712 0x244a4b7c2370de2 0x39c8184bc9991a 0x1afc5648353181a)) (q (w 0x23d429d810b1ede 0x3e2c5994f6f863a 0x22fc82982410c4a 0x23d429485350f2a) (w 0x193c4a285bd0182 0x8f45f64b3390fa 0x3f0e18e8bc7066e 0x19c434e8a7517ed)))) (q (q (q (w 0x10b4415860309f6 0x2fb44f185950b0a 0x3f0c5648393074a 0x193c59980f51092) (w 0x23d429486f112de 0x25be11b89450b7a 0x292599c6651d35 0x2b247a982950d8e)) (q (w 0x189c18e8da318ea 0x3d4c5f28aee814b 0x2946128f8a95df 0x14d43ca88bf0c4e) (w 0x16f406088f50a52 0x294a052c87d128a 0x42c3cf8a53848a 0xbb44f4873716de))) (q (q (w 0x1afc74289131792 0x2f964c5831d0a52 0xa7c71184e71d39 0xfa41d983bb0dce) (w 0x326c405879f07ce 0x1b430f87350e6e 0x26dc4898bc905da 0x233c564429f92ee)) (q (w 0x16fc45f829f1ea2 0xc7406088f517ca 0x25bc4df85bd128a 0x25be052898b10fa) (w 0x12841ab81bb0bd9 0x180c4bc842d04be 0x3ac0d6823d01f6 0x1b1c36a80a1052a)))))) (q (q (q (q (q (w 0x1afc6d18b3120ee 0xc7447a8fb90216 0x75c45f81cb0a52 0x244c03682370b2e) (w 0x78444e83a71ea2 0x16f44a280c112de 0x28643e80a51316 0x397459880b30389)) (q (w 0x142441586c502fe 0x2842d285ed09fa 0x22fc44e88570b2e 0x72c0eb81e103d6) (w 0x30447a887d12de 0x28611b89450b7a 0x39c052c25f0819 0x212429383530d5e))) (q (q (w 0x2b5441886bf01ea 0x28418e88f51ede 0x36124b7c5bd128a 0x39c4bc823d1ea6) (w 0x2fd45648337181a 0x16fc45f81390402 0x8dc050896f0b4a 0x16f447a8945063a)) (q (w 0x304481887c8143 0x18fc7b642378142 0x36644d783b90b7a 0x284060887d023a) (w 0x110c12e8fae8c7f 0x309463a89790632 0x22740758be70c4e 0x3ef442b81e10a1e)))) (q (q (q (w 0xf6448982ed19fa 0x26bc3ca88bf0772 0x30431f89bf1b32 0x28443e811d0b7a) (w 0x4741dc8f6c8c7f 0x334c6aa863e9207 0x2842de887d023a 0x25be745866a8c7f)) (q (w 0x3bbc14782c91741 0x9c06482a70632 0x3d44bc80ad019e 0x804044850f01ce) (w 0x215c83c882a8633 0x9143d0887908a2 0x41245228ac31066 0x3ed448983b9074e))) (q (q (w 0x28431f88f50b7a 0x21e606085af0c9e 0x21e444e87f31475 0x1fce05080c10b5e) (w 0x1fcc4d786f11e71 0x28431f8159089e 0x41e480a882a8fe7 0x10bc44e86131716)) (q (w 0x28bc29c8a3b0c4e 0x20bc41882450faa 0x215c0fe8a451586 0x16bc6cc8ff30216) (w 0x22fc1dc89af0dfe 0x16f43f989bf13ee 0x3041ec83390c7e 0x140425a41fd8142))))) (q (q (q (q (w 0x4c32c841d0b2a 0x110c0538979017a 0x184c63a8d250876 0x1bac12286630c4e) (w 0x1e5c4e989f1067e 0xc6442b81e507ce 0x26fc17683d90772 0x80447a8fb51226)) (q (w 0x7f47cc80f1113a 0x18fc3f989f7117e 0x2f606080a10b7a 0x20c45178a3b1b3d) (w 0x16bc11b85bd148a 0x7f606080a1135e 0x36d434b866f1591 0x17f4120842d0a0e))) (q (q (w 0x193c378862520a6 0x23d429489bf0633 0x18fe0fe80bd0b7a 0x1c34139835b12ad) (w 0x105439584530f7a 0x6446cf44538a56 0xf8c29c84530a5a 0x1d9c51187d507ce)) (q (w 0x20b441782470f42 0x291456181231066 0x26dc11b89f50492 0x2841dc85bd12ee) (w 0x187c06082ed1732 0x8de05e898b0c7e 0xf9c1f181910515 0x202c3cb82498a5a)))) (q (q (q (w 0x1e1c3c589d31446 0x11747ff84608517 0x203c12444538c3e 0x1ecc3dc87a11446) (w 0x14dc39584530f76 0xbb430f81230256 0x6341ad81768493 0xf8c3b680d70e7a)) (q (w 0x1e5c208872b07ce 0x2c8c3c689d30516 0x8dc2dc82490682 0x1b3430f82ed1732) (w 0x17541dc8977136e 0x30431f89f703fa 0x2bac05e898b0142 0x2f60c2836e8143))) (q (q (w 0x1cba060c1e102c1 0x20f40b740d7875a 0x2c6c301846b0846 0xf1c7af8a750cb6) (w 0x216a0fec40107f6 0xe2a11bc1e903de 0x2d5c7f842499dce 0x4152145c1f109e2)) (q (w 0x7ec2f8436f816a 0x114e3338a80878f 0x17c2235cfad15a5 0x20aa295c1fb1f3e) (w 0x28743ae45f189fa 0x1cae405878a8c7f 0x1db6485861d1359 0x1e1e5658d6b1ac5))))))) (q (q (q (q (q (q (w 0x1bba3c5cbd11189 0x16bc55b848d1f22 0x123640a89f113a2 0x1ece23384a10859) (w 0x1eee2c285c30bdd 0x1232050c6b30141 0x1a8c7cb47bd8772 0x20b672990528fe7)) (q (w 0x258243cc4430815 0x10bc30a49578402 0x27d635f89d1156e 0x2adc29d803d0259) (w 0x20544e885af0f7a 0x20f453e8ada825b 0x2b246208294907b 0x29f616a8eac9477))) (q (q (w 0x16bc22c845b14b9 0x27443fb8e7288b7 0x116c0b3872f0e72 0x114c3b7445b8b5e) (w 0x4444f444538522 0xdcc1bd845294bb 0x1d3e3d6874e95a7 0x14ea569d07315a5)) (q (w 0x2c8e3a78aeb8236 0x178c2718e9b0a71 0x2e2e7ba8e9c96af 0x9325ccc06d12fd) (w 0xb42ee4037806e 0x20ca5d0c41f1566 0x1c34374829120d2 0x7bc2d78a5d1502)))) (q (q (q (w 0x166030805905da 0x1fdc76a8e971995 0x1cbc39c8a7713e2 0x59c1d983bb0e62) (w 0x1662d780591502 0x1bbc75284df20bd 0x27c42d78e9720ce 0x59c39c87f70e5e)) (q (w 0x1625e8c1ef00da 0x20aa02cc2ed03de 0x10ec36387110a3a 0x23d4556860f052a) (w 0x2acc15783610d7e 0x2f96313841f0bfa 0x26fc5f2866300b1 0x189c20f85fd0c9e))) (q (q (w 0x2844cc8977136e 0x2f4457c906680b3 0x18943278b8f0b5e 0x324257cc977136e) (w 0x3c3c8338e8d0aa2 0x2c3c2758b6f177e 0x2be44df82ed0c3e 0x1edc40587f71daa)) (q (w 0x1cc439a873914ee 0x1644c5806d02ce 0x1664a289b703de 0x370a2a8c6271741) (w 0x2be6312864f105a 0xebc1a6829f1859 0x9144e8879f07ce 0x2f245b7872f0e6e))))) (q (q (q (q (w 0x139c5c5429f85da 0xf6c31f853708c6 0x3b54196816306e6 0x29dc4f887370f72) (w 0x9cc3af875d0eca 0xf6e30f82ed00da 0x23d482c80fd1f15 0x18fe27e85ec8a6f)) (q (w 0x180c2128f9f1056 0x14dc32d83a92092 0x215c44e83db0452 0x75c0f581e1117e) (w 0x2be44df829f0396 0x26bc2c885511316 0x26644bb89b700b2 0x3cda02cc9450142))) (q (q (w 0x244a14fc5890b32 0x16643e892d00b2 0x29c21edcb090bc5 0x220229bc7390fee) (w 0x167465688832042 0x408445b475d8d9a 0x239c0ef81cd10a2 0x1d961aa81608ebf)) (q (w 0x41b469a8b8f1885 0x29c6143865b013a 0x1a7a584c59d1b89 0x10946794b8b8cde) (w 0x17f45c7869913ca 0x3c4a5d0c6250c9e 0x2e844df4bd1862a 0x3225d0c0a11332)))) (q (q (q (w 0x178c26e84710fc6 0x198c01180291432 0x107c5f28ab30bba 0x13ac66647e38c4e) (w 0x3d7c4104a1980da 0xabc1018b7d17cb 0x2acc3f185dd0bfa 0x28644c58627083e)) (q (w 0x23d429a901d10ae 0x21f448980a11332 0x2e865d086770b5e 0x1b841fe86c7185d) (w 0x22741e6859d0742 0x7640f681e3117e 0x2844cc8ba10396 0x2df44104ba190fa))) (q (q (w 0xfcc2ee85fd055e 0x189c20f8ab30406 0x14d450c898b0fc6 0x407442b80a11332) (w 0x1bcc4df89131fee 0x1644ad89451742 0xb452347e390fa 0x97c538861096fb)) (q (w 0x2df47c589791042 0x29c607685510d7e 0x1b8c35685f70a65 0x25e412f907d06ae) (w 0x3b453880fd1f16 0x22741e6859d0742 0x72c0ec81e3117e 0x26fc80e88570fc6)))))) (q (q (q (q (q (w 0x14d45d086f31fee 0x244c43e80a11332 0x251435f805912b6 0x30041fa8b8a8fc7) (w 0x1434528862b2056 0x29c637a85910d7e 0x2844cc859115f1 0x215c5088dfc95f3)) (q (w 0x5844c58067022e 0x26bc4898bc902ce 0x2e8c7cf85ee9743 0x26bc37a8a11117e) (w 0x16445d04bc992b6 0x26bc37a80a11332 0xbf45374ba192b6 0x19143014bed87fa))) (q (q (w 0x1a345fac40f0452 0xbbc2778bcd1936 0x26ba5e6c61f00da 0x2fde47a895b12fa) (w 0x202c3db8bcd10ae 0x2e842a8898b0e6a 0x26644898af9137e 0x215a57cc9af0142)) (q (w 0x2f242fa81d50a1e 0x256c4d786f50b22 0x131c4154ba18396 0xb2c362852b0c2e) (w 0xff4370865904b6 0x22741d082a31f56 0xf345fb885703be 0x164435f88f5117e)))) (q (q (q (w 0x72c4ad89af0dea 0x2fb2151c0a11332 0x22741d08fab0796 0xa8c0ea81cd10ae) (w 0x1bd42c8894511ea 0x26640e5895b135e 0x25143f18af90142 0x149a02cc05910fa)) (q (w 0x1ad448b41d58b5e 0x248420f891e8547 0x284295c6b51b02 0x1ad448c47e39e22) (w 0x4442d78b5695f3 0x243c0b3816100c2 0x207439c89d1145e 0x1874361881f102a))) (q (q (w 0x3b123f1cf110fc6 0x1f8c02c45b18b62 0x2d5e22b8ab68fc7 0x1f8e02c87e31acd) (w 0x3eac12d83d3186d 0x1b0c2ce881513a2 0x23440c088ab163a 0x7640f780a1129e)) (q (w 0x220c2ce87c88303 0x2fde0088007001a 0x2ed6600825b1769 0xe841fe8b3b182d) (w 0x2cee1e6884d1126 0x32ac0508bf70eba 0x237c59d475d8142 0x30b61d08bec9677))))) (q (q (q (q (w 0xff2620c8551136 0x310e1d0900905fe 0x20dc5f683151769 0xc561e68c411886) (w 0x23c44418bd11025 0xc540088007001a 0x16bc5964315879a 0x1b84165825b0d56)) (q (w 0x221a5dac3fd14de 0x2ed41d08bd18d6a 0x154403688da976b 0x8941ab810b02c6) (w 0x1ce44e88bb5044e 0x1874361881f102a 0x2841e68b3b062a 0x1ad445343158d7e))) (q (q (w 0x6043ae83151677 0x78c0f681d90396 0xf342ce8c2c8303 0x23fc452883f110a) (w 0x2840c088c5120e 0x7b40ec81ef0396 0x3bcc5d9418183c6 0x24c446688a91086)) (q (w 0x7640f681e30302 0x60602c87e303de 0xc56361861d0a55 0x2843aec6b51241) (w 0x89c1128352976b 0x31060f78af8985b 0xc5636186210629 0x5f40d18c170199)))) (q (q (q (w 0x2d42ed81bf09ba 0x16344268e430b5e 0x158c2ce8bf70b3e 0x41c41041a38142) (w 0x3b9c4d041078c4e 0x127420c49a1865a 0x25fc3d288e9181e 0x268411681070e02)) (q (w 0x24844cb861d0b5e 0x1d9c37989631326 0x1ee440a89f10e2e 0x44440f8739121e) (w 0xf3408581a302b6 0x28418a881d145e 0x7b40f181811882 0x41e02c87e30396))) (q (q (w 0x1c0635a8551123d 0x292487c6b51255 0x3f43568357044a 0x243c607840f0a66) (w 0x41c07687010c42 0x72c085815b0346 0x1bcc35f81e303da 0xc5440e8a2f0f72)) (q (w 0x1f8c62083cd0142 0x274473680590302 0x1640508315102a 0x41e0f18bd0814b) (w 0x16408380a51675 0x1646b387e303b2 0xa52052c0590546 0x1ad4432410784b6)))))))) (q (q (q (q (q (q (q (w 0x29602c80a502b7 0xa441f2907307cd 0x68e35a80588303 0x3f541f382ed1e45) (w 0x210438682050522 0x1ce40b3806700c2 0x207c48f82970f42 0x229c18a8f1120b2)) (q (w 0x249c48d8919124a 0x46c61681a311f6 0x28408581170222 0x1c0635f8059014a) (w 0xa8a18ac3151acd 0x207c39c81610e02 0x1c060508059062a 0x97c1a986ab1661))) (q (q (w 0xa1c07680fd101a 0x7842c89059110e 0x248448c8925114e 0x42c08b8c2d0346) (w 0x1afc38080a1014a 0x246e50585ec8fc7 0x247c42085910a1e 0x19c0d18921124a)) (q (w 0x2943f1816300da 0x20544e8881f0e72 0x72c0508059062a 0xa8c02c8d670e02) (w 0x2d40e341a380b2 0x390a3f1c5c90e03 0x2aca4d0c5850b2a 0x13240674a0b8c4e)))) (q (q (q (w 0x180a598c0b5038e 0x41f259dc659084a 0xff43708a6f04b6 0x310635a892497a3) (w 0x41f2052c059014a 0x2f463708bd1044a 0x368c7578fd5059d 0xf345e883a11802)) (q (w 0x14d40858117114e 0x232437a85910d7e 0x247c6fe8840859f 0xb3c0b1806d00ce) (w 0x359c37a85910d6a 0x28418a881f0e72 0x22940338838859f 0x8640b38161022e))) (q (q (w 0x29416781cb040e 0xc5440f8739176a 0x2960d180a100b2 0x68e1fd90110801) (w 0x56c02c80a50545 0x1f6429c405980b2 0x3b842178663014b 0x20aa167c5af1cd6)) (q (w 0x1623ecc5890b32 0x2ed64a289af059e 0x95c801850d152d 0x1b1451f882a97a3) (w 0x27b41d54c438d52 0x1ab419188d3147e 0x1b741598f5306ae 0x1afc82b8c430dc2))))) (q (q (q (q (w 0x27b62c888f504ae 0x1b7464284fb19d5 0x400c1598307152e 0x23d412b86bf2056) (w 0x234c6d18b96947f 0x1afc37086ab0c22 0x3e7c6ce4c4384ae 0x266419682291676)) (q (w 0x28408b88bf0216 0x18c17489409923 0x1e640b383e907ca 0x25063c08a770e6e) (w 0x3242655c2051b39 0x4444bb89b71282 0x2a5442b82050236 0x250608b88bf137e))) (q (q (w 0xe5404f82f91a55 0x250417cc1e1113a 0x8146558f9f0a12 0x310c1b88a9510ae) (w 0x27b44c58a3f137e 0x256c4cc859111ea 0x45c45f810b125a 0x369a648c6290142)) (q (w 0x40120dbca51036e 0x40ac51f81b72072 0x164447a86bf0a6a 0x3e2a51fc0a11332) (w 0x27a24f6c9ed206a 0x16947cf850905f2 0x2a5442b82051956 0x164447a8c4306e2)))) (q (q (q (w 0xbe605089bf1332 0x230e12b86bf1185 0x262c17c8a518292 0x256c29a8a3f13da) (w 0x18a464880a11332 0xbe64ad8795117e 0xc944698d9110f1 0x23d42c88fe50d5a)) (q (w 0x147421d8fd893db 0x2146c8847308ee 0x16444f68f8b0842 0x230a210c0a11332) (w 0x3a1c49649ed8006 0x17a4479906c947f 0x1cc7a98aef0fc6 0x3b44f6897918ba))) (q (q (w 0x81437888f50d7e 0x22740f0894093db 0x28fc54a885713da 0x26fc4cc85350216) (w 0x24b437884211316 0x294451f49418142 0x27a42d28d9c947f 0x14d44f6889d03c2)) (q (w 0x2a5442b82051332 0x2844c586f1137e 0x10844a08a3f14a2 0x10864ad86f10a6a) (w 0x10824a0cfc90e69 0x256c17c90010c52 0xbe602c8bb5128a 0x3e2c1918a4d1ccd)))))) (q (q (q (q (q (w 0x1afc1e68c05069e 0x1a82210c8f504ae 0x23824f6c3111de2 0x13c44c588571a26) (w 0x13744f689bf09d6 0x23d412b82631546 0x22c03988c291c3 0xe841c8821b1e4e)) (q (w 0x23d412b897511c2 0x238629a8421135e 0x9fc27584f11f49 0x1bcc46e89bf1546) (w 0x95c35f826311c2 0x76431489af11ea 0x26bc21088bf022e 0x23765388ada8843))) (q (q (w 0x1b843558dcd0c21 0x3f82470c2570d7e 0x29fc1a78ebd0086 0x30041f683f51e4e) (w 0x1afc46e88e10722 0x1bd44ba859104ae 0x1a40af48dd91ea 0x73446e862f1316)) (q (w 0x22fc42b81170b7e 0x3d54786897d113a 0x14d447a89990842 0x16417c89450142) (w 0x16242cc8f5682bf 0x10864fa87ea85f3 0x7840608a3907c9 0x59c16d8d3891bb)))) (q (q (q (w 0x413c4f148e187d2 0x178c2b184dd152e 0x7bc2d7842114be 0x1afc35a88c9124a) (w 0x15024f6caf904ae 0x310c469810b085e 0x16bc2108a5f0ac6 0x7bc2d888a704ae)) (q (w 0x1a0c4fa8b408a83 0x10842d785e30d86 0x28e617482908d07 0x27441f483e51646) (w 0x1a0c40f88150f42 0x16bc21085e309d6 0x15041b8868383de 0x1ad449389251256))) (q (q (w 0x150657c89ed04ae 0x284361845b0a55 0x27b44fa881493db 0x19dc35a892503de) (w 0x8ec52349ed84ae 0x5240a1880d147f 0x15044f686fe94a3 0x57c57c805902be)) (q (w 0x16442cb88928a83 0x234e20588d293db 0x2102538ca7d1dc1 0x247c54b907b0a26) (w 0x232412b8bd12006 0x40e44434a7d8de2 0x29f408581b70182 0x232435f86f12056))))) (q (q (q (q (w 0x6840df41b78b22 0x3d4c6d189df05ae 0x95c0fd83a9072a 0xc8c15582948343) (w 0x3b1c0f088dd11c2 0x310c1b881a1110e 0x164446482570d7e 0x6842f48d9c8343)) (q (w 0x21043d0820511e6 0x3b9472c907b103e 0x3f943568d7d123e 0x6dc528892b1d5a) (w 0x3b8473584d10b22 0x39646be891e8343 0x400c7f2892b0d5a 0x274440e853d0216))) (q (q (w 0x10bc0d0872f0e6e 0x95c29a8e6b1f26 0x1ad449085911192 0x3cd473541a18142) (w 0x45c7f5872f13a2 0x68635a81a1114e 0x402418985131715 0x68457c41b78de2)) (q (w 0x6862a0805902be 0xdd41bf863907cd 0x1e841ab88dd075e 0x1ce4060810b03c2) (w 0xdd41bf876e8557 0xf9451c83e88a83 0x15562dc85548bd3 0x18e61bb83830edd)))) (q (q (q (w 0x68602c86290341 0x2a6225dc4bb16e9 0x45c0b0872f0b7e 0x72c78686b5114e) (w 0x249251cc6f512ea 0x12ec51c86b5059e 0x16429a86bf0342 0xa0c7a0405982be)) (q (w 0x1d3c0c0c1810bd2 0x16415141a18b5e 0x5246d1405982be 0x198c5d5853882bf) (w 0x56a167c6ef0507 0x16602c887d00b2 0xd147928fb71c35 0x1e3c39c89f10866))) (q (q (w 0x396440f88151ba2 0x12ee08e8339104e 0x41ec44381b71081 0x27b431688c90182) (w 0x1cbc6c980c1124a 0xee425d892b1cc6 0x47405086b51232 0x143c23b41b784c6)) (q (w 0x7ac4928841083e 0x386c0b08d9300ae 0xee43178e630e5e 0x1ad44908919123e) (w 0x16405081b7023a 0x140018154836f 0x14247bd80a9038e 0x300405988f3018e))))))) (q (q (q (q (q (q (w 0x23245f683a1073e 0x5562c886f5061e 0x554479ce6d1249 0x229c4208e63075e) (w 0x39e402b80690396 0x1ce44e88e1b02c2 0xce429a881f102a 0x1ad449081b7023a)) (q (w 0x339a0aac0a100b2 0x19b43378c3f1802 0x1094379831113fa 0x39646c0892b1f52) (w 0x24840aa88c90d9a 0x5560db80a10d6a 0x229c47986f51fa9 0x27440b08e790396))) (q (q (w 0x47440f88150e72 0x147c6e3810291e7 0x1bd42c88d7d0d52 0x110c076880c93fb) (w 0x78c33188870c26 0x1ce441881610dd2 0x2b5c3ed8ad5048a 0x27f449285af0a76)) (q (w 0x24840db811d206a 0x1ad448f862f0142 0x34020aac15500b2 0x23cc48f41b7823a) (w 0x3da40db86b51232 0x205439c86b511f6 0x2840aa8315103e 0x3b44bc415580b2)))) (q (q (q (w 0x10bc51f861304b2 0x2274375853d0cc6 0x1e3c56a88330c52 0x33fc06083b90f1a) (w 0x256c02c811d02aa 0x13f472148f382aa 0x554479899893fb 0x33fc4ad48f38142)) (q (w 0x474479872f13a6 0xfa2479c15500b2 0x28e61bd832d0532 0x342528c5af07a9) (w 0x1b1415a865f0be2 0x2fb46c186e1140e 0x17c62c888f50dea 0x197e114862904f5))) (q (q (w 0xe7c1c8832d0096 0x1e3c6674a7d86e2 0xebc45f8e610b7e 0x23d437a8bed0be2) (w 0x17c605089990b22 0x8bc0e281711e3d 0xd0c2d28a070166 0x3d344e983d5117e)) (q (w 0x227415c87790f02 0xe841cf8c0114fa 0x23d442b830f0be2 0x15c1318339104e) (w 0x4740b081cb02c6 0x58c02d806300d2 0x3c3445f43d5823a 0xf5439789d11cf2))))) (q (q (q (q (w 0xf1473143d591ea 0x2e840b08bc90e5e 0x26642c883d51316 0xf64050811d0baa) (w 0xb647a781c487ab 0x1dda2f8c4cb0992 0xa6c17986230f56 0x1a24342832d0572)) (q (w 0x202411486630cea 0x294413d86130ef2 0x113c31784430c8a 0x17c400785152092) (w 0x27c26e86f3137e 0x281c06380cf1f12 0x25e412c8c5d015a 0x167407e80ed061e))) (q (q (w 0x227442b88bf0742 0x72c0f181ed03b2 0x4740b1816100ae 0x266447a83d904c6) (w 0x17c61ea89af0142 0x17c4311ca510e5d 0x55447983d5135e 0xf560aa892d00b2)) (q (w 0x3da42f8c5511315 0x26643c687370c5f 0x33fc3bbc9130142 0x340c6c947ab823a) (w 0x1643d5895a9013 0x262a3d5c3d502aa 0x1edc4058551179a 0x77c4df81630e6a)))) (q (q (q (w 0x2274617830b00ce 0x68c1ff83a10722 0x39841d783c51422 0x244c1ec811d0eee) (w 0x26642c886f50baa 0x18ba3bbc8f50142 0x244c3bb89af0c46 0xf540aa80a11332)) (q (w 0x363a02cc7ab00b2 0x18b43de4155885e 0xfc29f43d58dfe 0x21f2317c12b0686) (w 0x16602c88650d6a 0x1dde67f8d4b1555 0x3d0a3d5c6730c2d 0x1ad44d748f38d46))) (q (q (w 0x1aac6778b2c94fb 0x2a5e4e889f115b2 0x102256cc6b51139 0x1094249800f0026) (w 0x1ad44cc4aef8856 0x2d0612d8faa965b 0x14e25bac1ef0d29 0x8440d14b8b880e)) (q (w 0x39642758be09757 0x2f2608d9064976b 0x20525e6c11d1cd9 0x47472c8bd19a02) (w 0x876115821c97c3 0x2eae1d086f51755 0x37ba621c8990fd5 0xdd42294c9183d6)))))) (q (q (q (q (q (w 0x114e2f482ed06fe 0x592655c3cf17d9 0x209c10e4ccb8e5e 0x474509421d8672) (w 0x39646a28bbe9427 0x16e62dc853a977f 0x1d5e3b587570eed 0x1a34345864b1c99)) (q (w 0x192e3e08ef909ce 0x31da3bbceab0e0d 0x31de75285e31872 0xee42d789d32099) (w 0x334e2b98a62999f 0x290627582ed1481 0x1ad44248a710699 0x357442b4ce784ae))) (q (q (w 0x25e40e881e5117e 0x1462675c0f701d2 0x80405c85ed1aba 0x3cc2d285bf117e) (w 0x3dc07489790b22 0x33bc14186e899df 0x29dc19682291676 0x1e5c3cc89d113e2)) (q (w 0x97c1768ceb07d2 0x1afc35a89791226 0x3dc1be8ce7089e 0x1ad44df428381d2) (w 0x3cc56c828319d7 0x339c35a85f08507 0x16407b8a7d0506 0xbb4178883e8507)))) (q (q (q (w 0x2b660998f5a8be3 0x1bd46018c010345 0x2b742248aee99cf 0x85c6734cef8d8a) (w 0x164435a88f512b6 0x33cc35a884899e7 0xa0e02c828301ee 0x169470585bf1155)) (q (w 0xa0e1418a7c9093 0x16fc1de81d11491 0x15c0388b9099e7 0x8544088cf29723) (w 0x2e44502816f114e 0x1ee45468dd7081e 0x24b430d8e59103a 0x97c0508a4b1256))) (q (q (w 0x16407480f7101a 0x247c76085509023 0x2a0c67348119022 0x232402c88111232) (w 0x204614189250b22 0xa0c40880f712d1 0x2b4064428380b2 0xcb416d865e9023)) (q (w 0x197e3d0871707c6 0x3e824b4c3bd0d29 0x1f6c73c4a8d8102 0x1dc502865f117e) (w 0x17b232fc3b904b2 0x169459d80b90a32 0x28144f88a4500f2 0x1e5c11482011aba))))) (q (q (q (q (w 0xf841f18a35117e 0xdf432f891305da 0x25144bc889d0772 0x3dc07986b5137e) (w 0x164141859101d2 0x28d605780c68cbf 0x27ba5c8c6f50345 0x3e7c45f89ef878a)) (q (w 0x382c2fa8bb90b4a 0x256c4a282170dea 0x1642c882830d6a 0x794603465f8cbe) (w 0x1dc42085f1062a 0x292c495816f1aba 0x3a407b880d0142 0x2aec45383b900b2))) (q (q (w 0x229c100892d122e 0xc5648b80591576 0x2bc12e80711d11 0x300428c89eb0a7e) (w 0x1b846be83c50252 0x3dec362851d114e 0x23dc5dc85a51e56 0x2a0c37a8e0b0bea)) (q (w 0x3dc40683151232 0x232402c859101d2 0xc56141865f122e 0xeda2f8c6b512f1) (w 0x251444e88bf06fa 0x3cc2f881370d6a 0x16408580e901ee 0x1284265800e8cbf)))) (q (q (q (w 0xc54141865e980f 0x25145ce88be8cbf 0x17c409b88490d6a 0x42c2c880e901ee) (w 0xc5402c82830cbe 0x4dc07b880c8cbf 0x212655d88a70262 0x14645fe82fd07fd)) (q (w 0x35f460080a902d6 0x55c3708ea101e6 0x3cac7bd86c50a3a 0x382c2fa88f71772) (w 0x212448c8a830dea 0xc5432f88c9122e 0xa0c02c85350b22 0x5ae0958c5882af))) (q (q (w 0x55c141ca7d1249 0x3c00488d282af 0x23dc4f285070926 0x18b437885910bea) (w 0xd7c0b6431595b2 0x18b412b83152056 0x5b635f86f10b22 0x124c20684091bad)) (q (w 0x141c00780090026 0x16442fa88f713ca 0xdf473843158de2 0x256c45f889d077a) (w 0x80410b81cb0d6a 0x1640ab83150416 0x197e3b88cb286bf 0x1b94363865717ad))))))))) (q (q (q (q (q (q (q (q (w 0xd7c53e48498dc2 0xbac0b688fa86bf 0x14d455d8cf3122e 0x229c10a88411192) (w 0xc5410588870402 0x249418a8a8300b2 0x55e02c815706be 0x55c0b6cb2d1241)) (q (w 0x1b1c830435f8142 0x1b94370865b0d56 0x29f6313847291a7 0x224420f80890876) (w 0x234c2b182f911d2 0x220c41b88810272 0x2a5c1128b409507 0x16bc541859d0dc2))) (q (q (w 0x10041668c009507 0x18c42fe4a9787fe 0x2cb63278ad9883e 0x2d062c4851d0a65) (w 0xfe25cec4c90d39 0x135c2e74bd78622 0x408a2e7c1c3037e 0x6aa62cc87d022e)) (q (w 0x18944164cb383fe 0x7e44244ce78c9e 0x2abc0e348498b3a 0x2abe0598b31037e) (w 0xcda681c11d15e1 0x14c430142338466 0x8ca695c23d1a4b 0x2f5c8168a070d56)))) (q (q (q (w 0x21b25ebc39b0622 0x1a44c5486d93a6 0x240814d3990ae 0x59a6a5c6590026) (w 0x1dec0b349419282 0x35562ce8dc68ef7 0x278c7c286c515dd 0x35ae10b83149ac7)) (q (w 0x180a6c2c6a90a65 0xc2c7be4d999e0e 0x1a626cec3911802 0x239c14a86710c4a) (w 0x16647588d25047a 0x40f467d8a5b0d8a 0x193c473839b178e 0x1a7427f88509b3f))) (q (q (w 0x3e6a6d3c2db05d6 0x16647584dc59802 0x22b414a4dcd8b12 0x193c3638f931e96) (w 0x77c6f748ad8c66 0x89c1cd83369bdf 0x22b46b14e4d8446 0x28d60388a349ca7)) (q (w 0x85c47b4e61891e 0x97422486169ccf 0x1aac19b425d8ce6 0x39c61cd8a670472) (w 0x40a739c4f50bd5 0x28d42044e8581b2 0x30042af80e905fa 0x1b847508d551b22))))) (q (q (q (q (w 0x20ac362851d1682 0x399c2fa8bb90a32 0x28d647a8591042e 0x15f262ccc591139) (w 0x1aa46eb457d85b6 0x16446c186e10bee 0x352c70c8dd69d0f 0x10326a5c59115de)) (q (w 0x41740078e198926 0x375c07680fd0d52 0x6aa6a5caef1a96 0x27440aa4e89842e) (w 0x594122872f0c26 0x28ea0aac11d163e 0xbfc6004e8b9c4a 0x21261d088489d1b))) (q (q (w 0x7a74dc2130355 0x3aae1438e9d8602 0x177c46581d310b5 0x3ab62a08eb49197) (w 0x1394757c5730bc9 0xb7616e83e69d6b 0x2202756cead076a 0x232e465885d03c6)) (q (w 0x3af643081e31105 0x2b5c52882691995 0x13044b7843484d3 0x1bbc19f8ab70582) (w 0x16bc73683b90256 0x298c1bf82e6886b 0x130664482e789e6 0x274c4e889f10869)))) (q (q (q (w 0x1b0c1338ac2886b 0xee45248435102a 0x30e426044358b5e 0x1e8451785e31d4a) (w 0x27c4641881f103a 0x297478b44c18b5e 0xb761dd82dc92df 0x296c56bc39b1acd)) (q (w 0x34a481e81689997 0x1b0c47d86190736 0x177c3f788170d6a 0x359a760c8c50c9e) (w 0x78c4318ed581f2 0x16bc66585631d82 0x193c47f8b09110a 0x296c1cd8ce69997))) (q (q (w 0x3b9607c88689d83 0x31ac4224eef963a 0x1a7434b83010c62 0x3a2c77785e309ba) (w 0x3b04468891901fe 0x193c37486630d6a 0x28bc40a89f10b5e 0x7a635c6c3103a)) (q (w 0x3caa760c0cd0562 0x3bbe1cd88c91b3a 0x1a7481e82231a49 0x193c77786e90cc6) (w 0xa52777c5990b12 0x3aac5648cfb1a56 0x74c42288ab016a 0x24644458c5503ce)))))) (q (q (q (q (q (w 0x137435a8eef11a2 0x16642ef85db0396 0x31ac2b1859d0b12 0x205440e89f1145e) (w 0x31ae2d7864f0d86 0x34ae3278e5114b5 0x20b6327839b1059 0x9ac81e8e2f195d)) (q (w 0x34ac2c48599105a 0x186431087030f16 0x1c0e3278ccb18d6 0x20e441a8b2b038d) (w 0x20b626684c909fe 0x1a7219ac3350c05 0x207416d8a2f16f6 0x296a5bdc6c31946))) (q (q (w 0x2fac7454c6b99ce 0x2204441885b1656 0x2dec0f781e91112 0x2dac3748a450cc6) (w 0x16bc361881513e2 0x3a2c336904496f7 0x2bbc5bd86190f16 0x31ac07f83350856)) (q (w 0x296c35186c506e2 0x1ba25bdc64f13c6 0x205c361861902d2 0x1fac3f782db13e2) (w 0x5a62d785df1462 0x2ec27f83011d81 0xbe44408cad1592 0x7a40f8888717ee)))) (q (q (q (w 0xdc40b481cb03ba 0x16742b180a10d9a 0x10bc30741698b32 0x205c3618619167a) (w 0x177c69487ef0cc6 0x3aac14a4a318b5e 0x349427f80b5047a 0x2fdc17c8881195a)) (q (w 0x7740f481f1110e 0x33ec3518a310396 0x166435a8169178e 0x1c0c5bd85630b3a) (w 0x5a632780a10d9a 0xa0e0b48d9f0505 0x2142381c3010529 0x7841d7882d1a5a))) (q (q (w 0x211c1f181cb03ca 0x2dac45b8da707d2 0x207c40a87a113e2 0x260c33886210d86) (w 0x157c20f842b15de 0x38945648335112e 0x1b1435a892501fe 0x242c473864f13c6)) (q (w 0xdc40b4828312a6 0x1a5c27b8982905b 0x3aaa34bc6190c42 0x72c0f2885109fe) (w 0x1b0c40f87a107d2 0x33cc45b80bb0d2e 0x310456486711b4e 0x16742cc8dcd112e))))) (q (q (q (q (w 0x239c3278371105a 0x5a414189531216 0x242c3368696905b 0x24f47b983568d2f) (w 0x3a72518c3af0772 0x72c0f2885109fe 0x91405d8a3107ce 0x369c5b5826d116e)) (q (w 0x19c43d0876713e2 0x1b0c14a881f102a 0x34941148241047a 0x225c34b86b5124a) (w 0x1aac2ce85991b9a 0x2f1c67d8a5b0d46 0x242c1418953105a 0x5a6327816911ce))) (q (q (w 0x2782141c21317d9 0x2ba441a469783c6 0x474421482d90f6 0x16bc4168161068e) (w 0x216c0f388349463 0x78c0f68cac967b 0x1f3c2374b7b967a 0x3a5c3c847cf8112)) (q (w 0x19fe1f485e90cfe 0x359a5f6c0ff1135 0x7a45fbc88501fe 0x2fb65f6892a98d7) (w 0x3a942298c390f21 0xe2c3ac8afc88a7 0x14ec01e81a10e9e 0x22401341a1956e)))) (q (q (q (w 0x224442d80b509ba 0xbe447485db1102 0xbe62b1859d195a 0x180a3a7c9951f7d) (w 0x3b0469e86590486 0x23fa4cac0b30406 0x36cc4574ad795ae 0x217407480f70426)) (q (w 0x2bf645488b11072 0xf2c4778e7710c9 0x32b617e89ef122e 0xbf46568995114d) (w 0x178c57484dd1082 0x207420f89d1145e 0x3004361891f102a 0x24ac4648f95176a))) (q (q (w 0xe7c1d085af0d6a 0xbf447749958736 0x30de12d8c3691df 0x216c477cf5f11dd) (w 0x74c0ec8e811de6 0x30041cf83a1035e 0x301609c8c04995b 0x229c17e83cf07fd)) (q (w 0x79c0e98c011082 0xe6c35a874f1192 0x26560b489950396 0x25343e7c41f0f9d) (w 0x96c31389f49997 0x24644f08ac91262 0x211466588690d6a 0x28bc2f18ae909ba))))))) (q (q (q (q (q (q (w 0x20744a6873913a2 0x1b0c5da881f102a 0x332e30e88d10b5e 0x1d3c48c81e31dc9) (w 0x26544ac8ccb0d6a 0x1a5a3a7c16915ae 0x2a8a4cac81f0e72 0x14ec56a88311c42)) (q (w 0x244408e89950d86 0x29cc41f49958b5e 0x3ff43618bb3103a 0x218c2d888a5132a) (w 0x23ec07f888501f2 0x23144888bb50d6a 0x3e44954a738b5e 0x3c444c44ad78d6a))) (q (q (w 0x32241a387ca9997 0x28bc2f18ea51872 0x205440e873913e2 0x9a2673c5af103e) (w 0x34ae2d78269823a 0xd3c6cfc25f0fc9 0xc7435f8f5f01de 0x309469589431b4f)) (q (w 0x339c361861918ea 0x3fc44d8ccb089e 0x2b5c43d86b51256 0x5a43a78a7311e2) (w 0x236c141884a99cf 0xa0e37086a91afa 0x29bc10d88cf1461 0x38dc1fc8bb1182e)))) (q (q (q (w 0xebc141805901fe 0x1b8435586c70dda 0x28bc2ef8ae90ac6 0x205440e873913e2) (w 0x18745da86c3103e 0x16bc0b48a7319ce 0x97c72542838e9e 0x16746558faa9463)) (q (w 0x22f444d885514df 0x21ec0ec81e303da 0x29ce0e588f115ae 0x11ba655cd850dc1) (w 0x13c44218089164e 0x32ac2b185db09ba 0x2262d78937083e 0x1b0c40a89f11c6d))) (q (q (w 0x28435a8a550c3a 0x20fa593c1cb0b5e 0x7b4452888514de 0x231443181d903c6) (w 0x9740074a6f8396 0x40433186170816 0x28ec3748aed01de 0x196c32c86a30d8a)) (q (w 0x72c2d786e50dc2 0x16407f8ebd13e2 0x29bc30e86c3102a 0x1d3c0b48a73164e) (w 0x15c8094aed8506 0x2dec5d988ca99cf 0x3fc75e8aed0ac6 0x1b0c40e8a2f00b2))))) (q (q (q (q (w 0x29cc5938a6f0c3a 0x1d3c2d781690d9a 0x2ec446442838506 0x198c3138db09197) (w 0x1a8c36286e918aa 0x158c37286e10cb2 0x29be5da85df129a 0x1ad4539c0f91231)) (q (w 0x2c9e05a802695db 0x2c745bdc0ff00b1 0x29bc5768bb390d2 0x205440e89f1145e) (w 0x256430e85af0d86 0x5a43a7828311fe 0x10d431086948507 0x32243c8474f8772))) (q (q (w 0x27c45178ea51872 0xb8c1488815103a 0x16bc65186950d86 0x29bc30c8e7e94df) (w 0x3fc564831d1136 0x1d3c4a186b51256 0x23c44d9897306e2 0x3fc487474f9222)) (q (w 0x1d3c4b9c1e91136 0x1f3a3a7c28302d2 0x2ed42f1890509ba 0xbb430e8ca28f9f) (w 0x36161b88ed51a57 0x3bda6b3cd2b1acd 0x320c2f18c3905d2 0x1e844f88a2f07d2)))) (q (q (q (w 0x36c640f8815103a 0x1b0c30c825b0d05 0xae44ca88fd1b62 0x359c07f8ac9110a) (w 0x24342d78d8510c6 0x5a46958901118a 0x1a0e3a783710506 0x1d3e05086b51495)) (q (w 0x359e141868303d2 0x361618e81391b45 0x359c6d8cb7b10b5 0xa0c34181ef03d2) (w 0x39b408581d48d07 0x158c3708a451286 0x5a434185af0bbe 0x28bc40a89f113a2))) (q (q (w 0x25cc14186c3103a 0x29820eac1690506 0x359e05089738d6a 0x1b1455686731a2d) (w 0x388647886e11476 0x297c5a88d9f0841 0x309471085630dae 0x1afc6b3887b00b2)) (q (w 0xabc1b084351286 0x108620f85fd1416 0x226c21ac0ff0aa1 0x1e1c310842103d2) (w 0x5a448881d50c32 0x15020eac6830506 0x3e0407f88851646 0x19e447d88630cfe)))))) (q (q (q (q (q (w 0x178c35a87cf09c6 0x24344808bb51d4a 0x27c44e8881f0f42 0x20fc40d880b102a) (w 0x1b0c40e8a2f2016 0x3cda210cc6b0b5e 0x1a8c3628d7104ba 0x154646286e11476)) (q (w 0x23f433186bf0c1d 0x10ec3f58ccf1a52 0x15442b1829f0bbe 0xd842d786b511f6) (w 0x107c2fe8a0b055e 0x7a421a8da08877 0x108430c87870876 0x138c22981a08843))) (q (q (w 0x2ed452485e30772 0xbb43668d2b05ba 0x28bc40f87670f42 0x320c4e88df3103a) (w 0x1b0c40a89f11902 0x2220d0c5af0c3a 0x216a044c9d11506 0x13ac044886f086a)) (q (w 0x1b943228f2f148a 0x206c405881513e2 0xbb440f87a1157a 0x1b0c40e8a2f2016) (w 0x7a40f785af0c3a 0x7bc0f482f90342 0x2af480581a10396 0x207c40e87a1145e)))) (q (q (q (w 0x1084176861d0d86 0xa0c34181d50b5e 0x3102044c1690d9a 0x31020d0c0890736) (w 0x361443a41d58112 0x24f41de81e1116e 0x328442383e307d2 0x1db447381d51592)) (q (w 0x6844a982ed06e2 0x2244858169135a 0x225c07f8c408343 0x68604481a103ab) (w 0x72c1018b6502c9 0x3ac412e88028507 0x1b1407781011476 0x1b8432d86590d46))) (q (q (w 0x260a17cc8e70dca 0x10bc30986271ed2 0x4741a1853f048a 0x10843738e628843) (w 0x1e3c32286870cc6 0x20544e8881f0e72 0x1086361881b1016 0x19c1fe82fd10a1)) (q (w 0x8f41398a07052a 0x1b7c3638d250452 0x39e445b82830842 0x1d9c39c88e7023a) (w 0x1b0c40a89d1103e 0x10d617c80f910ea 0x9b47af8d4d02c1 0x3c84114823d0ebe))))) (q (q (q (q (w 0x239c3668435127a 0x1b0c40f87670e72 0x254c49280f910ea 0x10ee1d78340886b) (w 0x39e445b828307fa 0x207c39c878f023a 0x21d4361881513a2 0x8f4803428381f2)) (q (w 0xb6c141893d1e42 0x1b3435a8925086a 0x26b43b6890b11ce 0x2244a981a102d2) (w 0x25ba141c08903aa 0x1a1c2a086e715d6 0x202c1f382dd07d2 0x206c3d0873913a2))) (q (q (w 0x784361881f102a 0x25ac32280f910ea 0x71a21ac2ed1352 0x21445fe80bb0262) (w 0x15c45b85a50912 0x291412e81cb03ca 0x27c41f3827316d6 0x207c40a87a10ece)) (q (w 0x2ee36183b911ce 0x2ec43a81e10391 0x1d9c49440bb8772 0x22dc40f8f531ee6) (w 0x3e443a87950d86 0xa5405480bb127a 0x3494114823d0482 0x1b7c35186ab0d8e)))) (q (q (q (w 0xbe42cc8dcd086a 0x239c0c586b5124a 0xa0c17681a10eda 0x2244858169135a) (w 0x30da044c08903aa 0x2ee1f78c0113a2 0xfa41f282e90761 0x328c49a8b5a82d3)) (q (w 0x2d5c0b341a183d2 0xeec15e8b5a8393 0x2d3c2f181c90982 0x243448085350cee) (w 0x274440f87390f42 0x2074517881513e2 0x13a475741d583d2 0x14ec09087768507))) (q (q (w 0xbe6753857e85d3 0x32240e4834709e5 0x78c61c8ea50bc6 0x3c4443443ef8b5e) (w 0x114e0c8832c886b 0x2ec1a883231af5 0x229c48b86bf079a 0xfbc43d40bb9082)) (q (w 0x18bc38746839366 0x3a0c5c5881f0f1e 0x176a317c81513a2 0x3222274c4e90ae6) (w 0x28bc40a86d793e2 0x35dc4d9475f903a 0xb7461c8cd08eef 0xdfc3d089f1145e)))))))) (q (q (q (q (q (w 0x207c40a881d0ebe 0x7a42d786c314de 0x27c439983ee9253 0xb9c3cb879b13a2) (w 0xbac52483b30776 0x16bc61c85e309e6 0x190440342e783de 0x31c4374853b0cd6)) (q (w 0x1ce44e889f105ba 0xb9c3fb87eb0f42 0x4102173c1ef0b5e 0x16bc2f18c890972) (w 0x27444f88986926b 0x24d62d789350fd6 0xfa24b5c1ef1e21 0x2bd44b7c37f05c6))) (q (q (w 0x1fdc3f587a113e2 0x11e42d781e91d4a 0xc741208d72930f 0xf3402c8a0b0d7e) (w 0x26542d888fd114a 0x2ba441f87cf10c6 0x205440e89d1145e 0x2d3c5da89050d86)) (q (w 0x23fc37989110a6a 0x17722d8c5d50112 0x177620f80f901ee 0x218c02c89951ff9) (w 0x24142d886190bba 0x244429a8b4f176a 0x175404488ff0de6 0x198c34d45b197ee)))) (q (q (q (w 0x193c3128b8f0dd2 0x2243798af88f9f 0x339a4cac0f90baa 0x3c0434d84710452) (w 0x10d44a6841f0c62 0x3a5c29c8663085e 0x265443483ef1452 0x1d7c2ef85e309ba)) (q (w 0x193c63e89550b5e 0x28436686770de6 0x1ce42d885d50112 0x27c44e8881f0ece) (w 0x1b0c40e8a2f102a 0x1ba4162866a87df 0x14ec01e8416858b 0x138c64084178a72))) (q (q (w 0x15a46b38bb5086b 0x27c44e885df0bc6 0x1b0c40e8a2f102a 0x11740328418932b) (w 0x265252fc4eb1602 0x13ac21a49958b5e 0x177c2f186830ad2 0x274440f87391716)) (q (w 0x2074517881513e2 0x10d62d789950d86 0x21ea4cac0f31135 0x113c27589951996) (w 0x10d440e8a2f0bc6 0x265636185b107de 0x3fc537c6b5123d 0x189c2364a839122))))) (q (q (q (q (w 0x2242574ca83083e 0x26545744aeb96f6 0x178c26e8539085e 0x2074517881513a2) (w 0x16c41f784350d86 0x16bc75243ef8b5e 0x1b0c40e8a2f07de 0x18642ee878687df)) (q (w 0x193c6f8894c886b 0x9a44a149958de6 0x3cf46128c751b4e 0x1e1c4ac843500b2) (w 0x1e2c31085af132a 0x16c41f786190c3a 0x359a134c5d50112 0xcec50e43ef8de6))) (q (q (w 0x18bc0328c0f1c8a 0x130c29d847f0f1e 0x207c3b3881d0f72 0x16c6361881513a2) (w 0x3e405dc8c90175 0x14ec08585b10d6a 0x1ca43d28a5f0866 0x13a40f381d30ad2)) (q (w 0x21ac3dc89d10142 0x176c4f88c8102b2 0x130c40e8a2f09d6 0x9ca317c6c3102a) (w 0x1ac5ef868d17ea 0x18bc3a74a1d85de 0x22476a826907de 0x29ca317c5af0baa)))) (q (q (w 0x207c38b85db08a6 0x114e361881d145e 0x27d4498833b0919 0x114c22b826f048a) (w 0x14ec31290530452 0x274440f87670a72 0x114e4ac86c3102a 0x3a0c0f987070e95)) (w 0x183a0f9c86b13de 0x363435f87cf0d26 0x256431286cd18f6 0xd27))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,212945636025492529259076435972),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(15,515044718053547161499015979150),(18,1044949476249747589),(19,8154397717272777048200),(24,995412079304810661),(27,1324087980348203017),(37,102266125492391),(38,963883583378350223),(44,139100301754455),(55,178283314408939000453610389508),(68,77380587516760990008942679),(72,35228598815930195896857139188342063236),(74,386578382959305066761281567925472439017489),(75,47193029724323313617888399344764321796),(76,62871559003799854209179781),(80,16979255381),(82,60479448473670),(92,67103020661321796974485639),(93,4605453735810518720922787865405687324844736528),(94,75565944255605904046964895),(95,122607224676495),(96,1261043631738003478),(101,7674638254518985408648),(107,154485075001366),(114,128452537784660947901095977),(131,837770147548946594),(137,119996218070693340481052697),(150,7647042854074569318149719941332996),(151,37480722203628425615786028),(170,589329579607391381585192493064),(171,1139527815793475671),(173,98966248038424),(175,824256600089026695),(180,1000352269977598010409483690016),(181,1396163716931985415),(182,14228553812),(186,2150128559605231334346751075393563),(192,122113314206249757130006560),(201,16175169732),(202,29319587378409656904007692),(205,102265387204763),(208,67132504457824949994819386096077742105),(209,77380587498735597725696160),(210,9076766473646994022553),(213,9335137974922383736992),(217,3468280650071825137689),(219,1860034479222349849),(222,138554573168781),(228,846835615257633340075584782361),(234,7647065158454078787134244497104921),(249,465521898141522399246074569182215919419396),(254,5192923316950349756574509334528153),(270,421967749017621098016838501415330152333316),(271,127557577539748),(272,13909313428480787251208),(279,19948973304261589440970756),(280,6004316231097827095129925926305796),(281,846776247694762153),(283,702645111263600673),(287,594283460476730245492975599775),(289,810742502202318980),(292,7748187509764683358677723158773788),(293,1324083581899038726),(294,1324087980348203014),(302,135253823185031),(304,819750800968704134),(308,626462041376947895755984076832),(309,77380587593315588282744994),(314,1139534415213011140),(321,12987016787980898795549),(322,1806001728584532012),(325,4169401060404111065105),(328,1819512527936544812),(329,77379554490085665703985309),(330,102266259734690),(335,9335047913926496157736),(336,111225344837124888237309997),(337,100067638714422),(341,589436190510778459326159636648509812482073),(350,210013029539887),(353,9961593115210722435078),(354,14094960851356675063871),(359,115465034454120277624938558),(366,1441187618040913952),(371,1248986026959943585503749724107824095861907481),(372,119998505593084561080967172),(380,2515281262251981731506388558430236),(389,1085473625552068770),(394,1139543211977121952),(395,100617462030486),(396,76473450434695301118206114),(404,837769598330101906),(410,129755526963381),(414,19647332212727234408218646),(419,1261061224729354257),(421,7932924198398115102855),(422,104465886920854),(426,2892057),(430,1878035133500973082),(431,139100301295703),(432,139103791849673),(434,1130533811484336284),(435,13154721956),(437,135254024609947),(438,188026622500934),(439,62569327476838052316414088),(452,307041168638452088749129302044),(453,307041168527758110209454997532),(455,869298643609600157),(458,1139514621251829917),(470,227052842434582),(472,14905446628856175190060),(475,2398346975798534316054),(480,210013029621791),(483,77379554490089513994674333),(490,7647104789463802644594619314610231),(493,279807698175895012607363776544),(496,26296534901074886576562205),(501,869299743725363377),(503,77682818832020070351110231),(513,80273342496835),(514,32039854985043498058162180),(516,887298196832829572),(517,896305396087570564),(518,950348591616016516),(523,846783026873813153361980653640),(524,1459212463857246212),(528,322624904679383008934064528368666870620185),(534,954875284611965060),(538,76473413487139765760237673),(539,1468220762757849094),(541,170437120548886),(550,963883583378350214),(552,132505044328614),(553,1446835193639685660932726717083546750196209534482417721373),(557,3874253152476515794969),(565,549703412597462412191520178318),(575,15053020595190753755202),(577,923326993851793540),(579,2251609936497483573855380341899308),(580,932334193106534532),(582,13909889920022704799799),(583,986377388634980484),(584,1139534415213011077),(585,119860593524899),(588,99135754550044025355288644),(591,98967322140813),(600,100617260548231),(605,299615644871528405486585315353),(606,12986944728737794744349),(608,37729214856537969217728530878438952565030831497241),(609,1860048774350102601),(610,120960709206212),(621,1085485721589112977),(628,12987016787982040014877),(633,2271892346101135253292025345753104),(659,1720513058646966366),(661,9334863215757930168392),(667,1265564827444183072),(672,14905446628856040898589),(674,122060220711062),(677,1013428127551529110),(680,42540427859505031918119242863503278120),(682,1891562427138105370),(687,108313439338637),(700,12986944727638283395101),(702,10921269704093625294886),(725,12986944727088862855199),(728,90553272473318816195972851433116284827083006456176646),(730,12986944721041146249247),(732,188022595969046),(734,12080578645),(743,554663031953081595893319418006),(747,11806425149670295044137),(750,9335097453522061688985),(752,106389051217826614903808017),(756,122113314206249757130063904),(760,80273342496821),(785,1265564827443978265),(791,344401149934298546013900626931212041658432),(796,14905446626656480772125),(799,8302034753246746378385),(800,15089828501747556081668),(801,119989097627488584571437060),(803,309519165997544756919495245870),(804,1661864000788758560),(805,539068415982747392192498287055545553076265),(806,1639378441399271468),(815,33854018603818425759678508),(816,1135039063399170220),(821,1648379043718479918),(826,131957436039342),(828,1720437187378135121),(829,1108013064970756231),(831,4259877913126503412572529552942312277901017120),(832,4464580491881843449881),(833,4259921507322150190141216826515015402827096093),(841,4259792185233395503993005665717098123815731228),(842,4464580475937247166496),(843,10330613578273650876441),(869,138555311210682),(875,1860180166660710432),(894,1441187618107940889),(896,67103020796430335752716433),(897,8892168410377017901201),(898,1769950938648330244),(899,1787965337157812228),(900,1153027620096827559),(901,229249919402003),(902,1823994134176776196),(903,1842008532686258180),(904,137453047865527),(905,1697892797337960480),(906,104465887043607),(907,3547445),(908,9076798001593970114583),(909,111225344864159682557190192),(910,3318029),(912,15089787958356128948230),(913,3481873),(914,3547409),(915,1751958533056086060),(916,14352044320389790793794),(917,3023159),(918,436900847075967008),(921,3449113),(923,3514649),(924,3547417),(927,12986944723789992796192),(929,3416349),(931,3547421),(932,9076798001593969795207),(934,51509734935509093791482097238045409284),(935,1139494826485145628),(937,3186983),(939,6287809446716881246628711349190696),(941,3350823),(942,116560313131092),(943,207264452042784),(944,2629929),(945,3481897),(946,194065949990934),(947,3547433),(948,14499618272979467206722),(949,1783483730447679532),(950,8855446054064213532768),(951,1819512527466643500),(952,1842030525603495980),(954,152458630924802334858062705820768063848457),(955,13577884568688433569833),(957,2213847999418753818632),(958,3449141),(961,103366375415981),(962,2548009),(963,1080973873006977129),(964,3449143),(965,1139503075641204841),(967,3547447),(968,14942340130748496445506),(969,1085491218744918212),(970,47833118138393),(976,3547457),(977,3252549),(979,3252551),(981,1107999321075605670),(982,3318087),(984,4169432582853663203336),(985,954878033323925636),(986,3449161),(987,3481929),(988,3514697),(989,9445872500154771439775),(990,13909889920022704824375),(991,3318109),(992,14610298737421724516418),(993,80273342496875),(994,756685010740740136),(995,900800198816596040),(996,954843394345042004),(997,594245072100710509292062048272),(998,2793793),(999,115461750911180254704107614),(1000,7140101487663216031230540560728089),(1002,3449175),(1004,1139532216055480440),(1006,864771401797632064),(1007,1134987379439861884),(1008,1540282755446333513),(1009,68009715161141307633746065),(1010,1080944183911415920),(1012,963850593599782998),(1017,1130536013191831718),(1018,819735405523927094),(1020,684627416702812184),(1021,436899197338763296),(1025,1008886589873487968),(1028,436884901674033174),(1029,3481969),(1030,810728206269186100),(1032,62870046294216368882516103),(1033,657604719426961424),(1035,3449209),(1036,2629913),(1040,104465886970006),(1041,53331683188767),(1042,3121473),(1043,1491011),(1044,34156213156235533949059120),(1045,119860593524856),(1046,871582328814543361366133309464),(1053,4705996929728359232140798472691848),(1054,596751783735744091855202230404),(1059,1441187618913443888),(1060,633901773564495342406030581917),(1065,12987016787982040137801),(1071,106115422920873),(1077,548888),(1078,1860034479222349855),(1084,905332937381265540),(1094,1085485721992159433),(1095,127556637876390),(1100,227055661408278),(1104,9076843037039816654982),(1110,77380587638373575728373922),(1111,711649014467035166),(1117,207264452108310),(1121,8560253130484934320262),(1123,99516071067732),(1125,12617801780),(1127,100617260753055),(1129,633901772789619495821987012758),(1130,36573843258872980180303901),(1131,609133602644441524198700105860),(1132,127557376254148),(1134,53174799515207471636313975693584343065),(1136,53174799480540918853223811826013437977),(1138,12987016787981436035104),(1140,12987016787981905879113),(1142,1013410532143865992),(1143,633883637537207662087389782161),(1145,1720513061935431742),(1147,1153045214430617760),(1153,391848905400385561),(1159,131953475919984),(1165,103371459602790241704534038),(1166,5192923329040604166977722955145372),(1172,20106723629185687487295550817269260317),(1177,11806353092076257116189),(1178,53332153065504),(1184,31435023117833409923325960),(1188,8228180212511533465736),(1189,959359089875402792),(1195,77380144799400223604727961),(1200,77380144799400223604736153),(1202,9445818456959444811983),(1204,4464580475937112719391),(1205,4464548955138103255065),(1206,1107989974220185766),(1207,11806208965891655467037),(1208,77378373745326065200660625),(1209,1080948031329534036),(1210,77380587377132908953485472),(1212,80273342496888),(1214,9335065917328345809041),(1219,33853502009415419686101021),(1226,77682819048236289347878976),(1232,9335065932723455115348),(1237,626461740068109465145184551058),(1242,89464347790445215033270289),(1244,1139543211976859805),(1246,76169447826614099730939934),(1250,116561924391109),(1251,626473226449950868908974514229),(1252,3579091739244308406280),(1253,1107989974220185750),(1254,210013029589023),(1255,64987400661665223802036359),(1256,3383639),(1257,3383607),(1258,1400637077976170504),(1259,154485544902678),(1260,279253415614423062),(1261,210013230915615),(1262,170427993677865),(1263,130857454428326),(1264,1261055728110796825),(1265,1153060609606951132),(1266,1153060609002791125),(1267,1445708812404686877),(1268,423386195876323350),(1269,23019110462),(1270,1139534415614607388),(1271,51682885427231),(1272,3383679),(1273,689133764974657566),(1274,15238055540614094397527),(1275,5838921759),(1276,981885336094474395),(1277,194071185047614),(1278,68010121088617062100770900),(1279,1067469668241768532),(1280,1153060609405583580),(1281,9297884160865784561694),(1282,1013397337601654920),(1283,869299742987010207),(1284,869282149525799048),(1285,14295834788),(1286,29319845686869884366176268),(1287,3137913),(1288,725145517147291678),(1289,819741999438700567),(1290,869283245211238424),(1291,15089914069593136472110),(1292,34155733495842073737429017),(1293,4058720597062372016160),(1294,7464738912274266009534486196592657),(1295,21542715454),(1296,15200626076827186176032),(1297,3416405),(1298,1441187618913255455),(1299,139104395796676),(1300,20605184100368234344513846969725632540),(1301,129755862565033),(1302,1108013066112016550),(1303,3514721),(1304,104465887019143),(1305,1445708813008764960),(1306,5192923328738557202037199812632696),(1307,968378385771675798),(1308,11807303351597028188192),(1309,77380587498728999716487330),(1310,532369531816794499237045960839),(1311,127557644394629),(1312,279803768797938281253037219872),(1313,999917328266420359),(1314,210013029670967),(1315,127557644353669),(1316,423374103261872160),(1317,84118277095452),(1318,869296994543542434),(1319,1441187618577842208),(1320,1860039978256883737),(1321,6490980194982786906593577578848288),(1322,756688855675338792),(1323,900804043751358516),(1324,111230030337156604477898832),(1325,1153060609002799292),(1326,423386195876323347),(1327,54504919607699018459126065321348743209),(1328,1080948030725324852),(1329,262470492037476332793191841836),(1330,968374537145360519),(1331,9445872513898734166197),(1332,855784545856987271),(1333,869295344739147911),(1334,9445872513898734067869),(1335,109963243364424),(1336,131954214625449),(1337,959372284014362676),(1338,105015844151461),(1339,3416373),(1340,9445872508949925167261),(1341,9076766473647195152519),(1342,110514207752328),(1343,855784546259771542),(1344,4058707070319363227680),(1345,959376679913455644),(1346,7822144650911939199040),(1347,1044928033221836824),(1348,3088705),(1349,9445872508952140120272),(1350,761192459464155256),(1351,9335052421375286984858),(1352,9445872500154973159629),(1353,77380587593332630712983721),(1354,4169292959169311350801),(1355,77380587377129060528570528),(1356,227055460081686),(1357,194070111248406),(1358,3579091736498750619670),(1359,968374537145335958),(1360,118209782243481),(1361,436896997979717654),(1362,9445872482559699689625),(1363,113812808843336),(1364,11806353092076122857501),(1365,170428664832038),(1366,130857454461103),(1367,37222724788103240020365959704943403144),(1368,554661822473859659052858130574),(1369,127557644656804),(1370,1108005918950777010),(1371,188022998622278),(1372,711652310518341665),(1373,47833118335007),(1374,1441205211434975263),(1375,257520848090887012944982867976),(1376,257520848017045989606123896840),(1377,51681207705638),(1378,900803498021822473),(1379,1135039063063625924),(1380,1139514621721690274),(1381,1080973869852729385),(1382,1139531116677685405),(1383,626473528533791327169545576512),(1384,23690199102),(1385,1000289707808124493122297569312),(1386,3514711),(1387,1080981018825924720),(1388,132506990584009),(1389,8892294523811706249378),(1390,1720513059653730366),(1391,1139545960353513650),(1392,1589806406750928928),(1393,12987016787981905764384),(1394,544992731664162824),(1395,334868258751133448624054164057341902921736),(1397,76472417304404189766025244),(1398,959372284014829632),(1399,119861063303365),(1400,10330613552982870114321),(1401,1108005919286321330),(1403,1441249191900200992),(1404,105565196853312),(1405,103366375415972),(1406,527420793235863819118922891280),(1407,25637150830),(1409,99136086609449551411879961),(1410,99136086640987943144570948),(1411,869298644079460514),(1412,9445872506201683009693),(1413,9445872513898667016349),(1414,53330005188633),(1415,34155733401264833905893401),(1416,71333560125763489279221905),(1417,1265547233580154912),(1418,756683907134595081),(1419,1265564827779727392),(1420,3579082725447983898632),(1421,139103791587492),(1422,864776896871931929),(1423,18740379517029239962648584),(1424,3579051193653321211926),(1425,122416357232313820437348377),(1426,257506036793998641153001570312),(1427,66800826311576019543400584),(1428,120960709206217),(1429,716156463525953590),(1430,139104395894985),(1431,10330424401798990340103),(1432,512564606734553706001419346056),(1433,34156249905595844747378692),(1434,8302025743298779676831),(1435,2398346971950310694934),(1436,2398355979149565435926),(1437,139102516781220),(1438,5756068777312087449624),(1439,1261048029985841157),(1440,139102919499972),(1441,1445673074249875464),(1442,10330505466592283009046),(1443,1855536378965319712),(1444,62870636653085369849487502),(1445,72845455256526777146785932),(1446,53330676514847),(1447,963862685744357416),(1448,1126035161068527763),(1449,194065949990920),(1450,8855139752659871146012),(1452,4868332964281059952614886513688712),(1453,11806353092076257017881),(1454,999887088877985934),(1455,1108007568553975958),(1456,11806208974137992675345),(1457,4169450606599027941417),(1459,15570935972),(1460,11806479192864883712025),(1462,9445818464106941358256),(1463,34154847844943360432537625),(1464,89464347903039054343880729),(1465,89464679944432381115809817),(1466,36573843402994766265679897),(1467,9445602259984048185489),(1468,1153060604975915181),(1469,1139527814250430551),(1470,15571001477),(1471,9076811512392852299974),(1472,1108009218089869510),(1473,135254360244371),(1474,118210789040275),(1475,968374535333118072),(1476,1139543211977023664),(1477,188022797295683),(1478,57430876234641815261855886),(1480,76472860116356498109776032),(1481,1107994922022486151),(1482,6936800029962537058424),(1483,131957435981998),(1484,7822320253360564019209),(1485,91819959591047),(1486,77380144857966263838302384),(1487,77378373722804218773110941),(1488,626462042594428500469887541273),(1489,9445872500153832251552),(1490,77380144655277888233537695),(1491,9445746393866908729503),(1492,9445818456958974943392),(1493,9335065932172423872669),(1494,87971199107205),(1495,9445602264932722991264),(1496,12617949347),(1497,626462042262531222882491039777),(1498,4464621025928227135520),(1499,135255500595335),(1500,1153060607123661005),(1501,76169742915970285777748092),(1502,76473782476078181724127367),(1503,36574175444402937182822425),(1504,75564874335441879278280861),(1505,138552693194873),(1506,16913170553),(1507,1153060609606951100),(1508,10330568516987066195975),(1509,127554355798149),(1510,1540284404713578521),(1511,130856313733286),(1512,207262304362518),(1513,9445872500153832145056),(1514,1067447680156934276),(1515,633901773564405263816883191967),(1516,14228103288),(1517,132505581174950),(1518,107764019208356),(1520,36574175399356495011700761),(1521,86869472370743),(1522,869295344940499094),(1523,515043811359123902082040602744),(1524,1108016912255041711),(1525,1107986125795221654),(1526,1080981016073895964),(1527,104465887019183),(1528,104465887043734),(1529,1044949476249239687),(1532,8560244123286619062404),(1533,9445872497403912102053),(1534,7047444454062500708488),(1535,77379554359460933129224351),(1536,1139516821281816738),(1537,9445602261084432236694),(1538,869295344537821337),(1539,1076480171736342663),(1540,9298059818841827450941),(1541,9445818439364506919072),(1542,103366241173637),(1543,99136086640987943144554504),(1544,3394583752916427022344),(1545,3579051193653321211912),(1546,911198226411983091889030889520),(1547,869296994543485073),(1548,14647012062339038109700),(1549,210013231210558),(1550,123314603042287727034376258),(1551,7822234725106060394580),(1552,1139540462862303411),(1553,1130538760830238870),(1554,127556839186565),(1555,18777455051249496808386898365258080264),(1556,11806425149670160670752),(1557,9335065917328211648672),(1558,135252212474006),(1559,869296994543140880),(1560,1396149973036507155),(1561,968380035039142047),(1562,7932969245937045520414),(1564,1585320401255530525),(1565,1585320401255964704),(1566,869298092913451057),(1567,981897982156251301),(1569,194070312574998),(1570,15973671113),(1571,10330424396851120906248),(1572,725166955476254736),(1573,1720435537305067551),(1574,1108007568822427798),(1575,122060220809351),(1576,7674777890300112208007),(1577,1004420928095117432),(1578,981897982156210240),(1579,210014304976975),(1580,5756068764117747032095),(1581,53199119357155448965939336),(1582,6383334645262242160775),(1583,118210990121107),(1584,170427993546777),(1585,968387732626989206),(1586,968361341193584760),(1587,25635987503),(1588,122060220833993),(1590,1139542110049312935),(1591,9298127387684947132540),(1592,1261030437799796741),(1593,18858582120),(1594,139103791653037),(1595,8032705744873831707113114852130845),(1596,1139516820879220900),(1598,1157493281471881280),(1599,6653437518338606477285825278181382),(1600,25636462686),(1601,210013029670971),(1602,9335137996365679403184),(1603,99135754491495030974652441),(1604,1720568578212225056),(1605,108312969494662),(1606,1261048030589878297),(1607,99135754568056224505602065),(1608,10330505479785952755729),(1609,9335137992515777699993),(1610,968378385771700374),(1611,9298118379385845235836),(1612,544992731664162838),(1613,31433842382078812738494472),(1614,3088713),(1615,9076653868811560337543),(1616,21542936680),(1618,74356870862035935812698271),(1619,118210788319255),(1620,210013231112254),(1621,9445872497405590012092),(1622,42540427792649014691854626156859105311),(1623,981897982156275784),(1624,65894390187793823386845316),(1625,76473450290564167573430425),(1626,14905446628855839596585),(1627,968391031162069127),(1628,132506721902767),(1629,981902380337037398),(1630,9445602263833748308143),(1631,257520848090832965900827885576),(1632,8855446076609772716231),(1633,702630269400129597),(1634,8191322758107928494200),(1635,968389382095954055),(1636,1724914395572043808),(1638,3579091732647238639624),(1639,15238055493329792540727),(1640,63472786966907651102848931733105393708),(1641,17614238568165740544017971682778382365),(1642,227055459901495),(1643,2398355985746635202568),(1644,1139532215585316984),(1645,1139540462862303419),(1646,7933018794881413316728),(1647,2398355985748178763798),(1648,135802303979684),(1649,257515709381282286892631638024),(1650,1108016364646949030),(1652,119860592836685),(1653,16107044917),(1654,77380144655278989489987729),(1655,945862663833346055354092412990),(1656,122060220317767),(1657,391848904930615325),(1658,7933059317931673108508),(1659,1085487370991116408),(1660,76473450434699699634307231),(1661,1153060609002537147),(1662,292768063391211537),(1663,170428664832022),(1664,227053513662486),(1665,84628386433217748785111057),(1666,14942340134597927993410),(1667,14610298741271156064322),(1668,238048428613670),(1669,9076798001593969721415),(1670,9076798001593969074199),(1671,1108003719927218311),(1672,117110136160284),(1673,905298849701363728),(1674,15237879902978077622366),(1675,1080983771162443888),(1676,238047958655001),(1677,959376134184910982),(1678,9076766473647598149791),(1679,8560226109437932347527),(1680,5132058759699407531524040141357188),(1681,9076843028242515689606),(1682,129757204881572),(1683,999917325649100932),(1686,72845455265533977341075596),(1687,53198639737299335484866695),(1688,7895918079571503816727),(1689,11474343210751126437896),(1690,131957436063918),(1691,1396151622303997977),(1692,900799098364567561),(1693,12101960385859286540356),(1694,7674638256168252850309),(1695,74356059200793093166407842),(1696,138555311210687),(1697,981902380739747991),(1698,3088737),(1699,12986944728737324990481),(1700,12986944728737324933137),(1701,633901772974222061043531022488),(1703,5192923324203904674261184871137439),(1704,9445746397715132653728),(1705,9445746389468392448153),(1706,9445872513898264404125),(1707,111225344855152483302244369),(1708,63778253305456582278062212),(1709,720663361822457991),(1710,87421443252359),(1711,279807698175895011507852148768),(1712,968361891083722887),(1713,77380587593326034985533609),(1714,1139548159443697837),(1716,132506721886381),(1717,9335137992516583301273),(1718,6752265023136403062824),(1719,1108003720128938134),(1720,959366237707616296),(1721,74355948493304303493087272),(1722,995348850271567904),(1724,56826646987983072070380302455355416580),(1725,58337681405932862709162129),(1726,120960574963913),(1727,99136086640974748669124625),(1728,1139518469944770612),(1729,9445872506202488479932),(1731,100617462063261),(1732,9334921796642577686697),(1733,9076622340864584441991),(1735,1540278906014588953),(1736,120960574963845),(1737,1261061226339966998),(1738,11806208971389683367967),(1739,1531277205324726301),(1740,1062957276279963816),(1741,1044942877770449028),(1742,5192923329041194462796328870584482),(1744,8855193845888011018268),(1745,824256600089026710),(1746,1108013064971018375),(1748,905311496300576903),(1749,544997683828957251),(1750,1139548160853287132),(1751,1044949476652425412),(1752,9335011851586385444888),(1753,905324141154082951),(1754,1153060606586691772),(1755,12101681149487780249668),(1756,13909313446075121041416),(1757,13577871053491303743536),(1758,1139534415481462938),(1759,66525352976425),(1760,118211594469526),(1761,1139543211977179324),(1762,77380587593326033643094178),(1763,9445872513898734166173),(1764,1139528917520589001),(1765,7932955736241568268438),(1767,9335178530960543547549),(1768,1697904892972556313),(1769,9445872513899807908013),(1770,77378373745318368619258009),(1771,1139534415078768836),(1772,139104396050596),(1773,1139548159443837116),(1774,9445746397715132317841),(1775,1108003719927685270),(1776,29319919527907518419558425),(1777,11806208975237504303121),(1778,1108007568553951367),(1779,999917328669073543),(1780,11806353092075787255839),(1781,8560244125485843644548),(1782,1108003719927357575),(1783,10330505459994743455761),(1784,129757943079113),(1786,1720428389808480311),(1787,118211795820694),(1788,1008928925903593630),(1789,74357129229057803783684231),(1790,9445746396615218036881),(1791,1153060607593439420),(1792,20871848040),(1793,968387732828315783),(1794,12986944728738600050713),(1795,1044945627622998151),(1796,138003609215111),(1797,9335065933273747693721),(1798,1013428127148531847),(1799,999917329071923353),(1800,77380144848956864553558185),(1801,9335178524913699397813),(1802,1396149423549374502),(1803,9445602263832808652945),(1804,65894242622850078675615876),(1805,1261055728110739464),(1806,1135039063399170237),(1807,135255903748135),(1809,111225344864159681416273961),(1811,210014103412791),(1812,72845344589573134576918664),(1813,1540282755445891091),(1814,9076622340863510503487),(1815,9445818463007429746864),(1816,25234841721),(1817,89464347903039054343864345),(1818,227059285286982),(1820,905316444572688534),(1821,1387137825308483613),(1822,1107986125795147926),(1823,75564874335441879278280851),(1824,7859249834636969386117),(1825,981901280825409620),(1827,131957436039345),(1828,1044951675205615748),(1829,104465887019174),(1830,139101174407331),(1831,262470492037476332793527459884),(1833,633901773933556339516617597090),(1834,9076667379610442629270),(1835,76473265944715673285705885),(1836,206716307120201),(1837,981897982155882520),(1838,626473225859556014000868442271),(1839,1013429776953188487),(1840,36391186522030295863961056291794813060),(1841,1860034479021023257),(1842,1261024940040331286),(1843,9445746396615620960409),(1844,12986944728737324982289),(1845,13289054377),(1846,188022998622230),(1847,227054990139423),(1848,9445872497404247711913),(1849,9445746397716005118153),(1850,9335065917328211706009),(1852,188022327271455),(1853,1139516820879220905),(1854,138553498476640),(1856,711654512695975969),(1857,1540282755446136851),(1858,810733705035440260),(1859,9445872504553221038268),(1860,76473450434684854616735897),(1861,77380587593326032837787810),(1862,9335137974922786513058),(1863,61147003104704681136571173945312116802),(1864,122060220211335),(1865,123709487833235),(1866,123709756727497),(1867,210014103625815),(1868,68010268423848631332905102),(1869,76473450290564167573381265),(1871,1013429776952729733),(1872,1153060609606779053),(1873,10330568530181138620424),(1874,1585320401457225760),(1876,8560253137630484152392),(1878,1000352269719158940293994381341),(1880,1008926177124515936),(1881,262470492037476332790507159556),(1882,12986944719391476154397),(1883,122060220588179),(1884,2292187139941215097370564656316460),(1885,7859258844035449143429),(1886,734172511369699361),(1887,9445746396615688069273),(1889,8781695123063431332009),(1890,423386195876372505),(1891,864795044384989340),(1892,1108013066111729799),(1893,127557778612359),(1894,1648379043718479921),(1895,959381083329708165),(1896,135255902707751),(1897,93096733982835397384241205),(1898,959359089875296296),(1899,9445602263833748168857),(1900,210013029621815),(1901,139101375668388),(1902,8215069155850231684807248299835396),(1903,59847953106111429574983815),(1904,15973408937),(1905,22065294554938933353095193),(1907,210013029638203),(1908,135255904026759),(1909,34155733486834873878650888),(1910,9076870041593674252423),(1913,9334903781686459678748),(1914,87971199082632),(1916,14610330271413866733609),(1917,119988581118654520838250505),(1918,210014103412795),(1919,238045945315336),(1921,896324638614970502),(1922,8597088059192209932432),(1923,98967590600869),(1924,1540282755446349903),(1925,1261038134381191187),(1927,871608923411475771952847912968),(1928,544975689837969433),(1930,17613609726801645310645872814238875652),(1932,99135754491495030840434713),(1933,135256105148617),(1934,1157564208629153856),(1936,67705896988974545163960372),(1938,1396163717401862163),(1940,1139516820744904866),(1941,981897982156111924),(1942,855784545857036423),(1944,77380587377125211902304409),(1945,1135026966690889852),(1947,981897982156013608),(1949,869294245764472994),(1950,8855193843688987762712),(1951,77379554359464781218594973),(1952,14905446628856040955950),(1954,869295344336420894),(1955,13154820265),(1956,1540331689216819287),(1960,103366375415977),(1961,860288145685758111),(1963,981897982155915292),(1964,12102005421855090442248),(1966,9298172442926566744188),(1967,869299743725289634),(1968,105009669398550),(1969,810730955048255540),(1970,869295345544487036),(1971,7416460411876467294344),(1972,10330568534580795875353),(1973,1153060609405624508),(1976,9334876759546322518178),(1978,210014304714799),(1979,626455392838612595821153370271),(1980,1139538261221646472),(1982,77380144848943670346776751),(1983,1157557610485874752),(1984,13577312604388730609711),(1985,72541784865505680842326128),(1987,60452526669359389095264328),(1989,824246153117728888),(1990,1108017465299157158),(1991,954863736786706567),(1993,139103791587497),(1995,1108018015054979238),(1998,9445818456959310102673),(1999,1013432525396369528),(2001,436896996973273113),(2003,752181411314696312),(2004,139104395534500),(2005,9445872497402972487837),(2008,995412079304810628),(2009,9335043396581295685741),(2010,9334957824339279626393),(2013,1044951675205755049),(2016,12080291892),(2018,34154847921516098097430545),(2019,11806425149670294937632),(2021,824258248550875200),(2022,139104395632809),(2024,8265145769249046364316),(2025,626473529050466816409858285730),(2027,13577744987886713667688),(2029,74356280534697629862477956),(2030,9297983259302731743356),(2031,13577744987886713684072),(2033,12987016787981905371153),(2035,1531274456545173509),(2036,9445818456959310471328),(2037,1261055728781877273),(2038,9076622340864584392851),(2039,127555161366691),(2042,141302278127729),(2044,1139534415615606904),(2045,1076480171736399992),(2049,596757223385373982377452494998),(2054,139099563647088),(2059,99135754568056224505733137),(2060,28724551774),(2061,5192923329041194570875023077540002),(2062,4169401061502011777041),(2063,1107986125593821331),(2066,47830836420633),(2067,1474645),(2068,70125335395027397794472072),(2071,6862963503626974257287),(2073,702627519077785685),(2074,13490266245),(2075,9445602261084432228505),(2077,127555631194287),(2078,77380587593311189900599458),(2079,104465886970003),(2080,210562986991686),(2081,9445818463007429484711),(2083,8264843959344669401113),(2084,1139540462795194525),(2085,130857454583847),(2087,626473529050466816410596507810),(2088,549700692145365843807275499662),(2089,16175169700),(2093,31434469602905265302347793),(2103,129755526963373),(2104,111225344837133135849709616),(2106,1265559328208117785),(2108,1139523419156750481),(2109,1261048032200433681),(2110,1130507972356915350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2600730 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcec0f9806504dd 0x103c80b8693091a 0x189482985fd0452 0x14e429d842f0866) (w 0x2244ac864f08a6 0x207c3b382690baa 0x1ee440a89f113a2 0x3b540ac86c3103a)) (q (w 0x17540448ff50c5e 0x226a0f9c5af0c5e 0x244463e868316f6 0x274440f87390d9a) (w 0x2074517881513e2 0x22437981f30d86 0x2dec44244538baa 0x1c52317c86303c6))) (q (q (w 0x16c4433853b079a 0x1ca43d28a5f0866 0x13a435a856910ca 0x21742d788e90986) (w 0x27440f181d310ee 0x207451787b9102a 0x22222d8cdab0d86 0xebc02c80ff1396)) (q (w 0x14cc17c86a51836 0x3c6408e840f093a 0x130c29d810b1b62 0x1b3464085db0ac6) (w 0x20544f889d10142 0x13ac40e8a2f0f72 0x18bc2d885af0c5e 0x9a405084531b56)))) (q (q (q (w 0x7cc5d981f30d86 0x1bcc48841f384d2 0x2cb44ac445391fe 0x175404483ef129a) (w 0x315c20b43ef83e6 0x20544f889d10ad2 0x1b0c40e8a2f09d2 0xebc0b885ce8b63)) (q (w 0x105c2a78c1b0aaa 0x175429a85db09c6 0x16c429d810b1902 0x274440b81cb1162) (w 0x20544f88c8103a6 0x1b0c40e8a2f09d2 0x3e43138d9a82e3 0xfbc0b8841f01ee))) (q (q (w 0x1d3c2d7826903e6 0xfbe7eb881082e3 0x3bc3fc83f700ea 0xe6c0548a070c8a) (w 0x90411e85fd06c2 0x107c505862700b2 0x2cf443d886f10ba 0x62c0f181d31d7a)) (q (w 0x36c220bc6f30396 0xccc51844e983b2 0x294450388891a22 0x22045058059047a) (w 0x2dec274885b1106 0x202c0f9841715d6 0x5c42ea80891036 0x7ce13486c3102a))))) (q (q (q (q (w 0x21a458e80ff15f1 0x5c6134817103e6 0x1640f180ff1b41 0x22437984351e7a) (w 0x26544ac41f38baa 0x7cc47f861d0c42 0x22413481710c32 0x8a482941718baa)) (q (w 0x27c407c87ce83e7 0x178c26e86ff102a 0x5c41ec85d50112 0x16bc361881d145e) (w 0x169c2b485de84d3 0x137c6388d78882f 0x262448889b310f6 0x27445c5881f0e72))) (q (q (w 0x75443144e9902a 0x13a40eacc811252 0x3a942f1841713e2 0x27445c5881d145e) (w 0x2bc2274c6c3102a 0x26cc23f87cb0c82 0x244443d8c711e12 0x178c20b881f0e72)) (q (w 0x20544e88b8b1d4a 0x113c361881d145e 0x3a945c584e903aa 0x9a440a89f113a2) (w 0x5c4361881d145e 0x17540448ff50b5e 0x184a0eac17107b2 0x1f14274c62504be)))) (q (q (q (w 0x198c21780ed01fa 0x28a447e8e970a72 0x24444428935179a 0x284366890d10c6) (w 0x169e4e88b8b13e2 0x284366875f05f1 0x2e2c40e8a2f1d4a 0x20544f88c8113a2)) (q (w 0x13a43fc45b18d86 0x3b407e866310ce 0x27c442d8e97148a 0x13a44b58a8289d3) (w 0x177c2d88539085e 0x20544e8881d145e 0x1bfc3278ad90d86 0xf642ea80890b4e))) (q (q (w 0x205475281d504d2 0x28bc2f181710bbe 0x2247fa86c3103a 0x16bc0b883d90baa) (w 0x7a4079888483ab 0xbe2134c17103aa 0x97c00a44e98fc2 0x222421580d313ea)) (q (w 0x18943de85fd025a 0x119403280f3102a 0x1b342ed84e9093a 0x28bc3dc89d10142) (w 0x21ac0f481dd103a 0x9a40b881d503de 0x20544f88c810c9e 0x7cc139412d8d86)))))) (q (q (q (q (q (w 0x320c65a853908ae 0x32044e8881f0ece 0x1e44361881513e2 0x21ac09684df09ca) (w 0x9a40b881d503de 0x20544f88c810c9e 0x7cc136412d8d86 0x19ac403875b049a)) (q (w 0x1ba452283bb07ba 0x27c440f87670dda 0x14ec01e847d0c9e 0x1b0c40a89d10a72) (w 0x9a40b881d5025a 0x4b60798890807b 0x5c40ea81e9007a 0x175404486ff165a))) (q (q (w 0x2247fa817107b2 0xf60b883d90baa 0x56a0f9c25d1cb5 0x7bc0f4885b01fe) (w 0x16bc0b881d5007a 0x28435a8a54807b 0x188435a8a5682b7 0xf40ad80a1165a)) (q (w 0x116a0adc03d086a 0x37c448241d583de 0x18640b8886303aa 0x756327815b007a) (w 0x26144c3893505cd 0x37c44af886f1122 0x75411b86210c32 0x19dc0ad803d02e2)))) (q (q (q (w 0xf60ad8b7b0c9e 0x1bfa0adc3330d5d 0xf642ea8089007a 0x4dc00a403d82e2) (w 0x5c660083f6826f 0x32b479889751151 0x3a020eac1cb07b2 0x72c79881d51c2e)) (q (w 0x21c557817083ab 0x3dc5954171861e 0x74c04688a902de 0x9a60e58889126e) (w 0x1f72173c0f31115 0x2346d98ef501ee 0x22021eec94d1262 0x3cc444443581e6))) (q (q (w 0x4e471c812c88af 0xed47e3445788ae 0x5a63c881690a82 0x3f3457c86f31c21) (w 0x178c26e86330c9e 0x2ed456b881d145e 0x24721dac6c3007a 0x1b0c2ea8fcd07aa)) (q (w 0xed44b983d90316 0x177c5da84dd0ac6 0x28bc01e80a10bc6 0x30021dac6c3103a) (w 0x18a441d827f04a6 0x21041eac30f010e 0x3e435a88a71192 0xed40f381d3007a))))) (q (q (q (q (w 0x1d3c1da81e915da 0x1ad456d8916876b 0x40347e6844f0a6a 0x116e1da803d0cee) (w 0x27445da8f491285 0x2ea23ec6c3102a 0x245c45381d50272 0x29cc01e80f91192)) (q (w 0x7a40e981e70d6a 0xf40c5845b08fa 0x2ee1da86c3102a 0x2ec0798f491111) (w 0x1b0c40a89d1076a 0x18d423b40bb807a 0xed607c8a6e83ab 0x2340ea445b8176))) (q (q (w 0x137422d81d5883e 0x1b0c40e8a2f0bc6 0x3574406445b807a 0x229c42080e901ee) (w 0x74c0f380f90d6a 0x754096447d88b6 0x4b601e85e309ba 0x23407b81371411)) (q (w 0x10d4079889101d2 0x2d0427c8f56826f 0x20dc20f81d50a0a 0x7c40eac0f31122) (w 0x4b44f7813705ce 0x2074517803d08fa 0x204a096c0bb0d86 0x3dc0748f4502e2)))) (q (q (q (w 0x2bf41e6813914d6 0x9a41ee81590a6a 0x17540c581d303ce 0x76c0ea41718396) (w 0x72c1ee8171026e 0x7a422b8434826f 0x116c0e5813703ba 0x2ee01e80bb025a)) (q (w 0x2962096c1230c85 0x1b0a09bc63b0c7a 0x1a8c30b41719a8a 0x9a6141816883ab) (w 0xb9e48f80ff1121 0x2f5a05dc5af0175 0xc3c68a43dd8de6 0xf744168203086b))) (q (q (w 0x28bc35a88650736 0x27bc40a881d10ba 0x2184434803d0d86 0x1b0a1eec0bb0b5e) (w 0xf7422bc11d1176 0x3fc21a8b3c87bb 0x205435a88650736 0xf740e5803d0d86)) (q (w 0x1a0405d85af10d2 0x27c46fa43dd8b5e 0xf761ee86c3102a 0x95c725810b1ec1) (w 0x10d618e803d062e 0x1ad443283dd10ce 0x68222dc5af0176 0x105c2608791057a))))))) (q (q (q (q (q (q (w 0x2e2c4f8881f0f42 0x28bc752881513a2 0x68649a86c3103a 0x2aca05dc0bb00b1) (w 0x3ca401e44178c6a 0x11f61ee88cd0176 0x207c39c81c90341 0x28bc2f1881513a2)) (q (w 0x22220d0c6c3103a 0x24fc05d81a101fe 0x116c1ee847d1262 0x22247c085408343) (w 0x19fc59180ff0cf2 0x178c75281a109d6 0x27444f88a2f1016 0x205440e881b0f42))) (q (q (w 0x24c449a86c3103e 0x24fc05d845b08fa 0x2ea0d0c5af07ba 0x6862d781a1086a) (w 0x1b0c18b8e351029 0x2ec0d08407104e 0x281c1fb41a1807a 0x3b418787f518ba)) (q (w 0x3bcc454884301fa 0xf446689311112 0x78c0f781cb07ba 0x116c0d081ed03b2) (w 0x22045358d108393 0x72405d80ff163a 0x116c0d081e303b2 0x166461f40bb807a)))) (q (q (q (w 0x3ea42fe89e5115a 0x2a4c3278bc714b6 0xc447f786f30c32 0x243c01e80bb0c32) (w 0x107c43c84728343 0x72651f808d01d2 0x186c01e8619076a 0x68430d8a870176)) (q (w 0x16405d8619007a 0x186c0e4894c8343 0x2be21dac8d10c32 0x56402c41a18342) (w 0x186c49b41a18342 0x12842fe43dd9286 0x88c0e44407894a 0x186c48f44359416))) (q (q (w 0x726464892b0392 0x178c3ea8455156d 0x333c52287eb105e 0x1ad448b85af0a56) (w 0x2ec30c80a10cee 0x1ad40e441a18342 0x186401e80590342 0x3f3401e41a18176)) (q (w 0xed44ac41c98342 0x25644788f28876b 0x253446d8f2888ab 0x8e450584550c36) (w 0x68405d803d08ab 0x3e0c7bc445b8392 0x3de223ec87b01ce 0x186c43780e71f0e))))) (q (q (q (q (w 0x3e8c250c61908fa 0xf411c8a3f1416 0x24da260c0bb0c32 0x250c7a3861b083e) (w 0x6840e4845b0982 0x10020d0c0bb007a 0x2be418886f31526 0x6847e681cb0c32)) (q (w 0x29120e4c03d0176 0x19bc761842f2082 0x16bc2ce8e57051e 0x40347c986b5110e) (w 0x2ec30c803d0c9e 0x72415181e90cee 0x72601e8fcd0342 0x23c442a83d51179))) (q (q (w 0x212c1ea88b08547 0x79c151861b11b6 0x186c44d42a383a6 0x116e07983d59122) (w 0x16421a83b50546 0x2ec30c803d08aa 0x116a151c1c90342 0xa8c0f48619086a)) (q (w 0xf405d81c90342 0x28fc50584a0876b 0x7bc1da80590472 0xf40d081c90546) (w 0x1620d0c0bb0c32 0x3f3480685fd107a 0x10320e4c64f147e 0x19dc0e442a38012)))) (q (q (q (w 0x2ec30c803d0a6a 0x8e402c41c98342 0x29a21daca0b086a 0x14418b805914e2) (w 0x39ac26883b5089a 0x18640d081c91dc2 0xf629a803d0176 0x3c4205dc3b90d29)) (q (w 0x59a0d0c0ff208e 0x1b0c40f873903c2 0x10d638685408393 0x11b222dd06f1b31) (w 0x2322260c477008e 0x4043fc44e99c9a 0x3cb407788028a57 0xf4c7bb45398202))) (q (q (w 0x1f1a1e9c8e70a72 0x28ec7968a7f0286 0x24dc46d88b10202 0x24dc46d88b11ea6) (w 0x16447298dac8287 0x14e63788677201a 0x24f22d3c6f51ce1 0x105a1e9c8b707a6)) (q (w 0x105e48c894d0472 0x45e08b81cd02c9 0xf340168a311005 0x254c49e8f21063a) (w 0x26d22d8c0ef0656 0xf41af45cf85de 0xecc1ba86948c5f 0x19ae0db88148c87)))))) (q (q (q (q (q (w 0x19e64528d6d1b45 0xdc446e88cf1101 0x19fe12d831d0d7e 0x1a065648bfb1475) (w 0x30a2341cb3f0e19 0x1a4e448898903c2 0x3da44f081e11121 0xc7412f82aa8dd3)) (q (w 0x44447e86830d7e 0xcc0f080c113c2 0x35c44828911110a 0xaae07f8739121a) (w 0x233238ace4d11a1 0x298a3a7c00d1186 0xdfc1ba84e70aaa 0x211c3468191031a))) (q (q (w 0x3e0440f87a1102e 0x1b0a3afc81b1016 0x1afc4b6466b8cd6 0x150408886828f7b) (w 0x1a0c3b747cb8182 0xc5c4138937127e 0x46c088837f05c2 0x190c34a83e70216)) (q (w 0x1ce43d081e10182 0x16c2088c6c3103e 0x207c45b87391ed2 0x225c7888e59039a) (w 0x26b407c80ff10ea 0x242c04486cd1e3a 0x46e01e89830c5e 0x9cc12380650869)))) (q (q (q (w 0xc5e310884704da 0x46c07c81a110e9 0xf44c1890b0c5e 0x254c79481568237) (w 0x200a0abc03d11ce 0x6860738f7900ee 0x20543ca81b707a5 0x186c0d088750d86)) (q (w 0x55c3178fcd135a 0x260c08d8629147e 0x31cc7b4411b807a 0x23fc434862102af) (w 0x7ce0f987f88343 0x154440f87391ed2 0x196432d82950d86 0x1a8c36386c50f0e))) (q (q (w 0xe6c7098dc30dca 0x3bc08081a10dea 0x46c31780f90b22 0x23140ab88608343) (w 0x18bc07c81a10f16 0x35cc1e586808343 0x23f435f831d18f2 0x72c5c843d391fe)) (q (w 0x196c14a81f31e22 0x1a8c36386c50cb2 0x7ce1cd8e130dca 0x42c6d18ac911a5) (w 0xc7408b81631156 0x21a4498888b00da 0x1b0c40f873903e6 0x180a08bc3d30c42))))) (q (q (q (q (w 0xebc72e8cef0daa 0x7346c588aa83e7 0x3c4435f831d04be 0x21a449887dd1116) (w 0x3fc08b86f511fe 0x3e42c880ef0202 0x45e0d0811b0c5e 0x68408b8fcb1199)) (q (w 0x28ea08bc62f0d9a 0x196c3e38caf04ba 0x1b1407781010cb2 0xe6c70986e50d46) (w 0x45c46d894d0dea 0x45e08d85910c5e 0x1fca05dc7870175 0x36b4312864f2086))) (q (q (w 0x22140f080ba8343 0x18bc07c80ff10c6 0xbb442340bb822e 0x2d54423425d90f6) (w 0x2ec12e806d0392 0x1e1c361881f0f42 0x45c31780f901fe 0x68637881a08177)) (q (w 0x16441b88ac90176 0x19e205dc11b0c5e 0x218c47e8795063a 0x57e0af885c8393) (w 0x35b45a88c9f0819 0x229436383d10e22 0x1e5435f831d052a 0x72643188fd0392)))) (q (q (q (w 0x34c3fc8e6f02bd 0xae401b87550e0a 0x17e460a403790ce 0xa5436386e30c8a) (w 0x19402e8245006e 0x1afc18e827304da 0x370c43d886705da 0x1d9c40a82290b22)) (q (w 0x1b0c40d880b103e 0x8f412081c91b7e 0xaac43140378c5e 0x57e3c386c3103e) (w 0xf9c1148fb30ebd 0xcc17684c3062e 0x1ddc3fc885b10f6 0x202c792815f0dd2))) (q (q (w 0x1e843c787390ece 0xee440f88151036 0x2ec6e187870d86 0x3e42c88339104e) (w 0x18bc07f810101de 0x3bb205dc11b022e 0x1fe435f825b17d2 0x19fc444415f90ce)) (q (w 0x57c7888feb03c2 0x1b0c40f87a10e72 0xcc456481c90c42 0x3fc08080ef074a) (w 0x7cc1ab415f8c5e 0x33cc42e814911a6 0x1afc18e825f05da 0xdc3fc885b10f6)))))))) (q (q (q (q (q (q (q (w 0x404077886310ce 0x1b0c40a89f101fe 0x2ec0af8dc30f0e 0x164408b862f01f2) (w 0x240415540378236 0x7263c386c3103e 0x222412f86bf1c79 0x58c0f0810b1a22)) (q (w 0xdc0e4806d1e22 0x1e1c361881f0e72 0x3fc05d815f1b86 0x45c31780f90b22) (w 0x78478840378236 0x231443080ff1106 0x45c31780f9006e 0x1e1c6508692806f))) (q (q (w 0x24141b88ac90342 0xbb438940bb91b6 0x1e1c4c4815f8d86 0x22440f080bb1b86) (w 0x21bc482859101fe 0xe9c05d41a181f2 0xf9c0858e2c8177 0x4040f080c10f8e)) (q (w 0x1ce407f889101de 0x1b0c176881f0f42 0x2ec6e187871312 0x68449b86bf063a) (w 0x3e401b890510de 0x46c2c881170c5e 0x2ee02b8f58806f 0x2edc4ef82cb04f5)))) (q (q (q (w 0x1f7408bc04b052a 0x6863538321063e 0x15c0e583ef04f5 0x37bc70d89e1108a) (w 0x206c45587391016 0x12ec72c83c5103e 0x96435f8931023a 0x1f74445855f0d5e)) (q (w 0x68407780ff0a5e 0x256422a8acf10d2 0x28fc29c82630e2a 0x16442d38f471f26) (w 0x8e42ff86451676 0xdc31780f90c52 0x2ec00f41a18236 0x20d416d80b304fe))) (q (q (w 0x1ee40e581e507c6 0x207434a885d0f42 0x1b0c1dc8abb103e 0xe9c1b884a110b6) (w 0x1b0c0f083d4803f 0x6dc3cb881507ca 0x3d1c207801f0772 0xe4c02583a706e2)) (q (w 0x238200fc6291f26 0x396440f87a10e72 0x219c444894303c2 0xe9c564804b003e) (w 0x18a47c983710726 0x45c204401f8472 0x12e3538321063e 0x1b6400f86bf0d5d))))) (q (q (q (q (w 0x8e47a3804b0bfe 0x9ea00fc6291f26 0x79416d883500e6 0x207c3d0869507c6) (w 0xdd43ab404b8d86 0x202c7c0804b06fe 0xee440f881b0f1e 0x128423e885b0d86)) (q (w 0x12e11c826310ee 0x12ec39780c11135 0x12c08e83b9036e 0x12e12c862904c6) (w 0x1e8439c87cb11c1 0x3964088881f0776 0x24fc4a181e10c36 0x209c02588671112))) (q (q (w 0xcc12c801f1ea2 0x3bc07f852f0812 0x2cec7a38a3f0a72 0x18a411c85ff0c8a) (w 0x46c01b862f01f2 0x2f843a7401f8342 0x68400f900d10c2 0x18bc07c86290a6a)) (q (w 0xb6c59b401f806e 0x1b6c0a18279023a 0x3fc44881e106e2 0x3d4448189368097) (w 0x224412c81e10096 0x1e5407780ff0f8e 0x3e400f886f082e 0xcac11c85a70bfe)))) (q (q (q (w 0x18a451f8f930c5e 0x7e08d8591006e 0x7c31383b50bb9 0x3ac42219028806f) (w 0x147c28e840d176e 0x30f4731404b8d4a 0x193c4d689530842 0x78436188150db6)) (q (w 0x225c49e89e10396 0x12c0ad80ff0d7e 0x1ce43b385cf10a2 0x21d436a86c3103e) (w 0x224485876d135a 0xed41148223007a 0x107c2fe864f06c2 0x282c31782410c4e))) (q (q (w 0x130201bc037003e 0x2d04077840d1cbe 0x90401b85911afa 0x107c31382230c5e) (w 0x256a00fc01f1416 0x1c9c3b940378de6 0x298a025c2f5007b 0x29444a240898766)) (q (w 0x7a40f888368177 0x45e43687968223 0x28c412d8ac91729 0x2b9c1d78bf11c96) (w 0x23d407f889d03c2 0x2dca08dc31d0d7e 0x1cdc3b1879f14a6 0x4da0a1c2ed0e6a)))))) (q (q (q (q (q (w 0x150a09bc9b309d6 0x1ac44dd415b8a36 0x72635a89268343 0x183a0f9c6b31325) (w 0x6844db425d8cda 0x1b045af81f28343 0x1f0c24881f284db 0x267c136814f028e)) (q (w 0x7ce4db81a1127e 0x1acc4c98aef04e9 0x17142e081a1136e 0x1f0a0d0c99f03e6) (w 0xd420f9c147029e 0x16dc1d788b9029a 0x1b0431e8c810dd6 0x24347e689b284db))) (q (q (w 0x1522155c6210c36 0x37242c481f31962 0x1b044758b290202 0x27c413641f38a36) (w 0x261415586c3102a 0x1acc4dd899303e6 0xc744cf89b70d62 0x24fc0d081c91352)) (q (w 0x91c78a41a1936e 0x7ce35c89148393 0x9b62e185830bd9 0x1c6a155c5c90c7d) (w 0x7c42f142cb8c3e 0x183c0298260862f 0xe3418540538c22 0xc2e6058ba517fe)))) (q (q (q (w 0x61a166c2cd175d 0x6d40708363033a 0x30944bc40e18dc2 0x14620c3ce0d08d2) (w 0x35f4242848b13ca 0x61c1d5419d8b0a 0x6142a286e11d42 0x1b146de80e10306)) (q (w 0x17ac2f7820703f6 0x14740ce41838b0a 0x14620c3c999030b 0x26940c1819d9b5a) (w 0x121424581870142 0x17bc10285eb0d8a 0x122c0ce41838b0a 0x1b142c281b5890a))) (q (q (w 0x3b0c2338f468663 0x186430e8663120e 0x202c1c986c30d12 0x1e6c3ce8921102e) (w 0x3a841b883e90d6a 0x19144cb84dd0dc2 0x14344cb82f10dba 0x7c4a7884d033a)) (q (w 0x1b14242848b0142 0x1b140da43a58b0a 0x16142f585ef040a 0xe9474a898e836b) (w 0x72c10382050306 0x16142f581b50bde 0x6d43598182836b 0x17bc2f58205030a))))) (q (q (q (q (w 0x38462641838b0a 0x16142f786c50d7a 0x2844d280e19b7a 0x8540ce41b58d66) (w 0x17bc36284850916 0x25420cec5850bd6 0x66a1d2c94f003e 0x147449185610726)) (q (w 0xeae2c286c5003e 0x22cc4388795131d 0xe9436286e10756 0x60c0ce83310432) (w 0x3842c285ef0bd6 0x66a070c6b5036a 0x14740cdc56106c6 0x1b844cc85850d8a))) (q (q (w 0x16142f786c501c2 0x392070c1b50306 0xfa4483879d0c3a 0x66c2f740e59f6a) (w 0x1b142c286e10306 0x22cc81288928337 0x29b43ae419d90e2 0x3b84483419d833a)) (q (w 0xf8430e89391a6a 0x265c4908ec711aa 0x2a1417880e51126 0x61c0ce8e0b0416) (w 0x19140cd8521131e 0x1b1437086dd06e2 0x13742f781cb0baa 0x237c0c188b3109a)))) (q (q (q (w 0x14342878185132e 0x6d42c285eb01c2 0x594686846281c3 0x207c40e87390f72) (w 0x60e35a892281cb 0x1aba0c2c1b70f2d 0x1704070419b844e 0x1b920dac6f5033b)) (q (w 0x248a198c657073e 0x1ad41b1c9210142 0x1ad44d243ab803e 0x6d42c28a671246) (w 0x25fa1dac6f50d8a 0x21f21ddc84d00d2 0x72c45f85bf1d8a 0xeac1da8217040e))) (q (q (w 0x6d42c28a67076a 0x1f221e9c6f50d8a 0x26621f0c01f0142 0x316445f43ef8142) (w 0xf4c2f787bb0b4a 0x5642c286f5076a 0x61c4778c00882f 0xf4c2fa88f510fa)) (q (w 0xed405086e1073e 0x105c36285850dea 0x26646b58a34830f 0x61a1e9c6f510fa) (w 0x161453383b50756 0x371c37a86c5036a 0x61e37a86c50b0a 0x6d6490801f1259))))))) (q (q (q (q (q (q (w 0x6d60da86b507dd 0xe6c11e8f5f07f5 0x1bd402c83ab98f2 0x237c00f88f4876b) (w 0x360c2fd8caa882f 0x164437a8c790736 0x10d62678ece8843 0x6d4210c42100b1)) (q (w 0x36411e8be4836b 0x10840da89ab18f2 0x6d620b83b50422 0x1b0406c8bbd0fd1) (w 0x1c241a7834d0d46 0x3d7c1fc903d0636 0xc741cd86f5047a 0x3d944be8c79005a))) (q (q (w 0x105e0da83b58d9a 0x40a210c4390a85 0x23dc24944558922 0x16441d082111b6a) (w 0x238c46f827508aa 0x39ca233c6f50022 0x105c0b644698b8a 0x33142e28d4a88fb)) (q (w 0x12864d2851b0922 0x17140ad8eb711ad 0x1b0428d84911a96 0x12ec0c184a08977) (w 0x119c23e86f5030e 0x105e0da8187082e 0x119c25d8e7b0305 0x61c37a8e7b0942)))) (q (q (q (w 0x1b920c1c417036a 0x119e72189a10cb2 0x36244d581471ca9 0x3cfc0b6847d863a) (w 0x60c4c788df0d82 0x60e37a81b5082e 0x25e20dac6c108f9 0x6d481344178d66)) (q (w 0x60c29486f51e7e 0x232435a88f4836b 0xf6436681b51f96 0x11f6268869c836b) (w 0x2692250c6b310f9 0x14be05084bb8d66 0x10820dac1b50306 0xed42de44218b8a))) (q (q (w 0x6d60da81830142 0xdc460082b90129 0x185c1128106812b 0x2c545628904820f) (w 0x15462e28d50876b 0x345c2048cb10f25 0x169e00780130012 0x60e0c186b30369)) (q (w 0x5b20dacaa111c5 0x50425d45b18b22 0x1bd40fe8c011806 0x6d40508183042e) (w 0x7f60c185b10142 0x1b340fe8f650755 0x7f60c182170dea 0x12ee47180a111bd))))) (q (q (q (q (w 0x6922d8c61d132d 0x390c0508cbb0d82 0x1024205840d1bae 0x23dc24980130012) (w 0x1bd46d98ba303fa 0x6960c18217030e 0x40dc60181410ba5 0x17d428c8bd31802)) (q (w 0x61c37a85ef11ee 0x25f474481a5042e 0x28472141878306 0x2a8425d41fd9976) (w 0x16f60c181870977 0xf4c0c3801f0369 0x60c0ac85bd0a52 0x12ec1d54187834a))) (q (q (w 0x85c37a81870b22 0x14bc4c741b58306 0x61c2c881b506be 0x2eb404843ab8baa) (w 0x25f40da83ab0282 0x16442cb84bb12ea 0x60c10b81a5030e 0x283c37540918dea)) (q (w 0x61e35989448307 0x5b47e086bb02d9 0x102413a41a58b22 0x390c00780130926) (w 0x14620dac5091d3e 0x6d40b683151772 0x3afc2f788f70b82 0x85c37a9027034a)))) (q (q (q (w 0x2c4223805482db 0x1f2409f8b9b00e2 0x17146ee41a588ce 0xf4e3598ff88757) (w 0x3d418d81a50756 0xfec0d182c90b0a 0x39c4658b79207a 0xcac07c8e750736)) (q (w 0x69637a821702da 0x1ad418dc6bb1331 0x119e35a880c888f 0x5b225dc245179d) (w 0x5b610b81a51856 0x6966eb86b31c85 0x124c206882b0812 0x2e8c004800f0026))) (q (q (w 0x85c0b68551033a 0x171c0a8416d8dea 0x1bd40ce81a48b7b 0x67420484891056) (w 0x1e243a241a58dea 0x227442b809518c2 0x21f44a289b7117e 0x1acc3ae4095904e)) (q (w 0x24404a85910b7f 0x1b7c1cd85970ac6 0x3a4423784750bee 0x72c10c8e09012b) (w 0x12dc23485510b8a 0x6947068e5f001e 0x1bd40ce816d1962 0x152c1038150834b)))))) (q (q (q (q (q (w 0x172600684930aa2 0x17140e582190129 0x3c25b84690aa2 0x1aa42068e0d1cbe) (w 0x2442e48cb1034a 0x25637a819d02da 0x1b740d2c6a31845 0x2e8c1088104896f)) (q (w 0x5b437a80951b92 0x6740098009012b 0xc0a845c98dea 0x15242ac85d08ba7) (w 0x199437745598a8a 0x3f9c0b345dd8b66 0x1fb451187f70e72 0x53c0a384088bf3))) (q (q (w 0xc747c583568bf7 0x18fe37f86e48c5f 0x28da321c39f140d 0xe4471f4679879a) (w 0x163c299467f8d8e 0x18b47e9468195de 0x1a261208a468c5b 0x150a349c2bb067d)) (q (w 0x1f1236ac40b081a 0x18843f287df1f9a 0x1b0c72c86b1101a 0x1ac43ef46d98d6a) (w 0x24ec05089388dbb 0x1c1635983a48dd3 0x382384c4ef1439 0x1ff432640e18b86)))) (q (q (q (w 0xdf45a6464d8ee2 0x1c4e0f58b608e23 0x1c56050801f1321 0xc7469f82331ebd) (w 0x3cec13b4233992a 0x1d5e11286148e9f 0x1d7647186bd087e 0xd8e491801f06c5)) (q (w 0x23223afc225179d 0x414a3b6c6b501f2 0x146c0cd47898c9e 0x89400688a08337) (w 0x1eee35988de8f17 0x23e224cc49d0931 0x60c36147cb8d62 0x1d7e21f875e8307))) (q (q (w 0x1f223e7c2230bfd 0x3400380110eda 0x218447a86b30edb 0x1f8632c86028fab) (w 0x180a3f9c5210925 0x204e11187fd8c9e 0x20b611186311565 0x2d9a417c1e71a8d)) (q (w 0x192438d483b8446 0x1c6e68282908c93 0x185c22287f31a41 0x89400680070022) (w 0x1fd465288a28fe7 0x89c00883b9077a 0xebc112800d000e 0x20f63588978844f))))) (q (q (q (q (w 0x3af435a80ff1191 0x1c3e4876d176a 0x1db6359800d0022 0x23d201ec03d05e5) (w 0x20f447c42f38eda 0x1db600680070022 0x1af43f98b970a85 0x2cec2d2828d0cee)) (q (w 0x1fa428d876d0446 0x4400382f30b5e 0xefc375428d801a 0x1c008841685e7) (w 0xa343f9c8df001a 0x1d7c26a8c68851b 0xf843f4828d11b6 0x1d7e0068011000e))) (q (q (w 0x1d7c24985891651 0x1fa414688db1b92 0x44003897907c2 0x1c4bc87bb001a) (w 0x25e43e5800d0022 0xa3600680070022 0x2e9a3afc4e911a1 0x56408247bb840e)) (q (w 0x1f2e00380110faa 0x27c440b8e3111e5 0x89c1f287970f36 0x78411287cb0336) (w 0x1fa435e80150faa 0x44003897907c2 0x111430a419b801a 0x9d40ce8e8715de)))) (q (q (q (w 0x1af40cd8371020a 0x239c11287d502b2 0x25e41f087e9051a 0x1d7c0068011000e) (w 0xdc40cd42278656 0x89c37a87dd1762 0x44006828d11ce 0x17ba0cdc76d000e)) (q (w 0x1fca113c5c10b06 0x25e4233819b01fe 0x66e0088007001a 0xd14146c6631c3d) (w 0x42c0a687f50dd6 0x66c206840b0a9a 0x123c359882a8ebf 0x1f243b6c4830912))) (q (q (w 0x1f2e0cd840904ea 0x1fd23f9c6b70f91 0x14d40a089f3078a 0x10342058dc09083) (w 0x207a420c8410336 0x21043fc86d91dfe 0x1d32422c9790f8e 0x2dcc13782e5003a)) (q (w 0x211419d8119021e 0x1e3c20187c3077e 0x1b4607881f0ece 0x1f1c36c881d0f72) (w 0xb964bc88410ff2 0x25e408589cb08cd 0xebc17281630fea 0x207c39c806d0d7a))))))))) (q (q (q (q (q (q (q (q (w 0x21043fc87c70db2 0x171c45742e592f2 0x3c4408581b10a9a 0x1ce41728eb102c6) (w 0x1f1403686d9103e 0x189c31487c712f2 0x1224206840b0c32 0x1fe40cd8483091e)) (q (w 0x19d20d8c6bd1082 0xb9630a860f05a2 0x1af433b840b0362 0x1f7a0d8c19b0912) (w 0x20f43ef44038d6e 0x38023a6c7cb08cf 0x1af4307875f0c32 0x16942db8663115e))) (q (q (w 0x6c420586ed0dd6 0x120c4bc874d1d62 0x6c60cd848f0912 0x102c33b861905c9) (w 0x1d3635e819b0912 0x1b0c40a89f10361 0x1f7a0d8c74d12f2 0xf8436e474d8fe6)) (q (w 0x41e5f4810687c3 0x32ea152c2a517b9 0x120c24481b107c2 0xf864bc819b091e) (w 0x379236ec5c51bc9 0xd94301475f8b82 0x1f0e35b89c286cb 0x18be47a8f530c5d)))) (q (q (q (w 0x1f2e4ad87951349 0x2b1a3f9c61f137d 0x21fa420c46d11b2 0x215600f88458d62) (w 0x30a243cc0751021 0xe040f086d3104a 0x976222825c8da7 0x31a412cd330685)) (q (w 0x17f2441c0d1099a 0xbf41c748a18ca2 0x22ae2e58c4c9147 0x1926176861f0c91) (w 0x78c3e88ca702c1 0x183c26a85428fa3 0x13542a248ad8d7a 0x1b407244d189a2))) (q (q (w 0x19ec69148b98b4a 0x1af42228b7e8cf7 0x8ce36082329177 0x2f2461c58f1fd1) (w 0x1d423840bd8d92 0x38ca465c5110886 0x125c20c48cd8c42 0x23464e28602919f)) (q (w 0x2bba469c5c11899 0x10fc3c948d58b96 0x157c259860491af 0x122c2d144b38152) (w 0x10e4004455f8902 0x128c79546059962 0x2d1246cc5570992 0x3e7246ec5e306aa))))) (q (q (q (q (w 0x4d44064215842a 0x33543cb48e1827e 0x239e680879691c7 0x23ae2768b1720f5) (w 0x1b52477c10b19c5 0x23ce693814b028a 0x311a2bbc5770da5 0x1ac449746d3839a)) (q (w 0x9bc19d86ec9207 0x23562e688d4921f 0x228e5cf88a312e1 0x40f21b1c3631205) (w 0x180248cc2ff1802 0x3caa48ec0f70486 0x156c35749238d02 0x146c06c80dd0a8e))) (q (q (w 0x1af412e40dd8d7a 0x24a6328819284bb 0x974795893595de 0x3b2c51f880d01ba) (w 0x188430d88fb1256 0x11b249fc619123e 0x2366634843f11b2 0x2ca23b2c7650bc9)) (q (w 0x186449f841f11b2 0x240e6c0890291b3 0x234c3af8d911ec5 0x146c45d89230b06) (w 0xa3c19449238d7a 0x185c65b86af0cea 0x37b46f2844b0ab6 0x23ea194c6bd0a36)))) (q (q (q (w 0xd9c48f81e31e22 0xb4634888710ca 0x36442ab858b01ee 0x374194880d0856) (w 0xca649189250a36 0x40c22588e10a91 0x3c421b3c6bd101a 0x3a4432854983c6)) (q (w 0xb447d891f06ce 0x17f430186290c4e 0x14cc2cd84af110e 0x146c1948f2b15de) (w 0x2372194c923124a 0xd9e47d886503b2 0x13ac1b380f711c1 0x18a431388a7123e))) (q (q (w 0x150c45685a50b9a 0xca46ef84450216 0x1af428d8923124a 0x16dc5da43299256) (w 0x374577890286cf 0x2034257c25d0cee 0xca43128ecb147e 0xca431284ae8ab7)) (q (w 0x221e33b8902895f 0x1e9c14c8c670ed5 0x9c4137891705e6 0x91412f8663086e) (w 0x3c645ed860f0972 0xcc225806d08c2 0x10ac20f880d123e 0x27c43dc8887081e)))))) (q (q (q (q (q (w 0x207c40a881d0ece 0x1af429a89270d86 0x156c47d84af0c4a 0x123a14cc8d90652) (w 0x2bbc47080e91a1e 0x1af428d88c90856 0x64c329891c895f 0xa6443284af0c4a)) (q (w 0xca4312825d0ab6 0x534360854c8533 0x18c02d87068653 0x5c60b885e4895f) (w 0x178225cc6530325 0x1a3c370455b89e2 0xef437745e18dc6 0x1bcc48c468f8b6e))) (q (q (w 0x16dc0ec85e2901b 0x189c168861490cb 0xb4633a86bd087e 0x37e2443c0831ab1) (w 0x1bcc6e248a78902 0x976312825c915b 0x10da162c2c50dd9 0xe622e84650072)) (q (w 0x23262d984df0bb5 0x3702158c2b10151 0x51c1a948d98896 0x1cb2470c6c1064a) (w 0x23ee0e985b7078a 0x24b2481c4ed02e1 0x16dc70242998532 0x14cc7818560922f)))) (q (q (q (w 0x247669d85449233 0x1b0a491c3b916e9 0x341c63b492597a2 0x24ae10785ec924f) (w 0x3e4a49fc2d50ce9 0x12b4216496b8c52 0x1ac44cd402b8056 0x25b62828878895b)) (q (w 0x7dc60b83c91719 0x25ce31086c292e3 0xbb4711828d04e1 0xed61da8162851b) (w 0x2156439885510f9 0x26e213809b0969 0x109e10785931bf9 0x11ee2c0847b0af5))) (q (q (w 0x15ee35f84431b49 0x2bea2c0c6b31385 0x189c11e85ff0566 0xa542928ab48567) (w 0x198478d8cb91e66 0x1aba292c6bf11f2 0x25d618e86bf01be 0xa544ba8369207d)) (q (w 0x1abc071835692eb 0x96c55686cb05aa 0x14942428975051e 0x1f7c18e86bf11f2) (w 0xacc313857b184a 0x8f41598e4881c7 0x2ab416a8356851f 0x2fc2159c6bf04b6))))) (q (q (q (q (w 0x37c357836901b2 0x26fa06fc31d0d7e 0x256c43e89130aee 0xa3a292c999113a) (w 0x1412d829501de 0x407a008c0df0022 0x4635f8011063a 0x87a06fc6b117b1)) (q (w 0x17f2147c241184a 0x193c82785e11f62 0x112415986751592 0x97c447861100a2) (w 0x31d418e86bf0af6 0x1f2405087e88893 0x23c2224c0110892 0x15de111819b0f12))) (q (q (w 0xa3c22445e191f2 0x97c5c9888e8893 0x443a6831d0d7e 0x23d2147c28f0892) (w 0xa3c224c5e10d62 0x23c4416878a851f 0x228400746cb8336 0xda4357851d15de)) (q (w 0x1834226805106ae 0x32e46b48295063a 0x19b435f828f0d96 0x97c120846686d3) (w 0x1804523840888cf 0x183432784668c1b 0x441b4861504be 0x17f435f828f0d96)))) (q (q (q (w 0x185412f860d1916 0xa3c365801106d2 0x90430643698d7e 0x1844307825f0816) (w 0x1afc14786cb0022 0x1d361f087e488cf 0x2e5a3c5c60d0482 0x97c44780510566)) (q (w 0x1b2c008831d0f16 0xace23386bf051e 0x17f4327883d01c5 0xda42bd8c25083e) (w 0x4414784670566 0x5343c985d081c7 0x31a43c5848f0912 0x10fc20f875d1bee))) (q (q (w 0x14d4008857b184a 0x88436c428f81c6 0x91403689790c42 0x1f1c07c8bdb0ff2) (w 0x8e412087c50816 0x44306878b0452 0x25ca110c28f01c6 0xace03686211b72)) (q (w 0x23d415982790f89 0x10bc20780f910c2 0x236c30086110d22 0x66c47887cf0eae) (w 0x8840038223044a 0x88614786bf0022 0xa3e35f844b1b49 0x100a1b4c02f0811))))))) (q (q (q (q (q (q (w 0x6c43e487e50c9e 0xda430085fd0482 0x88400886bf0eae 0x87a1b4c0e3051e) (w 0x884008840b0482 0x38c1b4843f051e 0x88c41d8dea8023 0xda421f8011000e)) (q (w 0x46071828f0442 0x2702071c19b11e1 0x1acc4df42218d62 0x100e008862506d3) (w 0x1f82233c52115bd 0x265a2bdc0090852 0x100e00886250806 0x38ca2bdc2410af5))) (q (q (w 0x22fc17686fd0ec2 0x256c43e89131316 0x1a4647081b08c1b 0xc7435f84670af6) (w 0x111422580110c16 0x3ec7ed46cb8806 0x257236cc31d11c2 0x1afc36c47578d62)) (q (w 0x44305862501c6 0x1acc29289c28db3 0x182c3de45258c8a 0x18a429247938022) (w 0x1b2c36c80110c4a 0x90421486028a4b 0x148c6a086ae8853 0x1afc29284290362)))) (q (q (q (w 0x1b2c242844b063a 0xada214c7930806 0x2c1c11e865d0146 0x3d7c1f588e11fb6) (w 0x1e4c214831d0796 0x182c31280e30d7e 0x387430140a38022 0x3f6c1208c0d005e)) (q (w 0x38c18e86bf11c2 0xfae008860b0c4a 0x30a2214c2ed1dc5 0xfaa242c06d1686) (w 0x1a42051c6cb0146 0x15ec25643eb81ea 0x13843d287290a9e 0x1ee464388cf09ce))) (q (q (w 0x258c15986c3103a 0x2664470840b002e 0x28c483897f10e2 0x11140d0840307d6) (w 0x186419c85350896 0x189407186290c4e 0x28e008860b085e 0x2e4c1a983cd02a5)) (q (w 0x54e18e86bf1c96 0x233c3d486410a79 0x1ee44668c87003a 0x205440e876713a2) (w 0xbb415986c3103e 0x3d47f68fda87d7 0xbc1b24403863a 0x102c12080fb181a))))) (q (q (q (q (w 0x350c35780d902a6 0x2e4c1a9844d0916 0x182c2018627063a 0x1afc008862501c6) (w 0x170c74c402f8146 0xacc4c040a382fe 0xd964848873134a 0x149643e87cb117d)) (q (w 0x26fc017801f0441 0x54a29ec0110c4a 0x14f44d1415381de 0xf8a29ec0110c4a) (w 0x2452320c6c31512 0x1a4600f865d8d62 0x4431482ed1226 0xdb2365c53d005e))) (q (q (w 0x1b0c40a89d1085e 0x216a1b6c0110c32 0x36fc1f5887f0702 0xebc32080ff1812) (w 0x7c348836d06ae 0x18a43138619063a 0x38c3058403085e 0x14a435f80110c4a)) (q (w 0xdb6365853d005e 0x7840a1c14302cd 0x40407f8f8b113a 0x244c4c5806d0a4a) (w 0x189c18e836d10fa 0x100c01781530c52 0x1894071860b0d7e 0x58a1b6c53d0022)))) (q (q (q (w 0x1a1c160824d0076 0x180c3d286450ea6 0x321c114801d119e 0x1ee44058b731c66) (w 0x207440d87390ece 0x1b420786c3103e 0x26944c0836505da 0xce41b6890910e6)) (q (w 0x10bc31486270c32 0x1afc201802f0a52 0x4431280e30c16 0xe943ab403b8a7a) (w 0x100c0a9803b12b6 0x4431280e30c16 0xee01785290d7e 0xbc01d844b1a35))) (q (q (w 0xbe008862501c6 0x6c43f2403b970a 0x372c26a893e82a7 0x53c12f854d0c2e) (w 0xec0a941b18d7e 0xc7428d81b10202 0xee01780110c4a 0x1e0a0a9c7050ead)) (q (w 0x256a0d8cf5f160e 0x186408d415382a6 0xbb4313898b00da 0x18a44898625137e) (w 0xa4c44e411b8022 0x2d6c5b481cb135e 0x1bac41987a107ce 0xbb408d86fb1386)))))) (q (q (q (q (q (w 0x132c0c18913137e 0x6c40a9893f09aa 0x18a430c83af05aa 0x185c331862501c6) (w 0xec01786bf04be 0x75c440411b8022 0xc7408d834e82a7 0xec42a86bf04be)) (q (w 0x46e09e84b08077 0x1d3201dc31d0076 0x44312803b0202 0x2fa40d8403b81de) (w 0x1894071831d1462 0x1afc12f86170022 0x2fac0d84183805e 0x189407186bf17e2))) (q (q (w 0xe5c083424d8022 0x1d34606838d160e 0x1afc0c1824d01b2 0x4431280e3063a) (w 0x1acc4cb4107805e 0x44312803b0307 0x3d408d874c849b 0xa4e0088625063a)) (q (w 0xf8a160c03b1789 0x198c1d786870d9e 0xa4a1a7c61706ae 0x1acc483436581ce) (w 0x22c40a6898086db 0x32640b181d700da 0x1b0c40f87390216 0xe5e359894e871b)))) (q (q (q (w 0xfae07580fb0e99 0x1d3412f862f0c19 0x1afc1148241047a 0x18944df86270c32) (w 0x41c008862906ca 0x1bf40eb8b428807 0x191401586028a4b 0x10c02486870192)) (q (w 0x26bc1f58663041e 0x13ac114889d0c2e 0x2da442b824509ba 0x1c245b8828d1c66) (w 0x1d8c3db880b0f3e 0x42c0b187350e6e 0x244c03689bf05da 0x9141a740499316))) (q (q (w 0x1d8c405879f16e2 0xc7435f87350e6e 0xa92107c9bf05da 0x27424080cd085a) (w 0x185c31786751a6a 0x3ec1f5825f015a 0x215c45f889d1b46 0x41ec0e581d703c2)) (q (w 0x1b4024820f02ce 0x256c4e1836510fa 0x1afc16089131316 0x18943138619063a) (w 0xec01780110c52 0x12044684049820e 0x22fc31786750cb6 0xc741ab82d503ae))))) (q (q (q (q (w 0x50e0368142841f 0x100c12f820f0c2d 0x227407580fb07d6 0xc7435f814303c2) (w 0x262c3148913005e 0x41c4ad8625137e 0xec1b2887d0092 0x22fa0a1c0110c4e)) (q (w 0x50c085814d0a4a 0xbb443e89a500da 0x26fc4ad83650142 0x189c4cc89131316) (w 0xec00886290c4a 0x3dc20a1c049020e 0x2b2419b420f84b6 0x15ec10786170ce6))) (q (q (w 0x119c0a7874d0482 0x1894071831d0d7e 0x83e024802f0022 0xe340b180a11731) (w 0x1b0c40f87390216 0x21c40508872854b 0x2422152c2a50583 0xa9416ac9070142)) (q (w 0xa4c10782a58e0a 0x4431486270c32 0x50c02481070076 0x51c09982a4841f) (w 0x18a43138619041e 0x124083803b0022 0x8fc30b41338286 0x13741228da30b2e)))) (q (q (q (w 0x2dcc45988931322 0x72c0f081ef051a 0x323403682ed1d46 0x1afc4bf8997131e) (w 0x1ce418e82c10d66 0x206c405881f0ece 0x2e1416a87050d86 0x41c0a1813306ca)) (q (w 0x1894314802f0076 0x12400886190c4e 0x41e11e8eda8077 0x198c3048aff06ad) (w 0x20544f886bf063a 0x4430c81330d86 0x30343a641338286 0x185c12d825f1592))) (q (q (w 0x189401780e30266 0x1afc18e80490022 0x2bbc2fe40118076 0x244c3f9898a805f) (w 0x1ae44e1403b8f0e 0x266405089a48093 0x3a407b84888267 0x160c2c78f368287)) (q (w 0x8fe1918a74841f 0x12e2146c0ef0a55 0x18ac2394293883e 0xa9620584090e9a) (w 0x293c16d8b890631 0x29e472142d583c2 0x27b41d381fb19f2 0x22cc16a80e11126)))))))) (q (q (q (q (q (q (w 0x7c46f8795030a 0x56402c86f10142 0x237c1358318830b 0x56402c86f10736) (w 0x22ca16ac01f0142 0x6144a7431993ee 0x61600f80a105aa 0x353a16ac2190755)) (q (w 0xd3e103839b0dea 0xd5e6388bc90e0d 0x193c0c980310f11 0x193c31885fe8063) (w 0x66c478822306cb 0x160c2c7882a8337 0xe360be81c48447 0x38a1d5c81301c5))) (q (q (w 0x16444d04403905a 0xa3607c828c885b 0x1f8a233c5771e51 0x53433c44b9840a) (w 0x14f61e4867e8a57 0x232a290c5210ebd 0xf2c0d845778c56 0x9ae379826a8363)) (q (w 0x2eaa112c225152d 0x1bcc42446098b2e 0x6d627e81b48c17 0x18b2306c63b0c99) (w 0x1af4479462d8d46 0x4f609e834a8c5f 0x36721a5c63d0cbd 0x1bdc185463b8de6)))) (q (q (q (w 0x169e24985a68617 0xba2320c2eb20b5 0xcd437242e99716 0x19161e18692866b) (w 0xed2326c1ed11d5 0x187c32543b582b2 0x9a60f482688c97 0x197e48a861d1381)) (q (w 0x14a33ac41d1251 0x14e34d8611058e 0xb1e2c385c3078d 0xf1e4c6861b1381) (w 0x2fe233cc0090e99 0x245233fcf470472 0x247a343c98d0c42 0x169a348c9370022))) (q (q (w 0x235c12e8e95083a 0x239c51245a78cee 0x1b2e272873e8d27 0x18c02d8f0b0e1d) (w 0xd641a046cf82ce 0x1af43138a2c86b3 0x1bf604f896c8db3 0xe3c387c09d0359)) (q (w 0x360a1c7c3cf140e 0x332471347298de2 0x14a39fc1e10772 0x183c12082390f66) (w 0x18940c990530d7a 0x1d4e0f28de280a7 0x1d5e27e85c50bd9 0x1d7e1de8a1f1449))))) (q (q (q (q (w 0x241a3c1c3951b9d 0x293a3c9c915003e 0x1f7a178c1eb05e2 0x1e141a2479584be) (w 0x161c2b0478596e6 0x160c6be458782fe 0x1ad449747a58a3a 0x217c52682788f53)) (q (w 0x1fdc36b47b38472 0x2eea3dec72f0e72 0x2347b340838106 0x1f7c07782428f8f) (w 0x15dc1498a0b00fe 0x15de32f8687083e 0x11da3e5c8f91a35 0x144430c841f0aee))) (q (q (w 0x15de5e1865f0d0e 0x11cc221802d0fbd 0x107c50580e90106 0x1f3e0168a0a8107) (w 0x340a3f0c5811336 0x444a386238c46 0x14344d887e10486 0x15dc42c82931416)) (q (w 0x16044cd808310fe 0x186432f8687122a 0x1b2428e86ae8fc3 0x3c6c14a8f330646) (w 0xa4c47c86bf1972 0x188c42c42938cea 0x251c041887f0aee 0x24542c0899b0526)))) (q (q (q (w 0x15de30c865f0d0e 0x26c43d28daf1e65 0x107c33a87e10aee 0x197c30c85811336) (w 0xa4c33d45778d0e 0x2f0c35e843f1bee 0x15dc4d386190c47 0x16fa2bbc6870cbe)) (q (w 0x93633b824d0526 0x91423880571049 0x26c2149c45109ee 0xa4c79987a508ae) (w 0x19d4114887f023a 0x266c505841f0106 0x251c31189a70b02 0x20e2bb8915049a))) (q (q (w 0x16044cd87cb0f51 0x3c1a041c0830886 0x107c2fe82af1a36 0x110c2c0899b1416) (w 0x107c420424d91f2 0x20c12686b31336 0x93665087528107 0xc7407a80e71fb5)) (q (w 0x115e07c8bc28527 0x2a7a238c13f1b51 0x115c4e145fd863a 0x1c340878c9888af) (w 0x1ce463887a11d5a 0x188e0f086c3103e 0x17c17a85dd04d1 0x1c9c386877315ca)))))) (q (q (q (q (w 0x293c60d86450a82 0x1e843c789f1145e 0xdd41bf8119021e 0x249440f8815103a) (w 0xee40f786c31246 0x20041768ecc80bf 0xce44138c19045e 0x112c30b42698232)) (q (w 0x9a400b87df05eb 0x3bf465482450cc6 0x227c1c580eb1c2a 0x26ec14d83b91862) (w 0x17a134c92f0d7a 0x1ad4134805f8c46 0x26ec4d389250232 0x19144918339104e))) (q (q (w 0x207c3d08a4f0f1e 0x27444f88bcd03de 0x17a134c6c3102a 0xce441389250232) (w 0x4c0078d2080bf 0x1aa43628add154e 0x158c24c86e10d46 0x19dc60e86ff02e2)) (q (w 0x201c24a84371d9a 0x1d643ad87690f5a 0x8bc12580170eaa 0x385477e8ca9048a) (w 0xf642ea82690716 0x2f3440e87b906e2 0x20544f88c1b13a2 0x249408c86b50536)))) (w 0x293c3228339104e 0xee43c78c310f42 0x7bc49186c3103e 0x117c6b100be)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,212945636025492529259076435972),(4,119860593524869),(7,119860593524871),(8,1499317),(9,119860593524883),(10,702641815212294172),(15,139102516093015),(18,1044949476249747589),(19,8154397717272777048200),(21,116561655931021),(23,1062977070039736526),(24,1139543211708678344),(27,1157564208629350464),(28,812187197062818173496804843588),(29,131954818482281),(30,262462633281657466569179332624),(36,16912416821),(37,277330607474187983474303238160),(38,963883583378350223),(41,72846562344928217310609589),(44,139100301754455),(47,299613529878641466431978577945),(55,178283314408939000453610389508),(65,9298203958775357866105),(68,2150158270771006118245676999884844),(72,139103321989303),(74,76472860093842898354847876),(75,47193029724323313617888399344764321796),(76,62871559003799854209179781),(77,71334740884036637108084869),(80,16979255381),(81,68010157743385838343037070),(82,60479448473670),(92,67103020661321796974485639),(93,15237830325993479004185),(94,8080529691580627828895),(95,122607224676495),(96,1261043631738003478),(101,7674638254518985408648),(107,154485075001366),(110,120410953392275),(111,1736829),(112,1153060607929049247),(113,1966243),(114,513186687580872898765867060572174262935560),(131,139101375733933),(136,702640713217089569),(137,119996218070693340481052697),(139,1445703313504264223),(141,100617260572807),(150,14647106643980540108804),(151,37480722203628425615786028),(153,139102583947384),(155,13577884560991651110985),(158,968374535937269895),(161,959380530956279942),(169,5829873724570430832665),(170,589329579607391381585192493064),(171,36573843357963167568568345),(173,1108007568553976006),(175,36574175475913289959284768),(180,435580207154399965940830382033066233430045),(181,1396163716931985415),(182,1139534415212847257),(184,4464580493531446640672),(186,2150128559605231334346751075393563),(192,122113314206249757130006560),(193,131955623403632),(194,76473450434645265754808345),(195,12214509622),(201,16175169732),(202,29319587378409656904007692),(205,16980189347),(206,1153060607929049303),(208,7181353014),(209,77380587498735597725696160),(210,138003139313814),(213,9335137974922383736992),(216,869299743725363362),(217,3468280650071825137689),(218,76472860107361394892087380),(219,1860034479222349849),(222,138554573168781),(228,2150098843603716459575852614696964),(234,138004682817702),(249,138549739823144),(254,9335034403677772824780),(263,8302030245798761267240),(266,9445818456959310045329),(270,421967749017621098016838501415330152333316),(271,127557577539748),(272,138554572218480),(273,1013431426489106552),(274,9445872482559699771552),(275,9445746396066402181280),(279,299613529878641466431978668057),(280,6004316231097827095129925926305796),(281,64986884071757018981220502),(283,702645111263600673),(287,860288146155643045),(289,810742502202318980),(292,7748187509764683358677723158773788),(293,1324083581899038726),(294,36573843258877927512842257),(302,16174997711),(304,819750800968704134),(309,9335137979321101549730),(310,8302021238599640678559),(314,1139534415213011140),(321,12987016787980898795549),(322,1806001728584532012),(325,4169401060404111065105),(326,117110136160280),(327,127557778727047),(328,1819512527936544812),(329,9076694401208408096921),(330,102266259734690),(332,118211795648564),(335,9335047913926496157736),(336,111225344837124888237309997),(337,65894242622850079749456006),(338,7416320781044350500996),(341,8302025738897511932049),(344,918838238302544004),(345,4464440867097980248089),(350,210013029539887),(352,1139528367697231896),(353,9961593115210722435078),(354,1720576275800375374),(355,9445746396065931976861),(357,111225344864155832655675433),(358,1153027619224346784),(359,115465034454120277624938558),(360,1080995316638531785),(362,9445746393866841890961),(366,1441187618040913952),(370,1108017465299419334),(371,959376676624957468),(372,14648255077280829923332),(376,11806425149669824995345),(377,210014103363639),(378,1108016364646613127),(380,2515281262251981731506388558430236),(389,72846082535908821832040607),(394,1139543211977121952),(395,12986944728737795022865),(396,954849988260298807),(397,14228062261),(404,8191322758108935544991),(408,9445872508950931841197),(410,9445872506202152796341),(414,19647332212727234408218646),(419,1261061224729354257),(421,4132570614954423861292),(422,104465886920854),(423,9335065917328211591327),(426,2892057),(427,983009019209995691255138557970),(428,1396149423549374486),(430,1878035133500973082),(431,139100301295703),(432,139103791849673),(433,117659824758836),(434,139104395796644),(435,4464621025926817513503),(436,16107044949),(437,135254024609947),(438,116559507824680),(439,62569327476838052316414088),(452,307041168638452088749129302044),(453,307041168527758110209454997532),(454,67102393593621030745907342),(455,4462608015390717002396293422858385),(458,1139514621251829917),(459,116561118437440),(466,9335016377178527531072),(469,16980148387),(470,227052842434582),(472,14905446628856175190060),(474,10331077493571463618582),(475,2398346975798534316054),(477,7822320286348798533641),(480,210013029621791),(483,9298239987019668201577),(489,1139534415615606869),(490,8855337961076086874140),(493,279807698175895012607363776544),(494,8855337975369738035254),(496,80273342496881),(501,131953543323782),(503,139102448975959),(513,14295834787),(514,32039854985043498058162180),(515,15570968781),(516,887298196832829572),(517,896305396087570564),(518,950348591616016516),(523,80273342496853),(524,1459212463857246212),(528,9076811512392852299977),(531,9445746392766927315089),(532,34154847921514999659601945),(534,1139534415615606868),(538,8228207237958192406661),(539,1468220762757849094),(541,170437120548886),(547,1736757),(548,163),(550,963883583378350214),(552,132505044328614),(553,9482765956958927716392),(554,626465669888815059372287918226),(555,138550613057660),(557,1062957276884009128),(563,139101174407337),(564,9445746396616157946057),(565,549703412597462412191520178318),(568,968384431541919879),(573,12839492374438441811996),(574,77380144848943670346965168),(575,15053020595190753755202),(577,923326993851793540),(578,279796514173050877211660460054),(579,2251609936497483573855380341899308),(580,932334193106534532),(582,13909889920022704799799),(583,986377388634980484),(584,1139534415213011077),(585,119860593524899),(591,98967322140813),(592,10201243672),(598,138552693170260),(599,14647043593583743614985),(600,100617260548231),(601,8560063959507563290756),(603,77380587570808036982833302),(604,8301967182756440096913),(605,130856313733159),(606,12986944728737794744349),(608,1044949476249731207),(609,1860048774350102601),(610,120960709206212),(616,131406069620886),(621,1085485721589112977),(628,139101174259764),(633,2271892346101135253292025345753104),(656,1108009218089869447),(658,2398292919408463626248),(659,1720513058646966366),(661,968380035039117471),(663,16980295765),(667,1265564827444183072),(668,1139543211977121961),(670,9334921798841399500947),(672,14905446628856040898589),(674,122060220711062),(676,4464548955136492544025),(677,1013428127551529110),(680,9445746393866841956512),(682,1891562427138105370),(684,74357203016031898994720918),(685,106389641527148872808505361),(687,1135030266232430748),(699,1134999473396588649),(700,12986944727638283395101),(701,1139530566318071941),(702,10921269704093625294886),(704,16912449621),(707,75566165760667020611018909),(723,132506252402889),(725,12986944727088862855199),(728,8855391985029087920169),(730,12986944721041146249247),(732,188022595969046),(734,557140423225784329681402740870),(735,14228553849),(740,76472860093845647872565441),(743,89464680084040120937947153),(745,6715326495144419672197),(747,11806425149670295044137),(750,1720437186572705854),(752,1335420),(756,122113314206249757130063904),(760,80273342496821),(764,13023815693936053395461),(765,7932987261437885997188),(766,968374537346662550),(770,8043748802220925706402),(772,1139534413736198301),(773,76473450380641657678979229),(774,4575283464424686731308),(790,9335183037306198368418),(791,999917325649174660),(796,14905446626656480772125),(797,626470506366834265832541364386),(799,76473413590753348012212412),(800,3837215523849770311697),(801,9334921801041160978591),(802,170427993694255),(803,309519165997544756919495245870),(804,279807697917532493240246542368),(805,65804249997893968256935446047940362281),(806,3579082721601907793937),(814,138549740380200),(816,1135039063399170220),(821,4464580488032076357657),(826,16174915785),(828,8855419053362740609158),(829,9076843028242515689623),(831,8560244123285545361540),(832,8302016735000147902669),(833,1002816059322052936641384955910),(836,127557644492933),(839,1720435537305149471),(840,109955995058228),(841,2398346975798601441302),(842,4464580475937247166496),(843,10330613578273650876441),(869,12986944723789791436832),(871,123622995561076170835623961),(873,10330424396301230874632),(874,74357129229031411410845828),(875,1860180166660710432),(876,14430052518),(878,9076811512392852299911),(884,1139528367697477686),(894,61964864567030738534408327),(896,67103020796430335752716433),(897,8892168410377017901201),(898,1139528366354800704),(899,1787965337157812228),(900,911223011752229737491532685329),(901,229249919402003),(902,1823994134176776196),(903,66497856833787026402918545),(904,436884901539864605),(905,11806208974137992618001),(906,1139533859148005463),(907,3547445),(908,9076798001593970114583),(909,262472608284849956900842233900),(910,3318029),(912,15089787958356128948230),(913,3481873),(914,3547409),(916,9335137998564702724284),(917,3023159),(918,436900847075967008),(921,3449113),(923,3514649),(924,3547417),(927,4058576463180920496153),(929,3416349),(931,3547421),(932,9076798001593969795207),(934,131951194325124),(935,58337349278960148035158152),(937,11806208975237504278545),(939,8302025743298712567953),(942,127556839039062),(943,423374103127523359),(944,2629929),(945,3481897),(946,3579082725447983898646),(947,3547433),(948,14499618272979467206722),(949,1783483730447679532),(950,729663412976517205),(951,1819512527466643500),(952,1842030525603495980),(954,152458630924802334858062705820768063848457),(955,13577884568688433569833),(957,2213847999418753818632),(958,3449141),(961,76473782525628771802038429),(962,2292093043198753985496359578574870),(963,1080973873006977129),(964,16980517028),(965,72544109425494189019381894),(967,3547447),(968,14942340130748496445506),(969,6198664521646495924264),(970,9297983263700442710140),(976,3547457),(977,3252549),(978,123709756711113),(979,3252551),(981,1107999321075605670),(982,3318087),(984,4169432582853663203336),(985,8560158544446459527330),(986,3449161),(987,3481929),(988,3514697),(989,9445746393866908999839),(990,154487893909536),(991,3318109),(992,14610298737421724516418),(993,16912416853),(994,756685010740740136),(995,7416460411876467294361),(996,954843394345042004),(998,2793793),(999,14295834757),(1000,7140101491894567089407810211127321),(1002,1335320),(1004,1139532216055480440),(1006,864771401797632064),(1007,1134987379439861884),(1012,963850593599782998),(1018,819735405523927094),(1020,684627416702812184),(1021,436899197338763296),(1022,139104395755684),(1025,1008886589873487968),(1028,436884901674033174),(1029,3481969),(1030,1139543209829343394),(1032,62870046294216368882516103),(1035,3449209),(1036,2629913),(1040,104465886970006),(1041,53331683188767),(1043,1491011),(1044,34156213156235533949059120),(1045,119860593524856),(1047,12986944728737324965905),(1054,80273342496893),(1058,138548666638360),(1059,1441187618913443888),(1065,12987016787982040137801),(1074,1585320400517324825),(1077,548888),(1078,1860034479222349855),(1084,62871558931741709610090631),(1089,7637744768020833730696),(1091,7785431311701242953865),(1094,1085485721992159433),(1100,227055661408278),(1105,77378373722796522057474193),(1107,123160269267102),(1109,1108005919286091926),(1110,9335137989766461898914),(1111,711649014467035166),(1116,513186687438883620103046252620795215085593),(1117,123709488251087),(1121,9445818456958840709280),(1123,99516071067732),(1124,1585320401323024457),(1129,1108009218089869462),(1130,1004420928699408543),(1132,118211594076295),(1134,240188780329932554224498057238),(1136,118209782268051),(1137,176477925023799),(1138,12987016787981436035104),(1140,12987016787981905879113),(1142,1013410532143865992),(1143,373889326887302675329947213832),(1147,1153045214430617760),(1149,436899745081057309),(1153,36573843403009610410622993),(1159,7748613360533734592657328120717320),(1163,1585320401322631193),(1164,5071152112789361026919940131930246),(1165,103371459602790241704534038),(1166,812155769086973621072208404548),(1171,8032705744873831626048321559461917),(1173,8302034753246813462673),(1177,11806353092076257116189),(1178,1085487371259592909),(1183,131957436039359),(1184,31435023117833409923325960),(1188,8228180212511533465736),(1189,959359089875402792),(1195,77380144799400223604727961),(1200,77380144799400223604736153),(1202,9445818456959444811983),(1204,4464580475937112719391),(1205,16979959977),(1207,11806208965891655467037),(1208,477898356109135971996419629198),(1209,206716306792489),(1212,80273342496888),(1244,1139543211976859805),(1246,76169447826614099730939934),(1250,116561924391109),(1251,626473226449950868908974514229),(1252,3579091739244308406280),(1253,1107989974220185750),(1254,210013029589023),(1255,64987400661665223802036359),(1256,3383639),(1257,3383607),(1258,1400637077976170504),(1259,154485544902678),(1260,279253415614423062),(1261,210013230915615),(1262,170427993677865),(1265,1153060609606951132),(1266,1153060609002791125),(1267,1445708812404686877),(1268,423386195876323350),(1269,23019110462),(1270,1139534415614607388),(1272,3383679),(1275,5838921759),(1276,981885336094474395),(1277,194071185047614),(1278,68010121088617062100770900),(1279,1067469668241768532),(1280,1153060609405583580),(1281,9297884160865784561694),(1282,1013397337601654920),(1283,869299742987010207),(1284,869282149525799048),(1285,14295834788),(1286,29319845686869884366176268),(1288,725145517147291678),(1289,819741999438700567),(1290,869283245211238424),(1291,15089914069593136472110),(1292,34155733495842073737429017),(1293,4058720597062372016160),(1296,15200626076827186176032),(1297,3416405),(1298,1441187618913255455),(1299,139104395796676),(1301,129755862565033),(1303,3514721),(1305,1445708813008764960),(1308,11807303351597028188192),(1309,77380587498728999716487330),(1310,532369531816794499237045960839),(1312,279803768797938281253037219872),(1313,999917328266420359),(1314,210013029670967),(1315,127557644353669),(1316,423374103261872160),(1317,84118277095452),(1319,1441187618577842208),(1320,1860039978256883737),(1323,900804043751358516),(1325,1153060609002799292),(1326,423386195876323347),(1328,1080948030725324852),(1329,262470492037476332793191841836),(1330,968374537145360519),(1331,9445872513898734166197),(1334,9445872513898734067869),(1338,105015844151461),(1339,3416373),(1340,9445872508949925167261),(1341,9076766473647195152519),(1342,110514207752328),(1344,4058707070319363227680),(1346,7822144650911939199040),(1349,9445872508952140120272),(1350,761192459464155256),(1351,9335052421375286984858),(1352,9445872500154973159629),(1354,4169292959169311350801),(1356,227055460081686),(1357,194070111248406),(1358,3579091736498750619670),(1361,436896997979717654),(1362,9445872482559699689625),(1364,11806353092076122857501),(1365,170428664832038),(1368,554661822473859659052858130574),(1369,127557644656804),(1371,188022998622278),(1372,711652310518341665),(1374,1441205211434975263),(1375,257520848090887012944982867976),(1376,257520848017045989606123896840),(1377,51681207705638),(1378,900803498021822473),(1380,1139514621721690274),(1381,1080973869852729385),(1382,1139531116677685405),(1384,23690199102),(1385,1000289707808124493122297569312),(1386,3514711),(1392,1589806406750928928),(1393,12987016787981905764384),(1394,544992731664162824),(1399,119861063303365),(1401,1108005919286321330),(1403,1441249191900200992),(1405,103366375415972),(1409,99136086609449551411879961),(1410,99136086640987943144570948),(1411,869298644079460514),(1412,9445872506201683009693),(1413,9445872513898667016349),(1414,53330005188633),(1415,34155733401264833905893401),(1416,71333560125763489279221905),(1417,1265547233580154912),(1418,756683907134595081),(1420,3579082725447983898632),(1421,139103791587492),(1422,864776896871931929),(1423,18740379517029239962648584),(1424,3579051193653321211926),(1426,257506036793998641153001570312),(1427,66800826311576019543400584),(1428,120960709206217),(1430,139104395894985),(1431,10330424401798990340103),(1432,512564606734553706001419346056),(1433,34156249905595844747378692),(1434,8302025743298779676831),(1436,2398355979149565435926),(1437,139102516781220),(1440,139102919499972),(1443,1855536378965319712),(1444,62870636653085369849487502),(1445,72845455256526777146785932),(1446,53330676514847),(1447,963862685744357416),(1449,194065949990920),(1450,8855139752659871146012),(1452,4868332964281059952614886513688712),(1454,999887088877985934),(1455,1108007568553975958),(1457,4169450606599027941417),(1462,9445818464106941358256),(1463,34154847844943360432537625),(1466,36573843402994766265679897),(1467,9445602259984048185489),(1468,1153060604975915181),(1470,15571001477),(1472,1108009218089869510),(1473,135254360244371),(1474,118210789040275),(1475,968374535333118072),(1476,1139543211977023664),(1480,76472860116356498109776032),(1482,6936800029962537058424),(1485,91819959591047),(1486,77380144857966263838302384),(1488,626462042594428500469887541273),(1489,9445872500153832251552),(1490,77380144655277888233537695),(1492,9445818456958974943392),(1498,4464621025928227135520),(1499,135255500595335),(1500,1153060607123661005),(1503,36574175444402937182822425),(1504,75564874335441879278280861),(1506,16913170553),(1507,1153060609606951100),(1509,127554355798149),(1510,1540284404713578521),(1513,9445872500153832145056),(1514,1067447680156934276),(1516,14228103288),(1517,132505581174950),(1521,86869472370743),(1522,869295344940499094),(1523,515043811359123902082040602744),(1525,1107986125795221654),(1526,1080981016073895964),(1527,104465887019183),(1529,1044949476249239687),(1534,7047444454062500708488),(1536,1139516821281816738),(1538,869295344537821337),(1539,1076480171736342663),(1542,103366241173637),(1543,99136086640987943144554504),(1544,3394583752916427022344),(1545,3579051193653321211912),(1547,869296994543485073),(1548,14647012062339038109700),(1549,210013231210558),(1551,7822234725106060394580),(1552,1139540462862303411),(1554,127556839186565),(1555,18777455051249496808386898365258080264),(1556,11806425149670160670752),(1557,9335065917328211648672),(1558,135252212474006),(1559,869296994543140880),(1560,1396149973036507155),(1561,968380035039142047),(1562,7932969245937045520414),(1564,1585320401255530525),(1565,1585320401255964704),(1569,194070312574998),(1570,15973671113),(1572,725166955476254736),(1573,1720435537305067551),(1575,122060220809351),(1576,7674777890300112208007),(1577,1004420928095117432),(1578,981897982156210240),(1581,53199119357155448965939336),(1583,118210990121107),(1584,170427993546777),(1585,968387732626989206),(1586,968361341193584760),(1587,25635987503),(1588,122060220833993),(1590,1139542110049312935),(1591,9298127387684947132540),(1592,1261030437799796741),(1593,18858582120),(1594,139103791653037),(1595,8032705744873831707113114852130845),(1596,1139516820879220900),(1599,6653437518338606477285825278181382),(1602,9335137996365679403184),(1603,99135754491495030974652441),(1604,1720568578212225056),(1606,1261048030589878297),(1607,99135754568056224505602065),(1608,10330505479785952755729),(1609,9335137992515777699993),(1610,968378385771700374),(1611,9298118379385845235836),(1612,544992731664162838),(1613,31433842382078812738494472),(1614,3088713),(1616,21542936680),(1620,210013231112254),(1621,9445872497405590012092),(1623,981897982156275784),(1625,76473450290564167573430425),(1626,14905446628855839596585),(1627,968391031162069127),(1630,9445602263833748308143),(1631,257520848090832965900827885576),(1632,8855446076609772716231),(1633,702630269400129597),(1634,8191322758107928494200),(1635,968389382095954055),(1638,3579091732647238639624),(1640,63472786966907651102848931733105393708),(1641,17614238568165740544017971682778382365),(1643,2398355985746635202568),(1644,1139532215585316984),(1645,1139540462862303419),(1646,7933018794881413316728),(1647,2398355985748178763798),(1648,135802303979684),(1650,1108016364646949030),(1652,119860592836685),(1653,16107044917),(1654,77380144655278989489987729),(1656,122060220317767),(1658,7933059317931673108508),(1659,1085487370991116408),(1660,76473450434699699634307231),(1661,1153060609002537147),(1662,292768063391211537),(1663,170428664832022),(1666,14942340134597927993410),(1667,14610298741271156064322),(1668,238048428613670),(1669,9076798001593969721415),(1672,117110136160284),(1673,905298849701363728),(1675,1080983771162443888),(1676,238047958655001),(1677,959376134184910982),(1678,9076766473647598149791),(1679,8560226109437932347527),(1682,129757204881572),(1683,999917325649100932),(1686,72845455265533977341075596),(1687,53198639737299335484866695),(1688,7895918079571503816727),(1690,131957436063918),(1691,1396151622303997977),(1692,900799098364567561),(1694,7674638256168252850309),(1695,74356059200793093166407842),(1700,12986944728737324933137),(1701,633901772974222061043531022488),(1705,9445746389468392448153),(1706,9445872513898264404125),(1707,111225344855152483302244369),(1709,720663361822457991),(1710,87421443252359),(1711,279807698175895011507852148768),(1712,968361891083722887),(1713,77380587593326034985533609),(1714,1139548159443697837),(1716,132506721886381),(1719,1108003720128938134),(1722,995348850271567904),(1725,58337681405932862709162129),(1726,120960574963913),(1727,99136086640974748669124625),(1731,100617462063261),(1735,1540278906014588953),(1736,120960574963845),(1737,1261061226339966998),(1738,11806208971389683367967),(1739,1531277205324726301),(1741,1044942877770449028),(1750,1139548160853287132),(1754,1153060606586691772),(1755,12101681149487780249668),(1757,13577871053491303743536),(1759,66525352976425),(1761,1139543211977179324),(1764,1139528917520589001),(1768,1697904892972556313),(1769,9445872513899807908013),(1770,77378373745318368619258009),(1771,1139534415078768836),(1772,139104396050596),(1773,1139548159443837116),(1775,1108003719927685270),(1776,29319919527907518419558425),(1778,1108007568553951367),(1779,999917328669073543),(1780,11806353092075787255839),(1782,1108003719927357575),(1783,10330505459994743455761),(1787,118211795820694),(1789,74357129229057803783684231),(1791,1153060607593439420),(1793,968387732828315783),(1795,1044945627622998151),(1796,138003609215111),(1798,1013428127148531847),(1799,999917329071923353),(1804,65894242622850078675615876),(1805,1261055728110739464),(1806,1135039063399170237),(1809,111225344864159681416273961),(1811,210014103412791),(1812,72845344589573134576918664),(1813,1540282755445891091),(1815,9445818463007429746864),(1817,89464347903039054343864345),(1821,1387137825308483613),(1824,7859249834636969386117),(1825,981901280825409620),(1827,131957436039345),(1831,262470492037476332793527459884),(1835,76473265944715673285705885),(1836,206716307120201),(1837,981897982155882520),(1839,1013429776953188487),(1840,36391186522030295863961056291794813060),(1842,1261024940040331286),(1843,9445746396615620960409),(1844,12986944728737324982289),(1846,188022998622230),(1848,9445872497404247711913),(1849,9445746397716005118153),(1850,9335065917328211706009),(1852,188022327271455),(1854,138553498476640),(1856,711654512695975969),(1857,1540282755446136851),(1858,810733705035440260),(1859,9445872504553221038268),(1861,77380587593326032837787810),(1862,9335137974922786513058),(1863,61147003104704681136571173945312116802),(1864,122060220211335),(1865,123709487833235),(1869,76473450290564167573381265),(1873,10330568530181138620424),(1874,1585320401457225760),(1876,8560253137630484152392),(1878,1000352269719158940293994381341),(1881,262470492037476332790507159556),(1882,12986944719391476154397),(1883,122060220588179),(1884,2292187139941215097370564656316460),(1885,7859258844035449143429),(1892,1108013066111729799),(1894,1648379043718479921),(1896,135255902707751),(1897,93096733982835397384241205),(1899,9445602263833748168857),(1900,210013029621815),(1902,8215069155850231684807248299835396),(1903,59847953106111429574983815),(1907,210013029638203),(1908,135255904026759),(1909,34155733486834873878650888),(1914,87971199082632),(1916,14610330271413866733609),(1917,119988581118654520838250505),(1921,896324638614970502),(1922,8597088059192209932432),(1927,871608923411475771952847912968),(1928,544975689837969433),(1932,99135754491495030840434713),(1938,1396163717401862163),(1944,77380587377125211902304409),(1945,1135026966690889852),(1947,981897982156013608),(1952,14905446628856040955950),(1960,103366375415977),(1961,860288145685758111),(1966,9298172442926566744188),(1967,869299743725289634),(1972,10330568534580795875353),(1973,1153060609405624508),(1978,210014304714799),(1982,77380144848943670346776751),(1983,1157557610485874752),(1989,824246153117728888),(1990,1108017465299157158),(1991,954863736786706567),(1995,1108018015054979238),(1999,1013432525396369528),(2001,436896996973273113),(2003,752181411314696312),(2005,9445872497402972487837),(2013,1044951675205755049),(2016,12080291892),(2018,34154847921516098097430545),(2022,139104395632809),(2024,8265145769249046364316),(2030,9297983259302731743356),(2031,13577744987886713684072),(2033,12987016787981905371153),(2044,1139534415615606904),(2045,1076480171736399992),(2049,596757223385373982377452494998),(2060,28724551774),(2061,5192923329041194570875023077540002),(2062,4169401061502011777041),(2066,47830836420633),(2071,6862963503626974257287),(2073,702627519077785685),(2074,13490266245),(2077,127555631194287),(2083,8264843959344669401113),(2084,1139540462795194525),(2085,130857454583847),(2088,549700692145365843807275499662),(2104,111225344837133135849709616),(2106,1265559328208117785),(2108,1139523419156750481),(2109,1261048032200433681),(2110,1130507972356915350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2600730 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2722134c43d08e9 0x1adc2c0449980da 0x197e2218d1e8c47 0x2aca343c30d0e05) (w 0x11fa364cd9b0046 0x188464346cf8d9e 0x1c0e04e8b4a8dc3 0x17b2089c1130f81)) (q (w 0x137c2f147278a26 0x248414c83628eab 0x3c6214cc92d1f82 0x2f521b1c4e50822) (w 0x164c49542b5856a 0x1a2c14e803c8823 0xc7c05e403d8d0a 0x1acc4c740bd9af6))) (q (q (w 0x145426480b8853b 0x1c406780c7094e 0x129c05440b9815a 0xa1c17e8bfd019e) (w 0x129e3788a8a85fb 0x3a942f1829b090d 0x1a3c15e8c1b0782 0x1e844f88a2f144a)) (q (w 0x292440f8815103a 0xa6215ec3bd03ba 0xe6c14c4487960e 0x1a3e0778c968d17) (w 0x7c47c86290f65 0x1d6c12c868e8eb7 0x30343ca475b803e 0x23e458380ef063a)))) (q (q (q (w 0x23047ee89bc8ee7 0x30343b99025128e 0x227c18e88f9160e 0x115c43f894701fe) (w 0xf2c18e8bee8ee7 0x1a3a1e5c773128e 0x1a3a3b9c9a7029e 0x1b043b983531bda)) (q (w 0xc741e589a70a36 0x383446043cb928e 0x78c0e6898d1362 0x275c0b1816100da) (w 0x20e31380828ee7 0x1b7629086dd001d 0x230408a83c50ee5 0x227c35e8de50b8e))) (q (q (w 0x115c43f891501fe 0x1dce28d868f0796 0x107c39c8a2f0fa1 0x263440f881d0882) (w 0x227c0f18f110d86 0x115c43f89b101fe 0x28bc78789268f2b 0x1ea6361881d0f72)) (q (w 0x15dc48a87730f29 0x1c1c32547738d1e 0x115c0ab887e8f2b 0x15dc48a8083131a) (w 0x20e1e58773134e 0xd720abc6251ad1 0x20c4e1435d877e 0xd9e0ec83668797))))) (q (q (q (q (w 0x12d23b9c6f11521 0xe323d9c50b0caa 0xe3660b8309140e 0x1f2e06081e11625) (w 0x1d323e8c8d90e99 0x23623f0c49101d2 0x36443ee47e3827e 0x28431147e581de)) (q (w 0x1fce03c8d5a8c47 0x4c63f981310e99 0x1002400c5811335 0x1d32409c39b101a) (w 0x2b92412c0fd01da 0x11a468b482d80ce 0x1bd40ce85911b92 0x161e2e185869077))) (q (q (w 0x6742a88bd31a2d 0x7c05089969083 0x8442c985ee9093 0x39c238874c90ab) (w 0x2124110485f81ea 0x2102447c9bf10c3 0x268c110839b0dea 0x26246758299111e)) (q (w 0x21844d14841937e 0x10f621e846c90c3 0x27dc4d1883b0441 0x21040c18207117a) (w 0x26fa110c9bf1312 0x7fc42f483b90c2 0x345c6e489c09083 0x290c2e685cb0d62)))) (q (q (q (w 0x3bc14c81010e9a 0x33ac41d81830532 0x298241dc9bf1312 0x2c3443d89bf0d66) (w 0x88441d88bd135a 0x4040c1422199d6 0x32540a781470e9a 0x26fc43080e30362)) (q (w 0x1ad411089430532 0x1ad414c4221937e 0x70c26b81be9077 0x53c0a3874c90c3) (w 0x22863598870911f 0x3cca45ec6b31125 0x18ac3ae48cb8d62 0x233607f82988ebb))) (q (q (w 0x20a467cc331075 0x20e4d388010eb6 0x26423adc45710fd 0xe6c13548d18d66) (w 0x236e010848891af 0x2672473cea505f1 0xc44f147158e2a 0x2672316c96b0c5a)) (q (w 0x27ec2ef48eb8142 0x3f407683e091e3 0x23ce5b18a6287c3 0x236247cce2b06ad) (w 0x28444a491f8296 0x223c3e849219126 0x248e2e6854c8fa3 0x7742db8a331579)))))) (q (q (q (q (q (w 0x24a62db8498924b 0x24ae2c6859f1c85 0x24b633684450c25 0x24be44980fb183d) (w 0x12160f083810909 0x11cc3098c0708e9 0x25ae4f88e2692c7 0x26424b6c13f0e99)) (q (w 0x35843a648eb91d6 0x25b64b68d2692eb 0x4d64b681351a4d 0x2fca4b6c13b18c5) (w 0xcbc371497d976e 0x1b142c4851d0d5e 0x261e08e8d30865f 0x140427a8e5f0545))) (q (q (w 0x110c5db84728547 0x26560048e189313 0x258a4d0ca51168d 0x2a24b1c043009e) (w 0xa9e06780c9054e 0x19e24d5c9d71bdd 0x286a33cc013001e 0x341c3e089b38cca)) (q (w 0x26f64728eb2936b 0x2726222867b09a1 0x277e4a780a112a1 0x3a2a38cc719163d) (w 0x19b6336866f085a 0x2652125c1190495 0x4643414995801e 0x167c33c49e18a82)))) (q (q (q (w 0x19a450d458d8b1a 0x1e3439b81628b3f 0x16242cc867893df 0x27d6568886493e7) (w 0x17d24fdc5b7078a 0xb540da8a0f885a 0x346441941b58432 0x287e1dd8164943b)) (q (w 0x1022512cd071db1 0x14cc6c8856101b6 0x1406280867881b7 0xd561a383551fc5) (w 0x9a22b0caf71711 0x23fa134c6791cbe 0x2462514c8a503ae 0xa6248cc6c50b12))) (q (q (w 0x2bbc2994a2d8732 0x2f0251ac20f1463 0xe661cc831f0792 0x13121e4ca1d1895) (w 0x2b442ad44c595de 0x1ac4489455b878a 0x28de3598792943b 0x1ac43c94a3f8d62)) (q (w 0x293651f89089487 0x1f12529c43912d9 0x235a52ac545028a 0x20ec50e8915118a) (w 0xa7c32e48d79226 0xffc74683fa94b3 0x11a40ce8f3694bf 0x24246e485910dea))))) (q (q (q (q (w 0x245429489130f26 0x2ca44844a69943a 0x244c2948a1d0f26 0x2c3470188a494d7) (w 0x169452a4a6f90c6 0x245c2ef8e41114a 0x13742788a2f107e 0x78c3618171103a)) (q (w 0x29a448588d71222 0x242414f84390ac6 0x221429489130f26 0x287448a8a6b0b3a) (w 0x29544a5886294ab 0x29bc21c89ce9297 0x252c66388fd083e 0x146c48a8a6b053e))) (q (q (w 0x244c50e87931212 0x252e534890b0a52 0x282c016888f0cf5 0x18646fb843f0d7a) (w 0x28743c989091296 0x19ee46b89130a52 0x326246bc0f91075 0x23f24a5cae51df6)) (q (w 0xa0c683894b119e 0x1e1c486890103c6 0x28bc1b388a50cee 0x19ec4828e59103a) (w 0x20ea33dcb4f1226 0x111419440ff81fe 0x1a72467c51b0b9a 0x1ffc162494b8c9e)))) (q (q (q (w 0x16dc15e47ff8ed2 0x273e68d883a857b 0xdb42258913118a 0x112c4e74a559226) (w 0x290e5218908939f 0x295648986b314aa 0x1f121b6c36d1225 0x29a628d8ebb1706)) (q (w 0x11bc5868e5f1215 0x10c45288fd10c6 0x29ae53d8cc7027e 0x29a401089491e6d) (w 0x150c5c18a6b0f8a 0x155c2988d6f0a36 0x1af4594851b0a86 0x29a64b588149293))) (q (q (w 0x2ca452c84391291 0x1dca4a4c5291486 0x2bbc0c947738a0e 0x16b43aa4a438c9e) (w 0x3c607882988b5b 0xa6252cc5cd1e6d 0x41c41f343218642 0x206c405881f0f42)) (q (w 0x26ec00f899294d7 0x1c541a7835e94df 0x15f41fb4a718a6a 0x42c19d83af1412) (w 0x29c42d78e6d0dda 0x16fc1cd88df03fe 0x1acc00f8e791166 0xff47ef89968afb))))))) (q (q (q (q (q (q (w 0x72c37a81850be6 0x16941d786e70e2a 0x14ec1a08e6d02ca 0x15f4160806d023a) (w 0x1ce43c786b30a6a 0x27c44e8881f0ece 0x1b0c40d880b102a 0x15f600f85bf0736)) (q (w 0x39e41af834f1165 0x7c29a871511be 0x28dc233883a8ddb 0xcc22bec6cd0afa) (w 0xe6c2df43318de6 0x204c41d45bf803e 0x20ee05088df0de6 0x119c13585b1120d))) (q (q (w 0x16405088df0736 0xfac490439b82b2 0xcf43c981e104b2 0x265c122861d0cfa) (w 0x10bc33181850c26 0x2f346c78e270e2a 0x1e343c78ad51066 0xe6c4ef83b90682)) (q (w 0x47429a86cd0c32 0xe6e0ac80590142 0x27440508a510dd9 0x1b0c40a866b0e0a) (w 0x20ea1cdc5350736 0x16c61ec80a1150a 0x28446f85bf04d5 0x1b0c315848c8b7f)))) (q (q (q (w 0x45c3a9462b8772 0x854100884d1166 0x158208bc3b90bea 0x7442b0c86d0f2e) (w 0x45c2168d531166 0x1bc42868c931126 0x277c1dc862b0e2a 0x21c429a89070b7e)) (q (w 0x158208bc0a10736 0x255c4b088b30396 0x2841cd88710de2 0x1b0a2b0c3b9022e) (w 0x1584475848d891a 0x45c31b85350772 0x1bcc79883188ac3 0x14d408b85610e0a))) (q (q (w 0x2841cd887111be 0x15860f08a38822f 0x29e404f8d2d0729 0x1bc467c82c71c86) (w 0x27b410288df0a26 0x2b45a442c78316 0xe3a1cac893125e 0x281c1848b490372)) (q (w 0xc2628489fc8373 0x27b415590790cf1 0x170c16382050316 0x4470d8938871f) (w 0x15c72c881f0e72 0xfac525881110e2 0xe3c4bf835f0656 0x19e44c7809f1332))))) (q (q (q (q (w 0x17542e185c70612 0x27b415582c7132e 0x185a1c7c2050316 0x714028804f127e) (w 0xa641f580ad0146 0x2a3c35282ab058e 0x27b42f6830902fe 0x1ad41c782050316)) (q (w 0x2c7464c40a39332 0x7161d1829882ff 0xa62163c3370531 0x272c14c40fb81f6) (w 0x3e607c8298866f 0x422081c32b0205 0x3ac14c41098656 0x39e073829881d7))) (q (q (w 0xa62077c0ef0531 0x40414c40f581ea 0xc7618e82988203 0xa62199c3330531) (w 0xe4c14c431f863e 0x8e611c8298871f 0xa6211ec23d0531 0xcac12142418482)) (q (w 0xe4e1d382988487 0xa621d1ca6d0531 0x2de414c43a795f6 0x170e56482988b7f) (w 0xa62315cb950531 0x30d414c463797d6 0x19f664a82988cd7 0xa62376cc790531)))) (q (q (q (w 0x344414c475398da 0x20ee5bb82988f27 0xa62475ccf50531 0x299c14c493f9b0e) (w 0x231e463829892af 0xa624b0c32b1b35 0x26e414c49cb9a36 0x277e67082989373)) (q (w 0xa624f6ce750531 0x3d4414c49fd9a7e 0x28de61582989413 0xa62525cfcd0531) (w 0x31d414c446788ce 0x29b67dd829894cf 0xa62538cc250531 0xcac02c4a739ce2))) (q (q (w 0x28ee51d829880b3 0x116a1afc32b06bd 0xcd414c445b8656 0x29e61958d4a866b) (w 0xa6253dce8b0531 0x1d3c14c46898d12 0x8ce11982988e9f 0x3a12185c30b0531)) (q (w 0xcac22a4a7f8656 0x127e195849e88ab 0xa620d8c1b10531 0x1e2c14c434f869e) (w 0x15ee2bd82988f17 0xa6233fc67f0531 0xfac14c428d851a 0x41e083829887d7)))))) (q (q (q (q (q (w 0xa62008c0110531 0x17f414c405380a6 0x115e22b82988bfb 0xa62195c32b0d91) (w 0x217c14c42938526 0x1d6e3ad82988d93 0xa62409c8130531 0x210414c47e58fca)) (q (w 0x20e04182989083 0xa6205ec0bd0531 0x24bc14c468f8d1e 0x1f1e3e3829890bf) (w 0xa621e5c3cb0531 0xcbc14c415782ae 0x19b63368298865f 0xa621ccc3990531))) (q (q (w 0xc644c74299872a 0x9c476884628633 0x162c2cd8678872b 0x162e0368eea88c7) (w 0x19e22cdc9ef0685 0x24be37a8bd311ee 0x27be45980a11169 0x2a0e03a8e4112f1)) (q (w 0x1e2a280c4f50a01 0x3bc313846d0886 0x2a1e3d285010887 0x25e20dec1bd0c05) (w 0x262a544c0ef0202 0x10c6fb4a8b991a 0x4044bc844108de 0x128c4e186b901de)))) (q (q (q (w 0x14c44d2898b1b92 0x27564ea8c60951f 0x1324237811500ae 0x314c4158605117e) (w 0x262c47a8531151e 0x14c60f18557134a 0x128c4154a8f913a 0x1bdc16a45578aae)) (q (w 0x274439988f88def 0x334247cc7970f36 0x27c43fb8c391d4a 0x25bc39787390f7a) (w 0x26dc47c835705ba 0x120a1abca5d12ee 0x29fa3dec0fd01da 0x1ad402448f99b22))) (q (q (w 0x4c06c854a94bb 0x2a46594858f0b06 0x107c2378e9111b5 0x886110895891b7) (w 0x18142e280e311b5 0x160c07186790a02 0x22345488b290b1e 0x22344658222911b)) (q (w 0x2ca42c885830b1e 0x14b629688b2911b 0x25fa465c39b0959 0x140450748db8736) (w 0x21c450a80e11aa6 0xf1408b839b1166 0x1bd42ea857d12fe 0x21c2070c3b9129e))))) (q (q (q (q (w 0x26642ea81850b62 0x182477a8108822f 0x119c02c8a85011a 0x265c30e8907206a) (w 0x26642ea88df022e 0x18b4483410987b2 0x25fc30d8621132e 0x1bd44cc88df0212)) (q (w 0x25fc1cd88708213 0x6164cc81090afa 0x3c142f980bf004d 0x397c03c816f04d2) (w 0x16fc46385850592 0x1a2c4f68b9107f6 0xf645428ba311be 0x61435a86f50baa))) (q (q (w 0x4242be897f022e 0x9aa013c999131e 0x231a05fc68b11be 0x27dc45981ff0fe6) (w 0x31144e482e48213 0x10fc35e87c70c4e 0x4244c7833911be 0x1ff425489c48213)) (q (w 0x1a2c3798a5b04d6 0x6163278728822f 0x2bba134c0a10b01 0x146c13a8ddf11a6) (w 0x17043408c548593 0x3152172c51b1176 0x1f92254c58f0b06 0xb946f284a90d6a)))) (q (q (q (w 0x256c35e851b1176 0x12a61688c4485cb 0x25122c0c8bd1139 0x18ac11945838022) (w 0x23d44fe831d14ca 0x30bc62d42338d82 0x297a2c2c28910ae 0x190c5d245b18de6)) (q (w 0x2222f9c6f314be 0x7a449982dd12de 0x18260f488948113 0x18ae4d280f90539) (w 0x11da185c2070615 0x3a420188870c4e 0x131c0044643883e 0x1f1e2b48cd28e53))) (q (q (w 0x11cc25284c71329 0x147420f86351456 0x190c0748403110e 0x25841b087288fcb) (w 0x107c52e862708e6 0x14742018643110e 0x190e07c87e501d2 0x381a394c4f918a1)) (q (w 0x1d3403c87e58c4e 0x1fce20f80f701d2 0x11dc23680790815 0x3dc074897880f3) (w 0x3c2c4804888ef 0x35f425180f908ee 0x3dc318807909ee 0x100c20f80e90c86)))))))) (q (q (q (q (q (q (q (w 0x1e607c86b50fe6 0x11de2d1864f005d 0x10f2251cb2d14b9 0x233221ec00f09ee) (w 0x143423b44f78946 0x1224206846d0a66 0x18c4201840b0906 0x13dc20f84a301de)) (q (w 0x10f428184c088ef 0x128c538841f08ee 0x261c49d443d8c62 0x19c58c44779426) (w 0x215c48981e310fa 0x140e44e887d135e 0x21642bb86411229 0x1ac41e5875b12ba))) (q (q (w 0x2acc11c85030452 0x158c26084dd0a22 0x14745a0848f0a66 0x13dc538843d0f4a) (w 0x107c20184a301de 0x26521e5c63100f2 0x39f221ec51f0a3a 0x91406b44a38e2a)) (q (w 0x41e437d40d782c2 0x164c21382ab0cf2 0x227442b88bf0f4a 0x7840f581d7135e) (w 0x21f41e5895b03de 0x1302155c1cb00f2 0x3f407689790c4e 0x26bc3d28501083e)))) (q (q (q (w 0x40c22144278796 0x1e420f84030887 0x1f3c1e587a50a02 0x26bc20f85330a3e) (w 0x127c0de44c1884e 0x34f454480c9061e 0x72c20f800300fe 0x140415583d91742)) (q (w 0x88c05a83cb0f4a 0x77c42b89af0982 0x109c44e81cd117e 0x1d3203fc07910fa) (w 0x1fc153807516ba 0x163c1118f9f016a 0x77c45f88570982 0x1404213889d039a))) (q (q (w 0x21f41e589af0f4a 0x1ca203fc1cb00f2 0x2a0c23740c980ea 0x2d45f3838d099e) (w 0x1bf421e41bd89f2 0x6f4231853307c2 0x26fc20f840301da 0x215c15581cb0796)) (q (w 0x22740ec88bf03da 0x1e443e807f03c6 0x1ec313832a80ff 0xf2c4df841f07c2) (w 0xb7c31c41bd919a 0xaae02c89c28447 0x59a195c0790d72 0x4742c1438d8e66))))) (q (q (q (q (w 0x59c05d872e884f 0x1fc03c887d00ae 0x12203fc32b0022 0x151421c80bb8fb2) (w 0xcae4d2844f0a62 0x25143608ddf0175 0x21f407780d90656 0x2ca40de889d00f2)) (q (w 0x2ee03f89a50a36 0x331c7488a8f1289 0x146c01080bb0e9a 0x113c03f89a51652) (w 0x6f403c887d0796 0x100c010844280ff 0x14040de8079083e 0x1fc4d783cb0f4a))) (q (q (w 0x147c6eb80488043 0x26bc20f802101de 0x223c33e402180fe 0x404077874c80ff) (w 0x100c54340bb8796 0x1f9405d41bd883e 0x1ae4195c021083e 0x1bfc7d5443d9386)) (q (w 0x1f6421c8a7c8887 0x10f4010841f1652 0x16602c89a48043 0x1e4195843d0042) (w 0x97449a8f368043 0x364406c86d4887b 0x83c46985210b82 0x1e1c12e843d0d7a)))) (q (q (q (w 0x118e28d888d118a 0x5841da81cb0e4d 0x1f1435a8100893f 0x273447e814f028e) (w 0x27c42d285c7114a 0x51e23186c3102a 0x221437b80c111fd 0x127c2898411041e)) (q (w 0x1ce4085888d076a 0x218c23186c3103e 0x17b20a3c14711ae 0x13744528411840a) (w 0x118422e8115162a 0x2414299840f093e 0x11842c8865c88c3 0x151c21786c111fa))) (q (q (w 0x207c39c851b0a8a 0x118c361881d0f72 0x51c44688d710c6 0x17142e08a34828f) (w 0x22120a3c51b028e 0x1f1408580fd1cca 0x1b0465b8b851ade 0x23144e688fd139e)) (q (w 0x20544f8881f0e72 0x235c43184630d86 0x2d7c36088fc88c3 0x245224fc10b022a) (w 0x28a42f786f5143a 0x169424f81610396 0x207c39c81af08c2 0x235c43184630d86)))))) (q (q (q (q (q (w 0x103c0a5891c88c3 0x146c351853301b6 0x272c48c81f281b7 0x19e406d815b1bca) (w 0x72c59a84dd0a12 0x146c4628161076a 0x171c107888d120a 0x20fc26e841081b7)) (q (w 0x14cc2078d7f08ba 0x36c0858545085e 0x2234482851b0b8e 0x229206dc20f1222) (w 0x207c39c80db08c2 0x118c361881d0f72 0x83c0a388d710c6 0x58424f88a481b7))) (q (q (w 0x20fc3ab81cb040a 0x9d42c8840f1afe 0x36c2e286b1122a 0x1ce43dc81471222) (w 0x118c361881f103a 0x223448288d710c6 0x13b418b40db949a 0x56e21e8786828f)) (q (w 0x323a0f9c5cb14b1 0x2422107c6c3193a 0xa520adca3f02b6 0x5c411e84dd1efa) (w 0x158c692829f02b6 0x2f1c67d8a5b0d8a 0x2444229864f101a 0xf6406d890b118a)))) (q (q (q (w 0x5c635889150d16 0x78c482867b1769 0x36c48580ff110a 0xc5c35a8170862f) (w 0x242c07f888503c6 0xca447e417181b6 0x229402f8a550b4a 0x24341b3861b176a)) (q (w 0xcbc3c4431783c6 0x56c32786bd065f 0x244435a86b1122a 0x22140b888ff062e) (w 0x242428d890501fe 0x56e06d890b147e 0x26c3e2825f1dbd 0x4285865501a6))) (q (q (w 0x18c58a805b03e6 0xca40a6817f00ae 0x2294467829f02ce 0x207c15e88fd0e72) (w 0x56c361805f14aa 0x5c447f83171222 0x146c480890d03c6 0x1ac448a8a3f1212)) (q (w 0x221406d890b120a 0x3e4431409b81fe 0x26e4a486b50136 0x244a06dc4eb1435) (w 0x7bc06d409b8136 0x56e11e83a681ff 0x2aa204dc09b06d9 0x1b1c1cc417193ce))))) (q (q (q (q (w 0xeac0838a0682ff 0x14bc03c802683e7 0xb0400f887c84bf 0x21c212fc25f10e6) (w 0x5b4446829f8942 0x179c2a1425f84be 0x1b7c37286a30d52 0x1600285d2857b)) (q (w 0x288c4e98c610a59 0x15c0ae87310e5e 0x18d42368475081e 0x11bc2fb847482bb) (w 0x254005815d011e 0x42c0e58563000a 0x154423482d50f76 0x172421c84f50a96))) (q (q (w 0x56437a83390cb2 0x1a2a005c88d04be 0x154415e808f888e 0x2c44686f50872) (w 0x165404786e4812b 0x223400580950b92 0xe6c14e400b8dea 0x2c099800b04be)) (q (w 0x1a2c20f8caa8017 0x23e00585910dea 0x40a04ac7a514f1 0xa8c7398d55086a) (w 0x1e9404a86a90a3e 0x164404784031afa 0x1bd412f81590016 0x1ad44f489a48017)))) (q (q (q (w 0x81c19c84770396 0x274c8258342811f 0x23a04ac1610e5e 0x164447b85a50b8a) (w 0x3a1c04a408f8dea 0x35c16c40958dea 0x2541f683f51802 0x81c0e5833908ee)) (q (w 0x29fc2a2409581c6 0x131c04a849101af 0x17ac27d84cd0996 0x23dc1088e67011e) (w 0x35a047c6f50b22 0x124442a85eb098e 0x21f400f88730b8a 0x1bd42c88e67011e))) (q (q (w 0x29e2047c6b50636 0x2bbc22d4095833a 0x193c6e18dad0d8a 0x2694050842d07de) (w 0x358c09940d7811e 0x28421680d70dea 0x20aa06bc9a5011e 0x181c25b415d8b82)) (q (w 0x2ee432a8c850d3a 0xe8417f882b14fe 0x12440c288ad033a 0x1bd447a8ff90636) (w 0x1ad406b816d011e 0x25435a805881af 0x1ad418d808f0dea 0x85c0718b9080b3))))))) (q (q (q (q (q (q (w 0x5b4297842d01ae 0x9a04ac08f00b2 0x9e02c816d0a5e 0x19e460b80e91cc1) (w 0x3dc5dc85190562 0xe8460080270bea 0x14bc21680950722 0x38c02c816d042e)) (q (w 0x2c37a808f01ae 0xd3c07c8318804f 0x9c0b6852f09d2 0x26c30c8a6c80b3) (w 0x58a047c97f0c42 0x21c44bf809b00da 0x72c10c8a1e812b 0x31cc4388095146e))) (q (q (w 0x9c4cc808f00b2 0xd3c45940958016 0x21c446f8095022a 0x24ba04ac059004e) (w 0x16444ab86c50d16 0x296c01382070dea 0x1644013868b0dea 0x16443458dc281af)) (q (w 0x29ca108c095004e 0x25437a80270b22 0x11dc0e689d484bf 0x21cc44a88b500da) (w 0x16400583391302 0x73606b8027119a 0x26c0e6801f17c5 0x35e04a80d704be)))) (q (q (q (w 0x36d407786dd0811 0x38c06b82750922 0x255c35186a90422 0x1a2c37a80950b22) (w 0x1aa445d4095804e 0x1b9432c867881af 0x736013868b0dea 0x102c36a85bd0349)) (q (w 0x1b7400480130926 0x1aa406b81cd0caa 0xce44ab86e50d46 0x67401380590d16) (w 0x17141e940d78dea 0x349a0e6c0d7012a 0x24009849302a2 0x3dac2a34151801e))) (q (q (w 0x9c345852301b2 0x14a408286f5039a 0x16406b8597012a 0x1344406894a81b3) (w 0x13ec06c8007000a 0x16419c81cd02a2 0x35c2ca86f5033a 0x81c5d483d2800b)) (q (w 0x35c37a8095000a 0xbbc25d8b24800b 0x22744df885703be 0x2b1408586b310fa) (w 0x131c04d803b0a8a 0x81c3dd8a370996 0x2c02c8095004e 0x19e416a85c50b2e))))) (q (q (q (q (w 0x35c2ca819d000a 0xf144d540078dea 0x227445f898b10ae 0x21f445f811510fa) (w 0x25402c800b0d66 0x1433c82d50b2e 0x1bd406b8595033a 0x14bc04a4005800e)) (q (w 0x80418a4005800a 0x7840518920800f 0x32440b289ef109a 0x7c08e806d1d46) (w 0xe944b9881f0e72 0x1a72005c0050142 0x27fc37885130cda 0x1b3416d82ed1092))) (q (q (w 0x2841d2801f11be 0x3841a04027800a 0x207c3c78621003e 0x265a02cc0a112e6) (w 0x79449089b90e12 0x139c53140958142 0x74261855508ca 0x6341bf83750e1a)) (q (w 0xf8c4cb85410322 0x8a4123833b0f12 0xce4413827304e2 0x18843668a6f003e) (w 0x1d9c3d08817102a 0x25cc40e87b9103e 0x48c00280a1074a 0x9a06bc0590256)))) (q (q (q (w 0x28c49080d70d6a 0x16409489ef0142 0x1ad404a4027803e 0x188400f8027109a) (w 0x20743dc881f0ece 0xe944b9881b1016 0x1a82013c0050142 0x213437885130c4a)) (q (w 0xbb4175884913fe 0xe9400f86cd05b6 0xe9202cc0050142 0x25600280a10772) (w 0x15041bf82470461 0x1d443a5886d03ea 0x174386870706be 0xf8c013806b00ca))) (q (q (w 0x16404a8f2507ce 0x1e843c787670016 0x18844b9881f102a 0x29bc2ea8339104e) (w 0x1405083a50d9a 0x19fc07a82c08017 0x1754314835f036e 0xe943618815003e)) (q (w 0x2c04d80050142 0x1bc43164027889e 0x237c227861b1092 0x26c01380a1003e) (w 0x1b14371400b8016 0x1f40398978804f 0xb6c17680c70136 0x211400f82c080b3)))))) (q (q (q (q (q (w 0x1ac443e405d8a6a 0x286504809a812b 0x24e2063d0331331 0x306449340d78d66) (w 0x59c0b08eb500c6 0x168206cc737145e 0x24ea070c4810916 0x1c4a0a8c0050122)) (q (w 0x814439884f1942 0x18844b488b5000e 0x296c1e583711302 0x1e37885910396) (w 0xc540c6c29d1349 0x14e4003809a839b 0xa744d2815112a2 0x26a003c9a5039a))) (q (q (w 0x1acc4d741cd8502 0x39c41e845683bf 0x39c40141f582da 0x7d631580f503ea) (w 0x255a03fc1b100fd 0x15140d288a71fa2 0x3e40ef8990840f 0x8c635884568423)) (q (w 0x26a12fc6bd05e9 0x198c12f42718472 0xec17784ef1052 0x2f6c4c5809b137e) (w 0x215c4a288bf078a 0x171c02380711736 0x4f403b8e910b4a 0x85c238813f02de)))) (q (q (q (w 0x8440b684570d62 0x1d3209ec62b03ea 0x71a0b6c2a50eba 0x2e605680b907e2) (w 0x50433e83f3040d 0x50636084e90526 0x2e20fac6f31025 0x3d44ba40b98426)) (q (w 0x13a410981f501ce 0x16cc3dc8c7e840f 0x1ea45da881d0f4e 0x79c03584eb12e6) (w 0x265c4c98033109a 0x3e44bf8893040e 0x3c404d815910d6 0x4f435884570d66))) (q (q (w 0x84635988c70c56 0x72c4bf89031099 0x7d452d85630426 0x4f404782110de6) (w 0x115c34580f909d2 0x9ac08442118d62 0x17540ff81411272 0x50634580f909d2)) (q (w 0x85e27481f50d91 0x84410b82090282 0x1ac422b813d0c56 0x119c11841418d66) (w 0xb3424341418282 0x23ec45f81ff1baa 0x2a3444e89450e9e 0x8e407886f90466))))) (q (q (q (q (w 0x38c2ea86cd01ce 0x846315813d0282 0x846108846708ad 0x15bc10bc0f11139) (w 0x50410880f91332 0x23ec2c14211827a 0x2a3414042338ade 0xc4407382390c66)) (q (w 0x22fa108c1410422 0x2a940ff889d0466 0xf6401b880d03ea 0x8cc10b41f591ea) (w 0x8ce45f80f91332 0x31433380930c19 0x79c0358d5707b6 0x215a049c4eb05de))) (q (q (w 0x202c76c8093040e 0x1fac3f8872513e2 0x314c2ed84950fee 0x6bc33586cd0b4a) (w 0x24e44e898b09d6 0x1eba05cc0b91075 0x1c9421b80c30e42 0x2b043fb86650cce)) (q (w 0x79c03585e51abe 0x24c05c885705de 0x23d42ea889d0ade 0x13ac0d7813f0066) (w 0x18ac420898b137e 0xec078813d0282 0x25e40fa82331082 0x84404d813d01ce)))) (q (q (q (w 0x18ac07c899901ea 0x3e45ec403b8282 0xee0a0803b08ae 0xbb42758a331bd1) (w 0x23ea049c1dd137e 0x251445f889d0aea 0x225c0e788508173 0xea062ce81116e)) (q (w 0x3d4098413d8c46 0x50605f82308263 0x113c310867f0135 0x73e30c80f901ea) (w 0x46a03bc0770135 0x42449c411b863a 0x3e409e88c70236 0x15f411841098cee))) (q (q (w 0x46c49c861b03eb 0x231c4cc810914ae 0x42601d80f9027a 0x266452b81cf03e9) (w 0x231c08d89390076 0x29840a0813d01f2 0x3e409e89990212 0x42603c89368077)) (q (w 0x16942d78e0f1349 0x4f6340882a8237 0x5b20a0c27d0135 0x18120b6c53518be) (w 0x110428d8dc91232 0xecc1718770839f 0xb7450b83e507d2 0x81e32b8dd283eb))))))))) (q (q (q (q (q (q (q (q (w 0x20e206dc0db137d 0x2172108c1e503a2 0x216a118c1e103a2 0x19e20a9c23102a6) (w 0x75c43a4231888a 0x52119cab9116e 0x220211cc80303d2 0x21d212fc1e903ba)) (q (w 0x22ba11bc237208e 0x3d4073801503a2 0x9f635988b2802b 0x5bc03882110b01) (w 0x72c07c80151f1e 0x215c359884c802b 0x3e42c081e502df 0x5600a88ed00e2))) (q (q (w 0x3d4073876d118d 0x3c400a81590faa 0x1c66ae8238802b 0x225c0f2885101ce) (w 0x3d400a88b701e2 0x97c038811083cb 0x3d400a80f101ce 0x3c444b407183ca)) (q (w 0x5403881d103ba 0x5446688a0802b 0x233413e407183ae 0x1acc42f407180e2) (w 0x21ca0eec1490223 0x142440841e580ba 0x12e40df800f033e 0x1a8c2c38349008a)))) (q (q (q (w 0xa62108c0ad0d4a 0x277c3598a750612 0xd347a983d1038a 0x340f5816f0422) (w 0x23340ee811103ca 0x1a8c35286c10b0e 0x1c40c580150396 0x1acc0518bc4801b)) (q (w 0x7940f5807102de 0x3d4a088c8cd002a 0x30b419b81c5927e 0x1c40068111029a) (w 0x20d40f78850801b 0x7ac0f8887480e3 0xc3437f85be8223 0x1fe43588a3d0eb6))) (q (q (w 0x7bc46841dd863a 0x233407d809d03ba 0x3ac61683371ea6 0x72c1ec86c1029a) (w 0x3408880710466 0x7bc2514071802a 0x3400a807103ca 0x26bc0f7887c801b)) (q (w 0x3e2a038c015001a 0x75c43e411181f6 0x3408881dd917e 0x7ac42b4111802a) (w 0x3400a887d001a 0x3400a887c83d7 0x3ec075897883e3 0xcdc108834c8467))))) (q (q (q (q (w 0x22fc47a8233038a 0x4440f581f103ae 0x360e5800d00e2 0x1c644e81e110f9) (w 0x54c18e81490961 0x22f2088c015001a 0x22f20a4c895003e 0x44400681e10f26)) (q (w 0x1d6c2e1815a8223 0x18dc19b8f530d62 0x1f540f286c1029a 0x5400681530222) (w 0x3600a800d00e2 0x1b540e784911305 0x5628d8de50a86 0x4462868631094d))) (q (q (w 0x25fa0a9cdbf12bd 0x7c374415b8d66 0x167449541c59276 0x24400287f483cb) (w 0x25e435885e083d7 0x1f7c1d581f18812 0x84440683f88423 0x1f7c345874d0de6)) (q (w 0x1fd436086d48467 0x7cc45785d1161a 0x12240f886b50466 0x7ac4018211091e) (w 0x20ac3ef801f0fd2 0x8442418489091e 0x396c2f8803a83d7 0x120c247848903d6)))) (q (q (q (w 0x17c407c41eb8422 0x1f7c00f882a83e7 0x844244848f0906 0x14cc2ce81028467) (w 0x3c445138cae8207 0x292c04d423983de 0x123c244823904bf 0x7cc3fc89790906)) (q (w 0x9d4401874d0422 0x1f7c0f881eb0fba 0x7cc08182330fd2 0x84420687df03e2) (w 0x7ae1348a6e8207 0x217a0f8c3270a79 0x17346f341f38f26 0x8ce26485568423))) (q (q (w 0x24d20cdc19b04d5 0x83445142398902 0xa0600f839a84d7 0x365209ac0e30269) (w 0x38c3c541d783ae 0xa4e16982fc81c7 0x8720dac19d0369 0xc0c04d421d845a)) (q (w 0xa8e182809a8533 0x26a152c3070135 0xc3c04d42b185ee 0xb06188809a857b) (w 0x26a166c6330135 0x18d404d42d38c52 0xbae189809a85ab 0x26a17ac2fb0135)))))) (q (q (q (q (q (w 0x22c04d4087810e 0x236046809a8117 0x26a040c0810135 0x1cc04d407d80fa) (w 0x1ee03d809a80e7 0x26a127c24f0135 0x94c04d425184a2 0x96612c809a84a7)) (q (w 0x26a12bc2570135 0x8ec04d4235846a 0x216042809a8477 0x26a12ac2550135) (w 0x9dc04d427984f2 0x9fe13f809a84ef 0x98204dc27b0135 0x98c121426184c6))) (q (q (w 0x98e0f783568487 0x40e08184170f91 0x40a0d8c1b1066d 0x9c430041038d62) (w 0xbde12b861484f7 0x253a17dc08d08e5 0x25e203cc94d00f2 0xb3413d41038206)) (q (w 0xbde35f82f685fb 0x12a17fc2570699 0x15f4382430398ce 0x2c38a43058a6a) (w 0x238408143078a6a 0xe8458540238046 0x16dc6f043098d8a 0xc3e01b8a5a861b)))) (q (q (q (w 0x26620aec5c502b9 0x144410431181fa 0x14617b8f5f089a 0x10606880410199) (w 0x12d415680290485 0xa628386510c06 0x42c1a683af059d 0x274435f82571532)) (q (w 0x7c4bf424393e2 0xb3e0488866855b 0x132c4be80250205 0x1af4622862705a2) (w 0x8ec5234025887e 0x6c0cc42d185a6 0xbde28d87e28333 0x92189c4d51739))) (q (q (w 0x8fc13f431598be 0x25e211fc34d06a6 0x71c0bd817d205e 0xb3413f417b8386) (w 0xec419f417d84ae 0x1cc69741c385c6 0x8fe11f814084ff 0x2a9218bc4c708f9)) (q (w 0x66c01843198582 0x1894327901b14b6 0x13242a6419b901a 0xb341298f96863b) (w 0x3c0098102864f 0x17144b240098012 0x140488936801f 0x1404889388027))))) (q (q (q (q (w 0x440294337929e 0xa94350433b8c9e 0x29c01482cd0ca6 0x2bbc32884b501f2) (w 0x82c28380f7042a 0x230c00440299186 0xada053cba9044e 0x82e11a809d0546)) (q (w 0x85632d82350bfd 0x20603b80810be1 0x89e15482af0399 0x261211ac3250101) (w 0x53c2fe4137826e 0x285c23f425584aa 0xa6e14d82a08547 0x360f7800d10cd))) (q (q (w 0x33c04f80b10cf1 0x2d400440418082 0xa86167887e8163 0x82a152c4e30b69) (w 0x4c4502420b8cb6 0x22c0e641318402 0x129428a4201857a 0x2740688883056e)) (q (w 0xbec211816c813b 0x96421f82d5011a 0x9c410f40d18db2 0xb1a167c2cd02db) (w 0xb4c0b642fb863e 0x1cc0a58ede82db 0x38721a4c44b04b2 0x189c1b0434f8956)))) (q (q (q (w 0xd86672858c86af 0x239415285ab0225 0xa966f2874c8227 0x2c421b6c31f15e5) (w 0xe461c9823d0cb6 0x2c0a1ccc14f03e5 0x21c44c8897f19e2 0x75e17681d68737)) (q (w 0x364a1d3c0611c35 0xce4413870d021e 0xec60a58dfa8757 0x1d321dac0690ee9) (w 0x2203ec07300fa 0x27c13f43d18b12 0x9fe07e80090206 0x8ec0e643d383ee))) (q (q (w 0xf821edc08505aa 0x3b408143e38692 0x146c447854d0896 0xfc612c8ec887db) (w 0x29fa1f9c2550d1d 0x11cc4b180850f7a 0x112420d843f1bee 0xc663798318810b)) (q (w 0x7dc71480b1019d 0x11240ff85f28163 0x2c427f8008819f 0x1b92058c2eb1c52) (w 0xf7e1b883df1b76 0xfd631e8e270341 0x17ca201c7ad0071 0x93c60044098892))))))) (q (q (q (q (q (q (w 0x1c0c2e690508817 0x7dc0a684ff016a 0x7d423f40b58892 0x10362d484e50bb2) (w 0xb2e33382df0595 0x3fe2d9866501fd 0x3ae4208c5b31365 0x1c5c51c44179436)) (q (w 0x7dc058441b8f42 0xaec684442380ae 0x19a43778a811066 0x215a216c3b90b66) (w 0x108e83d81670846 0x112432782151cad 0x10de2248442886b 0x1a6433884070011))) (q (q (w 0x285c57044078d42 0x137c21687e70bc6 0xee417c857f0b66 0x1ce421188be885b) (w 0x306c2a988330366 0x262c0f7854f0b52 0x23bc2a641b38772 0x20ac26d84451a72)) (q (w 0x1af44c58acd18a6 0x10f658688be8873 0x125424e84e50872 0x62c36681b3085a) (w 0x7bc28d8977136e 0x2664079887d1316 0xa5c80144438d76 0xf9445f8291029a)))) (q (q (q (w 0x111e22489b7169a 0xdec50b82910b3d 0xb34223c257088e 0x1efc2f187f70f42) (w 0x15fc2d984df0fce 0x11364bb89b705f2 0x51c1bd83730095 0x1e8451783e507ce)) (q (w 0x16a460d88331062 0xbac05a83d28097 0x13b4666414781da 0xf4e4c588571a72) (w 0x1b1c33783d720f9 0xc444e3869b170e 0x24b441586550a16 0x22fc5a682cd04ae))) (q (q (w 0x16a41e982eb028e 0x21f41ec81ef0a9e 0xd2a175c99901e6 0xdec1b9834b857e) (w 0xef45a689251436 0x139421c88bf0b6e 0x113423c8495093a 0x262c221894505d6)) (q (w 0x7bc28d818b0d9a 0x266433b80f310fa 0x1e8422342eb8d76 0x1f9c3df85e30fee) (w 0x15fc4a285b309be 0x25dc4db842d05f2 0x10e62db89f487af 0x1af469c82450e31))))) (q (q (q (q (w 0x20ac26d8445125a 0x10e445f8acd18a6 0x7bc010851b0772 0x110e30c80f310fa) (w 0x153433884c70d35 0x2b340a68c531056 0x193c17a8823117e 0x1b0430c851b086a)) (q (w 0x1394221894505eb 0x84175898b092a 0x110e2b186bb1332 0x13b4017848105e9) (w 0xef445f814710ae 0x10d432782b90096 0x844c58677136e 0x1864079887d03de))) (q (q (w 0x8e4415404b8a9e 0x6cc02589448473 0xbac30c844307ae 0x1b342b180211316) (w 0x3cc43e81ef0316 0x3192025c6bb1332 0x19e4222854d05a2 0x125445f8c53159a)) (q (w 0x1b341dc842d0872 0x146c4bb89b70316 0x2664079887d03de 0x26fc4c584eb0d76) (w 0x3d020d9c6bd0096 0x199c5a687b50806 0x3a9406d88bf0fde 0x26dc29a85a518a6)))) (q (q (q (w 0x36e24a89bf09d6 0x1fbc3d687b50071 0x16dc5a6886515a6 0xca2175c4eb03de) (w 0x22fc56682318462 0x125424e80db05d6 0x62c29a80ff05f2 0x7bc28d8977136e)) (q (w 0x3cc43e89bf1316 0xf4a06dc6cd1332 0xbe408185b30692 0x62c36684950622) (w 0x3cc43e8977136e 0x314c11840ff9332 0x22fc56680ed01fe 0x6cc4a280db077a))) (q (q (w 0x3cc43e81ef0a36 0x36e02586bb1332 0xfb402a84d70ba1 0x53c225834900e6) (w 0x251412b882501fa 0x1fac4f886bd148a 0x153c2d485e307a6 0x17544c584eb01b6)) (q (w 0x2664079887d03de 0x15602589bf0d76 0x94c30a844b1049 0x15430c84370d7a) (w 0x158c4cc804b0042 0x12e35d85d507b2 0x7a455480d90f3d 0x36e2128c5280ab)))))) (q (q (q (q (q (w 0xcb416682291bb1 0x2514554879914ee 0x146c1be80db198a 0x36442998711117e) (w 0x337206dc89d0a36 0x37246c88c53039e 0xdf408a83b681ff 0x1c7406a8096829f)) (q (w 0x106c0c081610d06 0x18c3d087390e8e 0x178c66687f700b6 0x13ac1be8a9503d2) (w 0x3a43f1897880b7 0x33144a240978a36 0x262c02d80550b4a 0x841be8977136e))) (q (q (w 0x26fc6c8809710fa 0x266428d889d01b6 0x158c44e856f0ae6 0x238c554404b8096) (w 0x454349405b86fa 0x12e025804881b7 0x8e20c0c2d30bfd 0x1b41c641b384ba)) (q (w 0x1efc65a8924839f 0x8c617c857f09be 0x286c492861f0695 0x11e424e84e5197e) (w 0x96c4a24239877a 0x1bfc04986171f56 0x1af42ea83d90366 0x135422284491316)))) (q (q (q (w 0x8e4118854f0ba2 0x6bc5a6837b06e6 0x7bc4bb89b70baa 0x270c2d2889d0a52) (w 0x262c03685630d72 0x6cc4df40938096 0x262c0f78a4105d7 0x3c0c6b742f5959a)) (q (w 0x27c0d68533123e 0xbd41b883d303ee 0x22fc629831118ca 0x146c29481ef0126) (w 0x270c2d286bd113a 0x11242b1804b0d72 0x13ac49240938042 0x8c42a782eb05da))) (q (q (w 0x2d341bd83730472 0x25dc4db86b90b6e 0x262c036852903de 0x6b6025809318d2) (w 0x22fc22480fd0c5d 0x24e44e8093035a 0x1e243cf8c29137d 0x1dec0b382290e6e)) (q (w 0xdf40f7898b00da 0x6b447c8df6835b 0x24c0c5851b02b2 0x1ae44e1804b0ac6) (w 0x4124004404b8636 0x25a049c64f0cea 0x25e4cc851b1b22 0x12e025887d0ac6))))) (q (q (q (q (w 0x12e02585290635 0x220d6c3a90415 0x29a105c4fd0a12 0x6160c286f1034e) (w 0x16941dc8ad319bd 0x37944a281dd0216 0x1f443df891f11b2 0x61423d8103137e)) (q (w 0x26dc366849101da 0x26bc4cc851b0316 0x61602486bd0096 0x69e1f388191515) (w 0x40ec11d8bcb0135 0xb4c1478f8d12f2 0x61204dc2570d82 0x3cc18d41858d76))) (q (q (w 0x22fa0c2c18503bb 0xdf42d285c70ebe 0x22118c89d00e2 0x1bc43b9819d001e) (w 0x3adc22a831a801f 0x53e45f814f128a 0xc6c0cece9308a9 0x8c444e887d029e)) (q (w 0x12402589af030a 0x1bc40148998829f 0x3c0ae85c10b8a 0x1f8c3f040298d76) (w 0x1aec01489990a36 0x12c4d7814f0ac6 0x193c20340298092 0x16dc0ec8a188097)))) (q (q (q (w 0x1ce45178112829f 0x1eaa089c8331062 0x1964415844504b6 0x2c2418486c11f56) (w 0xa4224856312b6 0xc5c18e863a82bb 0x1b142158aef0bf6 0x193c40689e31da6)) (q (w 0x146c0148563061e 0x22fa0c2c4490d82 0x53c21785a50652 0x6144df8b031432) (w 0x1cc439a8a770f6e 0x844c5806d02ce 0x78c28d802912b6 0x21f44d7815d113a))) (q (q (w 0x68c0fc843c82bb 0x61622485630742 0x235463283170a99 0x2804362842b15de) (w 0x193c40689e31da6 0x1dea0d1c4490a36 0x18e4346833f04ca 0x12fc682812f1c9e)) (q (w 0x187c2758b031432 0x38ec4ee81a3137e 0x29dc4e987b71016 0x22fc398872f0e6a) (w 0x262c0368b0d02ce 0x1b344bb89b70042 0x22742b9856903c6 0x158c0ae8945030a)))))))) (q (q (q (q (q (q (w 0x21f4014895b135e 0xbe43db8f0e825f 0x16a42d987350fde 0x1b450c8167039e) (w 0x1140ea415d8c3e 0x34d42c28d65008e 0xfdc1e781b9140e 0xf8463280ad12e2)) (q (w 0x5740f6885701fa 0x158c0a788bf03f2 0x14a43668977136e 0x256c1d0818b137e) (w 0x1124010898b0052 0x4bc01b887d135e 0x341411140478052 0x1b450c8c9b0ef6))) (q (q (w 0x106401c414f83c6 0x1cd43d187a70f6e 0x59c2d98d07045a 0x187c2758a19029e) (w 0x26dc010898b00da 0x15cc0f1852912ee 0xdc4df8047113a 0x26bc0148535025e)) (q (w 0xac465e403990fa 0x7e41e783fc808f 0x53e4fd88be825f 0x13ac0238945025e) (w 0xc3c4c582b1137e 0x256c1d080211f56 0x57601485630892 0x26e04d825711c1)))) (q (q (q (w 0x16cc1d88ce905f1 0x25dc4db85a50b52 0x34e20c2c51b0a52 0x262c2758ccd0692) (w 0x281c598827e8347 0x7e40d682bd00fa 0x33320d6c449159a 0x34e44c584eb030a)) (q (w 0x61642b81ed0042 0x19645038c5302f5 0x61435186e31aca 0x2094001814b035a) (w 0x158c0fc8acd01da 0x26fc1d0818b0d9a 0x26c4a2814f0892 0x844c584eb12b6))) (q (q (w 0xa40ae8037137e 0x1b1402540ed935e 0x22b416089e3059a 0x1062025c449006e) (w 0x92c1a0401d803a 0x3a3c3ac86e7067e 0x3a3a0a7c5b31a0a 0x53e2d9814f0cce)) (q (w 0x1f041e186650079 0x1ce40b08c19136a 0x3b643fb806300d2 0x13ac0a785e3199a) (w 0xcb400e845e807b 0xae439a86390f6e 0x7c4257829502ce 0x1e8c081842f01a6))))) (q (q (q (q (w 0x341468387490a9a 0x78c28d85290b4a 0xa5200ec4490d7a 0x2d6408180b303e2) (w 0x80c15e83491662 0x7466680571a72 0xb446328215140e 0x20c43c0803d0c32)) (q (w 0x256c06c878d101e 0x78c3668977136e 0x844c589bf09d6 0x359200ec449135e) (w 0xc8c12782951802 0x534295834d0d56 0x251201ec449079a 0x15a42b9803d003a))) (q (q (w 0x12c4d780ed113a 0x762b1802912b6 0x2c3401ec09b1289 0x158c025801d117e) (w 0x764d7802912b6 0x26e224851b01fd 0xc6c43e80390039 0xb44081401d8092)) (q (w 0xe628d86bd0e92 0x34e1ce820d0e1d 0x2512076c6bd0e91 0x131207fc0050122) (w 0xe520a7c5c10b8a 0x1220aec7630f6e 0xa44ad817b81fe 0x1aec04b401d803a)))) (q (q (q (w 0x22fa00ec01d0ac6 0x23e42a38b0d11aa 0x21f44cc851b0a66 0x2cc5ac40298d7a) (w 0x281c0f88b31052a 0xb4c16882150206 0x26ba0c2c449057a 0xa601e86bb0052)) (q (w 0x1d9445f810b1245 0x744c584eb161a 0x156c68941ad83c6 0x16941198475117e) (w 0x6b463482d51a3a 0x111428d86bd003a 0xc6c4df89f3007a 0xa443e889d135e))) (q (q (w 0x16940d140298092 0x318445f88250e92 0x7457187f70f1e 0x262c35e851b137e) (w 0x22fc1f188568347 0xf220d6c1d903da 0x22fc02786130cc6 0x37dc16a843f07c2)) (q (w 0x26fc0d681a30136 0xc6c01e89af0b3a 0x1532014c87d0052 0x172c042403d828a) (w 0x13e63482d518a6 0x1f62014c0290091 0x12c166864f1c5e 0x12e1ec80370582)))))) (q (q (q (q (q (w 0x314c18b86a30a99 0x42c2cc87d90dbe 0x276460088ad0cae 0xdc1d783cf140e) (w 0x216224851b07b2 0x26e20a80631825 0xf341a6840b07f1 0x145a0d1c449029a)) (q (w 0x2db434f82d90166 0xb34129866f125a 0x914085859a8167 0x314c222892d0a9a) (w 0x33b42cc87d91a72 0x2140598c01115a 0x251416686bd0a36 0xb041ec80370346))) (q (q (w 0x26bc0f1831b0892 0x214027831a810b 0x13e014887d113a 0x9e410d80730045) (w 0xb0412b817d0356 0x2512011c449059a 0x13c45f8023161a 0x124014887d135e)) (q (w 0xa40fc84088047 0x21f44d7843d0046 0x3d7c0d48330809f 0x13c4a281ab07f2) (w 0xb041ec83a1006e 0x12422480230052 0x34e42768b188047 0xc6a027c98b10ae)))) (q (q (q (w 0x26dc02a40738042 0x22744ad837d12ee 0x3ad438d408590fa 0x1fdc2b089330bbe) (w 0x1cdc39c8a770f3e 0x2ce1be81ef0e62 0x24cc1f483b30605 0x27c43be87990ac2)) (q (w 0x65c3a087450e86 0xd4031800101aa 0x1c4405980c102ce 0x14d4326837d03de) (w 0x19dc4bb89b7003a 0x8c4ad889d010a 0x262c01489af10fa 0xaec27282a28003))) (q (q (w 0xf9452785e51192 0x1e7c3fb8aab1836 0x1cdc39c89d313e2 0xd61dc81ef0e5e) (w 0x1ae44e18acd0845 0x7418688bf006a 0x256c0f78977136e 0x51a01ac98b135e)) (q (w 0x4341da4063959a 0xf9c0b08167057e 0x23c43fb87a10e72 0xef42db891706f6) (w 0x122042c1ef169a 0x13c04288bf00c6 0x19dc0f78977003a 0x25144d7895b1316))))) (q (q (q (q (w 0x103c3d94063806a 0x20ac02b809f1822 0x7dc05a80b119b2 0x21445f814d1156) (w 0x266435b804f1386 0x7bc4bb801d00c6 0x262c33b89af12b6 0x401a89450d82)) (q (w 0x643e80230052 0xa400083cb0635 0x8e2c5898a8003 0x7444e81e30042) (w 0x26fc00089af10fa 0x34c0dd80ec8053 0x25c422483f7140e 0x3f41f08c65015a))) (q (q (w 0x7640f688bf10ae 0xe842ce80230396 0x146c4d7887d003a 0x26fc02484490002) (w 0x256c18d80210052 0x840f780228053 0x26bc00089bf0052 0x8e18d801d10fa)) (q (w 0x22fc4ad82030be5 0x1fdc4e189170166 0x1b40b387390d72 0x26dc00e898b009e) (w 0x78c011800112ee 0x84224887d135e 0x7644944029913a 0x124224860b117e)))) (q (q (w 0x401180291316 0x8400e887d135e 0x137c206402392b6 0x1ce43cf87f70bca) (w 0x1b424c81670e6e 0x25dc4db801d1316 0x21f4011802103de 0x22000c001135e)) (q (w 0x418d401d9156 0xc5c18985428003 0x2f1c66c86a30d52 0xe84327880d14b6) (w 0x5ec00040238892 0x2992b6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1008924524232507445),(2,139103321989175),(3,1139543211977130070),(4,14631420108),(5,76472860089295311148228663),(6,5608247083309310836769),(7,9335137992517187502295),(8,1499188),(9,1139534414206214216),(10,5132058763326517072273310118314056),(14,9076766471448373223574),(15,139102516093015),(16,14295834744),(17,77380587593323284863885432),(18,131955825385618),(19,1139540462862557372),(20,968357490821955637),(21,116561655931021),(23,1062977070039736526),(24,1139543211708678344),(27,1157564208629350464),(28,8191322759755585437736),(29,12953264180),(30,74357129229057803179778195),(32,4868318109604165922084120947654791),(35,9445602263833748299816),(36,16912416821),(37,9335137985918170759208),(38,963883583378350223),(40,4706048928651060958191650382037032),(41,72846562344928217310609460),(42,2150175600420029899663415984758809),(44,3245547058904539065788997959163953),(45,3579091724402445164573),(46,83571004596248),(47,299613529878641466431978577945),(55,178283314408939000453610389508),(56,702645112807104545),(57,13489864757),(59,84121834545192),(60,864775246732394560),(61,110510113611816),(62,1080944184649654312),(63,72543482146124789858730036),(64,689131016530862120),(65,9298122889581065871412),(67,84122371432488),(68,435579043897361967706576557386363562172445),(69,110510650499112),(70,110511187370024),(71,7822320273705824583732),(72,139103321989303),(73,9335137982070417490077),(74,10201571352),(75,990910125790134356),(76,62871559003799854209179781),(77,3579051196402100281349),(78,326708294684930341953505692676495208751240),(80,103366374359080),(81,76472860080309007312625748),(82,60479448473670),(83,9445818456958974992544),(92,6715326497341697884257),(93,117111478337588),(94,542276074888402480074184597556),(95,76473450376142458177880116),(96,1261043631738003478),(98,1008893188419747873),(99,954848890963370077),(100,932355636938809479),(101,7674638254518985408648),(103,1139543209829195929),(104,118210990121000),(107,116560447348790),(108,8701416192574039760048982621134873),(109,2398346975798601441305),(110,120410953392275),(111,1736829),(112,1008927826794635420),(113,8855482107601922080820),(114,513186687580872898765867060572174262935560),(115,10268860468),(117,10537295924),(118,999917328870400135),(119,14295392308),(120,10537345076),(122,10268745780),(124,14295441460),(125,10537181236),(127,139103321989240),(128,14295277620),(129,9798992004),(131,139101375668276),(132,959366786456289334),(136,1139543212849635529),(137,63639082472960667969897694734584111129),(139,76473450376138058185850932),(141,7859137218252771172447),(150,14647106643980540108804),(151,77378373745322217782370461),(152,72543851117021866325246004),(153,139102583947384),(154,1080985970789261444),(155,13577884612119143186529),(158,8302016735000147902584),(160,1044926384022028328),(161,959380530956279942),(164,1139528363938881564),(167,1013432526470570197),(168,1139534415145738326),(169,109959283499049),(170,589329579607391381585192493064),(171,16174653492),(173,116561655308360),(174,8620633219986211887438705233043464),(175,36574175475913289959284768),(180,435580207154399965940830382033066233430045),(181,1396163716931985415),(182,116561654743080),(183,14228258832),(184,29319587378427800926478365),(186,2150128559605231334346751075393563),(191,9334921798840124416052),(192,15839035432),(193,131955623403632),(194,23112671034647121582381201300216421569370203930664),(195,12214509622),(198,14363033686),(201,16175169732),(202,29319587378409656904007692),(204,85837127704329595746754565),(205,9445872508950394970274),(206,626465669888815047827415826485),(208,7181353014),(210,138003139313814),(211,495212285887096527985060347929),(213,9335137974922383736992),(216,9076667379609368707124),(217,1085487371393867896),(218,77380587521265690825859156),(219,1860034479222349849),(222,1080987619922878516),(225,1000349247404609903721594560550),(226,1139528365683712054),(228,2150098843603716459575852614696964),(230,1044931881580167208),(235,96718234826095207435722777),(238,86321931419701),(239,15033172053),(242,1139532215585316948),(245,68177841971287),(248,1139516821147476115),(249,73672916631580),(250,123624471449220305413021728),(254,9335034403677772824780),(256,8560194579840212541480),(259,9445872513900143452333),(261,123709689569425),(263,36573843402999164714557457),(264,118211392823431),(266,139103791587368),(267,84120693014556),(270,51509734987502575441508606129801043986),(271,127557577539748),(272,131948912115776),(274,9445872482559699771552),(275,1067480666646577192),(279,299613529878641466431978668057),(282,6752314559432829083688),(283,1008892088639037473),(286,11611185204),(287,74357498019799896817729576),(288,11074052148),(289,1860087257726902312),(292,7748187509764683358677723158773788),(294,36573843258877927512842257),(296,96218475716648),(297,11745419304),(298,968374534258720808),(299,12282290216),(300,11208286248),(302,16174997711),(303,139104394575912),(304,819750800901324841),(305,8052413747579061154962553893527577),(308,8322211925),(309,9445602261083559796881),(310,8302021238599640678559),(312,11073388584),(314,1139534415213011140),(315,792724804889280552),(316,1044931881714614312),(317,127556502585384),(318,116558836736030),(320,9334957791348426989593),(321,12987016787980898795549),(322,1806001728584532012),(325,4169401060404111065105),(326,117106981371928),(328,1819512527936544812),(329,477902587829124472164515381380),(330,102266259734690),(332,106114751766568),(333,13577312602188096708653),(334,117661972242518),(335,14228324376),(336,8301904111468586385432),(338,74357793343372403699499140),(339,515044717463179285298995593348),(341,684615321135013941),(342,9334953287748799856712),(344,106114751782952),(345,4464440867097980248089),(346,130302598029444),(352,132504104607784),(353,9961593115210722435078),(354,1720576275800375374),(355,103366039732276),(356,9335160510514854535318),(357,13577312598339336134697),(358,16175145000),(359,1085484071851032616),(360,14295277608),(361,1908776),(362,15638011944),(366,1441187618040913952),(370,1013428127954108480),(371,959376676624957468),(372,14648255077280829923332),(376,11806425149669824995345),(377,210014103363639),(379,118211795427463),(381,103366643712052),(382,132504304910376),(383,104465886789672),(386,76469022671113327913467959),(387,9334597489634342150199),(389,8892344059557907259444),(390,3579082717203190243353),(391,9335137989766125912128),(394,131955825385625),(396,9335137974920638832680),(397,14228062261),(399,12550823988),(400,12013690932),(403,135256104886312),(405,117111478222900),(407,76473634974206827666513972),(409,12013838388),(410,9445872506202152796212),(411,1139534415010627648),(413,9335137999663543255092),(414,19647332212727234408218646),(419,1261061224729354257),(422,104465886920854),(423,1135039063399112893),(426,4169401060402500149265),(427,16980222153),(428,1396149423549374486),(430,1878034033922203674),(431,139094664077365),(432,626472017671817852395564875933),(433,812120101421570639296444309529),(434,139104395796644),(435,4464621025926817505305),(436,16107044949),(437,135254024609947),(438,1108005919286321204),(439,62569327476838052316414088),(452,307041168638452088749129302044),(453,307041168527758110209454997532),(455,139100906020916),(456,9334845229949743407156),(457,139100905775156),(459,116561118437440),(460,7932924193445681463324),(461,446487688287380552016400161017108548452393),(465,9445872513898733871156),(466,9335016377178527531072),(467,10330568524684251570181),(469,1002816060207492161224199684100),(470,227052842434582),(477,7822320286348798533641),(480,210013029621791),(483,9298239987019668201577),(485,16174981321),(488,1139532216055480524),(490,8855337961076086874140),(493,110512730841128),(494,8855337975369738035254),(495,61149680729428819949117457977223651361),(501,131951932522548),(503,139102448975959),(504,1108013066111475752),(505,76170259695040667379466280),(506,210013902258241),(514,32039854985043498058162180),(516,1139543209829204127),(520,4169401053807980822560),(523,1260136399559350903653513161179808075677532192),(528,9076811512392852299977),(531,540479787530133527),(532,34154847921514999659601945),(540,436893148481052697),(541,170437120548886),(548,163),(552,132505044328614),(565,549703412597462412191520178318),(575,15053020595190753755202),(578,309519164669266573278274854934),(582,70122162118142023243907127),(584,1139534415213011077),(588,29319919527911915526553625),(595,9335137999664684212432),(596,131955825426633),(598,138552693170260),(601,8560063959507563290756),(606,12986944728737794744349),(609,1860048774350102601),(633,2271892346101135253292025345753104),(656,1108009218089869447),(658,2398292919408463626248),(659,1720513058646966366),(667,1265564827444183072),(672,14905446628856040898589),(674,122060220711062),(676,4464548955136492544025),(684,74357203016031898994720918),(687,1135030266232430748),(700,12986944727638283395101),(701,1139530566317678644),(705,8053506100),(710,1139542661952815261),(723,132506252402889),(726,12986944724889437282336),(728,9335137974922853499040),(732,188022595969046),(735,1153060604707446836),(737,1139514621251829812),(743,89464680084040120937947153),(747,11806425149670295044137),(750,1720437186572705854),(756,122113314206249757130063904),(764,13023815693936053395461),(765,7932987261437885997188),(772,7895909078421643730977),(785,712789),(789,117658012532788),(791,999917325649174660),(796,14905446626656480772125),(799,76473413590753348012212412),(802,170427993694255),(803,309519165997544756919495245870),(804,279807697917532493240246542368),(805,65804249997893968256935446047940362281),(815,1044949476249313415),(816,1135039063399170220),(826,16174915785),(835,1085469776657268881),(836,127557644099636),(837,139101174472756),(839,1135024213079326772),(840,109955995058228),(842,4464580475937247166496),(843,10330613578273650876441),(869,12986944723789791436832),(871,46525130010742826557783018533422366745),(873,10330424396301230874632),(875,1860180166660710432),(876,14430052518),(878,9076811512392852275335),(880,99136381680793537099407385),(886,1139516820879081524),(896,67103020796430335752716433),(899,1787965337157812228),(900,911223011752229737491532685329),(901,229249919402003),(902,1823994134176776196),(904,436884901539864605),(906,1139533865389334624),(907,3547445),(913,3481873),(917,3023159),(918,436900847075967008),(921,3449113),(923,3514649),(924,3547417),(927,4058576463180920496153),(931,3547421),(932,9076798001593969795207),(934,131951194325124),(937,1139542110049198132),(938,12986944728737727979552),(941,138546787024920),(944,2629929),(945,3481897),(947,3547433),(948,14499618272979467206722),(949,1783483730447679532),(951,1819512527466643500),(955,13577884568688433569833),(961,76473782525628771802038429),(962,2292093043198753985496359578574870),(964,16980517028),(967,3547447),(968,14942340130748496445506),(970,4103490941773579476383233033762195393608728580),(976,3547457),(984,4169432582853663203336),(986,3449161),(987,3481929),(988,3514697),(992,14610298737421724516418),(993,16912416853),(995,2150175606465101724096830399414301),(997,2398355979149364109334),(998,2793793),(1004,1139532216055480440),(1009,118211594100871),(1021,436899197338763296),(1023,945820043848112871114478813250),(1024,16913170556),(1028,436884901674033174),(1029,3481969),(1030,1139543209829343394),(1032,62870046294216368882516103),(1042,131955690807430),(1043,1491011),(1046,4464580462741094080529),(1047,12986944728737324965905),(1059,1441187618913443888),(1060,1139542655241158743),(1065,12987016787982040137801),(1072,7637807818416556556438),(1077,548888),(1084,62871558931741709610090631),(1094,123709488275657),(1100,227055661408278),(1104,116558434082840),(1109,1108005919286091926),(1110,9335137989766461898914),(1116,513186687438883620103046252620795215085593),(1117,123709488251087),(1118,116558702518300),(1123,84121632800820),(1124,1585320401323024457),(1125,64080484575676366804410393),(1126,14295474228),(1128,123159530381408),(1130,1004420928699408543),(1133,626461737411345919634829664281),(1134,240188780329932554224498057238),(1138,12987016787981436035104),(1139,3925099952609621029030692009547774545323360284),(1140,12987016787981905879113),(1141,7933059301432354914332),(1145,1260139123313870600421830444561783207416397865),(1159,7748613360533734592657328120717320),(1165,103371459602790241704534038),(1167,118211594150023),(1168,1139528367697264668),(1184,31435023117833409923325960),(1205,227056533643319),(1206,968387732626989209),(1207,11806208965891655467037),(1208,477898356109135971996419629198),(1209,206716306792489),(1212,80273342496888),(1220,1108013065172451463),(1232,3579082729297818157081),(1246,3925084980185476497832361012339828235668865028),(1253,959376132909613108),(1254,210013029589023),(1256,3383639),(1257,3383607),(1259,154485544902678),(1261,210013230915615),(1262,170427993677865),(1263,135802303840308),(1264,25577460692159741781977912399438903222636397125650),(1266,1153060609002791125),(1269,23019110462),(1272,3383679),(1273,1139542661952872654),(1275,5838921759),(1276,981885336094474395),(1277,436893148011290649),(1279,1067469668241768532),(1281,9297884160865784561694),(1283,869299742987010207),(1285,14295834788),(1286,29319845686869884366176268),(1288,725145517147291678),(1292,34155733495842073737429017),(1296,15200626076827186176032),(1297,3416405),(1298,980563967440941009382442229815),(1302,106115556941876),(1303,3514721),(1304,990911779084845262),(1309,77380587498725151291490356),(1312,279803768797938281253037219872),(1313,1139543211507359950),(1314,210013029670967),(1316,423374103261872160),(1319,1441187618577842208),(1320,1860039978256883737),(1321,968387732828315801),(1331,139103791587380),(1332,207265324343351),(1333,933440945612931493829139628064),(1336,127556838793268),(1341,77380587593326032367927348),(1343,702645114888028213),(1349,10331077467176272396313),(1356,227055460081686),(1357,194070111248406),(1358,3579091736498750619670),(1361,436896997979717654),(1365,170428664832038),(1368,554661822473859659052858130574),(1371,188022998622278),(1375,257520848090887012944982867976),(1377,51681207705638),(1381,1080973869852729385),(1382,1139531116677685405),(1386,3514711),(1394,544992731664162824),(1399,119861063303365),(1409,99136086609449551411879961),(1410,99136086640987943144570948),(1414,53330005188633),(1415,34155733401264833905893401),(1420,3579082725447983898632),(1421,139103791587492),(1422,864776896871931929),(1424,3579051193653321211926),(1427,66800826311576019543400584),(1428,120960709206217),(1431,10330424401798990340103),(1433,34156249905595844747378692),(1434,8302025743298779676831),(1436,2398355979149565435926),(1437,139102516781220),(1440,139102919499972),(1449,194065949990920),(1450,8855139752659871146012),(1463,34154847844943360432537625),(1466,36573843402994766265679897),(1470,15571001477),(1472,1108009218089869510),(1498,4464621025928227135520),(1499,135255500595335),(1500,1153060607123661005),(1503,36574175444402937182822425),(1506,16913170553),(1516,14228103288),(1517,132505581174950),(1522,869295344940499094),(1526,1080981016073895964),(1536,1139516821281816738),(1538,869295344537821337),(1543,99136086640987943144554504),(1545,3579051193653321211912),(1547,869296994543485073),(1548,14647012062339038109700),(1549,210013231210558),(1552,1139540462862303411),(1555,18777455051249496808386898365258080264),(1559,869296994543140880),(1560,1396149973036507155),(1564,1585320401255530525),(1565,1585320401255964704),(1569,194070312574998),(1570,15973671113),(1572,725166955476254736),(1575,122060220809351),(1577,1004420928095117432),(1583,118210990121107),(1586,968361341193584760),(1587,25635987503),(1591,9298127387684947132540),(1592,1261030437799796741),(1595,8032705744873831707113114852130845),(1604,1720568578212225056),(1612,544992731664162838),(1620,210013231112254),(1625,76473450290564167573430425),(1626,14905446628855839596585),(1632,8855446076609772716231),(1633,702630269400129597),(1635,968389382095954055),(1638,3579091732647238639624),(1643,2398355985746635202568),(1645,1139540462862303419),(1647,2398355985748178763798),(1659,1085487370991116408),(1661,1153060609002537147),(1662,292768063391211537),(1663,170428664832022),(1666,14942340134597927993410),(1667,14610298741271156064322),(1669,9076798001593969721415),(1683,999917325649100932),(1691,1396151622303997977),(1700,12986944728737324933137),(1714,1139548159443697837),(1719,1108003720128938134),(1722,995348850271567904),(1725,58337681405932862709162129),(1727,99136086640974748669124625),(1735,1540278906014588953),(1739,1531277205324726301),(1750,1139548160853287132),(1755,12101681149487780249668),(1764,1139528917520589001),(1768,1697904892972556313),(1772,139104396050596),(1773,1139548159443837116),(1775,1108003719927685270),(1791,1153060607593439420),(1796,138003609215111),(1805,1261055728110739464),(1809,111225344864159681416273961),(1811,210014103412791),(1817,89464347903039054343864345),(1827,131957436039345),(1835,76473265944715673285705885),(1836,206716307120201),(1844,12986944728737324982289),(1846,188022998622230),(1852,188022327271455),(1857,1540282755446136851),(1869,76473450290564167573381265),(1876,8560253137630484152392),(1878,1000352269719158940293994381341),(1882,12986944719391476154397),(1894,1648379043718479921),(1899,9445602263833748168857),(1900,210013029621815),(1902,8215069155850231684807248299835396),(1907,210013029638203),(1908,135255904026759),(1909,34155733486834873878650888),(1916,14610330271413866733609),(1928,544975689837969433),(1966,9298172442926566744188),(1972,10330568534580795875353),(1978,210014304714799),(1983,1157557610485874752),(1990,1108017465299157158),(1999,1013432525396369528),(2001,436896996973273113),(2003,752181411314696312),(2018,34154847921516098097430545),(2033,12987016787981905371153),(2045,1076480171736399992),(2060,28724551774),(2062,4169401061502011777041),(2084,1139540462795194525),(2106,1265559328208117785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2600730 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x281a01ac4490529 0x1124600404f8892 0x21622485c280c7 0x6aa04fc449182d) (w 0x11246bd40b18892 0x2d62248d268167 0x272a069c4491cad 0x112451d40fd8892)) (q (w 0x51e22488ac821b 0x3a6a0a6c4491965 0x11245f2417b8892 0x65e2248a7a82fb) (w 0x9aa0d1c4490bf5 0x112431741a98892 0x6b622489708357 0x50a0dcc4491019))) (q (q (w 0x112434341438892 0x73e22487828377 0x16c205ec4490179 0x112418541d58892) (w 0x45e2248116841b 0x520d8c4490361 0x112402840158892 0x1fe224807e80a3)) (q (w 0x26620cdc4490335 0x36c35d88bf033a 0xdf4038887d0002 0xb22014c029113a) (w 0x1b0418d849114fe 0x1240008029128a 0x53c62788248053 0x42cb89990a36)))) (q (q (q (w 0xa602480290d76 0x3e2c8814f001d 0x12401480010636 0xbdc0a189f28003) (w 0x1aec0008999012e 0x22ac4f98a308053 0x25e204bc51b1bbe 0x1cac16540db81ba)) (q (w 0xa402440dd93ba 0x50e01089988053 0x9dc031802d0525 0x21c11281d50802) (w 0x36a016c2c10426 0x146c3f181b301ee 0xa400086bb1332 0x49408f87068003))) (q (q (w 0x21e331815c8053 0x25a06dc1e31dd5 0x163c00440978296 0xa1c339805081ef) (w 0x1afc12b8f8d0c22 0x188c4cc405185a6 0x159c2b888f2823f 0x8409941258b5e)) (q (w 0x26920aec0011386 0x1e120cec0010556 0xb7c08e83c3048e 0x67635c819c83ab) (w 0x3fea109c11f1349 0x279434c86a11772 0x455189a48437 0x1d32111c98b09d6))))) (q (q (q (q (w 0x94c12c803503e2 0xb4c16886131636 0x88e11189be83e3 0x8a456a901903e1) (w 0x2a643bc832d1cda 0x44d2842f0266 0x44d289c30b5e 0x5042078db683e3)) (q (w 0xcb411482d30c02 0x1c5c3db8343048a 0x14fc3ed87d70f1e 0x26942d784eb03e2) (w 0x7c64c589bf0002 0x7c44a282571809 0x3cc44e41f1833a 0x22fc118c1d3044b))) (q (q (w 0x4cc0ce81f10467 0x40a0f8c0011386 0xb4c30980e904b2 0x154c0bb40e985a2) (w 0x1cf4386870b031e 0x1320bbc2850ede 0x88a026cab109a6 0x7220c7c95b03e2)) (q (w 0x27c41d68e831db2 0xefc0bb41c993a2 0x23a473687d313d6 0x8ac11681c90fd6) (w 0x1de20bbc0dd0b5e 0x10cc0bb832d1532 0x5dc19641c98b5e 0x1f6c3c7871702d6)))) (q (q (q (w 0x6bc2d781c90a7e 0x26dc00089a51316 0x63c11189bf12ee 0x73c0f3889c82d7) (w 0x1aac1fb82a9185e 0x96c1a88289073e 0xf341a686bf02fa 0x6740b589450272)) (q (w 0x44e1813312b6 0x88c11982230396 0x44e18133033a 0x44e181330042) (w 0x4cc025895a8043 0x189410d416b8002 0x409981b90c9e 0x256c4e18021006e))) (q (q (w 0xac403140218d72 0xba0bbc3fb07fe 0x19cc0e381bf0aba 0xbe03186db05ae) (w 0x391c26c84d5038d 0x3a40bb802f07ee 0xb4c10a804f009a 0x22fc017c1ff0266)) (q (w 0x42c4e189a50252 0x136000819d0baa 0x215c44e82af0139 0x76c0e986e30102) (w 0x1aac19285630396 0xa6442985e3117e 0x1fac1e68353073e 0x95c17f86bf02fa)))))) (q (q (q (q (q (w 0x13ac02689450486 0x17544c5810b137e 0x26940ce89c30b5e 0x90c3f5404d8002) (w 0x4a442b89451cd2 0x33c18c88bf005a 0x270c2d7804d006e 0x262c0ce802112b6)) (q (w 0x1cc35c8001134a 0x27c43b1890e805b 0x8b419687790efe 0x15a43e0812d00ca) (w 0x292026c5af0ae6 0x4ca031c6650862 0x4040c9c301e6 0x18c026409d833a))) (q (q (w 0x27444e85af0c3e 0x269401089b712ee 0x1364c5802d0002 0x27c476c821d0659) (w 0x1fdc3f5878f0e2e 0x16bc06e804d10a6 0x48c016898b136e 0x26fc00089a50042)) (q (w 0x22fc11885e2809b 0xd4441883cd145e 0x196c6b28c210a4e 0x4cc275839f0236) (w 0x40be86bf033a 0x18e085898b137e 0xf341a889f910c1 0x66455f409d83fe)))) (q (q (q (w 0xf043b7870d00ca 0x22fc090812703a6 0x27c440582cb013a 0x1fdc3f587f10e8e) (w 0x16242ce8853113a 0xa5c03185630fb2 0x26dc4bb86bf02fa 0x187c27589a50216)) (q (w 0x4cc08d898b137e 0x1344a2819d0002 0xb4010895b1386 0x1024024402d8d72) (w 0x22fc0ce81ff009b 0x29600089a50252 0x27c4293820702f9 0x22fc42b8e690fd6))) (q (q (w 0x270c01b814d02f6 0x1ae4067c5af12b6 0x26944c5810b033a 0xb405289450002) (w 0x86039895b0042 0x1faa016c6d10249 0x15a42f187910986 0x16bc0c886390ae6)) (q (w 0x19448740a589d6 0xa6c3b7821d0e1a 0x1d9c4f8880b1db2 0x1fdc3f587f10f1e) (w 0x187c27585af11d2 0x376095812301ba 0x15cc2b483c3082d 0xddc1c180a50322))))) (q (q (q (q (w 0x25dc11284eb0b5e 0x2664010819d136e 0x26944df80a58c46 0x2692074c98b0002) (w 0xba079c0011132 0x39e445f80f30216 0x17544ad87eb13a2 0x26fc07488e9033a)) (q (w 0x12400089a51316 0x26641c38224805f 0x5ac4e18021033a 0x44d28623005e) (w 0xebc6ba8146805f 0x2c41fc80470396 0xb042d789c3006e 0x77444e403792b6))) (q (q (w 0x25140288037070e 0xdc44ad819d005e 0xbe00089a50042 0x262c00080a51349) (w 0x23a406e8c42806f 0x844db8977006e 0x262c0178001134a 0x22fc0ff804d137e)) (q (w 0x26944ad819d13ee 0x64454e40378002 0x18c11284eb0b5e 0x844ad819d0ac6) (w 0x262c4df8037128a 0x44d289c30266 0x6c0ba8a0c808f 0xba40328abf0826)))) (q (q (q (w 0x162404e88bf03a6 0x2a6408580630fb2 0xa6c3b583890316 0x130c4058ee70596) (w 0x1fac3f889d113e2 0x270c099804711d2 0x256c0ce89b712ee 0x187c27585af0042)) (q (w 0x26944df86bf005e 0xdc4a2898b0002 0x1ec4016872c8037 0xfec03581db075e) (w 0x3b5c1048857117e 0xe1437c889d0352 0x6c366838706f2 0x26dc4bb89bf0c3e))) (q (q (w 0x841b8895b033a 0x26942d785d51316 0xdc4a2802f0002 0x227454d882e8037) (w 0x5ec085820910ae 0x256c4e180cf0162 0x6c35c85af1316 0x26940ce8037128a)) (q (w 0x860ae801b8002 0x8400d86b70285 0x862d7805a8037 0x269401080811139) (w 0x1ae40ce801b0002 0x1fac52082428043 0x16bc0f4837d0bc6 0x1ae4040402d89d6))))))) (q (q (q (q (q (q (w 0x6744df802d113a 0x262c01089450036 0x8fa016c001134a 0xb3412b8353046a) (w 0x1c4445f81390d7e 0x844a2802d0036 0x7740ce4021833a 0x86010802f913a)) (q (w 0x3ad461c85ad08fd 0x7a43cb87eb03ea 0x30e42d687fe806f 0x27c40f485af1d6a) (w 0x10c455b4047806e 0x7d440385af058a 0x1fdc3d089d113e2 0xb433b8037008e))) (q (q (w 0x262c0108977136e 0x44d2801b03d2 0x26941af8073005e 0x1982000c0490002) (w 0x6e0e685ff0532 0x22010c10910cd 0x22016cb410192 0x239c2ef402f89f2)) (q (w 0x11e1e5886e806f 0x20dc02b81450309 0x303c01c80ed1892 0x180420788d5041e) (w 0xf5458682d31102 0x146c227889b1116 0x209c0f180d88093 0x1ad4000404d8672)))) (q (q (q (w 0x14660c873a8003 0x16e6a485a501c9 0x25cc31088b91769 0x1694076406389d6) (w 0x2cd413680f680cb 0x6d4421406b9182 0x1ce29486f50122 0x9d4039840f1afd)) (q (w 0x22cc051884c80e7 0x144aa40819126 0x18f40d089bb1c4e 0x28e0a88950813b) (w 0xacc085842f1add 0x1b413a840f02c6 0x10bc5c040a58d7a 0x2c626e8f5d0dc2))) (q (q (w 0x269a064c3371335 0x2444a140a38146 0x3b40814091800a 0xa84002887e819f) (w 0x12440d182c881bb 0x16a072c6c104ea 0x2f6a02dc1ed09da 0x9bc1598245085e)) (q (w 0x1e240c98229081e 0x1d9c03686210c9e 0x16a074c973103e 0x16e40e8a2f00d2) (w 0x1e42034c1c5128d 0x3ad461c8d050eaa 0x97452140f383d2 0x4262cc83d081ef))))) (q (q (q (q (w 0x2642051c0a31339 0x1734380411b8192 0xbe282802e8243 0x12a426c85cd038d) (w 0x9740494123988a 0x4960f581a08127 0x49e4c0826912fd 0x260a095c1eb133d)) (q (w 0x26a2009c94d0026 0x7c064409d813a 0x4b638a80a30d66 0x260209cc0071345) (w 0x1d40204143855a 0x27c020c0990206 0xbc0204099805e 0x9429184208083))) (q (q (w 0x720a3c6bd0952 0x311200ec13b14a6 0x4fc05a855909aa 0xe21f86bd0006) (w 0x97a05ac44512d9 0x1504044413f8002 0x3e600080f88113 0xee41f388cd0c11)) (q (w 0x4008414d8002 0x96077802482a3 0x57600089a70796 0x5ae01a800106d9) (w 0x97419382fd15de 0x5d600086bd02ae 0x21fc0f78f11134e 0x5de0ae898d01f2)))) (q (q (q (w 0x251a0bdc011128d 0x29ac176822f07e6 0x270436184eb176a 0x5744c68177078e) (w 0x21fc0f789bb134e 0x1a20aec00101f2 0x21fc7d181778022 0x40ae853501f2)) (q (w 0xd0461889e082bb 0x1e3c39c8a4f0c8a 0x1b0c34a881f0f42 0x5d20bec3b903c2) (w 0x6164c683c70c42 0x26340c2817d02f5 0x269c466888d113e 0x3e44dd897b10fe))) (q (q (w 0x576000815d1362 0x2b546c784591c35 0x20541a086c30f1a 0x275c1e5898d036e) (w 0x21fc0ae811d0772 0x205472c417b81f2 0x270450581b7131a 0x3e443f815d02f6)) (q (w 0x2cca0c2c00104e2 0x19941ac803f0f2a 0x16e46e88c31068a 0x4741dc8a69108e) (w 0x20544e8878f0f42 0xbb41d3881b1016 0x1874361881f0e72 0x25ec0c2817b1382)))))) (q (q (q (q (q (w 0x3e443f815d1376 0x40ae853502ee 0x734022868e807f 0x9c416682c104f2) (w 0x2edc08140458002 0x9ec255801b01de 0x1af4169818105a2 0x1140aec00104e2)) (q (w 0x1164d3803f12ba 0x42a488cd113d 0x227c3698a0282f7 0x26c47bf88cd014e) (w 0x25cc40f873902f6 0x21fc1e5898d00da 0x11407c89a7007e 0x23342af40a78002))) (q (q (w 0x44468b290952 0x227c369806a830b 0x233445d80b10432 0x1c2442c817b1362) (w 0x1af40c2898d00da 0x1ce43b387b91016 0x1b0c40f881d1036 0x21fc05389c10c3a)) (q (w 0x269c28d803f12ba 0x116000804501f2 0x1b040d8810118dd 0x25744d38045128e) (w 0x20a022c001007e 0x11401f895d0a6a 0x1ec239403f8002 0x107c05d82d50882)))) (q (q (q (w 0x5d443940458002 0x3ad40b4406b803e 0x306c466885b046e 0x21dc43588750bba) (w 0x443483b910f6 0xa340a78c4e8107 0x21cc28d80830b22 0x27c440f87a1003e)) (q (w 0x396440e8a2f102a 0xfc2041c00110f6 0x1a2c4ef828d05a6 0x21bc138806b0106) (w 0xfc00f8873008a 0xa32035c00101f2 0x21cc035886704aa 0x401f801f01f2))) (q (q (w 0x2354077803880d7 0x17c30c80398c02 0x2c3446688b11122 0x1144c282711306) (w 0x1af400a40a78002 0x562c880ef029e 0x29e00080a70baa 0x22c408080970205)) (q (w 0x1a2c58680ef13be 0x5d4053894d0026 0x1140358271007e 0x233444b40138002) (w 0x7cc48f8880812f 0xfd40be8d37119a 0x207c40a878f13e2 0x146c00f85290d86))))) (q (q (q (q (w 0x29e0008339104e 0x38a058c00101dd 0x186435e80b107e2 0x4fc053814f8002) (w 0x29e0358013007e 0x4dc466804d0091 0x1ee402282710baa 0x1b0c40d880b103a)) (q (w 0xd2024c001029e 0x2edc0a0414f8562 0x40c0bdc2d304b2 0x1a2c07789df0202) (w 0x616000827112a6 0x1240c2800505c9 0x1ac009803f027e 0x3bc0814013814e))) (q (q (w 0x12600082550202 0xb8407985410bd1 0x178c4668a6b1112 0x250c41384eb001a) (w 0x2074517881f0f42 0x1af436e400d8002 0x3bc2128103014f 0x3449e849104ea)) (q (w 0x44a18e590a36 0x1694660854c801b 0x2ed403e810b054e 0x32640818203015a) (w 0x40445481e31086 0xd9c4448b3b00b6 0x24f407788cd13be 0x3449880730d16)))) (q (q (q (w 0xf7472c881d0f72 0x5d402489371286 0x146c0228013024a 0x1ac138803f01f2) (w 0xb5475440138002 0x4c13885290286 0x1f6000803f003e 0x496000825f007d)) (q (w 0x5240c2c0011199 0x268c30d896702fa 0x13444a4149803e 0x20740a4812d119a) (w 0x1f409289a31cb2 0x4ac035803f003e 0x4c0bb80010026 0x11c01240138002))) (q (q (w 0x9600080f910de 0x193c35e832f01ed 0x17c17340478002 0x20e2026c001130a) (w 0x4240168211068e 0x3724594841f0176 0x34dc026806b8002 0x1b0c40f878f0e72)) (q (w 0x2ec35e8988809b 0x430c8acb083e 0x4540ec816080fb 0x2354067406b80d6) (w 0x1452067c51b0856 0x3b410188110b9a 0x40c15a884b00ae 0x180c080834715ca)))))))) (q (q (q (q (q (q (q (w 0x22440f18b3b019e 0x175428d80ef030a 0x1ce40358b0d1162 0x403e86c3103e) (w 0x1abc36380b281ef 0x13c42586bd0666 0x3dc114823d0b9e 0x2534586868b1162)) (q (w 0x88439c876700d6 0x146c361804d103e 0x136000804700fa 0x84442880c51059) (w 0x2ec4668109005a 0x22346e48b29083e 0x544c1406b8002 0x11c03e804d00d6))) (q (q (w 0x4009803f004a 0x8466380ba802b 0x86000851b10de 0x1ac4a183551085) (w 0x1f42b18cc7005a 0x3724594841f0176 0x96000851b0796 0x1a42016c10100fd)) (q (w 0x3e400a8021004a 0x560008013007e 0x217406788d50079 0x103c582842f13b6) (w 0x622010c6bd0a36 0x16dc25e402586d6 0x6fc2e58024807b 0x2b40a580ed004b)))) (q (q (q (w 0xf442e8203009e 0x41c42d80ef051a 0x20d435e8021119a 0x21ec041870909d6) (w 0x207c3b3851b008e 0x28bc3dc881513e2 0x1b0c40d880b103a 0x219a010c0010c42)) (q (w 0x5401f80210022 0x8600080f90026 0x394007808310cd 0x3e4010887501ba) (w 0x222a007c015007e 0x8600088cd0a92 0x25bc2a0829116e9 0x28bc227815301e6))) (q (q (w 0x1e840f782dd103a 0xf631086c3103e 0x5400980e9001d 0x23345aa404d807e) (w 0x1ae00081ef149e 0x1534012c0ad0049 0x13c07788eb03e6 0x80c217840f020e)) (q (w 0x220441b8b03181e 0x1af402d81851136 0x2c342a4806b0042 0x1e84036851b0a52) (w 0x1b0c40e87b9103e 0x2fb2010c0010c42 0x7bc01e86c100c6 0x113c09b851b001a))))) (q (q (q (q (w 0x1884361881b1016 0x18a01ec0010042 0x24c446686c1163a 0x16e000851b12b2) (w 0x22241cc86c10361 0x16c0c285490002 0x1342948021007a 0x54007803f01f2)) (q (w 0x5f404b40218026 0x422781530c42 0x27440f8739014a 0x1884361881513e2) (w 0xb944a9403d803e 0xacc0a28d0a80b7 0x146c20788d5019e 0x9407640638d7a))) (q (q (w 0x4040b181030216 0x435e851b01de 0x80c0318107009e 0x1c243698851116e) (w 0x16c00289ad112e 0x1b401f803d030a 0x1ee440f87670e72 0x1b0c40d880b103a)) (q (w 0x4c00a8621001e 0x96000804d0042 0x431080110019 0x24c40728952801b) (w 0xb449e400d801a 0x1cc048402d8002 0x3e4012800d005a 0x8404e881d0f72)))) (q (q (q (w 0x3c361881513e2 0x7c00980150c42 0x2252006c04d007e 0x21cc007c549119a) (w 0x50c0098001003e 0x341e5803f0a52 0xbb40a6401581f2 0x7c4d18529074a)) (q (w 0x30645128ef88043 0x22012c16504e6 0x9402b836f017a 0x173c054884f0406) (w 0x299c1148241009e 0x31c4505862706ae 0x61444a81e30506 0x2c3445a80210d16))) (q (q (w 0x1ce43d089670256 0x20544f8881f0ece 0x1874361881d145e 0x21cc00980151346) (w 0x3e401f801f001a 0x3c0a140158002 0x14a40a88069002a 0x7c00688730026)) (q (w 0x3e00080f9007e 0x14a40be81bd0285 0x187400389670256 0x4c46688950272) (w 0x21cc00780a3133a 0x3e401f801f001a 0x400681770002 0x21f2007c9c3001b)))))) (q (q (q (q (q (w 0x26fa009c00d01f2 0xb4c01c401582ea 0x9c41dc8439117e 0x13ac4ad8049128a) (w 0x1144c58013002a 0x25e200fc001001a 0x3bc4ef810102f6 0x3c006801f0d16)) (q (w 0x29a00fc00104e2 0x9d40778979084a 0x7c010c9af0922 0x4007851b001a) (w 0x96023800e803f 0x293c32480870f39 0x1af400889450772 0x256c17681ef00da))) (q (q (w 0x262c4df84eb0c3e 0x1f1a016c0010656 0xdd41bf84bf048e 0x10a45878b6f1632) (w 0x1b461382ed03de 0xb201cc61f09d6 0x4c00f800d004a 0x3c28d800d0042)) (q (w 0x90403f40138002 0x25e2010c0010dda 0x3bc0808a1900ca 0x25144fd88bf0a36) (w 0x11c4df84eb0042 0x3fc4d7832b1316 0x233444e40218002 0x3fc4d7802103c6)))) (q (q (q (w 0x4c00f80f910fa 0x3e000800d001e 0x25144df8a511441 0x16bc0f780110f12) (w 0x4138832b1316 0x25e405680588027 0x23340778b390966 0xb4c53382d104e2)) (q (w 0xee47e28857040a 0x4fc4df8011128a 0x7e000832b1316 0x7c010c18500e1) (w 0x251408e89f7117e 0x21f400989af0022 0x270c00789a501f2 0x344ad8001001a))) (q (q (w 0x98c5a98c768023 0x1b44bb89b70b5e 0x262c0c2889d03de 0x3e443e80010656) (w 0x344ad800f134a 0x189425340138022 0xcd457784fb0ce2 0x1bc46d681970d8a)) (q (w 0x4c4d785910c9e 0x4e000800d1386 0xee446687cb1139 0x26940a88945023a) (w 0xbb407c887d001e 0x256c0088013137e 0x1a5a008c001001a 0x227427581e30a6e))))) (q (q (q (q (w 0x2840c289bf128a 0x1a2c195898b0096 0x4e00080ff135e 0x22742d781e30931) (w 0x262c18781850ac6 0x26bc34583d90656 0x237200fc00101fe 0x427585af084e)) (q (w 0x61444e802583c6 0x26bc009801f137e 0x262c4d2801101fe 0x3e443e89c30656) (w 0x36000800f001a 0x3e000838f19f5 0x46000862b10e5 0x4e00680f90129))) (q (q (w 0x180200fc6b10019 0x1b341698181069e 0xb60008271001a 0x269201ec15d12b5) (w 0x183a00ac01f002a 0xb4c35e8ee901fa 0xe04009873f0cc6 0x4466889d001a)) (q (w 0x19dc01e801f134a 0x3436689a5002a 0x3e9c13c4015803e 0xb341608689039a) (w 0xf600082710162 0x4740c28cc319bd 0x56400683b90042 0x56009801f002a)))) (q (q (q (w 0x12ac4ef8bb70035 0x604016827b01c6 0x2c400686cd05a6 0x256c01e800104e2) (w 0x227200ac01f002a 0x153200dc01f030a 0x172c632874901fa 0x146c31281b316fa)) (q (w 0x26fa010c0010d7a 0xce405c80211dd6 0x62c00a898b00da 0x15d400981e30656) (w 0x7c4d2801b001a 0x3f45c0401b8002 0x1af445d813d0a42 0x269428d801b135e))) (q (q (w 0x25aa00dc001003e 0x5940aa872f0cc6 0x860f083b9023a 0xb60f185751341) (w 0x22fc016820d135d 0x1894010895b13ee 0x1b400d8185113a 0x4c00a832b1316)) (q (w 0x86000801f001a 0xb61e290750da5 0xf62c785091235 0x191c34286e70a75) (w 0xce44138341077e 0x187c03687b103aa 0x71a01fc11d0b72 0x137415380430876))))))) (q (q (q (q (q (q (w 0x2b401e8f9f007e 0x1edc405870910ae 0x1cd44e989d10ec6 0x4047b489790e5e) (w 0x944d78a1101de 0x187c036802d117e 0x3401089bf090a 0x4740c2889d002a)) (q (w 0x4c195801b1316 0x7c2c18001003e 0x344167400d8002 0x1d6c04a8001001a) (w 0x460008011027e 0x94404282fb0069 0x1dc0e681410b7e 0x3d408140138002))) (q (q (w 0xb4c00080e70026 0x1bfc138875b0027 0x42ea83d90022 0x5600680de8023) (w 0x46006829f0022 0x29c400e80030205 0x18c435e867518be 0x345e240038002)) (q (w 0xe2ea80028037 0x22200eccdb0069 0x3cc75a8c3905ba 0x21400e401f83d2) (w 0x8f4018833b0cde 0x6c00ec64f0f12 0x860008003001a 0x1d6a012c00d17b1)))) (q (q (q (w 0x3401089990d6e 0x34001801d0002 0xa7c006818d0002 0xc544504003801a) (w 0x3414e8003001a 0xf9c1b083de803b 0x175c27586bd1126 0x914331801f05da)) (q (w 0x1bac654897f132e 0x1e3c3d086b31556 0x28bc40a89f1103e 0x206c4058777103a) (w 0xee40068acb0d86 0x6c2ea86ff104e 0x441ec8003003a 0x7e00080f0803b))) (q (q (w 0x35c006801d0539 0xc5443e401d801a 0x86001801d134a 0xbb41f381e9042d) (w 0x44a283b9137e 0x22740638578805b 0xb43cf8a2f003e 0x26fc275800d10fa)) (q (w 0xc00e80211316 0xec1cb40038022 0x22840008011801a 0xc008401d801a) (w 0x16945da40118002 0x3400888a08043 0x21f401d895a8023 0x40018011005b))))) (q (q (q (q (w 0x3409f8bc48007 0xc61dc848c8023 0x211c49083712091 0x29243d081fd03d2) (w 0x914133883308a2 0xc433a8ac3148a 0x193c1dc85af0c62 0x3429a86b11002)) (q (w 0x18843128030807b 0x34358803d024e 0x4400680d70a6a 0x4c400403d8006) (w 0x1ac40008271001a 0x13ac14d838a8027 0x202c09388471db2 0x189c0f487a113e2))) (q (q (w 0x207c40a881b048e 0x1b0c56180311492 0x7ac424861d05da 0x3435883b91002) (w 0x35c00085af0a6a 0x175401e86ff0026 0x17400683d90006 0x89c2ff40138006)) (q (w 0x47a018c00104e2 0xe001800d0026 0x4001802d003a 0x4e7d180d68007) (w 0x6ec00ec0750195 0x21344bf80b70a22 0x8f467e8f1101a6 0x308436382c703e6)))) (q (q (q (w 0x340c583930dc6 0x9c004402d8002 0x1b6462286750ea6 0x224c2a4897f04ba) (w 0x266c1dc81ef005a 0x22cc33b86b113fe 0x9e000800d161a 0x34009825d131d)) (q (w 0x5ac004402d8006 0x55c62286750cde 0x224c2a4897f0d7a 0x266c013802d03ca) (w 0x4c008898f0d62 0x460008003001a 0x32d41798c891d99 0x20140f783f5149e))) (q (q (w 0x35c3598010804f 0x17341524011801a 0x1a8c32c80fb0012 0xe4c1d1863f1bfe) (w 0xb600080eb159a 0x1b6458d82530219 0x17c30c861b12fe 0xf6437f802d1126)) (q (w 0x266c4cb89930baa 0x3458688b30d62 0x2c9a01ec00104e2 0x2b342c681f7005e) (w 0x384254402f8116 0xa2c4bf884d005e 0x175401e8563177e 0x1ac44cd83b9132e)))))) (q (q (q (q (q (w 0xf60068b0d1166 0x265c01e861d02bd 0xf60f7800d131e 0x7bc52782ed004d) (w 0x35c359803c804f 0x3400180130022 0x9c408b84ac8023 0x224a009c001001a)) (q (w 0xd44bf812f0a92 0x1bcc00780bf047a 0x22cc34581170372 0x4009800d161a) (w 0x1acc006894f095a 0x3406b80030022 0x23c1dd8ae48027 0x7b40fc810507b6))) (q (q (w 0x2cc158884d07ee 0x564006804f006a 0x9c4163831f0642 0xb54015403d8002) (w 0x196c14c8107056e 0x12b4345803d042a 0x3458688b304e2 0x841cd402b8002)) (q (w 0x52c0d6804112fe 0x7e44cb85d5159a 0x16e401b4021815a 0x263c08e85af0dae) (w 0x213407d81030042 0x1ce44c98159068e 0x1ee440a89d1103e 0x1874361881d145e)))) (q (q (q (w 0x3ac0c586cd132e 0x860008b0d1166 0x4840d28ddb0011 0x112c0d68391009e) (w 0x40c0568acd0296 0x1a2c0fc80eb01f6 0xc144bf40098002 0x2134004898f0502)) (q (w 0x2c34459802103da 0x6c4cb802b0c3a 0x862b1800d129e 0x299c054887904c1) (w 0x80c53884cb0ce6 0x1b6425483570c4e 0xa04426898f188a 0x224c2a4897f068e))) (q (q (w 0x1ce458688b30042 0xac30e86c3103e 0x444a7801b132e 0x209c001800d0026) (w 0x40bf40218002 0xe6c0858162806f 0x25fc03688530b4a 0x175456680eb0082)) (q (w 0x4006899702b2 0xfe47488da807b 0x80c01b809f0079 0x341c60c8c98807b) (w 0x78c1418c710bbe 0xfc4c7803d1126 0x6c0108fe3109a 0x207439c87b9145e))))) (q (q (q (q (w 0xac30e86c3103e 0x265c4a78b0d1166 0x4400688271326 0x4635980030026) (w 0x53a009cc3b0d9d 0x1ec18f81cd0062 0x9c451683eb058e 0x262010c00105aa)) (q (w 0x7e40758acd006e 0x4406b402b8002 0x37644e14011801a 0x26fc13882cd004a) (w 0x33dc00e40318002 0x16944f88248803b 0x382439782e319ae 0x262c54581a700da))) (q (q (w 0xae418080af003a 0x40c67e80d310ae 0xee416380fb047a 0x3ac82486e31842) (w 0x270c4d2864f0726 0x26642b1856d04d2 0x7bc0c589b7001a 0x44012401d8002)) (q (w 0x41c98092807b 0x27c43cf8026807f 0x4c682872f0e6e 0x7bc2ef88c90d96) (w 0x3b641b18d068027 0x70c65a870704ce 0x293c6188b2f0756 0x1e3c39c89f10f6a)))) (q (q (q (w 0x1fac3f785f90f42 0xfc4c580130fee 0x9a44e189a50772 0x26640f7801d007a) (w 0xc44df89b7001a 0x440018827128a 0x343e189988027 0x1bcc011401d8022)) (q (w 0x256c00e800d0266 0x4e00889bf0026 0x9c435b83651385 0x44df800d1332) (w 0x5e40308050803b 0x2c840b8835b01aa 0x126c24b81951826 0x177c2f285b309e6))) (q (q (w 0x78c3fd856f061a 0x3b72011c3b919fa 0x1e3c39c8ead1862 0x8c3fb85f90f42) (w 0x78c4db844f003a 0x344cc856f0772 0x1dac60c8cfe803b 0xdfc1ba8a4f18ce)) (q (w 0x1543cf878d1062 0x744c5809b01b2 0x78c0068999136e 0x34379819a803b) (w 0x744ad89bf0f86 0x4c44e800d1332 0x444138003128a 0x22fc08a88088027))))))))) (q (q (q (q (q (q (w 0x158c2b689c3005a 0x3e8c4d285d50dfe 0x76006899912b6 0x215c3e1802f0059) (w 0x74186828b117e 0x26942ea86770dfe 0x344cc83b91f46 0x1f340b4401d92b6)) (q (w 0x17e400c88e51b2e 0x59c087811900de 0x662b781ef0182 0x1e7c3fb88e502d1) (w 0x7bc00c87370e72 0x6427184108033 0x7444e856f0516 0x256c0f783b90ff6))) (q (q (w 0x113c4db800d1332 0x365c207827a8033 0x215c7f187ed1446 0x8444e82010ade) (w 0x9c433b800d1332 0x209c00c800105aa 0x4c00889450006 0x177463889bc8033)) (q (w 0x27c43998a2f1862 0x1e6c3cf803313a6 0x293c3fd83eb0f2e 0x209c0f782ed0772) (w 0x19dc4db800d1332 0x444a280030026 0x44c4e6401d8002 0x3dd2010c1d90b6e)))) (q (q (q (w 0xfac01980ab0586 0x27c4391871f0186 0x1cbc39a85b30ed2 0xd1c80e85650ad6) (w 0x19c17784f106aa 0x22fc015885703da 0x26dc00689990042 0x744ad80010cee)) (q (w 0x209c13489c3134a 0x4c4a2800d1332 0x9400880030032 0x314c15240238022) (w 0x43008a71083a 0x340108998804f 0xa0c2024021936e 0x28bc2ee8d9718e2))) (q (q (w 0x1e7c4f88a230e66 0x1fec3cb87990f36 0xbb40f183b9149e 0x227422789b712b6) (w 0x251400980190046 0x4400689990006 0xc8431380268057 0x433b86a70d5a)) (q (w 0x22fc4d2868b058e 0x48a013c0010042 0x8f4120804f18ca 0x26940158203004e) (w 0x215c33b82691386 0x15bc01088bf06aa 0x344cc8023113a 0xc4a280130032))))) (q (q (q (q (w 0x1adc0008011104e 0x66008800d1332 0x86000800d02da 0x76008895b003a) (w 0x256c00e80391139 0x262c4a289b7104e 0xc01080130032 0x3ec632401d8022)) (q (w 0x25042d2842f0a8a 0x215a011c001199a 0x158c01181ed0012 0x27ec45f861f00da) (w 0x13c1fb400989d6 0xd5442b8c2f0722 0x22fc0fc80370012 0x4275868b13f6))) (q (q (w 0x266413489a51386 0x36a004c98b001a 0x74004889d0ade 0x2664001802100da) (w 0x644c58945001a 0x4401280110026 0x1c00581268007 0xd4337833b0222)) (q (w 0x343ad86f1001e 0x2664358800102ae 0xc00689971322 0x4600082c68013) (w 0x15ea009c0010725 0x402940198002 0x86000875a803b 0x231a011c00102ad)))) (q (q (q (w 0x41f540278002 0xb600082708057 0x4c2017c0010075 0xc0ef40018002) (w 0x19bc01a40318012 0x3c0068023003a 0x193c3788007001f 0x2435b802104d2)) (q (w 0x2600483690062 0x26bc001800d11a1 0x6c4e1401d8006 0x20200ac015027e) (w 0x6e4cd897f02fa 0x344cd80e912fd 0x3a011c5a70d66 0x8c4e1864f0de2))) (q (q (w 0x7400a86b1001f 0x3c0068bd90012 0x3e004801d002a 0x1c00586b311b5) (w 0x740068bc5001a 0x1a004c00f0012 0x94006880107de 0x1e00e800f0012)) (q (w 0x2600686b30235 0x1c4df800d0305 0xac35680ec800f 0x61c49c400b8022) (w 0x1e003800f801a 0x87a008c00d02b5 0x740a3800d005a 0x5616980070cee)))))) (q (q (q (q (q (w 0x2d40d588ab0031 0x6635e813b0b8e 0x19dc00e81470021 0x7c4494011800e) (w 0xf9c0e886b310e2 0x344b9881f0f42 0x5400382ed0772 0x6413e40118022)) (q (w 0x332011c01d001a 0x52c0e0846b033e 0x2b34015820b015a 0x962e380070cee) (w 0x3400880231141 0x5cc1ae40118042 0x5c0148cfe8047 0x16942dd81350c96))) (q (q (w 0x27c44e98677148a 0xf9c3ce880b0f2e 0x5e17683b903a2 0x187c27086651c45) (w 0x5c1ba80228053 0x1e643ce880b0052 0x7c44e81d107ce 0x262c43e8019117e)) (q (w 0x209c0108011136e 0xee433b801d028e 0x4600a800705da 0xbc404e86b30035) (w 0x20543d089f103ae 0x3430e86c3103e 0x51c29a8003104e 0x440038677003a)))) (q (q (q (w 0x4542924017802a 0x38cc3b082f08033 0x7ec012822910ae 0x187c1ec80130016) (w 0x1b400c88bf0b8e 0xbb433b81471316 0x2e00e8015000e 0x270c0058071034d)) (q (w 0xbb40088159002e 0x740a380150772 0x24005c0070cee 0x144ad40098006) (w 0x7400580091386 0x345ec86b1000b 0xbc03c4005800a 0xcf2004c00d10e2))) (q (q (w 0xb6c122812903a2 0x40e681411166 0x7c04683b9117a 0x263c01688a10012) (w 0x232c006897f05aa 0x1acc006898f12fe 0x1400e80070cee 0x2600689988003)) (q (w 0x2e35b81331001 0x4004800d000a 0x143c32f80268003 0x44126816e8023) (w 0x21c4313801f117a 0x200406482810772 0x4003861d003a 0x344bf8005131e))))) (q (w 0x2a000c6b30d62 0x140008009001a 0x34002829c8003 0x1c1838bc4800f) (w 0x84c0008003001a 0x5440078005001a 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h58 h59 h63 h64 h74 h92 h108 h114 h115 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2600730 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3821,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z810,(R Z1658 u92 92),(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨Z181,Z3940,Z181,Z181⟩,(R Z1041 u92 92),(R u101 Z1889 101),Z2875⟩,⟨⟨(R u74 Z505 74),Z4020,(R u74 Z505 74),(R u74 Z505 74)⟩,Z1218,Z2048,Z3317⟩,⟨⟨Z656,Z4104,Z656,Z656⟩,Z1516,Z2355,Z3569⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3866,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u21 (R u1 Z842 1) 21),Z1753,Z2667⟩,⟨⟨Z290,Z3961,Z290,Z290⟩,(R u21 Z1085 21),(R u101 Z1932 101),Z2911⟩,⟨⟨Z525,Z4039,Z525,Z525⟩,(R u121 Z1271 121),(R u121 Z2102 121),Z3390⟩,⟨⟨(R u74 Z703 74),Z4128,(R u74 Z703 74),(R u74 Z703 74)⟩,Z1542,Z2377,Z3619⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3901,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u114 Z929 114),Z1800,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z353,Z3979,Z353,Z353⟩,(R u21 Z1142 21),(R u37 Z1970 37),(R u121 Z3041 121)⟩,⟨⟨Z548,Z4060,Z548,Z548⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z2196 u41 41) u59 59),Z3451⟩,⟨⟨Z772,Z4163,Z772,Z772⟩,(R u63 Z1569 63),Z2409,Z3665⟩⟩,⟨⟨⟨Z155,Z3921,Z155,Z155⟩,Z983,(R Z1842 u44 44),Z2803⟩,⟨⟨(R u65 Z443 65),Z3997,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1191,Z2017,(R Z3207 u122 122)⟩,⟨⟨(R (R (R Z588 u10 10) u28 28) u44 44),Z4080,(R (R (R Z588 u10 10) u28 28) u44 44),(R (R (R Z588 u10 10) u28 28) u44 44)⟩,(R u85 Z1478 85),Z2325,Z3510⟩,⟨Z789,(R Z1627 u28 28),(R Z2459 u64 64),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,Z815,(R u101 (R u65 Z1692 65) 101),(R u115 Z2627 115)⟩,⟨⟨Z185,Z3945,Z185,Z185⟩,(R u85 Z1062 85),(R u101 Z1894 101),(R Z2883 u64 64)⟩,⟨⟨(R u74 Z510 74),Z4024,(R u74 Z510 74),(R u74 Z510 74)⟩,Z1222,Z2052,Z3322⟩,⟨⟨(R Z669 u69 69),Z4110,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1524,Z2361,Z3575⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,Z883,(R u114 Z1757 114),(R u115 (R u114 Z2677 114) 115)⟩,⟨⟨(R Z298 u69 69),Z3965,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1106 85),(R u101 Z1936 101),(R u121 Z2940 121)⟩,⟨⟨Z531,Z4045,Z531,Z531⟩,Z1282,Z2117,Z3408⟩,⟨⟨(R u74 Z710 74),Z4135,(R u74 Z710 74),(R u74 Z710 74)⟩,Z1546,(R u63 Z2385 63),Z3641⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3905,(R u65 Z125 65),(R u65 Z125 65)⟩,Z944,(R u115 Z1810 115),Z2768⟩,⟨⟨Z401,Z3984,Z401,Z401⟩,(R u85 Z1157 85),(R u101 Z1986 101),(R u121 Z3150 121)⟩,⟨⟨Z555,Z4065,Z555,Z555⟩,Z1385,(R Z2220 u108 108),Z3465⟩,⟨Z776,Z1582,Z2417,Z3680⟩⟩,⟨⟨⟨Z159,Z3925,Z159,Z159⟩,Z999,Z1850,(R u63 Z2826 63)⟩,⟨⟨(R u74 Z489 74),Z4006,(R u74 Z489 74),(R u74 Z489 74)⟩,Z1197,Z2025,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u74 Z592 74),Z4084,(R u74 Z592 74),(R u74 Z592 74)⟩,(R u85 Z1488 85),Z2333,Z3517⟩,⟨Z793,(R (R Z1632 u28 28) u64 64),Z2469,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3832,(R u65 Z31 65),(R u65 Z31 65)⟩,Z819,Z1723,(R u115 (R Z2642 u113 113) 115)⟩,⟨⟨Z190,Z3949,Z190,Z190⟩,(R u85 Z1068 85),(R u101 Z1901 101),Z2889⟩,⟨⟨Z516,Z4030,Z516,Z516⟩,Z1226,Z2056,Z3328⟩,⟨⟨Z687,Z4115,Z687,Z687⟩,Z1530,Z2367,Z3591⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z908 u50 50),Z1770,(R u114 Z2685 114)⟩,⟨⟨Z333,Z3969,Z333,Z333⟩,(R u85 Z1110 85),(R u101 Z1940 101),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z539,Z4050,Z539,Z539⟩,(R u74 Z1320 74),(R u74 Z2161 74),Z3433⟩,⟨⟨Z730,Z4139,Z730,Z730⟩,Z1554,Z2389,Z3652⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3909,(R u65 Z129 65),(R u65 Z129 65)⟩,Z968,Z1819,(R u114 Z2791 114)⟩,⟨⟨Z405,Z3988,Z405,Z405⟩,(R u85 Z1168 85),(R u101 Z1996 101),Z3178⟩,⟨⟨Z559,Z4069,Z559,Z559⟩,(R Z1390 u92 92),(R u37 Z2278 37),Z3495⟩,⟨Z780,Z1591,(R Z2432 u127 127),Z3716⟩⟩,⟨⟨⟨Z172,Z3929,Z172,Z172⟩,(R Z1014 u28 28),Z1867,Z2842⟩,⟨⟨(R u74 Z497 74),Z4010,(R u74 Z497 74),(R u74 Z497 74)⟩,Z1202,Z2031,Z3304⟩,⟨⟨Z618,Z4093,Z618,Z618⟩,Z1500,Z2343,Z3525⟩,⟨Z797,Z1641,Z2485,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,Z823,(R Z1737 u50 50),Z2647⟩,⟨⟨Z284,Z3956,Z284,Z284⟩,(R u21 Z1077 21),(R u37 Z1907 37),Z2907⟩,⟨⟨Z520,Z4035,Z520,Z520⟩,Z1230,Z2060,Z3341⟩,⟨⟨(R Z697 u10 10),(R Z4121 u124 124),(R Z697 u10 10),(R Z697 u10 10)⟩,Z1538,Z2372,Z3615⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3897,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u114 Z924 114),Z1796,Z2700⟩,⟨⟨Z344,Z3975,Z344,Z344⟩,Z1129,(R u37 Z1959 37),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z544,Z4054,Z544,Z544⟩,Z1341,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3439⟩,⟨⟨Z764,(R Z4157 u124 124),Z764,Z764⟩,(R u63 Z1560 63),(R u63 Z2394 63),Z3658⟩⟩,⟨⟨⟨Z149,Z3916,Z149,Z149⟩,(R u115 Z972 115),Z1828,(R u114 Z2796 114)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3993,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,Z1180,(R u101 Z2000 101),Z3193⟩,⟨⟨Z565,Z4075,Z565,Z565⟩,(R u21 Z1449 21),(R u101 Z2313 101),Z3505⟩,⟨Z784,Z1606,Z2444,Z3722⟩⟩,⟨⟨⟨Z176,Z3935,Z176,Z176⟩,(R Z1037 u92 92),(R u37 Z1873 37),Z2862⟩,⟨⟨(R u74 Z501 74),Z4014,(R u74 Z501 74),(R u74 Z501 74)⟩,Z1214,Z2044,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨(R Z644 u5 5),(R Z4098 u124 124),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1507,Z2351,Z3563⟩,⟨Z806,(R Z1654 u92 92),(R u114 Z2580 114),Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,Z811,Z1659,(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩,⟨⟨Z182,Z3942,Z182,Z182⟩,(R u21 Z1044 21),(R u101 Z1890 101),Z2878⟩,⟨⟨(R u74 Z506 74),Z4021,(R u74 Z506 74),(R u74 Z506 74)⟩,Z1219,Z2049,Z3318⟩,⟨⟨Z657,Z4105,Z657,Z657⟩,Z1517,Z2356,Z3570⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R u65 Z862 65) 85),(R u114 Z1754 114),(R (R Z2671 u50 50) u51 51)⟩,⟨⟨Z292,Z3962,Z292,Z292⟩,(R u21 Z1086 21),(R u101 Z1933 101),(R u121 Z2935 121)⟩,⟨⟨Z528,Z4040,Z528,Z528⟩,(R u121 Z1274 121),(R u121 Z2106 121),Z3395⟩,⟨⟨Z706,Z4129,Z706,Z706⟩,Z1543,Z2379,Z3620⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3902,(R u65 Z116 65),(R u65 Z116 65)⟩,Z930,(R u115 Z1801 115),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z378,Z3981,Z378,Z378⟩,(R u21 Z1143 21),(R u37 Z1971 37),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z550,Z4061,Z550,Z550⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z2217 u108 108),Z3452⟩,⟨⟨Z773,(R Z4165 u124 124),Z773,Z773⟩,(R u63 Z1571 63),Z2412,Z3666⟩⟩,⟨⟨⟨Z156,Z3922,Z156,Z156⟩,Z989,(R Z1843 u44 44),Z2806⟩,⟨⟨(R u65 Z447 65),Z3998,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1193,Z2019,(R Z3209 u122 122)⟩,⟨⟨(R (R (R Z589 u10 10) u28 28) u44 44),Z4081,(R (R (R Z589 u10 10) u28 28) u44 44),(R (R (R Z589 u10 10) u28 28) u44 44)⟩,(R u85 Z1481 85),Z2329,Z3512⟩,⟨Z790,(R (R Z1628 u28 28) u64 64),(R (R Z2460 u44 44) u64 64),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,Z816,(R u101 (R u65 Z1698 65) 101),(R u115 Z2630 115)⟩,⟨⟨Z186,Z3946,Z186,Z186⟩,(R u85 Z1064 85),(R u101 Z1895 101),(R Z2884 u64 64)⟩,⟨⟨Z512,Z4025,Z512,Z512⟩,Z1223,Z2053,Z3323⟩,⟨⟨Z671,(R Z4111 u124 124),Z671,Z671⟩,Z1525,Z2362,Z3577⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,Z894,(R u114 Z1758 114),(R u115 Z2679 115)⟩,⟨⟨(R Z326 u5 5),Z3966,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1107 85),(R u101 Z1937 101),(R u121 Z2941 121)⟩,⟨⟨Z532,Z4046,Z532,Z532⟩,Z1288,(R u58 Z2134 58),Z3424⟩,⟨⟨(R u74 Z715 74),Z4136,(R u74 Z715 74),(R u74 Z715 74)⟩,Z1547,Z2386,Z3645⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3906,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z959 u51 51),(R u115 Z1811 115),Z2769⟩,⟨⟨Z402,Z3985,Z402,Z402⟩,(R u85 Z1159 85),(R u101 Z1987 101),(R Z3155 u127 127)⟩,⟨⟨Z556,Z4066,Z556,Z556⟩,Z1387,(R Z2221 u108 108),Z3471⟩,⟨Z777,Z1584,Z2421,Z3689⟩⟩,⟨⟨⟨Z160,Z3926,Z160,Z160⟩,(R Z1010 u28 28),Z1860,(R Z2829 u51 51)⟩,⟨⟨(R u74 Z491 74),Z4007,(R u74 Z491 74),(R u74 Z491 74)⟩,Z1199,Z2028,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u74 Z593 74),Z4085,(R u74 Z593 74),(R u74 Z593 74)⟩,(R u85 Z1490 85),Z2340,Z3521⟩,⟨Z794,Z1634,(R Z2482 u108 108),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,Z820,Z1725,(R u115 (R Z2643 u113 113) 115)⟩,⟨⟨Z261,Z3950,Z261,Z261⟩,(R u85 Z1073 85),(R u101 (R Z1904 u69 69) 101),Z2893⟩,⟨⟨Z517,(R Z4031 u124 124),Z517,Z517⟩,Z1227,Z2057,Z3333⟩,⟨⟨(R Z692 u10 10),Z4118,(R Z692 u10 10),(R Z692 u10 10)⟩,Z1533,Z2368,Z3602⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,Z920,Z1774,(R u114 Z2686 114)⟩,⟨⟨Z334,Z3970,Z334,Z334⟩,(R u85 Z1111 85),(R u101 Z1941 101),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z541,Z4051,Z541,Z541⟩,(R u74 Z1322 74),(R (R Z2164 u108 108) u122 122),Z3434⟩,⟨⟨Z747,Z4154,Z747,Z747⟩,(R u63 Z1557 63),(R u63 Z2390 63),Z3653⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3913,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u115 Z969 115),Z1822,(R u114 Z2792 114)⟩,⟨⟨Z406,Z3990,Z406,Z406⟩,(R u85 Z1169 85),(R u101 Z1997 101),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z560,Z4070,Z560,Z560⟩,(R Z1391 u92 92),(R u37 Z2285 37),Z3498⟩,⟨Z781,Z1596,(R Z2434 u127 127),Z3718⟩⟩,⟨⟨⟨Z173,Z3930,Z173,Z173⟩,(R Z1015 u28 28),(R Z1868 u108 108),(R u115 Z2851 115)⟩,⟨⟨(R u74 Z498 74),(R Z4011 u124 124),(R u74 Z498 74),(R u74 Z498 74)⟩,Z1203,Z2034,Z3305⟩,⟨⟨Z621,Z4095,Z621,Z621⟩,Z1501,Z2344,Z3545⟩,⟨Z798,Z1642,(R Z2486 u108 108),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3862,(R u1 Z42 1),(R u1 Z42 1)⟩,Z825,Z1749,Z2664⟩,⟨⟨Z286,Z3957,Z286,Z286⟩,(R u21 Z1078 21),(R u37 Z1909 37),Z2908⟩,⟨⟨Z521,Z4036,Z521,Z521⟩,Z1231,(R u121 Z2093 121),Z3351⟩,⟨⟨(R u74 Z698 74),Z4122,(R u74 Z698 74),(R u74 Z698 74)⟩,Z1539,Z2373,Z3616⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3898,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u114 Z925 114),(R u115 Z1797 115),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z346,Z3976,Z346,Z346⟩,(R u21 Z1130 21),(R u37 Z1960 37),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z545,Z4055,Z545,Z545⟩,Z1358,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3445⟩,⟨⟨Z766,Z4158,Z766,Z766⟩,(R u63 Z1562 63),(R u63 Z2398 63),Z3660⟩⟩,⟨⟨⟨Z150,Z3918,Z150,Z150⟩,(R u115 Z980 115),Z1837,(R u114 Z2797 114)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3994,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,Z1182,Z2009,Z3199⟩,⟨⟨Z570,(R Z4076 u124 124),Z570,Z570⟩,(R u21 Z1455 21),(R u101 Z2316 101),Z3506⟩,⟨Z786,Z1609,(R (R Z2456 u44 44) u64 64),Z3724⟩⟩,⟨⟨⟨Z177,Z3936,Z177,Z177⟩,Z1038,(R u37 Z1875 37),Z2865⟩,⟨⟨(R u74 Z502 74),Z4017,(R u74 Z502 74),(R u74 Z502 74)⟩,Z1215,Z2045,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨Z645,Z4099,Z645,Z645⟩,Z1511,Z2352,Z3564⟩,⟨Z807,(R Z1655 u92 92),(R u114 Z2586 114),Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R u65 Z21 65),(R u65 Z21 65)⟩,Z812,(R u37 (R u1 Z1666 1) 37),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z183,Z3943,Z183,Z183⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1891 101),(R Z2880 u64 64)⟩,⟨⟨(R u74 Z507 74),Z4022,(R u74 Z507 74),(R u74 Z507 74)⟩,Z1220,Z2050,Z3319⟩,⟨⟨Z660,Z4108,Z660,Z660⟩,Z1518,Z2358,Z3572⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 (R u65 Z868 65) 85),(R u114 Z1755 114),(R u115 (R u114 Z2674 114) 115)⟩,⟨⟨Z293,Z3963,Z293,Z293⟩,(R u85 Z1103 85),(R u101 Z1934 101),(R u121 Z2937 121)⟩,⟨⟨Z529,Z4041,Z529,Z529⟩,(R u121 Z1277 121),(R u121 Z2109 121),Z3399⟩,⟨⟨(R u74 Z708 74),(R Z4130 u124 124),(R u74 Z708 74),(R u74 Z708 74)⟩,Z1544,Z2382,Z3632⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3903,(R u65 Z117 65),(R u65 Z117 65)⟩,Z936,(R u115 Z1808 115),Z2753⟩,⟨⟨Z379,Z3982,Z379,Z379⟩,(R u21 Z1144 21),Z1983,(R u121 Z3137 121)⟩,⟨⟨Z551,(R Z4062 u124 124),Z551,Z551⟩,(R (R Z1366 u28 28) u59 59),(R Z2218 u108 108),Z3454⟩,⟨Z774,(R u63 Z1572 63),Z2413,Z3668⟩⟩,⟨⟨⟨Z157,Z3923,Z157,Z157⟩,Z990,(R Z1844 u44 44),(R u63 Z2814 63)⟩,⟨⟨(R u65 Z450 65),Z3999,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1195,Z2022,(R Z3210 u122 122)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4082,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u85 Z1482 85),Z2330,Z3514⟩,⟨Z791,(R (R Z1629 u28 28) u64 64),(R (R Z2461 u44 44) u64 64),Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,Z817,(R u101 (R u65 Z1703 65) 101),(R u115 Z2639 115)⟩,⟨⟨Z187,Z3947,Z187,Z187⟩,(R u85 Z1065 85),(R u101 Z1896 101),(R Z2885 u64 64)⟩,⟨⟨Z513,Z4028,Z513,Z513⟩,Z1224,Z2054,Z3325⟩,⟨⟨Z674,Z4112,Z674,Z674⟩,Z1527,Z2365,Z3578⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3882,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z897,Z1760,(R u115 Z2680 115)⟩,⟨⟨Z331,Z3967,Z331,Z331⟩,(R u85 Z1108 85),(R u101 Z1938 101),(R u121 Z2944 121)⟩,⟨⟨Z533,(R Z4047 u124 124),Z533,Z533⟩,(R (R (R Z1309 u10 10) u25 25) u28 28),(R (R (R Z2139 u10 10) u41 41) u44 44),Z3427⟩,⟨⟨Z721,Z4137,Z721,Z721⟩,Z1550,Z2387,Z3649⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3907,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z962 u51 51),Z1813,(R Z2778 u50 50)⟩,⟨⟨Z403,Z3986,Z403,Z403⟩,(R u85 Z1166 85),(R u101 Z1988 101),Z3158⟩,⟨⟨Z557,Z4067,Z557,Z557⟩,(R Z1388 u92 92),Z2222,Z3488⟩,⟨Z778,Z1585,Z2426,Z3708⟩⟩,⟨⟨⟨Z161,Z3927,Z161,Z161⟩,(R Z1011 u28 28),(R Z1865 u108 108),(R u115 Z2838 115)⟩,⟨⟨(R u74 Z492 74),Z4008,(R u74 Z492 74),(R u74 Z492 74)⟩,Z1200,Z2029,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z596,Z4086,Z596,Z596⟩,(R u85 Z1493 85),Z2341,Z3522⟩,⟨Z795,Z1635,(R Z2483 u108 108),Z3759⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3858,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z821,Z1727,(R u115 (R Z2644 u113 113) 115)⟩,⟨⟨Z262,Z3951,Z262,Z262⟩,(R u85 (R Z1075 u69 69) 85),Z1905,Z2903⟩,⟨⟨Z518,Z4032,Z518,Z518⟩,Z1228,Z2058,Z3337⟩,⟨⟨(R Z693 u10 10),Z4119,(R Z693 u10 10),(R Z693 u10 10)⟩,Z1536,Z2369,Z3613⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3895,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u114 Z922 114),(R Z1788 u51 51),(R u114 Z2689 114)⟩,⟨⟨Z335,Z3971,Z335,Z335⟩,(R u85 Z1112 85),Z1957,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z542,Z4052,Z542,Z542⟩,(R u74 Z1331 74),Z2170,Z3436⟩,⟨⟨Z751,Z4155,Z751,Z751⟩,Z1558,Z2391,Z3654⟩⟩,⟨⟨⟨Z139,Z3914,Z139,Z139⟩,Z970,Z1824,Z2793⟩,⟨⟨(R u1 Z417 1),Z3991,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1170 85),(R u101 Z1998 101),Z3186⟩,⟨⟨Z562,Z4073,Z562,Z562⟩,(R Z1392 u92 92),(R (R Z2299 u41 41) u61 61),Z3500⟩,⟨Z782,(R Z1601 u127 127),Z2435,Z3719⟩⟩,⟨⟨⟨Z174,Z3931,Z174,Z174⟩,Z1022,(R Z1869 u108 108),(R Z2856 u127 127)⟩,⟨⟨(R u74 Z499 74),(R Z4012 u124 124),(R u74 Z499 74),(R u74 Z499 74)⟩,Z1205,Z2042,Z3306⟩,⟨⟨Z622,Z4096,Z622,Z622⟩,Z1503,Z2345,Z3546⟩,⟨Z799,Z1646,(R Z2487 u108 108),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3863,(R u1 Z45 1),(R u1 Z45 1)⟩,Z830,(R u114 Z1750 114),Z2665⟩,⟨⟨Z287,(R Z3958 u124 124),Z287,Z287⟩,(R u21 Z1080 21),(R u37 Z1910 37),Z2909⟩,⟨⟨Z522,Z4037,Z522,Z522⟩,(R u121 Z1265 121),(R u121 Z2096 121),Z3378⟩,⟨⟨Z700,Z4124,Z700,Z700⟩,Z1540,Z2374,Z3617⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3899,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u114 Z927 114),Z1798,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z349 u69 69),Z3977,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1131 21),(R u37 Z1961 37),(R u121 (R u115 Z3039 115) 121)⟩,⟨⟨Z546,Z4056,Z546,Z546⟩,(R (R Z1362 u25 25) u28 28),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3446⟩,⟨⟨Z768,Z4159,Z768,Z768⟩,(R u63 Z1563 63),(R u63 Z2399 63),Z3661⟩⟩,⟨⟨⟨Z151,Z3919,Z151,Z151⟩,(R u115 Z981 115),(R Z1839 u44 44),(R u114 Z2798 114)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3995,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,Z1187,Z2011,(R Z3205 u122 122)⟩,⟨⟨(R (R Z586 u10 10) u28 28),Z4077,(R (R Z586 u10 10) u28 28),(R (R Z586 u10 10) u28 28)⟩,(R (R Z1470 u25 25) u61 61),(R u101 Z2317 101),Z3508⟩,⟨Z787,Z1614,(R Z2457 u44 44),Z3735⟩⟩,⟨⟨⟨Z179,(R Z3937 u124 124),Z179,Z179⟩,(R Z1039 u92 92),(R u37 Z1879 37),Z2866⟩,⟨⟨(R u74 Z503 74),Z4018,(R u74 Z503 74),(R u74 Z503 74)⟩,Z1216,Z2046,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z647,Z4100,Z647,Z647⟩,Z1512,Z2353,Z3566⟩,⟨Z808,Z1656,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R u65 Z22 65),(R u65 Z22 65)⟩,Z813,(R u37 (R u1 Z1672 1) 37),(R u115 Z2626 115)⟩,⟨⟨Z184,Z3944,Z184,Z184⟩,(R u85 Z1060 85),(R u101 Z1892 101),(R Z2881 u64 64)⟩,⟨⟨(R u74 Z509 74),Z4023,(R u74 Z509 74),(R u74 Z509 74)⟩,Z1221,Z2051,Z3321⟩,⟨⟨(R Z665 u69 69),Z4109,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1519,Z2359,Z3574⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3875,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u85 (R u65 Z873 65) 85),Z1756,(R u115 (R u114 Z2676 114) 115)⟩,⟨⟨(R Z294 u69 69),Z3964,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1105 85),(R u101 Z1935 101),(R u121 Z2938 121)⟩,⟨⟨Z530,Z4044,Z530,Z530⟩,(R u121 Z1280 121),Z2112,Z3403⟩,⟨⟨(R u74 Z709 74),Z4131,(R u74 Z709 74),(R u74 Z709 74)⟩,Z1545,Z2383,Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3904,(R u65 Z118 65),(R u65 Z118 65)⟩,Z941,Z1809,Z2767⟩,⟨⟨Z400,Z3983,Z400,Z400⟩,(R u85 Z1156 85),(R u101 Z1985 101),(R u121 Z3138 121)⟩,⟨⟨Z554,Z4063,Z554,Z554⟩,Z1384,(R Z2219 u108 108),Z3458⟩,⟨Z775,Z1580,Z2415,Z3670⟩⟩,⟨⟨⟨Z158,Z3924,Z158,Z158⟩,Z996,Z1845,(R u63 Z2815 63)⟩,⟨⟨(R u74 Z488 74),Z4000,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1196,Z2023,(R u63 Z3231 63)⟩,⟨⟨(R (R (R Z591 u10 10) u28 28) u44 44),Z4083,(R (R (R Z591 u10 10) u28 28) u44 44),(R (R (R Z591 u10 10) u28 28) u44 44)⟩,(R u85 Z1487 85),Z2332,Z3515⟩,⟨Z792,(R (R Z1631 u28 28) u64 64),Z2465,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3831,(R u65 Z27 65),(R u65 Z27 65)⟩,Z818,Z1712,(R u115 (R Z2641 u113 113) 115)⟩,⟨⟨Z188,Z3948,Z188,Z188⟩,(R u85 Z1066 85),(R u101 Z1898 101),Z2887⟩,⟨⟨Z515,Z4029,Z515,Z515⟩,Z1225,Z2055,Z3327⟩,⟨⟨Z675,Z4114,Z675,Z675⟩,Z1529,Z2366,Z3579⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3883,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R Z906 u50 50),Z1765,(R u115 Z2683 115)⟩,⟨⟨Z332,Z3968,Z332,Z332⟩,(R u85 Z1109 85),(R u101 Z1939 101),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z538,Z4048,Z538,Z538⟩,Z1319,(R u74 Z2152 74),Z3432⟩,⟨⟨Z724,(R Z4138 u124 124),Z724,Z724⟩,Z1553,(R u63 Z2388 63),Z3651⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3908,(R u65 Z128 65),(R u65 Z128 65)⟩,Z967,Z1818,(R u114 Z2790 114)⟩,⟨⟨Z404,Z3987,Z404,Z404⟩,(R u85 Z1167 85),(R u101 Z1995 101),(R u58 Z3176 58)⟩,⟨⟨Z558,Z4068,Z558,Z558⟩,(R Z1389 u92 92),Z2276,Z3491⟩,⟨Z779,Z1587,(R Z2429 u127 127),Z3710⟩⟩,⟨⟨⟨Z164,Z3928,Z164,Z164⟩,(R Z1013 u28 28),(R Z1866 u108 108),(R u115 Z2839 115)⟩,⟨⟨(R u74 Z495 74),Z4009,(R u74 Z495 74),(R u74 Z495 74)⟩,Z1201,Z2030,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4092,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1496,Z2342,Z3524⟩,⟨Z796,Z1636,(R Z2484 u108 108),Z3760⟩⟩⟩,⟨⟨⟨⟨Z35,Z3860,Z35,Z35⟩,Z822,(R Z1735 u50 50),(R u115 (R Z2646 u113 113) 115)⟩,⟨⟨(R Z270 u5 5),Z3952,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1076,(R u37 Z1906 37),Z2906⟩,⟨⟨Z519,Z4034,Z519,Z519⟩,Z1229,Z2059,Z3339⟩,⟨⟨(R Z694 u10 10),Z4120,(R Z694 u10 10),(R Z694 u10 10)⟩,Z1537,Z2371,Z3614⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3896,(R u1 Z91 1),(R u1 Z91 1)⟩,Z923,(R Z1791 u51 51),Z2692⟩,⟨⟨Z343,Z3972,Z343,Z343⟩,Z1128,Z1958,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z543,Z4053,Z543,Z543⟩,(R (R Z1336 u92 92) u122 122),Z2188,Z3437⟩,⟨⟨Z757,(R Z4156 u124 124),Z757,Z757⟩,Z1559,(R u63 Z2392 63),Z3656⟩⟩,⟨⟨⟨Z141,(R Z3915 u124 124),Z141,Z141⟩,(R u115 Z971 115),Z1825,Z2794⟩,⟨⟨(R (R (R Z429 u10 10) u25 25) u41 41),Z3992,(R (R (R Z429 u10 10) u25 25) u41 41),(R (R (R Z429 u10 10) u25 25) u41 41)⟩,(R u85 Z1171 85),(R u101 Z1999 101),Z3192⟩,⟨⟨Z564,Z4074,Z564,Z564⟩,Z1393,(R u101 Z2304 101),Z3501⟩,⟨Z783,(R Z1603 u127 127),Z2437,Z3721⟩⟩,⟨⟨⟨Z175,Z3934,Z175,Z175⟩,(R Z1036 u92 92),(R Z1870 u108 108),Z2859⟩,⟨⟨(R u74 Z500 74),Z4013,(R u74 Z500 74),(R u74 Z500 74)⟩,Z1213,Z2043,Z3310⟩,⟨⟨(R Z642 u5 5),(R Z4097 u124 124),(R Z642 u5 5),(R Z642 u5 5)⟩,Z1506,Z2348,Z3547⟩,⟨Z805,(R Z1653 u92 92),(R u114 Z2579 114),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3864,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 (R u1 Z836 1) 21),(R u114 Z1752 114),Z2666⟩,⟨⟨Z288,Z3959,Z288,Z288⟩,(R u21 Z1081 21),(R u37 Z1913 37),Z2910⟩,⟨⟨Z524,Z4038,Z524,Z524⟩,(R u121 Z1268 121),(R u121 Z2100 121),Z3384⟩,⟨⟨(R u74 Z702 74),Z4127,(R u74 Z702 74),(R u74 Z702 74)⟩,Z1541,Z2375,Z3618⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3900,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u114 Z928 114),(R u115 Z1799 115),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z352 u69 69),(R Z3978 u124 124),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1133 21),(R u37 Z1969 37),(R u121 (R u115 Z3040 115) 121)⟩,⟨⟨Z547,Z4059,Z547,Z547⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z2195 u44 44) u59 59),Z3447⟩,⟨⟨Z771,(R Z4162 u124 124),Z771,Z771⟩,(R u63 Z1566 63),(R u63 Z2401 63),Z3663⟩⟩,⟨⟨⟨Z152,Z3920,Z152,Z152⟩,(R u115 Z982 115),(R Z1840 u44 44),Z2799⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3996,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,Z1189,Z2016,(R Z3206 u122 122)⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4079,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,(R u85 Z1475 85),(R u101 Z2320 101),Z3509⟩,⟨Z788,Z1620,(R (R Z2458 u44 44) u64 64),Z3737⟩⟩,⟨⟨⟨Z180,Z3938,Z180,Z180⟩,(R Z1040 u92 92),(R u37 (R Z1888 u5 5) 37),Z2869⟩,⟨⟨(R u74 Z504 74),Z4019,(R u74 Z504 74),(R u74 Z504 74)⟩,Z1217,Z2047,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z648,Z4103,Z648,Z648⟩,Z1514,Z2354,Z3568⟩,⟨Z809,(R Z1657 u92 92),(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3820⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
