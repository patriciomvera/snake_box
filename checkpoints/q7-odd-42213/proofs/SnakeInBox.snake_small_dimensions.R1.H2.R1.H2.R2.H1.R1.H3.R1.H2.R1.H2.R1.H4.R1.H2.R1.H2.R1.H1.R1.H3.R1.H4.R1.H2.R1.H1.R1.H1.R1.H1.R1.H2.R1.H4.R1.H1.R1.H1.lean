import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2695528 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 62125695672361) (lf 6510338135) (lf 3490135)) (node (lf 14161240211) (lf 16711688361) (lf 66528037642281) (lf 138548935098396)) (node (lf 846764701413228692) (lf 11806208975238779502624) (lf 2023635) (lf 123159530176596)) (node (lf 10847144912193109417990) (lf 132505178595473) (lf 3252619) (lf 10847144912193109417990))) (node (node (lf 2617319431) (lf 132503030833321) (lf 1585320401457348688) (lf 3244399)) (node (lf 117108525670533) (lf 68723839311931) (lf 62129722662989) (lf 1376296)) (node (lf 8191210140627843104910) (lf 125358017388676) (lf 827477) (lf 138553498501216)) (node (lf 10920940892388331929636) (lf 119311307415701) (lf 3227943) (lf 10920940892388331929636))) (node (node (lf 2751602697) (lf 33538661720085) (lf 128108474179749) (lf 3219847)) (node (lf 118208171532435) (lf 103915996946589) (lf 7584211023) (lf 126455917625396)) (node (lf 6509830161) (lf 14631420108) (lf 16980599003) (lf 6509830161)) (node (lf 4094009381) (lf 122609976533143) (lf 3391797) (lf 4094009381))) (node (node (lf 113811198828687) (lf 1396149973036613654) (lf 131407143297191) (lf 125353990062096)) (node (lf 102815008792731) (lf 4228341815) (lf 13577312605488510795824) (lf 117660629778496)) (node (lf 55528357437477) (lf 14027448463) (lf 210014103650366) (lf 55528357437477)) (node (lf 7449468967) (lf 14967070875) (lf 3522881) (lf 7449468967)))) (node (node (node (lf 9798992004) (lf 62126769446953) (lf 6376087639) (lf 3375457)) (node (lf 3556941843) (lf 136352328237224) (lf 136905372803303) (lf 1294366)) (node (lf 1302559) (lf 1441187618913386528) (lf 2056371) (lf 136353669906516)) (node (lf 127004935774343) (lf 132506252353681) (lf 3449251) (lf 127004935774343))) (node (node (lf 11208302727) (lf 8855301943827497320616) (lf 123710025113761) (lf 3441009)) (node (lf 1237015) (lf 35738221912093) (lf 132507057823917) (lf 125355600674856)) (node (lf 2214846493) (lf 1468229558850871302) (lf 16712130775) (lf 138553766936676)) (node (lf 11342766245) (lf 117112082825364) (lf 3424553) (lf 11342766245))) (node (node (lf 92368171745412) (lf 103915996995749) (lf 1044961022799544484) (lf 3408255)) (node (lf 118209782210711) (lf 7084401006900703232156) (lf 132507192058063) (lf 105565330604086)) (node (lf 123705863954589) (lf 15906513101) (lf 2072701) (lf 123705863954589)) (node (lf 12685025453) (lf 9076770979996205891734) (lf 3359031) (lf 12685025453))) (node (node (lf 44533509398537) (lf 12819292311) (lf 9076843046387410583718) (lf 138548129792016)) (node (lf 120409073868947) (lf 106115691405495) (lf 132507192107217) (lf 131954281152576)) (node (lf 125905692598437) (lf 16040845519) (lf 141304224751809) (lf 125905692598437)) (node (lf 16040468655) (lf 53332555817045) (lf 3342663) (lf 16040468655)))) (node (node (node (lf 11074084997) (lf 106114751783081) (lf 123710025162959) (lf 3514795)) (node (lf 5704491029) (lf 16845873339) (lf 132506789388457) (lf 125354929586206)) (node (lf 122606352326807) (lf 106115557105825) (lf 1126035161941164210) (lf 126458199326806)) (node (lf 127005875298439) (lf 14698586323) (lf 3178761) (lf 127005875298439))) (node (node (lf 13355835527) (lf 12282405043) (lf 1153045214564909216) (lf 3252619)) (node (lf 5838725143) (lf 95509714816837451367415836) (lf 139104127590605) (lf 138549740404776)) (node (lf 6509830175) (lf 127008023044231) (lf 16577650871) (lf 138554572243056)) (node (lf 385069) (lf 188022797295638) (lf 3162411) (lf 385069))) (node (node (lf 112711552966797) (lf 103915996881045) (lf 61029942616103) (lf 85771570872336)) (node (lf 1543675913) (lf 35738356244511) (lf 131957436039342) (lf 123157516910646)) (node (lf 106113677893777) (lf 1695823) (lf 140754468946156) (lf 106113677893777)) (node (lf 15906218149) (lf 136903762043093) (lf 3522871) (lf 15906218149))) (node (node (lf 7674638256168252850316) (lf 12953510069) (lf 62129454243941) (lf 105563585773596)) (node (lf 981886983952621714) (lf 106115691307167) (lf 132507057856689) (lf 1753174)) (node (lf 125906229502117) (lf 1712209) (lf 141303956250849) (lf 125906229502117)) (node (lf 12819226767) (lf 53332555767837) (lf 3260747) (lf 12819226767)))) (node (node (node (lf 11074183301) (lf 132504104607919) (lf 122609976598687) (lf 3457383)) (node (lf 99516339626131) (lf 9224227824150620029082) (lf 1117020816129425576) (lf 138549069316126)) (node (lf 122606218076303) (lf 125908377247941) (lf 991285) (lf 125359358771296)) (node (lf 26940786663433) (lf 981902380739747986) (lf 3473689) (lf 26940786663433))) (node (node (lf 1122313) (lf 12282388627) (lf 15504023779) (lf 3473785)) (node (lf 47832446984211) (lf 139100906021021) (lf 1080994217999302828) (lf 116560312827956)) (node (lf 6509830173) (lf 181425459019852) (lf 17249018089) (lf 6509830173)) (node (lf 1532079) (lf 119311441748167) (lf 3326251) (lf 1532079))) (node (node (lf 113809185431687) (lf 1396149973036613654) (lf 1612345848116068390) (lf 105562780467216)) (node (lf 153933104447496) (lf 4362592311) (lf 62129856913489) (lf 136351656640566)) (node (lf 864779649745649808) (lf 7449731143) (lf 140754468831420) (lf 864779649745649808)) (node (lf 8707709976289488437388) (lf 136354006221012) (lf 3408193) (lf 8707709976289488437388))) (node (node (lf 10403094675) (lf 16711606441) (lf 66527500754985) (lf 123155772080156)) (node (lf 86322065875085) (lf 864796144299262110) (lf 9445818464106941382832) (lf 1966192)) (node (lf 1368103) (lf 12396644407632502292496) (lf 1157561459784024256) (lf 1368103)) (node (lf 1450033) (lf 1826911) (lf 3211601) (lf 1450033))))) (node (node (node (node (lf 1106053) (lf 35737416605713) (lf 53332690001951) (lf 3539287)) (node (lf 7748434236364146507923) (lf 105565331554472) (lf 132506789404901) (lf 92369580261406)) (node (lf 846764701413228684) (lf 1441187619047702576) (lf 2023603) (lf 125358553464916)) (node (lf 96218610196615) (lf 132506252353741) (lf 3293443) (lf 96218610196615))) (node (node (lf 4764803079) (lf 106114751766673) (lf 1585320401457348640) (lf 3285391)) (node (lf 117110136348821) (lf 33539064504349) (lf 13429788191944442740780) (lf 116559507521576)) (node (lf 8191210140627843072142) (lf 1630279) (lf 827445) (lf 126459138850916)) (node (lf 10920940888539839889416) (lf 118761551708356) (lf 3309863) (lf 10920940888539839889416))) (node (node (lf 9740061023700435124228) (lf 1387141674136010772) (lf 130307497435301) (lf 3416479)) (node (lf 118209782145171) (lf 139100905971885) (lf 7584210991) (lf 131953475846196)) (node (lf 6510092321) (lf 6241787981) (lf 16980598971) (lf 6510092321)) (node (lf 7315234853) (lf 9076798002144061571270) (lf 3473717) (lf 7315234853))) (node (node (lf 927837190414786694) (lf 12282388647) (lf 9076870068535266394310) (lf 126453501706256)) (node (lf 120407194837147) (lf 4228341791) (lf 13577312605488242360368) (lf 123158187999296)) (node (lf 29139809902597) (lf 14966972615) (lf 210014103650366) (lf 29139809902597)) (node (lf 7449600047) (lf 14698569883) (lf 3547567) (lf 7449600047)))) (node (node (node (lf 1089541) (lf 62125695639569) (lf 6376054815) (lf 3440993)) (node (lf 5704425491) (lf 136352328220840) (lf 132506789404841) (lf 116558836432926)) (node (lf 88521357615255) (lf 106115691421857) (lf 1859795) (lf 138552693194836)) (node (lf 100617059360903) (lf 1080987069898670284) (lf 3514795) (lf 100617059360903))) (node (node (lf 13355786375) (lf 8855234388183685070992) (lf 123709622460577) (lf 3457393)) (node (lf 3691175955) (lf 68723839311917) (lf 139104396091597) (lf 126455112319016)) (node (lf 53328528793629) (lf 127008023109831) (lf 16712130743) (lf 131956831289446)) (node (lf 11879653543) (lf 118761551593620) (lf 3457321) (lf 11879653543))) (node (node (lf 86321394720901) (lf 12685058213) (lf 1062975421309026468) (lf 3441023)) (node (lf 118209782145159) (lf 9298023808194401632412) (lf 132507192058031) (lf 1490998)) (node (lf 106113677910161) (lf 15906480325) (lf 141304224768237) (lf 106113677910161)) (node (lf 15906250925) (lf 9076798002144061472918) (lf 3424567) (lf 15906250925))) (node (node (lf 6493974569610265067656) (lf 16577454263) (lf 9076870068535266164902) (lf 86871887822876)) (node (lf 837756402579759250) (lf 106115691405471) (lf 141303419363537) (lf 136352327729216)) (node (lf 125906229469349) (lf 14966972559) (lf 141304224686305) (lf 125906229469349)) (node (lf 12819226791) (lf 53332555816989) (lf 3162443) (lf 12819226791)))) (node (node (node (lf 13221568645) (lf 97318524493969) (lf 123710025162911) (lf 3539297)) (node (lf 3556941829) (lf 16845889723) (lf 136904835899561) (lf 126454441230366)) (node (lf 122606352326799) (lf 17248559265) (lf 1024121) (lf 131955757547606)) (node (lf 819750800968704134) (lf 14295916691) (lf 3375385) (lf 819750800968704134))) (node (node (lf 11208417415) (lf 12550840499) (lf 1153045214564843680) (lf 3375481)) (node (lf 3691175943) (lf 139101174472891) (lf 139104127590573) (lf 100067638165556)) (node (lf 53328528793617) (lf 117661570228358) (lf 2039929) (lf 138555109113976)) (node (lf 163831125229612) (lf 188022327394326) (lf 3244331) (lf 163831125229612))) (node (node (lf 918828892453707908) (lf 846776247694688404) (lf 61029808136231) (lf 86871082516496)) (node (lf 2214780937) (lf 4362592315) (lf 131407076245678) (lf 125356540198966)) (node (lf 123705863938193) (lf 5436465223) (lf 1153060609606910140) (lf 123705863938193)) (node (lf 12684992653) (lf 136904298930391) (lf 3277117) (lf 12684992653))) (node (node (lf 7674638256168252850312) (lf 12282405033) (lf 66527500755045) (lf 1277980)) (node (lf 1286173) (lf 105015911309471) (lf 9445818464107210014928) (lf 1835104)) (node (lf 125906229436549) (lf 62128917192783) (lf 141303956250817) (lf 125906229436549)) (node (lf 16040583343) (lf 53332555702301) (lf 3293515) (lf 16040583343)))) (node (node (node (lf 13221666949) (lf 132503030849681) (lf 1008928926708973774) (lf 3539303)) (node (lf 117108525670547) (lf 1548349) (lf 1117024664621465768) (lf 98967321215016)) (node (lf 7010483411371519295630) (lf 125907840311429) (lf 1024101) (lf 126458870415456)) (node (lf 57727649128487) (lf 1744981) (lf 3490073) (lf 57727649128487))) (node (node (lf 2751537159) (lf 12550824083) (lf 1876069) (lf 3506553)) (node (lf 47832447049751) (lf 139101174472885) (lf 1135039063399170220) (lf 117659824472116)) (node (lf 53328528777233) (lf 1695949) (lf 17249018073) (lf 53328528777233)) (node (lf 12483674284) (lf 122610110881991) (lf 3178801) (lf 12483674284))) (node (node (lf 96217938927759) (lf 170428463505446) (lf 131407277777095) (lf 1179664)) (node (lf 153933775552520) (lf 35738356146207) (lf 62129856716849) (lf 138550679928886)) (node (lf 1008911880453062800) (lf 14027448519) (lf 25636487262) (lf 1008911880453062800)) (node (lf 3288719399) (lf 136354476007638) (lf 3440961) (lf 3288719399))) (node (node (lf 12013707411) (lf 12953493673) (lf 66528037642341) (lf 125354795368476)) (node (lf 103914386186381) (lf 860289795624386718) (lf 9445818463007429755056) (lf 2031736)) (node (lf 30239724216359) (lf 12396716465226540220432) (lf 3162371) (lf 30239724216359)) (node (lf 35737416622121) (lf 53332690034775) (lf 3391829) (lf 35737416622121))))) (node (node (node (node (lf 1204357) (lf 62126769446957) (lf 6510338127) (lf 3277149)) (node (lf 1220629) (lf 136352328237236) (lf 136904835916005) (lf 100066161770526)) (node (lf 846763051944411276) (lf 1441187619047702560) (lf 2056419) (lf 126458065109076)) (node (lf 127005338443943) (lf 123709085556881) (lf 3326211) (lf 127005338443943))) (node (node (lf 4764917767) (lf 132504104607917) (lf 1585320401457250336) (lf 3342703)) (node (lf 117110136283269) (lf 35738221977645) (lf 139104396091621) (lf 117659019165736)) (node (lf 8191210140077751713934) (lf 56630687948871) (lf 696373) (lf 131956697071716)) (node (lf 10920940892388331929608) (lf 118761551708308) (lf 3375401) (lf 10920940892388331929608))) (node (node (lf 92918464454791) (lf 12148170917) (lf 1062977070778040516) (lf 3359103)) (node (lf 100615985488007) (lf 139100905971869) (lf 7449927759) (lf 136351522422836)) (node (lf 88521357631633) (lf 7315529805) (lf 16846119099) (lf 88521357631633)) (node (lf 7315365933) (lf 8191327264458147414166) (lf 3506485) (lf 7315365933))) (node (node (lf 927837191354310790) (lf 12282388631) (lf 9076870068535266394278) (lf 131951059927056)) (node (lf 102815008776339) (lf 4228309039) (lf 13577312604388730732592) (lf 125357211287616)) (node (lf 55528894308389) (lf 16040714439) (lf 141304224751857) (lf 55528894308389)) (node (lf 11879702695) (lf 16846119067) (lf 3227975) (lf 11879702695)))) (node (node (node (lf 1409359877) (lf 62126769446929) (lf 123710025195735) (lf 3473761)) (node (lf 1946329093) (lf 4228358203) (lf 136904835915945) (lf 117658348077086)) (node (lf 105014166282395) (lf 12953575601) (lf 1859763) (lf 123159664394326)) (node (lf 127005875364007) (lf 1080978823360118928) (lf 3547567) (lf 127005875364007))) (node (node (lf 10134610055) (lf 8855301943827497287824) (lf 1153045214564909264) (lf 3482023)) (node (lf 5838659603) (lf 68723839311901) (lf 139104396091565) (lf 131952670539816)) (node (lf 2214846481) (lf 118211393151111) (lf 16577781975) (lf 136354877866086)) (node (lf 11342766217) (lf 1761367) (lf 3506473) (lf 11342766217))) (node (node (lf 95118293082253) (lf 12685058197) (lf 1062977070777794724) (lf 3506559)) (node (lf 819742003734659206) (lf 1564735) (lf 132507191861423) (lf 116560447045686)) (node (lf 123705863954577) (lf 13758931085) (lf 141304224768189) (lf 123705863954577)) (node (lf 12684992677) (lf 9076798001593970114710) (lf 3473719) (lf 12684992677))) (node (node (lf 7674566190327676371080) (lf 12282290327) (lf 9076870067985174806694) (lf 92369446043676)) (node (lf 981886983952629915) (lf 106115691372719) (lf 141303419363505) (lf 138551351017536)) (node (lf 125905424130181) (lf 16040714383) (lf 141304224686273) (lf 125905424130181)) (node (lf 11745419407) (lf 53332555767885) (lf 3195211) (lf 11745419407)))) (node (node (node (lf 11074117765) (lf 132503030849705) (lf 123710025097375) (lf 3359079)) (node (lf 5704425477) (lf 12550824091) (lf 136905372803241) (lf 131951999451166)) (node (lf 122606218076311) (lf 9445602264933595480224) (lf 991333) (lf 136353804124246)) (node (lf 1035923583082487942) (lf 14698602707) (lf 3408153) (lf 1035923583082487942))) (node (node (lf 13355901063) (lf 12148170899) (lf 9445746397715736690848) (lf 3424633)) (node (lf 5838659591) (lf 103916399665309) (lf 130307497500845) (lf 105565196386356)) (node (lf 53330676293663) (lf 126457663250566) (lf 25233924200) (lf 53330676293663)) (node (lf 1433773) (lf 1540282755446259734) (lf 3260715) (lf 1433773))) (node (node (lf 87420906365063) (lf 1499191) (lf 1612349146718330950) (lf 92368640737296)) (node (lf 2214764553) (lf 35738356211759) (lf 1974385) (lf 126456051843126)) (node (lf 123708011454621) (lf 6376005711) (lf 140754468946108) (lf 123708011454621)) (node (lf 15906349229) (lf 136904298930389) (lf 3350935) (lf 15906349229))) (node (node (lf 7674638256168252833928) (lf 16711606453) (lf 66528037642343) (lf 116558702215196)) (node (lf 88521223397525) (lf 105015642808479) (lf 9445818464107210014896) (lf 1867876)) (node (lf 810742502202318980) (lf 62128917192781) (lf 1157563659344281792) (lf 810742502202318980)) (node (lf 16040452239) (lf 68725987057693) (lf 3342667) (lf 16040452239)))) (node (node (node (lf 13221798021) (lf 106114751766697) (lf 1008928926708908190) (lf 3309933)) (node (lf 117110136283283) (lf 35738222026805) (lf 1117024664621449384) (lf 100066832859176)) (node (lf 8191075032088930599054) (lf 125908377182341) (lf 1024085) (lf 131956428636256)) (node (lf 57727112241161) (lf 1531274456545656852) (lf 3522841) (lf 57727112241161))) (node (node (lf 1140924421) (lf 837769598330101906) (lf 130307766132933) (lf 3539321)) (node (lf 47832446984199) (lf 139101174472877) (lf 1957999) (lf 123157382692916)) (node (lf 53330676293661) (lf 1794253) (lf 16712016089) (lf 53330676293661)) (node (lf 1417261) (lf 119311441649815) (lf 3326257) (lf 1417261))) (node (node (lf 113810124972175) (lf 170428463505430) (lf 128108608413863) (lf 117657408552976)) (node (lf 153933775536136) (lf 4362592303) (lf 13577312605488510992464) (lf 1572928)) (node (lf 1351717) (lf 14966989007) (lf 25636487230) (lf 1351717)) (node (lf 4228259887) (lf 14967070931) (lf 3473729) (lf 4228259887))) (node (node (lf 10403111059) (lf 16711688373) (lf 62129454227497) (lf 131951865233436)) (node (lf 103914654638229) (lf 1581121) (lf 2056439) (lf 2064508)) (node (lf 30239321546759) (lf 132506252353743) (lf 3187075) (lf 30239321546759)) (node (lf 62126769446959) (lf 6510338139) (lf 3359063) (lf 62126769446959))))) (node (node (node (node (lf 1204359) (lf 35737416572945) (lf 6510338079) (lf 3318163)) (node (lf 1946329107) (lf 136351657132200) (lf 128108608659625) (lf 105563719991326)) (node (lf 846764701413179532) (lf 1441187619047604256) (lf 2056403) (lf 131955623329876)) (node (lf 127005875314855) (lf 132505178579089) (lf 3350935) (lf 127005875314855))) (node (node (lf 10134560903) (lf 132503030833297) (lf 1585320401323032608) (lf 3375473)) (node (lf 810733704834072708) (lf 35738221977629) (lf 132507057823949) (lf 123156577386536)) (node (lf 1318945) (lf 56630687883271) (lf 16712130791) (lf 136354743648356)) (node (lf 10920940892388331913224) (lf 972894631594852500) (lf 3408169) (lf 10920940892388331913224))) (node (node (lf 92918464454789) (lf 12148170901) (lf 1062977070778040484) (lf 3383707)) (node (lf 118208171532423) (lf 139100905906333) (lf 13503521126143398363182) (lf 138550545711156)) (node (lf 106113677910173) (lf 14027432133) (lf 138555311210682) (lf 106113677910173)) (node (lf 11879686309) (lf 9076798002144061571222) (lf 3522869) (lf 11879686309))) (node (node (lf 44532435656713) (lf 12819292327) (lf 8781695141208057757862) (lf 136349106503696)) (node (lf 120409073901723) (lf 4228309023) (lf 141303419363565) (lf 126456722931776)) (node (lf 10773348923201055662084) (lf 13893165199) (lf 141304224751841) (lf 10773348923201055662084)) (node (lf 11879702671) (lf 1126021967331868826) (lf 3293511) (lf 11879702671)))) (node (node (node (lf 2483101701) (lf 91882494582086001678942224) (lf 123710025195679) (lf 3490145)) (node (lf 3557007381) (lf 12685107355) (lf 136905372803301) (lf 123155906297886)) (node (lf 122606352326811) (lf 12953559201) (lf 1728691) (lf 125358687682646)) (node (lf 127005338427527) (lf 14430150867) (lf 3383707) (lf 127005338427527))) (node (node (lf 11208351879) (lf 8855301943827363070096) (lf 1013431976446263456) (lf 3539313)) (node (lf 3691241495) (lf 33538661785629) (lf 132507057627309) (lf 136350717116456)) (node (lf 4362346527) (lf 127007486173319) (lf 16577781943) (lf 136355548954736)) (node (lf 8560081976655523119240) (lf 188022797295686) (lf 3522857) (lf 8560081976655523119240))) (node (node (lf 112710479126669) (lf 12148056213) (lf 1892455) (lf 3539327)) (node (lf 2214780949) (lf 35738356244535) (lf 131407143362735) (lf 117659958689846)) (node (lf 123708011454623) (lf 15906480269) (lf 139105067180221) (lf 123708011454623)) (node (lf 11611185293) (lf 123709622509781) (lf 3506487) (lf 11611185293))) (node (node (lf 7674638247921714299016) (lf 9076653868811560468630) (lf 1908841) (lf 100066027552796)) (node (lf 981886983818403986) (lf 106115691372703) (lf 132507057856721) (lf 1736788)) (node (lf 99517413499013) (lf 8781650092566125265038) (lf 141304224555201) (lf 99517413499013)) (node (lf 16040452263) (lf 68725987057749) (lf 3244363) (lf 16040452263)))) (node (node (node (lf 13221601413) (lf 106114751783057) (lf 122610245099679) (lf 3424615)) (node (lf 5704687637) (lf 16845856923) (lf 1080992019110461608) (lf 136350046027806)) (node (lf 105014032031887) (lf 1613893) (lf 991317) (lf 138552827412566)) (node (lf 1384489) (lf 14430134419) (lf 3424537) (lf 1384489))) (node (node (lf 13356032135) (lf 12550856883) (lf 1153045214162190496) (lf 3449251)) (node (lf 5838921751) (lf 139100906021045) (lf 139104127393965) (lf 1474612)) (node (lf 4362346525) (lf 647245) (lf 16712130777) (lf 4362346525)) (node (lf 1532077) (lf 1540282755446259734) (lf 3309867) (lf 1532077))) (node (node (lf 96216999387271) (lf 34638307581975) (lf 1612349146718330918) (lf 100065222246416)) (node (lf 153933775552532) (lf 35738356211743) (lf 62129856946257) (lf 131953610063926)) (node (lf 123708011454609) (lf 7449747535) (lf 139105000063164) (lf 123708011454609)) (node (lf 15906218125) (lf 123159866687700) (lf 3375425) (lf 15906218125))) (node (node (lf 10134659219) (lf 16711688375) (lf 62129454243881) (lf 117658213859356)) (node (lf 103914654638235) (lf 864796144299327662) (lf 9445818464107209818288) (lf 1884262)) (node (lf 1026915284316102788) (lf 62128917192721) (lf 1157563658807279808) (lf 1026915284316102788)) (node (lf 8781505959783715618958) (lf 105181121517887267174711324) (lf 3178833) (lf 8781505959783715618958)))) (node (node (node (lf 7231862348606289805445) (lf 97318390276241) (lf 1843297) (lf 3342701)) (node (lf 99516339626117) (lf 35738222026781) (lf 1941613) (lf 105564391079976)) (node (lf 8191210140627843104918) (lf 116561924366468) (lf 1024053) (lf 136354475212896)) (node (lf 10920688686960707141640) (lf 117112149942421) (lf 3178789) (lf 10920688686960707141640))) (node (node (lf 2751537157) (lf 1482805) (lf 130307766132901) (lf 3187075)) (node (lf 100615985488019) (lf 139101174472861) (lf 7584211047) (lf 125356405981236)) (node (lf 4362346513) (lf 1794255) (lf 1153058410315186392) (lf 4362346513)) (node (lf 4094042157) (lf 118211661586583) (lf 3375413) (lf 4094042157))) (node (node (lf 113810124955783) (lf 170427993604118) (lf 127008828350631) (lf 123154966773776)) (node (lf 87421711769747) (lf 4362592287) (lf 13577312605488510992432) (lf 116561118134336)) (node (lf 29140078370853) (lf 16040730831) (lf 25636356158) (lf 29140078370853)) (node (lf 7449485359) (lf 16846151899) (lf 3506497) (lf 7449485359))) (node (node (lf 12013756563) (lf 16711590057) (lf 66527500738601) (lf 136349911810076)) (node (lf 720662262378037388) (lf 35738356260913) (lf 2023651) (lf 117661971955796)) (node (lf 56628540153895) (lf 123709085573265) (lf 3227907) (lf 56628540153895)) (node (lf 35737416605737) (lf 53332690001999) (lf 3424599) (lf 35737416605737))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cd62cb86370c15 0xed239bc2e70abd 0x191c2fe47398806 0x1cf632385c88e77) (w 0x35c39fc25d0b26 0x1cda3a1c0970e83 0xd340824737880e 0xb940bd825a8e8b)) (q (w 0x16cc0b381b302f7 0x15fc2be85810b3e 0x18a0b3c0010af6 0x1434232459f83ea) (w 0x2dc06b47478a06 0x1d2e25f855c8e93 0xd04029805900dd 0x129400d832080b3))) (q (q (w 0x15042a883a3074a 0x1e4075474d8722 0x1cec2c9407981ea 0x192c2af474f8762) (w 0xd023a8c5ff0b12 0x223a9c415081e 0xe9400d87558136 0x141c1d247578746)) (q (w 0x14b419a47598aa2 0x19123adc3c5078e 0x1d441d8475d8c8e 0x1d8605d840b0ebf) (w 0xf161e285010795 0x1b8a1e5c0b10e71 0x154239cc5690ace 0xbc40dd476389fa)))) (q (q (q (w 0x191c31942eb85d6 0x53c37547658c8a 0x17623b3c71f0d2e 0x191c30447698c86) (w 0x157a3b6c6450ed7 0x1dbe2eb858f0c8a 0x158a3b8c6090849 0x158e30b85890c96)) (q (w 0x17f22c4c6430bf5 0x183a2fdc3af0ed6 0x1dae2ef860f8c22 0xc043b4c7690b81) (w 0x162c32643018486 0x1dd616c855e8ee7 0xc1a3bbc6470bad 0x1de6322858f0bae))) (q (q (w 0x96c3bdc73d0bad 0x8740dd477d860e 0x1dfe16c8306843b 0x17ca3c0c4a50ab1) (w 0x6cc19c85b70c0e 0x1e1604e80088f07 0x15523c3c2bb0aa9 0x161c2dc47898536)) (q (w 0xe3c1d245b98366 0x1e3616285548f17 0x15823c7c5430375 0x190c2e04791897e) (w 0x1e5625585588f27 0x1582322c7770c89 0x1de42af47778ef2 0x1da63b483088f2f))))) (q (q (q (q (w 0x176c31ac6370c69 0x1e6e32386148f33 0x6ca3cec54107cd 0x1de43a545b78b6e) (w 0x163c2fe83b08ef3 0x1004212879f8c12 0x1e8e19586f08f43 0x1bd23d2c77b0609)) (q (w 0x1adc22487a78a46 0x2400d80a50032 0xe3c3ad83a500ee 0x1e1605287848f53) (w 0x59410487690485 0x6a40ec81ba8ed3 0x1da435081850356 0x153436e86f9054e))) (q (q (w 0x1bf42b485650a86 0xd2c1a686f50a36 0x14441ef83410632 0x2404e807b0d6e) (w 0xe941d180850036 0x1ea43ab86730272 0xccc377838f0a7e 0x117c22e80370a4e)) (q (w 0x76616c83048353 0x1df22a6c0190755 0x159438982d90412 0x6e41ef85468efb) (w 0x9663bd82588f53 0x17243d5c2d904b5 0x96a3d7c58f0f5b 0x169a3d2c2d90f4a)))) (q (q (q (w 0x106a2d3c5c10c86 0x48c08d836307c2 0x1ec63d785d687c3 0xeba2a2c5450a21) (w 0x163c2fe87b38802 0x1ede03b80088f6b 0xe8c1d283c70036 0x162c30083ae8f73)) (q (w 0xb64200825b0b9e 0x17fe31b85fe8f77 0x17f41d747bd8c96 0x18dc2e547bf8b1e) (w 0x157c12d85cb8c96 0x11240e884ba8f83 0xb0c0dd47c3888a 0x16a631b85a88f8b))) (q (q (w 0xadc3e247c78c52 0x1f2607183e68f8b 0x48a3e5c4b1088d 0xb1c0dd47cd828a) (w 0x1db42af47cf8572 0x16162c385848fa3 0x14422c3c2350105 0x184430047d3846e)) (q (w 0x14423ebc5cf0fab 0x1dac18247d98a82 0x17ec21147db8846 0xd6c25783408bf7) (w 0x13ca257c4f909ea 0x14fa3eec4f90396 0x82418347df87a2 0x7940d581928fc3)))))) (q (q (q (q (q (w 0x1f5e3eb825e8fc7 0x1b2c3f2c0b7076a 0x1b2a3f3c3230802 0xc8c36e87e98f76) (w 0x1b223f6c1790fd7 0x16342ce47e58fca 0x1fbe3ef86ee8b3b 0x10923f8c0a901b5)) (q (w 0x15fc00047f386ee 0x79418a457f8b02 0x38408f458183d6 0x50c16c87e08feb) (w 0x1a8436e86cb0df2 0x1fe602080da8fef 0x18922a2c3950a89 0x16342d747fb8b72))) (q (q (w 0x1ff62c685d08b5f 0x171a3ffc1850375 0x16cc0d945c78b1a 0x17be2f783388b67) (w 0xad616082b50375 0x1834315c62d0c55 0x64c2a187d29003 0x1f740f281ab0376)) (q (w 0x142412941ab89f2 0x170432185948fbb 0x190e29086f48b83 0x9d4401c5250d6d) (w 0x201e0488672900b 0x1b7436587b10fed 0x202629286b48f63 0x1d0e05782e70e85)))) (q (q (q (w 0xfe42aa853b078d 0x202e2878509084a 0x1822406c07f0479 0x203e0a184250f5e) (w 0x200a408c3770cb5 0x48c344481384fe 0x109a40ac1270262 0xddc1f880dd0e6a)) (q (w 0x51c32d86730082 0x1d0c34481230296 0x25c0f681eb102a 0x9dc35b81930d96) (w 0x14fc1dd83bd04fa 0x1cd635080370ad2 0x111a3d8c4d50f61 0x20143d848178966))) (q (q (w 0x1174409873502f2 0x2bc13047358a4e 0x206613a86ca8f63 0x1744405858d0c25) (w 0x16363d287ab0536 0x20343a181250d11 0x163436e827d0d6e 0x12ac1a085410a22)) (q (w 0x7ac0f2881509ea 0x64c36581b903da 0x15940d5837102f2 0x12bc0e485588b1b) (w 0x150c1a081bb0956 0x63413185110a82 0xeec1de83b90b1a 0x149c37c85650a7e))))) (q (q (q (q (w 0x117c230845d006e 0x4e433843b98656 0x1cd41dc43bb8286 0x15ec00043b99026) (w 0x149436344af8afa 0x15f617387b08af7 0xee628e83b90df9 0x1b6c05b87d70765)) (q (w 0x1c5c13a81790646 0x18b42d5458d8772 0x156a2ccc5990b57 0x15ea2e8c6010ee6) (w 0x2cc06d457b8b1a 0x15ee28e857a8b1b 0x1b8420081790fc9 0xc8c2bd85690772))) (q (q (w 0x1cd413a88088e6b 0xd0239ac57b0ad2 0x18dc2cb47b181c6 0x19ba404c5db0b2f) (w 0xe43f8480b8f76 0x195c0a2807307c2 0x1824212837106ee 0x1a142fe858f0b26)) (q (w 0x10043dd87b30dae 0x1ce0a1841f0646 0x1f823f8c2d704c1 0x1fc436b869d05be) (w 0x163c2c585d70b9e 0xf2c05885fd0c02 0x7ac0f280730286 0x202c13f819303da)))) (q (q (q (w 0xdc0bc832304ea 0x159439a85250d6e 0x17ea039c3b90af6 0xc8c03983f10802) (w 0x1a92039c7350286 0x9d4367827f0efa 0x50c29286b700e6 0xee42bd81790e6a)) (q (w 0x1cc1eb853e80e7 0xe6c1dc845d0a4e 0x9dc3674073883e 0x2c434241eb8dc2) (w 0x1b8420087e48773 0x1e8c3f783328797 0x11742938073006e 0xb222bdc18d0fda))) (q (q (w 0x1f3c147858b83aa 0x1fea2fdc5550aa2 0x157c0f184c705a6 0x13e437c41e38ab6) (w 0xdc1d6833306b6 0x19ca300c46108ba 0xb7c15386890f9a 0x196c10483070612)) (q (w 0x1cd61b383630d42 0x10941bb86b70666 0x9b413a85d70c12 0x1efc01b819304ce) (w 0x50c1d683230802 0x1b742bd86010efb 0x15ec3be86dc8c03 0x59404783008efb))))))) (q (q (q (q (q (q (w 0x1a2437a867305be 0x49414d87cf0d6e 0x129428385fb0aaa 0x9b437c84f30356) (w 0x50c0fc819304ce 0x163c2eb83088603 0x1ecc2aa85fd0536 0xc0435681ab0a0e)) (q (w 0xccc1b3835b06c6 0x7e401b83ad0646 0x64c13a845f0286 0x118422e80370af6) (w 0x1b743be86010a4e 0xc063f487e48357 0x5e40d581870fd5 0x1bbc1e886f08357))) (q (q (w 0x14fc03981ab08bf 0x1bc20d5c45d0a4e 0x1bbc29f83d10fce 0x5e429381ab04ee) (w 0x1bba0d5c07308ba 0x100437844f380e6 0xf441c787b88af7 0xfe42bd80370a4e)) (q (w 0xcac1c7875a8af7 0x17ee01b826d0de2 0x109416683770e69 0x1ed42eb8609060e) (w 0x1cd629d81aa8c03 0xc8c10486010d6d 0xeb419986a10286 0x6a2300c6f90dba)))) (q (q (q (w 0xdc30085fb06c6 0x15ec2b2856900e6 0x9b40c381ab09e6 0x136c21240738e6a) (w 0xc1415386b68353 0xb643d6858f0bae 0x15a433983bb0d96 0x17ee2b486dd02f2)) (q (w 0x17ec3ab838f0de1 0x5e41918301006e 0x15a403984f30af6 0x1eec37843018356) (w 0xf441e583230d96 0x5e419180730602 0x1ce27981ab0ad2 0xccc180c3d10f15))) (q (q (w 0x163c2eb87f68797 0x1bc413a87b30bfa 0xf2c1958323032e 0xdc3c285650ad2) (w 0x6ae0d584f300e6 0x1a822bdc2750325 0x1ce03981ab04fe 0xc020d5c31d0891)) (q (w 0x1e8a2fdc0370f0a 0x17f601b83330fda 0x17f2300c01d0011 0x15ec13e85fb031a) (w 0x1c0a2bdc03704fe 0x15ec27945fb8a36 0x15ee04980dc89e7 0x163e2c785c904bd))))) (q (q (q (q (w 0x1c22e4c0df0201 0x89c03845fd809a 0x1ce03986fc8e6b 0x1ca3abc5230e51) (w 0x100435240738a3e 0xe4c11c85108eb7 0x26c06f80828efb 0x13cc03986b68f47)) (q (w 0x13ce3ef833280e7 0x13e22d2c6470b49 0xe4c1d246478aca 0x1d8617387608f5b) (w 0x4023dac5250dfd 0xe3c1e347b981c6 0xa5c14a85108f77 0xa5e0f68062852b))) (q (q (w 0xc223e6c0a90765 0x10432f47e1840e 0x96612c83068cbf 0xe9a3f2c34b088d) (w 0x4dc18447e7871e 0x102c16f855e8fd3 0x1fb625f855a8fd7 0x157a31bc6370c95)) (q (w 0xbe23b9c59b0ee6 0x11a217cc1b5036e 0x1fbe29384850872 0xf0a3f8c4110785) (w 0xf223fdc395081a 0x202e29880c3072e 0x196a406c0c30011 0xd9426848158082)))) (q (q (q (w 0x207621c84649037 0x137a22ac4bf08a9 0x18dc30b481f897e 0x186631686188c2f) (w 0x18b61be84110869 0x185231bc40d0861 0x16c0fb45a58b4a 0x116619184588c2b)) (q (w 0xec2410c0e10531 0xf3c3dd48238f7a 0x209607081008f77 0x1c2a413c4790ded) (w 0x20ae28988298a2e 0x1c12416c4a50aa5 0x115a417c707097e 0xac2344831897e))) (q (q (w 0x20d61a484369067 0x241bc34f00a5 0x147438445858b0a 0x120423f87249073) (w 0x20f63b086969077 0x199241fc05b0245 0x1442420c209040e 0x178c2f048438522)) (q (w 0x102c41187ea8bc3 0x208e0e382288bc7 0x211637c820b0cb5 0x211e15e82b30375) (w 0x1542424c43908c5 0xab4337484b887a 0xab4339484d8db6 0x120437c484f8dfa)))))) (q (q (q (q (q (w 0x214e282844a90a3 0x102c2af48558aa2 0x540e7817690af 0x167e1b6859e90b3) (w 0x1f7a14bc02f052d 0x160c00047df8a52 0x160e2d881b28003 0xce20d9c5b50365)) (q (w 0x17b419c45b18bd6 0x17ae2f883388b6b 0xce22f6c5f30671 0x18442cd43398bea) (w 0x160e31f85828b37 0x16d22d8c63f0b61 0x18c42d045b58c82 0x179631885e48b43))) (q (q (w 0x17aa0d9c6230365 0x181c2f345eb8c46 0x630380008bcf 0x16f22f6c6070bd9) (w 0xcf43a645bd8baa 0x16600180588bab 0x61c2f8c52f08d1 0x17d63fe825c8be7)) (q (w 0x7542aa46078c9e 0xd2c28386118972 0x188e3ac83a50756 0x1c0a318c7990609) (w 0x154231fc5170a2a 0x145439446118c22 0x10b23a6c5130c83 0x146435f485b86fa)))) (q (q (q (w 0x139242fc51510bb 0x1041bb81a70f8e 0x216408347c78416 0x218e0e884b890c3) (w 0x15642aa81cb0f1d 0x88c10b81ba90cb 0x219e055857e8447 0x12fc434c17f08ad)) (q (w 0x6840b085b690d7 0x95e172825705c2 0xce2436c3fd0abd 0xce2437c37306ea) (w 0x109427284050942 0x412b886d10de 0xfc01d80ab0b0a 0xf2212bc0dd01ae))) (q (q (w 0x66413048718a0e 0x21ce04680dc8333 0x1c2243ac2090611 0xe543e448778c7e) (w 0x20a3e4c541082e 0x8d4041c3970182 0x1c9a43cc09901be 0x21dc31f887b8a42)) (q (w 0x17b430e84a290fb 0x22c05985848c3b 0x21fe06e80db012a 0x2206055808b01ad) (w 0x21fc01f803b0b09 0x101419c487f9102 0x21bc213842507da 0x1db4211488190fe))))) (q (q (q (q (w 0x220e1f483fd10da 0x138c25084c10671 0x21bc306862b09ca 0x972250c87f1102) (w 0xff4211460d8156 0x6821f4c3e910ff 0x165c25048818302 0x1552250c8830bb6)) (q (w 0x6cc2e948858a86 0xfac43f41b38562 0x14e1a680528563 0x157a2e9c5150dc9) (w 0x101c2b0487f87f2 0x1454387488785ce 0x21fe43f83c29113 0xe92445c0a30749))) (q (q (w 0x21c000488d814a 0x22461ba8426911f 0x219a171c2e30abd 0x66406d48678166) (w 0x224e28a86f48333 0xb9e05782e704b9 0xc8244ac8930df5 0x41c1d4834d002e)) (q (w 0x146c39348978146 0x2036065880c9133 0x7760ee81df0ac1 0x226e12982310511) (w 0x17da44ec2eb0629 0x18521bdc37b0b62 0x7bc3e245b185ea 0x16f62de83388bef)))) (q (q (q (w 0x185601f809501b9 0xfda44fc59d0c79 0x15fc302808b010e 0x1552450c5ef0bd6) (w 0x229612988a38a12 0x14d2453c2d30abd 0xe3c1d4489f913e 0x10941ab855a9153)) (q (w 0xb4c18248ab880a 0x22be0c6826e915b 0x35a2c6c03b0b19 0x16640d348b1913e) (w 0x644137459981ba 0xe3c05183a89167 0x2186430889a916b 0xc2445bc7990a69))) (q (q (w 0x22ee064826e9173 0x16da150c2a11159 0x226a456c1fb03fe 0x119245ec0a3058a) (w 0xf1a45fc4cb031a 0xe92460c531101a 0x178418248c3813a 0x231e2908708918b)) (q (w 0x232614f876f0609 0x372465c8a70f05 0x445648099012 0x158e2b18868919b) (w 0x21a62eb873d04b9 0x15041a048cf860e 0x234e25e855a91a3 0x11a423181ef0375)))))))) (q (q (q (q (q (q (q (w 0x155425685050a86 0x172c39b48d58ab2 0x235e29086ee8e6f 0x6ec3e285430aa5) (w 0x1bc113821b09e2 0xf2c3ef805d0702 0x5c28d86fd0aca 0x33400480a5074e)) (q (w 0xf1c1e180351186 0x1bd4294838f07a2 0x205401c889511ae 0x183446643a78dea) (w 0x17843fe82a1060e 0xa8616c855f0c9e 0xf2e1f583f306f5 0x1e6c3ae845910fd))) (q (q (w 0x13141e584230c12 0x1bdc0bf8563101e 0x1f7c339846f0912 0x14a41c783d11116) (w 0x159416c804109aa 0xfc01d82a10dfa 0x1b2c1d383f911ae 0x1b7437a889504ea)) (q (w 0xe9e265846a8543 0x1b321e5c809060d 0x206444a44598a42 0x154e16c825c898b) (w 0x20262c985638e7a 0xf441e380a901b6 0x186a407c38f0a52 0xff42f7487f8ffa)))) (q (q (q (w 0x203c37743fd880a 0x131415086dd112a 0xf441d1480f8c86 0xc0437748d9871e) (w 0x1ebc2c980dd010a 0x146c37e47af912a 0x12243ef856511b7 0x5fc37788950dee)) (q (w 0x1dcc06e47af8f5e 0xe3c1e883a5010a 0xb641fc87af0e06 0x131415086dd112a) (w 0x1dac21142a1901e 0x159416287948ed7 0xa8632182a08ee7 0x16a4315860f04ad))) (q (q (w 0x177c042875d0b2e 0xe942eb85db0bba 0x82412a81970fee 0x1bd437c847d0dba) (w 0x95e37783d1071e 0x65c16c84a10fed 0x11f436e820904aa 0x95e37a82570df2)) (q (w 0x1312250c5210e0d 0x95e150889504ae 0x89611282190375 0x95a150c8d70de9) (w 0xc0212bc89504fa 0x148436f44c58146 0x50c1dd86e5098a 0x95e44a825704fa))))) (q (q (q (q (w 0x1c2262c5210cf5 0x148436946438436 0xb9a3fbc6cd0f5f 0x146c376480f8ffa) (w 0x7bc0c948958dca 0x233a46ec46908c6 0x101c3bb48cf85b2 0x5fc12c48df85be)) (q (w 0x1286250872491c3 0x21ac30d87fd0f55 0x21fc130461b82fe 0x238e1cb800890ff) (w 0x1db6211876d0ab5 0x1c2472c04f020d 0x1bc2473c21b00b6 0xb7c3bb425784ae))) (q (q (w 0x23ae057868c91d3 0x972476c35f09a1 0xc82057c0af05ae 0x80c18448ef8696) (w 0x116c1b283348407 0xd8c1e0833291e3 0x1f407843c1806a 0x4740f8806291e7)) (q (w 0x18e19f840f023e 0x15420f8c56b0aa1 0x215c34148f5894a 0x20ce014883290af) (w 0x1ab23cfc79f0845 0x65223dc6a908f6 0x23de01b81ef08c2 0x23e61e383630669)))) (q (q (q (w 0x23ee29483970792 0x111a47ec5190d35 0x119247fc4a902e2 0x111a039c46300e6) (w 0x10e422249018872 0x3140044903890a 0xe3c1e44905817e 0x121421c8072920f)) (q (w 0x2dc1d849098a4e 0x1e2e1e7878a9217 0x1fb2486c73b0765 0x45407f47bd8f7a) (w 0x2dc1d941118222 0x243e21c8510822b 0x24461d1801b0749 0x35a489c08f01ad))) (q (q (w 0xf541d249158286 0x2441f8839c922f 0x100416c8750873b 0x17d62fa860287e3) (w 0x10ca0ecc13d03b1 0x48a48cc56b0712 0x14b41e4406180c2 0x247615f85589237)) (q (w 0xea248fc2bf0aa9 0x105403049218886 0x18cc39d811480c3 0x24961c789109247) (w 0x1e32493c4b10aad 0xdfc21a49298ace 0xf1c1b183c8886b 0x14a41e883c69257)))))) (q (q (q (q (q (w 0x24be2b38554925b 0xe72498c5270a7d 0xc121cec5d90b12 0x122429f458990d2) (w 0x15c421648698a4e 0x24d624289309267 0xf1a1dbc0b7076d 0xf4449bc3c3006a)) (q (w 0x134249cc529071e 0x11a4231818f06d2 0x24f606383cc9277 0x14a41e985710a7d) (w 0xf4c1e2893b127f 0x14a419884690066 0x250e25284469283 0x111a1e4c0330791))) (q (q (w 0x10f429f49458496 0x251e3ac83ab0a02 0x252e48b89498c46 0x253625284ab0641) (w 0x14d24a7c32d0799 0xa3c2aa49518c66 0x255615e855492a7 0x15524a9c95301d5)) (q (w 0x20d42ac495781ee 0x256609b8304906b 0x12ea4adc12f0609 0x10e4224495d83ae) (w 0x1e76206879c92bf 0xc0a4b0c56f0f0d 0x141c2a8496385b2 0xd1c1a489658746)))) (q (q (q (w 0x25a605b855292cf 0x12ea22ac47108a9 0x824271496b83aa 0x25be16c855c92db) (w 0x13d24b8c2c50f01 0x4f41824973899a 0x25de1ca83c692eb 0x9ba4bcc56b0f01)) (q (w 0xcf420e497b8a62 0x22ce16688b292fb 0x5d22d0c5a10301 0xcc447141cf839e) (w 0x238e29683c5078e 0x13424bfc04f01fd 0x84410e498183d2 0x132c10a84f4843b))) (q (q (w 0x1f4a4c1c5590f9e 0xf5429f47d38a5e 0x261e00e8174930b 0x111c4c4c445039a) (w 0x12943c085510a0a 0x10e42f9498b8aca 0xfbe1f7876c8be7 0x263615f856d0ab1)) (q (w 0x263e1c9809d0b0d 0x112a3cec3950f39 0x121c2f944b5896a 0x26461a983288be7) (w 0x1d2a4c9c4010761 0x1d743f549958c9e 0x169422b49978bae 0x10410383ca8b4b))))) (q (q (q (q (w 0x178e05885e28797 0x188240ec18d1039 0x10406e45e58bca 0x173430c84568c43) (w 0x266e0b9831e9333 0x205a3ebc7d70761 0xdb4268499d82e2 0x26861a5831e933f)) (q (w 0xe9a4d1c4a7063d 0xd9419943a7830a 0xd3c0eb84b8934b 0xfb61f68890934f) (w 0xc121aec35d086d 0x14bc40e489185be 0x26a611b8820903b 0x134a4d5c3710849))) (q (q (w 0x134e27a84fb06be 0x13ea4d6c01d063d 0x1e5227dc4ab0706 0xd3c4ae4795857e) (w 0x24b61c7892c92bb 0x1ca3cac56d0f29 0x149c48740738a4e 0x25fe0a9897e935f)) (q (w 0x21aa1d3c48b074d 0x1c47d486b88ee 0x237e09a88de91f7 0x260a1e5c13f0795) (w 0x6d411749838916 0x13fc235422d845a 0xe4c461422f88ce 0x11ae247898a88cf)))) (q (q (q (w 0x11fe23c847f0e45 0x248227fc08d111d 0x15542ac88a50a0e 0x230e05182c5111f) (w 0x141c1d4801d11dd 0xb143c688a50ab2 0x209c35049218146 0x269e4d381069317)) (q (w 0x52407849b18ab2 0x5dc0828107000a 0x15043c640f190b2 0x26d61a585589367) (w 0x96a3a7c74f01ad 0x9c442f428d851a 0x12b41618558936f 0x26ee05683b09373))) (q (q (w 0x1c9a4dec74d0e65 0x1d364de851b0e9a 0xfd632883f50cd1 0x2ec4dfc40b0761) (w 0x270628a87188177 0x4ee329813b0cd5 0x4ec09581330ca1 0x4ce1bb86f88257)) (q (w 0xe8a09dc35d0861 0x4fc101435d879e 0xdde204855a8407 0xca2328c0b1137d) (w 0xdfc1a045e98bd2 0x15424e1c385137f 0xea24e2c6110966 0xd0c21149c78a16))))))) (q (q (q (q (q (q (w 0x159429f4343884a 0xb7c4ad49c98a52 0x1c2c2b2870692b7 0x17ae2f586049397) (w 0x10e40c3848708c9 0x1816462864e830f 0x10e02184af0b21 0x22b2257c5850671)) (q (w 0x16461828309059e 0x43e082810f020d 0x41a462c5090aa1 0xf124e6c1d703aa) (w 0xc524e7c8e3066a 0x1d3a4e8c1d50396 0x275609789d38162 0x275e0da81b90591))) (q (q (w 0x14b40c4833108d1 0x61e297818693b3 0x96a49ec3311279 0x18d429a49db82fe) (w 0x16142f446298c52 0x111c4c384448bd3 0x2e605c83b093bb 0x233e0a180b7119d)) (q (w 0xed620083f10769 0xc1a1aec38f06b9 0x1eaa4efc2df025e 0x1eae31e87fd02fe) (w 0x14d24f0c143060d 0xdc1e447ab8f56 0x90612083088793 0x2dc16c86070ac1)))) (q (q (q (w 0x114c3e046078802 0xb643038401076a 0xc841d149e3816e 0x1dae3b5830893cb) (w 0x19163a586450605 0x16ca4f3c0310669 0x640ba49e990ce 0xede20083b68033)) (q (w 0x5860b081ff034d 0xe4c11c80bf0f45 0x27ae169855c8f47 0x156a4f6c353075d) (w 0x2d42c244d789ae 0x21bc21249ef815a 0x27ce3ae87ec93e3 0x1cec48549f58c66))) (q (q (w 0x2dc010825e9217 0x27de1ec84308043 0x27e616e82d30b6d 0x14d24fdc3570f05) (w 0x1cec4c946318c62 0x161419383b293fb 0x15ac3c6432793de 0xebc1ac855a93ff)) (q (w 0x26464c883ae9403 0x69a430c2c510c1 0x15ac4b840418082 0x69610481a492e3) (w 0x280e2ae845304c1 0x13f4432858104dd 0x28162b78555062a 0x90a503c19108d1))))) (q (q (q (q (w 0x2812504c15f054a 0x57c0b348a39146 0xafc364416582ca 0xb6c2d941678cde) (w 0x15b437142d185a2 0x540e74a058ad6 0x57c1578242839f 0x1b8c13886bc9417)) (q (w 0x14142224a0d8da2 0x28462598174941f 0x1392440c1c11101 0xb542db44e58412) (w 0x86c26585b09427 0x121c4af45b1831a 0xa7415285b692bf 0x257e0b5895e942b))) (q (q (w 0x88610a82210375 0x40402680e10375 0x1a1a50bc7cf020e 0x6ea50cc14902aa) (w 0x6ea179c2f505e6 0x20940dd42e985d2 0xd4c19c48258f9e 0x10941f4834313de)) (q (w 0x286e20080cf012a 0x10ca174c2ed05d1 0x6ea176c56b06fa 0x137a3fac2f30fea) (w 0x12945074a1d8986 0x287e47a8491141f 0x1192510c2250629 0x20042714a239036)))) (q (q (q (w 0xec450d83ae89c7 0x205a400c7d50c1e 0x132c2324a1b82d2 0x289e1c28340944b) (w 0x28a62b58389086d 0x13da515c41505d9 0xfc41d84a2d899a 0x28c605b8a2f8802)) (q (w 0x6ea519c56b11e9 0x26842234a358966 0x17843174a378892 0x28e628e86fc8c5f) (w 0x1124223801b1341 0x28ee28e86da9343 0x1c62390c51d0e41 0x8bc3964a3d8a42))) (q (q (w 0x29060fe8306947f 0x17d605b85f50761 0x1f0a521c5170df5 0x7f450e4a45863e) (w 0x291e06f8008943b 0x10da524c2f504dd 0x12343954a4b8706 0x185c3c84a4d892a)) (q (w 0x87c10981ba8c2f 0x293e26a8578843f 0x2752167c2cf1425 0x28940dd49d58816) (w 0xbcc137850d046e 0xe0c1a04a138a5e 0x2352529c37d14a3 0x15521d3c3a70f9e)))))) (q (q (q (q (q (w 0x234c0394a558f9e 0x5960b1816491a7 0x295e1b1835b0865 0x1fe252cc9a511b9) (w 0x50431047f98282 0xc8c0bc87ee8c43 0x297613e86b694b7 0x1f7252fc6dd0a4a)) (q (w 0xdcc45047dd90b2 0x10941f683e90076 0x167404a80db0f3e 0xec439d86090c06) (w 0x20840dd43e98802 0x1e7e29286c08c07 0x111c15e82bb130d 0x7340ba4987888a))) (q (q (w 0xf860fa83e094c3 0x1122531c5250d89 0x156a508c4451422 0xcc23444d989b2) (w 0x299642383148067 0x1a8223dc83b08f5 0x193c3f6483b90a2 0x29a6511846894cf)) (q (w 0x2192535c4010ebd 0x6343014217842e 0x11a2301c52f04de 0x98c3a381bb07c2) (w 0x2dc53543e1846e 0x26664cc825e90cb 0x1a7252fca5f0df5 0x145c52f4a6b84e2)))) (q (q (q (w 0x17062e0824294bf 0x150c03984cb0375 0x180a536c4ad0a0a 0x12b40dd460385e6) (w 0x150c45f855914df 0x13d2538c5550a0a 0x29ce51284f583ca 0x13d24d4c9a90375)) (q (w 0x4dc33c44f583de 0x150c45f81ba94eb 0x26d44d64a778a0a 0x20b42828445088e) (w 0x26b624784a50aca 0x234a480c4831201 0x105421648d38a0a 0xbcc28683e094f3))) (q (q (w 0x28d62a18a3487c3 0x155c25982f31351 0x29ee25885509353 0x29f62a8850513b9) (w 0x1e4253fc2df0d09 0x27c22e5c9db0b96 0xd1430e47918b72 0x27c601d80da93b7)) (q (w 0x67c0d384770301 0xb742d189f90382 0x34418383090002 0xfa42ef85ad016a) (w 0x2004467808b012a 0x297c10485490286 0xc52c408b8802 0x6062e38a08812b))))) (q (q (q (q (w 0x15620cfc3490c21 0x7063e78555146a 0x25b20cfc19f0aa1 0x63452443e993b6) (w 0x171e18f8a108b5b 0x28520e6c1cd0895 0x168416841fd83fa 0x1da2168c2d705b6)) (q (w 0x14bc2d642d7826e 0x2041f1839885b7 0x8dc3e982990103 0x14e00b80528533) (w 0x13ea1f1c3cf1249 0x14bc45f44fb8ad6 0x16b623a881e8b43 0x27b2308c48914d9))) (q (q (w 0x122c1d3435586aa 0x1da64618920874f 0x20b23e9c7cf1351 0x26fa400c4a5128a) (w 0x196c1fc84330692 0x5242ac83cb0ebe 0xb6433982c51366 0x1bcc2b389d50d12)) (q (w 0xf2e52f80b7145e 0x4dc39fc73f0e91 0x1b2c16c80b70796 0x1a84401880514be) (w 0x15642a18a6e8797 0x1f3e3e788058aaa 0x22fe32585ff0f65 0x9ba1e5c8130795)))) (q (q (q (w 0x155a284c4fd0a12 0x12fc2f448138a0a 0x71426f48c38982 0xbcc41f87f49243) (w 0x12fc23b8998907f 0x1cfa4ccc17f124b 0x131a39fc0b705b2 0x5f42f445e58bca)) (q (w 0xf2e1e586fa82fb 0x164a2f4c13701ad 0x2dc3d749a98b1e 0x26fc51787ae937f) (w 0x244518866e8f5f 0x1a7404586d6937f 0x21fc435408b9462 0x26b43d7486b82fe))) (q (q (w 0x297c4df82c50736 0x1bcc13a8a5f0116 0x22e37d83cb1006 0x22942a181d101e1) (w 0xb14078c9b30ab2 0x13123d7c5671252 0xf2c04287af0122 0x10ca048c8030116)) (q (w 0xfe41ad84c58292 0x1d843af84630d12 0x159c16c8341099e 0x1be23afc0b714be) (w 0xb6437b87af90d6 0xdfe1bf843290d7 0x297c05b875f10d5 0x24a427e85051366))))))))) (q (q (q (q (q (q (q (q (w 0x10fc0e086a10ace 0xb1445285590962 0x2064403856712e2 0x200c04583cb010a) (w 0xb642e5408b8122 0x130e26187768123 0x3c616280f10f19 0x269c08387dd0aad)) (q (w 0x3c42b582c50b97 0x22e04586fa81e3 0x1ada3afc56510d1 0x22c13f83cb012e) (w 0x11cc355408b8df6 0x1c6a1e5c47f0d52 0x1c7223fc6a708f2 0x10c2355c6a70902))) (q (q (w 0x145c045478d881e 0x201e27e8a248fbb 0x206621c89891201 0x12f413782cd0ac1) (w 0x2a4234822f0a1a 0x1d743d983b10646 0x8be200852f0e76 0x14363e288850375)) (q (w 0x11ce37a84730ded 0x1bda435c5050aa9 0x1c9a23ac6f908ea 0xd4c1bd487f8a46) (w 0x22161a184250562 0x1bca452c7a70d6d 0x24a637d86ef130a 0x25c638185230d71)))) (q (q (q (w 0x16da2d8c5b10f9d 0x1d3a261c9f90986 0xa942614989815a 0x179c4c8429d853a) (w 0xa760fe829c8bcf 0x26462f380b50761 0x1ddc2eb88c30f7d 0x230e200814313c2)) (q (w 0x24a24d9c5671309 0x1c624dfc6f30ace 0x275639387031366 0x27524edc12f0d2d) (w 0x60432749d58a46 0x1ddc000855b13f2 0x8240a184011312 0x1e420c0c03f0076))) (q (q (w 0x1d743098a0906ee 0x16542c9859d0f26 0x1ddc06e82d305ba 0x8240a184010302) (w 0x242425e846b0df2 0x121429387dd137e 0x1a8417e828b114a 0x138c21241818d6e)) (q (w 0x165604d87ac89c7 0x1a1c32c85650b61 0x4c437486c90776 0x9dc35a45b18282) (w 0x9dc36547918d66 0x1bec0c086dd0f5b 0xc742a681aa8303 0x85e10b83148a9b))))) (q (q (q (q (w 0x1aca44fc89f01b9 0x146435b46b38a32 0x1ad628c86b49423 0x602201c40313a5) (w 0x146435c41819422 0x28d628c86c293a7 0xc1a524c18d0375 0x7f64fc830503fa)) (q (w 0x297e02580a1020d 0x105402ec05d0245 0x12c418c844a94db 0x2a0605383a494df) (w 0x85a541c5190d79 0x17441d74a858ade 0x17cc0c38323097a 0x148c20082790e4e))) (q (q (w 0x9e438f41878302 0x1b120c3c181030e 0x61e0c0818704f2 0x164a1d7c6110aa9) (w 0x17ce06b85d193fa 0x19fa0c3c1870d95 0x9e437d4611826e 0x256e4cb895a950f)) (q (w 0x1b34293848d1365 0x1f740c38a870db2 0x8144fc41818302 0x10e40b681aa830f) (w 0x6065088180932f 0x16de14f82a90b6d 0x61e18281870611 0x7f40c381b11429)))) (q (q (q (w 0x6c20fec0010363 0x158a0d8c4010bce 0x26c2e44a87816e 0x288e51187ee8b93) (w 0x1bec293848d137d 0x2dc48a8a110fba 0x60405b88090302 0x242e200890a9013)) (q (w 0x1bea404c8090db9 0x242c2c949158502 0x284448a88089513 0x60412a82829013) (w 0x95414349159012 0x1e9a143c1811012 0x1f745088929090a 0x107c48a85690a4e))) (q (q (w 0x75c0354929850e 0xc3400482eb00aa 0x24742e4821714be 0x20543398689057e) (w 0x4c437780390ad2 0x36406b81270272 0x2dc2e880b70fba 0x60440486a10de6)) (q (w 0x1adc4948915050e 0x36650c867080d7 0x11a423283650681 0x15041d487ff0632) (w 0x10e427e85070a86 0x13bc3a34181890e 0xc641a04287918a 0x17260c687ce861b)))))) (q (q (q (q (q (w 0x24c06a803b03f9 0x146437d40d58112 0x2026291867a8ba3 0x7f248ac1430c61) (w 0x22404980b5019e 0x24a61638a1283fb 0x1ada509c3db0749 0x2d44f84a198ba2)) (q (w 0x297e05b899293e3 0x1b2a545c5630c65 0x2a3e50c8a8d84f2 0xd6c190800309e5) (w 0x12ac2528647138e 0x188a279c215144a 0x191e2b383d5126a 0x1bca120c241034d))) (q (q (w 0x286403580850c8e 0x122423589d4938f 0x149c29987dd138e 0x1bd24eaca8f1432) (w 0x582548c6f908fa 0x27e42ed81618b52 0x230c37a81fd0002 0x224049846f090a)) (q (w 0x16a610480d1016a 0x176c54881610de9 0x7f400087d313f2 0x63433988c30d12) (w 0x8242d4822f11a6 0x1d740448093011e 0x34405a80b10802 0x27f435086dd0df2)))) (q (q (q (w 0x1be406a86a082c3 0x164c2eb814301b6 0xe9206ac1610dba 0xb6c28783e10a7a) (w 0x19940a28a17036a 0xf86293867d0d2a 0x4cc1f081fd0db9 0x2a405880cf084a)) (q (w 0x5842eb860901aa 0x107c0478085075a 0x286403582830802 0x19ca067c9d5151e) (w 0x8bc469818d14aa 0x356200808f0eba 0x1f3c265821b09f1 0xdc43508673102a))) (q (q (w 0x1004047842501b6 0x5860a185b08267 0x1a2453885c91251 0x4cc05480b10ce6) (w 0x3542c9860902c2 0x13542b284890506 0x286429389d5019e 0x2c6547806b011e)) (q (w 0x2c2067c3af1319 0x1bba058ca190f5a 0x2c605880d58fba 0x2dc51782810db9) (w 0x163c0be83b68267 0x24220b0c0b70e76 0x273417582fb03e6 0x196c0a882171362))))) (q (q (q (q (w 0xd440b085930ff2 0x15041d489b50682 0x24742aa85070a86 0x15a43508673057e) (w 0x271c51781330dba 0x23c50c8085089e 0x95403580890126 0x13ca099c0b1016e)) (q (w 0x149c4c183a7030a 0x15943e784cb0912 0x13e41ad88d082a3 0xafc10c855511aa) (w 0x132c0a882830f2a 0x159429386790f9e 0x5863af83d50912 0x54614081510ce1))) (q (q (w 0x20242b282bf019d 0x28bc0a8828308d6 0x2864042813302c2 0x2dc12a806b011e) (w 0x191a035c0d50162 0x130a058c3d50ebe 0x61c10482a9053e 0x4ce1788216819f)) (q (w 0x22b20a8c59301b5 0x586184830505a6 0x10a035c06b0d6d 0xee2010c69d0042) (w 0x16bc1204043816e 0x10241d8417d8bc2 0x8be0a28a1683fb 0x1952120c3f30f05)))) (q (q (q (w 0x1ab2178c209041a 0x162a17dc2f11082 0x9bc2aa8551046e 0x1fac34442378a12) (w 0x1b602a806c874f 0xebe0d385a70485 0xe8a1dcc2bd14f9 0x23c3a743e18722)) (q (w 0x129424188188813 0x2dc54480d68987 0x14f6258834089e7 0x154448888ef0745) (w 0x163e29187228b17 0x162a2d3c5c101b9 0x14de27e85010a6e 0x23d450f85410619))) (q (q (w 0x4ec2ea8a508b17 0xe8a2d4c30f086e 0xda427b45b18a0e 0xea22e0c37d05da) (w 0x28b200cc44b0032 0x8961598847044a 0x2012159c5150d51 0x25cc0dd45c9908e)) (q (w 0x14142a18a1b0442 0xd02110c491094a 0x17543ac86478956 0x1e5648889e48ce3) (w 0x1c92110c2210b15 0x1f407747cf8a2a 0x11b2402c1230242 0x2026267818f065e))))))) (q (q (q (q (q (q (w 0x29a40ac2710dad 0x14144a2481980ee 0x129447a878108d6 0x141c3ca4841891e) (w 0x15642aa84ab115b 0xc3c21b45a98b52 0x234e2aa819f1187 0xe8c4b388c31369)) (q (w 0x16a446985070f2a 0x155447785b08b53 0x93405288c38ab2 0x23561be8a7891a7) (w 0x564009836b00dd 0x13c44778053085a 0xeac1be813b11aa 0x19c64dc86710eb2))) (q (q (w 0x67e0cf89671159 0x245a46ac4fd1365 0xf8248bc3d5128e 0x16c2425c5411096) (w 0x10f62ac8555087a 0x2476186853d12c9 0xf542aa843d11a9 0x1be423b86f691ab)) (q (w 0x25164dc850c9253 0x16424a3c1390cdd 0xfcc21345918b6e 0x7ee0fd8306884f) (w 0x27ba2c8c59105aa 0xeda4b2c621011a 0x1cec30787f9110a 0x18f4319863b0b3a)))) (q (q (q (w 0x5421dbc0b70802 0x5463eb890b033a 0x7841ac85e50651 0x158412d87b308a6) (w 0x10044c982d9017a 0x1e0c1548202817b 0x786455819d86f6 0x1cf439d875d0179)) (q (w 0x14d40cd87c0817b 0xb643cb80bd0c66 0xac40f040bd8802 0x178430784250686) (w 0x1d74453863d0c76 0xb740fd419b8802 0x7ee15d86b683c3 0x80e28c86dd0f02))) (q (q (w 0x261a112c2250681 0x129447a87810a0a 0x80e10188928653 0x94642a82510751) (w 0x7e430789ab09ed 0xd6629a88b90c76 0xd642378a731315 0x19b4186813d099a)) (q (w 0x1a6c3b4894504a2 0x141c28284fd094a 0x1e0414d88f50a82 0xd62229c5190802) (w 0x1d742ad84bd0286 0x11e41acc5350c66 0xa6c25284c30d82 0x114c28c84010f02))))) (q (q (q (q (w 0xd66200835888a7 0x262c4a284c914e5 0x944186835908de 0x141c2a0829b08a6) (w 0x23d43c084fd0a0a 0x80e4498203094a 0x1bca1acc21b0375 0x23445042038406)) (q (w 0x23605b858d01ae 0x114e42f82bb0ba5 0x1b2a261c1390e91 0x130c34245e5816e) (w 0x2dc32b46858cd6 0x85a32bc0d70c42 0x100c34286570296 0x106c090440384e2))) (q (q (w 0x12e409581e70676 0x274418a82170376 0x27420180ef024e 0x157c1668a13010a) (w 0x18f4319859d0eba 0x150442f87690a6a 0x15642aa85070a86 0xacc23d8533075a)) (q (w 0x174c10184530802 0x136c1bb85ec8257 0x1f3c0c3c309030e 0x178421283431156) (w 0x100431d860f0c7a 0x11ec29a86330eba 0x19b43b488fc8837 0xac42f64453827a)))) (q (q (q (w 0x2202067c343019e 0x6c42f381b30b46 0x963d983b1004a 0xbfc3e787ed019e) (w 0x1094455855f0eea 0x17842a4841b03c2 0x18ec307863d0b5e 0x1004453873b0566)) (q (w 0x11ec29a86330eba 0x4ae101812b0286 0x6c636e82bb1421 0x2e43f9800d0041) (w 0x1cec30780db0986 0x18cc31d87fd0b3a 0x2dc12a84010c7a 0x193426c87a0801b))) (q (q (w 0x3429a83b10faa 0x29ac20086ad016e 0x146434d87690cda 0x861db8814801b) (w 0x205420080b702a1 0x1da433e80210a6a 0x80c00685190d86 0x284c04284028043)) (q (w 0xb3437b806b0ed2 0x155428387ed0abe 0x18f4319859d0eba 0x3401084810a6a) (w 0x10041018533075a 0x4cc0e0400d8362 0x1a5433e86650043 0x49c09881390282)))))) (q (q (q (q (q (w 0x5462d885548267 0x1a0c33680210ca9 0x49c09881390282 0x50410b86628043) (w 0x49c3f6855f059a 0x4c6200875d00d6 0x1da4138890b128d 0x120429a86330262)) (q (w 0x4ac10181330042 0x3636e800d0362 0xd0c15888ab0bd9 0x18cc31d875d0c1e) (w 0x18c429a81ff13f2 0x28d2010c4011172 0x4ae09e867d0ed2 0x4c610484811171))) (q (q (w 0x66c33e87690515 0x1ab417e853303c2 0x18cc31e85e10406 0x34095800d0a6a) (w 0x4ae101883b0406 0x1fb433689910b6d 0x1a6c0c38a1d0ed2 0x109428c837309ae)) (q (w 0x1cec31e85e10686 0x18e431586330eba 0x100429a863b0c1e 0x92099c83b08a6) (w 0xdcc26b80cf0b5a 0x7843cb842505b2 0x178410485490262 0x18ec307863d0b5e)))) (q (q (q (w 0x229c39d86390c56 0x120429a86330eba 0x4ac09981430802 0x2a0a006c203001a) (w 0x1fa2012c00d0576 0x82414d86ab116e 0x80c38e80250dc6 0x2a0a012c00d0d4e)) (q (w 0x3401286790ed2 0x52c32f80da804b 0x344e0412b824e 0x18e431585ac8267) (w 0x2440485350e36 0x274052850d0682 0x12cc25884fd0a82 0x1554435888f093e))) (q (q (w 0x9720a0c6bd0ab2 0x1a3c0958315059a 0x16743fe80b70176 0x14d4319873b0c7a) (w 0x14640a081f9141a 0x1c7435586a70266 0x3437180250406 0x1aac28c81408257)) (q (w 0x1c740958209004a 0x4cc00686a70406 0x28c18985ca801b 0xc1410282ce804b) (w 0x7744f0412b8612 0x13543ad819b05ba 0x1d7431e85e1075a 0x109a099c13d0c66))))) (q (q (q (q (w 0x17ac1fb414186ea 0x264c4b2837a830f 0xd0c21288ab0672 0x66e20081390562) (w 0x107c006856d0ba5 0x8164d385568363 0x9761ba83f30841 0x15ea145c03f10e5)) (q (w 0x26dc36942cf807e 0x108c15888ab011a 0x97428a86e50272 0x18f42ce85490336) (w 0x183c319875d0e76 0x100423d85350c76 0x9763ae88aa811b 0xbfe31d860f0c66))) (q (q (w 0x1c8a012c2bf0049 0x19ec012806b13e6 0x18cc28a87250dca 0x6c4046847b0a6a) (w 0x100420f800d0566 0x2361038040804b 0x232a0d8c0a310c1 0x1d7430781e10562)) (q (w 0x18ec17f82a90bc2 0x14d4010863d0c66 0x66a010c13d0802 0x176c39d875d0b2e) (w 0xb4c16e819d0bae 0x10941bd82070f2e 0x66e0a184010562 0xec426389ef0c49)))) (q (q (q (w 0x1d740f0828b0ab6 0x18242f0859d0e76 0x50c200819b0c26 0x22fa0cdc02108f2) (w 0x100421288ab06a6 0x1cec3ae8a00833b 0x66c200819d0c12 0x19820cec1430337)) (q (w 0x226c0a2815d011a 0x1afc05182c50362 0x14d431e85af0a32 0x178c34882fd0a66) (w 0x9426a819d0cf6 0x22046c5150566 0xb6c0dd819102de 0x42c07080df04de))) (q (q (w 0x8c442c8105021a 0x6c4369889b0a5e 0x1ac05e80a3058a 0x67433d808d0796) (w 0x14cc0a185e30d22 0x135401282fd0566 0x7fc184408d8a2a 0x11e40f181058552)) (q (w 0x17843ae86350a6a 0xd0c30986090c16 0x43619b8401027a 0x14bc1188a770c05) (w 0x1b4c34881bd0152 0x2f43f581e30762 0x11bc1e58479058a 0x18d428c85350d7e)))))))) (q (q (q (q (q (q (q (w 0x1824305873b0eba 0x43433d81430686 0x1354200808d066e 0x15e428a80250566) (w 0x34299802505fa 0x15b436e4025883e 0x2dc13886ca811b 0x1b0205ec6f700d6)) (q (w 0x10044f9416f8a32 0x67405e83b0833b 0x15b439d86f90802 0x14d4319841f001a) (w 0x67612a8288817b 0x20ea05ec0bd0db9 0x6c620f800d0ada 0x1a7c240808d0dd1))) (q (q (w 0x107c00680bd0362 0xfec1f58422811b 0x860108132817b 0xce41bd89ef0ff1) (w 0x1674356828b13da 0xd0c21280bd0c7a 0x18ec30786330e76 0x183c1a180210a6a)) (q (w 0x100404685350c76 0x107c0068533149e 0x155a010c08d05fa 0xb1444580bd8a0e) (w 0x14640d8c6b70267 0x14cc1d683db0ce6 0x14cc2bc84a5083e 0xbf4012841f001a)))) (q (q (q (w 0x2340a1808d0042 0x19cc086819a8043 0x135404686a10286 0xf6c099806a821b) (w 0x43429983ad1316 0x84012841f094a 0x107c00685330af2 0x21ba010c08d05fa)) (q (w 0x96212842307d6 0x2902046c4bf06ed 0x17b409585b705aa 0x4ae13986ca821b) (w 0x244a086c1410219 0x2242c24133816e 0x145439140898126 0x6f613d86e48337))) (q (q (w 0x2844010827b0db9 0x78c51886ca83c7 0x841398a1083c7 0x1334468402183c6) (w 0x141c3ca842b09f2 0xd020f1c21909f6 0xc540f984f906fa 0x8642a084fb03c6)) (q (w 0x251436e82bb0f0e 0x84502820310be 0xbf4299828883c7 0x78e299849903c6) (w 0x2812101c17f0f49 0x1a9c23f86d10f56 0x36010871b001a 0x53c00c8a2b0619))))) (q (q (q (q (w 0x2ec34486b5057a 0x156429a86330e76 0x141c4c585410a0a 0x15ac0f184a503e2) (w 0x1b7205dc6b3001a 0x156405d82b38576 0x340f184a50ad6 0x170452884328177)) (q (w 0x258c3ba81f907f2 0x18cc09385e10eba 0xb6429a86310c7a 0x15042b585590536) (w 0x262c35984a503e2 0xb5605d800d03c6 0x18c40fc81270b81 0x17842b582d912c6))) (q (q (w 0xc3436585350c7a 0x262c05d82d504a2 0x7c414d85070a82 0x1294006856b0ab2) (w 0x84379400d83c6 0xc341be82248177 0x15ac15e80190632 0x141c2828979094a)) (q (w 0x217c36e8a330a82 0x9c42e941e38176 0x25e20f8c00d03c6 0x2ec0f181f10566) (w 0xc24103865a83c7 0x1a245158127029a 0x15044bc829b061a 0x73400c41f19466)))) (q (q (q (w 0x1fac35081f10033 0x25e451985050a0e 0x17843ae885f094a 0x2ec29a863d0c66) (w 0x13da0e6c1e31316 0xbcc28484cd03ca 0x26e43418905128a 0xc74186837d03e2)) (q (w 0x141c2a082510fd6 0x224c25289791466 0x18f431985e10eba 0x262c0f181cd0a6a) (w 0x3605d856b001a 0x137424f83b90ab1 0x27d41fc843306e2 0x12fc3288689029e))) (q (q (w 0x18e439d862b0df2 0x1b7441d85350c66 0x3424d885f02de 0x1b720e6c0bb0a66) (w 0x2ec0e681e38ade 0xb340ab8a84839b 0x12fc2d6855d108a 0x156424f86f90d42)) (q (w 0x18ac319875d0576 0x2ec0e685350c72 0x1b7437b800d1076 0x69a0abc0bb03c6) (w 0x70c1bc830900ce 0x16d430e85f9038a 0x16b44b6834506aa 0x1cec3ae862b06ee)))))) (q (q (q (q (q (w 0x18cc31c85e10b5e 0x12fc10485350c7a 0x224c21d86a10df2 0x3441d80210a92) (w 0x9ba006c6f702ae 0x6f435f4067818a 0x55e00685190a2a 0x248a0dec90d12a1)) (q (w 0x1ff405b82d91406 0x70e319875d0c7a 0x1454369827310b9 0x55c00685350386) (w 0x884519415788e6 0x9ec35b41c58ad6 0x3428c86dd039b 0x4ae09586b683c7))) (q (q (w 0x3429a85190386 0x2ec0e2847503c6 0x66c0abc00d02ae 0x2dc13986d48337) (w 0x55c13d816e8387 0x154c36a41e3801a 0x146436081c304e6 0x1b9c29a863d0ffa)) (q (w 0x70e0ab800d03c6 0x70c0cd81c508e9 0x8400681570e36 0x861058040801b) (w 0x94a020c06b0019 0x6720abc55710c6 0x241416d419b8a66 0x4dc43a419d8d06)))) (q (q (q (w 0x155a0e1c6730df2 0x19a0abc1570696 0x6e44a240678322 0x78e2218252838b) (w 0xbf40cd41f18aae 0x7e618e844a8337 0x241a088090a19 0x27405284b10966)) (q (w 0x223c2ac84fd0a82 0x1b742b782bb12c2 0x3444984390082 0x13d4403420b8176) (w 0x10e45198483094a 0x5cc0fc42218ad6 0x20ec45b81c283f3 0x1a8414d87c50442))) (q (q (w 0x241413741c3858a 0x5cc0d082f302f2 0x886118815d02e2 0x2418380a91165) (w 0x27405281370bd2 0x22f444d8673010a 0x17842ce85af0442 0x8242f1863d0d12)) (q (w 0x25e441d86f90a6a 0x1b2c29782310386 0xbf402086a10336 0x224c00685330416) (w 0x7a40d740bb8176 0x1ffc0dd88330e8e 0x140c11a82330012 0x175c4ac86728337))))) (q (q (q (q (w 0xb64543829b058a 0x66c0c0812b03e2 0x9ec11f86dd132e 0x257c2438a1b02d6) (w 0x224c21c80bb0082 0x1cfc365400d801a 0x28c339813704e6 0x9ec36e800d010a)) (q (w 0x14fa006c0bb0082 0x2dc1da40418a6e 0x4ae4f186ca8177 0x229413e82750dba) (w 0x1bdc379800d0df6 0x66e00686fa8303 0x14dc31186711365 0x66c1ea827d11a6))) (q (q (w 0x70e0c088a50ed2 0x6040e185670df5 0x16dc1824181801a 0xfc405c41c383c2) (w 0x4f420081c30002 0x70e518869c8173 0x36c011828b0171 0x2dc05d85d70b26)) (q (w 0x1b2c09e82d91216 0x9d43b481c30ce6 0x1bcc2b2818100d6 0x233c36540238336) (w 0x1a7205cc6f90412 0x143c0ab40bb85b2 0x14ec44583ab0a0e 0x1a820abc0a3058a)))) (q (q (q (w 0x60403582750172 0x8e0cd80230de6 0x1ac05cc27d0db9 0x8e0c0819b0046) (w 0xf5405888d300d5 0x66c01181810ace 0x2c626488488047 0x237a0c0c30d06b9)) (q (w 0xdc0c941c38412 0x20820c9c46508c6 0x3aa0f8c4fd0a06 0x42c03e828f01ee) (w 0xe32085c55501ef 0x82e19e833f0baa 0x28cc43d42218e12 0xcf419f8221071a))) (q (q (w 0x10c40a6842d0a82 0x2724290870e8443 0xcfc1c68a3309de 0x8962a08551067a) (w 0x1bfa128c62f09c1 0x89427789c90416 0x154419e833f071a 0x82c37742258a82)) (q (w 0x10b411082250116 0x18fa045c431029a 0xcfc1c6820b1466 0x5340458541067a) (w 0xcd2045c42d0862 0x3dc07583c5000e 0x1e7207bc555051e 0x82e2a0843112ae))))))) (q (q (q (q (q (q (w 0x25da110c26d08c9 0xcfc07b852d0216 0x1e7404584310a82 0x3de3ee86f10416) (w 0x1b82085c30f0aa9 0x1e2105c6df001a 0xe441d283e7051e 0x15042aa86ef0a82)) (q (w 0x1e607b808b0862 0x194a045c5190d75 0x196207bc13f025e 0x3de07b8687025a) (w 0x254a096c03704dd 0x22bc0dd42258a82 0xcd44aa82b385d2 0x1f4074807f079a))) (q (q (w 0x53c0aa8225000e 0x1504298879d067e 0xb562b7840d072a 0x12b415ec2bd0ab1) (w 0x1fc1e683350566 0x894003807d01d2 0x14c419e833f071a 0xacc19a407d872a)) (q (w 0xcfc00380e900fe 0x3ac14788a280ff 0xef44e282e900fe 0x24642a08531067a) (w 0x1e7403c843300fa 0x254a03ec40d0ade 0x150403e83cd0186 0x10341ca85310f3a)))) (q (q (q (w 0x88c532407d8ade 0xa1c4bd407f80b6 0x1fc1c682970b3e 0x48c1e68031066a) (w 0xcfc07382ef0192 0xc61ca8531067a 0x1504018891f00f9 0x10342b784330f3a)) (q (w 0x1f7435d403185aa 0x146438a407d8d72 0x1f203fc7870d76 0x1fa03ec00d0a32) (w 0xc42b7854104ee 0x1f413b86fa80ff 0x1504018878700fe 0x3436240318ade))) (q (q (w 0x1c2203ec6b90f22 0x1f428c807f84ee 0x66a03ec2fd04aa 0x1f6138807d04ee) (w 0x1aec073c5230e1d 0xf3c1f18a8081d3 0xf3c2d440eb871e 0x9c44b880e90ade)) (q (w 0xc3c2ac40e980fa 0x9c44e9807e8447 0x2304208891c80ff 0x8961c783cf07c6) (w 0x89413b808b0e2a 0x3a403f856f0062 0x1562018c07d04e2 0x9c4531407d8962))))) (q (q (q (q (w 0x10ca03fc03104ee 0x2924236408b8826 0x4a434440e98872 0x145c03f41298ce6) (w 0xd6c1a040318062 0x8963b2855c80ff 0x10d2143c5170db1 0x1494384428f8822)) (q (w 0xace2068078852f 0x154416ac4fd10e1 0x33600180cc85b7 0xba620284c10ac1) (w 0x1562177c2d90b11 0x121423142ff8af2 0x8aa182c5270872 0xe8a189c1b70372))) (q (q (w 0x28c3c54337861a 0x76e0ed825a8673 0x1b321a2c57110d1 0x82a1a9c6cf0fba) (w 0x187c25143558a2e 0x121422443778b72 0xdee104864486f3 0x1a921dbc13f0fc1)) (q (w 0x121451143b984ae 0xf2e1568630877b 0x112a112c2250a69 0xd6c19a43e78962) (w 0xfee25f88de87ef 0x100e0a182090b31 0xef220dc5771261 0x3f421b43bd8a4e)))) (q (q (q (w 0x3f44614421936a 0x188c0cf80a7086e 0x10d652b8332884f 0x20fa229c3cf084d) (w 0xf4c1e144798192 0x7bc268447b8a52 0x299a0f7c46908c6 0xf541d1447f8ffa)) (q (w 0x12e620889368947 0xd02260c40d126d 0x10e4195851107ca 0x1124241896a8987) (w 0x5cc0fc82711136 0x131e21c8273063a 0x13364c783930529 0x1c5226bc51d0e65))) (q (q (w 0x252a26cc6eb0bc6 0x25241d244db87aa 0x138619580b089bb 0x6d40e381d109a5) (w 0x7462538444838f 0x105c4bb44a7891e 0x13be0da84d089a7 0x14b423183690785)) (q (w 0xd941b483c489eb 0xce01988dc8a6f 0x156e296832b0fe1 0x1d6037811300e9) (w 0x125424688fb084d 0xa1414185670fbe 0x15bc2d4411387c6 0x9bc0d68048850b)))))) (q (q (q (q (q (w 0xbe4003806500de 0x3ac4eb81590392 0x10dc2a180fd0592 0xe942a88559118a) (w 0xd1c19d83e311de 0x104c1ae8795069a 0xa140898531078e 0x10344bb40eb871e)) (q (w 0x6b61be89328227 0xc32164c43906f1 0xb6432242f9882e 0x1960fa806486f3) (w 0x7d60bf847f04bd 0x2220bc5651081 0x11fe47180c70182 0x2062053c003014d))) (q (q (w 0x3ac26d84530136 0x26e1e9856707c6 0x1de2075c79b08ad 0x1eea229c12f05be) (w 0xa5222bc5310192 0xdc21a40818102 0x121421c830508ca 0xdc3f144358a4e)) (q (w 0x14422aec46308ca 0x1dc03d83c707be 0x10e4296838f074a 0x138629684e080f7) (w 0x157e06485310799 0xf0a032c36d00c9 0xdb629483d1071e 0xf0e2ab84e70aa9)))) (q (q (q (w 0x15ee20382df0ac1 0x17222c2c33b12f9 0x120c27045998ada 0x11e60a2847889c3) (w 0x167e21c848713b1 0x14d22d1c3311235 0x2843aa45a98eca 0x24e43db892c8b5b)) (q (w 0x16d62c283208b63 0x29a041c0e50105 0xb6448a40a7800e 0x16e6545853481cb) (w 0x22a22e0c05500e1 0x16c418045c9863a 0x172e1c783d11222 0x286a2e9c1f309a1))) (q (q (w 0xc7a2f3c439090e 0x19da2f4c017069a 0x9b42c345eb811e 0x10e40b88a368b0f) (w 0x180e0f9826e8bf3 0x182e297818d103a 0x1c21c89a50be1 0x92c51b461d872e)) (q (w 0x141c00284390532 0x119214cc3970726 0x14bc14c82670c3a 0x30c19942998872) (w 0x119413783650c3b 0x144414980070be2 0x14bc21c82310532 0x188e12789a08c3f))))) (q (q (q (q (w 0xa5430f8587013a 0xa5621c852f0532 0x754129809d0bf1 0x6340dd8171088e) (w 0xa5400282310872 0x111c25485d28533 0x182c13781bb049e 0xd9414a823100ee)) (q (w 0x10e414c84650be2 0x75412940778a5e 0x20e22c3c171088e 0x20a439945f98a26) (w 0x6ec30e860a8c3f 0x11941b280770b0e 0x1c14a82990be2 0x1de11884390a5e))) (q (q (w 0x94c0dd83991085 0xccc4d084a9067e 0xa560018173088e 0x13443e28a770785) (w 0x119401a832f0c16 0x8c429781910be2 0x1dc0048439133a 0xf0e0a183ee8533)) (q (w 0x1c24375871f0802 0x1c521f7c2710a26 0x17c21f7c3ef0a26 0x63440e84cf0666) (w 0x5cc4d082530f8a 0x8c421c82990006 0xfbe1f7861f0533 0x94c25d82b70375)))) (q (q (q (w 0x111c4d0831b0b0e 0x240b982950892 0x1194231881d0322 0x1dc11884390a5e) (w 0x5c44d08586852b 0x10b2254c2310872 0xc7c22284e709d2 0x14441cc83dd067a)) (q (w 0x9bc1ec83ef0526 0x17c401a881b04ea 0x8c421c852f0322 0x2414a84bd00ee) (w 0x187625481bb00ee 0x14441a083dd0859 0xa4426484e709d2 0x94c1f783d90976))) (q (q (w 0x111c4d082750636 0x6ec30e81730892 0x12f411884390a5e 0xa662548299052a) (w 0x182c2f880350665 0x10e414c818d099e 0xd0214ac2950462 0x14441c8830d03a2)) (q (w 0xccc01a826f0526 0x23fc0dd823108c2 0x14bc14a84390b42 0x5cc00441d18992) (w 0x2214cc1910527 0x64414c83dd8356 0x1dc0e884690533 0x74629782950872)))))))))) (q (w 0xf76004817307b9 0x1dc21c829908c9 0x206a14cc52f052a 0x6442f880350c16) (w 0x1dc118843907ba 0xa640e88299052a 0x3a3 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222652312633348),(6,139102516093015),(12,4787215711311954991283090314657960),(16,10920981455571303825425),(17,1139536064345866327),(18,123323420617480157859676189),(24,139103321989303),(25,609136625549358428175966994583),(32,77380587629361430080979157),(33,100066162040855),(41,108313439338637),(44,4422080338314117699579800034803847),(46,67103020796430335752716433),(48,68009715161149554038136982),(49,557139212270719285252192338054),(50,131402243891334),(51,74357461157846294518292615),(53,139103724535895),(54,62870046294216368882516103),(57,9187550532977523703905),(58,67405289081771194986889352),(59,8560329707621518319763),(60,9445872500154973249752),(61,69823915677937673894011027),(62,1153060608197370044),(63,119860794851527),(64,9076816015442857910427),(65,7932942222692631871635),(68,224853684822022),(69,9445746393866908729503),(70,1720437186975457367),(72,4169428083101386858537),(74,4990064567963310287404147288637573),(77,626472924366137529570195841204),(83,98966516703367),(87,170428664832031),(88,74357830281905344760897734),(92,16711589952),(93,819747495520755752),(94,139104060334268),(102,819742003734659205),(103,58492522465413235740263973022645616669),(106,16980279383),(108,8301899612812734611484),(114,4464580493529634537527),(115,125358687567925),(116,609138438938101360918879723692),(117,1860047126223708198),(120,626466576951970530033482834068),(123,105563720646689),(130,11806208965891655467037),(133,1153060609606557857),(134,58492522465413235592690020433908727837),(135,8228094621026117386380),(136,8227964015537009361036),(137,9076811514592278274198),(138,188022327394359),(148,10604478497),(149,819711763540533313),(150,74356280566225577106915463),(152,4464621008333759127584),(153,10330568524685056933917),(157,1153045214162182304),(160,12987016787980898795549),(168,9445872495206566756540),(171,636377653938335624569996877981),(176,14906410399176231034912),(178,767540355810700743991263117318),(179,9334903781686459678748),(183,126455917781094),(189,170427993677865),(190,8782540869556344792471200375939080),(192,8449622215536330580174),(195,37480131907821365579317276),(201,609138438975003871658447847592),(204,767607451451952784539962834966),(205,139104865656919),(206,571983613073922168831363842078),(207,77380587588826833606058193),(210,89464680084053315413131272),(212,106389641590200916993515552),(213,8560320698775009263749),(214,9187564039927511056591),(216,9335115469570643828788),(217,37478951172067865758367772),(222,544992735355518998),(224,1153060608197116061),(225,4169459609948045778975),(226,1153060609002528949),(227,9445818460808271995045),(230,12953395252),(231,98967322140813),(232,8560329707623598710965),(236,11806353092076122857501),(237,1396149973036703791),(238,210013029539887),(240,1441187618040913952),(241,71637304308265030409142420),(245,1121513960731312182),(247,74357793388417197140459718),(248,9113547359708362563741),(250,4169428083100715655190),(252,8707894651364685815941),(253,139101174472756),(254,188022595969046),(257,3800322046148986871840),(258,626473226597592412882832957588),(261,9335016377178527531072),(267,77380587377136758519234705),(270,106115355779241),(271,102266461036689),(272,74357719601440902302064791),(273,1153060608667033761),(274,66527836307518),(278,1080969475564830864),(279,9334836215053907296401),(283,42540427923871566583874687742927667350),(288,240188478467435059386320781341),(296,11843318662559812943920),(299,1026920227353051177),(300,19647332212727234408218646),(302,1860180166660710432),(322,9335079445721628975297),(323,136351656353846),(325,1261030437799829509),(326,1396149423549374502),(327,77379554463065167384281233),(329,1031423831544316038),(331,136353669906485),(334,122105677168612308198793248),(336,1867988),(344,1585320401255530525),(345,9445872500154771898583),(346,103915996954781),(350,1153060608667033773),(356,1121523316177797284),(359,1261037035473600517),(360,30830006760653594594369542),(362,1130522268155822230),(363,279804976653788186213557182484),(365,77380587570805837959577750),(369,210013029621791),(371,20804198431),(372,1720437186572705854),(373,106115691282591),(374,9335137992517187395744),(375,292766964819165206),(376,756683909819277361),(377,105015642783903),(380,69219231389185426411004063),(381,1080956279209861169),(383,76473708756679523212722364),(384,136903627808916),(386,1121527164602982598),(390,1031444175731146949),(393,1080966726785761424),(403,15090976939997661380612),(404,77380587593332633128935592),(411,8449590689239293116622),(412,1013428127954018461),(417,1585320401457225760),(418,1121528813870391512),(425,1139528367697477686),(426,1139528366354800704),(428,1085469776657350801),(430,123709488275652),(438,1121518367436087494),(443,37480722248663321169739820),(444,4169428067158132711472),(445,4169428067158266970153),(447,9445746397715132317841),(462,1445708812404686877),(467,210017324818497),(471,257509664014224383754369138696),(474,3579060201954503745558),(475,1441187618913329169),(476,8412679167448890220630),(477,105563586043937),(478,75264487748623469882228902),(480,14966907031),(481,4612181467719021535297),(482,999917878962077846),(484,9076770979996205637767),(485,37783396443433098956505117),(494,70126147164364877029589126),(496,120411020501188),(497,123709488275589),(499,9335083949870273822884),(500,4103505915361204218941152709762555478475636777),(502,12987016787981436035104),(504,1544788004341030967),(506,9297861653862831333392),(507,126457864577158),(509,4169428084750654242847),(510,217709812637772),(513,279805884528767029303580983304),(516,3468379728164182794262),(523,1139547611097505960),(525,623997044287584786718045962432),(528,5192923324204753314573764546240661),(531,42540427909027167736247378196963672196),(538,633900564528076347923328843936),(542,77380587557302185970278588),(553,508963387104165919),(554,1612350795918647366),(555,8302034750498370150559),(556,116560447184950),(559,136903760986196),(563,118761551470739),(565,9335174030110768922792),(569,126459139006569),(570,131956831363177),(572,67103315912816914783772817),(573,9187491980683735875782),(575,8523395679932774604932),(592,131956697890928),(593,1121520016569286852),(595,9187564042126802657476),(596,70126220964851421128597677),(599,3320765255821304053764),(602,8449626711987856973988),(604,74357239914028594649227399),(608,74357239927539943622721671),(609,4990044760015396988735327860834459),(610,9445746397715199418525),(611,41875712476804072622985496182511534213),(614,74357276793990548076806291),(617,9076784491345179041942),(619,138555109081173),(620,1117010368217939999),(621,77380587629365827926139028),(622,77380587629365827322159252),(624,1085494519158989007),(625,279807698175895012607363776544),(626,111225344855152482161532969),(631,131957436039341),(633,436896996301996052),(634,574474002033400409435856822470),(637,9335137996365679403184),(639,222653050953734),(644,1130507972356915350),(646,1153060604975890604),(667,1076479072627450006),(670,1139541013222342862),(674,9076816018191838306482),(678,8560320698775210991749),(681,170428664832022),(685,8523409190731657134287),(686,74357719601440902302056625),(687,8191322758108935544991),(689,227053513662486),(701,1720435537305149471),(702,170427993604127),(703,218254266122244),(704,9445602263833211363488),(705,213858904293420),(706,123160269267102),(707,70126147164347284642439316),(708,2398355985748178763798),(709,77380587593330982787858601),(710,1261038134985228295),(711,126459138850869),(712,122113313990048935858929693),(714,118761551274131),(715,3449113),(716,139104395731118),(717,3514649),(718,3547417),(719,1040457422433755271),(721,8523368657784918950023),(722,1337629569448730662),(723,2213847999418753777672),(724,25703686248),(725,3481897),(726,117108525670534),(727,3547433),(728,9187478466036428349572),(729,217707194990636),(730,8412724226536854765700),(731,1819489987679600669),(732,544992733879001110),(734,167681563672652),(736,62870636594538024132509831),(739,5132024103121443089840328007811204),(740,1031442526463230085),(741,136904097587413),(744,2031669),(745,131957436039359),(746,9445872508950864920789),(752,3547457),(753,5839003679),(754,12214525975),(755,1139537714687090857),(756,14228693133),(757,963856087936049173),(758,222657145061452),(759,217709342736460),(761,436896994758410260),(762,51682885484599),(763,1139542110049312935),(764,16644735101),(765,125358553669716),(766,62870636653085369849487502),(767,3449175),(768,108312969494662),(769,74357756274223527499186326),(770,1724914395572043808),(771,495449291163705399),(774,170428463505427),(775,3514721),(776,1116978477548445729),(778,1261054627659644933),(779,1616854395545960510),(780,3481959),(781,4169432591648816554025),(784,1261061224729313297),(785,8560320698774942294165),(788,24764162152),(789,3481969),(790,77380144799408473029337248),(795,9445746396066469306528),(799,15302557817),(800,138553766936697),(801,72845455265533976401526924),(802,4169428067158266970160),(803,1139543212782469326),(808,22951944223),(912,138553498271829),(922,72845455256526777146785932),(923,170980568129567),(924,1157564209166024768),(925,3383639),(926,3383607),(928,279253415614398484),(929,382836208453287967),(930,7564052382712138514580),(933,210014305050686),(934,16913465572),(935,423386195876298772),(936,23019110462),(937,123710025072799),(939,138553766936629),(940,9445872506201884500116),(941,963862685744357416),(942,3383679),(943,1139547611097522392),(944,5838921759),(945,140754468921580),(947,9150310206077084893214),(948,1153060607123431581),(949,29319919527907518755242016),(950,495449291633688608),(951,21542715454),(952,1855536379099480096),(953,9335174030109158318237),(955,4058707070319363227680),(957,2629943),(958,9224480046622218576019),(959,1441187618577842208),(960,1153060609002873020),(962,117110136283270),(963,1153060609606557877),(964,140754468945981),(965,123709488275604),(966,9445746396066468855967),(967,139105066664108),(969,3416373),(970,1026939476592181452),(971,423374103261872160),(972,3088705),(975,126455917625429),(977,959367336615452819),(979,1867829),(980,138555311251631),(982,16711688246),(983,8854901060230755721238),(984,927853684095951003),(986,117661971955765),(988,8080520668986331078804),(990,188573828309086),(991,227055460081734),(993,76171182117838041390874820),(994,139100905971886),(995,34156139369260885760835601),(996,1139531116677685405),(997,9335097462319832735908),(998,188026622500934),(1000,23690199102),(1001,76473782494087081736003741),(1002,3514711),(1004,9335160511064878760114),(1005,29319919527907518889558048),(1006,16979255381),(1007,1153058409375523029),(1010,8560320698774472663204),(1011,972895731307806868),(1013,210012559908895),(1014,210014305050718),(1015,1121523316177813670),(1018,549700692219197856098387468438),(1019,125358554136630),(1021,9076811514592278274246),(1022,3547447),(1024,633901773896662857967342469301),(1025,1474645),(1026,549711270910478344857154977934),(1028,9076838540037728886919),(1029,972895730301067411),(1030,118209782145156),(1031,29058588703),(1032,79172421296209),(1033,139104060465340),(1035,9335097462319832473764),(1036,810733704968315012),(1037,131957435981998),(1039,13577312604388730921008),(1041,8855301943827497287845),(1042,76470978332270053733671060),(1043,126451958226985),(1045,16913170553),(1046,9445872513900143747260),(1047,1080990368634101844),(1048,1612350795985772582),(1049,9076843046387410083975),(1050,77380587521266241387331744),(1051,1067447680156934276),(1054,1116979577060253751),(1055,549700692145356836058130727057),(1056,9445872513350387933352),(1059,139101174472878),(1061,77380587557302186171629781),(1062,9297978754048064987190),(1063,138548934615101),(1064,131949516365865),(1065,1130533264211607716),(1066,9445872506202756776100),(1067,14094069163918753251368),(1069,9445818456959444779215),(1074,53332152926263),(1075,218256749289476),(1076,1153058409979633880),(1077,140754468757692),(1078,210013231210558),(1079,1837530776884428881),(1082,11806425149670160670752),(1083,136354744402004),(1084,968373436358566035),(1086,16644866260),(1087,136354743648309),(1089,436899197338763296),(1091,1720435537305067551),(1092,125358687854678),(1093,972894631594729629),(1094,972894631594729605),(1096,1441187618913255455),(1098,138553767493696),(1099,68916630976868551216070813),(1100,136354743689336),(1101,74960485212607560323203220),(1102,77378373745322217581052063),(1103,544992731664121864),(1106,1867956),(1108,118211795779732),(1110,1130528865292820684),(1112,544992731664138260),(1114,968391031027835037),(1117,74356870862035935812698271),(1123,136353669906533),(1124,3468280653921994932253),(1125,945814603091556729632995000364),(1126,19647184611749197334495236),(1127,436896996973273136),(1128,139105066926284),(1129,77380587534777040806256789),(1130,77380587629359780612186300),(1131,1736805),(1132,136903627808964),(1133,2064485),(1134,609136625549358428175966994566),(1136,255035295425001063863829135382),(1137,8523395679932774531204),(1138,7564011834922329342097),(1139,72845455265533977341075596),(1140,4058707070318423572511),(1141,963857187447693335),(1142,131957436063918),(1143,130307430326404),(1144,131407277514886),(1145,981886983952621719),(1146,1153060609606951141),(1147,131404995559591),(1148,609136020532996765652402487430),(1151,8892375604550803300525),(1152,1085497268072390820),(1153,1121526065091354820),(1154,100615985488004),(1155,9076770979996407218326),(1156,1121527164602982497),(1159,9224480049372071608498),(1160,118761551708293),(1163,77380587629359780612186260),(1166,77380587539281740146843854),(1167,1153060609606557853),(1168,111225344864159680141066285),(1170,4169428061659299364886),(1171,1139548160047816892),(1172,131956831232041),(1173,9076770979996205965462),(1174,1121518367436087446),(1175,1139548161390158012),(1176,1153058409375654104),(1178,1153058409308528856),(1179,9076798002144061571207),(1180,1121518367436087431),(1181,609139043437913678975786860679),(1182,74357461301979076927676551),(1183,1121528813937500375),(1184,75264192600716641195188359),(1185,9335137996365948010660),(1186,1153060609002479790),(1190,1139543212782297220),(1191,74357129229057803783684231),(1196,1441187619047702557),(1197,47833118375967),(1198,138554573168781),(1200,1139548159779283125),(1203,9445872495206566863053),(1204,170430141308983),(1205,1135039063399170237),(1206,111225344864159681416273961),(1207,210014103412791),(1210,11806353092076257116189),(1211,9076798003793396162710),(1212,1139543212245655740),(1213,7932955736241568268438),(1215,8301958157414907936913),(1216,131957436039345),(1218,9445854497302006997205),(1220,423386195876282387),(1223,959366236768223379),(1226,237502095745086),(1227,8560329707623531487365),(1228,508963386433019926),(1229,8449563661043385147557),(1230,9335097462319832539309),(1231,131957435777167),(1232,8560320698774942154901),(1233,8892398122548000759940),(1236,154485075001366),(1238,9335174030110769184956),(1239,9224493560170953719986),(1241,9335174032859749687509),(1242,1153060606586691772),(1244,1153060609002479789),(1245,188022797295635),(1246,138555109965948),(1247,76473745677187062392684628),(1249,123709689569425),(1252,9335174030110970544343),(1253,9482747966750479745108),(1254,1067448230181314708),(1255,67103352950438941372235908),(1261,1116979577060073505),(1262,71335183677961894102401192),(1263,175926222913567),(1264,1441205211435089968),(1265,463924093772111927),(1267,126457663250575),(1268,2140070035821533782020),(1269,210014103412795),(1272,1261055727171272711),(1273,227056735281246),(1275,77380403053828803430875296),(1276,222105711403052),(1277,33551012273072582468943916),(1278,227055661408278),(1279,9335178533710127866013),(1283,74357498236005667501957255),(1284,11363487112520941248532),(1285,11363433064927097757716),(1287,9335183037310225391812),(1288,1474681),(1290,1819489987679658030),(1296,77380144655278989490208928),(1298,74357830281905344559308966),(1299,1013429776953229457),(1300,9335137992516784357521),(1301,9335137992516180377759),(1304,53332152950839),(1305,1139548160853319905),(1308,2064469),(1309,138550679609398),(1310,125359358738517),(1311,74962182511230070920511590),(1313,2031701),(1314,623994323909329235074583462020),(1315,716158662817661060),(1317,9445818456959042035872),(1318,1121524411662205030),(1321,132506252427473),(1324,4990064567963310287404147288637574),(1325,1121523316176773159),(1326,16711688244),(1327,188022998622263),(1328,851279296895164548),(1332,74357793388417197140197542),(1334,68009715161141307633746065),(1335,9335083949870810767524),(1338,1008892084880941089),(1341,1153060609606852813),(1343,819741997962616886),(1350,16711491638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695528,get4 s2695528 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695528 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa5621c807707b9 0xa662978331140d 0xd0415b84c90975 0x180418d8253088e) (w 0x6e21c80090036 0x151400d82930891 0x118c0c684a90376 0x1dc118852f08d2)) (q (w 0x10e40e88299052a 0x28942a784ba8037 0xe540dd8511031a 0xc6c12983410a8a) (w 0x5cc22484471342 0x8c429784a90012 0x10e414c829500ee 0x6e0e8801b0656))) (q (q (w 0x1cba03bc5130e61 0xe543ec41d18a2e 0xd0418d83e68527 0x1214521429582e6) (w 0x144c37643e78036 0x11864b5844a87df 0x12a635088750db9 0x11821f3c3e70ddd)) (q (w 0x1bea230c24b058a 0x168600d84e9890a 0x1c1a26cc4d90d2d 0x3403b41d183a2) (w 0x120c242872f07ce 0x6c24187130036 0xc0c104885680ef 0x18f431985e10eba)))) (q (q (q (w 0xb3417a86fb0a6a 0x11bc0de84d88be3 0x2a41388323090a 0x14bc00d845d04de) (w 0x5341ed41bd8462 0x118407783ab0242 0x6f405f8009063a 0xcfc1b381f7045a)) (q (w 0xf0401a83330676 0x6e42f8826f049a 0x121423782310872 0xf9c138845b090e) (w 0x6c241845d0a5e 0x6f2077c29b00ee 0xcec2638009017e 0x9bc12680350666))) (q (q (w 0x14bc1f384850462 0x6c07787c508ba 0x14d43cc8302837b 0xf2a181c6fb045b) (w 0x1abc358866d026e 0x6f416683030412 0xa6c07782b50f8a 0x6c243848508de)) (q (w 0x144c35840ef80ee 0x82435781bd801a 0xf9c00d8487090a 0xc8c3e6407780ee) (w 0x11bc29a86330e76 0x34c0d343038036 0x213c051825302ba 0xb34183822d0766))))) (q (q (q (q (w 0x1cec0de830304de 0x18f431985e10b5e 0x11bc118800d0a6a 0x6c22e8323090e) (w 0x1dc07783e70a5e 0x1bc400d84850df6 0x1bac10583ee80ef 0x6c242827100ee)) (q (w 0xea203bc3e70736 0x263c26180ef8632 0x1e142e480090186 0xf9c03b8331071e) (w 0x3ba03bc2310a5e 0x9c417f40ef871e 0x151c07682c70966 0xd041b4841901d2))) (q (q (w 0xf341f283cf01de 0x30c4c784cd1016 0x1dc00d84850906 0x10e4118838f0a22) (w 0xda42e940c38a5e 0x6441e6846d12f6 0x1722076c52f0196 0x27406140ef814a)) (q (w 0xe3c07680ef0012 0x6c24182310872 0xb0c12940c380ee 0x63430140ed82e2) (w 0x8c429781bb01d2 0xedc33240ef80ee 0x151a0dec6ad0dd2 0x13341f280ef01da)))) (q (q (q (w 0x1df404e8231131e 0x6f2116c4390a5e 0x1bea0dec5e10952 0x6f431e82c38a6a) (w 0x25b437c41bd81ee 0xf6c0a9843306e2 0x151c2ba83df08ce 0x18e431582910596)) (q (w 0xc0e537834085ff 0x1fac0ce43b38a82 0x1411882ff0d4a 0x18cc3ae82910376) (w 0x1b843288686833b 0xb0c319873b033a 0x12f40dd84cf0766 0x6f403b826d08da))) (q (q (w 0x30c11680bf04e2 0x11bc2418485090e 0x14bc3be82910036 0x1ba0cec24b0872) (w 0x6d40e481d311da 0x1940028049033a 0x10e4297826d08da 0x9c40de800700ee)) (q (w 0x1214243822d017e 0x19600d846f0906 0x2fe12984410751 0x6c1c9823100ca) (w 0xa6c05f4065813a 0x6c1c9823100ca 0xcfc2684065813a 0x240c8846d0a8e)))))) (q (q (q (q (q (w 0x5c412981d503f2 0x10e429781b5036e 0x1dc00d84830462 0xe9c378419d80ca) (w 0x14d406286330eba 0x151c19e84c70012 0x194061846f01de 0x14bc21c82310a22)) (q (w 0x72600d848507de 0x6c0e48291017d 0x14bc21c82310a22 0x10e41188511033a) (w 0xc341d440bf8a5e 0x3b407481bb099e 0x1dc05f85410a86 0x14bc21c82310a22))) (q (q (w 0x131205fc01b09d2 0x25fc0de419d8222 0xeac1ed819d11e6 0x15d44b5895d0692) (w 0x112c181829b0596 0x6761c8830d0496 0x6f628985e30e2d 0x1cec0de86510dc1)) (q (w 0x1a240dec5350c66 0x2406284e90aae 0x6741298173087e 0x3a407781bb099e) (w 0x11bc11884390a5e 0x6c2418487090a 0x141c03280c300ee 0x144c34c40e9817e)))) (q (q (q (w 0x12a20cec68d001a 0x18f42f086f9025e 0x574129829b0a6a 0xb4415586fc8393) (w 0x684378803b001a 0x82443a8307034e 0x178c352403b825e 0x17842d786f90076)) (q (w 0x113c0e485350c7a 0x120c243846f0462 0xfba01dc0c30036 0x30c0ce803b06aa) (w 0x1bf201dc01b09d2 0x19a0e4c00d0a26 0x69438940678a5e 0x5e41f781c90d4a))) (q (q (w 0xcec14a852f04de 0xd3c00f80390722 0x16bc061848702e6 0x240fc85350c7a) (w 0x2fc032823100ce 0x11bc18c84390906 0x6e4268401f8036 0x11b419d8483017f)) (q (w 0x6c03b84390a5e 0x69427780e8834b 0x9c419d801b0906 0x1dc21c852f08da) (w 0x7260b884b4834b 0xbcc00f826d0349 0x724138803b0b42 0x22c200fc4390632))))) (q (q (q (q (w 0xd3c03784d901ee 0x9c4127844b0692 0x2a40628027005a 0x11b405f80ef1302) (w 0x21405280090322 0x1214237852f003e 0x30c03b801b0906 0xc640e4833b00ca)) (q (w 0x8942d0401f8872 0x11b425e846f059a 0x1dc21c852f0322 0x102c3bb402d8036) (w 0x1a5c10482df025e 0xee38a86af0e5e 0xec11282df0339 0x4bc335403b897a))) (q (q (w 0x120c237803a817f 0x1dc21c846d090e 0x19c00d84850186 0x8c42978191005a) (w 0xd540de86868077 0x30c237803b0dd6 0x9c4033801b090a 0x3a2016c231005a)) (q (w 0x9c412984b3056e 0x2940b981f9098e 0x10e400f802d0012 0x19400d84850462) (w 0x26404f80088037 0x1bbc3ee86f0803f 0xee28b86ee805b 0x111200dc01b07cd)))) (q (q (q (w 0x147c38b4065861a 0x1de28f86fc80cf 0x30e38487dd0e29 0x3a640d81b90a8d) (w 0xc4c11581e71009 0x3de25b82bc81df 0x64614589f10afd 0x115a0cec487132d)) (q (w 0x8ec04141a58826 0x5360a68a6c8107 0x23520dec567122d 0x120c05841c98ace) (w 0x74e1ca84c08163 0x22ea0eac56709b5 0xcac27a41e78a62 0x8960a2883e83f3))) (q (q (w 0xca2115c533137d 0x10e41de422d8ada 0x76e17281da8523 0x33a086c13d0219) (w 0x103c26240cf827a 0xaae00d86b6852b 0x1f7438142bd8d96 0xb1408342c38e1e)) (q (w 0x1294429882c8597 0xcbc05842d18ada 0x149c21c84a70682 0xb9628e86ee8163) (w 0x156217fc7dd1471 0x18144b743038ad6 0x24fa189c13705b2 0x28c436e4329891e))))))) (q (q (q (q (q (q (w 0xd562098430869f 0x190a1cac51b0da5 0x289c21b43a78712 0xf4c147c637051e) (w 0x212c48e43b382a6 0xedc5148426876f 0x4ec141852b130a 0x1c141ea85950142)) (q (w 0x159c1d987110fba 0x3438243b382a6 0x54c14743b78fba 0x1c1419c816e851f) (w 0xef61db871102df 0x159c1e0c5170e59 0x1f7438886370797 0xf2c21b43df82a6))) (q (q (w 0xf2e0a983df1386 0x1c441e583d30781 0x12c16543c18fba 0x54c43c8009003e) (w 0x159c1de872c8797 0xf0438283cf051e 0x1140c181ae851f 0xae41d98443043e)) (q (w 0x704425891f0aa2 0x15041f080090392 0x13744e1819f0142 0x10dc3b48a290b2a) (w 0x34396856707aa 0xf04382828f0e22 0xa6c4ad421f82a6 0x247c2aa86930dce)))) (q (q (q (w 0x10c41a08541081e 0x1cb42b383d50276 0x1c443ee8705076e 0x75407e81c8851f) (w 0x1e41a0837d033e 0x159c4b3828f0852 0x1c141db872d07aa 0x163a147c7110fba)) (q (w 0x1da436080fd0392 0xf542b3828f086e 0x1f7438283b70e5a 0x29344c2428f8e22) (w 0x6f428084d50046 0xf5414783a503aa 0xedc382872d0ace 0x1082147c7110fba))) (q (q (w 0xc04208834112ce 0x159c159835d0b96 0x277a15cc28f07a6 0x10b410683f90ede) (w 0x159c25583490e56 0x1fc23d420d85be 0x1fe1a08411085a 0xae438282c50f3d)) (q (w 0x1fe1e9807e8573 0x524373820d0d25 0x141c03f883502aa 0xacc15c892f0ab2) (w 0x87c331856707a6 0x145c0b7407f851e 0x1fe03f872d051e 0x1b1a0b7c4770c35))))) (q (q (q (q (w 0x9d435b420d8eae 0xa3e3948523043f 0x237215cc477103d 0xd262858501090a) (w 0x164c2ce861304b9 0xcec0018a448767 0xede21c81ef11ba 0x7d605b840103e9)) (q (w 0x427f80ab1161 0x167414585e10b22 0xef609b85350c7a 0xf410782e90219) (w 0x427f85bb113e 0x21b40ed85b70b06 0x1ff43ae860f0efe 0xaa405980ab0bc2))) (q (q (w 0x18f4319863b053e 0x50c29a80e50b72 0x16e405983bd05b2 0x3961138358807b) (w 0x175c2ef860f04b9 0x76e0268734821b 0x20da12ec56d1441 0xd9c4f341d783ae)) (q (w 0xd6628b86fe853f 0x27ea1b3c51d0dfd 0xb8c1a18425037e 0x22442bd81dd10da) (w 0x18ec2f0875d0c1e 0x4d43cb863d0c66 0x11b424c413585be 0xdf417684f906c6)))) (q (q (q (w 0x160412e834103e6 0x12ac27e85410432 0x1e044358945038a 0x9ec15d855912c2) (w 0x77629186b6838b 0x7ce0e984b90681 0x97621c848311fd 0xdfa13dc3cf0c6d)) (q (w 0x3ec47342bb882a 0x3ee02d81450242 0x16220a2c56b0859 0x149438142df8286) (w 0xe3c1e7879485c7 0xdf617f86f085db 0x1bba1bfc51f14b9 0x8b21dec5250fbe))) (q (q (w 0xbfc3778023091e 0xf0629286ee845b 0x8b437885730779 0xef643383fc845b) (w 0xdfc37e82810459 0x1e9a116ca5d0df2 0x2974116837f891e 0x1494380422d8df2)) (q (w 0xb9e39b82e687bf 0x1ada1f0c51d0e01 0x9c450843e584e2 0xf9e28b867484e3) (w 0x1c121f7c51f0d6d 0x145c38043fd8a2e 0x61e1a181868817 0xb2422383190975)))))) (q (q (q (q (q (w 0x64a210c4850872 0x109e25d81b509a2 0x10a6215855d09f1 0xc7c223817313b9) (w 0xccc19d87c30976 0x119423181b5031e 0xc22215c4390326 0x28540b0425184a2)) (q (w 0x6c1f7416183c2 0x12ec4ee43098dfa 0x10c603b86b687df 0x121421c899f00e5) (w 0x11061af838a887f 0x1cc220843f00dd 0x10fe20f84850872 0x20440a1878904a1))) (q (q (w 0x208c128c43f05e2 0xb2424f81cf0022 0xbf403984bd1206 0xc2413c801b0b8e) (w 0x942008c439090a 0x111c40b849f0452 0x443008013002e 0x171c29d8507072e)) (q (w 0xcec29b8369079a 0x11a40f7818d04da 0xbf403984bd0a4e 0xa6400d82790612) (w 0x8da008c4850872 0x70c34440178f92 0x14ec00b818d8d42 0x134c0c6401785fa)))) (q (q (q (w 0xd041498265002e 0x174c0da89dd0962 0x4419588f71036 0x10e403984bd0a4e) (w 0x6c13c8309090a 0x6c184806b0de2 0x5e00d88028023 0x1c1a0c6c26d0a6d)) (q (w 0x463658011002e 0x152c3be854d0011 0x7e426881b513ba 0xf443ef8299071e) (w 0x10e4242801b04f2 0x1ac37840178a4e 0x4400b801b0612 0xc24242843900e6))) (q (q (w 0x9e442040118d96 0x1b2c18480110aca 0x8e41cb89ae8023 0x121421c82990c02) (w 0x1eb400886dc802f 0x159c1e982b28023 0x12c41a086f30387 0x73e184832b1206)) (q (w 0x63411bc3d30de5 0x73c234846303de 0x63624284390a4e 0xa4c40d81b507dd) (w 0x9b43f7832b0682 0x121421c852704ca 0x203418d82210036 0x63424284390a4e))))) (q (q (q (q (w 0xa4c0898576839f 0x8e618d83408443 0x6dc2a385670de5 0xe5c1a5851113ba) (w 0xc3411c8009063e 0xa6449a82630442 0x73c0c6801b04ee 0x149c231832b08ca)) (q (w 0x88611b8439090a 0x9461e983d107bd 0x5c0da881b05a9 0x121421c844713ba) (w 0x4bc47440178036 0x25dc26983f90d1e 0x1c7437182090682 0x6d440d42638d4e))) (q (q (w 0x98c2b383ef03de 0x24d429b80170696 0x73c11084bd04a2 0x121421c8527031a) (w 0x4413b801b0d6e 0x147436f40178d96 0x6c2b38430831b 0x1ac2bb41cf926a)) (q (w 0x9dc49a81cf0e1a 0x159c38641cf8036 0x6dc2a3422180d6 0xc243654251935e) (w 0x1c341ea87b484c7 0x9b63ee870c84cb 0x73c131806b04c9 0x4400d86b7002e)))) (q (q (q (w 0x105c03b40118d96 0x1b2c00d86b70022 0xe54008c6cb04f2 0x1b3c1e88458802f) (w 0x73e13f806a8037 0x26d2131c9bb0321 0x754176835d049a 0x1b3c12b86d10ace)) (q (w 0x2a3434e802303ba 0x5c36d80110da6 0x9961c2843683bb 0x7760ee80110fed) (w 0x156c1e2850b0065 0x168a019c32b0822 0x146c3724293818e 0x9d400888a48533))) (q (q (w 0x1ac07341dd83ba 0xb5629086a281cf 0xbb6354851b0d61 0x17ea178c2570d6d) (w 0x146c37a43098a3a 0xf3628d87188637 0xb5a1f7ca3d0e01 0x41a16bc2a7011e)) (q (w 0x73c0114417856a 0x1b6c00883ad06a6 0x1b6c3af801b002e 0x77400886d3002e) (w 0x1adc1e883c0802f 0x5c0ee886904ea 0x1adc00880e68037 0x832073c01704ea)))))))) (q (q (q (q (q (q (q (w 0x6c13a80e70022 0x9d435b851f002e 0x44147401b802e 0x77400d8565002e) (w 0x9d400b40118a3e 0x19d2008c0110d6e 0x1d144cd4017803e 0xad422284470102)) (q (w 0x23fc26584e70376 0x24c200dc4390a4e 0x27412940e78ace 0x1d744b741cf846a) (w 0x150c11d89ae83bb 0x8ee1368700841b 0x75449a88d30505 0xd1400882550ace))) (q (q (w 0x1f74380426d87aa 0x148438042758046 0xb8e29182e2851f 0x1b7a0cfc19f086d) (w 0x15da218c6e105fe 0x1f94164443f89ce 0x113e290868a8883 0xe4448782490aad)) (q (w 0x1f440d442498a82 0x116e518818c88af 0x96222ec0b711d5 0xc4a12cc2d905f6) (w 0xf3437e42ad855a 0x2dc1da889485f7 0x122429c84dd0772 0x9f41b286f300e6)))) (q (q (q (w 0xe3c1d58333063a 0x2444680a50a16 0x119c13f80110646 0xec41f8889480e7) (w 0x95c189c0b70802 0x14e426e82fb05da 0xd2446e827d0912 0x149c44680a50a16)) (q (w 0x1cc13f801104aa 0xee2039c4670012 0x236a176c3bb09e6 0x9d6386871904ea) (w 0x8c18942fb890a 0x1d6c2fa431384ae 0xc4c34f86a50176 0x9fc12a838f05f6))) (q (q (w 0x2ee008827d090a 0x11b41e482ed05f5 0x26d42a381b909a2 0xc84288833b067a) (w 0x214123824d0146 0x4405d83a50746 0x1224039800304fe 0x2ee293827d090a)) (q (w 0xee2176c31b0df9 0x2362176c2ed0046 0xe3c1b682930b6a 0x121413f82ec85f7) (w 0x9d613f848504ea 0x161205dc5390175 0xc8413a836d0526 0xc05d850b0746))))) (q (q (q (q (w 0xee205dc48500e6 0x9f413f8011069e 0xc17d82758de6 0x152c21f429380e6) (w 0x91c12789af088e 0x10e413e8931074a 0x132418680b085db 0x143c1cf81e28163)) (q (w 0xeac12782c883c7 0xadc0f1855685f7 0xe7c2c381bb0aee 0x143c1c880b105f6) (w 0x1fbc0c782ed0a0e 0x9f41498439060a 0x2c603980bb1262 0xe4413a830d05f5))) (q (q (w 0x2c40398331065e 0x2c419882748177 0xbb4232418f80e6 0x2ec0c78439090a) (w 0x149c03980b1006e 0xe94127842080e7 0xc341488391036a 0x10e41ee832f006e)) (q (w 0x39c17d834508ce 0x9442104037890a 0x2c61d2824f048e 0x2ee33b82ad0dc1) (w 0x2ec05b82590db9 0x1d8406c405980b2 0x54c22e82590dc2 0x8a402c80f30292)))) (q (q (q (w 0x2c4287839f0b0e 0x12f40bc842f024e 0x24ec19f880906be 0xdc0f783050fde) (w 0x20cc073827d0dfa 0xf7417d83191282 0x442938439090a 0x1cc1a2827f08ce)) (q (w 0x9f413686fd0636 0xde35b807304fe 0xa3a02cc3e10df9 0xeb435b82d504ae) (w 0x1c6412b86a880e7 0x5260a982648163 0x54e01b84850541 0x10e421580951489))) (q (q (w 0x63e0a9841a812b 0x78e36e8a310de1 0xdc008818f0476 0x39c17286fc831f) (w 0x39e0a98037031e 0x63e0b982390591 0x26bc3d480e90325 0x244e78235072e)) (q (w 0x9540198113031e 0x2504293827f0022 0x6e40c942298872 0xcf44d780e90a8e) (w 0x10e40048a45046a 0x149c0088255076e 0x111c19e84268327 0xefc0c98173031e)))))) (q (q (q (q (q (w 0xedc01989410452 0x95429384390aee 0xce498827f0022 0x1ec407f804b0719) (w 0x64e18486fc831f 0xdc0a980e70066 0x1cc05840338d6e 0x9fc01b86b7075a)) (q (w 0x1adc498856701ce 0x12ba039c1530066 0x2c630a858d07da 0x165c30784050c1a) (w 0x176c2ef87770e7a 0x220c4f084bd0bae 0xb640a182091212 0x1a8437c86ef0de6))) (q (q (w 0x1cc073c0110dba 0x54c49880330ace 0x9f401b86b704fe 0xdc0c940338d6e) (w 0x1a22039c0330ebe 0x139c480817308fe 0xfe44348909080e 0x1620a9c3450de6)) (q (w 0x1d202cc75f068a 0x43c00483f51066 0x66203ac41d0106 0x108c03a88e30152) (w 0x81c3fe859d0c1e 0x15843bb864f0c9a 0x17a436e82d90286 0x1a8c1e186b080eb)))) (q (q (q (w 0x6ec2a280750d3e 0x5cc12782450496 0x13ac27389031202 0x242425e84ed0996) (w 0xd14270815300b2 0x149c244827d0ebe 0x10e4008886904fe 0x93c00d405984ba)) (q (w 0x12f427380bb1202 0x4413e845b1212 0x16437e848910d2 0x1d7c01b86b700e6) (w 0x1d7c37e83e10066 0x6e01b8033068a 0x17fc1308a5b0229 0x25bc327864b0ffa))) (q (q (w 0xce00880b705b2 0xcc07980d90201 0xde1b380110ec2 0xdc05d80330319) (w 0x12f426581bb0102 0x188c12e85270022 0x10e4242801b07ae 0x10a421a40338d6e)) (q (w 0x10e400882550a4e 0xb2201bc571090a 0xc12584471346 0x1bf401b8a590066) (w 0x149c2b8827f1082 0x10e435b801104aa 0xce00d83d7090a 0xde24284390881))))) (q (q (q (q (w 0x9144d780e9076d 0x25419e8399006e 0x10e413f8a59000e 0x149c0088255090a) (w 0x12c41258558806f 0x133c46840598f96 0xb24125850d0aaa 0xdc4ce8059063e)) (q (w 0x4412a8a590006 0x9fc24285270872 0xdc016842a806f 0x954293827f0a76) (w 0x6c24286b70022 0xb600d82370066 0xb400d83d307dd 0x1c3c3ee81928067))) (q (q (w 0x1bbc019802d0a42 0x1b8c1e986e0805b 0xde13f86b68067 0x6c01683d50de5) (w 0x78a016c6b704fa 0xb400886ef07a2 0x1a8202cc01b045a 0x1ce01686b704ae)) (q (w 0x97440084cb0f1d 0x9fc03984391212 0x1f7437c84890aca 0x28e402c802d0d6e) (w 0x2e435b405980b2 0x440168a3100eb 0x20428e845e8103 0x297407340818036)))) (q (q (q (w 0x1354016841f00e6 0xe6c37e87dd00b2 0x7742eb40738102 0x20e30386dc8103) (w 0x50c46786090351 0x100404186dd0ac6 0x1cc22f4083816e 0x16400d80110106)) (q (w 0x1adc13f8a5d005a 0x1ac292845e8037 0x6a016c01b047e 0x148c00d40598a4a) (w 0xe442a0890e80d7 0x1cc29e806480e7 0xe4c1064065847a 0x24c4246828280e7))) (q (q (w 0x6c11f801104aa 0x203c3274083805a 0x2403d830c812b 0x167c0ce807b91b2) (w 0x10e424281f90506 0x159c1108719071e 0x8fc00882550106 0x1c62041c02d0036)) (q (w 0x20c2b48935050a 0x24d437a4083805a 0x19205cc02d0ad2 0x134419981b9000e) (w 0x22003c43903de 0x29a40dd818900e6 0x9542938007099e 0x1d7c00d823f0022))))))) (q (q (q (q (q (q (w 0x179c2428439005a 0x167c03d4007833a 0x674003838f03f2 0x10e424289090506) (w 0x95404180b90dea 0xb400d823f0022 0x1e02c806b0dde 0x6a008c14f06a9)) (q (w 0x8b436e401b8a3e 0x1c00d86fc805b 0x6e2b38078800f 0x1661cb80c1078d) (w 0x1fea032c5670a7d 0x254443406b8a52 0x1e6203813480e7 0x1ada03dc1dd0c65))) (q (q (w 0x28c35b40838672 0x2e620881ac812b 0x48a05dc3830289 0x1ada06cc12501ea) (w 0x28c20b40e7846a 0x15d405e855e8147 0x1ada05ec3d905ee 0x94c35b40e98582)) (q (w 0x27e04f86b681eb 0x1ada04cc0990d6d 0x93435b409d813a 0x29605286b6821f) (w 0x1ada08ac24f0d6d 0x8c435b412584e6 0x51611986b6826b 0x1ada0a9c16b0d6d)))) (q (q (q (w 0x8fc141416b82e2 0x5ce11f817482e3 0x1ada0bac24b0d6d 0xad435b4189858a) (w 0x64e3e286b6831b 0x1ada0ccc88b0d6d 0x22d435b419d90f2 0x6b644d86b68353)) (q (w 0x1ada0dcc8970d6d 0x119c35b41dd8ee6 0x7be2fb86b683c7 0x11aa0fcc7870d6d) (w 0x26e435b4207847e 0x8863b486b6841b 0x1ada114c9ff0d6d 0x8fc00c40f181e2))) (q (q (w 0x8c611f88188033 0x29820abc1570d6d 0x8fc04d4233847e 0x3b607686b68137) (w 0x29a00fc01f0d6d 0xb2c35b40a7847e 0x8de1e586b6846b 0x1ada0e7c1cf0d6d)) (q (w 0x71435b4017802e 0x8e612e86b6838b 0x1ada11dc2490d6d 0x1c38240a38146) (w 0x5ec4f4423d8e12 0x11dc418417b84be 0x8b2122c713047f 0x1c388817f047e))))) (q (q (q (q (w 0xa0435282fd03d6 0x68a11fc5cd0c32 0x91e23b84bf0b4a 0xb4424781c702e5) (w 0x58c01f82470e26 0x1c388817f0016 0x7ac291870f0ad2 0xa043528a5d05fa)) (q (w 0x123c507882c8017 0xa8c11f817a838f 0x282c003871102fe 0x1a9452e82fd03d6) (w 0x5ea005c00b0502 0x1f1c3864249851a 0x59410b80610cba 0x2a405580b3028e))) (q (q (w 0x97c16682e10d1a 0x156424f825b0afa 0x11dc11f8147857e 0x70425887130682) (w 0x1504291870f038e 0x5fc52e85590aaa 0xa0435282fd03d6 0xafc2b480070e22)) (q (w 0x141c22f83a4838f 0x25c2f586ff123e 0x25e2b48a5d010a 0x1c38882070489) (w 0x5fc2e686190d4a 0x7ac52e85230e1e 0x1c4414086a505fa 0xfc0bd423f800e)))) (q (q (q (w 0x5ee0d081a30402 0x59412185c30b56 0x2ac12d829b05c2 0x5fc11f825f0166) (w 0x1c3c103871308ee 0x7ac52e80970a46 0x1a94003871105fa 0x3ac2df41a18502)) (q (w 0x91a075c17f0486 0x3ac1578249007e 0x6ec1a081470cee 0x59425985410a86) (w 0x15642aa84bf05c2 0x1c4c23b81a1136a 0x148c3878569040e 0x2cc055825b012e))) (q (q (w 0x5fc52e823f04be 0x1c38882810d4a 0x2a04bc2fd03d6 0x19dc2f582430536) (w 0xb840b28097038e 0x97c05980ab04b6 0x1a940bf8a5d047e 0x7ac00387110502)) (q (w 0x11dc0bd400b85fa 0x2c2e185ab045a 0xb8405580b302ca 0x297411f825b04be) (w 0x1a9417e81eb02fe 0x19c00387110502 0x4ec1a0400b94ba 0x1a2a033c56f106a)))))) (q (q (q (q (q (w 0x98a04bc00d0fba 0x175c2ed873b0b2e 0x25d408289f88157 0x4f42f685ef0156) (w 0x2ce1f983eb0802 0x27c42bf84ff1311 0xa2c16989f90b66 0xecc4ba810503c2)) (q (w 0x100409e80b3021a 0xac41a188ca8167 0x16741d9875d0c26 0x3ae0f081050b26) (w 0x642043c0871311 0x2ae04380ab01d6 0x1e02075c4bf00f5 0xd72082c1fb0ada))) (q (q (w 0x4f618183e3129a 0xc320a3c7dd0df9 0xf3c1ae892b0226 0x147c0a34113871e) (w 0x81428381b882cb 0x16220bdc189012a 0x2c38a41a1854e 0x68e44487148017)) (q (w 0x1b3a0dcc3eb0481 0x19a2021c04308ba 0xe441a041c78a26 0xd601a812c83d7) (w 0x4b60bc817f147d 0x80606b81791351 0x1efa102c6490fd9 0x41a103c3ff064a)))) (q (q (q (w 0xcd2025c04b013e 0x14a41e9806b03a6 0x762035c007067e 0x6242ac41d3873a) (w 0x1f741ac423f8ad6 0x1406642418736 0x1a8428c812c800b 0x97c0bc81f70422)) (q (w 0x1d042c982cd0e7a 0x12cc2a181bb01ae 0x15642aa843d0392 0xd8c021830f019b) (w 0x954208836b06d2 0x15bc09d814f024e 0x3362b780cc81af 0xc44423820103ed))) (q (q (w 0x95402180cd0616 0xf12021c14f024e 0xd6c02183e30462 0x35c216836106be) (w 0x2142b7813b02aa 0x336283810a8087 0x4ec19d80430f2a 0x3341d240438ade)) (q (w 0x10e2b7813b0086 0x146402183d50df5 0xc3400c40438782 0x28cc28285070a82) (w 0x35401184a512f2 0x21fa00cc0430016 0x15bc14080c30b16 0xb6a00cc0430032))))) (q (q (q (q (w 0x12ac27d84f711e2 0xd04053823112ce 0xacc1d282bf0432 0xe3c1e7813d0b32) (w 0x10c2b7829707c6 0x10c1a040cd8032 0x12ac111843681ab 0xf4c0e18a5301aa)) (q (w 0x14642b78019019a 0x1a5c3b3889c8033 0x1c540118761043a 0x12c42a1815107aa) (w 0x107c2ac8555136a 0x15bc07b851905fa 0xf5448e819e819b 0x10c2b7830f0df6))) (q (q (w 0x33419e85190032 0x1174094874e819b 0x214187878d07f2 0x17440ea83d50036) (w 0xd042a0891f0aaa 0x10c2b7800b019a 0xa1200dc5190032 0x6c1e782b3123a)) (q (w 0x1c2200dc0430ade 0x1f424b40cd8e86 0x14a4140853f061e 0x1d9a03ec56f000e) (w 0x1f2066c127019a 0xbf420f80cd07a6 0x1ac066407d8032 0xbf420f807d0682)))) (q (q (q (w 0xcd416d407d8086 0x21541198003000a 0x20d42588437068e 0xa0429f8341092e) (w 0x1c29483d30386 0x10c2b782550df6 0xe00d807d0032 0xa5c2b783d30021)) (q (w 0xe28c80030036 0xc3ee82410015 0x1a82001c01b0dde 0x8c0d14005839a) (w 0x7342ac84b30017 0x53c03383d5079e 0xc0fc854103f6 0x12c400540118ade))) (q (q (w 0x85c07784150682 0xf5400882eb062a 0x15641108067079e 0x15bc0fc854103f6) (w 0x2e001814f039a 0x53c0058a5d0389 0x732005c0030ade 0x72441e40118006)) (q (w 0x44378800d0046 0x1bbc005800303f6 0x78c0f980088017 0xd741f183cf136a) (w 0x7e427e85070016 0xc0fd856f0dde 0xe0018a5d1486 0x22b2005c00d0c7d))))))))) (q (q (q (q (q (q (q (q (w 0x460a88555136a 0x66167800102c1 0x32c0c582f512f5 0x10e09286a08047) (w 0x19e049803f0b4d 0x1a8203ec1751359 0xc5c0e94037806e 0xc01886ce8127)) (q (w 0x33601780d88197 0x1c7a040c4bf0101 0x54c35040d58a2e 0x47c02a8a4681af) (w 0x4dc05f40d98246 0x50c097868e817f 0x3de0a18a7481df 0x5a085c5170d15))) (q (q (w 0x47e06280178a2e 0xf9a014c02900d9 0xf9a094c677001a 0x144c308412d834a) (w 0x4b4094414f843e 0x4dc07b814f0d02 0x8fa07bc21f0c22 0xcb41b74129895a)) (q (w 0x7c1b884bd00be 0x273427284df0682 0x1f24104849f096e 0x1194155849c80bf) (w 0x87c092874b00fe 0x1414133826b059a 0x141c2af881b0b52 0x3dc0948413036a)))) (q (q (q (w 0x1fe09286a10902 0x1fc2ab862900bd 0x49435081270902 0x17e07b84130312) (w 0xac2fe81cb0179 0x10cc217806d00aa 0x199c4e18237009a 0x104c04187c900be)) (q (w 0x4fc10f812705fa 0x4a40db81b50312 0x254117405f81ee 0x5ea03fc6670186) (w 0x1fa05ec09501da 0x87c02f807f8076 0x4a405e81b5027e 0x74409a812701ee))) (q (q (w 0x3dc09480bd043e 0x25ea02fc135024e 0x1fc0628413019a 0x6d409a80f1003e) (w 0x141424d881680ff 0x1fc3e982ab02d6 0x6d409480bd00be 0x87c0928127026a)) (q (w 0x30a02fc0f7027e 0x1424493407f8076 0x2094030818b0682 0x62403f80950f72) (w 0x1fa030c2f3018a 0x291a030c06102f6 0x8d40d68101002a 0x1fd200ac189003e))))) (q (q (q (q (w 0x31403084130046 0x191a00ac135002a 0x8a411f8a2b0a82 0x49c17e805f002a) (w 0x5607b821f024a 0x27c23c804d01fd 0x324071800900c6 0x12a00fc413033a)) (q (w 0x17e06c822501d2 0x63402580290011 0x17c3a9804f11ce 0xa61c4813504de) (w 0x1340ed81170205 0xe2417a82f3031a 0x13c47381ba80bf 0xa43a981db03e2))) (q (q (w 0x2448280d900aa 0xa602f83890096 0x16c1d3804f0ea5 0xe240c6805b81f6) (w 0x37c04c810080c3 0x17c030802900c7 0x15408d40298cce 0x40404a8017023e)) (q (w 0x3e42e0405f81e6 0x5e0798095002e 0x24062814d0681 0x39400b8107009e) (w 0xe2402f80e301c2 0x40a025c0630096 0x1341138107002e 0x5e1c4804b05e6)))) (q (q (q (w 0x3a40c682f300b5 0x9a408e404b8712 0x12c00b404d8242 0x87c07b813f0052) (w 0x1440514017824e 0x71a025c2f505e6 0x87c0938029002e 0x5e00a813f01ee)) (q (w 0x14041d4830d0e99 0x46403881e504de 0x25fc02580a30222 0x10cc14a8341009e) (w 0x49c15d8095026a 0xbf400a857501ee 0x132014c017043e 0x24071840f00aa))) (q (q (w 0xa41c2818f0682 0x49c04a87a30576 0x87c00b857501ee 0x7a014c2fd002a) (w 0x103c4fb804d00aa 0xf6200fc21f01c6 0xd040a483850116 0x49c15d821f003e)) (q (w 0x5400b857501ee 0x5e014821f05fa 0x5400b81c70ccd 0x50c379813f043e) (w 0x5428989da802b 0x20c0854017843e 0x5c34c80970d1a 0x3bc05f89db025e)))))) (q (q (q (q (q (w 0x1bca00ac21f002a 0xe3c49b800907c6 0x1b3c0068352802f 0xa64298556803f) (w 0x882025c2810d41 0xb6416f404d82ae 0x14624a86a0809f 0x1a8202ac4930d41)) (q (w 0x121c350405b8922 0x18624586a080bf 0x1a82031c2790d41 0x84c3504071842a) (w 0x11e02386a080ff 0x1a82022c0450d41 0x614350408b8306 0x2660b486a0812f))) (q (q (w 0x1a8204fc16d0d41 0x65c0ca40a3835e 0x30e0cb8176817b 0xa22062c19702e5) (w 0x65c24b40cd832e 0x1260cb804881b3 0x2aa06fc19702e1 0x35c22440ab8286)) (q (w 0x2e2071c05b01c3 0x3437740b987a6 0x3a605085b081cb 0x6aa077c8f9120d) (w 0x27e02f8439013e 0x1152078c31d0fcd 0x24b419183f90c2e 0x238207bc529120e)))) (q (q (q (w 0x28400440f98412 0x3ba050c3010b2a 0xac48340ef871e 0x3ee16c81a08057) (w 0xeba013c0270055 0x1912015c03f02c6 0x6207fc20913f2 0x166c2ec81a701a6)) (q (w 0x170c2e287930b56 0x407f815f1412 0x6610484770056 0xae03080971449) (w 0x1b2a030c41110b5 0x1b32069c0030062 0x3fe36f80030062 0xd02062c01d0189))) (q (q (w 0xf3c316827b1496 0x12cc04c84468203 0x40e09c81408133 0x1512083c1ed0179) (w 0xbc083410b828a 0x41e063894e805f 0x11602280470011 0x1bf425288131285)) (q (w 0x762023c46f08e6 0x29c07740818102 0xf4418089110462 0x17c22340a7871e) (w 0x44620c82f881df 0x1bec08bc0070ded 0x250c06284448233 0x31625288f50a0a))))) (q (q (q (q (w 0xfec3d381110d11 0x1c053411b8412 0x123c4e440a78a52 0x159424780c4823b) (w 0x148c04d8718818b 0xdec1bc8a7e823f 0x5bc11e41218412 0x15ac07e8100824b)) (q (w 0xd02093c78b027a 0x15ac05d82b300c2 0x16b42e4800880c3 0x24f404f80088177) (w 0x24f204fc38f0a5a 0xc436c41298a5a 0x10440c0412d8006 0xbc4bd412f881a))) (q (q (w 0xbe14f855f0a1e 0x4fe1e7812f00c1 0xe3c49584d3066d 0x48e01781228283) (w 0xdda040c2a70101 0xf4437741498a46 0x48a0a6c5250df6 0x15429f41238192)) (q (w 0x2840638140829f 0x20436e41518a52 0x1bdc0a8804b0ce6 0x54e37c86fb000e) (w 0x28437a80c701ed 0x204344867302a6 0x1bdc25f807305b2 0x12c36e86f9000e)))) (q (q (q (w 0x1bec03186cb0df6 0x29a040c14d0782 0x534039868902a2 0x1bec00386f7097e) (w 0x3240a040738df2 0x1b7410483fb0d12 0x14a403986cb04ee 0x1be400386f7029a)) (q (w 0xe8a039c6fb0102 0x19cc18080e90236 0x14fc2b486dd05ae 0xe3c03980d90dea) (w 0x1c37b814d0a52 0xf0437c86fb0102 0x504347407380ee 0x1ff42a980af0152))) (q (q (w 0x1b4438d82d9132a 0x53c03180650e72 0x47c294800700aa 0x19402a809a8103) (w 0x20438e409b8a52 0x1941ef40818136 0x204171852900aa 0x1dc37d814d00e6)) (q (w 0xf8c09785b08103 0x95400180de8137 0x1b2c00180768143 0x114c34440a784ee) (w 0x5bc10486cb034a 0x1be437980a70dba 0x1cc1e080070dee 0x1da039c6fb0102))))))) (q (q (q (q (q (q (w 0xf0424783d11392 0x1ce37d80730f4e 0x3ba040c2ff0e11 0x50c20440a78872) (w 0x81c1b98770815f 0x3be040871481d3 0x1baa07bc2d31199 0x27f208dc733025a)) (q (w 0x3c193411f8bca 0x182412180dd004a 0x1ef44f987930b26 0x2b404782a7040a) (w 0x1bdc37c8401015e 0x4ca007c6dd000e 0x4e408f86cb0b26 0x19cc09c800f04ee))) (q (q (w 0x1bcc37d80730de2 0x9603986f0801f 0x3da033c16300cd 0x2b63ed876b016a) (w 0x401f81630805 0x262405a8019053a 0x620084770be6 0x1bec00cc04b0db9)) (q (w 0x37c00d86ca807f 0x940a380ff007e 0x6e28f800f0dfa 0x12e37e80310db9) (w 0x6e007801b0a3e 0x4dc36580b701f5 0xae206ec01b004a 0x82425f808d07d2)))) (q (q (q (w 0xf54425891d06a2 0x1bdc11586ef0dea 0x1d743c9862b1412 0x21d42eb85d90bba) (w 0x159c031892905ae 0x107c00386fd028e 0x14ac09b808f054e 0x1be428f80250df6)) (q (w 0x19cc00d800f01ba 0x1bcc0fa86ca801f 0xfc03986f104ee 0x1be436e81190df6) (w 0x18c51886d48037 0xfe003871b000e 0x1bcc4f180630d95 0x1fc051403f807e))) (q (q (w 0x6a02ac0550382 0x1cc37d86f1007e 0xae41528148807f 0xdd416e82d310ea) (w 0x138c3bb85d70c4e 0x82425f840113fa 0x1fe08b84770286 0x5f4437864f0119)) (q (w 0x2d400080d10112 0x10040a184bf09c6 0x45c03f820908ee 0xfc37d80730de2) (w 0x108a000c6f30036 0x437c401b830e 0x59c0e482848003 0x1bf41ea804b0d92))))) (q (q (q (q (w 0x3c07980190142 0x6637d80010dfa 0xfe00880fd033d 0xe34221804500a9) (w 0x4ec21b8a7b0946 0x22c27e85010ec6 0x7240e0814f01fa 0xf542ca8567007e)) (q (w 0x247201fc1d50b5a 0x72442580fd0276 0x26cc06c83d50ace 0x6417e80df0a56) (w 0x1bf401f81d5000e 0x1bbc37d800f0002 0x147c03986f1028e 0x3e0b787228003))) (q (q (w 0x400cc4d50059 0x297c379403f8df6 0xfc4b485cf0faa 0x14144a14045804a) (w 0x114365404b91ea 0x13f447a8040808b 0x402883d5130a 0x11437786fb0dfa)) (q (w 0x11637d80630a3e 0x11602281650049 0x4022856500ed 0x8b406f40458df6) (w 0x11400084d50df6 0x156416380c480a3 0x425286fb0aca 0x18e1c3834080ab)))) (q (q (q (w 0x21c05980670159 0x10040a182a7015e 0x1bd402a867280cf 0xfc0338523008a) (w 0x9603b8025008a 0x14ac000837f0455 0x941cd86fb00a2 0x1bcc2b889848003)) (q (w 0x403b4025891e 0x628c85250dde 0x1b8201fc1bf1241 0x3fc38540458196) (w 0x116022871680a3 0x44a02ac1290011 0x19e29883e3101a 0x1b6a039c3cf00c1))) (q (q (w 0x82c376401f803e 0x1c64018872880ef 0x14602887008063 0x17203fc2f303cd) (w 0x9c4365405d8832 0x41c00440898dba 0xe3c18685c90222 0x1bc40a386ee8117)) (q (w 0x1b7406986f2811b 0x1b2c03386f4811f 0x39437840678dde 0x2b6228896e8143) (w 0x2be3dc88e50681 0x2d600081890aad 0x3160dd80010215 0x138401580e3061a)))))) (q (q (q (q (q (w 0x429684390472 0x12fc03d85348057 0x1d74056825a80f7 0xa6c0ec85d70e7a) (w 0x11e16c803d008e 0x11c002c0050db9 0x1bdc28280b50ce6 0x16c01589430de6)) (q (w 0x1bf406b813f094a 0x153c487402b8002 0x44404f80e7039e 0x14b421c80a70892) (w 0x19cc01e846f08ea 0x15e417382210d12 0xe3c06b85330de6 0x1bda01ec00105fa))) (q (q (w 0x5c296847500f6 0x1e2c1e7809d025e 0x437c803d083e 0x437e802b000a) (w 0xae0008042800b 0x282002c0050d96 0x1bf4002803d8736 0x66428780f4800b)) (q (w 0x10e00080950312 0x14cc023c2fd0199 0x41436e409f84aa 0x22a050c001013e) (w 0x2540d480f50a06 0x22e00081cf0f92 0x29e4cc83bd13e5 0xe3c18e811100a9)))) (q (q (q (w 0x1b420c838a80ab 0x196c01c81290296 0x188444f800903ae 0x112c4548085014a) (w 0x1bdc21c8a6f00aa 0x4e4081828b014e 0xe3c0e7808b0ce6 0x18ec3078633083e)) (q (w 0x1674173868903f6 0x442885350c7a 0x2bc063805c8073 0x404a819d0176) (w 0x30402e834080db 0xc6422180550476 0x22a202ac0010a5a 0x29c37b8055022a))) (q (q (w 0x19cc09c81030516 0xbac32d814b00da 0xe40ae816b0042 0x1b7417381fb0d12) (w 0x1be42ce85af0c1e 0x27c31e86330c76 0x405088510a6a 0x1bdc29680168043)) (q (w 0xf3c075809d025e 0x1bcc04785350f16 0x28442880210df2 0x5e00080050dfa) (w 0x794029806f02b5 0x2402480bd033a 0x48c017803507ee 0xe3c18e81110abe))))) (q (q (q (q (w 0x1fc17980c90a62 0x3b44548001026a 0x24da010c001026a 0x241c783a10222) (w 0xbe000809d014a 0x64c01781150051 0x27405280090046 0x9c403c86890042)) (q (w 0x14c437984a50112 0x19c29a86cb026a 0xaf4413839b0876 0x437e8005002e) (w 0xdd401f83768043 0x25b40f081310572 0x178400a820913d6 0x18ac319875d0c7a))) (q (q (w 0x425f85350c72 0x8c1f286dc8047 0x209c37b80210df2 0x19c15e86cb0de6) (w 0x141cd843b002e 0xf437e40058002 0x401b4005800a 0x8605280f0802f)) (q (w 0x8e00280170df5 0x1bea014c09b0f15 0xb6407c4005800a 0x87c0a086cb0152) (w 0x1bdc10483fb0d12 0x14a400386dd0df2 0xeec00083d1023a 0x41e8838f0332)))) (q (q (q (w 0xbc01486f2805f 0x8e01186fd000a 0x40118a5d0009 0x15ac02d804a8047) (w 0x6c2014c00101ae 0x43c0e4402f8002 0x1bca01ac001037a 0x1b7401cc6f70256)) (q (w 0xd4003821f14ba 0x1401186f10002 0x8e28980058dfa 0x1bea010c0010041) (w 0xe3c0cc40238046 0x213c10140358002 0x1bdc3798143006a 0x5c00386cb0a92))) (q (q (w 0xd6002802307a2 0xf62a4884f05dd 0x1b5436b884d0241 0x2402c80bf007a) (w 0x44c09780a91272 0x152401a83290106 0x5c2948007000a 0x401183d10042)) (q (w 0x401b80228043 0x8601086f0806b 0x8c01ec00100e9 0x297436440218042) (w 0x140400081988093 0x844328023004a 0x1dec4ac402585b2 0x5fc339884f04c2)))))))) (q (q (q (q (q (q (w 0x152401286f7016e 0x1401a80070042 0xe2002c02305b2 0x8c003800507aa) (w 0x2dc3d740058042 0xb6401180070dee 0x1b2c01a8021000a 0x9652e86e6800b)) (q (w 0x1be200cc0190045 0x2dc00c817f124a 0x9400280350042 0x40028023000e) (w 0x401180050092 0x410f8022800b 0x410f4005800a 0x8600285f88033))) (q (q (w 0x1bba011c0051055 0xd628b8025800a 0x1f402540498df6 0x123c4e5870b00ab) (w 0x19ca02cc001000a 0xa6c0c4844d0126 0x1bf44d684a500fa 0x16e000848f000a)) (q (w 0x16202ac56500a9 0x452e86dd00b6 0x16402a86da80b3 0x4024848f000a) (w 0x9628e802480ab 0x15202cc00114b9 0x49202ac6f9004a 0x401b8533000a)))) (q (q (q (w 0x183417480b080b7 0x1cf43ae85970c1e 0x220c2eb85db0bbe 0x8240a182d90efe) (w 0x154000803700b6 0x51c37840378092 0xde01b86ca80ab 0xde01b803d0091)) (q (w 0x25201ec00101e9 0x404e405b8002 0x19e000810e80bb 0x512036c0010149) (w 0x40c940758002 0x1fe00081dc80f3 0x7ba042c0010365 0x417840898002))) (q (q (w 0x23e000820c8117 0x20a049c0010441 0x402640838002 0x25600080e0809b) (w 0x35a03ec00100f9 0x400a409b8002 0x1c6c00380d48003 0xdc002840a802b)) (q (w 0x159403e804a813b 0x1c04390848f000a 0x27438f8005006e 0x1cca025c0370e3a) (w 0x12c19480290046 0x12c19480208047 0xca406640218046 0x86025802105fa))))) (q (q (q (q (w 0x8f2011c0050119 0x9401140298a3a 0x145c02840218042 0x9601b8023800a) (w 0x135a03ec0210a26 0x1c2401086eb0006 0x12c194800500fa 0x1f600284308097)) (q (w 0x1401a822d01dd 0x1be4010804b00fa 0x1b3419482868043 0x8436886d7000a) (w 0xd4c51d404b806e 0x8400286cd0096 0x560b780148043 0xdc04e80170e3d))) (q (q (w 0x1c0400a80208097 0x5601b804b000a 0x1b8c04e80590e3d 0x8200ac037002a) (w 0x135423a802500f6 0x141fe85130042 0xf2012c0170df6 0xd0201ec1bb00ea)) (q (w 0x11941958097018a 0xf2025c52d08c6 0x28a01ec089012e 0x12c01e8a6903d2) (w 0x5c01a87330132 0xc7c00989a10a5a 0x1404d84470696 0x17c04a802109aa)))) (q (q (q (w 0x5c2fc80250872 0x5bc37b4025800a 0x1b7201ec0250042 0x5401e86fd0006) (w 0x1c0238024807b 0xdc0118047807a 0x1bf400186ea8047 0xf400380470046)) (q (w 0x8e2898015802a 0x94002816f0052 0x1c22012c021002a 0xde36f802980b2) (w 0x8c01b851d0029 0x1c2200ac005004a 0xdf2011c005002e 0x8e01a8023002a))) (q (q (w 0x8f40b780590dbd 0xd41be80050e12 0x1b2c01080150046 0x1bc1c08062800b) (w 0x1400c8048802b 0x8628a8708800b 0x14011c5131131 0xd600286f4804b)) (q (w 0xf637d80378a2a 0x2602e806d0011 0x1094183806901b5 0x158c3e885d70b26) (w 0x30a023c14305b2 0x5c01e401d803a 0x12e00284a08093 0x1bcc02480050115)))))) (q (q (q (q (q (w 0xeb4518807680bb 0xd5c2de405f828e 0x1094107834303fa 0x6fc0ef87d10ea2) (w 0xb640a1804f008e 0x100437588cf0c0e 0x144c02f4047816e 0x1902023c05d008e)) (q (w 0x2e002800b000a 0x11c005802b0db1 0x2264289800b80ba 0x2e00b80050016) (w 0x72023c0050729 0xbc02183ab095a 0x6442f7401d800a 0x50c1a181470036))) (q (q (w 0xbe00289bc8037 0x7fc15480b30ed5 0x16ca021c1430802 0x6a027c2dd05a6) (w 0x1d742cb860f10da 0x175c2ed85df021a 0x21c46485b303c2 0x13c02181430802)) (q (w 0x6e20080ab0086 0x19fc02d83db0039 0xeb4017800d0036 0x34376401d80ba) (w 0x34397404f8dd6 0x174027802f003a 0x84161400b8016 0xeb40a3800b0dfa)))) (q (q (q (w 0x2e012800500ba 0x7602e82550071 0x1b2a010c0190db5 0x2c003801d0032) (w 0x28c4023400b8dba 0x1b6200ec05d0032 0x66c017401f803e 0x14011803980ba)) (q (w 0x11c01d8080808f 0x2e005805900ba 0x50c46784570c0d 0xb64005805d0802) (w 0x21dc02e804f008f 0x16e002805d028e 0xeb402d802b003d 0x6c33f401f80ba))) (q (q (w 0x7c017800d0126 0x2c26a8579009e 0x1740a3887700ba 0x5c006c025000a) (w 0x11c0fa86e68037 0x1c005805d0036 0x6436a401f801a 0x10c0dc876c804b)) (q (w 0x64337402b8802 0x1ddc16e82d30056 0x135402684010412 0x64364402b800a) (w 0x100425f80e90056 0x1426a804d0776 0x8400d8007004a 0x34005805d003e))))) (q (q (q (q (w 0x7c00e86c88043 0x3400c800d0042 0x33c01f8084803b 0x189c16e82d310ea) (w 0x27cc3bb85d70c12 0x824366800101d2 0x20bc238801b0122 0x15436f8703047a)) (q (w 0x135402e8401075a 0x3429980070016 0xb92000c005003a 0xe2000c001003a) (w 0x14011800100b2 0xa2005c00100b2 0x402e81470076 0x1400583090016))) (q (q (w 0x16437240018de6 0x1fc05c83408017 0x9c00a400d80d6 0x56403880570ec6) (w 0x1e4477834d0012 0x1e2c08087950baa 0x20c09e83e306ba 0x142b5838f079e)) (q (w 0x5c0018109118e 0x1cc463401b8dfa 0x5c00d86970826 0x34066401b8dfa) (w 0x5200ec00304aa 0x1d8c01380570436 0x23bc1a6800902b2 0x1e2c080879500f2)))) (q (w 0xe3c09e83e306ba 0xf3c002856b0566 0xc08488d70013 0x437e801b003a) (w 0x3f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,224),(1,139103321989175),(2,229),(3,2040039),(4,626470505961037424706790342812),(5,136904499298368),(6,9335174030110500774045),(7,69521646852100526937923625),(8,9445872501803837989052),(10,72845824204910803681378440),(11,2039848),(12,2039991),(13,596755108945565079418832347176),(14,76473450434696947498934313),(15,72845713290245434153295903),(17,16644866173),(22,16711024704),(24,8412584592953274302560),(25,9187455935386055524416),(26,100),(27,121),(30,248),(32,77380587629361430080979157),(34,1013427572224737344),(36,40),(37,16107864176),(40,954831297166606400),(41,108313439338637),(44,2040001),(48,9335137992517187469527),(50,9335174032859749687512),(51,1548437),(57,9335137992517187461333),(70,14363033724),(71,140754468872365),(73,140754468642973),(102,136352328237097),(108,1080992019110461481),(141,1117016410968490048),(147,9335137992516717682845),(150,1139547060267655288),(163,8322211925),(234,9335174029560744943764),(245,117112150016204),(286,116556286443604),(332,125357211492416),(551,116558836572190),(556,116560447184950),(746,9445872508950864920789),(781,4169432591648816554025),(924,1157564209166024768),(940,9445872506201884500116),(1086,16644866260),(1100,136354743689336),(1123,136353669906533),(1131,1736805),(1133,2064485),(1321,132506252427473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695528 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x8637e8009089d 0x84209807311ad 0xd400d801d003e 0x401b86fd0006) (w 0x49c00688c68037 0x764638034801b 0x2400e801908b1 0xbf437e8035001a)) (q (w 0xf4c03040098002 0x242098073003a 0x4b2004c0010dfa 0x6c00486dd00b2) (w 0x1bc400080370dfa 0x2637c80350a36 0x3637e851b0069 0xdac009801502b1))) (q (q (w 0x7ac1908053082a 0xe941d584ab09e2 0x19c21b842d0eb2 0x44020808f14a6) (w 0xf542b880930baa 0xf401a88db000a 0x232009c2fd0002 0xeb401a80130a36)) (q (w 0x2601e802d0012 0xf2009c0590d91 0xdc39740158032 0x19c008401b8012) (w 0x461ea856703aa 0x1400480010036 0x26004804b001a 0x1484366823d0c36)))) (q (q (q (w 0x5c06c8064801b 0x1c00484d50dfa 0x1400083d30a52 0x2400786d28037) (w 0x12428d8005001f 0x6401e801b000e 0x1b4a00cc6f1007a 0x1ca437280310006)) (q (w 0x46a00dc005083e 0x64000801b0a2a 0x145400d401d802e 0x14fa00dc0010032) (w 0x1c019852901b2 0x1bf408d873900b2 0x11426a841f0036 0x400c8009003a))) (q (q (w 0x76289801b800a 0x146c002800b0e4d 0x2e00d801d0032 0xdc3938007001d) (w 0x5c3934007800a 0x146c0038005006e 0x44066400f8dfa 0x14000800909aa)) (q (w 0x3c02482fd0023 0x5c002887d001f 0x1c23e800c8033 0xdc004800f0032) (w 0x400b811a800f 0x140038023006e 0xc0084009802e 0x107c0a386fd00a2))))) (q (w 0x24003800b0002 0x1401b88990003 0x400382988007 0x60018059000a) (w 0x1c00080130db1 0x15006e 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h36 h44 h58 h59 h63 h64 h92 h100 h110
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2695528 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1195,(R u63 Z2388 63),Z3722⟩,⟨(R u65 Z450 65),(R u92 Z1438 92),Z2665,Z3959⟩,⟨(R Z720 u110 110),(R Z1627 u28 28),(R u121 Z2937 121),Z4115⟩,⟨(R Z962 u17 17),Z2047,Z3322,(R Z962 u17 17)⟩⟩,⟨⟨(R u1 Z91 1),Z1221,(R (R Z2456 u44 44) u64 64),Z3821⟩,⟨Z503,Z1504,Z2765,(R (R Z4022 u36 36) u100 100)⟩,⟨Z774,(R (R Z1761 u97 97) u100 100),(R u58 (R u57 Z2954 57) 58),Z4139⟩,⟨(R Z1011 u28 28),Z2158,Z3501,(R Z1011 u28 28)⟩⟩,⟨⟨(R u12 Z158 12),Z1305,Z2583,Z3868⟩,⟨Z551,Z1543,(R u63 Z2814 63),Z4043⟩,⟨(R u12 Z795 12),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3137 121),(R u12 Z795 12)⟩,⟨(R u21 Z1081 21),Z2214,Z3564,(R u21 Z1081 21)⟩⟩,⟨⟨Z346,(R (R Z1366 u28 28) u59 59),Z2639,Z3910⟩,⟨Z647,(R u63 Z1566 63),(R Z2883 u64 64),Z4069⟩,⟨Z896,(R u101 Z1988 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z896⟩,⟨(R u21 Z1142 21),(R u101 Z2317 101),Z3619,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1200,(R u63 Z2394 63),Z3758⟩,⟨(R u12 Z462 12),(R u92 (R Z1445 u76 76) 92),Z2678,(R (R Z3969 u36 36) u100 100)⟩,⟨Z724,(R (R Z1632 u28 28) u64 64),(R u121 Z2941 121),Z4121⟩,⟨Z972,Z2057,Z3333,Z972⟩⟩,⟨⟨(R u65 Z117 65),Z1230,Z2470,Z3828⟩,⟨Z512,Z1514,Z2792,Z4026⟩,⟨(R u12 Z778 12),(R (R Z1788 u33 33) u36 36),(R u121 Z3028 121),Z4146⟩,⟨(R u92 Z1017 92),(R (R Z2168 u110 110) u122 122),Z3510,(R u92 Z1017 92)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1319,(R Z2591 u122 122),Z3882⟩,⟨Z557,Z1547,Z2838,Z4050⟩,⟨Z807,(R u101 Z1934 101),Z3158,Z807⟩,⟨(R u85 Z1104 85),Z2220,Z3572,(R u85 Z1104 85)⟩⟩,⟨⟨Z372,(R u92 Z1373 92),Z2644,Z3916⟩,⟨Z663,Z1580,Z2888,Z4075⟩,⟨Z922,(R u101 Z1998 101),Z3303,Z922⟩,⟨(R u85 Z1159 85),Z2330,Z3651,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1213,Z2413,Z3763⟩,⟨(R u12 Z472 12),(R u85 Z1482 85),Z2686,Z3973⟩,⟨Z757,Z1646,(R (R u121 Z2945 121) u122 122),Z4126⟩,⟨Z982,(R u121 Z2096 121),Z3351,Z982⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1265 121),(R Z2484 u110 110),Z3854⟩,⟨(R u12 Z519 12),Z1525,Z2796,Z4032⟩,⟨(R u12 Z784 12),Z1811,(R u121 Z3041 121),Z4163⟩,⟨(R u21 Z1044 21),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3517,(R u21 Z1044 21)⟩⟩,⟨⟨Z293,Z1331,Z2601,Z3896⟩,⟨(R u12 Z567 12),Z1556,(R (R Z2856 u117 117) u127 127),Z4056⟩,⟨Z817,Z1958,(R (R Z3205 u110 110) u122 122),Z817⟩,⟨(R u85 Z1109 85),Z2252,Z3579,(R u85 Z1109 85)⟩⟩,⟨⟨Z403,(R u92 Z1421 92),Z2648,Z3946⟩,⟨(R Z670 u69 69),Z1587,Z2898,(R (R Z4104 u36 36) u100 100)⟩,⟨Z927,Z2011,Z3307,Z927⟩,⟨(R u85 Z1169 85),Z2342,Z3666,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1217,Z2426,Z3789⟩,⟨Z491,Z1496,(R Z2697 u100 100),Z3979⟩,⟨Z765,Z1755,(R u58 (R u57 Z2950 57) 58),Z4133⟩,⟨Z995,(R Z2112 u97 97),Z3436,Z995⟩⟩,⟨⟨Z141,(R u121 Z1277 121),(R u121 Z2516 121),Z3862⟩,⟨Z528,Z1536,(R Z2802 u117 117),Z4039⟩,⟨(R u12 Z790 12),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u92 Z3096 92),(R u12 Z790 12)⟩,⟨(R u85 Z1066 85),Z2198,Z3525,(R u85 Z1066 85)⟩⟩,⟨⟨Z333,(R (R Z1362 u25 25) u28 28),(R (R Z2618 u49 49) u59 59),Z3903⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u63 Z1560 63),Z2865,Z4062⟩,⟨(R Z824 u76 76),(R u37 Z1970 37),(R (R Z3210 u110 110) u122 122),(R Z824 u76 76)⟩,⟨Z1128,(R (R Z2273 u76 76) u100 100),Z3615,Z1128⟩⟩,⟨⟨(R u65 Z437 65),(R u92 Z1429 92),Z2656,Z3952⟩,⟨Z702,(R Z1603 u127 127),Z2910,(R (R Z4110 u36 36) u100 100)⟩,⟨Z936,(R Z2033 u36 36),(R Z3315 u127 127),Z936⟩,⟨Z1182,Z2382,Z3690,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1196,Z2389,Z3724⟩,⟨Z455,(R u92 (R Z1441 u76 76) 92),Z2674,Z3963⟩,⟨(R Z721 u110 110),(R (R Z1628 u28 28) u64 64),(R u121 Z2938 121),Z4116⟩,⟨Z968,Z2051,Z3325,Z968⟩⟩,⟨⟨(R u1 Z92 1),Z1222,(R (R Z2458 u44 44) u64 64),Z3823⟩,⟨Z504,Z1506,(R Z2778 u53 53),Z4023⟩,⟨Z775,Z1765,(R u58 (R u57 Z2955 57) 58),Z4141⟩,⟨(R Z1013 u28 28),(R (R Z2164 u110 110) u122 122),Z3505,(R Z1013 u28 28)⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z1309 u25 25) u28 28),Z2586,Z3875⟩,⟨Z554,Z1544,(R u63 Z2815 63),Z4046⟩,⟨(R u12 Z796 12),(R u37 Z1907 37),(R u121 Z3138 121),(R u12 Z796 12)⟩,⟨(R u21 Z1083 21),Z2217,Z3568,(R u21 Z1083 21)⟩⟩,⟨⟨(R Z349 u69 69),(R u92 Z1369 92),Z2641,Z3911⟩,⟨Z648,(R u63 Z1569 63),(R Z2884 u64 64),Z4070⟩,⟨Z897,(R u101 Z1995 101),(R u63 (R (R Z3237 u59 59) u61 61) 63),Z897⟩,⟨(R u21 Z1144 21),(R u101 Z2320 101),Z3620,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨Z35,Z1201,(R u63 Z2401 63),Z3760⟩,⟨(R u12 Z463 12),(R u92 (R Z1446 u76 76) 92),Z2680,Z3970⟩,⟨Z751,Z1635,(R u121 Z2942 121),Z4122⟩,⟨Z979,(R Z2058 u100 100),Z3337,Z979⟩⟩,⟨⟨(R u65 Z118 65),Z1231,Z2479,Z3829⟩,⟨(R u12 Z515 12),Z1515,Z2793,Z4027⟩,⟨Z781,Z1808,(R u121 Z3029 121),Z4150⟩,⟨(R u92 Z1020 92),(R (R Z2169 u110 110) u122 122),Z3512,(R u92 Z1020 92)⟩⟩,⟨⟨Z284,(R u92 Z1325 92),(R Z2592 u122 122),Z3883⟩,⟨Z558,Z1550,Z2839,(R (R Z4053 u36 36) u100 100)⟩,⟨Z811,(R u101 Z1937 101),Z3186,Z811⟩,⟨(R u85 Z1106 85),Z2221,Z3575,(R u85 Z1106 85)⟩⟩,⟨⟨Z400,(R u92 Z1374 92),Z2645,Z3940⟩,⟨(R Z665 u69 69),Z1582,Z2893,Z4076⟩,⟨Z924,(R u101 Z1999 101),Z3304,Z924⟩,⟨(R u85 Z1166 85),Z2333,Z3661,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1214,Z2415,Z3764⟩,⟨(R u12 Z473 12),(R u85 Z1488 85),Z2688,Z3974⟩,⟨Z759,(R u92 Z1651 92),(R u58 (R u57 Z2947 57) 58),Z4129⟩,⟨(R Z983 u81 81),(R u121 Z2100 121),Z3432,(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1268 121),(R Z2485 u110 110),Z3858⟩,⟨(R u12 Z520 12),Z1530,Z2797,Z4034⟩,⟨Z786,(R (R Z1813 u97 97) u100 100),Z3052,Z4165⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3521,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1339 u122 122),Z2613,Z3897⟩,⟨(R u12 Z570 12),(R u63 Z1557 63),(R (R Z2858 u117 117) u127 127),Z4057⟩,⟨Z818,(R u37 Z1959 37),(R Z3206 u122 122),Z818⟩,⟨(R u85 Z1110 85),Z2255,Z3602,(R u85 Z1110 85)⟩⟩,⟨⟨Z404,(R u92 Z1422 92),Z2649,(R (R Z3949 u36 36) u100 100)⟩,⟨Z671,Z1591,Z2906,(R (R Z4105 u36 36) u100 100)⟩,⟨Z929,Z2019,Z3308,Z929⟩,⟨(R u85 Z1170 85),Z2344,Z3668,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1218,(R Z2429 u127 127),Z3792⟩,⟨Z492,Z1500,(R Z2698 u100 100),Z4017⟩,⟨Z771,Z1757,(R u58 (R u57 Z2951 57) 58),Z4134⟩,⟨Z996,Z2117,Z3437,Z996⟩⟩,⟨⟨(R u12 Z149 12),(R u121 Z1280 121),Z2541,Z3863⟩,⟨Z531,Z1539,(R Z2803 u117 117),Z4040⟩,⟨Z792,(R u101 Z1889 101),(R u92 Z3097 92),Z792⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2201,Z3545,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z334,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2626,(R (R Z3906 u36 36) u100 100)⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z1561,Z2869,Z4063⟩,⟨(R Z829 u76 76),(R u101 Z1985 101),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z829 u76 76)⟩,⟨(R u21 Z1130 21),(R (R Z2274 u76 76) u100 100),Z3616,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z440 65),(R u92 Z1431 92),Z2658,Z3953⟩,⟨Z705,(R Z1605 u127 127),Z2911,(R (R Z4111 u36 36) u100 100)⟩,⟨Z941,(R Z2034 u36 36),Z3317,Z941⟩,⟨Z1187,Z2383,Z3708,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1197,(R u63 Z2390 63),Z3746⟩,⟨Z459,(R u92 (R Z1443 u76 76) 92),Z2675,Z3965⟩,⟨(R Z722 u110 110),(R (R Z1629 u28 28) u64 64),(R u121 Z2939 121),Z4117⟩,⟨Z969,Z2052,Z3327,Z969⟩⟩,⟨⟨(R u1 Z103 1),Z1223,(R (R Z2460 u44 44) u64 64),Z3825⟩,⟨Z505,Z1511,Z2790,Z4024⟩,⟨Z776,Z1782,(R u58 (R u57 Z2956 57) 58),Z4144⟩,⟨(R Z1014 u28 28),(R (R Z2166 u110 110) u122 122),Z3508,(R Z1014 u28 28)⟩⟩,⟨⟨Z173,(R u92 Z1316 92),(R Z2588 u122 122),Z3880⟩,⟨Z555,Z1545,(R u63 Z2823 63),Z4047⟩,⟨Z805,(R u37 Z1908 37),(R u121 Z3150 121),Z805⟩,⟨(R u21 Z1085 21),Z2218,Z3569,(R u21 Z1085 21)⟩⟩,⟨⟨(R Z352 u69 69),(R u92 Z1370 92),Z2642,Z3914⟩,⟨Z656,(R u63 Z1571 63),(R Z2885 u64 64),Z4071⟩,⟨Z898,(R u101 Z1996 101),Z3301,Z898⟩,⟨(R u85 Z1156 85),(R u101 Z2322 101),Z3645,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1202,Z2409,Z3761⟩,⟨(R u12 Z470 12),(R u21 Z1449 21),Z2682,Z3971⟩,⟨Z753,(R u92 Z1637 92),(R u121 Z2943 121),Z4124⟩,⟨Z980,(R Z2060 u100 100),Z3339,Z980⟩⟩,⟨⟨(R u65 Z125 65),Z1233,(R Z2482 u110 110),Z3830⟩,⟨(R u12 Z516 12),Z1516,Z2794,Z4030⟩,⟨(R u12 Z782 12),Z1809,(R u121 Z3039 121),Z4151⟩,⟨(R u92 Z1023 92),Z2170,Z3514,(R u92 Z1023 92)⟩⟩,⟨⟨Z287,(R u92 Z1326 92),(R Z2593 u122 122),Z3885⟩,⟨(R Z559 u76 76),Z1553,Z2842,Z4054⟩,⟨Z812,(R u101 Z1938 101),Z3188,Z812⟩,⟨(R u85 Z1107 85),Z2222,Z3577,(R u85 Z1107 85)⟩⟩,⟨⟨Z401,(R u92 Z1375 92),Z2646,Z3943⟩,⟨(R Z668 u69 69),Z1584,Z2894,Z4077⟩,⟨Z925,(R u101 Z2000 101),Z3305,Z925⟩,⟨(R u85 Z1167 85),Z2340,Z3663,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1215,Z2417,Z3784⟩,⟨(R u12 Z474 12),(R u85 Z1490 85),Z2691,Z3977⟩,⟨Z763,Z1656,(R u58 (R u57 Z2948 57) 58),Z4130⟩,⟨(R Z985 u81 81),(R u121 Z2102 121),Z3433,(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1271 121),Z2486,Z3860⟩,⟨(R u12 Z521 12),Z1532,Z2798,Z4035⟩,⟨Z787,(R (R Z1814 u97 97) u100 100),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z787⟩,⟨(R u85 Z1060 85),(R (R Z2195 u44 44) u59 59),Z3522,(R u85 Z1060 85)⟩⟩,⟨⟨Z331,Z1341,(R (R Z2615 u49 49) u59 59),Z3900⟩,⟨(R u12 Z576 12),Z1558,Z2859,Z4058⟩,⟨Z819,(R u37 Z1960 37),(R (R Z3207 u110 110) u122 122),Z819⟩,⟨(R u85 Z1111 85),Z2261,Z3613,(R u85 Z1111 85)⟩⟩,⟨⟨Z405,(R u92 Z1424 92),Z2652,Z3950⟩,⟨Z698,Z1596,Z2907,(R (R Z4106 u36 36) u100 100)⟩,⟨(R Z930 u81 81),Z2025,(R Z3312 u127 127),(R Z930 u81 81)⟩,⟨(R u85 Z1171 85),Z2345,Z3670,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1219,(R Z2432 u127 127),Z3816⟩,⟨Z495,Z1501,(R Z2699 u100 100),Z4018⟩,⟨Z772,Z1758,(R u58 (R u57 Z2952 57) 58),Z4137⟩,⟨Z999,(R (R Z2139 u41 41) u44 44),Z3439,Z999⟩⟩,⟨⟨(R u12 Z152 12),(R Z1282 u81 81),Z2579,Z3864⟩,⟨Z532,Z1541,Z2806,Z4041⟩,⟨Z793,(R u101 Z1891 101),(R u92 Z3098 92),Z793⟩,⟨Z1076,Z2205,Z3551,Z1076⟩⟩,⟨⟨Z335,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2630,Z3908⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),(R u63 Z1562 63),(R Z2880 u64 64),(R (R Z4067 u36 36) u100 100)⟩,⟨Z883,(R u101 Z1986 101),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z883⟩,⟨(R u21 Z1131 21),(R u101 Z2313 101),Z3617,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z443 65),(R u92 Z1433 92),Z2660,Z3957⟩,⟨Z709,Z1606,(R u121 Z2935 121),(R (R Z4112 u36 36) u100 100)⟩,⟨Z944,Z2045,Z3318,Z944⟩,⟨Z1191,(R u63 Z2385 63),Z3716,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1199,(R u63 Z2392 63),Z3756⟩,⟨(R u12 Z460 12),(R u92 (R Z1444 u76 76) 92),Z2677,Z3966⟩,⟨(R Z723 u110 110),(R (R Z1631 u28 28) u64 64),(R u121 Z2940 121),Z4120⟩,⟨Z971,Z2053,Z3328,Z971⟩⟩,⟨⟨(R u65 Z116 65),Z1224,(R (R Z2461 u44 44) u64 64),Z3826⟩,⟨(R Z506 u76 76),Z1512,Z2791,Z4025⟩,⟨Z777,Z1785,(R u121 Z3027 121),Z4145⟩,⟨(R Z1015 u28 28),(R Z2167 u122 122),Z3509,(R Z1015 u28 28)⟩⟩,⟨⟨Z179,(R u92 Z1317 92),(R Z2589 u122 122),Z3881⟩,⟨Z556,Z1546,(R Z2829 u53 53),Z4048⟩,⟨Z806,(R u101 Z1932 101),(R (R Z3155 u117 117) u127 127),Z806⟩,⟨(R u85 Z1103 85),Z2219,Z3570,(R u85 Z1103 85)⟩⟩,⟨⟨Z371,(R u92 Z1372 92),Z2643,Z3915⟩,⟨Z660,(R u63 Z1572 63),Z2887,Z4072⟩,⟨(R Z906 u17 17),(R u101 Z1997 101),Z3302,(R Z906 u17 17)⟩,⟨(R u85 Z1158 85),(R Z2325 u110 110),Z3649,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1205,Z2412,Z3762⟩,⟨(R u12 Z471 12),(R u85 Z1481 85),Z2684,Z3972⟩,⟨Z754,(R u92 Z1644 92),(R u121 Z2944 121),Z4125⟩,⟨Z981,(R u121 Z2093 121),Z3341,Z981⟩⟩,⟨⟨(R u65 Z126 65),Z1234,(R Z2483 u110 110),Z3832⟩,⟨(R u12 Z518 12),Z1517,Z2795,Z4031⟩,⟨(R u12 Z783 12),Z1810,(R u121 Z3040 121),Z4162⟩,⟨Z1038,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3515,Z1038⟩⟩,⟨⟨Z288,(R u92 Z1328 92),Z2594,Z3886⟩,⟨(R u12 Z566 12),Z1554,Z2851,Z4055⟩,⟨Z813,(R u101 Z1941 101),Z3193,Z813⟩,⟨(R u85 Z1108 85),Z2250,Z3578,(R u85 Z1108 85)⟩⟩,⟨⟨Z402,Z1393,Z2647,Z3945⟩,⟨(R Z669 u69 69),Z1585,Z2897,(R (R Z4103 u36 36) u100 100)⟩,⟨Z926,Z2009,Z3306,Z926⟩,⟨(R u85 Z1168 85),Z2341,Z3665,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1216,Z2421,Z3787⟩,⟨(R u12 Z475 12),(R u85 Z1493 85),(R Z2696 u100 100),Z3978⟩,⟨Z764,Z1712,(R u58 (R u57 Z2949 57) 58),Z4131⟩,⟨Z989,(R u121 Z2106 121),Z3434,Z989⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1274 121),(R Z2487 u110 110),Z3861⟩,⟨(R u12 Z522 12),Z1533,Z2799,(R (R Z4038 u36 36) u100 100)⟩,⟨(R u12 Z789 12),(R u37 Z1873 37),(R u92 Z3088 92),(R u12 Z789 12)⟩,⟨(R u85 Z1062 85),(R (R Z2196 u41 41) u59 59),Z3524,(R u85 Z1062 85)⟩⟩,⟨⟨Z332,Z1358,(R (R Z2616 u49 49) u59 59),Z3902⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),Z1559,Z2862,Z4061⟩,⟨Z823,(R u37 Z1961 37),(R (R Z3209 u110 110) u122 122),Z823⟩,⟨(R u85 Z1112 85),(R (R Z2271 u76 76) u100 100),Z3614,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z434 65),(R u92 Z1427 92),Z2654,Z3951⟩,⟨Z700,(R Z1601 u127 127),Z2909,(R (R Z4107 u36 36) u100 100)⟩,⟨(R Z932 u81 81),Z2031,(R Z3314 u127 127),(R Z932 u81 81)⟩,⟨Z1180,Z2354,Z3689,Z1180⟩⟩⟩,⟨⟨⟨Z87,Z1220,Z2435,Z3817⟩,⟨Z502,Z1503,Z2753,Z4019⟩,⟨Z773,(R (R Z1760 u97 97) u100 100),(R u58 (R u57 Z2953 57) 58),Z4138⟩,⟨(R Z1010 u28 28),Z2152,Z3488,(R Z1010 u28 28)⟩⟩,⟨⟨(R u12 Z155 12),Z1288,Z2580,Z3866⟩,⟨Z550,Z1542,(R u63 Z2811 63),Z4042⟩,⟨(R u12 Z794 12),(R u101 Z1895 101),(R Z3099 u122 122),(R u12 Z794 12)⟩,⟨(R u21 Z1078 21),Z2211,Z3563,(R u21 Z1078 21)⟩⟩,⟨⟨Z344,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2636,Z3909⟩,⟨Z645,(R u63 Z1563 63),(R Z2881 u64 64),Z4068⟩,⟨Z894,(R u101 Z1987 101),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z894⟩,⟨(R u21 Z1133 21),(R u101 Z2316 101),Z3618,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z449 65),(R u92 Z1435 92),Z2662,Z3958⟩,⟨(R Z719 u110 110),Z1608,(R u121 Z2936 121),Z4114⟩,⟨Z945,Z2046,Z3321,Z945⟩,⟨Z1193,Z2387,Z3719,Z1193⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
