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
private def s2694931 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15771762704) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229436549) (lf 12027664488512300269574) (lf 132507057823917)) (node (node (lf 95118293082253) (lf 1335416) (lf 95118293082253) (lf 95118293082253)) (lf 11611185293) (lf 14966989007) (lf 1024053)) (node (node (lf 5838725143) (lf 15302418532) (lf 5838725143) (lf 5838725143)) (lf 12148170901) (lf 14564384981) (lf 3326235)) (node (lf 105014166282395) (lf 139100905971885) (lf 1153045214162190496) (lf 3424599))) (node (node (node (lf 2483200005) (lf 126454307012636) (lf 2483200005) (lf 2483200005)) (lf 127005875314855) (lf 15638077639) (lf 132507192058063)) (node (node (lf 1187857) (lf 11275272232) (lf 1187857) (lf 1187857)) (lf 16040468655) (lf 12396716465226540220432) (lf 141304224653501)) (node (node (lf 2214780949) (lf 15772319828) (lf 2214780949) (lf 2214780949)) (lf 12819292311) (lf 68725987057749) (lf 3522857)) (node (lf 53328528793617) (lf 4228309039) (lf 1612349146718330950) (lf 3539303))) (node (node (node (lf 2617434119) (lf 125354929586206) (lf 2617434119) (lf 2617434119)) (lf 10920940892388331929608) (lf 1044953874766004360) (lf 13577312605488510795824)) (node (node (lf 12013707411) (lf 105565330604086) (lf 12013707411) (lf 12013707411)) (lf 62126769446953) (lf 132506252353681) (lf 141304157569216)) (node (node (lf 102815008776339) (lf 131956428636256) (lf 102815008776339) (lf 102815008776339)) (lf 12685107355) (lf 6510338127) (lf 3506487)) (node (lf 123705863954577) (lf 12953575585) (lf 62129454243881) (lf 3375481))) (node (node (node (lf 1140924421) (lf 1597603) (lf 1140924421) (lf 1140924421)) (lf 1532079) (lf 7315529805) (lf 2023651)) (node (node (lf 99516339626131) (lf 117660629778496) (lf 99516339626131) (lf 99516339626131)) (lf 106114751733905) (lf 52232641372183) (lf 3383707)) (node (node (lf 85837127537679366701088780) (lf 983147) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 95509714830349899919687724) (lf 1008928926440472734) (lf 3227975)) (node (lf 1351717) (lf 1859779) (lf 16175145129) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 86871887822876) (lf 1597573) (lf 1597573)) (lf 30239724216359) (lf 13893165191) (lf 139104127590573)) (node (node (lf 918828891648401540) (lf 100066832859176) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906218125) (lf 16040714439) (lf 16577781975)) (node (node (lf 47832446984211) (lf 1925315) (lf 47832446984211) (lf 47832446984211)) (lf 12148056213) (lf 1794139) (lf 3490079)) (node (lf 7010483411371519295630) (lf 1564735) (lf 130307497681061) (lf 3277149))) (node (node (node (lf 13221568645) (lf 138548935098396) (lf 13221568645) (lf 13221568645)) (lf 127005338427527) (lf 15638077637) (lf 1080995317913796814)) (node (node (lf 82209907429036952849055752) (lf 12080144436) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16040583343) (lf 132506252353743) (lf 139105000063164)) (node (node (lf 1261025489326342152) (lf 123159664394326) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 12953510069) (lf 68725987057693) (lf 3309867)) (node (lf 6509830173) (lf 106115691405471) (lf 131407277777063) (lf 3342701))) (node (node (node (lf 10134560903) (lf 10604183582) (lf 10134560903) (lf 10134560903)) (lf 11879653543) (lf 1679555) (lf 141303419363561)) (node (node (lf 7748434236364146507923) (lf 117659958689846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 91882494582086001678942224) (lf 14698602707) (lf 3187075)) (node (node (lf 981871590655615122) (lf 15301697636) (lf 981871590655615122) (lf 981871590655615122)) (lf 9224227824150620029082) (lf 6376054863) (lf 3326271)) (node (lf 123708011454621) (lf 17248559293) (lf 66527500738601) (lf 3506553))) (node (node (node (lf 92918464454791) (lf 14362632278) (lf 92918464454791) (lf 92918464454791)) (lf 1053944579064430754) (lf 14027432133) (lf 2056403)) (node (node (lf 117108525670533) (lf 12885778496) (lf 117108525670533) (lf 117108525670533)) (lf 8855301943827497320616) (lf 1540282755446259734) (lf 3440913)) (node (node (lf 103914386186389) (lf 16107110512) (lf 103914386186389) (lf 103914386186389)) (lf 106115557187741) (lf 1585320401457348688) (lf 3195211)) (node (lf 55528894308389) (lf 15369609413) (lf 909419) (lf 10939924496)))) (node (node (node (node (lf 1335443) (lf 100066027552796) (lf 1335443) (lf 1335443)) (lf 56627600613383) (lf 127008023109831) (lf 1957999)) (node (node (lf 113809185431687) (lf 116559507521576) (lf 113809185431687) (lf 113809185431687)) (lf 4228259887) (lf 8781650092566125265038) (lf 25233924200)) (node (node (lf 100615985488019) (lf 1597560) (lf 100615985488019) (lf 100615985488019)) (lf 34638307581975) (lf 14967070875) (lf 3211559)) (node (lf 8191210140627843072142) (lf 35738356211759) (lf 1062977070778040484) (lf 3440993))) (node (node (node (lf 13221666949) (lf 98966650126366) (lf 13221666949) (lf 13221666949)) (lf 8486322021408760414342) (lf 14564335753) (lf 1974385)) (node (node (lf 7674638256168252850316) (lf 123157382692916) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416622121) (lf 16174948557) (lf 25636487230)) (node (node (lf 153933775536136) (lf 15772336214) (lf 153933775536136) (lf 153933775536136)) (lf 12886393012) (lf 105181121517887267174711324) (lf 3326257)) (node (lf 4362346513) (lf 105015911309471) (lf 9076843046387410583718) (lf 3342703))) (node (node (node (lf 11208351879) (lf 12080021539) (lf 11208351879) (lf 11208351879)) (lf 15637749897) (lf 1794255) (lf 132507057660081)) (node (node (lf 5704425491) (lf 12214689846) (lf 5704425491) (lf 5704425491)) (lf 106114751783057) (lf 1744981) (lf 3260675)) (node (node (lf 1286173) (lf 138553766936676) (lf 1286173) (lf 1286173)) (lf 68723839311931) (lf 123710025162959) (lf 3440961)) (node (lf 1008911880453079184) (lf 17248559265) (lf 15638257893) (lf 3391869))) (node (node (node (lf 9731907717) (lf 15302156388) (lf 9731907717) (lf 9731907717)) (lf 4094009381) (lf 15906480269) (lf 1728691)) (node (node (lf 954848892909928580) (lf 138551351017536) (lf 954848892909928580) (lf 954848892909928580)) (lf 12550840499) (lf 135804653068439) (lf 3277079)) (node (lf 720662262378037388) (lf 139100906021021) (lf 1585320401323032608) (lf 3342667)) (node (lf 99517413531813) (lf 15369543813) (lf 2056427) (lf 105562780467216)))) (node (node (node (node (lf 1409359877) (lf 116558702215196) (lf 1409359877) (lf 1409359877)) (lf 100617059377319) (lf 8486466157489704943750) (lf 7584210991)) (node (node (lf 96217938911367) (lf 126455112319016) (lf 96217938911367) (lf 96217938911367)) (lf 7449600047) (lf 62128917192781) (lf 1135045110511911098)) (node (node (lf 118208171532423) (lf 123159530176596) (lf 118208171532423) (lf 118208171532423)) (lf 170427993604118) (lf 53332555817045) (lf 3375401)) (node (lf 53328528793629) (lf 4362592303) (lf 1892455) (lf 3539297))) (node (node (node (lf 1543577607) (lf 13087522846) (lf 1543577607) (lf 1543577607)) (lf 57727112241161) (lf 972891882010476680) (lf 62129856716849)) (node (node (lf 1543675923) (lf 15772057652) (lf 1543675923) (lf 1543675923)) (lf 62125695672361) (lf 132505178579089) (lf 141304224686273)) (node (node (lf 87421711769747) (lf 125359358771296) (lf 87421711769747) (lf 87421711769747)) (lf 1531963) (lf 53332690034719) (lf 3359031)) (node (lf 88521357631633) (lf 1441187619047702576) (lf 62129454243941) (lf 3482023))) (node (node (node (lf 13356032135) (lf 12885426211) (lf 13356032135) (lf 13356032135)) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 9445818464107209818288)) (node (node (lf 3556941829) (lf 138550679928886) (lf 3556941829) (lf 3556941829)) (lf 132503030833321) (lf 972894631594852500) (lf 3449251)) (node (node (lf 51129237020685) (lf 15436021862) (lf 51129237020685) (lf 51129237020685)) (lf 35738221912093) (lf 122609976598687) (lf 3547567)) (node (lf 1351843) (lf 581699) (lf 15638257833) (lf 3383707))) (node (node (node (lf 1155085) (lf 1925283) (lf 1155085) (lf 1155085)) (lf 12685025453) (lf 7449747535) (lf 991317)) (node (node (lf 3691175955) (lf 14362894422) (lf 3691175955) (lf 3691175955)) (lf 12550824083) (lf 9076770979996205891734) (lf 3473689)) (node (lf 846764701413179532) (lf 106115557073053) (lf 1013431976446263456) (lf 3391829)) (node (lf 125905424130181) (lf 8412670172895966150788) (lf 68727060930605) (lf 117657408552976))))) (node (node (node (node (node (lf 1106053) (lf 131951059927056) (lf 1106053) (lf 1106053)) (lf 6641602578041397330052) (lf 12027736546106338197510) (lf 139104396091597)) (node (node (lf 112710479126669) (lf 16912449571) (lf 112710479126669) (lf 112710479126669)) (lf 15906218149) (lf 16040730831) (lf 827477)) (node (node (lf 3691175943) (lf 15435874371) (lf 3691175943) (lf 3691175943)) (lf 103915996995733) (lf 15101272279) (lf 3440925)) (node (lf 122606352326807) (lf 139100905971869) (lf 15504023779) (lf 3473751))) (node (node (node (lf 9463472261) (lf 15771861020) (lf 9463472261) (lf 9463472261)) (lf 127004935774343) (lf 15638143175) (lf 132507192058031)) (node (node (lf 44532435656713) (lf 138549740404776) (lf 44532435656713) (lf 44532435656713)) (lf 12819226791) (lf 15101206735) (lf 140754468946156)) (node (node (lf 1543675913) (lf 131955623329876) (lf 1543675913) (lf 1543675913)) (lf 12282290327) (lf 53332555767837) (lf 3162411)) (node (lf 53330676293663) (lf 4228309023) (lf 1612349146718330918) (lf 3178857))) (node (node (node (lf 4764917767) (lf 126454441230366) (lf 4764917767) (lf 4764917767)) (lf 10920940892388331913224) (lf 647245) (lf 13577312605488242360368)) (node (node (lf 10403111059) (lf 12214362166) (lf 10403111059) (lf 10403111059)) (lf 62125695639569) (lf 14430150867) (lf 141304157438144)) (node (node (lf 120407194820755) (lf 15033368672) (lf 120407194820755) (lf 120407194820755)) (lf 16845873339) (lf 53332689936415) (lf 3522871)) (node (lf 123708011454623) (lf 17248559295) (lf 66527500754985) (lf 3424633))) (node (node (node (lf 2751537157) (lf 14227767331) (lf 2751537157) (lf 2751537157)) (lf 1925295) (lf 5436448781) (lf 2023635)) (node (node (lf 117108525670547) (lf 123158187999296) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607913) (lf 188022797295686) (lf 3178761)) (node (node (lf 88521223397525) (lf 1925240) (lf 88521223397525) (lf 88521223397525)) (lf 95509714830349899919622172) (lf 1004422578034032798) (lf 3293511)) (node (lf 29140078370853) (lf 1613893) (lf 1080992019110461608) (lf 85771570872336)))) (node (node (node (node (lf 1204359) (lf 10940022812) (lf 1204359) (lf 1204359)) (lf 56628003282983) (lf 15503909063) (lf 139104127393965)) (node (node (lf 918828892453707908) (lf 105564391079976) (lf 918828892453707908) (lf 918828892453707908)) (lf 8707709976289488437388) (lf 13893165199) (lf 16577781943)) (node (node (lf 47832447049751) (lf 16107044931) (lf 47832447049751) (lf 47832447049751)) (lf 103915996881045) (lf 6376104027) (lf 3522847)) (node (lf 8191075032088930599054) (lf 35738356244535) (lf 130307766132901) (lf 3318163))) (node (node (node (lf 11074117765) (lf 10603487262) (lf 11074117765) (lf 11074117765)) (lf 127005875298439) (lf 15638143173) (lf 1080995317913796782)) (node (node (lf 6493974569610265067656) (lf 13087703092) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040452239) (lf 123709085573265) (lf 140754468831420)) (node (node (lf 153933775552532) (lf 125358687682646) (lf 153933775552532) (lf 153933775552532)) (lf 12282405033) (lf 51132995575837) (lf 3326251)) (node (lf 35736342732817) (lf 106115691372719) (lf 9076870068535266394310) (lf 3244399))) (node (node (node (lf 11208302727) (lf 138549069316126) (lf 11208302727) (lf 11208302727)) (lf 11879653541) (lf 1794253) (lf 141303419347177)) (node (node (lf 1220629) (lf 123157516910646) (lf 1220629) (lf 1220629)) (lf 106114751783081) (lf 14430134419) (lf 3195139)) (node (node (lf 981886983952629915) (lf 15772450916) (lf 981886983952629915) (lf 981886983952629915)) (lf 1548349) (lf 6376054815) (lf 3350935)) (node (lf 123708011454609) (lf 106115557105825) (lf 66528037642281) (lf 3539321))) (node (node (node (lf 9731907719) (lf 15033172003) (lf 9731907719) (lf 9731907719)) (lf 1417261) (lf 15906513101) (lf 2056371)) (node (node (lf 117110136348821) (lf 15772155968) (lf 117110136348821) (lf 117110136348821)) (lf 8855301943827497287824) (lf 1540282755446259734) (lf 3457297)) (node (node (lf 103914386186381) (lf 138554572243056) (lf 103914386186381) (lf 103914386186381)) (lf 139101174472891) (lf 12986944728738600452128) (lf 3244363)) (node (lf 55528088969221) (lf 13758931077) (lf 1941739) (lf 92368640737296)))) (node (node (node (node (lf 1597587) (lf 105563585773596) (lf 1597587) (lf 1597587)) (lf 56628540203047) (lf 118211393151111) (lf 7584211047)) (node (node (lf 96217938927759) (lf 117659019165736) (lf 96217938927759) (lf 96217938927759)) (lf 7449485359) (lf 1712209) (lf 16980599003)) (node (node (lf 118208171532435) (lf 16912449603) (lf 118208171532435) (lf 118208171532435)) (lf 1396149973036613654) (lf 14698569883) (lf 3227943)) (node (lf 8191210140077751713934) (lf 35738356211743) (lf 1044961022799544484) (lf 3473761))) (node (node (node (lf 13221798021) (lf 100066161770526) (lf 13221798021) (lf 13221798021)) (lf 1384489) (lf 15638077577) (lf 62129856946257)) (node (node (lf 7674638256168252850312) (lf 125356405981236) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695688745) (lf 14027432081) (lf 25636356158)) (node (node (lf 17044376608787) (lf 131955757547606) (lf 17044376608787) (lf 17044376608787)) (lf 12215287976) (lf 1826911) (lf 3375413)) (node (lf 6509830161) (lf 105015642808479) (lf 9076870068535266164902) (lf 3375473))) (node (node (node (lf 13355835527) (lf 12080930868) (lf 13355835527) (lf 13355835527)) (lf 8560081976655523119240) (lf 1925327) (lf 9445818464107210014928)) (node (node (lf 1946329093) (lf 15772074038) (lf 1946329093) (lf 1946329093)) (lf 132504104607919) (lf 1531274456545656852) (lf 3293443)) (node (node (lf 51129237069845) (lf 15435915366) (lf 51129237069845) (lf 51129237069845)) (lf 33539064504349) (lf 123710025162911) (lf 3473729)) (node (lf 1335331) (lf 9445602264933595480224) (lf 128108608659625) (lf 3416479))) (node (node (node (lf 11342520453) (lf 15435874339) (lf 11342520453) (lf 11342520453)) (lf 7315234853) (lf 1062963875027648652) (lf 1126035161941164210)) (node (node (lf 954862087049461892) (lf 14227767363) (lf 954862087049461892) (lf 954862087049461892)) (lf 12148170899) (lf 9076798002144061571270) (lf 3375385)) (node (lf 846764701413228692) (lf 106115557138605) (lf 141302345441489) (lf 3178833)) (node (lf 125905692598437) (lf 125908377247941) (lf 1941613) (lf 9664225296)))) (node (node (node (node (lf 2483101701) (lf 117658213859356) (lf 2483101701) (lf 2483101701)) (lf 96218610196615) (lf 14027382981) (lf 7449927759)) (node (node (lf 113810124955783) (lf 11275165736) (lf 113810124955783) (lf 113810124955783)) (lf 11879702695) (lf 53331750395921) (lf 2072701)) (node (node (lf 118209782210711) (lf 125358553464916) (lf 118209782210711) (lf 118209782210711)) (lf 1396149973036613654) (lf 68725987057755) (lf 3424553)) (node (lf 2214846481) (lf 4362592287) (lf 61029942616135) (lf 3359079))) (node (node (node (lf 2617319431) (lf 116558836432926) (lf 2617319431) (lf 2617319431)) (lf 10920688686960707141640) (lf 1044949476048404616) (lf 62129454063665)) (node (node (lf 1812127763) (lf 131953475846196) (lf 1812127763) (lf 1812127763)) (lf 35737416605713) (lf 16175079633) (lf 141304224555201)) (node (node (lf 102815008792731) (lf 126458870415456) (lf 102815008792731) (lf 102815008792731)) (lf 4228358203) (lf 53332690001999) (lf 3408183)) (node (lf 106113677910173) (lf 1441187619047702560) (lf 66527500755045) (lf 3506545))) (node (node (node (lf 7305658333200028598407) (lf 12886237248) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433773) (lf 1679437) (lf 9445818464106941382832)) (node (node (lf 5704425477) (lf 12885450816) (lf 5704425477) (lf 5704425477)) (lf 106114751766673) (lf 117112082825364) (lf 3482023)) (node (node (lf 51131384569877) (lf 138553901154406) (lf 51131384569877) (lf 51131384569877)) (lf 68723839311917) (lf 1008928926708973774) (lf 3227973)) (node (lf 1368227) (lf 1614019) (lf 16175145189) (lf 3441023))) (node (node (node (lf 9887797121270329483268) (lf 16107044899) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879686285) (lf 6375989319) (lf 991285)) (node (node (lf 5838659603) (lf 15033172035) (lf 5838659603) (lf 5838659603)) (lf 6863008549520194945170) (lf 9076798002144061472918) (lf 3490073)) (node (lf 1302559) (lf 139101174472877) (lf 1153045214564909216) (lf 3424597)) (node (lf 99517413499013) (lf 1630279) (lf 110016824868412175078228012) (lf 123154966773776))))) (node (node (node (node (node (lf 1204357) (lf 9664659472) (lf 1204357) (lf 1204357)) (lf 8412490009117514285188) (lf 14430101703) (lf 139104396091565)) (node (node (lf 112710479093893) (lf 16912769148) (lf 112710479093893) (lf 112710479093893)) (lf 12684992653) (lf 14027448463) (lf 827445)) (node (node (lf 5838659591) (lf 15436636262) (lf 5838659591) (lf 5838659591)) (lf 12685058213) (lf 15101272277) (lf 3522845)) (node (lf 105014032031887) (lf 139100905906333) (lf 8634112179769926238370) (lf 3490135))) (node (node (node (lf 10000343173) (lf 131951865233436) (lf 10000343173) (lf 10000343173)) (lf 100617059360903) (lf 14564253833) (lf 132507191861423)) (node (node (lf 44533509398537) (lf 100067638165556) (lf 44533509398537) (lf 44533509398537)) (lf 11745419407) (lf 16174948559) (lf 1153060609606910140)) (node (node (lf 2214780937) (lf 14228062292) (lf 2214780937) (lf 2214780937)) (lf 16577388695) (lf 68725987057741) (lf 3244331)) (node (lf 2214830097) (lf 96111964126363120197550110) (lf 1612345848116068390) (lf 3228009))) (node (node (node (lf 4765048839) (lf 15771877406) (lf 4765048839) (lf 4765048839)) (lf 11342766245) (lf 12175328519692063703106) (lf 13577312604388730732592)) (node (node (lf 14161207443) (lf 13087719478) (lf 14161207443) (lf 14161207443)) (lf 62126769446929) (lf 14698586323) (lf 141303352131776)) (node (node (lf 120409073901723) (lf 138553498501216) (lf 120409073901723) (lf 120409073901723)) (lf 12550824091) (lf 6510338079) (lf 3277117)) (node (lf 106113677893777) (lf 12953559217) (lf 66528037642341) (lf 3449251))) (node (node (node (lf 2751602697) (lf 14228414548) (lf 2751602697) (lf 2751602697)) (lf 1532067) (lf 7315628109) (lf 2023603)) (node (node (lf 117110136283283) (lf 125357211287616) (lf 117110136283283) (lf 117110136283283)) (lf 132503030800529) (lf 188022797295638) (lf 3326221)) (node (node (lf 103914654638235) (lf 16912449643) (lf 103914654638235) (lf 103914654638235)) (lf 95509714816837451367415836) (lf 1843297) (lf 3342663)) (node (lf 55528357437477) (lf 11953940561512599404548) (lf 1925227) (lf 86871082516496)))) (node (node (node (node (lf 1335431) (lf 92369446043676) (lf 1335431) (lf 1335431)) (lf 30239321546759) (lf 14430036103) (lf 8855504637150434525356)) (node (node (lf 9961593105864873598982) (lf 11274838056) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1433647) (lf 16040845519) (lf 16577650871)) (node (node (lf 47832446984199) (lf 16107724912) (lf 47832446984199) (lf 47832446984199)) (lf 846776247694688404) (lf 6241869851) (lf 3178789)) (node (lf 8191210140627843104918) (lf 35738356244511) (lf 130307497435301) (lf 3375457))) (node (node (node (lf 13221601413) (lf 10940039198) (lf 13221601413) (lf 13221601413)) (lf 6715398561535624495238) (lf 14564237449) (lf 1080995317913600174)) (node (node (lf 7674566190327676371080) (lf 116560312827956) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8781505959783715618958) (lf 132505178595473) (lf 7449862207)) (node (node (lf 153933104447496) (lf 126458199326806) (lf 153933104447496) (lf 153933104447496)) (lf 12953510057) (lf 68725718556701) (lf 3178801)) (node (lf 53328528777233) (lf 106115691372703) (lf 9076870068535266394278) (lf 3285391))) (node (node (node (lf 13355786375) (lf 11274616867) (lf 13355786375) (lf 13355786375)) (lf 15637749925) (lf 1925325) (lf 141303419347153)) (node (node (lf 1946329107) (lf 125356540198966) (lf 1946329107) (lf 1946329107)) (lf 97318524493969) (lf 14698569875) (lf 3227907)) (node (node (lf 981886983818403986) (lf 131956697071716) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738222026805) (lf 123710025195735) (lf 3375425)) (node (lf 864779649745649808) (lf 12953460897) (lf 13282196222757368004648) (lf 3187075))) (node (node (node (lf 11342520455) (lf 15033720928) (lf 11342520455) (lf 11342520455)) (lf 4094042157) (lf 15906480325) (lf 1859795)) (node (node (lf 117110136283269) (lf 131954281152576) (lf 117110136283269) (lf 117110136283269)) (lf 8855301943827363070096) (lf 122609976631495) (lf 3522833)) (node (node (lf 103914654638229) (lf 16912449656) (lf 103914654638229) (lf 103914654638229)) (lf 103916399665309) (lf 1585320401457348640) (lf 3260747)) (node (lf 88255274378863047984037892) (lf 15369674949) (lf 1958123) (lf 98965710602256)))) (node (node (node (node (lf 873787397950718084) (lf 10469531676) (lf 873787397950718084) (lf 873787397950718084)) (lf 88859811084653856798556166) (lf 127007486173319) (lf 62129856897071)) (node (node (lf 113810124972175) (lf 123156577386536) (lf 113810124972175) (lf 113810124972175)) (lf 7449468967) (lf 62128917192783) (lf 16980598971)) (node (node (lf 118209782145171) (lf 16913031292) (lf 118209782145171) (lf 118209782145171)) (lf 170428463505446) (lf 16846119067) (lf 3309863)) (node (lf 1318945) (lf 4362592311) (lf 1062975421309026468) (lf 3490145))) (node (node (node (lf 7231862348606289805445) (lf 105563719991326) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26940786663433) (lf 15638143113) (lf 62129856913489)) (node (node (lf 7674638256168252833928) (lf 126455917625396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446959) (lf 132506252353741) (lf 210014103650366)) (node (node (lf 10404369013426366930962) (lf 14362280022) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12886393000) (lf 53332690034775) (lf 3391797)) (node (lf 6510092321) (lf 1581121) (lf 9076870067985174806694) (lf 3441009))) (node (node (node (lf 11208417415) (lf 12214255651) (lf 11208417415) (lf 11208417415)) (lf 385069) (lf 1794243) (lf 9445818464107210014896)) (node (node (lf 3557007381) (lf 131953610063926) (lf 3557007381) (lf 3557007381)) (lf 132503030849681) (lf 118761551708356) (lf 3326211)) (node (node (lf 51131384569883) (lf 15772467302) (lf 51131384569883) (lf 51131384569883)) (lf 35738221977645) (lf 123710025097375) (lf 3506497)) (node (lf 303139) (lf 1597507) (lf 16175145191) (lf 3506557))) (node (node (node (lf 11342585993) (lf 15436374118) (lf 11342585993) (lf 11342585993)) (lf 7315365933) (lf 5436465223) (lf 1024121)) (node (node (lf 1237015) (lf 14228676692) (lf 1237015) (lf 1237015)) (lf 12550856883) (lf 8191327264458147414166) (lf 3408153)) (node (lf 846764701413228684) (lf 106115557138589) (lf 141302345375905) (lf 3211601)) (node (lf 99517145063557) (lf 125907840311429) (lf 62129722662989) (lf 13087408144)))) (node (node (node (node (lf 4630585349) (lf 123155772080156) (lf 4630585349) (lf 4630585349)) (lf 127005338443943) (lf 14564253893) (lf 7449927727)) (node (node (lf 113811198828687) (lf 15771959336) (lf 113811198828687) (lf 113811198828687)) (lf 12819243183) (lf 62128917192721) (lf 1711436585126035516)) (node (node (lf 118209782145159) (lf 126458065109076) (lf 118209782145159) (lf 118209782145159)) (lf 12282388647) (lf 53332555816989) (lf 3457321)) (node (lf 4362346527) (lf 4228341815) (lf 61029942616103) (lf 3424615))) (node (node (node (lf 4764803079) (lf 117658348077086) (lf 4764803079) (lf 4764803079)) (lf 10920940892388331929636) (lf 1044953874094915720) (lf 13577312605488510992464)) (node (node (lf 10134659219) (lf 12080578612) (lf 10134659219) (lf 10134659219)) (lf 62126769446957) (lf 15101206673) (lf 141303419248833)) (node (node (lf 120407194837147) (lf 15033262176) (lf 120407194837147) (lf 120407194837147)) (lf 4094124059) (lf 6510338135) (lf 3424567)) (node (lf 123705863954589) (lf 1441187619047604256) (lf 57731273498665) (lf 3539313))) (node (node (node (lf 1122313) (lf 1597475) (lf 1122313) (lf 1122313)) (lf 1532077) (lf 5436448837) (lf 9445818463007429755056)) (node (node (lf 5704687637) (lf 13087801408) (lf 5704687637) (lf 5704687637)) (lf 132504104607917) (lf 118761551593620) (lf 3514795)) (node (node (lf 51131384569869) (lf 16107044971) (lf 51131384569869) (lf 51131384569869)) (lf 68723839311901) (lf 1008928926708973726) (lf 3162439)) (node (lf 1466531) (lf 1630403) (lf 132506789388457) (lf 3473791))) (node (node (node (lf 86321394720901) (lf 16107462768) (lf 86321394720901) (lf 86321394720901)) (lf 15906250925) (lf 7449731143) (lf 1024101)) (node (node (lf 2080563207) (lf 15033983072) (lf 2080563207) (lf 2080563207)) (lf 1482805) (lf 9076798001593970114710) (lf 3522841)) (node (lf 86441664369572614550798358) (lf 139101174472861) (lf 1153045214564843680) (lf 3539285)) (node (lf 125906229502117) (lf 56630687948871) (lf 139104396091621) (lf 125353990062096))))) (node (node (node (node (node (lf 1335429) (lf 138548129792016) (lf 1335429) (lf 1335429)) (lf 1368103) (lf 15503843527) (lf 139104127590605)) (node (node (lf 918820095555379332) (lf 98967321215016) (lf 918820095555379332) (lf 918820095555379332)) (lf 15906349229) (lf 14966972615) (lf 696373)) (node (node (lf 5838921751) (lf 1925187) (lf 5838921751) (lf 5838921751)) (lf 12685058197) (lf 123159866687700) (lf 3359007)) (node (lf 122606218076303) (lf 7084401006900703232156) (lf 1876069) (lf 3539287))) (node (node (node (lf 11074084997) (lf 10469965852) (lf 11074084997) (lf 11074084997)) (lf 127005875364007) (lf 14564335813) (lf 131407143362735)) (node (node (lf 82209907429036952849072136) (lf 105565196386356) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16040452263) (lf 14027448465) (lf 140754468946108)) (node (node (lf 1261025489326342152) (lf 138552693194836) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 9076653868811560468630) (lf 53332555702301) (lf 3260715)) (node (lf 4362346525) (lf 106115691405495) (lf 13208364209916567142438) (lf 3309933))) (node (node (node (lf 9597689991) (lf 131951999451166) (lf 9597689991) (lf 9597689991)) (lf 92919941079177) (lf 1695949) (lf 141303419363565)) (node (node (lf 14161240211) (lf 116560447045686) (lf 14161240211) (lf 14161240211)) (lf 91880723694654925561987088) (lf 14295916691) (lf 3162371)) (node (node (lf 837756402579759250) (lf 126459138850916) (lf 837756402579759250) (lf 837756402579759250)) (lf 16845856923) (lf 6376087639) (lf 3326269)) (node (lf 123705863938193) (lf 12953559201) (lf 62129454227497) (lf 3473785))) (node (node (node (lf 9740061023700435124228) (lf 14362001443) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1925307) (lf 6241755149) (lf 2056419)) (node (node (lf 99516339626117) (lf 126456722931776) (lf 99516339626117) (lf 99516339626117)) (lf 132504104607889) (lf 188022327394326) (lf 3211535)) (node (node (lf 86322065875085) (lf 16913358972) (lf 86322065875085) (lf 86322065875085)) (lf 106115557187765) (lf 53332690051153) (lf 3162443)) (node (lf 29139809902597) (lf 14295867589) (lf 893035) (lf 9663963152)))) (node (node (node (node (lf 1597575) (lf 98966515908636) (lf 1597575) (lf 1597575)) (lf 56628540153895) (lf 15503777927) (lf 9298240007368015970476)) (node (node (lf 87420906365063) (lf 13087604776) (lf 87420906365063) (lf 87420906365063)) (lf 3288719399) (lf 16040714383) (lf 135805122822326)) (node (node (lf 84023517546408279781031942) (lf 983107) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1499191) (lf 16846151899) (lf 3309861)) (node (lf 8191210140627843104910) (lf 4362592315) (lf 1062977070778040516) (lf 3408225))) (node (node (node (lf 11074183301) (lf 92369580261406) (lf 11074183301) (lf 11074183301)) (lf 8486285992611741450374) (lf 15638143185) (lf 1076488969238724782)) (node (node (lf 7674638247921714299016) (lf 117659824472116) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1450033) (lf 15101206733) (lf 25636487262)) (node (node (lf 153933775552520) (lf 14362173526) (lf 153933775552520) (lf 153933775552520)) (lf 12953493673) (lf 105181121531399715726917660) (lf 3244337)) (node (lf 53330676293661) (lf 106115691307167) (lf 8781695141208057757862) (lf 3309935))) (node (node (node (lf 10134610055) (lf 11275624488) (lf 10134610055) (lf 10134610055)) (lf 15637815465) (lf 1695939) (lf 141303419347121)) (node (node (lf 3556941843) (lf 126456051843126) (lf 3556941843) (lf 3556941843)) (lf 132503030849705) (lf 8043744303020015894674) (lf 3252619)) (node (node (lf 981886983952621714) (lf 15301804132) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738222026781) (lf 123710025195679) (lf 3408193)) (node (lf 1008911880453079196) (lf 17248559281) (lf 132506789404901) (lf 3219847))) (node (node (node (lf 92918464454789) (lf 15301640227) (lf 92918464454789) (lf 92918464454789)) (lf 7315267629) (lf 13758931085) (lf 1859763)) (node (node (lf 810733704834072708) (lf 12885884992) (lf 810733704834072708) (lf 810733704834072708)) (lf 12282405043) (lf 122609976533143) (lf 3277077)) (node (lf 103914386137229) (lf 139100906021045) (lf 1585320401457250336) (lf 3293515)) (node (lf 88255274414894044026257412) (lf 14295801989) (lf 1925347) (lf 100065222246416)))) (node (node (node (node (lf 1089541) (lf 13087506460) (lf 1089541) (lf 1089541)) (lf 88859811120685952352403462) (lf 127008023044231) (lf 7584211023)) (node (node (lf 113811198713999) (lf 125355600674856) (lf 113811198713999) (lf 113811198713999)) (lf 4228243471) (lf 53331750412305) (lf 16846119099)) (node (node (lf 100615985488007) (lf 117661971955796) (lf 100615985488007) (lf 100615985488007)) (lf 170428463505430) (lf 1126021967331868826) (lf 3326247)) (node (lf 2214846493) (lf 35738356146207) (lf 1062977070777794724) (lf 3514795))) (node (node (node (lf 1105927) (lf 10603749406) (lf 1105927) (lf 1105927)) (lf 57727649128487) (lf 1044953874766020804) (lf 62129856913457)) (node (node (lf 1204243) (lf 12080472116) (lf 1204243) (lf 1204243)) (lf 35737416605737) (lf 123709085556881) (lf 141304224686305)) (node (node (lf 10404369013426501148690) (lf 138552827412566) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12886376616) (lf 6510338139) (lf 3522869)) (node (lf 53330676293649) (lf 35738356260913) (lf 1908841) (lf 3457393))) (node (node (node (lf 13355901063) (lf 12215148598) (lf 13355901063) (lf 13355901063)) (lf 483373) (lf 1925339) (lf 8892402629997261095088)) (node (node (lf 5704491029) (lf 12214796342) (lf 5704491029) (lf 5704491029)) (lf 97318390276241) (lf 118761551708308) (lf 3350935)) (node (node (lf 33537050976269) (lf 131956831289446) (lf 33537050976269) (lf 33537050976269)) (lf 35738221977629) (lf 122610245099679) (lf 3522881)) (node (lf 319523) (lf 565315) (lf 132506789404841) (lf 3359103))) (node (node (node (lf 756683911430455428) (lf 1925155) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879686309) (lf 6376005711) (lf 991333)) (node (node (lf 2080563219) (lf 14362001475) (lf 2080563219) (lf 2080563219)) (lf 12282388627) (lf 9076798002144061571222) (lf 3424537)) (node (lf 846763051944411276) (lf 139101174472885) (lf 1153045214564909264) (lf 3375445)) (node (lf 125906229469349) (lf 125908377182341) (lf 62129722662957) (lf 116557896908816)))) (node (node (node (node (lf 1409392645) (lf 125354795368476) (lf 1409392645) (lf 1409392645)) (lf 100616656707719) (lf 15637995717) (lf 110620845065368920025317422)) (node (node (lf 927828394321764486) (lf 131952670539816) (lf 927828394321764486) (lf 927828394321764486)) (lf 11879702671) (lf 12396644407632502292496) (lf 141304224768237)) (node (node (lf 819742003734659206) (lf 14227955796) (lf 819742003734659206) (lf 819742003734659206)) (lf 12819292327) (lf 53332555767885) (lf 3506473)) (node (lf 6509830175) (lf 4228341791) (lf 61029808136231) (lf 3457383))) (node (node (node (lf 2617368583) (lf 123155906297886) (lf 2617368583) (lf 2617368583)) (lf 10920940888539839889416) (lf 1044953874766020744) (lf 13577312605488510992432)) (node (node (lf 10403094675) (lf 138550545711156) (lf 10403094675) (lf 10403094675)) (lf 35737416572945) (lf 16174948497) (lf 141304157569248)) (node (node (lf 120407060603027) (lf 15772418144) (lf 120407060603027) (lf 120407060603027)) (lf 12819341499) (lf 53332690001951) (lf 3473719)) (node (lf 106113677910161) (lf 1441187618913386528) (lf 66528037642343) (lf 3252619))) (node (node (node (lf 2751537159) (lf 1335363) (lf 2751537159) (lf 2751537159)) (lf 1925293) (lf 6241787981) (lf 2056439)) (node (node (lf 83418980840616371454885892) (lf 116561118134336) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132503030833297) (lf 1761367) (lf 3547567)) (node (node (lf 85835946946058649289785356) (lf 16108052592) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 33538661785629) (lf 1008928926708908190) (lf 3211591)) (node (lf 1859747) (lf 1728707) (lf 15638241449) (lf 3506559))) (node (node (node (lf 112709673787525) (lf 983075) (lf 112709673787525) (lf 112709673787525)) (lf 12684992677) (lf 7449862223) (lf 1024085)) (node (node (lf 3691241495) (lf 15301640259) (lf 3691241495) (lf 3691241495)) (lf 1387141674136010772) (lf 123709622509781) (lf 3244315)) (node (lf 88521357615255) (lf 103915996946589) (lf 9445746397715736690848) (lf 3359063)) (node (lf 125905692565637) (lf 56630687883271) (lf 132507057823949) (lf 126453501706256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25be46785bf11a9 0x1e424b8c34b0d51 0x1aca4b9c6f70f8a 0x15c24849758746) (w 0xa840a785550322 0x13a214ec261053a 0x4bc37986e10efe 0x25e6237808892ef)) (q (w 0x16924bdc7d90efd 0x1b6e3c186db0f3e 0x1bcc4bec7d90e71 0x4ac4c0c31712ff) (w 0x26162a289749307 0x24c3c7d30fa1 0xc524c4c05f00c6 0x7b412c83a10412))) (q (q (w 0x1b24367870d0e4a 0x7b600086c70d9a 0x826332866f0b59 0x1ac24c5c1070255) (w 0x244057498d8c26 0x53a4c7c4590116 0x26460b881790682 0x13944c9c97b0de5)) (q (w 0x1b643ed86b2932b 0x153c22c49978f02 0x19a426b49998aaa 0xc5a4cec6a31337) (w 0x1f643eb499f8216 0x268e4cb84e49343 0x13ea4d2c10b0a96 0x101427ac4f50cc6)))) (q (q (q (w 0xfbc26c44fb8aa2 0x26a633489a781da 0x26ae37087d70d69 0x22ec45f85fd1165) (w 0x249c2fe891a935b 0xebc13449af9246 0x7dc2cb49b18752 0x1f643e049b387da)) (q (w 0x70c47749b58fae 0x1d3a4dbc9431092 0x1f643c649b98fa6 0x15bc4dec7d71377) (w 0x1b843eb86b2937f 0x190a4e1c74d1383 0x1ee43c149c58b7e 0x1f4c3bc49c78f3e))) (q (q (w 0xfb42fe858e9393 0x26ee4dd877e9397 0x26ac3c649cd89c6 0x273e20585b09357) (w 0x1d544e8c7970f29 0x275620584f893a7 0x13524ebc6dd0fbd 0x252c13449d987ce)) (q (w 0x7c60ec81f103ee 0x1aca4edc40d09e9 0x1f643a649dd872a 0x27862dd893893bf) (w 0x1f5c370874d0779 0x1d324f2c6b113c7 0xe541de49e792fa 0x27ae1c483bc93d3))))) (q (q (q (q (w 0x1aaa4f6c7d90f65 0x1e2c3b749ef8bfa 0x27c612c84450e52 0x1a9a4f9c40d0029) (w 0x1dec26949f586ee 0x148c0b087030db2 0x96436b872a82c3 0x1cae26184d68e07)) (q (w 0x1a9a3bdc3fb09c5 0x1a5413449f78706 0x27ee29e856e93f3 0x27a24fec6130d69) (w 0x1b663e186d90ea2 0x11a621e8469087d 0x524ffc7d30e69 0x1aaa488c8811222))) (q (q (w 0x103427c4a018c06 0x28164f186b49407 0x136a503c9e30d65 0x7dc1f6830d0ce2) (w 0x27ce1ee89f29413 0x1f0a505c5f30d55 0x28363a887c38f8a 0x194a507c7d90f35)) (q (w 0x1a4c28b4a118bfa 0x1ca639482589427 0x18ba3ebc9ed0fad 0x4fc28b49ed8912) (w 0xb6432e413f899a 0x278c4c64a158c0a 0x1b843bf84e4942f 0x15bc50dc78d1433)))) (q (q (q (w 0x20b441c8014943b 0x20e629e8a1c905b 0xeea50ec9e70775 0xbc26e4a1f872a) (w 0xc4e4f383129443 0x1ce44f3c3950629 0x26e43e84a238dc2 0x1c6c3e287508fa3)) (q (w 0x121c288855a944b 0x164a513c1910312 0x1a5c3394a2987da 0x28b629e84e29457) (w 0x1f6c3c0c7c50f01 0x1cf2518c4e3145f 0xc5439ec7db0f8a 0x1efc3664a338d66))) (q (q (w 0x183a51ac0010e4a 0x28de2c785930506 0x1c6a51cc38104d1 0x28ee3da871b8f8a) (w 0x1daa51cc36f1471 0x4f428b4a3d8f7e 0x2906303858e947f 0x9a2521c6070b21)) (q (w 0x1aca1b8c371070a 0x1b5c36a4a45937a 0x1b5e17980c88dab 0x1e12523c2f50ce5) (w 0x292e3a08a498f2e 0x19ca526c3890d65 0xe8c5194a4f8d26 0x274c1dd4a518a8a)))))) (q (q (q (q (q (w 0x27342b64a538ada 0x29564dd856c939b 0x13a4525ca4b0631 0x1bf636f86fc94af) (w 0x252cc49d0add 0xf4a52dc6cf0d9a 0x632151c2a30536 0x1940974a5d8276)) (q (w 0x14f42a2883c94bf 0x28ae2648a2a94c3 0x1c82531c7030f61 0x1b7c3a147218dbe) (w 0x299610e82688e87 0x1cda533c13b02e9 0x28d412c46df8dbe 0x1c9639282588e6f))) (q (q (w 0x9a23b5c76b0889 0xdb4134436786ce 0x1ee43db4a3586fe 0xc32534c7930f6f) (w 0x1f4c37a4a6b8cd6 0x20414547358e6a 0x29b63a883bc8fa7 0x1b3636786cd1311)) (q (w 0xc6a367c6090b21 0x6a4409498981fe 0x272437a4a6f836a 0x1b24363800094e3) (w 0x1b261d189888d8f 0x1c724c4ca4b09cd 0x29ce37c871d8f72 0x139a53ac1310476)))) (q (q (q (w 0x41c53bc98b1326 0x1e144eb86ae94f3 0x275e291856c8f0b 0x4ba53dc0f509d1) (w 0x41c18c4a7d8206 0x1162540c20714ff 0x1f1437b4a83827a 0x4ac542c7510def)) (q (w 0x2a2617a8348950f 0x2a2e07a80cb0255 0x2732546c3930635 0x26e43bc4a8f8a7a) (w 0x17ac2f886a28ef3 0x2a4608088329373 0xa6430f838f14c5 0xefa531c6af0d66))) (q (q (w 0x277c3bf4a938e9a 0x277e31c856e8eff 0x164a386c7cd0e19 0x2a140974a9587ee) (w 0x14f42b64a97877e 0x1b7636e87951533 0x4c23cac67d1235 0x1ce418c4a9b81b2)) (q (w 0x4e40b946e18dc2 0x13a44dd856e953b 0x2a7e16f80b09377 0x1aca550c3f709b9) (w 0x14f44494aa38a8a 0x38c09c80c8954b 0x2aa626382f7154f 0x1c62555c9d30ae1))))) (q (q (q (q (w 0x135a39cc7390fb2 0xe8c4d24aad898e 0x2ac609e8172955f 0x19ca559c4c309ed) (w 0xefa1a2c347068a 0xdcc1b34347857e 0x1abc3eb863e86cf 0x1f5e03287fa86e7)) (q (w 0x2a0a189c3130779 0x26640c8818d0916 0x154c2bc499987ba 0x2a1e54383be9507) (w 0xd7455ac1a7077d 0x152c1cd86b2956f 0x2aee0cd87ee9573 0x1aba55ec0930165))) (q (q (w 0x1f143ed4abf8c26 0x2b0e2a884f29583 0x9640f7870d0e45 0x13242a684f28e1b) (w 0x45426584f8958b 0x4544884ac78d1a 0x19642d4865c9593 0x2b2e2a589b68b53)) (q (w 0x2b361bb896706cd 0xda61b4837904d1 0x18b2094c6fd0251 0xa040bc43798912) (w 0x186c30e89f0959f 0x2b4e2c185ac95a3 0x1e7431f87c50f69 0xe842a389f095ab)))) (q (q (q (w 0x11dc23085f9073a 0x190c31f86b10d5e 0x1f643e287b30fb6 0x83c2d3879b0f3a) (w 0x2b542d145f98c26 0x2b5630985a08f37 0x160256bc6130c7d 0x17cc3524ad9895e)) (q (w 0x2b06560879c95b7 0x1e7a56ec30b0b29 0x154c2bf479f8f72 0x2b8604982ac95bf) (w 0x1394571c97b0f81 0x2b9e09d834895cb 0x2aca574ca2f09c9 0x4ec0b94ab389fe))) (q (q (w 0x2bb633c892695d7 0x17f43524aef8cea 0x2bce30985a295e3 0x160257ac04d0b61) (w 0x11c40454af788d6 0x1b5636a800095f3 0x13d257dc67f1249 0x1a242d84afd8a9a)) (q (w 0x253257fc5830b9e 0x2122580c5cb0b92 0x24c0c84b03955e 0x2c1e04780b2960b) (w 0x1d5a584c40f087d 0xac0bc47578eb2 0x152c5748ab89617 0x2c3615f880495d3))))))) (q (q (q (q (q (q (w 0x10fa587c0950921 0x1ff2588c4bb0baa 0x3c2589c94d0586 0x1e7258ac00b0006) (w 0xfa42c7479d8f8a 0xdac13447c58bfe 0x1d643854b1786f6 0x2c462078b108e17)) (q (w 0xf942228a3d0eb5 0x2ae41cd89e287cb 0x278e33385948eb7 0xa041024a3d8d46) (w 0xb44bc4b198056 0x2c660ec8b1892f3 0xbea118c1db0461 0x17c434c42fb83ba))) (q (q (w 0x18be2f6862e8d33 0x1062314c5ed0c51 0x17b4315441987ba 0x16161f085848c57) (w 0xfe2267c3df099d 0x140c27d43f987b6 0x8b60ed822c89f7 0x18b2117c1db045d)) (q (w 0x17ac306462d8bda 0x183e2f5860e8c1b 0x80a102c1d90409 0x17b44f6420383b2) (w 0xde62f6837893db 0x85a2fdc5e70bf5 0x75c10a421783ae 0x10061ec8400842b)))) (q (q (q (w 0x187a201c3d90805 0x7540f7461f8bd2 0x26660de899883df 0xa72568c5e915a1) (w 0x3c4c7429d853e 0x17e62e085f8931f 0x20f6c1d503d9 0x1b2c00046d38da6)) (q (w 0x636880008d97 0x962368c72304b1 0x1d9c22242598e4e 0x1c9e3b484448e47) (w 0x11123b3c76d0889 0x1dc422247698ede 0x1c1e3ec8706888b 0x1bea375c7b90dd5))) (q (q (w 0x1e5c38446fb8f2e 0x1c163ac87048e13 0x1d72376c7590dd9 0x1f3436847598f9a) (w 0x1c8e3e687228da3 0x1c9a365c7cf0d95 0x1efc38947278f9e 0x1d763df87608e27)) (q (w 0x23b0c7bf0f49 0x1eb412c40018f5a 0x1d9e3d6876684b3 0x1b4a3b1c78b0ec5) (w 0x1e2c3b446d38f16 0x1d263a587488ed3 0x1c5a380c74b0e01 0x1d2c3a347178e96))))) (q (q (q (q (w 0x1b963a586e48e8f 0x52398c74b0e61 0x113c00a474b9212 0xf7e1ef8014889f) (w 0x521edc3db0029 0xf5400a476d90ba 0xf761ee801487ab 0x521f0c3e10029)) (q (w 0x115400a44498892 0x1dbe447801488ab 0x523b8c9010029 0x237400a478b91ea) (w 0x1e9648a80148f2f 0x523d6c90d0029 0x231400a47b991f2 0x1f3648280148f7f))) (q (q (w 0x523e7c8fd0029 0x1fd400a47d99156 0x5640b80148feb 0x1162009c01308b1) (w 0x2422c481790c2 0x3e00784588013 0x1d2a22cc879102d 0x77c2c2474b90f2)) (q (w 0x1db60e9876c8b0b 0xf821eac85f07a9 0x213c3b743e183be 0x1dc643887708edf) (w 0x1e5a3c5c8650f15 0x22143d2479790b6 0x1eb643e87ac8f4b 0x1efa3dcc8690f71)))) (q (q (q (w 0x21d43e647bf90ae 0x1f3e43687ce8f9b 0x1fd23ecc8530fb1 0x202c00a47e98fd2) (w 0xa76005829c802b 0x16523fac003131d 0xfbc1ef48178be6 0x217626b84dd098e)) (q (w 0x2400780131221 0x1a2c2d8486192c6 0xc5a447c22110f3 0x23163f088ab8e86) (w 0x197434a82d9070d 0x17742fe86ab0d46 0x183414386a691bb 0x1374236866911eb))) (q (q (w 0xeea47cc99d09ae 0x178421f48fd941a 0x19dc48d49018976 0x2352484c679120b) (w 0x255a486c8cd0b8a 0x1a8a48ac5bb0b8a 0x19dc4a848f591ea 0x22ca4cec675131f)) (q (w 0x2c7633b8b1b8cf6 0x191258fc2210b59 0x19424e82431476 0x18443584a3b8586) (w 0x5e2590c6670b6a 0x29c42694b239632 0x148c06b813114e3 0x2c9e141860c964b)))))) (q (q (q (q (q (w 0x1aac353827d13f1 0x82c108873693f3 0x1cde1da86c48417 0x2ca616d82d104d1) (w 0x168a595c0f914b5 0x1ca2596c613041e 0xc441ce823d03ca 0x14dc3594b2f8742)) (q (w 0x125424c84449663 0x15042fa84449667 0x2cc4599856f0c8a 0x3e436a86d3165e) (w 0x4c4095806300be 0x2cde070878a966b 0x2ce659886d51665 0xc34306866b0d51))) (q (q (w 0x5e458c80810106 0x2cf62fa863c9677 0x1aba59fc66909f1 0x2d0631c8b330a6e) (w 0x14dc3568b3d0889 0x1c0c5a0856f0a82 0x18e43584b3d873a 0x2d1606981309687)) (q (w 0x14e42b64b4794b6 0x1a541788ae68a73 0x9025a4c3d31652 0x15ba5a5c12f0622) (w 0xefa356c6430d5a 0x24244924b4d8582 0x179c2f4863e969f 0x75c0ea823c96a3)))) (q (q (q (w 0x155c2648a3e96a7 0x1bf43de4a3f8d26 0x2d5e08980c896ab 0x38409c82f30996) (w 0x2d6e035891096b3 0x1a0c4a74b5d80e2 0x20125b0c90916bf 0x2d8e44089631652)) (q (w 0x1fbc46988571651 0x1c8437e8b4a96cb 0x21040df87fc9697 0x3e43698b2e96cf) (w 0x2d2c095806300be 0x43784b2f8dfa 0x2d3a020c041021e 0x1e9c2fd410f96c2))) (q (q (w 0x40c36a46f18ed2 0x4bc06d80d10f4f 0x3440954b618262 0x17c36a4b6981f2) (w 0x2da45b08b6b80c6 0x2da64de856c96c3 0x2db628c85371662 0x1b545b7c0f9062d)) (q (w 0x90c12081eb041a 0x235a5b8cb6f16d6 0x171c4a74b738652 0x14dc2b645c78b96) (w 0x8f25bbc51916eb 0x282c3224b79842e 0x14e628c85389417 0x3de06880f70255))))) (q (q (q (q (w 0x1d125bdc6950d4d 0x25e21b2c36504b2 0x5e426d8b3b0512 0xc325bec0eb0d52) (w 0x2dfe07581791632 0x207c59dc0eb1675 0x2cec40d4b818ffa 0x19dc5c04b3b8ff2)) (q (w 0x6540d481b31707 0x2df25c2c2330c62 0x1bba5becb7f0cd6 0x37c08180018002) (w 0x4bc1218b6f0042 0x1bf43a18b4b0262 0x140426b46ef8e42 0x2e1e2618b7f81d6))) (q (q (w 0x14045c4c0cb09ad 0x2e1c40f8b351717 0x2e3639086fd0986 0x2ccc5bac51d16e9) (w 0x18c59a80cd0daa 0x14043954b3580be 0x11be237808a971f 0x7b4056843904d6)) (q (w 0xc44047840d047a 0x3b4095877101f2 0x2e3c28080cb01ca 0xe7459a88410ffa) (w 0x1bf43a184930746 0x27443e089a10e42 0x5443e387b70f92 0x19402f806300ba)))) (q (q (q (w 0x2e3435687cb1696 0x1f244e887c70f6e 0x7b63e587c11342 0x4ac0be81530ad9) (w 0x2dc442080ff0a8a 0x2ce20a9cb311666 0x4ac098810300c6 0x268437e8b8f0196)) (q (w 0x1f2c3a18b6f0f82 0x83403186d48623 0x1bc4139823d0486 0x149c23f844516e2) (w 0x190c2b8856f0a3a 0x7b45b783110c8a 0x2e3439087430d36 0x1f244e887c70f6e))) (q (q (w 0x7b63e587c11342 0x12741d18b3516cd 0x1f2c39086fd1696 0x1f244e887c11342) (w 0xc4634887c70f6e 0x2ccc0bd8b7116cd 0xc4424e8b3102a6 0x1c2c39086fd0e86)) (q (w 0x27443e089a10f96 0x282a0a9c6910f92 0x2e340f6815307a2 0x1f1c4d089d10f6e) (w 0x1a443e587c10f92 0x334069804082a7 0x1bf4098812f0482 0x19dc46640418e42)))))))) (q (q (q (q (q (q (q (w 0x2d445a9815302f7 0x1c8419487c70f6e 0x43c5c286910f96 0x27a440941538b8e) (w 0x2d2c59a88e483db 0x1c845a986fd072a 0x2dc4472431196a2 0x2dd45998311077a)) (q (w 0x1c845a987430eae 0x2df40f6431196a2 0x20d40dc881283db 0x2cd61ca83a30fe2) (w 0x127459a8b6f1671 0x1bbc031805f03da 0x18c411982fd0622 0x26843a1875709a2))) (q (q (w 0x2d4c3e489d10f82 0x1edc5a887cb0e42 0x2e0a0f6c6910f8e 0xe6438143118466) (w 0x1ec0af833b06c2 0xefa03dc6e50e8e 0x95c12a83a506b2 0x33409580bb00f6)) (q (w 0x104031805f0daa 0x2d4c38286fd0eae 0x2392020c7490e42 0x1041cd807b8cee) (w 0x2ccc24c849d0f96 0x2d443e489d116ea 0x10634887c70f6e 0x3b427c840d0f2d)))) (q (q (q (w 0x130c5c7811b01ca 0x20d20afc68d0a02 0xef4460815f1546 0x1d5c34d82fd0082) (w 0x282c3e089a10f96 0x1a445c287c70f6e 0x7b424e86310622 0x1a443e387b71416)) (q (w 0x20820afcb850986 0xc9c205820715e6 0xbbc08d850109f2 0xe2426188110d1a) (w 0x1aca12bc813077a 0xd8627b83118a66 0x2304280868d0236 0x1a6c17e8041077a))) (q (q (w 0x130c3e089a10eae 0x73c12b86910f96 0x282c0f6815f170e 0x2e1431885650d8a) (w 0x1f2c3e08a0f0eae 0x171c34887c70f6e 0x1060a9810f0986 0x54e07c80cd0255)) (q (w 0x57e5a586cd0e49 0x73e1d185450d69 0x7b607280ed07a9 0x23fa12bc39511b5) (w 0x10602083a58cee 0x11fc2858b710889 0x191432186ad08ca 0x2d445a985710ade))))) (q (q (q (q (w 0x1ab633b892a88ff 0x102421c40418082 0x6a45be88268d9b 0x3b41ed46e5832a) (w 0x135c26a81190226 0x2564344840b09f2 0x1c0c2fb863f0c26 0x21fc44083a1073a)) (q (w 0x1bbe28084c312c2 0x1c163a1872116e1 0x102c188c31109e5 0x1f8459689590d12) (w 0x2ccc43f87050f42 0x1d1e487896116ea 0x1d1c1d186ef1091 0x243c4b08b751666))) (q (q (w 0x2cba377c5010986 0x1a2420583111712 0x283c4d08b2d12b2 0x21fc3cc878d0e42) (w 0x1404261890f12c2 0x2d2c0a98b6a8623 0x2ccc3de87050dfa 0x21fc1888b750dde)) (q (w 0x13ca188c90f12c2 0x14cc377c40b0a02 0x256434484c30ade 0x1d1e2e386430c26) (w 0x11120afc39d02bd 0x54c0af8b310e0a 0x1e643c686fd1342 0x17d430c86170e8e)))) (q (q (q (w 0x171c32286430bee 0x253c487896110fe 0x14cc34486ee82bf 0x2744596856f12b2) (w 0x57c3d987bb141e 0x1b944a785c70622 0x57e11986310986 0x1bbe2618b7f104d)) (q (w 0x3ac26b415f82be 0x4744d383e08e0b 0x16142058ac709f2 0x161634684c312c6) (w 0x2b1c27c811d1221 0x1a4c4d48861080a 0x14044ec85850ce6 0x235c177868d0986))) (q (q (w 0x155c430415f82be 0x57c49a47478ab2 0x1b4a020c041021e 0x269c1ee415f819a) (w 0x13cc27b840d0226 0x130c4ec87471102 0x102c56a89588e93 0x4c3cb47bb87f6)) (q (w 0x1ea505c009001e 0x1a443e58757077e 0xe0c537834b0b8e 0x11fa551c04106ee) (w 0x2442188c90f0622 0x13e4339811d1352 0x1a341778585158e 0x14043dd831111ae)))))) (q (q (q (q (q (w 0x171c34189250986 0x1c6c3db89d1129e 0x1d4c3aa897d141e 0x209c1df874d0ea2) (w 0x29bc551893511de 0x1041a583770706 0x1f403880b48083 0x11fe0358b068623)) (q (w 0x23c2c2c0810155 0x2a8e19488cc9353 0x12642b84b0791ca 0xe7e1cf86b2965f) (w 0x3f602f80fd025d 0x2cd60df83290fdd 0x2e0a595c1031655 0x18c411981950352))) (q (q (w 0x2ce648480410586 0x2d2e261850109ed 0x2dae2b786390d5d 0x15145a5811b1069) (w 0x1a341608b6b0a66 0x8d41068b4696e3 0x836293876b062a 0x2d045a1839d0e05)) (q (w 0xb045b888c09683 0x1f244e887c11342 0x13da5a1c5c70d22 0x15bc29984d71516) (w 0x184c31e4a8b8986 0x149c34486f1128e 0x2c1c5a085711516 0x25245b58b750a82)))) (q (q (q (w 0x2e0428088ff10de 0x1a6c31882330cee 0xae415982c10586 0x1f044d087cb0dfa) (w 0x1f1c3db87c913a2 0x15c25a3c5c70d22 0x54c5a08b3d041a 0x2dd42a083291192)) (q (w 0x1d0c15c82b316d6 0x1f044d087cb0dfa 0x1f1c3db87c913a2 0x24bc47b88670d22) (w 0x24ac59d82c111c2 0xb0c3188233168e 0x2ce448485c70082 0x14043468a8a841b))) (q (q (w 0x2cee2b785451066 0x19dc357854516cd 0x2d0c59a8b3b0c72 0x27443e089a10586) (w 0x1a443e586fd0f92 0x19dc5b34b358b8e 0x277c0e74b3b8586 0x2cec03d41cf8a8a)) (q (w 0x26841608b35039e 0x1a443e489d10f82 0x15145b541cf8b8e 0x2cee07f8316966b) (w 0x1fe40df8b351079 0x2ce410681cf11c2 0x268402082c10586 0x1a443e489d10f82))))) (q (q (q (q (w 0x239a0e7c9090b8e 0x2d045968a8b0d12 0x216446d82b90566 0x2d0c28082c111d2) (w 0xddc1c188e114de 0x26844e88909039e 0x1f043e486fd141e 0xb042e386910f96)) (q (w 0xe8c18b41cf8082 0x4644ed420d81fe 0xfbc072891113b7 0x130c28084d509ae) (w 0x4bc06987a69517 0x2a2a3d3c13102a6 0x2cd649a856f0a66 0xe7418a82350f4d))) (q (q (w 0x1f8438187430dfa 0xae41598b411666 0x2cd42a288489673 0x21fc5ba8b390ade) (w 0x1d2259ac90f12c2 0x8d409747498a02 0x1d2442480ff0d92 0x283c59689590d12)) (q (w 0x1e643c687430dfa 0xddc0e28b7c8e93 0x24d43a48b34965b 0x235c1bb86e50b8e) (w 0x130c59688270652 0x201449a8b5f124a 0x10416088ef0586 0x1060e782330c62)))) (q (q (q (w 0x26720e7c1191405 0x11fc48846e58082 0x19f44a747498622 0x104372896d1407) (w 0x44c08c89108083 0x2b2608e8ac88dcb 0xa4614882930d69 0x4c2596c0811361)) (q (w 0xbbc19a4b358196 0x2e1c41d4b39861a 0x2d064d883d2967b 0x2d0e49184c316f9) (w 0x24844d886050d55 0x1ae45c383d310ca 0x2cf61bb8b3d1686 0x128625087230ee5))) (q (q (w 0x1c8e344840b09e5 0xc623b9c3b315c1 0x1bf43a1812f046a 0x1cc63988444846b) (w 0x2ce2000c00101bd 0x36c09840df83c2 0x1bf43e54ae180c6 0x230435c88d49687)) (q (w 0x3342984b4791b2 0x1d9c52d878901a2 0x1ae446d4b6b8ed6 0x26c25b8c9131216) (w 0x19ac3534b7d8c0a 0x2e061bb8b7f861a 0x1aca2f4c5e90d5d 0x2d0c3484b83871e))))))) (q (q (q (q (q (q (w 0x2e1625f86569687 0x136a5c4c40b0b55 0x11e43574b8d8986 0x25c8c5410ade) (w 0xcc1ed40b98172 0xd441c683ba9727 0xe365c3881e86a3 0x19dc29085291236)) (q (w 0x10340728770972b 0x140427c89a709ae 0x2e6607a8b978986 0x4aa5cdc8cd0d1a) (w 0x2e6c5c5c4c31716 0x2e6e34887cb0dfa 0x111452d80630f4d 0x54c5c881030ed6))) (q (q (w 0x1bf44d089d11716 0x1a443e587c10f92 0x2e1c40f851d0a4e 0x23fc43789491736) (w 0x29f602f8a7c82a7 0x2d220a9c1531211 0x2e6e35c86ab16fa 0x239442087fd0706)) (q (w 0x6d40cf81b3103e 0x25440a981950352 0x25344a58871172a 0x246a0a9c0410cee) (w 0x14044d34b4b9696 0x130c08e81150ee2 0x2e5648d868d1696 0x4c41078021047d)))) (q (q (q (w 0x1b4c3448063128e 0x21bc07a80f91696 0x1ca411a8a7d11fe 0x1bf4390886f1292) (w 0xeec1a7838c973b 0x2e544668b9d0716 0xadc15881b51236 0x19e434887cb0eae)) (q (w 0x1f244e8856d0a66 0x13f21c6c1b50d22 0x1dc44a384170d12 0x207c11f8b59041e) (w 0x18c09887a70042 0x23fc43786d5002e 0x210407c80f514fa 0x10042d247a781fe))) (q (q (w 0x2d2c3448947041e 0x130c07a87a70eca 0x11dc2998a7d1236 0x27442b68571046a) (w 0x1f2437e8721141e 0x2c1c34887cb0f82 0x3c3b84235871a 0x26723d3c0090026)) (q (w 0x6a40cf881f167a 0xabc1198235032a 0x1040a9838d11ca 0x90a0a9c6790cee) (w 0x27520f5c1eb00c6 0x1e9211ac4c30a02 0x2d0c095438d81da 0x1be438e8240960f))))) (q (q (q (q (w 0x4c45398242967b 0xddc4428acc9697 0x90c06580de959b 0x6ec0a740df8262) (w 0x2c8e5918b38972b 0x1a425c9c1d91725 0x2e761df8a0d941a 0x37a5cfc11b064d)) (q (w 0x37e11986fd0e42 0x1aca505c8eb1415 0x2e645c54ba18a82 0x2e8e00983dc9733) (w 0x81c11e82710e19 0x46c06f832700c6 0x2334420868d05de 0xcec1ca839b0732))) (q (q (w 0x1d5c39083bd0712 0x2e74348834b0f96 0x54c17e88e5036a 0x37e33b886f1292) (w 0x21020a9c6fd1731 0x126c2a28b671682 0x111428f85710ada 0x54c48d8b7716c2)) (q (w 0x1a545c8826905a6 0x1aac35386050cbe 0x21bc4a4894b10e2 0x23344a686b911fe) (w 0x254437e83770652 0x1f044d087cb0cea 0x54e34887c913a2 0x12fc188847f0ee1)))) (q (q (q (w 0x19d45cd89508937 0x1ff41ba894b10e2 0x207c0cf88410366 0x25340a981950352) (w 0x37e020867701be 0x15bc0a9c493087d 0xf6c3c885330092 0x269c26b84f3017a)) (q (w 0x14045cb84d50dee 0x1c3643884c31732 0x24225a0c69515cd 0x102c34485b70e1a) (w 0x37c2e485c3128e 0xf4c5be865c8e1b 0x2d64173849a96c3 0x207c47288410ffa))) (q (q (w 0x6a40da819f0366 0x2c042e4870d032a 0xadc39440df81be 0xe0c59c449b8562) (w 0x89c2d6470d81d6 0x3c3dc4b678c46 0x2df649880130012 0x1d2206fc0df0d59)) (q (w 0x2da44ee4b978372 0x14a437789249733 0x2b2427b46ef8a42 0x14cc19a8b9b8d1a) (w 0x13e25d2c4c3134e 0x2e9e346840d023a 0x24445d4c0e509ad 0x2eae26189a7174e)))))) (q (q (q (q (q (w 0x24925d6c7570775 0x270c1dd4baf8d06 0x2e0c4f849c3869e 0x1bdc3a883ba9763) (w 0x2a1654281309767 0x1aa25d5c5011755 0x2eac5d74bb58d2a 0x24d45d5c94f11ae)) (q (w 0x14045d24bb781be 0x2a2a5d2c233175e 0x5541dd4a8b8e8e 0x1bdc383875102fa) (w 0x212407f812b0de6 0x130c26b80cb1516 0x27644138b990a02 0xe5426185010e0a))) (q (q (w 0x253c5db8ba5175e 0x55606f88ef126a 0x1d34545c97d062d 0x21825d2c3bd1733) (w 0x12942484bb78d26 0x2184312809d080a 0x181434a869304d2 0x220435586a70c06)) (q (w 0x6fc1e94bb992c6 0x2ee25dec2e71777 0x19f44b683770d72 0x212449a89690a66) (w 0x6fc5b04bb98a8a 0x2d8635c82e7097e 0x10406f8bb9129d 0x19f44b64bb982aa)))) (q (q (q (w 0x25a44a786b9177f 0x140426187229783 0x1a4c3fa89108e47 0x135c353860501ca) (w 0x276438289630d56 0x2f0433e896d06ee 0x253c2618501134e 0x201425f82e700ba)) (q (w 0x1aba5e0c96900ca 0x2f045d74bc38c22 0x37c0aa8935129e 0x1c8c5d74bc18082) (w 0x13d25e2c5bd12b2 0x16945e3c0f507f6 0x1e3437e8a0f025e 0x1bbc4b64bc98f32))) (q (q (w 0x15b25e5c6b90ada 0x101443046ef8dde 0x2f3632f869309e6 0x1b26097897f0d91) (w 0xddc4ec8bcd0d4d 0x2f245e586ef12da 0x14043918959041e 0xa9c13446ef8986)) (q (w 0x199c34a85b10b56 0x25fe35586a70c0a 0x2eba364c0ff0d91 0x2f144b489350dde) (w 0x24d44a78bab1782 0x2ee40aa804101be 0x1754205843e82ab 0x1bcc1d18a8a8ddf))))) (q (q (q (q (w 0x3d4372812f1092 0x130c28089a709f2 0x21825dcc40b0d12 0x2eba5e2c4a50962) (w 0x14044ec4bb99772 0x1d1c5d78bc98986 0x256410786c91092 0x2eac4a78bc11772)) (q (w 0x55606f893502aa 0x2182364c73d1309 0x12fc3a449859402 0x21244028b5905ce) (w 0x67c0d9882711de 0x5540ca81a9036a 0x10406f893512d2 0x37e34a86a48083))) (q (q (w 0x16ca0aacb690d65 0x2a141de47498c46 0x3dc5708a5a96d3 0x3c5c940f781fa) (w 0x2eae1ca831681fb 0x2f063798bb992fa 0x1da25e5c7430f41 0x1daa5e6c5410a6e)) (q (w 0x1c625e7c5410a6e 0x274c2b647199446 0x288e539812e93a7 0xb7616e82d304d1) (w 0x4c4539c9730add 0x3ac076801497a3 0x10142068ba2802b 0x2f4e16a80b09747)))) (q (q (q (w 0x257c009800f0f59 0x2f5e07283dc97ab 0x269a545c3931515 0x39400a4bd98986) (w 0x7745278458802b 0x8b25edc3e107ba 0x2f762d885ab054e 0x10da536c6f714d9)) (q (w 0x10da014c43f0052 0xe545d24bdf87f2 0xe6c2a28a04974b 0x2f8e07284d897c3) (w 0x1c41f584b30871 0x103408e84f497cb 0x2fa626583de97cf 0x15b44dec9bd0d5d))) (q (q (w 0x2c25f6c61317d7 0x2aa5f7c2d50126 0x1e743a84bf1811e 0x14cc5f54bf38b46) (w 0x1ce639c823e97eb 0x23325fbc4830c59 0xc5a5fcc8970656 0x16825fdc0ff0726)) (q (w 0x1e5a5fec47908ea 0x2cc05a808f00fa 0x1a4037879697ff 0x2cc01180b080df) (w 0xaee15d83be9803 0x2a322a1c5430add 0x27443e44a8d81fe 0x30161f682049807))))))))) (q (q (q (q (q (q (q (q (w 0x2c405980230115 0x275e0d789d68047 0x15542bfc4a30afd 0xdce3098372980f) (w 0x1a8a604c4870831 0x17f43514c0b8d6e 0x2bd60258af4981b 0x227a50dca1b0ad9)) (q (w 0x27f2607c8970b8a 0x15c2608c39b0a8a 0x3012609c64314d2 0x131426d4c0587de) (w 0x305e33d8886982b 0x163a60cc5830b21 0x45c3b74c1b8b06 0x301426e4c1d8222))) (q (q (w 0x3b4072876e983f 0x308e08384e49843 0x13524e3c9c70b41 0xfb426a4c258986) (w 0x307a614c505184f 0x13fc3954c1f8a0a 0x30ae4bd84e68e57 0x1972616c29b045d)) (q (w 0x28bc55f4c2f8976 0x2b043584a2f89ca 0x146c29a8a1a9583 0x30ce0eb83149863) (w 0x19ca61ac10709cd 0xfbc26a4c378b06 0x2c960d48b249873 0x6a42918a710255)))) (q (q (q (w 0x4f441b4a7181ae 0x3540954c3b902a 0x30fe0da812a987b 0x30ee0cf81a91875) (w 0x29e2620c3930779 0x148c2694a7981ae 0xe544cb4c4381ae 0xf6461a4c458a7a)) (q (w 0x275e29e89d6988f 0x30d4624c8ab0f0d 0x312e1ec8395020e 0x244a626c67911e5) (w 0x140c2bb4c4f8cea 0x30d447b4c518976 0x3a41f784dc98a7 0x315e33d88a898ab))) (q (q (w 0x25ec629c50118a5 0x23fa62cc3d90f82 0x316e26d867707da 0x316c62ec1ed18ad) (w 0x287a62fc513189a 0xd2c50f4c61835e 0xf646294a1f8d52 0x318e2fe83a498a7)) (q (w 0x319661a8ae30d21 0x19e447f8c2911e5 0x31a62898c678cee 0xc3262fcc5f121d) (w 0x23fc4548c6b8402 0x16aa636c6770cf6 0x2740c84c6f880e 0xd041c1814c98e3))))) (q (q (q (q (w 0x28b429e899698e7 0x31de1ca8c7587b2 0x31e62a884a30af1 0x31ee1a083750299) (w 0x2f7263ec1f711fd 0x31fe344840b0b06 0x170c2e4890311fe 0x80a640c88d0b6e)) (q (w 0xdf43554c838506 0x275634489d4990b 0x23ca643c37d0d4d 0x1a42644c67918b6) (w 0x163426d4c8b8472 0x32361f684d88b1b 0x30d2638c55518e1 0x2f7a647c7c112f6))) (q (q (w 0x12ec28186030052 0xdec3524bdf985e 0x324627f8c4c985f 0x7dc649c5831451) (w 0x31c05f8c88992b 0x136c1fb83a49913 0x31cc4544c9798ba 0x19c462e867b18da)) (q (w 0x317c62683d5192e 0x30e262ecc89189e 0x181c3544c5f8986 0x41c6248c4698db) (w 0x264e4c9812a98e7 0x264c2754c8989ce 0x1d3c4e48c429327 0xf640d48a76992f)))) (q (q (q (w 0x31744874a77820e 0x2e665cc83ba98bb 0x15b2635c0e718d5 0xafc1de4c998346) (w 0x327608384ea9937 0x13da64fc3951319 0x1832650c4f300ae 0x1c243a04ca388da)) (q (w 0x329608c84fc8e13 0x163a653c5fd0b21 0xf645164ca987da 0x32b6083812e9957) (w 0x2232657c53d157d 0x2dc445485cb065e 0x1f0434886750cf6 0x236c1ec8a2d12f6))) (q (q (w 0x32ce0fb888c9963 0x230c4878c771961 0x2e361f68b8c9963 0x135265ac559001d) (w 0x130c1f68cb78a02 0x19e447f88f31973 0x6cc52c4cbb8cee 0x23dc65d890e997b)) (q (w 0x19e44874cb19962 0x1a5428a814c9977 0x144465a8148997f 0x2c2068bc909ea) (w 0x33062528440996b 0x1a42661c6690d4d 0x322c4c44cc58f82 0x311c4bb897b0f82)))))) (q (q (q (q (q (w 0x32da623c3d9020e 0x311c645c8f70986 0x2ac59683d2988f 0x23c09d8b2900d6) (w 0x20dc63d88150fe6 0x67c61d81a90366 0x2c483885f032a 0x22341d283ed188e)) (q (w 0x27d23f9cc57065e 0x313c5c3800b197e 0x23da42fc67b1152 0x31343f9885f0a7a) (w 0x217e627890e8fe7 0x19a432f840d09f9 0x2c34a814f0232 0x28044854b2d8a2a))) (q (q (w 0x1a442b7834b0c76 0x1f0c4e883bb077a 0x1f843ed87df0eae 0x14cc2ac89dd001e) (w 0x14540a78395165a 0x6d400589070d2a 0x145648787f311b6 0x46462685011969)) (q (w 0x241c3538341028e 0x32c442f85150016 0x2cb662e890f1186 0x130c353816918b5) (w 0x317428a8b2d189a 0x217c461890f1962 0x145663b88f682d3 0x32c43f988db02d2)))) (q (q (q (w 0x5a6461890f18ba 0x315a3f9cc4b1185 0x1fcc46d86bb13ea 0x32fc0b488fb121e) (w 0x31ca3f9cc5d0016 0xe9212bc6bb04ae 0x330c633485f93de 0x95c62588db06fa)) (q (w 0x23ec461890f0fe6 0x154c0a447f382d2 0x181c1d245118a22 0x13d43548413001e) (w 0x53408c83411922 0x2c2888cbf0292 0x23da0a4cc69120e 0x243c3f985119922))) (q (q (w 0x315a596c16911f6 0x19e447984c30e0a 0x23dc0a48b2d11ee 0x243c0b488fb0fe6) (w 0x1c2418b414998ba 0x2bdc355416982fa 0x1fce2a989da8e13 0x5264878149189d)) (q (w 0x2bde0e4837502e5 0x1442596c5051899 0xeea288c8c31896 0xe4e1c98b87833a) (w 0x319a61dc2e30cb9 0x22a435d89f50cd2 0x236c33a867b1226 0xfb426e45118a22))))) (q (q (q (q (w 0x37e2fe80de9897 0x164a627c4c71919 0x19a44fa4c5d8b06 0x244c26a88db04ae) (w 0x1bf40958675034e 0x23dc0838c350f0e 0x32c0758815184a 0x23cc1f684dd07b2)) (q (w 0x95e28888c30cf2 0x284a288c5550af1 0x95c1d24a138a9a 0x319e35d89f484af) (w 0xf7212bc25718ad 0x101c21b4c699942 0x135433486a298e7 0x31ee0838baa98ef))) (q (q (w 0x29fa648c5b915a9 0xa1c3074a7f841e 0x95e12b890e9963 0x1ac265ac2c10c85) (w 0x26fc35a4cbf872a 0x331e1c189ee937f 0x315a42fc85f121d 0x244c5b8885f06ee)) (q (w 0x217e46d8631121e 0x33264618c5317b1 0x217e487867510bd 0x1a42665c3f70b2d) (w 0x25ec6644ccd8b6e 0x332a664ccbb11e6 0x244c47f81f518c6 0x19d433b85b71902)))) (q (q (q (w 0x243c66487c10d22 0xc32631ccbb11e6 0xd2c33b8c8118fa 0x1d343e083930d22) (w 0x20dc545890f1186 0xbcc0648b5701ea 0x5240f68c6307aa 0x23cc261885f1186)) (q (w 0x314c4ea41499976 0x14cc62341ed9206 0x230c62983ed13b6 0x6d44878cbb11e6) (w 0xe4e12b88fb10be 0x7dc2c88667143d 0x17f42ed8393111a 0x2fec48988ff106e))) (q (q (w 0x1f2c3ab86750cee 0x217c0da890f1186 0x25f40a4825711f6 0x16dc4d9439392f6) (w 0x22342e181ec943f 0x20dc2fe8119143e 0x19dc5fd891311fe 0x25ec1c986910cea)) (q (w 0x243c42f88c312fa 0x52465d88f30986 0x7b61f68c1a8293 0x287c44685c31206) (w 0x16dc48988ff0bfa 0x1f0434886750cee 0x32ec479890f0292 0x23ec42f88c30a2a))))))) (q (q (q (q (q (q (w 0x5264878c5704ae 0x16dc2e58cb30b25 0x13743368c590d22 0xfb433d88a918b6) (w 0x524485867911e6 0x322a0a4c90f1186 0x32c075881514ee 0x23cc45483ed0292)) (q (w 0x23ec46186790cf6 0x243c1d2890f04ae 0x95e31286548293 0xeea1c9c3571739) (w 0xfb46124515835e 0x20de1c48326902b 0x18ba42fc4c909ed 0x320c2c748c38542))) (q (q (w 0x27ba50fc66d0b26 0x1a341934a778d6e 0x2b561ec8ad49517 0x26ca5abc2810405) (w 0x170c485888d0bfa 0x28425fdc5b70b7e 0x284625d86b70bb6 0x14f456a88fb1216)) (q (w 0x283c27185a10c22 0x2fec34887c112f6 0x19e448988ff11e6 0x23dc1ec86750cee) (w 0x23ea5fdc67b1152 0xc9c1c48c75165a 0x19ec45482ef11ee 0x5245fd89030d16)))) (q (q (q (w 0x160c4e54b2d81ea 0x19d447f890b1226 0x1a442db85c90b96 0x23ec516897b0f82) (w 0x8844468c4d0a0a 0x23dc0a483d9165a 0xd22596cbfb1206 0x272c48541418282)) (q (w 0x223260dc5b70b96 0x23cc2c18c1b0656 0x19dc33c891311fe 0x25ec3e086910cea) (w 0x23dc1ec8b2d09ce 0x2fec481867b1152 0x22a662685010292 0xfe2596c0710871))) (q (q (w 0xfe621b802908da 0x3c00480130f15 0x105c5f44bfb9242 0x2fa634484f509ee) (w 0x106260dc2a10c59 0x10dc2208489009a 0x8d63448234984b 0x80a523c68b148d)) (q (w 0x163c13f8c478066 0x314e1c18812989b 0x2c3a62bc583111d 0xdc45da4b0f894e) (w 0x13245094bb584d2 0x128c257800e9427 0x19a456e86a898b3 0x41c18b4add8cda))))) (q (q (q (q (w 0x2f52631c97d18b7 0x30f25eac95f0012 0x28a45804c75832e 0x174c62b4c7d8b6e) (w 0x320623a840298af 0x2924641c53d09c9 0x322e08383190e82 0x42c3a08a4909c9)) (q (w 0x1f844c6499f933e 0x2ecc0954cb38e86 0x19415f8b689767 0x2bce579887296d3) (w 0x75c2ed85d110f6 0x1f045078cbb8b6e 0x332e33a887e9993 0x21ba5ecc50117b1))) (q (q (w 0x19e44314ccf8cee 0x33266648cce99a3 0x16dc669c69110fd 0x220a664c87f1992) (w 0x4045744cd58cea 0x335e29984e495d3 0x1db2569c22715a5 0x1d743d54cd981ca)) (q (w 0x21bc2fe8cd499b7 0x272c4314cdd8cee 0x272e33a86791106 0xfa42658a4f0025) (w 0x17f42c8858f1726 0x160c66489ca949f 0x170c43985c910de 0x21342e5887b19bf)))) (q (q (q (w 0x3352670c87f0656 0x14f43574cd58d6e 0x18443e089a110d6 0x1943f384bf0cae) (w 0xabc0ea81d7047e 0x1c845a982c110f6 0x338434888590f96 0x3324195884d10fe)) (q (w 0x21ec25f865d19aa 0xabc66488590582 0x8fc03287e716a6 0x75c34887cb0e42) (w 0xcac4268ce103aa 0x21ea66ac32910fe 0xca442c82c119ba 0x1c845a98cd519c7))) (q (q (w 0x338443f86910f96 0x2d4a66ac32b109a 0x1a443e5872119c6 0xcac4268ce110fe) (w 0x8ac52786c299c7 0x1bbc3108aff0a06 0x1bbe346840b0b06 0x184437785a310e5)) (q (w 0x21ec25f865d0cae 0x21dc0eb88590582 0x33241778329055e 0x333c670832b109a) (w 0x1f9c66a886719c6 0x2d4c11f805d00ca 0x1f2c3e08721141e 0x21fc0ea81d70d22)))))) (q (q (q (q (q (w 0x1bbe670832b109a 0x2d4a527c0650261 0x21ba664c5cb0582 0x170c2e4887318fe) (w 0x279a63fc5b7109a 0x1e7c2d14cd583ae 0x1c64664479f8e7e 0x1c660eb86b710f6)) (q (w 0x279c662c97d1989 0x3342670c1d71993 0x21bc2c181f71452 0x16dc2df85c510e6) (w 0x216438c884d19c2 0x1adc35d887f10f6 0x2c4238cc6ef10aa 0x21cc43d876d00da))) (q (q (w 0x16ec2e280e5109a 0x2f6443784d70b92 0x1db628288150986 0x21ba40accd70aed) (w 0x17144268873192a 0x12ec43d85cb0b7e 0x1db44338107102a 0x33543a08a490a0a)) (q (w 0x218c37788550e32 0x1f0434885b70cf2 0x1bbc42a8cd512fa 0x2056197884c8edb) (w 0x27d43348c29199d 0x1c663b688590e32 0x21ec3b6c5cb1029 0x1c646684c958bfa)))) (q (q (q (w 0x292c272471990fe 0x333e0fe86ce9497 0xc62664ccc910b1 0x33462db81d7198a) (w 0x279c020881510b1 0x1f043a18a0f1976 0x334408386910f96 0x1bbc42a81d70b6e)) (q (w 0x205643f871910d6 0x1941578bbb0fcd 0x1f2c390823f16a6 0x7560ea81d70d22) (w 0x16a42c78427039d 0x1a242c1866905ba 0x21cc35280df15fe 0x170c64a840d10f6))) (q (q (w 0x1040ea8c7f0b96 0x21641bb832f109a 0x21dc0e98389072a 0x219c40a86ef10aa) (w 0x73e43f871910d6 0x2f6464689db19b1 0x21bc29984c30a02 0x19e433b86b310c6)) (q (w 0x73c61987430fc2 0x21fc43386ef10aa 0x73c528882a839f 0x21ac377885503ae) (w 0x21ac0eb8c8b0e32 0x73e37788550e32 0x74e43785831395 0x21ea0eaccdf0d21))))) (q (q (q (q (w 0x75634881d50b96 0x213443789b310c5 0x16dc2dd867919ba 0x74a0eac69103aa) (w 0x74e34885b70cee 0x16a64be87c119a5 0x2bca3f3c5831711 0x218c3e08a0f046a)) (q (w 0x41c33c869110ce 0x1bbc42a81d710fe 0x75c2d4831901ea 0x21fa2d4c6ef10aa) (w 0x16a443d86b91992 0x73c377885503ae 0x7540e988728b53 0x73c38c887f0d8a))) (q (q (w 0x75c4f3897d0f82 0x74e3778855076a 0x1ae443d876d10fd 0x74c42c41cf839e) (w 0x1ac20e7c5a9039e 0x14cc55f41d38e7a 0x75e10e874883ab 0x73e0e78ccb1105)) (q (w 0x16c22d4c3ed09b5 0x1c6611186ef881e 0x163a39ec67b10fd 0xa24306474988d6) (w 0x147c597476d88e2 0x20ae33484da902b 0x1602426c2cd1579 0xe6c1dd48558902)))) (q (q (q (w 0x218e22f853090b3 0x219e29e81b50ad9 0x21ae25d85050b01 0x2b9a437c68b15a5) (w 0x124c2b7487385ea 0x180c25a865c90ef 0x21fe1be8a0090f7 0x73e0e7873d10a1)) (q (w 0x21fa39ec5030fe5 0x16ec2d247f38d72 0x21fe2dd85a290a3 0x75a441c50318f1) (w 0x141442e41d78bae 0xa76228829c90bb 0x2f82378c5e70de1 0x6c45b449b38346))) (q (q (w 0x294632f8b209397 0x2f7a55ec1b917fd 0x6ec5a44ad38d6e 0xbac12d82ec95e7) (w 0x1574228856085d7 0x16bc33085b285db 0x15862638ba88abb 0x251a2d7c37d15e5)) (q (w 0x20122d9c5c30b92 0x2442579c8a100ea 0x111257fc8a100da 0x57a590c5190a3e) (w 0x16320afc1cf01a6 0x1a9c3558b7f0cd2 0x2cbe07583830b1b 0x189407ec01301f9)))))))) (q (q (q (q (q (q (q (w 0x93412584270cb6 0xcc23682050c1a 0xa0c26b84db04d2 0x19a434a869303b2) (w 0x27dc5bf86ab0be2 0x5e2125c0eb0706 0x109e355824d8eda 0x1db6108805f047d)) (q (w 0x5e400281bd029d 0x2d2658c820502ee 0x1aaa5a9c69313ed 0x12f42c04b6988da) (w 0x2ea625d857c9713 0xc525ddc9950255 0x41c0964bdf8676 0x2b96572869097c3))) (q (q (w 0x1e9a5ffc3291639 0xe0435547a79296 0x14142bb4c338c0a 0x3ec2724c798976) (w 0x2f5e0768bd698ff 0x136c645c41d09ad 0x14f449a4c9597ae 0x33264ce896c9977)) (q (w 0x332433e899d129d 0x332e33a8962933b 0x33463f18529100d 0x334e3b886771221) (w 0x139266ac67712c5 0x42e0858cd78a96 0x250c66cc6771271 0x337e33a894499bb)))) (q (q (q (w 0x6b63f281ad1011 0x6b40cc81a10fc5 0x2400987e88333 0x15ea0d0c801001e) (w 0x13fc26a41ad90aa 0x190c13786f090ab 0x6c415d426f8c7a 0x12402684f48577)) (q (w 0x1a242058ac499c3 0x2cb61f78b2c958b 0x62a671c5470d5d 0x40466b418b8382) (w 0x33963b2840299af 0x339e25b84ab0011 0x33a647a86090d45 0x15b2675c66d09b5))) (q (q (w 0x298a676c56f08be 0x73c2fc4a63839e 0x2b460e78ad08bf3 0x1b1a105c1cf0415) (w 0x73c36546c7839e 0x1b560e786d48d97 0x1b4a52dc1cf14b5 0x73c39446d3839e)) (q (w 0x1c0e0e787028e53 0x1b42392c1cf0e49 0x73c12c46d1839e 0x2ec60e78bb084b3) (w 0x126a4f8c1cf13e1 0x73c1b2449b839e 0x3de0e780f686cb 0x25b5c1cf16d5))))) (q (q (q (q (w 0x73c05c4001839e 0x73e0e78b2a8173 0x852595c39b170d 0x233a5c3c6d30e2a) (w 0x1e22677c8cd0b76 0x218e4318cf18ece 0x324e4958c931259 0x16b23f3c5d10fcd)) (q (w 0x33ce2c182210ba6 0xa0432b848f015d 0x2eb43f04cf58c0a 0xa0c13b8656975b) (w 0x19c36386e299ef 0x1b1e0838bba80cf 0x4c004800f0f9d 0x1b5422246e3927e))) (q (q (w 0xefc1c5849a99f3 0x74c18a4cfb8776 0x33f6109861d0742 0x132c346811509ed) (w 0xa24143817899ff 0x15740ed8a649a03 0xa1c13e83d294cb 0x340e0808bba84fb)) (q (w 0x9841c34d05833a 0x14d43b54d0784b6 0xa4c30f4d098a76 0x137401284389a17) (w 0x3b426d4d0d87de 0x199c33783489a1f 0x344e11085b49a23 0x259a68ac67b12c5)))) (q (q (q (w 0x17c43524d178cea 0x1a2c6794d198bd6 0x2c7e3458b1e9a37 0x16aa68ec67912c5) (w 0x100a68fc5ad00b2 0x22e23aec76b0eba 0x26844c64d218cf6 0x17bc2f58ca89a47)) (q (w 0x22e41bb86a49953 0x17c433a867b12ce 0x34964b186a58bd6 0x4b2693c6b91a2d) (w 0x1f0c3484d298dfa 0x1a3433947b58f6a 0xbbc2f785f10986 0x34b608386e09a57))) (q (q (w 0x29ea672c6d519c9 0x1a2c2da832707f6 0x34961e78d2494f7 0x248465486770f4d) (w 0x115c229844d0cf2 0x1644623858e88a7 0x42608484e488af 0xf725d2c1071749)) (q (w 0x2e92654c031017e 0x31142744ba5836a 0x17c43544d2f8a7a 0x19dc4a54d318bd6) (w 0x252c0f885909a67 0x17bc2f5826704c6 0x17bc2f68b1e83e3 0x19dc0f888b884cf)))))) (q (q (q (q (q (w 0x130c42a4b1f8cf6 0xe6c0ce83bc90ab 0x17b43458d129a6b 0x83c4f34d378bde) (w 0x27c24f3c7cb0e86 0x18743924d3986b6 0x34ee22989628c3b 0x34ca69ec1b50779)) (q (w 0x34ac4904d338bb6 0x34fe33d86791172 0x34cc1744d4191a6 0x34ec131825f049e) (w 0x8f2127cd2512c6 0x279c348420b8416 0x287650e8c5a85d3 0x41c1ca88c50d69))) (q (q (w 0x167c5194c5b8a7a 0xe5462d853d1a5e 0x78417f4d25820e 0x274e4e983be9a5f) (w 0x17d62fb85f513e1 0x27722fbca7d0da5 0x23161ca8107118a 0x80a518ca31157d)) (q (w 0x1a944754d3b805e 0x14f464e4d4392c6 0x257c69388ea993b 0x186c3574d2792c6) (w 0x349c6a14d458a82 0x154c27f85789a4f 0x79415b82429a87 0xbdc0888aa683cb)))) (q (q (q (w 0xffc4284aa7898e 0x34cc32b42118422 0x257c12785eb0bda 0x119c5b545ed92c6) (w 0x904098803f003e 0xafc03280a70152 0x15bc400850b0a82 0x17b424984bf0ae2)) (q (w 0x1bf439086ed13a2 0x179434887cb0f92 0x349c0da889d120e 0x332c4b386b7127e) (w 0x114a00fc96312be 0x258c00f803f8b6e 0x7e66589671372 0x17740f8c1f11a41))) (q (q (w 0x257c66a89631296 0xe0c690401f803e 0x258c2f585f10d52 0x119e1c786b088a7) (w 0x114e0d384531045 0x138a2f2c5031505 0xd2c69845ed88ea 0x1f2c3ab8453077e)) (q (w 0xb044b185cb0d22 0x258c68b801f113a 0x1a9635d86a488a7 0x19424f485192c6) (w 0x11dc30b8642913b 0x252e25e8578920f 0x114c47588511a2d 0x2cca229c93f12c6))))) (q (q (q (q (w 0xdf435448518e06 0x6d40d488eb1046 0x1aba4afc5eb0be2 0x345445c46338c66) (w 0x26e435486c5159a 0x18c42f582630be2 0x114c4b3801f0aca 0x2cca229c9630cea)) (q (w 0x146e2b6856f0a36 0x2a0e07d81050da9 0x138c4aa83fb1a6d 0x114c665c01f157e) (w 0x1a443e089a112f6 0x33561ca88d312c6 0x16dc2df826712a9 0x258c1ca88d319aa))) (q (q (w 0x23aa133c453003e 0xe546a046a58d4a 0x333458f4cd592c6 0x26844bd8cca963f) (w 0x114c58f87c11997 0x332c4694ccd92c6 0x114c58f87c118c6 0x258c352826712c6)) (q (w 0x27043e0426792ce 0x258c2298b1f1383 0x99c49886a519aa 0x19d44b3893f12c6) (w 0x34fc498426792c6 0x258a352c963199a 0x7c2572c10715ca 0x7c622985b70b8a)))) (q (q (q (w 0x2afa01fc03f12c5 0x332e3e08b1f9342 0x30e40454ccd8d22 0x6fc1be8501016a) (w 0x124c40086a900ea 0x257c261856f14b2 0xe8c68e88451242 0x24c44e8839511d6)) (q (w 0xfc3488ae50f92 0x17c412f86a511a6 0x114c12785eb089a 0x259c4b18267003e) (w 0x258c4e0869084bf 0x258c33a803f04be 0x97e4bd8c22807f 0x22e2133c6910f82))) (q (q (w 0x11362298d150656 0x26e435d8c7b11d5 0x1f2c3a1844d11a6 0x24fc4b389630d22) (w 0x1d2c0348bf0889b 0x208c400816f01c6 0x6740d381b1108a 0x93e229824f032a)) (q (w 0x1a3467f8ca10e95 0x1a2464f895488a7 0xc0c3a686731342 0x19ec1ca88b90776) (w 0x23ac127845311a6 0x1aec62f84d70696 0x26e427f84c30d52 0x11344988d1d1242))))))) (q (q (q (q (q (q (w 0x258c2f785eb0be2 0x259c01f8533003e 0x14f401f424f927e 0x41c01d8318807f) (w 0xfe01f824e8607 0xeec1a586c51a31 0x159431883b5072a 0x1aa2226c95f003e)) (q (w 0x234c22688eb159a 0x17c401f89311a56 0x1f2c3ab85eb04c6 0x347449089630d22) (w 0x258c690824f12ce 0x7e00f896303e2 0x7a01fc4bd0af9 0x191200fc9630cea))) (q (q (w 0xe3c39441f188be 0x1aec642424f8732 0x11360748aa084c7 0x2c82229c47913e1) (w 0x23f434845eb892a 0x17c60db8c9a8bdf 0x1f04352c97b1905 0x17c082812c8e97)) (q (w 0x208e1ac824e9003 0x27da422c6d3049d 0x11f435748b98d6e 0x1e2429748d389c6) (w 0xaac1bc452f8ece 0x1e2664084e28ecf 0x314a475c3831645 0xa3c10b48fd86ee)))) (q (q (q (w 0x90a490c23f0486 0x2ea4213493180ca 0x331a49fc1c90d76 0xadc39249558d6e) (w 0x258e09d818892bf 0x1ac44b3c59f0635 0xd8c12c87449373 0xd8e1be893e84b3)) (q (w 0x128c25e80090111 0x5e414486070d26 0x98c1be86a70afa 0x1d1600f81c90d76) (w 0x24fe2ea84bb086d 0x27062fe85db0cb9 0x16c2550c2c116a1 0x841214acd8456))) (q (q (w 0xe7435940218032 0x2c86047805a95cb 0x2302591c33b0d65 0x1c925a8c81106fa) (w 0x165a5f8c2b90566 0xf4a629c5fd0bb6 0xa5c0464c7b86fa 0x32061a58d2e852f)) (q (w 0x331e35b86b911c5 0x7c6297846503e1 0x16545abc02b16ad 0x241c28581f099ab) (w 0x78c1af82fe83e3 0x241e10785a683c7 0x232c47183291161 0x345e333858e9a2b))))) (q (q (q (q (w 0x80a68cc5cf0b1d 0x160c68c4d1d8c12 0x22d44d688bb1a33 0x7c1344d219166) (w 0x1fd600f87f484d3 0xdc24d8c01f1361 0x7c51a4371803e 0x28de00f8a36946b)) (q (w 0xda21b3c01f06cd 0x7c4cc4369803e 0x2c5e00f8b169333 0x2251cc01f1471) (w 0x7c2d74009803e 0x27e600f89f88b5f 0x3a594c01f1651 0x7c009400f803e))) (q (q (w 0x2d8600f8b608027 0xb724bfc01f12fd 0x7c5d142dd803e 0x316600f8c589747) (w 0x339a5dac01f1769 0x7c07e4ce7803e 0x7e00f8a6481fb 0x1f62532c27116f1)) (q (w 0xb043224b798012 0x34ae1c887289a4f 0x1efa697cd010c19 0x1dca698c0090026) (w 0x4c3d247738c46 0x4c00787cc9a67 0x176421b4d378012 0x139e1fd84e69a7f)))) (q (q (q (w 0x2de6009800f16f1 0x17740f986010b2d 0x351e3db863e9a83 0x352600480130edd) (w 0x317201ac07d0069 0x3c6994d4b8ba6 0xd543944d338012 0x17f42cb434d869a)) (q (w 0x20c30643558bba 0x35360bc86a90102 0x2aa6a7c1f71a95 0xb641344d518126) (w 0x4ec1344d53859e 0x5e40b980811aab 0x70c4194d5786e2 0xecc1d882689ab3))) (q (q (w 0x86c04c805a8763 0x3576235843a9ab7 0x34c26a4c00f1a91 0xe9c1344d31801e) (w 0xdc45758268874f 0x2a0c23a844495d7 0x36c2b78b7719da 0x357e1ec853d0242)) (q (w 0x35863e685d9111d 0x20426accd591195 0xeac1d34d638652 0x34406d86d4874f) (w 0x35861f08d608757 0x31726b2c6190d61 0xde46794c5d83ee 0x2de2679c68b18ae)))))) (q (q (q (q (q (w 0x15f25bcc54f0aaa 0x9a26b3c6b70952 0x18fa52ec3b114ba 0x17f468b4d698c32) (w 0xd8a6b5cc0d0bba 0x44448843638e8a 0x35c4134745822e 0x29a653486429adb)) (q (w 0x138a6b7c53f1091 0x29244e884e51abe 0x7ce0f986ce9abf 0x35c633c832b1179) (w 0x1e0a6b9c6230b59 0x1b6c61a47838f6e 0x1a4c2aa89848db7 0x35d62aa8860930b))) (q (q (w 0x22e435b89851751 0x26160de896d0706 0x286a5d4c5551acd 0x31142724d678a7a) (w 0x27dc4134c458a7a 0x41c6224d778a46 0xe0c6b68bb29af3 0x6cc4024d7b8696)) (q (w 0x35fe05988049afb 0x30324d4c0691351 0x17742c84d818d6e 0x18241344d838bfa) (w 0x69c1ca8bb29b0b 0xe0c47788271ada 0x15726c3c34b06ee 0x34a43c34d898542)))) (q (q (q (w 0x362e0d38bb29a53 0x26ea16bc2d71351 0x26a629d849507fa 0x84e30a82130b45) (w 0x168e407837d114d 0xc343358d2f0d51 0x24440fa80850c2b 0x5e40b980370272)) (q (w 0x7d60de80cb0756 0x21821d5c67916bd 0x2bcc12949bb827a 0xeec1dc81b1055e) (w 0x29b409743b98466 0x5e4166897894db 0x2bfc0de821b04a6 0x9a41f888491222))) (q (q (w 0xbcc3678593134a 0xe0c186866f05e2 0x220411980cb1ada 0x2e5a10dc5df03ee) (w 0x12f4430865f027e 0x201458785830b56 0xb1430883fb12b2 0x18f461a898d055e)) (q (w 0x1edc52487e103e2 0xc5c39f87410e86 0x14bc22d846508be 0x25a44d285491092) (w 0x41c0a8838314ee 0x177c33c894312da 0xef209fc50b0a66 0x1c0c4b481f1856a))))) (q (q (q (q (w 0xd3c1ac8a770eaa 0x35ec23d84450df6 0x29e4295812b1766 0x142c09f8827034e) (w 0x25b44a1821b020e 0x3124272413f8cf2 0x31744ac42cd820e 0x1f84269898d07c6)) (q (w 0xc5c39d87431392 0x41c1c18a7712d2 0x209c0d389828a17 0x86c166813f0a16) (w 0x177c4a1896d020e 0x19fc62283950cf2 0x23bc46b81070756 0x19e46b88149065e))) (q (q (w 0xb3625788f4827f 0x4fe33c813f1179 0x152430d89c709c5 0xfa42cb43ab87fa) (w 0x160c6c1452b8bfe 0x4fe343813e8e77 0x165a39fc2b51ad1 0x26962ef81f907e2)) (q (w 0x21824e3c1391221 0x19842c94a79895e 0x6cc24e8570961f 0x31261d983269767) (w 0x4aa62ec22119e6 0xfec21d4cf3833a 0xff467c4d2f80ba 0x19bc2da43fd87fe)))) (q (q (q (w 0x6dc16283bc99f3 0x1aec29e89429ad3 0x1a2c62e4d7191de 0x256468d88d698bb) (w 0x338c55f89dd0c22 0x1741fd81529af7 0x1e3c0988a2d0ade 0x1ddc4e486fd12f6)) (q (w 0x137c2b285070efa 0xdc4213415389a2 0xe2e1c58d2a8eef 0x3412165c2cb13f1) (w 0x3416424877d8a96 0x19bc17a8d7304d1 0x34ae34583b1064e 0x181c1f48d170d45))) (q (q (w 0x75c1b8897e9b1b 0x4141ff8c8892ff 0x33ce0808cf29913 0x360e0ec8d8310f9) (w 0x16c26c7c2af0485 0xfec4c44d91880e 0x26262d685ab040e 0x2eea52fc1b314bd)) (q (w 0x293a6c9c101033e 0x29644b98d958366 0x34a42724d978366 0x90c3898bf09a53) (w 0x35642bd47139242 0x36661a582fe9243 0x301e6ac8c071065 0x301c490854f1a61)))))))))) (q (q (q (q (w 0x301e56c89219066 0x10ea698c53f1b25 0x2c645354d59894e 0x17c24a8b6a94d7) (w 0x286c2b7881516ee 0x1e1c37e80db025e 0x14f4272897b0f1a 0x364e310855c96ef)) (q (w 0x34aa6cdcae704d1 0x1d44264d9d844e 0xdec1bb8c469b3f 0x20ba6d0c58f0b22) (w 0x9fc1014da38386 0xb74310865a9b4b 0x1a4c34a8861178a 0xfa46238c2f1102))) (q (q (w 0x160c2fe858f0b22 0xaac5134c2f8ba2 0x369e34388bc988f 0x16c26d4c29b0ab9) (w 0x34742c94dab8452 0x8042c94d1d8b1e 0x18d43574dad87e2 0x36c600e84d29b5f)) (q (w 0x22826d9c0550b61 0x129432e4db5865e 0x1a4c16e83e901fa 0x21c207ec5910b1e) (w 0x77c42785c9194e 0x303a16ec5b703b2 0x172c4124b019602 0x199c07e4c0f901a)))) (q (q (q (w 0x3f62fe8af101be 0x36de45d85cb110d 0x255a39dc1f70e75 0x352a6dcc8990b96) (w 0x2afa6a5c3f103f2 0x3f44a74dbb8fc2 0x22042e085bd12d2 0xddc6d34dbd8b6e)) (q (w 0x4ec34a8a889b7f 0x7245bb89429513 0x35b44878961032a 0x370e29e89a29b83) (w 0x654363853d1595 0x6cc2d788049597 0x1a6c5578b771092 0x41c440890f12c2))) (q (q (w 0x37166b6832911ae 0x181c0bc8b290111 0x250c4fb82630d2a 0x32c44083d31b8a) (w 0x235c0838dc11ada 0x2f726e0c69b0652 0x158c0a784070016 0xd8c57b865f0d2a)) (q (w 0x26c46e1894313ee 0x35b45a98dc10712 0x41c11984df0196 0x3f44b4832911ae) (w 0x17442c18ccf1102 0x29f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555023565875363844),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,959366236432547868),(15,71939646596761015184359593),(16,10920940892388331790341),(17,515044718053547161499015979150),(20,1044953874766020741),(26,59243416400319521383055493),(31,1153045214564450449),(32,1026920227353051177),(51,19948751844240868136501252),(55,7084310912915574169664),(61,125357211459648),(92,207993875794555024665588318212),(111,9445872508951535780027),(123,119996218156275477900427295),(126,633901773564580930592240533666),(132,1540282755446136851),(133,188022327271455),(135,1867988),(148,1950076232314028040),(159,761166618121920597),(160,75564874335441879278280851),(164,1491011),(167,23386847556021020916383418717149540358680570306581),(169,844345228069258732472421842964),(170,436900847075967008),(175,1823994134915096582),(176,240186059803931909357631078412),(180,28412044404924499362005014),(189,125356540370998),(197,68010268423848631332905102),(204,711654512695975969),(208,981897982155816976),(214,1153045214162182304),(231,1787965339640979460),(233,20871757886),(234,210021687107687),(235,9076883578782177681577),(241,11363433064927097757716),(242,89464348029149190027550728),(245,10920940921525859852293),(246,1062977070912282837),(247,10773348927599370608644),(248,11806425149670294937632),(249,9335097462319832473769),(250,306073247541229811928248924720456154582538791997161493),(257,810742502202318980),(258,1026915284316102788),(260,1071984270166614182),(261,3300654586388159899674493626128887334977028100),(262,20804198431),(264,108203325431501441642864647),(265,13208377720715449131055),(266,10847144907794660253702),(267,10847144912193109417990),(269,344403809039359414439187616401368887517205),(278,819750800968704134),(279,1035923583082487942),(280,1035927981128999046),(282,127008023158934),(293,9445872501803636400285),(294,72544293960492768682025108),(295,1819512527936544812),(299,77380144848956864486310063),(300,307041168638452088749129302044),(303,227055460081719),(305,1139540463197888669),(307,544992735825420343),(308,102266259734690),(311,500916249433740747871160036878566971506754),(318,9445800424966601416864),(328,210013029539887),(331,9961593115210722435078),(334,557135889458790364289495687303),(337,9445602263833211363488),(349,1441187618913361937),(357,77380587377135658269483170),(358,77380587633869427754934481),(363,52292277418492987725455495),(366,9335137961177145876585),(372,4464580496828169379881),(373,1080969475564830864),(374,123160269340830),(381,837769598330101906),(385,1396163716931723271),(392,7674638256169058181253),(393,19647332212727234408218646),(418,1108009767241474203),(419,11806208974137992675345),(422,14905446628856040955950),(424,11806479192865621934111),(426,9335137994714465509540),(432,115461492544177082389938238),(434,307041168527758110209454997532),(435,869298644079460514),(436,869298643609600157),(440,1139514621251829917),(441,4169450606599632306224),(444,131957435981998),(453,14905446628856175190060),(454,76170185763930494244798588),(457,36573843258872980180303901),(463,210013029621791),(466,15301812291),(467,869299743725289634),(469,57181517570127),(472,860288145685758111),(476,6490945528430003888517541756649532),(490,80273342496835),(493,887298196832829572),(494,896305396087570564),(495,950348591616016516),(496,124804368744580),(498,262473514794756239832709087236),(508,71637415128356456358346950),(510,2150190460839210870385628521054212),(512,1468220762757849094),(513,1468229558850871302),(524,1035945575865442438),(531,633901773527669405504108732564),(546,15053020595190753755202),(548,923326993851793540),(550,1031443076219117701),(551,932334193106534532),(553,2251609936497483573855380341899308),(554,986377388634980484),(555,71335183677961894102401192),(556,119860593524899),(563,210014103412795),(564,1044953874564694152),(567,887303695062114436),(575,7674638256169192398983),(589,14905446628855839596585),(592,277330608654923736974124138512),(615,981902380739747986),(627,188029843726358),(634,999917878962077846),(637,123709488226454),(645,189338270420778747943943186849949864243758354154315796),(648,8302007725051912388767),(650,11806353092076257116189),(653,8276094665860639745236720700375072),(661,1085495068914720932),(663,2515281263158786803703400460992540),(668,12986944727088862855199),(673,12986944721041146249247),(686,1071984270166769830),(688,118761551470739),(703,9445746397715736682656),(706,53199119357155448965939336),(710,77380587539278989488464020),(721,9334903780586948034588),(724,125908377288852),(727,5192923314532387405344066262769809),(729,1035953266741813289),(739,125351909728297),(754,1013428127618302111),(756,25636462686),(757,1010193228122421061515146305602),(758,1540282755446349903),(759,4464580475937247166496),(760,11806353092076256960529),(762,2292182188181463838263381710028846),(763,1002816059063748984961822244868),(764,20771479608898944531284343423091736617),(765,13429788191944442740780),(774,1080994217999302828),(775,1135039063399170220),(778,42041703709565160949209410481622851732),(782,14610321264217631965228),(783,13503521126143398363182),(788,131957436235982),(789,131957436235950),(790,131957436039342),(791,131407076245678),(793,1720437187378135121),(844,138555311210682),(850,227055661408278),(854,125358687854678),(867,423386197419884564),(868,170980568129567),(869,1769950938648330244),(870,7969930302377627287687),(871,9335097462319832473764),(872,1751958533056086060),(873,1823994134176776196),(874,1842008532686258180),(875,7748447747163028619411),(876,1697892797337960480),(877,3837386685926659776550),(878,1932097572630618144),(879,3547445),(880,227052842434582),(881,1008926177124515936),(882,968361341193584760),(885,3481873),(886,3547409),(887,9076843046387410321543),(888,307042076661112988414421516332),(891,3449113),(893,3514649),(894,3547417),(896,3350811),(897,1842030525603495980),(898,972894631594729629),(899,3383583),(900,77380587521266241387331744),(901,3547423),(902,76472417268391341102235805),(905,402913099930024543022337191212044221743110),(907,3350823),(908,9076843046387410346119),(909,3449129),(910,3481897),(912,3547433),(913,127008492937429),(914,1783483730447679532),(915,14499618272979467206722),(916,1819512527466643500),(917,123709488275604),(920,11252991316006586122306),(922,2531609),(923,141303352131649),(924,11474343210751126437896),(925,9335137995816191828137),(926,123709487833223),(927,13577312604388730609711),(929,3547447),(930,824246153117728888),(931,1004420928095117432),(932,8560320698774741164228),(933,207264452108310),(939,3547457),(940,3187015),(941,391848904930623519),(942,262474119257666047147430658054),(944,3252585),(945,3318087),(947,131957435981967),(948,14942340130748496445506),(949,14610298737421724516418),(950,10920940922624901677063),(951,756685010740740136),(952,1026900988382969956),(953,596756921153937098066739060881),(955,5192923328738667706840363667005588),(956,2793793),(957,188029843783767),(958,47833118138388),(959,2810177),(960,3449175),(961,3023191),(962,23019241566),(964,103375185313605697942462470),(965,954843394345042004),(970,125358553669716),(971,864771401797632064),(973,34156213174255431560069158),(974,3449191),(975,1400679964231917606),(978,1134987379439861884),(979,1026940575633997924),(982,1080944183911415920),(986,24764162152),(987,3481969),(988,963850593599782998),(989,13208837140105384566888),(991,819735405523927094),(993,3449209),(994,1085495068914893005),(998,1035908187637710950),(999,1008886589873487968),(1000,3121473),(1001,71333560125763489279221905),(1003,1008885487810977801),(1004,810728206269186100),(1011,1108016365720871127),(1012,657604719426961424),(1017,1139543210634780829),(1018,4422080338314117699579800034803847),(1024,1261055727171174407),(1034,12987016787981436035104),(1035,1031448572636463213),(1041,14905446628856175239197),(1045,138003005079700),(1046,711649014467035166),(1051,9076622340864584368191),(1052,436896997979717654),(1058,262463238002884740209226858500),(1062,62870599741582824055120008),(1064,2292174757820739162940200808988716),(1066,123709488275652),(1068,1441187618913255455),(1070,1013427025019568262),(1071,9076798003793396162710),(1072,119860593524856),(1073,20605184100368234344513846969725632540),(1075,1585320401323089985),(1077,1153054010859233440),(1079,8781695141208258961583),(1081,75564874335441879613825181),(1083,1585381974309847072),(1084,8560329705973257527462),(1085,77380587593332632860598448),(1087,13208413752811003355174),(1089,123709488226464),(1095,8560329705973257527465),(1102,101553310987325458780332041),(1108,14563614787),(1109,238048428613654),(1116,9335178533710127866013),(1121,131407076245681),(1122,51682885509175),(1129,1720563080452825167),(1134,5192923329040936208371049727074460),(1141,626466575734485421168652427412),(1146,9445872513900076630220),(1148,77380587588826833606058132),(1150,1139514621720789020),(1152,8892344072204706979976),(1154,125358553636948),(1155,108202919607636518030991401),(1156,15302557817),(1158,8855464076159304409142),(1160,80273342496888),(1162,1080990362527146085),(1168,5192853996842027449721039949840414),(1176,10920940892388331913233),(1183,8892371098751481725124),(1189,1013431976445870225),(1194,9335137994716411764893),(1199,119687567144357779625852969),(1201,57430876234641815261855886),(1203,93695846661227923003334678),(1207,8855473083358559150134),(1208,139105000063037),(1209,2892057),(1210,210013029589023),(1211,3468379737510031573000),(1212,108313439240333),(1213,3383639),(1214,3383607),(1215,42540427923886377474907651819839963293),(1216,154485544902678),(1217,279253415614398484),(1218,72846082481853531339849848),(1219,3416445),(1220,609138438975003871652071530518),(1221,1261055728110796820),(1222,210014305050686),(1223,138553766936697),(1224,65892360838755939798630540),(1225,3468379737510031573012),(1226,154487692648470),(1227,23019110462),(1228,68009604521225754697244822),(1229,138003206545556),(1230,2064612),(1231,423386197889835039),(1232,3383679),(1233,51682885484566),(1234,129757741392005),(1235,972894631594729605),(1236,34155954870289456265691158),(1237,194071185047614),(1238,8744567407048492089396),(1239,8744711522236567945300),(1240,869299742987010207),(1241,495449289687171103),(1242,3137913),(1243,725145517147291678),(1244,115463853218432584549589014),(1245,7600977380114030616696),(1246,23690330206),(1247,4058720597062372016160),(1248,9445872508951535943856),(1249,3468280653921994932253),(1250,111225640025578959729721392),(1251,5866771765802279403640),(1252,3416405),(1253,292768063391170577),(1254,3579091739247999762464),(1255,9076843046387410722982),(1256,3514721),(1257,29319919527907518755242016),(1258,1040450275608510614),(1259,12986944724889839869981),(1260,118761551708365),(1261,999917878961758343),(1262,210013029670967),(1263,106389641590200916993515552),(1264,8412724170455587283040),(1265,1130533264211607716),(1266,495431697299800096),(1267,1697913688730034217),(1268,1441187618577842208),(1269,1441256888481480736),(1270,131407076188334),(1271,1153060609002873020),(1272,262470492037476332793191841836),(1273,968383332164452484),(1274,1153060609606557877),(1275,1153060609606459549),(1276,9445872479810987868322),(1277,1585320400987488288),(1278,1720437186975481918),(1279,3416373),(1280,1153060609002676412),(1281,15301845112),(1282,4058707070319363227680),(1283,423374103261872160),(1284,8449568155845845655700),(1285,981897982156210240),(1286,21542936680),(1287,3383655),(1288,1139543212849668321),(1289,1139534415481462938),(1290,77380587593332631719485609),(1291,4169428067158266871840),(1292,227055460081686),(1293,3579091739247999451158),(1294,3210026236890128506912),(1295,70126147096801536703266948),(1296,972894630655074437),(1297,163279624388616),(1298,2629929),(1299,554661822473859659052858130574),(1300,1044961022799683748),(1301,9076816018191838306482),(1302,188022998622278),(1303,508963389050642454),(1304,508963389050642502),(1305,51681207705638),(1306,851279847053607069),(1307,76171182117838041390874820),(1308,1139514621721690274),(1309,34156139369260885760835601),(1310,9445872506202756776100),(1311,1139531116677685405),(1312,9335097462319832735940),(1313,9335097462319832735908),(1314,23690199102),(1315,9224412492627606724791),(1316,3514711),(1317,423386197419933718),(1318,25637150814),(1319,1261030437799755793),(1320,14094443002827449352254),(1321,29319919527907518889558048),(1322,1544788004811014176),(1323,3468379737511575207958),(1324,12987016787982039646225),(1325,1787965337157812228),(1326,4503148070659668846165739286274198),(1327,1261061224729329681),(1328,117658348167263),(1329,945820043848148902110520942636),(1330,402943173672859393384863905456401867415558),(1331,6936818032816711508108),(1332,13023910283276955811888),(1333,75868507742891839291818125),(1334,2398355979149565411336),(1335,105563586043937),(1336,436895897662758934),(1337,1265564827913945120),(1338,14508622639546173476732936),(1339,1139543212245655740),(1340,1013429776953229432),(1341,56829324605287432133439569433671221335),(1342,1261038134985228295),(1343,1396172515172605993),(1344,170435510198327),(1345,1842020080779714564),(1346,176473763905544),(1347,2398346971950310670356),(1348,76471568700152851494854813),(1349,7932955736241568268438),(1350,1396151622304055327),(1351,436899747228860448),(1352,819741999438938135),(1353,1855518784631472160),(1354,8560320698775009263749),(1355,2398346971950310670344),(1356,1585320401323089952),(1357,1261037034869424133),(1358,6936696435076882399379),(1359,72845455256526777146785932),(1360,13577312603838974795817),(1361,1026926830060077110),(1362,963862685744357416),(1363,959367336615452819),(1364,7859137221553789517971),(1365,1445708812874547232),(1366,118761551200403),(1367,5838921759),(1368,8080520668986331078804),(1369,9076811516241478590614),(1370,1441187618913386525),(1371,1441220604597764125),(1372,210012559908895),(1373,819734300642779167),(1374,4219216619733235869011128433573952),(1375,210014305050718),(1376,24092983358),(1377,74357239914028594649227462),(1378,1040455223679320279),(1379,972895730301067411),(1380,968374535333118072),(1381,5940392071522811306004),(1382,74357498236005667501957255),(1383,6936754985170774499476),(1384,33551491928950896100589612),(1385,5132046386948918436925387528782000),(1386,1612350795985772611),(1387,13577312604388730921008),(1388,1153045214162165920),(1389,1153060609606516845),(1390,76473265985268412507922581),(1391,77379554463065167451390111),(1392,1261054627659644933),(1393,3088727),(1394,210013029621815),(1395,75564874335441879278280861),(1396,5839003679),(1397,626450254497965287935378170004),(1398,138552693194873),(1399,16913170553),(1400,9445872513900143747260),(1401,75324599894032),(1402,9076843046387410083975),(1404,1067447680156934276),(1405,14228103288),(1406,8302021240249378193558),(1407,657600871001948200),(1408,1080989266169765993),(1409,86869472370743),(1410,67102393539577835217404049),(1411,544992731664138260),(1412,8560329700476370092167),(1413,6936718953624775065733),(1414,648584321401495593),(1415,1112516666678870180),(1416,8892371098751481217159),(1417,8855464055267173736489),(1418,116558702747783),(1419,1139516821281816738),(1420,125355601207437),(1421,125356406153316),(1422,15302295673),(1423,227056735281246),(1424,59847953106111429574983815),(1425,210013029638203),(1426,436895897662758920),(1427,1080994217999302821),(1428,869296994543485073),(1429,175926223011871),(1430,7969952820925654245509),(1431,9445872502353392214173),(1432,210013231210558),(1433,123314603042287727034376258),(1434,153941627371528),(1435,64079746868077093224218708),(1436,7084396500551491420308),(1437,170428463505439),(1438,10367538570177045381128),(1439,9261373529272213880982),(1440,76471568700152851159310493),(1441,18858582120),(1442,1261025489796005893),(1443,9482446177196128600118),(1444,37887561961829607508515083702670434452),(1445,31433842382078812738453512),(1446,11806425149670160670752),(1447,15302557780),(1448,9334903781686459678748),(1449,1153060607526084765),(1450,3023129),(1451,98967322140813),(1452,968373436358566035),(1453,657605269384102008),(1454,80274080735352),(1455,15301804117),(1456,626470506219192748801013309585),(1457,869296994543140880),(1458,7121280982050014674960),(1459,74357830281905344559374511),(1460,1153060606586691772),(1461,20605184100368234123130393486312914948),(1462,436899197338763296),(1463,170428463505427),(1464,1157493281471881280),(1465,106115019767862),(1466,1585320401255530525),(1467,168798831488401544466509820643455275286549),(1468,8302039248048468779060),(1469,140754468438203),(1470,981902380337037398),(1471,9445872479811256221844),(1472,9445872482560035291284),(1473,210013029670971),(1474,8892402629997260832913),(1475,252559716987521837668862312452),(1476,1153045214161797265),(1477,1261126107458174998),(1478,125908511531156),(1479,14430150804),(1480,1720568578212225056),(1481,108312969494662),(1482,65893578449967793822720146),(1483,62870636590033325060661368),(1484,2398355985748178763798),(1485,67103352950441142610067576),(1486,4464580475937112850464),(1487,74356870862035935812698271),(1488,210013231112254),(1489,8043748802220791185540),(1490,436896996973273136),(1491,972895731106373767),(1492,9335137992516180377759),(1493,170428664832022),(1494,1724914395572043808),(1495,14228062309),(1496,63472786966907651102848931733105393708),(1497,1585329197751697425),(1498,9335115446478148223133),(1499,1139548708260118648),(1500,227053513662486),(1501,423386195876298772),(1502,77380144655278989489987729),(1503,16912416869),(1504,154485746229270),(1505,25637544030),(1506,132505782591608),(1507,999917878961037335),(1508,14430150861),(1509,2941239),(1510,14942340134597927993410),(1511,14610298741271156064322),(1512,3579091732647238598664),(1513,72845455265533976401526924),(1514,1080983771162443888),(1515,7859209291242790887558),(1516,118211795656837),(1517,5132058759699407531524040141357188),(1518,609136625549358428175966994566),(1519,1396149423549374502),(1520,1261055728110698504),(1521,7969952822025031950483),(1522,972890232742617221),(1523,999917878961954951),(1524,69823657410009289765077124),(1525,495449291633688608),(1526,4169428084752600760352),(1527,72845455265533977341075596),(1528,14610330271413866733609),(1529,1445715960505622566),(1530,1004363196553461792),(1531,131957436063918),(1532,1026920227554115624),(1533,981901280825409620),(1534,1612345848116158543),(1535,125357279076473),(1536,7674638256168252850309),(1537,3088737),(1538,959375034069352613),(1539,5192853996841621571799727810723870),(1540,1035950524204638342),(1541,1139548160853377249),(1542,1153060609606951141),(1543,8855193845888011018268),(1544,14093821435703349223455),(1545,279807698175895011507852148768),(1546,120410819035284),(1547,98967321780264),(1548,1062977070912282788),(1549,131957436039345),(1550,6752265023136403062824),(1551,8301994194459203772564),(1552,7859128219301800099880),(1553,188022797295671),(1554,72241878047170970334658756),(1555,125908578640082),(1556,125909182619858),(1557,227054990180374),(1558,1035925232349929606),(1559,5192923329041010089923486495867000),(1560,4612122917624860639254),(1561,1153060609002479789),(1562,188022327394359),(1563,9224480049372071608498),(1564,118761551708293),(1565,77380144848956864553558185),(1566,1261037034869596182),(1567,1261061226339942420),(1568,11806208971389683367967),(1569,1531277205324726301),(1570,436896996973273110),(1571,4848050557095223090990692319879318),(1572,74355690216367624021074070),(1573,125908578640020),(1574,584377824689863841435209760933),(1575,1031443076219043987),(1576,1153054010859307223),(1577,1139543212245418148),(1578,118761551274117),(1579,1040457421293019305),(1580,123709689569415),(1581,495449291163705399),(1582,594281042772498319145079922838),(1583,118761685950597),(1584,11806353092076122857501),(1585,227054990114871),(1586,544992735355519031),(1587,1139548159779283125),(1588,4990022473165680938140083596443780),(1589,8449455562006669271173),(1590,1139548160047816892),(1591,9076870068535266394319),(1592,68009715161149554038136982),(1593,8560329700476370673860),(1594,1261037034802487318),(1595,9445872506201884500164),(1596,1153054010859307221),(1597,77380587377136757713928349),(1598,72543888064555955904127017),(1599,188022797295635),(1600,1387212600152334356),(1601,188022998622230),(1602,1153060608667033757),(1603,1153060609606557853),(1604,463918592522616839),(1605,959382182707110036),(1606,1031443076219551892),(1607,207263780880439),(1608,1612350795918647366),(1609,70125593703468927250366550),(1610,7859258840735571787910),(1611,1445708812404686877),(1612,12986944728738600329247),(1613,11806208975237504303121),(1614,1540284404713701431),(1615,1720437186975244343),(1616,9076798002144061571207),(1617,1080994217999245484),(1618,74357129229057803179778183),(1619,9335137996365948010660),(1620,7342691439533838475398),(1621,188022998622275),(1622,1261055728110796808),(1623,1720437186975506519),(1624,1135039063399170237),(1625,170981642264638),(1626,111225344864159681416273961),(1627,118211795894468),(1628,15369691349),(1629,117655798030431),(1630,1585329197751713809),(1631,210014103412791),(1632,8892375597402702774408),(1633,140754468626620),(1634,20871848040),(1635,1157564208629153856),(1636,16913301628),(1637,207265525981278),(1638,544997684298965086),(1639,9335097462319832539309),(1640,9297861653862831333392),(1641,125354124558468),(1642,71335072983970160288530573),(1643,22951944223),(1644,125359358943328),(1645,3006791),(1646,15302656096),(1647,138553498476640),(1648,999917878961578119),(1649,210014103625815),(1650,30830486412040401280090116),(1651,1013429776952729733),(1652,9445872513900076433581),(1653,124808865546388),(1654,1585320401457225760),(1655,8486529194685113376822),(1656,12876304794493026664514),(1657,1261055728781877268),(1658,42041724001879494541936253008205717640),(1659,8892402627796626940069),(1660,9076870067983295602854),(1661,1000352269719158943043713048608),(1662,6912663599),(1663,999917878961954963),(1664,1067448230181314708),(1665,423386195876372500),(1666,711634717661208596),(1667,864795044384989340),(1668,119687567288493311217205314),(1669,13503521126143398363185),(1670,972894631460651141),(1671,959382182505652357),(1672,1022421581635739802),(1673,74357719596934552016576681),(1674,1008859097384534068),(1675,1130533264413204676),(1676,1085497268072390852),(1677,1071983720276615337),(1678,626467786025566774630070681732),(1679,9076870068535266394247),(1680,59244006547491298290204724),(1681,227056735281214),(1682,463924093772111927),(1683,111225344855152482161532969),(1684,423386195205193736),(1685,4888635188480499354405059534512278),(1686,227054990057510),(1687,1044949475913162761),(1688,53332152672276),(1689,1135026966690889852),(1690,175926222913567),(1691,1035947774888738918),(1692,20771337592410081520240230993746149422),(1693,810742502202318997),(1694,1441205211435089968),(1695,8523368653935823323305),(1696,1085493417432424617),(1697,8302003224201131196575),(1698,210013633912911),(1699,15680241429891399876656),(1700,981897982156013608),(1701,127008962322565),(1702,5132068672287477046336167588561041),(1703,1040457421158785193),(1704,53199193144132843315757192),(1705,1085469776657326242),(1706,6420241645857945133211),(1707,626450254129021398712042291345),(1708,8560221604188903317640),(1709,59848285192545700758487175),(1710,8744801638765108428936),(1711,129661205300313452152791061),(1712,59848580340443732211957862),(1713,869294244354244636),(1714,210014304714799),(1715,436899747228549142),(1716,11806425167262682431505),(1717,9445872508951535845545),(1718,85769960726549),(1719,711634718332543063),(1720,9482765930569507987520),(1721,74357830281905344559308966),(1722,8302039255746660786296),(1723,633901773896392580408189624405),(1724,53332152950839),(1725,7748447496214474412367967760867393),(1726,79172891058209),(1727,62870636594528677679530000),(1728,1139548160853319905),(1729,9335083949867857633392),(1730,9335119980315284979874),(1731,76471531775102666467106838),(1732,8560329690578685386918),(1733,2398355985746433851412),(1734,1153060608398893261),(1735,10921269685947455537160),(1736,9076843046387410657446),(1737,8892375605649039999142),(1738,1261061224729313297),(1739,4169401061502011736081),(1740,1387212592636002324),(1741,5071072874953927396989990335668381),(1742,4888635188480499367919156951507094),(1743,7674633757517434577041),(1744,626468995062080380993931813032),(1745,8301904120267162320926),(1746,851279296895164548),(1747,12080578645),(1748,8781695141206178537647),(1749,74357498236005667501891719),(1750,1044961022799421573),(1751,1720437187109699665),(1752,12544200348018799616005),(1753,74357498236005667501695111),(1754,106115019767848),(1755,8855247895680609230900),(1756,8855473075661977755750),(1757,237502095745118),(1758,633901771793495281203229286441),(1759,1139516821281374293),(1761,53332152926230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2694931,get4 s2694931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2694931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6a440285af104d 0x34c43638d971092 0xca446b88810a7a 0xa84203855c86c7) (w 0x181c4fc88610546 0x17444408b5304c6 0x2bde16889f88b5f 0x220436381a5100a)) (q (w 0xa8c6c44d31904e 0x1a4c25188608547 0x14cc4fa8d8d0afa 0xd8c4a185af1a62) (w 0x25a419488d707a6 0x36b40a7888101fa 0x2c0a1b1c5d10b06 0x53c56583631362))) (q (q (w 0x17442c18dad199e 0xca446b8881129e 0x1a1c45e89590d06 0x36fc34388bd1b6a) (w 0xc9c1138d9a829f 0x311c2d843638d16 0xbd418e820904d2 0x1a2c22b869f06c6)) (q (w 0x129c5cb42098b06 0x4f409c808310c2 0x35b418ec17302f2 0x1bf452f88050196) (w 0x9a22d7c4e50f0e 0xd241038611055a 0x218409e83190d5e 0x244434f84a7011e)))) (q (q (q (w 0x3845218591172e 0x333c18e83090602 0x2d7c2e885831b5a 0x16bc36381a9104e) (w 0x1bf43ef8a5f100a 0x21243c38a490e86 0x235c0838aaf09ca 0xf0c1e88da70652)) (q (w 0x35c44ac8881079e 0x53e0a786bb1286 0x369a180c1071b85 0x53a2d7c8a1065e) (w 0x3f20a7c5af1b7e 0x1e7c18c40fd8bb6 0x3f44b486130d3f 0x41c1078683129e))) (q (q (w 0x369c5b98dbd1102 0x41c51745af8b5e 0x25a46b88da716e6 0x53e0a785af0d72) (w 0x53a2d7c4bb1381 0xb7443e414f9b7e 0xf4a16ec5cb0466 0xca444442cb8596)) (q (w 0x53e33c814e8d8f 0x251a39ac73505fd 0x282a3cfc94d0b7e 0x2bc432a86930c42) (w 0x163c13f827716d2 0x17f42c1859108ae 0x170c47288ed11ce 0x16dc11985c90b96))))) (q (q (q (q (w 0x27062038d9284ef 0x194a517c3e91481 0x9a45058623094a 0x216c57880df0d26) (w 0x106c6d44a418bfa 0x28e431186530caa 0x333c2c783e91482 0x216c2e188e70b06)) (q (w 0x195a520c5fd0b6e 0x19e44774a43859e 0xec41b1414f829e 0x2b2e302826886c7) (w 0x199c34a8b670d56 0x18846374b038d4e 0x21ce439826896e7 0x1aa2623c1a71039))) (q (q (w 0xa6c32b4d318d26 0x1a545b382689b13 0xec40c84d938cce 0x30662e78c189b37) (w 0x1e6a6d4c4a70159 0x15542bb479b840e 0x15ba6dec4a31b6b 0x6c45a54497892e)) (q (w 0x1a546c24dbf80ca 0x18241d888729b0b 0x181c35148738d52 0x370e3b4824e9b83) (w 0x115e351866708ad 0x351e2e086131a8d 0xb041de8ae11089 0x34a2422c6fd0eae)))) (q (q (q (w 0xc9a694c10500be 0x1184378479b8f36 0x15bc54185ea9b8b 0x27440958ae10ada) (w 0x17ae3a887550dee 0x85a6e3c05f025d 0x9c411d82430b82 0x1b4c1cc8715049e)) (q (w 0x41409183bd077e 0x36c5bb87550e3e 0x6d46af8ba501a2 0x14f40a782c10d36) (w 0x15ec56c8b7896ef 0x21143d085a096f3 0x37262e080fb09c2 0x1aaa6e5c46b11e9))) (q (q (w 0x36161b886a71b0a 0x32d26e5cdcb0d45 0x89c6244dc59b8a 0x373615a834c9893) (w 0xfa4259808308e5 0x4e40794dcf8c0e 0x7fc140817902ea 0x1e6a079c3850d9e)) (q (w 0x21cc35483b30be6 0x7fe33086670cde 0x133a140c68b1891 0x291c1a480c70a26) (w 0xb423740c785ea 0xd262818ac4805b 0x317a237c6890fcd 0x176c29544cf89fe)))))) (q (q (q (q (q (w 0x14ae2ea89c08a27 0x2a823cdc6b710f5 0x6f46a147e78b96 0x27060ef8d8290f7) (w 0x2d9a2d7c6b70b5d 0x17545b94aa18d16 0x2d9e2df8ad6958b 0x33925b9c69b1a41)) (q (w 0xf5c1f24c4987b2 0xf961ec875c87af 0xff22fac5e70be9 0x16bc56943fd87b2) (w 0x2b4e16f8cf48ebb 0x17b213bca4104ed 0x1594490447788ee 0xc760dc831c8bdb))) (q (q (w 0x25fa490c5e914c5 0x2cbc125497f8bae 0xb5e0dc82d68497 0x17b2520c4ad15a5) (w 0xdc443945ed8d76 0xf8c1fd843690e7 0x26064c0898a87c7 0x2b2a531c54f0aed)) (q (w 0xdc435386ab0d2a 0x1294312865a9597 0x1a540f9826895a7 0x28b2597c8730cce) (w 0x194a3c0c7db0f02 0x283c4834c25984a 0x197c3358326920f 0x33962a78d7498bf)))) (q (q (q (w 0x6440c6809d1375 0x317c354860719ca 0x6f459782190766 0x22041a58357104e) (w 0x26ee33386a88433 0x10fc2ae84850c59 0x103c111805b1ab6 0x121668b86a880b7)) (q (w 0xf8e26983e3151d 0x9a462f82a71b11 0x199c34a8ccf0762 0xe0c6988bc50d52) (w 0x176c2fe8da71102 0x1bf46ca880489a7 0x275c1f18799097e 0x54c26988270a46))) (q (q (w 0x235c341894f0bb6 0x1df442481b50a7a 0x21143cc4153829e 0xf8e0da89d706b2) (w 0x317c4ac8d7717d9 0x2e5c134829b0502 0x2540c481390276 0x22046e78861094e)) (q (w 0x9ac5a981b905de 0xe641f1882706ca 0x20144a783890676 0x17ac34183bd077e) (w 0x25a436282c11b2e 0x212407a80fb02a6 0x6d43be8d291776 0x134434d84df0a0e))))) (q (q (q (q (w 0xbf41da890f12c2 0x250c29e88d71b4e 0xcac6d34153829e 0x54e46b81531142) (w 0x209c1f1c69b1309 0x134e0ce81a71092 0x2bc41348667199d 0x194c1508a3901be)) (q (w 0x253c2d785fd0bb6 0x369c44084bb0d06 0x3122283c1530d6e 0x31a2f5c6170c26) (w 0x28e41d882690d2a 0xbbc2c18281199e 0x9d431f49858ba2 0x1edc578c3bf13af))) (q (q (w 0x1f843ee8757108a 0x256430985c10d5e 0x2eec07a80fb130a 0x243c4b084d109be) (w 0x25a4160894f1102 0x53c3be88490a0e 0x1a0c19588a11a52 0x2972422cda711ae)) (q (w 0x1652582c3b1160a 0x7f43048ccf0856 0x184c2e081ff160a 0xe0c440898512b2) (w 0x12f46e78ce50af2 0x7fc635874483ff 0x6c441388050706 0xb041778195034e)))) (q (q (q (w 0x1d5c3d98af098d7 0x37242d087a1141e 0x184c64482c109c2 0x9d46e147a18b82) (w 0x32d431f83bd08c2 0x1be437d87b70eaa 0x17043d0812b150e 0x151c2a482c10c26)) (q (w 0x26146d687448f43 0x1e844ac85830ba2 0x1df44248c6b108a 0x134426f832b1142) (w 0x53c440890f12c2 0x25a40a988d71b4e 0x54e341894f0a0e 0x141e0a988c5029d))) (q (q (w 0xe546d384d31301 0x53c0838c451286 0x170434f44d382a6 0xcd23d0c20f0c26) (w 0x54c0a7830f076a 0x41c1ca8980908b 0x30d43c18640918b 0xdc2ae84030c22)) (q (w 0x2e5c48882af0492 0x9a4178830d01c2 0x1e8c667841d0eb2 0x17342c18d4b1a9e) (w 0x177c119888112b2 0x1ef2124c94f03ee 0x2e5a3acc1071156 0x1904157831d01c2))))))) (q (q (q (q (q (q (w 0x119412486130eb2 0x21342bc852f08be 0x2014579850b097a 0x6540d381b1104e) (w 0x8cc09f85df118a 0x134c4b48d87108a 0x15242a38683129e 0x21244a185070a66)) (q (w 0x1a6c083877d188a 0xe546d3890f12c2 0x187a0a9c14f02a6 0x128c004424999b6) (w 0x69c0954465895e 0x141e2078b2089a7 0x29b2285c6e10de5 0xd92297c0650362))) (q (q (w 0xeec15882b71646 0x8ea3acc1b51a7a 0xc9c36982070936 0x1e0e07a8123020a) (w 0x5e452f81b91009 0x1e8e27287870dfa 0x1c944ac85bd03c9 0x4143c18a5b0d16)) (q (w 0x253c58c87a30246 0x228448789610196 0x197c35441e583c2 0x186c25047838f06) (w 0x1e343578a5f0ade 0x25ec28c851f0dfa 0x14f42728a1b0f0e 0x25643c1814f036a)))) (q (q (q (w 0x220426884df130a 0xe2438f80d101b6 0xbbc1cd8849071e 0x1f7c3ac839511ae) (w 0x14f406b8d5f0eaa 0x17f406e88bd0d36 0x54c0a78b7712d2 0x8043a28961121e)) (q (w 0x235c42482ef03ca 0xe541cd838f0732 0x2ce40f087590712 0x1d5438f87df0706) (w 0x35c0688d5f117a 0x1a6c6b680db01ba 0x22844b081530196 0x250c0a783b50a7a))) (q (q (w 0x4bc02e843a81af 0x12745558d6883cb 0x2546d44759836e 0x1a541418b488f07) (w 0x1e8e5a986ab16fe 0x15f2422c1bd0af9 0x186450248ab8956 0xe0c3d189f68c33)) (q (w 0x5e453586a88f47 0x1adc1c18981849a 0x1d140c847a38f46 0x6f41d88ce5013a) (w 0x218419a8ae91092 0x2dfc35582010c0e 0x96c1da838316a6 0x3746c2814f117a))))) (q (q (q (q (w 0x35c0a980cb1ada 0x2224c2cb5f1102 0x8940ff8c5f18da 0xe0c44087450762) (w 0xa7443041ff837a 0x14bc4028dcf063a 0x7fc46b8395020e 0x4ec488826918b2)) (q (w 0x5cc0bc813d0272 0xb0444084df037a 0x1dfc27241ff8706 0x6742a5839b077a) (w 0x7fc424429d8202 0x2ce40fe8201053a 0x32c2688d6d0706 0x23bc1608b5f02a6))) (q (q (w 0x1adc4b488a10d76 0x35e6d380d7130a 0x235a0ffc4bf1b3d 0x53c195829d9af2) (w 0x14be6d3894301ae 0x185420382450b61 0x116c32f866710c2 0x16e422286a912b2)) (q (w 0x86c4a781f5049a 0x152409f85b7121e 0xe5408389a30a8e 0x5cc09e83e312d2) (w 0x2abc42480cb037a 0xcac46b8961029e 0x369c6b6852f0706 0x226206bc15301ae)))) (q (q (q (w 0x4fe2d988970b76 0x53e44a85c31275 0x54e2df85c3113d 0x7d644a85cb1281) (w 0x86e42385cb105d 0x1e9a16ec2dd109d 0x1dec2d843e394c6 0x15262a7857a8a5f)) (q (w 0x35a288c4a30a21 0x313460c40d78cf2 0x103c1ee45b38b06 0x22cc2dd88b48c2b) (w 0x26164f0893a8eff 0x184419383890d69 0x3d42d8855d0cde 0x268451684e507f6))) (q (q (w 0x268e29e868b12f6 0x9a22cdc59b09c5 0xf824f0ca3916f6 0x298e00780130012) (w 0x1a9a3cfc9150f3d 0x171441249158cce 0xb342204a6b903e 0x22ec2df88b4859b)) (q (w 0x2a1e342894e94db 0x15bc5ba84750941 0x1944024aab99da 0x246c34288ac95e3) (w 0x93c30c87289693 0x2d4e07d8bba8c33 0xf6082803d1325 0x13923c4c7630f11)))))) (q (q (q (q (q (w 0x138a5bbc789020a 0x2dee2b784951892 0x1f625ddc19d1091 0x2182622c1170222) (w 0x1a545238c4d898a 0x21bc2d58269080e 0xa0c517868b1102 0x160c1f6858f1452)) (q (w 0x288468e4a478ba2 0x17441f68a290a0a 0x12ac2bc4c6b8b06 0x336e1da83369913) (w 0x2ab2534ca690add 0x1ac5904aad81c6 0x8ac207811719eb 0x1bf43cc89fa9a2f))) (q (q (w 0x343c549fb8262 0x15bc4b9812a9a43 0x196a694c53f0202 0xb9c63d4d438c46) (w 0x25a46178a8698f7 0x1d9c0564c2f917a 0x26f42b784930876 0x347430880270056)) (q (w 0x17441f68a471452 0x20ac35347678b06 0x1d9c68e802f078e 0x20142e883ed1452) (w 0x249454385831b2e 0x14f445088bd01ae 0x2d8a4decc2f0c62 0x1a9c1e98a478d2a)))) (q (q (q (w 0x212441383ad06fa 0x6540cf81b30352 0xf443b349bd937a 0x22f406b8925150e) (w 0x22846b88d97100a 0x235c4de86b912d2 0x141a3b3ccdb11de 0x38c3a289110456)) (q (w 0x291c18e450781d2 0xc761be88051a9a 0x3a40718b5b0a0d 0x2c2a18ec805063a) (w 0xfb45148d1d005e 0x2a52283c5830ba2 0x2a1a4dec3f71442 0x6a4413837d0a0e))) (q (q (w 0x35c4928767032a 0x1d9e66d88ef117a 0x2c0c58b83cb1a85 0x1a2c25d886b0baa) (w 0x33942bd43cb8d76 0x1aec4db884915b2 0xf4a523c8ef1286 0x17cc51e4af795ee)) (q (w 0x22f46358a8696b7 0x30be4a180d7124a 0x16040cd84bd1009 0x250c35d8505148e) (w 0x30ba0cdc19511de 0x180c22c47678ece 0x1a2c2ea8b03158a 0x1a9c34986ab122a))))) (q (q (q (q (w 0x2d0e5a18130985f 0x22b266dc67b1149 0x19ec58e8b7307da 0x357e06b8b738cee) (w 0x19ec4534d698b32 0x2dee29e8b7a9aeb 0x4c4095806301f6 0x1bf44bd89d11002)) (q (w 0x1a443e587c10f92 0x35de2cc8d690b96 0x1d9a681c53f1a05 0x367458b4d779aee) (w 0x30be2ea8c2f06f6 0x35de3b38d77182d 0x1dce58b82270ee5 0xdf41e98a891651))) (q (q (w 0x21941d687f71032 0x360e1be8af69513 0xf4a6c3c803104a 0x36261be8acb05a6) (w 0x1f8c57b82e70ee5 0x1dce1d68d871b12 0x21f44058c7b0fd1 0x1dcc0088007001a)) (q (w 0x14f453d4773875a 0x1a9c15082270cd6 0x27e648a83d313f2 0xdf463dc67b101d) (w 0x141c43849f993f2 0x214c405868506fa 0x1a443e0897b13f2 0xeb454487730b96)))) (q (q (q (w 0x19ec418477381ae 0x65419b877313f3 0x1dce0d481b3033e 0x1fac40683ad1b05) (w 0x1dcc427888b105e 0x6cc0cf81b5032a 0x1d9c6bb83330352 0x1a442e58b728ee7)) (q (w 0x2dce33d88ac9513 0x6d46ba4d8381ae 0xfc40088d209b0f 0x174407985930412) (w 0x7840f4891b0b06 0x2c8c38940f3915a 0x172c29e80f305fe 0x137c48f88ad1246))) (q (q (w 0x1b7c39086b90aca 0x1bf440087c11342 0x3d4092837d0f96 0x35c2cc8a89075a) (w 0x35dc0ca87731b0e 0x103c67a40f38ece 0x141c58e41258456 0x19ec45d4209832a)) (q (w 0xdf410480f28e27 0x320c3b38d771b0e 0x166454487c112f6 0x31ea079c76701ae) (w 0x3cc4fc42098352 0x35dc0cf87670412 0x1d9c66d8767182e 0xeec6e683bc81e7)))))))) (q (q (q (q (q (q (q (w 0x2a2460b4209849e 0x27e62828b888ee7 0x5e2544c0e910b9 0x6425c4c07d01d2) (w 0x28a263dc555012a 0x2ca67ac5830ba2 0x348604a81910902 0x22c26bbc0ef09ad)) (q (w 0x1d9c0798d878cf6 0x2de62828b7881e7 0x362635d81011062 0x4b403289f90fd9) (w 0x305c35d867b1b12 0x16643b987cb0dfa 0x1943f24d8981ae 0x4c40958101105e))) (q (q (w 0x36240ca81c30396 0x1f2c37e8d8301e6 0x35c2cc87670ee6 0x143459940f3866e) (w 0x18443c284e28a1b 0x253c62b8d1b07f6 0x250c07986850a7a 0x1a943794767917a)) (q (w 0x1d9c46b47e58256 0x34ac25d8a148ecf 0x27644304d1b8442 0xe1a6c1c6690d26) (w 0xbd444789d91332 0xec4193866f0ce2 0x360c35386a3050e 0x88434585051b7a)))) (q (q (q (w 0x12a45db49999102 0xb6450a86a30f36 0x1a2c5818d2b050e 0xde2581c8810442) (w 0x19ac2d6888f0502 0x88434586a7122a 0x34ae2e98a86976f 0x60e435818318f1)) (q (w 0x2c0e06b89251606 0xfbc6a580730599 0x26646de87451b06 0x69c41342cd8a0a) (w 0x249458182cc9333 0x1df44248d2b01ae 0x16a166c8bd11de 0x934074891115fe))) (q (q (w 0x14446c1897100b7 0x86441381bd1552 0x866282823306ae 0x14446c1805b0d51) (w 0x141411981bd1552 0x223c61c861480b7 0xbde337867105ee 0xbdc07a8c5d150d)) (q (w 0x35c44089250a0a 0x45c54487448c2b 0x22041ab8219104e 0xe246c588268433) (w 0x1a2c62e832700b6 0x220428282f70442 0x13142038a7880b7 0x1cc61c843d0882))))) (q (q (q (q (w 0x86402d874507de 0x35c49285050c2a 0x2a1202dc6b7117a 0x94c1dc81a700ba) (w 0xdc413c827f104e 0xc9c14083890762 0xd2c44082210d16 0x341c5fb85ac8433)) (q (w 0x30e407484410cda 0x1d1442e83ef00e6 0x141417b8219022e 0x23bc44082210d16) (w 0x1adc477892500b6 0x341445e8d2b01ae 0x1d9c46b88ef059a 0xcb446b405b81e6))) (q (q (w 0x1e3202dc0f300b6 0x19dc45942199346 0x124c50a8d93181a 0x6d429e82190ade) (w 0x1a2c33d88531162 0x264a13ccd750442 0x2edc44780f507f6 0x340c418853d122a)) (q (w 0x268c54942cd836a 0x14f42b786910c76 0xaf412742f78432 0xefc1dd8b770773) (w 0x1f2c3e0875712f6 0x14f410c856f05ee 0xd2c17bc1b50b32 0x22dc45888bb059a)))) (q (q (q (w 0x35d413c82210cf6 0x16643188d5e84f3 0x160c0fc8a94859b 0x44433b87d91166) (w 0xb343624111822e 0x9e6079805b04f2 0x60c35b88531a35 0x19c461441838d6e)) (q (w 0x2c740c1811118ba 0x44606b867b115a 0x22cc4bd84e718ad 0x40467986770de6) (w 0x35d433d81111062 0x44613c80f300b6 0x60e1a783590e51 0x9e61dd83b9077d))) (q (q (w 0xb361a9835f0e51 0x3cc08885d31639 0x3ce079832d00b6 0x180c4ec86691815) (w 0x9e412a834c8223 0x14f43c482098412 0x27e455d8c0684ab 0x65435d85650a0a)) (q (w 0x16c0798cda869b 0x1a60348b2080b7 0x14141f684bd0881 0x6c44588b1d0fda) (w 0x2f840958c3f00ba 0xe542ec8c630de6 0x41c33d88ad114e 0x22c2079c05b01ae)))))) (q (q (q (q (q (w 0x1aec5bc43b99906 0x42c0ca88310772 0x1f0437e897b0256 0x35c45681070f96) (w 0x131c64380ee8773 0x141461484dd0cd2 0x1f62273c3ed0d76 0x198c20785a901c6)) (q (w 0x184440789890aba 0x1f7c09586af0352 0x1e1c52482070dfa 0x22c429e84e51496) (w 0x2c742c18d4b09ce 0x35c45680f3020e 0x3ce02d867b0bb2 0x229a30ac1071771))) (q (q (w 0x1f0430a867b0772 0x166406b80f30ee6 0x38c54e40f380b6 0x41c61f89428773) (w 0x1d9e1f38ce48c77 0x141425e85790882 0x249442488051a56 0x33cc07980d70c76)) (q (w 0x6c40ca812d00ba 0x2f0402d81070256 0x97a31dc05b020e 0x18ec477425f8a7a) (w 0xe8c631463b81e6 0x14140958a470de6 0x41c2b289250336 0x63a3bec3b501ae)))) (q (q (q (w 0x120c24082ad1aaa 0x17343b0872e942b 0xbfc146826d058e 0x184431686410c7a) (w 0x161c39987b303c2 0x183412f82530aba 0x34c42ec840f0be6 0x1ae44b48a15001e)) (q (w 0x2cc16580830926 0xb5c04789b10156 0xee417089110446 0x2014424837d1712) (w 0x6a40d9819f104e 0x4b4095805d032a 0xed411981070b32 0x250c06b89251102))) (q (q (w 0x97c37942c78efa 0x1df44a182c70b9b 0x22f402d80f30c76 0x2f0461f40f381e6) (w 0x3cc1878332858f 0x1414625405b80b6 0x223c20e84da81e7 0x18ee2ec86670cd2)) (q (w 0x2a843368c8b19d5 0x1a2c2eb897f1596 0x1d8633d89428e5f 0x199c3358bc314f5) (w 0x25ec4d08a4d0cd7 0x25fe33d894e8efb 0x25fa50ac6691851 0x16c065868501e6))))) (q (q (q (q (w 0x33ac2ec852e92ff 0x14be35188f508da 0xf6a4bfc97f0ec1 0xfcc22c800f0026) (w 0x19ec49243f387ee 0x25fe06b897f07ef 0x1df44d185d30a5d 0x25ec29e868b0442)) (q (w 0x174e5bb82088a5f 0x35ec0dc884d0eed 0x292457487df1092 0x12543b48b7715e6) (w 0x15bc10488050926 0x1d343c68a5919da 0x23bc4b4852f036a 0x25844878881104e))) (q (q (w 0x14f42cc867b11ae 0x8844d142098466 0x220439788268a5f 0x32c10483310cf6) (w 0x8264bf805b01aa 0x25ec3e587570ba5 0x6d43e089a10bd2 0x1f244e8856f0a7a)) (q (w 0x21222e9c1b50a7a 0x6d42f747779572 0x8261048336909b 0xfda297c5d70a5d) (w 0x138a104c0d70412 0x19b444743d987b2 0x176442e84d7081e 0x235c440888f8a0a)))) (q (q (q (w 0x1b1402d80cb0cf6 0x35c1fb83370412 0x25fc35b876092ff 0x191c35447618412) (w 0x35cc2d6897f86e2 0x1572526c6690cda 0x18ec20e81d712fe 0x209c52684db09ae)) (q (w 0x1a2c110867b1102 0x19ec46b41d78bae 0x1b1406a80cb03ae 0xcdc06b83f70aca) (w 0x75e02d82090ec2 0x7243538a15084d 0x141463588f88413 0x25e41d38af6884f))) (q (q (w 0x175e1be81791a02 0x253c2e381e91475 0x2b142d488a112d2 0x7144a188050c76) (w 0x2da443085d70392 0x19a434984db09ae 0x321448a86a70be6 0x2494413868b06fa)) (q (w 0x35c33d88d71102 0x75c02d80d50196 0x1f409c878a83d3 0x1e6231dc17302f2) (w 0x12743b0c0a90dda 0x141c18e8a590586 0x21240dd817900f2 0x32c08081230242))))))) (q (q (q (q (q (q (w 0x250c06b892500b6 0x25a41be832d1142 0xb4404b82ac8243 0x2ed443082270c4e) (w 0xe9c283824d1a62 0x7140bc80830102 0x28643798a5f100a 0xdf419688a10242)) (q (w 0x24944138d711286 0x1ae433d88d71102 0x75c1da81e90d76 0x16c06580d701aa) (w 0x22b4429888e812f 0x486065833701ae 0x48e04b88a500b6 0x219a0ebc72f066d))) (q (q (w 0x86417b81e982b6 0x7a210cc2210bb2 0xb043e48b9d13a2 0x86444387731b6e) (w 0x22dc2cc80d71176 0x237458e41e9836a 0x14bc3c6856f0926 0x7a419b81b50a7a)) (q (w 0x22f4452805b101e 0x25c45381231162 0x1a9c33485a883d3 0x176417b834b163a) (w 0x22dc02d80cb0442 0x22ec06b88ad114a 0x229c19b8097117a 0x75c04b81231162)))) (q (q (q (w 0x22b402d80cb03d2 0x25c45280d710a6 0x75e0828dc68247 0x229402d81210d89) (w 0x22f2090c123012e 0x25c09086311ad2 0x22b435d84268243 0x4145bd412381ae)) (q (w 0x22c429e81a909ca 0x1f244bd89d10246 0x34c19687730f82 0x32c2cc80d7019a) (w 0x48445e88a500b6 0x20aa091c0971176 0x72413186a70bae 0x19aa0f4c37d0d76))) (q (q (w 0xeb46a68aeb044e 0x141c41887ed0102 0x6540cf81b302f2 0x7a4458853d06fa) (w 0x86606b88ad10a6 0x35345da82270ef9 0x5e42838081049a 0x86452c87ed038a)) (q (w 0x27440f488b10a7a 0x1f043e4897b1342 0x203c1be832d0ee6 0x32c2cc88bb0246) (w 0x35c42988ad00b6 0x48404b88bd114a 0x214c1e588ac8247 0x30bc41841e981ae))))) (q (q (q (q (w 0x214c27280f50202 0x7a4458853d0d72 0xcb43b987c112f6 0x22f445281210246) (w 0x25e2cc80d7012e 0x1f02090c1071905 0xc3c19841239772 0x1aec10441e9812e)) (q (w 0x2e246be420986fa 0xdc01d8911025e 0x6ec1dc8a4b170e 0xc041d083a31092) (w 0x524083825f0de6 0x8244a1853d061e 0x24941be85990466 0x19ec413833301ae))) (q (q (w 0x25c0f4830f0196 0x16c06780d901aa 0x1a4c56288608077 0x1fcc48a86a70cbe) (w 0x1ae433d882706fa 0x7a402d80d50076 0x32c0798b1c8077 0x1f620f4c0d7115a)) (q (w 0x81c33184c70dde 0x292c2c185a91a96 0x8263488b1d0b6e 0x14f4104825f0f81) (w 0x41c06581e91162 0x22f419980d7115a 0x16c04b830f0076 0xd641a786188077)))) (q (q (q (w 0x2bda02dc2790582 0x1bcc0974097875e 0x8261c7849a83d3 0x524444830300cd) (w 0x9361f384da8433 0x4ba131c1071521 0x151c272430194e6 0xc760dc8d568607)) (q (w 0x20ba198c67b12d1 0xb0416287eb024a 0xb0416287ea8667 0x109e04780ac8797) (w 0x1352297c3a3133d 0x142c0954547898a 0x4044ca8c748a17 0x17f42e785b28baf))) (q (q (w 0x173e0838a5e8b67 0x77c22c84c50ce5 0x3bc26d41dd83ba 0x4c004800f07be) (w 0x186630383f308b2 0x19cc26d80c105f5 0xbee39a81308183 0x30346b5869307e5)) (q (w 0x1bbe33484d48cd7 0x136a397c54b0bad 0x4aa39ac5951a76 0x19dc44b47738202) (w 0x354c12b82688efb 0x17f4333869503e6 0x95c58b41f38bba 0x19dc438425785c6)))))) (q (q (q (q (q (w 0x7ce0f9866a8fe7 0x253236dc20f0db5 0x319c389488f8cee 0x19a439a48b78d26) (w 0x1a8c1bd83770cce 0x2f541f986070d56 0x30c0a64735916e 0x26c404e8191031e)) (q (w 0x1cbc42381c30aaa 0xdac58b88251176 0x11441bd837d06ee 0x10542da409d90fa) (w 0x2352114c6270452 0x285435348b78652 0x128c2bb409d813a 0x3ba47cc50511bb))) (q (q (w 0x23e46264979817a 0x175c413497f9852 0x26565ca81768baf 0x31da4cfc4a91b69) (w 0xf7a30cc3f30c32 0x37040078a4d88b2 0x1354556844d0cd2 0x27821f9c3f30c32)) (q (w 0x26c24846199866 0x29ee0d4882094f3 0x33ea542c1a91021 0x149c2b84a898306) (w 0x2a4e15883bc9523 0x2a0a544ca890722 0x18436a4a9d81a6 0x2d4c01e84450942)))) (q (q (q (w 0x33b45ba80d50262 0x202a01ec53d0ade 0x2a746ca4aa98352 0x297c5558c9c953b) (w 0x1f2437e897b13a2 0x41c29e87cb0f82 0x97c11c81e89557 0x2aac34881e99496)) (q (w 0x225c47f8949020e 0x207c3188aa30a7a 0x92c40f81a90496 0x19dc472867b1166) (w 0x924201423999b2 0x28b42cf829508fa 0xe5408686b5062a 0xaea086c53d1906))) (q (q (w 0x92625089f106b2 0x268408642959722 0x28ca086c97d12f6 0x4343e08691046e) (w 0x43629e8395140e 0x15bc6768b750529 0x1f2c3e4875713a2 0x8de29e89a11706)) (q (w 0x16dc09f82271345 0xa5614682370d22 0x19b408b8c950ab9 0x2a841408623044e) (w 0x1f0434885b7027e 0x18645748841052a 0x207c47f88711292 0x43446682ef0496))))) (q (q (q (q (w 0x22cc3188897036a 0x8e611c86770cf6 0x2a4a14ac3ef1a1d 0x8e466c42bb8732) (w 0xfbe1bb8c168473 0x11f611c888b13de 0xddc1bd85db08ad 0x194a22bc9ef0bfa)) (q (w 0x29bc2b784930bb6 0x19ec22b88a70496 0x14f42fe86af0c22 0x1f244e887c11342) (w 0xa1401144578d22 0x199c6d040238162 0xa162fe8c0d13de 0x11f422b85b704ee))) (q (q (w 0xc2c26d42778472 0x21dc32c4457947a 0x2e743e482af13a2 0xfb422b447d8d22) (w 0x19a42fe888708af 0x196633d89ef181a 0x1abc30881b508f9 0x170c34887c11342)) (q (w 0xd2c2fe85b3116a 0x196433d853d13de 0x30344f7866908ae 0x9de11c82770bfa) (w 0x22c223ec2d504d1 0x3034334867b08ae 0x27bc13b82390bfa 0x34c5b542398472)))) (q (q (q (w 0x9de0838a7d0256 0x115e58e837700f5 0x20cc2d9c1a91315 0x41c3f746599012) (w 0x202a44bc12b1b2a 0xf4c57b8b650b66 0x196444b80a1037e 0xca435386951a06)) (q (w 0x136c1418c048143 0x156c0c746599702 0x18340cc829f088e 0x9f41e98af704d2) (w 0x2840a681951552 0xe2432c80cb01ca 0x1f0437e89a10d66 0x2c7412586910f96))) (q (q (w 0x1a9c33486950d26 0x1df458084df0d56 0x1ec11c84570a7a 0x18e46718768829b) (w 0x223c13cc3bf04f2 0x1d5c2b78ced1722 0x32ac3e489d10f96 0x268429e85e912f6)) (q (w 0x9f658086910f82 0x6bc406824b182d 0x16c5ba8768853f 0x1c54532405b99da) (w 0x10c12a878906ca 0x16c12aca2d09ca 0x27741db888f157e 0xaec2b78b910d66))))))))) (q (q (q (q (q (q (q (q (w 0x1c843ab869b04fa 0x1df43e489d10f96 0x2e0c2f4897b1956 0x1a443e089a10a7a) (w 0x8e40a681b51602 0x9f647e85a2829b 0x300430382031479 0x8e04981bf0046)) (q (w 0x20c21f7c3ef1115 0x1fb41688cd70046 0x27442b78a590926 0x1f043e483ed12f6) (w 0x214c6db8b170d22 0xdf429e867b1176 0x9f2011c37706f6 0x8c22bc67b0352))) (q (q (w 0x268a011c239029a 0x2afc47382270ba2 0x2dd413b8a391182 0x125433d827d114e) (w 0x27442b6856f19da 0x1f043e486fd1342 0x14f434d86910f96 0x172c474885b11b6)) (q (w 0xfbc01188ed08ae 0x862011c14d0472 0x16cc0848a590032 0x1bf44bd89d1025e) (w 0x1f2c3e087c90e86 0x426083830f0a7a 0x29243ef8daf1071 0x41c084869109ca)))) (q (q (q (w 0x1b1c084c53d113e 0x221c125880d0433 0x2aac45b427d8cf6 0x7a21f7c95d1216) (w 0x22dc29e81e9820e 0x92c41283ef0d22 0x8e413e867b1176 0x32c681884287df)) (q (w 0x21d457b85a9037e 0x115e35386690ffe 0x92c32c80cb0141 0x1acc1c484570076) (w 0x1aac3538669157e 0x1bf44d089d114b2 0x1a443e587c10f92 0x8e413e83ef0b96))) (q (q (w 0x286011853d029a 0x200c04bc0971b09 0x6a40d98847104a 0x9f60ca887d033e) (w 0x1faa1f7c6ef0d4d 0x6cc417880d012e 0x654427819f0352 0x6cc57b87fe812f)) (q (w 0x2afc35988750712 0x14f44d0803b032a 0x168e114800e88af 0x2a1232cc05d1b1d) (w 0x115c125832904be 0x25c2e586910f82 0x8c0a6823904fa 0x174463740978142))))) (q (q (q (q (w 0x1abc50588e70c22 0x181c32f8693157e 0x268435586a7122a 0x172c29e86910f82) (w 0x8c04b888b11da 0x1a7a011c14d0472 0x2e443b44097841e 0x26844e88ced16ea)) (q (w 0xadc12787c10f92 0x14f45ce85ef0d22 0x160c1828c7c8143 0x209405081531b72) (w 0xd2c33d88bb0496 0x9f644f895d1216 0x6bc412824b0e25 0x53411c827d08af))) (q (q (w 0x172c5ce427d8046 0x1bbe60b869f8582 0x15bc5ba82bd10a1 0x26844e883bf1706) (w 0x1f2c3e087c90eae 0x36e411382f68fd7 0x1fac34885b702a6 0x203414681091112)) (q (w 0x14f4377824b1472 0x1a7c446884f1136 0x9f41a580230472 0xcda13ec023036a) (w 0xaec11b88250496 0x227c4ae890b076a 0x1f043e587570472 0x8c22b80230d22)))) (q (q (q (w 0x189c5ea42f78472 0x1a9c4f0869310de 0x43446a803b10fa 0x163c67a8283145e) (w 0x141a22bc3ed0b06 0x6540d788250496 0x16dc0a98db908ae 0x53411c889f05ee)) (q (w 0x60a17bc27d0046 0x92c55f880d16ee 0x18cc44382790e7e 0x33b42b7867b092a) (w 0x1f2c3ab889b111a 0x1edc3e089a112f6 0x1a443e489d10f8e 0x352214fc29f0a7a))) (q (q (w 0x197c3498c210452 0x213c353858d13c2 0x28bc33d88870b06 0x160c2c78cf50506) (w 0x16dc0a98db907da 0x2d9c12a429f853e 0xe5424a863300b6 0x1a7c15d8a070ade)) (q (w 0x1c843ab82c10d36 0x1edc3e489d10f96 0x2e0c4bd8cab0f8e 0x1a443e089a10bd2) (w 0xa7c0da853d0b96 0x534011827d05ee 0xddc6c340238472 0x283455a405b8046)))))) (q (q (q (q (q (w 0x238c160834b03ea 0x225411c894100b6 0x92c6c3405b8046 0x16e011805b103a) (w 0x6540df87d7025d 0x9560118cd8829b 0x24ec3e387b716cd 0x1b8c3e782290d22)) (q (w 0x1a4c07280ed13c2 0x17cc30486070cbe 0x1aac35389150b1a 0x184c04b422990da) (w 0x8a611488b0812f 0x5341e98389062d 0x1d0c083810b107e 0x1f044bd87cb0dfa))) (q (q (w 0x8a41578d150d22 0x7d444a82550cf6 0x238c02d82391282 0x19ec114414d8046) (w 0x534160805b03ea 0x8c44a82391282 0xf444c0402384aa 0xaf41c5405b81d6)) (q (w 0x34f20a6c3bf0776 0x8a60d78b9d1046 0x1dba11cc4991521 0x9560dc831108fe) (w 0x128213eccf10a61 0x2e442228c83153a 0x6a45ba8ced0ade 0x1ae403d429f8a7a)))) (q (q (q (w 0x2a0a17bc5650046 0x257414f438b80c6 0x1264293856888af 0x141e0318b4488ff) (w 0x2e4413b8bff1199 0x23940d4856d16ea 0x115c23f86771292 0x1f2c37e869b07b2)) (q (w 0x27443e089a112f6 0x14f458086910f92 0x11fe4d08b9084ef 0x14c63e489d10f82) (w 0x251a02dc37d00b5 0x207c02d803b163e 0x1f0433b894d11ca 0xbdc13b8b010d22))) (q (q (w 0x14f42b280230efa 0x9de3f3895c80b7 0x23aa17bc2bf1261 0x2dd45d8456981d6) (w 0x1d5c4d089d10576 0x1f043e4853106b2 0x14f434880a10f96 0x1bdc14f40a1835e)) (q (w 0x1d343a8897b1342 0x281c1c783990492 0x2dd42b784a1057e 0x1ec2124c1b50a7a) (w 0x1abc272861f1506 0x25ec4d082bb0a0e 0x1e643c687570dfa 0x170c0da853d0492))))) (q (q (q (q (w 0x11d43c040a18142 0x92629e856f1722 0x1e344bd89a111a5 0x284124c53d0492) (w 0x1ff223ac1b50143 0x2ce40dc81e105ee 0x22cc07583830ad2 0x1a443e587210cf6)) (q (w 0x207c5748841076a 0x252447f863108ea 0xbde33b877d00b6 0x9a411581fb0ee1) (w 0x4ec09c83270502 0x2c640bb818102fe 0x233459c868b05de 0x43407583830ad2))) (q (q (w 0x207c17b813f0076 0x6d4574884108ea 0x252402d83b50efa 0x19dc31888ff10e2) (w 0xd6415b83be82ef 0x1a442e189210303 0x1e443ab89a10f86 0x6bc67687990f1a)) (q (w 0xd8a0fdc4430a7a 0x3d434582ef1b26 0x1394466884104d6 0xe0c0868ab91242) (w 0x22cc2db813f0b86 0x26843e1867b0d22 0x33b43c6879112f6 0x110c0fd881f036a)))) (q (q (q (w 0x1df4318853d02ee 0x1b1433b887100b6 0x1594011805b076a 0x436194803a80b7) (w 0x4244448b1f1132 0x137c55286910f82 0x8c44586b9113e 0x86401d41098aca)) (q (w 0x1ae408481531b72 0x4262b280231116 0x41c44c810d1111 0x25ec4d084e5157e) (w 0x227c26f8aa50f82 0x4362b280230d72 0x3524044848304a9 0x333c0bc882f1312))) (q (q (w 0x131c2628a2f1b5a 0xf44083852f0cc6 0x36e426d8ceb079e 0x16dc0a980eb0d8e) (w 0x43433d8691110e 0xfb4084880d06fa 0x222c35c84df154a 0x42602d85650046)) (q (w 0x195c21d81e10cb1 0xfec1f685db18a6 0x218c67184e30c22 0x15b42b78493053e) (w 0x2dc4474853d0a62 0x1a6c31886b90bfa 0x16c2b2802301ae 0x1f2c39086fd0212))))))) (q (q (q (q (q (q (w 0x27443e089a112f6 0xf92086c6910f92 0x333427184e50086 0x115c28e84950bd2) (w 0x1bf41ec856d0ade 0x1f044d0897b0f96 0x14f434887c913a2 0x2d1c194871282ef)) (q (w 0x90210cc69b020e 0x41c541821700c6 0x1e2420187150eca 0x10c10c8abf0c72) (w 0x338c27184e50532 0x14c436288631662 0xf642b6856f0bd2 0x1f2c39080d70d36))) (q (q (w 0x27443e089a112f6 0x4340bb86910f92 0x14f42b280230212 0x10c29e8cec8087) (w 0x10e34887c913a2 0x1ae42fe81ed11cd 0xca40f488d4821b 0x4344768db90076)) (q (w 0x16dc2e585c30a7a 0x159401181090086 0x19ec45a404380b6 0x5de29e8b1e8213) (w 0x139400780f51a41 0xc7426283af05a2 0x3ac38941e989b6 0x373c3d6806b03d2)))) (q (q (q (w 0x211c4018b890772 0x14f40cf81b306fa 0x1ae40ca887d104a 0x7a61f685650046) (w 0x29ec01d825f1ac5 0xec08441ed963e 0x1efc6d588ce842f 0x41c13183fb15d6)) (q (w 0x18240ec858b0402 0x1aa418684e509c6 0x198c3348671098e 0x3ac19484db19d6) (w 0x7b41be8177042e 0x6a40f483ed032a 0x1a443e0897b00b6 0x2fba0bbc53d0086))) (q (q (w 0x33ac43986a902de 0x176c25f858f0cce 0x216c46086c50bfa 0xcd20f4c83507da) (w 0x29bc3f881e9061e 0x8c0bb819f0366 0x10c0ca805b0aca 0x13142d183de82ef)) (q (w 0x3ac26d8aeb0cc6 0x36b4607821b0772 0x67c5178377199e 0xfb42c1803b0352) (w 0x8c35c81531b72 0xb742db81950aca 0x170c08688ec83d3 0x16dc0f4888b0b96))))) (q (q (q (q (w 0x1594011804302ee 0x14742b6404380b6 0x17459a410d8a6a 0x176c2c7843b19d6) (w 0x17f427183fb07da 0x1f044bd87cb0dfa 0x1f244e8856f0926 0x159401186c50d22)) (q (w 0x14f402183b500b6 0x16a20bbc043036a 0x163c33681e98612 0x19ec44383ed18a6) (w 0x16c2fe81770b6e 0x254c0fd80a083db 0x163c2c189031042 0x6d42e185b707da))) (q (q (w 0x18c40bb804303da 0x80a050c05b0bfa 0x1aa407480eb070a 0x314c2c7866719d6) (w 0x16c2fe80a107da 0x8c36281770b6e 0x10e02183b50aca 0x15bc2b6851d1665)) (q (w 0x2863098ce280b7 0x5340c1839103e1 0x1ae461d414d8ed2 0x1954241866a82ef) (w 0x177435c82e302ee 0xcac45d41778bfa 0x300c34841ed91aa 0x7ee11c814c83e3)))) (q (q (q (w 0x1b5210bc1071879 0x1a42067c0d9019e 0x10ea10cc1070e96 0x273210dc5df07da) (w 0x5dc58e42418a4e 0xfec10d41778086 0x1fb458e80751462 0x1e342b78a590926)) (q (w 0x229c0bb88bb163e 0xec08480430cf6 0x1b403987ac80eb 0x1da4148822882ef) (w 0x1f2c3ab810d046e 0x1f044bd83d91342 0x1a443e489d119da 0x290c597410d8492))) (q (q (w 0x214c34d88b3135a 0x338c30886771176 0x1784086880f10c6 0x15b42b784931176) (w 0x35c4d08249114a 0x33b457488310d36 0x25ec1ec87c913a2 0x19ec66586910f82)) (q (w 0x268410c80430bd2 0x8a603a86910f82 0x2cc467183990c3d 0x2ddc01e87af10c6) (w 0x254c45a82490ba6 0x15bc2b68ced0452 0x25ec4d089d107b2 0x1f2c3e087c90dfa)))))) (q (q (q (q (q (w 0x35c34d80750d22 0x230201ec53d0076 0xf410c8043065e 0x1d4195804280eb) (w 0x28240bd4075807a 0x43440880eb0706 0x1f044d085e90432 0x10c01e80750d22)) (q (w 0x1f044d0832b157e 0x1d601e80430d22 0x1d2114c5df1451 0xcbc02140758a7a) (w 0x2ddc3d74237807a 0x2cc467182990c3e 0x35c34d810d10c6 0x25ec124807511a2))) (q (q (w 0x15b42b787c11342 0x1a443e489d119da 0x43610c82371182 0x18cc408873f0305) (w 0x9e43628b770496 0x15bc676810d0c62 0x25ec4d089d10f6e 0x1f043e487c70eae)) (q (w 0x230412486910f96 0x1d401e8565046e 0x1d629e821911a2 0x1d2086c677128d) (w 0x1d6021803d0656 0xf403a832b0291 0x2c7c467403d8086 0x2d1c348803b0f82)))) (q (q (q (w 0xb5c4d882cb065e 0x2e241dc87bf0a7a 0x20445a888330fde 0x10c34d88571182) (w 0x6a40da81950432 0x1d601e81b3033e 0x2ed20ffc19503fd 0x1bc55e82d70c9a)) (q (w 0x2b2c07480e30f2e 0x23b417281ff1aae 0x216c40988350fe2 0x6d40ca8043065a) (w 0xf40d9819f0352 0x239a037cccd00ea 0xec29e806f065a 0x1d401e81b50086))) (q (q (w 0xf602180750656 0x26b407e82570cd5 0x16dc34d88530efe 0x19ec35c85bb0b7e) (w 0x1be01e803b0086 0x1bc03ac67b14d9 0xec084803b007a 0x33ac2c7406f9aea)) (q (w 0x19ec69288a483ff 0x1be01d810900de 0x239211bc3ed18a5 0xfb41aa4249865e) (w 0x10c124825583ee 0x349401e85bb04af 0x954677426380de 0xf4021859904c6))))) (q (q (q (q (w 0xcbc473425580de 0x1bc33b825684c7 0x19dc39d88cc84af 0x95412b8d79119e) (w 0x23b212ac06f0086 0x95e13185bf065e 0x253427286350f09 0x97c3c6856f0cee)) (q (w 0x98e01e81070a7a 0x95c13cc1f719e9 0xa64131890c8533 0x954037803d0086) (w 0x25bc13c890c84c7 0x1bc12a82631af2 0x922037c03d0086 0x95c03a42638cee))) (q (q (w 0x95e12a803d0086 0x95c02182630075 0x9e414c803a84f3 0x95401e804304ae) (w 0x35d2037c06f036a 0x1bc021832b065a 0x18641678d4284ab 0x9e6195803a84af)) (q (w 0x2c7214cc00907bd 0xa7e03780430656 0x19bc3308245064d 0x20c41d88c45048b) (w 0x3662165c67b15d2 0x199c67586a90196 0x314c165858e85af 0x16dc1f689a51a82)))) (q (q (q (w 0x17f412a806f007a 0x10c318829f1382 0x95603780430656 0xf4021832b00e9) (w 0x239201ec25500de 0xea03ac8ed0b8a 0xf212accf503ee 0xf6021806f04f2)) (q (w 0x70c3498ad30ac5 0x3362021c9f505a6 0x267c1f1406f807a 0x14cc61142798cee) (w 0x2b8c14fc6b718f2 0x1bc09f817b0d22 0x232c1748cc6827f 0x24ec0118895029e))) (q (q (w 0x285460542cb807a 0x4fe09f85fd0596 0x822165c03d1b0d 0x4c42f783bf02be) (w 0x1f2c37e8757034e 0x176c0ff42098d22 0x33640ffc5fd07da 0x23ec104881d01d6)) (q (w 0x8c6638895127a 0x3ec09542e3807a 0xe3c24d815f0da6 0x1d5c0d385ef077e) (w 0xb9634887cb0dfa 0x3ac0dc81ff0ad1 0x1943fd82e5103a 0x24f447d82e300c6)))))))) (q (q (q (q (q (w 0x2ba441f86b9112a 0x7fe01e8023198e 0x17f41f685db0909 0x7fe0ff834b00de) (w 0x1db449c81e1046d 0x1f2c390803d0422 0x84634887c1141e 0x7fa11bc6d30305)) (q (w 0xb2c01e88950422 0x53e01e893b029e 0x222a0ffc32900f5 0x176c61242119b46) (w 0x2c72165c5fd07da 0x12ec165813f03fe 0x137c0a786b70a0a 0x4462828110827f))) (q (q (w 0x2ba4171c6771081 0xb2c09f811104f2 0x53c35b85050976 0x27439a413f89be) (w 0x53e0838096813b 0x127c1df80a30485 0x1bc43ba827504e6 0x32d423084770e4e)) (q (w 0x26843db8ce316ce 0x1f1c3ab872112f6 0xb0434887cb0f82 0x57c0c140a38c26) (w 0x14cc108857a84f3 0x25ec44f8abf19ae 0x54c34887c11342 0xf444a888b0d76)))) (q (q (q (w 0x84601e88950a0a 0x16543548c81110d 0x32c336866915ba 0xf2c0e085108597) (w 0x17cc3038b671a92 0x32c679882f0596 0xfb461480f30a8e 0x1b7c3db82110efa)) (q (w 0x1a443e587c70dfa 0xf444a889f0a0a 0x90a108c13f02a6 0x1c9c1398775113a) (w 0x190c23084770de2 0x25ec3e5872116ce 0x184c67187c70f6e 0x9ce34887c11342))) (q (q (w 0x22c4194814f1195 0x1cdc01e88e30cf6 0x54c01e89410046 0x1ea011c211027e) (w 0x70c4fc414f8d76 0x335c13988411626 0x19dc47f894911ca 0x84401e869b111e)) (q (w 0x8c34887c112f6 0x8c0a7813f02a6 0x11040268436829f 0xba609f888e8597) (w 0xba433b88ff0145 0x1f1c3db814f04ee 0x54c01e869b0d22 0x15da051c211027e))))) (q (q (q (q (w 0x1edc31e849303aa 0x1a443e087c71342 0x274476414f8c26 0x54c35185f3029e) (w 0x27661486690a0a 0x15e40a7c533163d 0xb0c3f884bd0382 0x23b466b8273106a)) (q (w 0x27435d88db11d2 0x1a6c34887c112f6 0x14142c38153007a 0x75608b8326813b) (w 0x21cc3d683b3044a 0xb92174c87d089a 0x141c15d80fb046e 0xba441281a709a6))) (q (q (w 0x242c42389e711aa 0x1bf467988010eae 0x1f1c3db82770f96 0x2b5413942378d22) (w 0x10242aa8a7884e7 0xb0413942e98c22 0x283c3db8277046e 0x27434887c10f8e)) (q (w 0x19a433884c70196 0x161c61480f30cc6 0x84401185050146 0x4fc01e869b02a6) (w 0x210a04ec10d0047 0x181c69b8dbd0e5e 0x321c35188b51042 0xfb42a386bb18ce)))) (q (q (q (w 0x27461486690a0a 0x28e01e80231276 0x28c0a9c2fd066d 0x34dc62c82e88423) (w 0x17cc30383df0c7e 0x84445a8add01da 0x1bf43db8cf31086 0xb0434887cb0f8e)) (q (w 0x131c06580a311ce 0xfb461480f30a8e 0x21d44ab8505013a 0x8c49d8db91132) (w 0x22ca011c03d027e 0x8c33d86770492 0xe544dc8c8e813b 0x26843e58743020e))) (q (w 0x12c400440a38f82 0x36f41f1413f894a 0x1adc28281110976 0x23341958b1a8423) (w 0x8c34880a30cee 0x237813a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,207993875794555023565875363844),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,959366236432547868),(15,71939646596761015184359593),(16,10920940892388331790341),(17,9335088446320591970391),(20,1044953874766020741),(22,108313439338637),(26,59243416400319521383055493),(29,139103724535895),(30,1139527811834060887),(31,1153045214564450449),(32,1026920227353051177),(33,348491185451042871219562734583453582745761),(45,8276094662233603991441753449431069),(51,19948751844240868136501252),(52,59848063818106017361830023),(55,9335079445171671081047),(58,8855464081656862548032),(61,125357211459648),(75,4169432591648145350678),(78,76473044619837022843625536),(80,1720437186975457367),(81,1697913690206511159),(92,207993875794555024665588318212),(96,5071211535724414080147698201575604),(99,5071174397523272421231499501068471),(103,1842008535035191302),(107,16979255381),(111,9445872508951535780027),(121,125909182619796),(123,119996218156275477900427295),(126,77380587593330981445533858),(132,126455917781094),(133,188022327271455),(134,126459139006566),(135,1867988),(136,1139543211977121997),(144,188022998622263),(145,207262304362518),(146,8523220008206863573127),(148,1950076232314028040),(159,132505782591621),(160,75564874335441879278280851),(164,1491011),(166,435580207154399965940830382033066233430045),(167,227064117338215),(169,12886278197),(170,436900847075967008),(175,1823994134915096582),(176,240186059803931909357631078412),(180,28412044404924499362005014),(187,1080956829100482672),(189,125356540370998),(192,11806208965891655467037),(193,14905446628856040898589),(197,68010268423848631332905102),(204,711654512695975969),(205,9335011833994803675169),(208,981897982155816976),(214,1153045214162182304),(231,1787965339640979460),(233,20871757886),(234,74355948493304303359090823),(235,1261055727171272711),(238,9224480039474923405475),(241,11363433064927097757716),(242,84633367599131830759194646),(244,1031441426750546085),(245,10920940921525859852293),(246,1080956826818101300),(247,10773348927599370608644),(248,23690420328),(249,633901773933556344464419922082),(250,8855446054064213532768),(253,3925366735148544090211014647609288722236047389),(255,1026921332502110272),(257,810742502202318980),(258,1026915284316102788),(260,20106723629176317500464726857595551750),(261,3300654586388159899674493626128887334977028100),(262,20804198431),(264,76473450448213247698133092),(265,13208377720715449131055),(266,10847144907794660253702),(267,10330568524685056933917),(268,544992736026746935),(269,8449568166842102784136),(276,1031448573777354916),(278,819750800968704134),(279,1035923583082487942),(280,1035927981128999046),(282,127008023158934),(283,626467181525704891136121561175),(284,12987016787980898795549),(288,29319919505396118359113757),(290,8375677594009993519254),(293,1153060607123431581),(294,117112082899092),(295,1819512527936544812),(298,9335092958719332655191),(299,5192923329041046992427079574036642),(300,307041168638452088749129302044),(303,227055661408311),(305,1026920232185176128),(307,544992735825420343),(308,102266259734690),(311,500916249433740747871160036878566971506754),(315,13577884568688433569833),(316,262463238002875734110222065670),(318,2515281262251981731506388558430236),(320,8523220018653901873302),(322,77380587593332633128935592),(328,210013029539887),(330,117112082702469),(331,9961593115210722435078),(332,65894242622850079749456006),(334,819721109389369409),(335,103372492715043311019810871),(337,5192871332535827907674167399800992),(349,1441187618040913952),(355,436884901674008596),(357,1044953874766004359),(358,14905446626656480772125),(363,762647537465770511650624282660),(366,1139503075641204841),(369,125354929758238),(370,164714279970264386747873036308354311438340),(373,1080969475564830864),(374,123160269340830),(381,2213847999418753777672),(384,3579091732647238615048),(385,188022595969046),(392,7674638256169058181253),(393,19647332212727234408218646),(398,76470978287233507569860753),(408,16107044917),(409,4685689755278333372197042794143774),(418,1108009767241474203),(419,11806208974137992675345),(420,127008694296791),(422,76472860084831300314644513),(424,11806479192865621934111),(426,9335137994714465509540),(432,115461492544177082389938238),(434,307041168527758110209454997532),(435,869298644079460514),(436,869298643609600157),(440,1139514621251829917),(441,4169450606599632306224),(444,131957435981998),(453,15089828501748629823497),(454,76170185763930494244798588),(457,36573843258872980180303901),(463,210013029621791),(466,15301812291),(467,869299743725289634),(469,57181517570127),(472,860288145685758111),(476,7859159740101816459411),(490,80273342496835),(491,32040223973969267557703684),(493,887298196832829572),(494,896305396087570564),(495,950348591616016516),(496,124804368744580),(503,9445872495206566756540),(505,633901773121796015282944852148),(507,14227767349),(508,71637415128356456358346950),(510,262474421489161483201370275844),(512,1468220762757849094),(524,1035945575865442438),(531,62870046294216368882516103),(546,15053020595190753755202),(548,923326993851793540),(550,1031443076219117701),(551,932334193106534532),(553,2251609936497483573855380341899308),(554,986377388634980484),(556,119860593524899),(562,123709689569413),(563,210014103412795),(564,1044953874564694152),(567,130857387729111),(574,8892168410377017901201),(575,1860180166660710432),(587,12986944728737727643665),(589,14905446628855839596585),(592,277330608654923736974124138512),(615,123709488275589),(617,1261043631737978900),(627,76473007712838081375010948),(634,999917878962077846),(637,123709488226454),(643,1261030437799829509),(645,247718872373968916),(646,1010193228122421061514877747227),(648,1013428677307007135),(649,132506520756388),(650,11806353092076257116189),(653,8276094665860639745236720700375072),(661,132506654990502),(668,12986944727088862855199),(673,12986944721041146249247),(675,120411020501188),(676,9445746396066468855967),(686,1071984270166769830),(688,118761551470739),(703,9445746397715736682656),(706,53199119357155448965939336),(717,12618072903707244871767),(721,74357461319995124302078087),(724,125908377288852),(727,1139543212245655728),(729,10330613578273650876436),(739,125351909728297),(742,154487893975095),(743,10330613578273650974737),(747,5755924634635549974559),(754,1013428127618302111),(757,4169464099250867585028),(758,626465669925668022271630295070),(759,4464580475937247166496),(760,11806353092076256960529),(762,279807395833728110513388732462),(763,1002816059063748984961822244868),(764,20771479608898944531284343423091736617),(765,13429788191944442740780),(774,1080994217999302828),(775,1135039063399170220),(778,227054990139447),(780,9445872508948314439842),(782,14610321264217631965228),(788,131957436235982),(789,131957436235950),(790,131957436039342),(791,131407076245678),(797,4300336349791824989207301058510932),(844,138555311210682),(847,4464621008333759127584),(850,227055661408278),(854,125358687854678),(868,170980568129567),(869,1769950938648330244),(870,7969930302377627287687),(871,9335097462319832473764),(872,1751958533056086060),(873,1823994134176776196),(874,1842008532686258180),(875,7748447747163028619411),(876,1697892797337960480),(877,3837386685926659776553),(878,1932097572630618144),(880,227052842434582),(881,1008926177124515936),(882,968361341193584760),(885,3481873),(886,3547409),(888,307042076661112988414421516332),(891,3449113),(893,3514649),(894,3547417),(896,3350811),(897,1842030525603495980),(898,972894631594729629),(899,3383583),(900,77380587521266241387331744),(901,3547423),(902,76472417268391341102235805),(907,3350823),(908,9076843046387410346119),(909,3449129),(910,3481897),(912,3547433),(913,127008492937429),(914,1783483730447679532),(915,14499618272979467206722),(916,1819512527466643500),(917,123709488275604),(919,47832312832029),(920,11252991316006586122306),(924,11474343210751126437896),(926,123709487833223),(929,3547447),(930,824246153117728888),(931,1004420928095117432),(932,8560320698774741164228),(939,3547457),(940,4169401060404111065105),(941,391848904930623519),(942,626470506219336878835851903152),(944,106690655276233193636855816),(945,3318087),(947,8302039252997411954808),(948,14942340130748496445506),(949,14610298737421724516418),(950,10920940922624901677063),(951,756685010740740136),(952,1026900988382969956),(953,1261055726567284756),(955,1720461927127900225),(956,2793793),(957,188029843783767),(958,125355600846888),(961,7637672709877039988872),(965,954843394345042004),(970,125358553669716),(971,864771401797632064),(973,9335137996365679403184),(974,3449191),(975,1080990369707925609),(976,508963386433019926),(977,626466576951970530033482834068),(978,1134987379439861884),(979,1026940575633997924),(982,1080944183911415920),(986,24764162152),(987,3481969),(988,963850593599782998),(989,13208837140105384566888),(991,819735405523927094),(993,3449209),(994,1085495068914893005),(998,1035908187637710950),(1000,3121473),(1001,71333560125763489279221905),(1004,810728206269186100),(1010,436896994758410260),(1012,657604719426961424),(1017,15302156409),(1018,4422080338314117699579800034803847),(1024,1261055727171174407),(1034,12987016787981436035104),(1035,1031448572636463213),(1045,138003005079700),(1046,711649014467035166),(1051,9076622340864584368191),(1058,9445746397715199418525),(1062,4464580493529634553916),(1066,123709488275652),(1068,1441187618913255455),(1070,1013427025019568262),(1071,9076798003793396162710),(1072,119860593524856),(1073,20605184100368234344513846969725632540),(1075,1585320401323089985),(1077,1153054010859233440),(1079,8781695141208258961583),(1081,626473226191561373581543989405),(1083,1585381974309847072),(1084,8560329705973257527462),(1085,8302003224201131188381),(1087,13208413752811003355174),(1089,123709488226464),(1108,14563614787),(1109,9445746397715132317841),(1116,9335178533710127866013),(1121,131407076245681),(1122,391848905400385556),(1134,1153045214564909263),(1146,9445872513900076630220),(1148,1153045214564884687),(1152,8892344072204706979976),(1154,125358553636948),(1155,124825649627337669183201321),(1156,15302557817),(1158,8855464076159304409142),(1160,80273342496888),(1176,10920940892388331913233),(1183,8892371098751481725124),(1189,1013431976445870225),(1194,9335137994716411764893),(1199,119687567144357779625852969),(1201,57430876234641815261855886),(1203,93695846661227923003334678),(1208,139105000063037),(1209,2892057),(1210,210013029589023),(1211,3468379737510031573000),(1212,810733704968315012),(1213,3383639),(1214,3383607),(1215,77379702077554002400739448),(1217,279253415614398484),(1218,8486529217774857560160),(1219,3416445),(1221,1261055728110796820),(1222,210014305050686),(1223,138553766936697),(1224,65892360838755939798630540),(1225,3468379737510031573012),(1226,4422043195277604745055464609431692),(1227,23019110462),(1228,85769960562721),(1229,138003206545556),(1230,2064612),(1232,3383679),(1235,972894631594729605),(1236,34155954870289456265691158),(1237,194071185047614),(1239,8744711522236567945300),(1240,869299742987010207),(1241,495449289687171103),(1242,3137913),(1243,725145517147291678),(1245,139104060465340),(1246,8560320698775210991749),(1247,4058720597062372016160),(1248,1139536611148849264),(1249,3468280653921994932253),(1250,111225640025578959729721392),(1251,5866771765802279403640),(1252,3416405),(1253,292768063391170577),(1255,9076843046387410722982),(1256,3514721),(1257,29319919527907518755242016),(1258,1040450275608510614),(1259,111225344864159680141066285),(1260,118761551708365),(1261,999917878961758343),(1263,106389641590200916993515552),(1264,9445872475962495828130),(1265,1130533264211607716),(1266,495431697299800096),(1268,1441187618577842208),(1269,1441256888481480736),(1270,131407076188334),(1271,1153060609002873020),(1273,968383332164452484),(1274,1153060609606557877),(1275,1153060609606459549),(1276,1153045213960470673),(1277,3579060207449847005192),(1278,1720437186975481918),(1279,3416373),(1280,1153060609002676412),(1281,15301845112),(1282,4058707070319363227680),(1283,423374103261872160),(1285,981897982156210240),(1287,3383655),(1288,1139543212849668321),(1289,1139534415481462938),(1291,4169428067158266871840),(1292,227055460081686),(1293,3579091739247999451158),(1294,3210026236890128506912),(1295,70126147096801536703266948),(1296,972894630655074437),(1297,163279624388616),(1298,2629929),(1299,554661822473859659052858130574),(1300,1044961022799683748),(1301,9076816018191838306482),(1303,1139538264443338957),(1306,851279847053607069),(1307,76171182117838041390874820),(1308,1139514621721690274),(1309,34156139369260885760835601),(1311,1139531116677685405),(1312,626470506219255790949660500104),(1314,23690199102),(1315,9335025344793685786654),(1316,3514711),(1318,65894242622850078675615876),(1319,1261030437799755793),(1320,14094443002827449352254),(1321,29319919527907518889558048),(1322,1544788004811014176),(1323,3468379737511575207958),(1325,1787965337157812228),(1326,4503148070659668846165739286274198),(1327,1261061224729329681),(1328,117658348167263),(1329,124809201172684),(1331,6936818032816711508108),(1332,279807698175895012607363776544),(1333,8855464061865653248028),(1336,436895897662758934),(1337,1265564827913945120),(1338,14508622639546173476732936),(1339,1139543212245655740),(1342,1261038134985228295),(1343,1396172515172605993),(1344,170435510198327),(1345,1842020080779714564),(1347,15301804085),(1348,1000352269719158940293994381341),(1349,7932955736241568268438),(1350,1396151622304055327),(1351,436899747228860448),(1354,8560320698775009263749),(1355,2398346971950310670344),(1356,1585320401323089952),(1357,1261037034869424133),(1359,72845455256526777146785932),(1360,8892375605650314944687),(1363,959367336615452819),(1366,118761551274131),(1367,5838921759),(1368,8080520668986331078804),(1369,9076811516241478590614),(1370,1441187618913386525),(1371,1441220604597764125),(1375,210014305050718),(1376,24092983358),(1377,74357239914028594649227462),(1378,1108018014988288207),(1379,972895730301067411),(1380,968374535333118072),(1382,74357498236005667501957255),(1383,6936754985170774499476),(1384,33551491928950896100589612),(1387,13577312604388730921008),(1388,1153045214162165920),(1389,1153060609606516845),(1390,76473265985268412507922581),(1391,77379554463065167451390111),(1392,1261054627659644933),(1394,210013029621815),(1395,75564874335441879278280861),(1396,5839003679),(1397,626450254497965287935378170004),(1398,138552693194873),(1399,16913170553),(1400,79172890599433),(1401,75324599894032),(1402,9076843046387410083975),(1404,1067447680156934276),(1405,14228103288),(1406,8302021240249378193558),(1407,657600871001948200),(1408,1080989266169765993),(1410,4503148070054836992469201363058833),(1411,544992731664138260),(1412,8560329700476370092167),(1413,6936718953624775065733),(1414,648584321401495593),(1415,1112516666678870180),(1416,8892371098751481217159),(1418,116558702747783),(1422,15302295673),(1423,227056735281246),(1425,210013029638203),(1426,436895897662758920),(1427,1080994217999302821),(1428,869296994543485073),(1429,175926223011871),(1430,7969952820925654245509),(1432,210013231210558),(1433,123314603042287727034376258),(1434,153941627371528),(1435,64079746868077093224218708),(1436,7084396500551491420308),(1437,170428463505439),(1438,10367538570177045381128),(1439,9261373529272213880982),(1440,76471568700152851159310493),(1441,544992731664121864),(1444,125358554120276),(1445,31433842382078812738453512),(1446,11806425149670160670752),(1447,15302557780),(1449,423386195876282387),(1450,3023129),(1451,98967322140813),(1452,968373436358566035),(1453,9445872502352251224173),(1454,80274080735352),(1455,15301804117),(1456,626470506219192748801013309585),(1457,869296994543140880),(1459,13577348635934797389872),(1460,1153060606586691772),(1461,20605184100368234123130393486312914948),(1462,436899197338763296),(1463,170428463505427),(1465,116560313131092),(1466,1585320401255530525),(1470,981902380337037398),(1471,9445872479811256221844),(1472,9445872482560035291284),(1474,8892402629997260832913),(1475,252559716987521837668862312452),(1476,7859159740101682143365),(1477,1261126107458174998),(1478,125908511531156),(1479,14430150804),(1481,108312969494662),(1483,62870636590033325060661368),(1484,2398355985748178763798),(1485,67103352950441142610067576),(1487,74356870862035935812698271),(1488,210013231112254),(1489,8043748802220791185540),(1490,436896996973273136),(1491,972895731106373767),(1492,9335137992516180377759),(1493,170428664832022),(1494,1724914395572043808),(1495,14228062309),(1496,63472786966907651102848931733105393708),(1497,1585329197751697425),(1498,9335115446478148223133),(1500,227053513662486),(1501,86869472190497),(1502,77380144655278989489987729),(1503,16912416869),(1506,132505782591608),(1507,999917878961037335),(1508,14430150861),(1509,2941239),(1510,14942340134597927993410),(1511,14610298741271156064322),(1512,3579091732647238598664),(1513,72845455265533976401526924),(1514,1080983771162443888),(1515,7859209291242790887558),(1516,118211795656837),(1517,5132058759699407531524040141357188),(1518,609136625549358428175966994566),(1519,1396149423549374502),(1520,1261055728110698504),(1521,7969952822025031950483),(1522,972890232742617221),(1523,999917878961954951),(1524,69823657410009289765077124),(1525,495449291633688608),(1526,4169428084752600760352),(1527,72845455265533977341075596),(1528,14610330271413866733609),(1529,1445715960505622566),(1530,1004363196553461792),(1532,1026920227554115624),(1533,981901280825409620),(1534,1612345848116158543),(1536,7674638256168252850309),(1540,1035950524204638342),(1542,1153060609606951141),(1544,14093821435703349223455),(1545,279807698175895011507852148768),(1546,120410819035284),(1548,1085497268072390820),(1549,131957436039345),(1550,6752265023136403062824),(1551,8301994194459203772564),(1552,7859128219301800099880),(1555,125908578640082),(1556,125909182619858),(1557,227054990180374),(1558,1035925232349929606),(1560,4612122917624860639254),(1561,1153060609002479789),(1562,188022327394359),(1563,9224480049372071608498),(1564,118761551708293),(1568,11806208971389683367967),(1569,1531277205324726301),(1571,1008892084880941089),(1572,3763487110841554223108),(1573,125908578640020),(1575,1031443076219043987),(1576,1153054010859307223),(1577,1139543212245418148),(1578,118761551274117),(1580,123709689569415),(1581,495449291163705399),(1583,1130507972356915350),(1584,11806353092076122857501),(1585,227054990114871),(1586,544992735355519031),(1587,1139548159779283125),(1588,4990022473165680938140083596443780),(1590,1139548160047816892),(1592,68009715161149554038136982),(1593,8560329700476370673860),(1596,1153054010859307221),(1597,68009715161141307633746065),(1599,188022797295635),(1603,1153060609606557853),(1604,8302034751047723122833),(1606,1031443076219551892),(1607,207263780880439),(1608,1612350795918647366),(1609,70125593703468927250366550),(1610,7859258840735571787910),(1611,1445708812404686877),(1612,12986944728738600329247),(1613,11806208975237504303121),(1615,1720437186975244343),(1616,9076798002144061571207),(1617,1080994217999245484),(1618,74357129229057803179778183),(1619,9335137996365948010660),(1620,7342691439533838475398),(1622,1261055728110796808),(1623,1720437186975506519),(1624,1135039063399170237),(1625,170981642264638),(1626,111225344864159681416273961),(1627,118211795894468),(1628,15369691349),(1629,117655798030431),(1630,1585329197751713809),(1631,210014103412791),(1632,8892375597402702774408),(1633,140754468626620),(1634,20871848040),(1636,16913301628),(1637,207265525981278),(1639,9335097462319832539309),(1640,9297861653862831333392),(1641,125354124558468),(1642,71335072983970160288530573),(1644,125359358943328),(1646,15302656096),(1647,138553498476640),(1648,999917878961578119),(1649,210014103625815),(1650,1013432525396369528),(1651,1013429776952729733),(1652,9445872513900076433581),(1653,124808865546388),(1654,1585320401457225760),(1657,1261055728781877268),(1658,127008962683044),(1659,8892402627796626940069),(1660,9076870067983295602854),(1662,6912663599),(1663,999917878961954963),(1664,1067448230181314708),(1668,119687567288493311217205314),(1669,13503521126143398363185),(1670,972894631460651141),(1672,1022421581635739802),(1673,74357719596934552016576681),(1675,1040432129908023431),(1676,1085497268072390852),(1678,626467786025566774630070681732),(1679,9076870068535266394247),(1681,227056735281214),(1682,463924093772111927),(1683,111225344855152482161532969),(1684,3579060207449847095316),(1686,227054990057510),(1687,1044949475913162761),(1688,139104060399804),(1689,1135026966690889852),(1690,175926222913567),(1691,1035947774888738918),(1692,20771337592410081520240230993746149422),(1694,1441205211435089968),(1695,8523368653935823323305),(1698,210013633912911),(1699,15680241428791552245801),(1703,1040457421158785193),(1704,53199193144132843315757192),(1705,1085469776657326242),(1708,8560221604188903317640),(1709,59848285192545700758487175),(1710,8744801638765108428936),(1712,59848580340443732211957862),(1714,210014304714799),(1715,436899747228549142),(1717,9445872508951535845545),(1718,85769960726549),(1719,711634718332543063),(1723,65289853518020263967604868),(1724,53332152950839),(1727,62870636594528677679530000),(1728,1139548160853319905),(1730,9445872502350774812829),(1731,123157382897760),(1734,1153060608398893261),(1736,9076843046387410657446),(1737,5132071149981424160061995609325730),(1738,1261061224729313297),(1739,4169401061502011736081),(1741,549700692145365843807275499662),(1746,851279296895164548),(1747,12080578645),(1750,1044961022799421573),(1752,12544200348018799616005),(1753,74357498236005667501695111),(1757,237502095745118),(1758,1153045214162182303),(1759,31434469602905265302306833),(1761,262470492037476332793661743148),(1762,33615920458638984961565922998374854480223581601833),(1765,9445872513900076630225),(1767,1139536613564719249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2694931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ec1088ae91081 0x27401e8237130a 0x4141ff84e88423 0x9260e3894a846f) (w 0x19dc33d8bf91165 0x8443cf86910146 0x2760118233013a 0x18c44e081f31b01)) (q (w 0x19b411441f38d6e 0xcbc45842119852 0x9ce01e88e30cf6 0x22c4051832b1195) (w 0xf413986910cf6 0xd540fb8d8684e7 0x9cc2df894107da 0x7e41084273807a))) (q (q (w 0x7dc10842e989ce 0xba21aac8a705ef 0x9cc33d8355065e 0x86a174c023013a) (w 0x6c417b87ed097a 0x4b409583fb00ba 0x2c7a17bc0cb1856 0x3cc17b85a109c2)) (q (w 0x19ec05181ed0c26 0x1f2c3e086fd141e 0x27413981f30d22 0x1102051c2e90046) (w 0x5dc3d681ed98b2 0x8442a384c703f2 0x16fc28283ed1852 0x9cc0f980a30b6e)))) (q (q (q (w 0x43404ec023013a 0x41c19588ce8147 0x274197810882ef 0x2eac46741098046) (w 0x19ec45a81770656 0x239c34887cb0e86 0x42604e80230212 0x7e43e6806d03d9)) (q (w 0x30a41088547098e 0x16dc051850507da 0x8c04e893b0212 0xb0c4984023807a) (w 0x28e01d8022813b 0x1c62084c6150f81 0x5de33686630bb2 0x7b63548b270619))) (q (q (w 0x7ce42e85a31471 0x1a420fcc1ff02f5 0x41409741098212 0x136a0ffc1a70412) (w 0xa0c334860d16d2 0xddc5c08c670d56 0x84619a82098d76 0x1a443e586fd03fd)) (q (w 0x7b423686a883ff 0x25ec14f81f884e7 0x1bc05186910f82 0x2b644fc81a083f3) (w 0x1aec2888549034a 0x1414445882f101a 0x31643f4429f832a 0x319c4fc85810d26))))) (q (q (q (q (w 0xb2174c5050d76 0x2cc056843904f6 0x1fc420784bd011e 0x1941748797106a) (w 0x262c02e8195053e 0x39407680eb17c2 0xc3c08582110196 0xb603785050046)) (q (w 0x216c085c1f303d9 0x19c433684c507ce 0x137410486630cd2 0x17b20f9c50509ae) (w 0x2da4194834d0ee6 0x141435d837707de 0xb40f980cb00f6 0x1f0437e897b03f2))) (q (q (w 0x28c01186910f96 0x116451c402d80de 0xcd45bf8aa1158a 0x307c331866d098a) (w 0x1754088850509ae 0x1dc203dc6b71866 0x17458881f38cee 0x32c07280ed0262)) (q (w 0x1a443e586fd00f6 0x8c35b886b032a 0xed403785050146 0xf9c08541f9805a) (w 0x19a4338866d098a 0x141426b84dd0cc6 0x75611581d48217 0xb041a58ab51015)))) (q (q (q (w 0x21f442781ed0e1a 0x19a433883e703b2 0x141426b84dd0216 0xccc4f5410b876a) (w 0x1a2c1778c1d064e 0x2224417822b034e 0x3b4610889f101a 0x60c17241ed81d6)) (q (w 0x202409287e28413 0x1b4c10480151022 0x19403180f501f6 0x1d5c15d81310256) (w 0x32c4008cf301d6 0x49634887cb0dfa 0x20444048d170fc5 0x4940d381b1002a))) (q (q (w 0x33cc30a81ed04ee 0x1edc08580cb01d6 0x1f043e387570dfa 0x8c0fc86910f96) (w 0xe94016806f0146 0x9941308618805b 0xb413180a28217 0x1adc25d8256824b)) (q (w 0x42409241ed8bb2 0x494195817a824b 0x772016c02d0146 0xf9c42e81db1b22) (w 0x198c334866d02ee 0x14142ec84d709ba 0x15742078bd6824b 0x188c03d865b0536)))))) (q (q (q (q (q (w 0x31e425d86190086 0xb7458086b710d6 0x1fcc0f640438b6e 0x137c0168b1d0086) (w 0x231203dc02300de 0xcbc03a81a70196 0x494075807b14d6 0x2c7426f802d0086)) (q (w 0x243203ac02300de 0x10c03d80750656 0x137c037802d163a 0xb0436c402d8046) (w 0x103c6ac40438d22 0x13141ef8af50dc6 0x1fec0f48663098e 0x1a443e58721013a))) (q (q (w 0xf444a81f51282 0x28bc12a81e103b2 0x17441f6858f0bfa 0x33d405182010b06) (w 0x10da01ec02d0046 0x3941ef8c59081e 0x141460f8c290a8e 0x18240518201007a)) (q (w 0x17440ec858f04aa 0xb42c18cf507da 0xffc4bb40238046 0x235a016c10500be) (w 0x19c4139403d84be 0x16a02fc4dd0cd2 0x17642d8406f8daa 0x13fc27940758816)))) (q (q (q (w 0x32e44a4407b8986 0x258433c8677123e 0x18bc67b40a3925e 0x49612d84470962) (w 0x2b9a0bbc5551911 0x51a0eec65f0cca 0x5fc061834102ca 0x36b448841e98d4e)) (q (w 0x12ec39e84211b96 0x12ec6148dca83db 0x7b41c341f58d26 0x13d433086a719d2) (w 0x7a40a1814510be 0x6f4349844b1426 0x15dc25d857b0386 0x7a626281f4828b))) (q (q (w 0x51449a41ed924a 0x5162bb81ed01ae 0x224400f841b1a9d 0x16fc2e58611123a) (w 0xdbc34886410b6e 0x1d4c45687c30f6e 0xd2c1df867b0ea2 0x124c3538dcb19d2)) (q (w 0xb1435185f31246 0x237c3fb84bb1246 0x1a4c22580d70046 0x372c6d688ac803f) (w 0x16fc33084210726 0x115448e885f09ea 0xd24162814302fe 0x245c4918a130e7a))))) (q (q (q (q (w 0x219440c88df0fee 0x7040a2801f0d26 0x15ec0ca81bd0386 0x5120a1c5770976) (w 0x15dc0f481430cf2 0x1a4c22588f48287 0x5fe1328146828b 0x369a0fac3c70d4d)) (q (w 0x1a9c0b281cd13ea 0x1a4c25e89351426 0x35c0a185770af6 0x8c47041f98cf2) (w 0xf1c0e6420991be 0x59434986a7097a 0x15dc0a1857b0a2e 0x22b20b2c6930d4e))) (q (q (w 0x20640e689f50e5e 0x27dc5b942119076 0x245c0f6821104ab 0x15ec34981650992) (w 0x15dc25e81e90286 0x1a4c12a414383f2 0x7a633d88ae82cb 0x27dc0b2802309fe)) (q (w 0x1fda0b2c1430d26 0x7b60ca81a5007e 0x7e60f4802316e5 0x2872108c6150e99) (w 0xcac4638255872a 0x1a9c1a580651122 0x8c0e087f70d26 0x172c2e489ae84af)))) (q (q (q (w 0x231c195889103fe 0xd2c351825704aa 0x1a9c01188f3123e 0x7a0ffc6930d36) (w 0x20ec0ff857d007e 0x8c40c81ed15d2 0x7e4633820902ca 0x141448b401f8d26)) (q (w 0x50c2818143003e 0xfe008817e803f 0x50a0b2c059064d 0x5fe35d854d0a06) (w 0x22ba0f6c37b0d55 0x24d20fcc8ad01ae 0x7fe4fa88af0cf6 0x956011867b03f1))) (q (q (w 0x95e01180d70f15 0x7d635d869303e9 0x5fc35d869303fd 0x35c282892483ff) (w 0x175c424426383fe 0x15ec2a48533117a 0x7fc0fa89f504c6 0x7fc12a86930d76)) (q (w 0x1aec349817f13ea 0x5fe35d8693190e 0x7d645680231179 0x121c68641ff87ee) (w 0x25fc27384a304ab 0xca41f984470d76 0x98e011817f0d76 0x98c4a7868503e9))))))) (q (q (q (q (q (q (w 0x7fc19480230a0a 0x1a1449541f58652 0x101427941ff915e 0x13fc2678d7684c7) (w 0x6b422c42658986 0x9941be81c916d2 0x21a443284ff10aa 0xf6a132c6bb0022)) (q (w 0x2f245d38ba3158e 0x130c27f8855099e 0x9945a481ff02fe 0x7fe0bf81f50652) (w 0x2372139c3c70d55 0x2dcc49242778aa2 0x15441f9427b8652 0x130c27f84cf1736))) (q (q (w 0x33fc634429f926a 0x133c1f9855100f6 0xb7634684c309fe 0x5fc16e81e9053d) (w 0x9940ff827b0d76 0x5fe0fa817f0652 0x98a0f4c6791221 0x369a0fac5510a06)) (q (w 0xf7a0ffc17f0652 0x7d45f38cff0052 0x1a3428184a3080a 0x15442bf42638aa2) (w 0x2e8c49f42658a06 0x245ea8d3707b6 0x9ee281800f0026 0x5fe0bf867903fd)))) (q (q (q (w 0x2fea0ffc5cb1245 0x16d214fcb7d01ae 0x1a1c3ec42dd8cda 0xba633c88d685cb) (w 0x4c22c83db10a9 0x12dc6738bfb001e 0xcce33d87d885ef 0x2fea0a1c54d0285)) (q (w 0x47a1a6c4d50cf2 0x1a244ea84f30aa6 0x50c1a643558a06 0x21841a6c6bb0a06) (w 0x140c0a183db089e 0x19e45b943638d76 0xe1e13b800e86f7 0x1aec281814306c6))) (q (q (w 0x13ec0e1811e86c7 0xe46006845904ca 0xe441b1838707bd 0x1aec281814302fe) (w 0x10e41e38b6886c7 0x1aec56c84af0092 0x2cfa1c3c40d0a06 0x369c49243918cbe)) (q (w 0x10341c88c671792 0xe4435143938a06 0x319c1bd8392874b 0x10342818bc90722) (w 0x2e041724387870e 0xe1c224878b03b2 0x2f2456c81c901e2 0x3c628186bb06c6))))) (q (q (q (q (w 0x1aec0a180130012 0xc08f41d98a06 0x185c35a42e581e2 0x36c409843638a82) (w 0x27243cc86fd01b6 0x6409540db8f1e 0xe545cc4019825e 0xe4e36286aa870f)) (q (w 0x5021d7c1cb0165 0xd820a0c69506d6 0x1caa1b0c65f0cd2 0xa3c18a436b81d6) (w 0xf741ef84f2851f 0xf6634287708797 0x1e921f1c6c30cb9 0x19e43c543e58cea))) (q (q (w 0x232406b88c687ff 0x106e33c82088807 0x17ea00fc54f003d 0xd1a221c7030f52) (w 0x8c48c44578362 0x77c2d8447581ae 0x1a2420581db83b6 0x8c0fc41df90d2)) (q (w 0x17f460c41f9915e 0x121633c886488ef 0x1d3224fc6751109 0x19d448844b79a46) (w 0x139e58f87cc89c3 0x1c0088cb903e5 0x1c12b87b9001a 0x1c488800d0022)))) (q (q (q (w 0x2444242800d0022 0x127c0068011000e 0x3400380111222 0x6d41608b4a800f) (w 0x7ce0e18ade801b 0xefa1aac40b06a9 0x293a242c2c50362 0x12f42f244f38362)) (q (w 0x14c608d8b048a5f 0x184c10385b50f99 0x1efc358831b0c22 0xf8427e80f50236) (w 0x152600383df07ba 0x21540f4c1e90f15 0x1f322b4c00707b6 0x16364c6857f8d12))) (q (q (w 0x1b8a2d1c67f0f15 0x113c22a8569036a 0x13e22dac0070892 0x1c1ef83dd0a02) (w 0x1d4123843c8ba7 0x1f343d385011452 0x172c2df85c50ede 0x11541f086910b6e)) (q (w 0x112422783dd07b6 0x1d648883ff000e 0x1a243e685bf0d21 0x1b8a03ac91100ea) (w 0x14cc2a986b513be 0x91c2c684fc848f 0xc5c07a80ff105a 0x1d0c4d089d1077a)))))) (q (q (q (q (q (w 0x1f2c3e087c90eae 0xf7422a839500ea 0x1c1ef8449089e 0x184468940758b6a) (w 0xf844fe86b50f9a 0x3582123c00707ba 0x1f6c3e186910b7e 0x281c160876f048e)) (q (w 0xffa123c00707ba 0x20b42a286e309fe 0x14cc27e83cb0236 0x112422783dd08aa) (w 0x1a34488800707be 0xffa27fc0750f7e 0xe6c416811b0ba6 0x24442da84ff048e))) (q (q (w 0x1d603a87bf0d1a 0x91e488850107fd 0x37606e832f0fb1 0x18f4648847b0be9) (w 0x10e42ef84930ee2 0xf741ed83d5087a 0xf5630985bf000e 0x32c26c80dd0f15)) (q (w 0x1edc1ea805d025a 0x1f1c3b786fd141e 0x1a4404b87cb0f82 0x16fc00383df07b6) (w 0x115422780751416 0xf7427a80f50892 0xf9206ec533000e 0x37429b86e3069a)))) (q (q (q (w 0x282c1ef83db048e 0x112422a844f00ea 0x1efc1d0839d000e 0x1a243e689110d1a) (w 0x37434484e681bb 0x1f342df86910f82 0x18b206ec9110d12 0x4b62d885ab054e)) (q (w 0xf7409685d119a5 0x113c06e863107c2 0xca43df4247800e 0x1d41978a0a869b) (w 0x1c22a8449089e 0x1f040a784fc873b 0x244404b869101ea 0x1c06e83df07ba))) (q (q (w 0x1f341ce876f0b82 0x1d4505834d048e 0x1c2248455089e 0x1d0c6dd40758666) (w 0x113c03a8860812f 0x1d6003844908aa 0x331206ec67f0f49 0x1a242d585490b6e)) (q (w 0x1844309882d0f9a 0x1acc35885330a8a 0x1b8c03a83dd07c2 0x113c22489110ad2) (w 0x1f3203ac00708aa 0x18c42db85bf025a 0x1c22783dd07c2 0x4b648885bf0afe))))) (q (q (q (q (w 0x1a443e089a100e9 0x19a03ac12d1222 0x168c3d2412d81f6 0x14a400a84da829f) (w 0x1e9412b8860802b 0x115403a8b7d09c2 0x91e0038449089e 0x34042ca827f159d)) (q (w 0x9fe2a88ca084af 0x25b2199c54d1941 0xe7606b834d8cfe 0x1d6a1eacae91091) (w 0x12cc21d43e1855e 0xffe3a48a3687cb 0x11ac10180270875 0x11ae51b858f0506))) (q (q (w 0x2d3223dc06b084d 0x69c26cc69d0fa2 0x6dc1a344e786ba 0xd1e5118242836f) (w 0xc6227fc5250ae1 0xcc51045258e72 0x15266d98bdc8a6f 0x104634484111585)) (q (w 0x10ea2b4c4c717c5 0x15fe25f840f00d6 0xefa2c6c5050af1 0x217a1aec35d0356) (w 0x101400445a38a9a 0xe5456045b59746 0x6741cd89e48b8b 0x25c18c45d38582)))) (q (q (q (w 0x12e45f74097841e 0x46408983ca8633 0xe6c50b411397d2 0x12e629684e68797) (w 0x139e346811b1565 0x6cc52f849d14e5 0x175e2ff8d188a5b 0x179608d868d09f9)) (q (w 0x34620f8c1f10ae1 0x191c35345e98c02 0xe6c35a45ed8d52 0x32e40fc45f58a8a) (w 0x7e645e837b117a 0x17ee2a2819f0add 0x160c2e882a70b61 0x18a431686890816))) (q (q (w 0xfac04284728c1b 0x22f40fc8b1c810b 0xfae0dc853083f3 0xfb426380e309b5) (w 0x18564da86908a63 0x187e2a28a451931 0x32a428b4623872a 0x7e445f463389aa)) (q (w 0xe5442641f98cea 0x48e09186908c6b 0x299a31cc08f0161 0xb461688b2906d2) (w 0x34f41df83971a71 0x18b21a8c1b506a2 0x19d449343978552 0x191e259847a8c7b)))))))) (q (q (q (q (q (q (q (w 0x6e459483a912c5 0x195666a84728c9b 0x2b3232cc1c713f1 0x136a335c68b081e) (w 0x1a161f684c701ca 0x160c3358dad0f4a 0x1ad633c896c8d47 0x174435186c7924e)) (q (w 0xc7c1cb85ac8d47 0x1b5a36cc68b018e 0xaa419346d78646 0x1b7e345822710de) (w 0xcfc00987c50db1 0x1a2c43c83270912 0x131c33482ef0b06 0xcfe26680c50996))) (q (q (w 0x11b43078ac50025 0xc1436cc5930b22 0x160c34580c706de 0x132c263866904ba) (w 0xcfc2d640c7899a 0x160c34580c7063e 0xde43e28012818f 0x1a5c43c85ad0912)) (q (w 0x160c17780c70ce6 0x1b62130c2610d16 0x1a5c13086d70612 0x31c33983450d2a) (w 0xbbc2c1868b04ba 0x228425c8968818f 0x19d4492882711de 0xca407080e50d46)))) (q (q (q (w 0x17cc1438601061a 0x9a40fe8ccf0b22 0xbbc2c18221044e 0xe5a110c0c70022) (w 0x9a418485910c02 0xbbc05e86df064e 0x21e424480c70022 0x1a2c2c182210b5a)) (q (w 0x1644143830c84c3 0x1a4c009428783fa 0x19d457d431f945e 0xc7c64a86c7067f) (w 0x9a436f80c50ce6 0x16b42448261050e 0x44063822110f2 0xbbc2c1868b0016))) (q (q (w 0x28e46c985ec818b 0x15c20a86df0c5a 0x1a2c11588790b5a 0x31e2c18ccf05de) (w 0x31c3c580d70f71 0x19d449b40c7818a 0x986574884a8443 0x31e2c18dad018d)) (q (w 0x164c018866b07b5 0xbbc2c181fd050e 0x160c3354287818a 0x36b406380c5029e) (w 0xf6a063c0070b06 0x8040a7c593152a 0x16b42d5822b07ba 0x31c00380c50b06))))) (q (q (q (q (w 0x91c3d6431f8d16 0x53e0a78201068b 0x21e402b86df06f1 0xbbc2c1814f0456) (w 0xc7c0638007018a 0x17f427086a2863f 0x19ac6d683ed0b1e 0x3142c180c7063e)) (q (w 0x46c49f855e818f 0x1c8c0a78455089e 0xfb40ef82350a02 0x160c3358dad0816) (w 0x77e06384df018a 0xc7e34584171599 0x241b786210c1d 0x2e4c1fa830d0b22))) (q (q (w 0xc62c183db0062 0x1e2c3d685fd01b9 0x164c2c7820100ea 0xa1c1348a2b0062) (w 0x16c42d581db044e 0x77c06282ef0d16 0x102c2c180c7063e 0x19d44b54031818e)) (q (w 0x31633c896880eb 0x31e10083f50b29 0x62a018c5d10061 0x248a06ec13d0a9e) (w 0xe04186418b818a 0x1a2c0ea41db83fa 0x77e1ea88ee83ab 0x2022113c54b1409)))) (q (q (q (w 0x19e44914287833a 0xde61a58b4c863f 0xd121cbc6791121 0x25b21fac0e101ce) (w 0x35c49a44158d02 0xbbc19b4489924a 0xafc1ae4337864e 0x12e61f685e886bb)) (q (w 0x27a415785af1211 0x28045fd44cd834e 0x20641c181bd1752 0x84441d84cd003e) (w 0x1adc06b802315d2 0x29dc48241bd8076 0xec01180d706ee 0x8440de88de8423))) (q (q (w 0x7b20dec02301ae 0x112c2ad41ed8c16 0x75c52d4211888e 0x176c2c8444b8a0e) (w 0xa9411644cd8bfa 0x1574248868b00a2 0x4ec0c742a58b56 0xe7633c839c8ab7)) (q (w 0x31ea273c55309cd 0x14144ec455f8382 0x9de28182768b57 0xcca0a0c3a90281) (w 0x70429743338992 0x14be2ea857e8993 0x3f22bfc68d173d 0x12ac17b40fd8d72)))))) (q (q (q (q (q (w 0x110e2f3844285ef 0x364a089c6890225 0x6e458244ab8cbe 0xa1635c82848b5b) (w 0xb4213dc45904f5 0xafc6df42d1838a 0x17a60cf8d288bcf 0x142a2f6c1b90c75)) (q (w 0x117c431460f820e 0xa3e1d0828e88bf 0x25420fdc1af03f5 0x25aa1d0c95b0b76) (w 0x256a310c8a30b96 0x2362316c96b0b7e 0xfa42eb463b8cea 0x19ae2a788448baf))) (q (q (w 0x228a2cdc59b0d5d 0x12422e4c9510b92 0x241a244a98952 0x24742e188908d47) (w 0x154c23281128daf 0x44e1a4850303e6 0x7ce49580d71235 0x164a232c38302f1)) (q (w 0x273a36cc5d107e2 0x1b7e34485830ba2 0x32fa323c0830c8d 0x1bbe0d38395175a) (w 0x15ea0d5c1ab1935 0x13045e9457b8aa6 0x35c011891c8e1b 0xaa6154862a8e27)))) (q (q (q (w 0xd141fa807d08c9 0x89a0e3c1c716b2 0x8c44842278736 0xb144f447159146) (w 0x170456b47198362 0x30a2395c5f30e47 0x19ec45f472f898a 0x1cde0d988068e6b)) (q (w 0x1bcc37e879908fd 0x41c29e80968e73 0xf961f483e4812f 0x1c43d286850405) (w 0xfb429784b919ea 0x170c4ad86210b92 0x2f5c60a46859146 0x16a239dc3ed110a))) (q (q (w 0x1cec101873f805e 0x10ec2038d33098a 0x12e42eb852f0d0a 0x17242db8cf507da) (w 0x188425f85c312b6 0x33d2297caed1146 0x129469984c50e7e 0x1a1635a89270bae)) (q (w 0x23642e6c5cd0b9d 0x251434282030062 0x201c25c8cf50976 0x256c35a89270a5e) (w 0x18842e488a30b86 0x1a5c2628c368d0b 0x2b141348d3305ea 0x160c442868b1542))))) (q (q (q (q (w 0x201a17ac5d70972 0xbd446c852f0b9a 0x170c4ad86b5124e 0x16dc31085c91146) (w 0x14146398d328973 0x1a1425c89450e5e 0x1ad449383ed0bae 0x256c2e486210b6e)) (q (w 0x152225cc8a30b86 0x102c2c1823505ea 0x16dc11acaed0d12 0x256c2e484b9126e) (w 0x12e631088a30b86 0xbd601882f506f5 0x81c21d805d0a49 0x2512292c52b094a))) (q (q (w 0x1494699872f0432 0xfb42eb81e1020e 0x24dc35a892719ea 0x228c17a88d9046a) (w 0x1cec39a42198972 0x1ad449385d71a66 0x86610c8407081e 0x8d61f48d5d0b1d)) (q (w 0x1b5417acd0900b5 0x17c2000c00114b6 0x3e458345258eae 0x1d5c54486d302be) (w 0x1a443e586fd0a0e 0xd8c0fd452b834e 0x1cb45a180610592 0x60c36886d302be)))) (q (q (q (w 0x27444f48b31051e 0x3e43ab87431342 0x1f241a783590206 0x18d409187cb0f82) (w 0x14be1ca81b50d22 0x2e1c3d582c11a15 0x40c1878149039e 0x105c16e84fc8a93)) (q (w 0x18442a480170f4a 0x119c5d082070a66 0xd945ac8bdf15ca 0x9b41ca8b6f1052) (w 0x3d44ad868912ca 0xb7645f80ff1096 0xb7420bc52b0a5d 0x24dc09181030cf6))) (q (q (w 0x18d4187814912ca 0x1d5c4f48743051e 0x268409081b50f96 0xb7634887c112f6) (w 0x5240918103082d 0x3c5ed4417861e 0x1a4c52884070026 0x1b14353865f0cd2)) (q (w 0x1ec422d8d0b0c62 0x5c38887170e4e 0x2e841038b87042a 0xb741b28bdf08ce) (w 0x2cc41a583b50aca 0x19ec13687c11342 0xc3c0a481230206 0x2dbc3ab89e9051e))))))) (q (q (q (q (q (q (w 0x1a443e583950e86 0x166420b81b50c6a 0x1a43ff452b8cea 0x342c69b82c50826) (w 0x1f3439387b108b6 0x85400b87110e2e 0x119c5d08207170e 0xb741b28a3f17be)) (q (w 0x208444c8b590cea 0x4844968843116a 0x1f044d08b3112f6 0x19ec07f80f504da) (w 0xc3c0a481230206 0x2dbc3ab89e9051e 0x1a443e583950e86 0x14ac20b81b50c6a))) (q (q (w 0x141402f84d680d3 0x3ac12583830d8a 0x4ac1c5813080bf 0x111459984fe8247) (w 0x85628d853b0a6a 0x11f2147c22504d1 0xe6c30f42dd85be 0x1d544e8847e8717)) (q (w 0x20454f44458e9a 0x13fe07b876a88fb 0x16a20fcc1f91179 0xa2457c451b898e) (w 0x14ae69687c08513 0x245a297c4590b69 0x9b422945498cf2 0x2cc41cf8ced0ade)))) (q (q (q (w 0x274442c85f50522 0x1f043e487571342 0xe6c0d18a070f96 0xa461b381f88347) (w 0x7e21b3c32f03f1 0x3941c6439f86ee 0x114e3098a68871b 0x9fe199827f001d)) (q (w 0x2fba199c5551155 0x24c0dc818f02d6 0x8c33c891a8b93 0x175e35b85768b9b) (w 0xb461b482d11aa1 0x156a1b4c1b51731 0xb6e59482db1362 0x2ba2adc8a9121d))) (q (q (w 0x1d8c20045f180fa 0x1b8437985ce8beb 0x73c5e7461f820e 0x1a16364820c8c43) (w 0x2f5234bc0651685 0x1aec0a18bc904ee 0x9943848bd48d93 0x248a368c5030286)) (q (w 0x1b8603a802301ae 0x1aec368470992d2 0x1c24499807506ee 0x1b464b4833103f2) (w 0x10da370c6e11265 0x1b2403a47098812 0x70c4238aaf1266 0x1d64b486d1063e))))) (q (q (q (q (w 0x25a403a8505063d 0x1b26370896880eb 0x1040628cb91245 0x7e426f832f113e) (w 0x1d44a086c90662 0x31619481f880eb 0x25a433d807511aa 0xcc633d81f880eb)) (q (w 0xcc2364c5590bc9 0x1f416843298652 0x12c21c42d180e2 0x4541a2405980b2) (w 0x154424846d1823a 0x19e440c4405880a 0x1c4619783308dc3 0x45456385a30b69))) (q (q (w 0x314208ac68d0a06 0x130c0fa84590a9a 0x1cb633c891c8e2f 0x13f239ac6791231) (w 0x33b413e473b8b6a 0x1c4e389892c8e7f 0x24aa3a4c4751251 0x26ac2b645cd8b9a)) (q (w 0x13a652a84e88e97 0x1d6e5c483b9048d 0x91e62a8aad048d 0x206a3b1cc7f0895) (w 0x8523b2c81901ae 0x1040fc42158246 0x1dbe33f87948083 0x1dce40c80e7166d)))) (q (q (q (w 0x1dd617980e50619 0x5e23bfc9a1197d 0x2bd45844781932a 0x1e2652289de8f0b) (w 0x12bc2518c590531 0x1e460048a4c8533 0x1a8a3cac1b51acd 0x41c3ca46a3801e)) (q (w 0x1a8e00986a28f2b 0x23823cbc617137d 0x1e423cfc8df01ae 0x147450d4791801e) (w 0x29142fd45358a6a 0x16022fdc5450746 0x2b923d3c1cb05ee 0x70c2bd47a9979e))) (q (q (w 0x1eae25786a28af7 0x1eb66ca89731765 0x20f23d7c6851075 0xe8c65947b18d0a) (w 0x131c14c420d841a 0xfb43978c290882 0x25ec4d0859a8f7f 0x26fc286874a8b37)) (q (w 0x2cac0be833d0e06 0xad415e87570e16 0x151460889b30fc2 0xad60da86130736) (w 0x1a6215ec37503f1 0x15411843438686 0xbc41d48ae68463 0x6a45f5437586ea)))))) (q (q (q (q (q (w 0x19d445043a98a7a 0x5600a81f88a1b 0x1df234cc6790e29 0x8ac67c470b9972) (w 0x8ae345840f03aa 0x143438a870b1125 0x68a286c8a109a2 0xe5c45041a38a8a)) (q (w 0x1c2e3bf87c0872f 0x7e21b5c36b03f1 0x12d42eb40eb81d6 0x64c0b18190896b) (w 0xbce17981f88327 0x175e4b28023123d 0xdea3bec32f0075 0x1f0e011877f86ee))) (q (q (w 0x8c43280fd1211 0x31923e1c7c30cf2 0x26841c486b112ce 0x1f2c3e08bbd0e86) (w 0x41c0d286910fee 0x35c35c81971076 0x1ac40de87128d63 0x2422358c77f09be)) (q (w 0x1ae43b2837d13de 0x14ac348477f89be 0x83c29547c5841e 0x85c0fc832f1122) (w 0x1f2c37e877f0d62 0x1a443e0825f0e92 0xdea358c0d709be 0x248c3d08699065e)))) (q (q (q (w 0x2474083869b0d62 0x167c295437b81ae 0x26841bd879f197e 0x137c3488c650f82) (w 0xcc21bdc0d7123a 0x16bc6a980df06de 0x137c69287490d6e 0xcc4388879e8663)) (q (w 0x1b5c2dd89230b9a 0x137c48e837b0b7e 0x2242198c0d710ca 0x242419780fd03fe) (w 0xec06b886506ee 0xfd457540fd8662 0x69c111821d0eca 0x18dc1898715032a))) (q (q (w 0x157449182070b96 0x1d241fd8611037a 0x333c0908c35197e 0x1d0c2c18a490fc2) (w 0xe5418b89090e82 0x1a6c2db80fd0f3e 0x20ec083886509be 0xcc401d80d7155e)) (q (w 0x18fc34a8ada81fb 0xa94151861104d2 0xabc2518555080e 0x70c00f83d317f6) (w 0x333c1c487490d76 0x160c631825f145e 0x20ec43289090ba2 0x1f1c3db87c1155e))))) (q (q (q (q (w 0x42420d83770d22 0xec26f80fd01ae 0x1f0c491401f8662 0x42420d877d003e) (w 0x35c26f833101fa 0x20c5f78370803f 0x2ea43358bfb1402 0x70443284c10d6e)) (q (w 0x20423d83f481fb 0x231c1d983b1063a 0x21942818917003e 0xfdc0fc81098382) (w 0x4640c88573124a 0xbdc0e3857d011e 0x3f40e08553147e 0x6f61fa85ec8243))) (q (q (w 0x45c2af80dd0d45 0x2494084801f118e 0x6f404784bd0c8e 0x7e41c18121122e) (w 0x3761fb80fd0382 0x5dc3518dcf1209 0x153c49280fd0382 0x3744a540fd81ba)) (q (w 0x7e206ec0fd0382 0xc340fc40fd86fe 0x3be17e80ee8213 0x7e2073c0e703f1) (w 0x3940fc40e181c2 0x48618381f881cb 0x7e2076c0ed03f1 0xcac0fc41bd8612)))) (q (q (q (w 0x71e17781f88387 0x7e20ffc2f103f1 0xdbc0fc42a386da 0x7de0fb81f8854b) (w 0x7e20fec1fd03f1 0xbf410142018402 0xbbe18281f88407 0x7e2178c30b03f1)) (q (w 0xe040fc42f78706 0xc1e4fb81f8860b 0x7e2184ca3503f1 0x1c140fc430b9472) (w 0xc4e5ac81f8861b 0x7e2195cb3903f1 0x269c0fc432f8ac2 0xdb65bf81f88663))) (q (q (w 0x7e21b7c9f503f1 0x2b740fc437798ce 0xdfe17e8a1e86f7 0x7e21c0cbd903f1) (w 0x92c0fc438392aa 0xfde5eb81f88497 0x7e2203c8b903f1 0x1e8c0fc441b9a9e)) (q (w 0x158617e8d1c8a57 0x7e22b9cccf03f1 0xbf401d459f9b5a 0x30617e80c08077) (w 0xfca2ddc9e103f1 0x42c0fc43f385fa 0x17b630c81f88217 0x11aa30cc2fd12f1))))))))) (q (q (q (q (q (q (q (q (w 0xbf46d2446b85fa 0x15a62b481f88c6f 0x7e234cc2fd16ad 0x53c0fc40c7818e) (w 0xbf617e8654829f 0x7e20edc1db03f1 0xc40fc43f587ea 0x119623281f88063)) (q (w 0x7e202fc05f03f1 0xa540fc46558eea 0xe361c681f8852b 0x7e2358c77303f1) (w 0x160c36c41f986ea 0x8c06b883a86eb 0x1ac59689108daf 0x1c165a688a08db3))) (q (q (w 0x16b2251c4a30f55 0x1c405647118e8a 0x7fc15181088e2b 0x10dc207814e83ff) (w 0xa8e2b485830ba2 0xfdc0a7866d1919 0x15a421b8441009a 0x124c24e8d7e8e83)) (q (w 0x1d9432688048ecb 0x1d960dd8881093a 0x13cc4e587391b85 0x14740d3835902b6) (w 0x1bdc3b147738a4e 0x1d8e3a6875112f6 0x1d8c28a8181049d 0x14f40d787690ed6)))) (q (q (q (w 0x2d4a3bac5270a3a 0x1c940eb8a5b02be 0xaec283838f049e 0x111439c85150302) (w 0x57e29e81af0eea 0x1e645ba8ced1761 0x1bcc37e87391342 0x2d4a28ac2bb0302)) (q (w 0x14542254739819a 0x1ce448789610ec6 0x26843a287768a2b 0x1dd626185aa8ec7) (w 0x1dde4888c55104d 0x45600887750229 0x1adc42a871707b5 0x1dc41a2867d0f4a))) (q (q (w 0x2e9c3468cb9099e 0x1dd408a85030986 0x9ec31886a2822b 0x256465c810c84f7) (w 0x4344ac44cf8692 0x32e426185030822 0x434267827a821b 0x4a086c4c30b56)) (q (w 0x13ec27a80110c66 0x197c61c861901de 0x463ba84c30a06 0x103467089010669) (w 0x13e213dc6bd0a06 0x9fc08f85a30a5e 0x145a267c50303ea 0x13ec01f84590a9a))))) (q (q (q (q (w 0x133c32f811f07b6 0x13ec57e800e807f 0x31e208fc40d0a06 0x267213dc11504f6) (w 0x9741a08ca30d52 0x3c44ce4147828e 0x96c15087f5039a 0x128c44184050c56)) (q (w 0x9ec0a385170d46 0x47c2788049009e 0x197c61c84d5007e 0x32e42618503099e) (w 0x1dd40868599022a 0x1534008885e807f 0xcbc05e84fb0026 0x2f63ba85030016))) (q (q (w 0x31e435b86750719 0x4461c8911068a 0x154c39e84c30a06 0xe32008c0bd007e) (w 0xe045ed87710cfa 0x7d439e87751972 0x1ee2a9807b0986 0x4403d8c3901dd)) (q (w 0x130c28180bd007e 0x25a410688488023 0xdac39e867b11ae 0xfe08a810d0022) (w 0x192428b84a9001d 0x31e42bc843f02c6 0x124027803f0976 0x140c206811f09e2)))) (q (q (q (w 0x197c00887750986 0x140c62a8cb907b2 0xfe00880e306d6 0x133c1a284bb10f5) (w 0x3154071803f04fe 0x45426185030022 0x130c28184d70eea 0xfe03a88ec8023)) (q (w 0xd12027c01f0c79 0x7c492407b8272 0x132c17240bd922e 0x436281841109f6) (w 0x12bc01485d11211 0x10e208ac40b0a06 0xe7c5b4836700ee 0x454078800b0cf6))) (q (q (w 0x1e9c0868bfb095e 0x140c089840b0692 0x247435d830f10ca 0x27ba05ec925017a) (w 0x1daa078c39f0d72 0x35c35a410d99da 0x45601880408227 0x161208fc60d08dd)) (q (w 0x51e12e880516c6 0xfa42ff85db0b1d 0x836015808882c7 0x9762ef81f70b2d) (w 0x24d20d7c1af1035 0xb0c2fc427b8d5a 0x256446b880512da 0x1b3213fc961126a)))))) (q (q (q (q (q (w 0x314c20a42e5894e 0x131c4de80ee8683 0xfb426a84dd0cda 0x330400743498bb6) (w 0xdfc1ef816300da 0x1134556866d098a 0x176c1f6800709aa 0x129438443498692)) (q (w 0xf7c26a43d9801e 0xfb41a48569000e 0xf6425882ca880b 0x167c336833087b3) (w 0xfb41ec84048663 0xcc62ed83490662 0x7c41a4c6750971 0xcc42628c2683e3))) (q (q (w 0xd261a48b428663 0xf662068ce10879 0x6cc202c675100d 0x3ac60a41f183e2) (w 0x6a40d987e30342 0x12c4252867b07da 0xf7c00a41a1897e 0x4fc00780131a66)) (q (w 0xd2209fc4a50962 0x228a1a4c80d00ca 0xd2429484b90d2e 0x305406580eb19a2) (w 0x7c40d0867b027e 0x12fc24983ed000e 0x16a40658b42827f 0x170c33680650366)))) (q (q (q (w 0x1c4c2c788930ff2 0xfb409f85fd0046 0x12fc19885010bb6 0x17f433a8218827f) (w 0x176c1f6813f1a32 0x8c0d987f8827f 0x19ec12e41a18e6e 0x8661f685fd03e3)) (q (w 0x15bc10c853d126d 0x19d40d0813f0926 0x6861988501097e 0x236449b8a8104a5) (w 0x9740e18c530ca2 0x1e643a1867b03ee 0x10c42ed83ed0342 0x19d41988501027e))) (q (q (w 0x5b60b685a8827f 0x68626384c50f21 0x866280874919bd 0x4fe1988505027e) (w 0x86619885050431 0x10ec0258049064d 0x59602b816484bb 0xd2630081fd0b2d)) (q (w 0x17f433a84b904cd 0x882133c2190a7a 0x104619885010bfa 0xcc428082670441) (w 0xd9c47842218bfa 0x19ec20d895b1a4a 0x17f411084110cea 0x7c4110c21907da))))) (q (q (q (q (w 0x34bc2d241f187da 0x1f043908a0f047e 0x170c10786910f96 0x1f12133c893125a) (w 0x19d44ad44118b86 0x99c011850d0822 0x34642cb81e103e2 0x14042ed83ed0442)) (q (w 0x1b0a0f8c13f0662 0x88632b8653079e 0x140446480230c75 0x9720f8c33103e2) (w 0x1dcc0af425d82ca 0x23c4403882904cf 0x1d2c49b89651146 0x264430881990cea))) (q (q (w 0x11c04481d10922 0x10ec53082ed00d6 0x10242ad83890762 0x6842fe83df04ba) (w 0x58c2cf8663098e 0x16a460a81c30b1e 0x4fc282800719d6 0xfb42ed83490432)) (q (w 0x7c433d81c70652 0x2c3a0ccc3310a02 0x1c1d8825d037a 0xfb42ed8349027e) (w 0x19ec0cc81f1038e 0x24dc1c688f104c2 0x19ec19483310a02 0x26ea09fc19903e2)))) (q (q (q (w 0x17f4629858f05e2 0x66433d85db07da 0x66433a813e8333 0xe9c1d881de827f) (w 0x2c3c1a4800704ba 0x140409f893507da 0x176c514866f0662 0x2cc0e282888333)) (q (w 0x1ac21d8053015e 0x83c30f880505ce 0x14144a183671142 0xfb42cb8501126a) (w 0xc67a89590bb6 0x14e09f833111ae 0x235c0298d7911dd 0x24d428289430332))) (q (q (w 0x14e1988501027e 0x2be48880e519d5 0xd2c34e86dd0fa9 0x6d405780ed0212) (w 0x19bc280893511de 0x14c00a85970be6 0xcc4282813f1286 0x176c514866d07da)) (q (w 0x196c30883a88333 0xaf416988270792 0x7464a186550522 0x187c1558c011009) (w 0xf1c1e2820f0cb6 0x42445082910792 0x74448880ed06ce 0x540cc80c511ae))))))) (q (q (q (q (q (q (w 0x14144a1800700a6 0x24d467a895907da 0x19bc1988501027e 0x562ed8a290cda) (w 0xd9c37e85cf1141 0x35e42b788ef0f32 0x140449a88d70a7a 0x250c40281b30926)) (q (w 0x5425f8505027e 0x7fc41340538662 0x3654134835d0196 0xc9c062822511de) (w 0x1acc1c4812f01ea 0x1e343ab86fd1342 0x6cc29e856f0f32 0x2bc0e188a100ca))) (q (q (w 0x12fc402829500a6 0x19bc33680150926 0x250c0038b0f1452 0x140409f89350a0a) (w 0xfb42ed83490662 0x90c2ce823a802b 0x1abc06288ef057e 0x1e643c687211342)) (q (w 0x25640f0853d0ade 0x124c28089350062 0x19428289430366 0x7dc45084bf100a) (w 0x14e198813f002a 0x90a057c0c511dd 0xedc36980630b36 0x14f40aa824f18fe)))) (q (q (q (w 0x75c3c6897b0e42 0xd6c0da87990dfa 0x6663c789870d3a 0x6d42808a991269) (w 0xcc4282813f1286 0x7844b0890f0332 0x140449a858f0be6 0x7dc450803112b2)) (q (w 0x250c1f685db002a 0x6661988505027e 0x244412e83b107a9 0x3ac2d48663098e) (w 0x250c0cc8529104e 0x24d402981c70a0a 0xd2400a82010a02 0xfb42ed8331027e))) (q (q (w 0x2be09f80af000e 0xcc428285db0441 0xcdc0618d108333 0x19841508c2d04d2) (w 0x2444177819907c6 0xcc4282813f04ba 0x80434d83ed0692 0x162406281c70062)) (q (w 0x7dc02980af0cc2 0x30e00385db002a 0x1b0c42483e10cb9 0x23bc0da80c30762) (w 0x14c0578589018a 0x24d42828943000e 0xfb42ed83490a02 0x4fc19880150d36))))) (q (q (q (q (w 0x140449a829d00a7 0xcc409f85051286 0x250c2808cba815f 0x30e198813f0a0a) (w 0xfec0ccc6fd03c9 0x14a42b684e90f32 0x24d408385db0352 0x1e1c204819883a3)) (q (w 0x58c27289110f22 0x16a46758c15098e 0x74441380eb020e 0xfb42ed80c30402) (w 0x24d400a805311ae 0x4fc28289430a02 0xee45cb41998662 0x67c402884905ce))) (q (q (w 0xaf40cc81950366 0x23bc06181d1104e 0xfb402988d7015e 0x4fc28289430a02) (w 0x30c2b540af8662 0x1bf43cc81b30926 0x2bc25f880514be 0x41c00a81f71142)) (q (w 0x140449a805311ae 0xcc409f85051286 0x16a40758826802b 0x12940d080150a52) (w 0x4fc4a180af0962 0x1aa200ac3310a0a 0x199c33685a905e2 0x25b42fe8c530b1e)))) (q (q (q (w 0x4fc2ed83ed002a 0x912029c681002b 0x18dc3b183bb0712 0x25c4017874f11ae) (w 0x1ccc4ff8d250d52 0xb5c4ac866719d6 0x25b42fe803b0b1e 0xfb447781b500a6)) (q (w 0x24d428289430bb6 0x541988501027e 0x1ae46b5402f83c2 0xfb40178415050a) (w 0xd0400a813f0bb6 0x5609f801507da 0x5dc3518dcf0d81 0x2124282872f0cb2))) (q (q (w 0x6744a18827100a 0x23bc0da81a70362 0x158a017c195002a 0x1ac172800f0c8e) (w 0x78440b863e80a7 0x14c402809d0586 0x1f843ee87210f6e 0x25644508613157e)) (q (w 0x19b42db85d10bbe 0x14cc48884d50596 0xfb42c68c55155a 0x44282819512d2) (w 0x544a1872f0946 0xabc1fd85f880a7 0x3141d7843911ae 0x23c03589591142)))))) (q (q (q (q (q (w 0x3bc48882a306ce 0x243c4b483ed000e 0x24d439784a312c2 0x2be00a85050022) (w 0x26f468685d10831 0x19b426380af0006 0xfb426a84dd02ee 0x128c0088505032a)) (q (w 0x25b400a89430e5e 0x212401783b50336 0x209c0d28805032e 0x38c627405380a6) (w 0x30e03582e4815f 0xb6c24386d90871 0x5de2538095172e 0x135412386470341))) (q (q (w 0xfb400380af02ee 0xbc0ca801512d2 0x67c42481b3100a 0x5de02981a9104e) (w 0x1744450809712b1 0x25a41f6843b0436 0x140449a8053002a 0x33d44ac419782ee)) (q (w 0x25a44508203012e 0x140449a8053002a 0x33f412c419982ee 0x1ecc17f864104da) (w 0x30419c8a190e66 0x1a3c2f985890c26 0x1a6c01d86a912b2 0x5bc0f083d30d7e)))) (q (q (q (w 0x66417080ab04a6 0x235c0cb8493085e 0x45c02a80570a1e 0x3ac0c7853d01ea) (w 0x16a44d881890196 0x1a8c0d08147027a 0xc047864700d6 0x544b483ed000e)) (q (w 0xbc1da819512c2 0x21240d988050aca 0x14c0d48827033e 0x1560bb8501126a) (w 0x15e1a282d10eb5 0x256404bc09711ad 0x19342e888a1022e 0x10245cb843b0436))) (q (q (w 0x23c0358055094e 0x25a41f6800700ae 0x20140178195002a 0x209c0cf88490366) (w 0x140449a80530352 0x6a4413853102ee 0x14c41a2402f80a6 0x14e00a807100d6)) (q (w 0x256202ac49d0bd1 0xb2c29985d1157e 0x1544a185050b1a 0x244409386f31342) (w 0x25a41f680cb01d2 0x201402e802f002a 0x32e449a81010a62 0x834514405780a6))))) (q (q (q (q (w 0x33ac4c8843504ae 0xfb4298805709ba 0x2124228844700a6 0x15602a893480af) (w 0x32c074891107b2 0x10cc4a180af1896 0x15c25184310902 0x544b483ed1092)) (q (w 0x15e2288053100a 0x10c4219837f09a9 0x2ae07480eb07da 0x2be24882a90325) (w 0x15544a1849d17a1 0x10dc2e880af0a66 0xbc00a896907da 0x2444204809b0196))) (q (q (w 0x27ea057c0e301d2 0x51e4a180c1893a 0x2bc2808505126a 0x244411980490156) (w 0x32c07180e915fe 0x174017801512d2 0x2ae02b8053100a 0xe2424e853d137d)) (q (w 0x12440c889430c22 0x114a057c9690b1a 0x8ac071c9590b82 0x1bf42e788d7075a) (w 0x250c24e856f0f32 0x2bc2998555091a 0x10240248aff0586 0x25a400580030136)))) (q (q (q (w 0x33d416180e2815f 0xbc03980271142 0x38e00a8969093a 0x24445538cad11ad) (w 0x15bc3cc86fd01c6 0x15544a180e3893a 0xbc00a89690a66 0x2e3449a880500ba)) (q (w 0x25a429e80e282df 0x201402e802f002a 0x16344a18b8d126a 0xbc00a80af02de) (w 0x24d402b8053100a 0x137202bc0ab171a 0xfb405580570862 0x1b431b82bc80af))) (q (q (w 0x9c238891102f2 0x10d40d08a290b1e 0xfb426e85a919d6 0x28a2055c0570a62) (w 0x541f68a2f08d6 0x19145aa8d94815f 0xdca071c2c3093a 0x38c4a1858d0a66)) (q (w 0x10cc4ac82fd0be6 0xfb405785b70ba2 0x2444036804d0196 0x14c40289690586) (w 0x5429880e915fe 0x28da026c0ab01d6 0x1a8c2a384350ac2 0x1b407583ed009a)))))))) (q (q (q (q (q (q (w 0x14c405580e91222 0x51a026c01500ae 0x32c026866d1852 0x201465c89350156) (w 0xbc00a896900a6 0x1b40a9404d80ba 0x33ac074891100a7 0x91a02bc3ed0a62)) (q (w 0x14e00a896900a6 0x80c119853115fd 0x28a42c780270506 0xfb402b8053086a) (w 0x25642e08a3a80a7 0x17cc57f85b1100a 0x198c035804b03c2 0x53c514858f0b3e))) (q (q (w 0x250c2988ceb0b52 0x1c2828435084a 0x14c075896907da 0x14c07584dd002a) (w 0x14fc180405387da 0xbc5c689350202 0x25a424e884900ba 0x250c0e28805002a)) (q (w 0x14c02681bb0392 0x32c65c805480af 0x250c424880500ae 0x1340e481bb038a) (w 0x13600a896900a6 0x2d2c17f82b30599 0x147436a876903ce 0x15b402d8237092a)))) (q (q (q (w 0x243c2e0853d17a2 0x1bcc4bd89ff12c2 0x256437e87990472 0x1bd4340896d0076) (w 0x14e06a805d0262 0x2dc02980c115e5 0x174017802501de 0x25a4026882701aa)) (q (w 0x146c1a24053802a 0x54286806d00e6 0x14ec378864480ab 0x2ecc65e82c30a3a) (w 0x2d744024057893a 0x78c2e0851b00ae 0x243c2c3805300aa 0x8e437c87b713fe))) (q (q (w 0xec4ac86fd0f32 0x4c437a868112da 0x209c06a805d005e 0x14e00a8969009a) (w 0x235c1a58107152d 0x70c1628aff0caa 0x2284579807303ee 0x174017801512d2)) (q (w 0x2a40ac8bb280ab 0x1bac4e884f300af 0x1d443a987550dee 0x2eca055c49d0582) (w 0x12740ad81570ec2 0x57437580a8815f 0x2bc09887ad0df2 0xb0424e80ab090a))))) (q (q (q (q (w 0x2be11c80008157 0x34c38f810513a2 0x17040068243068e 0xcd40f0803112b2) (w 0x258448784d10caa 0x2dc47782c10466 0x4c40eb80ae8183 0x1d5437b89d10a0e)) (q (w 0x3041a58b4d0ea2 0x1c40358911016e 0x23bc02a80ab100a 0xbc4b0890f09a2) (w 0x25a4026882700ba 0x15a02ac053002a 0x1c4402849d0586 0x1be4375851b068a))) (q (q (w 0x8e4000803703ae 0xbc4b0890f09a2 0x14c00a896900ba 0x209c06980cd0196) (w 0x32bc4ac4057809a 0x4bc08388d70062 0x1e643c686fd1342 0xbc00a896900ae)) (q (w 0x1bca02bc05300ba 0x17402b8131007a 0x15402980c5005e 0xf41b3850c807b) (w 0x24d201ec05300aa 0xf601e80539972 0x41c1078b3d024d 0x15e6a3875280ab)))) (q (q (q (w 0xe242ca81ab0be6 0x198c3368327037a 0x71c06288ef1852 0x2014161805511ae) (w 0x12402589590b6e 0xd14151874100d6 0x32c01280ef15fe 0xbc4b483ed000e)) (q (w 0x1414026882700ba 0x24d400a872f0946 0x137401e89430022 0xf44a1850507da) (w 0x9426384d4804b 0xf44a1850507da 0xf60668000804b 0x2e341c080e50689))) (q (q (w 0x72c13f404d802a 0x44282890f0af2 0x2ae2998a5680ab 0x12da057c23905e9) (w 0x25c45040b78712 0x7ec47783670183 0x1bec37e87550f32 0x41c2d989a90a6a)) (q (w 0x38e4b0890f11ae 0x2adc4b6872b0725 0x1be437d87b70eaa 0x25a447782c10aca) (w 0x7bc1a7820a81d3 0x1d5438f8181169a 0x2ba093c2c10b82 0x1b4c387812713a2)))))) (q (q (q (q (w 0x4ac09180fb0896 0x228447780e90a0e 0x256407181c3018a 0x209c4888cf5006e) (w 0x3b407281bd0242 0x243c2c380cb01d6 0x32e449a802f12c2 0xbd2057c01512d2)) (q (w 0x141c07d8a830896 0xf426940e38472 0x141c0eb823901c6 0x2444249825c807b) (w 0x17cc100858b1a4e 0xe241a583930212 0x2adc1de8b4d12da 0x1e643c987570f6e))) (q (q (w 0x198c2b2802f07da 0x2bc2d484c70ce2 0x25a406288ef0582 0x1d541bc40e3802a) (w 0x38c01e86fb01d2 0x134406080c511de 0x24d40178961121e 0x25a44ac85c11972)) (q (w 0x139201ec8a1002a 0xcdc07a87451ade 0x784100823d040e 0x2d341c4834b0212) (w 0x23bc19a82c1077a 0x25ec45089590b82 0x1d5437c871d0de6 0x29fc46b40c18df6)))) (q (q (q (w 0x1bcc4be80c1018a 0x25a060c8a112b2 0x1c444244097818a 0xd42071c5330a7e) (w 0x2124354896d1862 0xcdc12e87450b16 0x33b41c482070926 0x1e341de823d0ade)) (q (w 0x1e1c4bd87570e42 0x297c40280e309ca 0x258448783ed1352 0xb0419a85c10cd2) (w 0x209c060809711de 0x24d44ac803d0cc6 0x2284003802f1972 0x7f40f0801512d2))) (q (q (w 0x19c408482011222 0x38e05785a9098e 0xec41938ae7051d 0x38c07a81011092) (w 0x42410081fd1222 0x25c19a84c70cd2 0xf43318671104e 0x2bc2d488a112b2)) (w 0x544b48cb9126a 0xe3800e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,263407994123709836569747424195309331632810708187529220),(3,163),(4,119860593524869),(6,279805884528767029303580983304),(7,119860593524871),(8,15101255893),(9,119860593524883),(10,16175112405),(12,153933775552517),(15,1139527262078165047),(16,10920940892388331790341),(17,139102516093015),(18,125908376690808),(20,1044953874766020741),(22,3800452665380647993351),(23,125908376551457),(24,127008962437172),(26,59243416400319521383055493),(29,139103723774005),(30,569521636933517510088723955741),(31,16107044928),(32,1026874047126208553),(33,36574175475913289959284768),(38,1031442526463115316),(39,954829647295184951),(41,125908376551510),(42,2810206992181466383027984402701112023139794985),(43,11843318661459965509673),(44,972891881876021383),(45,8276094662233603991441753449431069),(47,76473413554718501799960628),(51,19948751844240868136501252),(52,299613529878664002022972776488),(55,479136350120297425260026517543042636890116),(58,16107708528),(61,8855153314043402436740),(66,1062963875027329157),(75,477881127108173309738433806377),(78,10920981455571303825425),(80,1720437186975457367),(81,876630),(85,8227639708528639524886),(87,8449568134401274683444),(91,176484434976871),(92,207993875794555024665588318212),(94,76472860080327695318810679),(96,25670365810381232096926255408974043109536467157024),(97,972891332120027271),(98,12953509940),(99,8707894651364148551732),(103,1842008535035191302),(107,16979255381),(109,1589821251701178373),(110,76472860080309007312625748),(111,9445872508951535780027),(112,86321663205428),(113,569521636933607608471094304820),(114,117107988783156),(115,86321663090740),(117,117108525670452),(118,117107988668468),(119,702643465285042229),(120,1139543212245393460),(121,125909182619796),(123,119996218156275477900427295),(126,103915459944500),(132,846774597487591476),(133,1153060609002528820),(134,8032705744873831707122461506551840),(135,1867988),(136,1139543211977121997),(137,8322211925),(138,8523219974117707382825),(143,1080990919531618510),(144,12684795956),(145,123622995624126564679286804),(146,8892375605099149762725),(148,1950076232314028040),(150,215421515587522926698720968708),(159,132506520821881),(160,9334921798841399500947),(161,9445872500154771898583),(162,1153060608935755995),(164,1491011),(166,435580207154399965940830382033066233430045),(167,4868352778273971378809521342300212),(170,436900847075967008),(175,2150175606465433765494006401540125),(176,240186059803931909357631078412),(177,132506520928461),(178,9076694405056833142919),(180,28412044404924499362005014),(182,8449568167941010366621),(189,125356540370998),(191,139103321989303),(192,11806208965891655467037),(193,14905446628856040898589),(197,16107864176),(201,67102393467518591308046478),(205,9335011833994803675169),(208,117112150016204),(209,13909322466468246855711),(213,11806208975237504278545),(214,1153045214162182304),(215,7895909078421643730977),(219,11806353092076122742801),(222,11074183220),(225,12282306612),(227,12282388532),(231,1787965339640979460),(233,20871757886),(234,8523251546600273862791),(235,1261055727171272711),(236,9335065929424517562561),(237,9335083923479846879284),(238,9113547359708362563741),(239,105563720450135),(244,116558031536260),(245,10920940921525859852293),(246,1153060606586658989),(249,1139536064413335652),(250,1108009217821393103),(251,125905424130100),(252,9224241334397867106356),(254,125905692565556),(256,125905155432500),(258,1026915284316102788),(260,9335016377178527531072),(264,123160269340877),(265,13208377720715449131055),(266,479164098140114835557433659434000066019348),(267,10330568524685056933917),(268,1085493418572849248),(269,8449568166842102784136),(275,4058675545121031979039),(276,1031448573777354916),(278,819750800968704134),(279,1035923583082487942),(280,1035927981128999063),(282,8560320698774472671368),(284,12987016787980898795549),(288,29319919505396118359113757),(292,1013431976445845649),(293,1153060607123234868),(294,117112082899092),(298,8228220751505920745605),(300,307041168638452088749129302044),(303,227055661408311),(305,8560302678328783331490),(306,1153045214095073440),(307,2150175606465433765494005126373393),(308,102266259734690),(311,500916249433740747871160036878566971506754),(313,1153060608667033761),(315,140752589611215),(316,262463238002875734110222065670),(317,15302574166),(318,2515281262251981731506388558430236),(320,8523220018653901873302),(323,711654507393851420),(330,117112082309172),(331,9961593115210722435078),(332,8302016733900568805522),(335,9335034403677772824780),(337,4868350302393523873192789476130868),(338,139100906020916),(346,279806489213181894436600406038),(349,1441187618040913952),(355,436884901674008596),(357,1044953874766004359),(366,1085469776657268881),(369,125354929758238),(372,12214509622),(373,1080969475564830864),(374,123160269340830),(375,12684927028),(377,12013690932),(379,139100905775156),(381,2213847999418753777672),(382,584376917884737610024945516597),(385,188022595969046),(386,139100905906228),(387,1153060609606262836),(388,851275997957562420),(389,1139514621251829812),(390,972894631594532916),(392,7674638256169058181253),(393,968361341596360756),(396,72845344585069535083765900),(398,76470978287233507569860753),(399,131955623403632),(405,7084396493404397273140),(407,118761551192116),(409,9445746389465640984721),(415,1736829),(417,138555311210685),(418,131951194325124),(422,16912416853),(426,69823768085967384958091398),(432,14094442994582252863550),(433,1720437186572705854),(434,307041168527758110209454997532),(435,12953395252),(436,3578961118364319539222),(437,1013428127953821748),(438,9445872479810115239988),(439,1153060609606557748),(440,1139514621251829917),(442,127008962281605),(443,1139548159779282996),(445,76473265985268412507660340),(448,118211795263540),(449,9335137994716411568180),(451,292766964819165206),(453,53332488495135),(456,1130522268155822230),(457,9335133494965008072892),(459,14228455464),(462,712789),(463,139101174472756),(464,9298194966416557285481),(466,77380587570805837959577750),(469,57181517570127),(472,860288145685758111),(485,4169428067157327216671),(491,32040223973969267557703684),(493,887298196832829572),(494,896305396087570564),(495,950348591616016516),(498,8560320687229130383496),(501,549710363957796167558068674705),(503,9445872495206566756540),(505,633901773121796015282944852021),(506,1080950232232017972),(507,7859209280796557885492),(508,71637415128356456358346950),(510,262474421489161483201370275844),(511,76171182117838041390915780),(512,1468220762757849094),(513,1139528367697477686),(514,138548129767440),(515,9335178533710127669300),(520,544992185599582249),(522,16912416821),(523,36573917221513850882809885),(524,1035945575865442438),(531,62870046294216368882516103),(545,37480722248663321169739820),(546,176478126465056),(548,923326993851793540),(549,983009019209995691255138590738),(551,932334193106534532),(554,986377388634980484),(555,1441187618913329169),(559,2515281262251981731508037960089628),(562,9334773163559008436276),(563,210014103412795),(564,1044953874564694152),(567,130857387729111),(570,1139533859148005463),(571,1139543212379906212),(573,7674566198024459092103),(574,72845455256526777952116878),(575,1860180166660710432),(578,1441214007528095761),(580,139102583947384),(587,12986944728737727643665),(589,14905446628855839596585),(591,16912769145),(592,277330608654923736974124138512),(593,131956496613585),(597,626473528865958842727098843298),(602,9335137992517187469517),(603,176479200403518),(612,123709487833233),(614,1139543212245663908),(617,1261043631737978900),(620,309519165960660268824102510624),(624,80273342496893),(627,1013428127954034847),(633,1261043632543268881),(634,999917878962077846),(637,123709488226454),(639,46525130010744942251767831227258896415),(643,1261030437799829509),(645,247718872373968916),(646,14295564328),(648,1013428677307007135),(649,132506520756388),(650,8052413747579061154962553893552157),(658,15975317252734615625745),(661,626466576951911978840079106100),(662,4169401061502011752465),(664,125908376854675),(666,3579078225696647258134),(667,118761551339653),(668,12986944727088862855199),(673,12986944721041146249247),(675,120411020501188),(676,117661972242518),(686,1071984270166769830),(687,8301967182756440096913),(692,972894630654926900),(697,9335097462319832473652),(701,9445746394417134575775),(703,7932955736241568268447),(719,1044961022799028276),(721,9076811514592278274198),(724,125908377288852),(726,549700692145365843257385468049),(727,1139543212245655728),(730,981902929958592674),(733,9445872472114070831156),(738,197369719693367),(739,125351909728297),(740,4888610422728648514998616997470353),(742,1139536064412590180),(743,10330613578273650974737),(745,508967235394805791),(747,558512881428783188),(754,8191322758108935544991),(755,3837215523849770270737),(757,4169464099250867585028),(758,9445872508947844579380),(759,4464580475937247166496),(760,62870636581019528467644549),(762,1824005133320118278),(763,1002816059063748984961822244868),(765,53331683106847),(774,1080995317578129614),(775,391843406701395988),(778,25703686248),(782,14610321264217631965228),(784,262472608284849956900170817540),(785,436899745752342559),(788,131957436235982),(790,9298240003512342618217),(791,131407076245678),(794,4464580493529634537527),(796,62870636594538024132509831),(798,138552693170260),(803,7563885733583007129735),(806,477898356109135971996419629198),(821,9445746396065931976861),(834,6510010399),(844,92370050850869),(847,4464621008333759127584),(849,131956026753228),(850,227055661408278),(854,125358687854678),(856,7822090597270244720668),(867,16913170556),(868,7933045821429597528223),(869,1769950938648330244),(871,9335097462319832473764),(872,1080982120351064196),(873,1823994134176776196),(875,1139497575264215070),(877,3837386685926659776553),(879,127008962699430),(880,116558702518300),(881,1008926177124515936),(882,968361341193584760),(885,3481873),(886,3547409),(887,495431697165639709),(891,3449113),(893,3514649),(894,3547417),(896,3350811),(897,1842030525603495980),(898,96720264215673182439833632),(899,3383583),(901,207265324343351),(902,72846082454832482526281868),(905,1139537163924217958),(906,7674566190327676371077),(908,1441214007528054801),(909,3449129),(912,3547433),(913,13577312604388663361577),(914,1783483730447679532),(915,14499618272979467206722),(916,1819512527466643500),(918,126458065264742),(919,125909182669013),(920,11252991316006586122306),(922,123159530381408),(924,423386195876356115),(925,609133602755144512689226924182),(927,3925099952609621029030692009547774545323360284),(928,4868352778273602443953339274379316),(929,3547447),(930,824246153117728888),(931,1004420928095117432),(932,1139533865389334624),(933,4058720597063177322528),(939,3547457),(940,4169401060404111065105),(942,626470506219336878835851903152),(946,32070850690196588342734580315711086673),(947,8302039252997411954808),(949,14610298737421724516418),(950,10920940922624901677063),(951,15302557821),(955,7969952786836498612252),(956,2793793),(957,188029843783767),(960,539800194736035733280776142988),(961,7637672709877039988872),(962,74357498236005668710121607),(964,34156250018198482768502816),(965,954843394345042004),(968,981900731069595794),(970,436899747228819511),(971,34155733495845924578508832),(973,9335137996365679403184),(974,3449191),(976,508963386433019926),(978,1134987379439861884),(980,980563967440941009382442229815),(982,4169401060402500108305),(983,954849988931387447),(984,963857188186144823),(986,24764162152),(987,3481969),(988,963850593599782998),(989,13208837140105384566888),(991,70126147159862928817275016),(1001,71333560125763489279221905),(1010,436896994758410260),(1018,4422080338314117699579800034803847),(1034,12987016787981436035104),(1045,138003005079700),(1051,9076622340864584368191),(1070,1013427025019568262),(1072,119860593524856),(1075,1585320401323089985),(1081,626473226191561373581543989405),(1083,1585381974309847072),(1087,13208413752811003355174),(1121,131407076245681),(1148,1153045214564884687),(1155,124825649627337669183201321),(1156,15302557817),(1160,80273342496888),(1199,119687567144357779625852969),(1210,210013029589023),(1211,3468379737510031573000),(1213,3383639),(1214,3383607),(1217,279253415614398484),(1222,210014305050686),(1223,138553766936697),(1225,3468379737510031573012),(1227,23019110462),(1228,85769960562721),(1229,138003206545556),(1232,3383679),(1236,34155954870289456265691158),(1239,8744711522236567945300),(1240,869299742987010207),(1241,495449289687171103),(1243,725145517147291678),(1245,139104060465340),(1249,3468280653921994932253),(1250,111225640025578959729721392),(1251,5866771765802279403640),(1252,3416405),(1253,292768063391170577),(1256,3514721),(1257,29319919527907518755242016),(1259,111225344864159680141066285),(1261,999917878961758343),(1265,1130533264211607716),(1266,495431697299800096),(1268,1441187618577842208),(1270,131407076188334),(1271,1153060609002873020),(1273,968383332164452484),(1280,1153060609002676412),(1281,15301845112),(1282,4058707070319363227680),(1287,3383655),(1288,1139543212849668321),(1292,227055460081686),(1293,3579091739247999451158),(1298,2629929),(1299,554661822473859659052858130574),(1300,1044961022799683748),(1303,1139538264443338957),(1309,34156139369260885760835601),(1311,1139531116677685405),(1312,626470506219255790949660500104),(1314,23690199102),(1315,9335025344793685786654),(1316,3514711),(1321,29319919527907518889558048),(1325,1787965337157812228),(1326,4503148070659668846165739286274198),(1327,1261061224729329681),(1329,124809201172684),(1336,436895897662758934),(1338,14508622639546173476732936),(1339,1139543212245655740),(1342,1261038134985228295),(1345,1842020080779714564),(1347,15301804085),(1348,1000352269719158940293994381341),(1349,7932955736241568268438),(1350,1396151622304055327),(1351,436899747228860448),(1357,1261037034869424133),(1367,5838921759),(1368,8080520668986331078804),(1371,1441220604597764125),(1378,1108018014988288207),(1380,968374535333118072),(1384,33551491928950896100589612),(1388,1153045214162165920),(1392,1261054627659644933),(1394,210013029621815),(1397,626450254497965287935378170004),(1399,16913170553),(1400,79172890599433),(1401,75324599894032),(1405,14228103288),(1411,544992731664138260),(1413,6936718953624775065733),(1414,648584321401495593),(1418,116558702747783),(1423,227056735281246),(1425,210013029638203),(1426,436895897662758920),(1428,869296994543485073),(1432,210013231210558),(1433,123314603042287727034376258),(1434,153941627371528),(1437,170428463505439),(1440,76471568700152851159310493),(1441,544992731664121864),(1445,31433842382078812738453512),(1446,11806425149670160670752),(1447,15302557780),(1453,9445872502352251224173),(1455,15301804117),(1456,626470506219192748801013309585),(1459,13577348635934797389872),(1461,20605184100368234123130393486312914948),(1462,436899197338763296),(1463,170428463505427),(1470,981902380337037398),(1474,8892402629997260832913),(1476,7859159740101682143365),(1477,1261126107458174998),(1478,125908511531156),(1479,14430150804),(1483,62870636590033325060661368),(1490,436896996973273136),(1491,972895731106373767),(1492,9335137992516180377759),(1495,14228062309),(1497,1585329197751697425),(1498,9335115446478148223133),(1500,227053513662486),(1501,86869472190497),(1503,16912416869),(1506,132505782591608),(1507,999917878961037335),(1508,14430150861),(1509,2941239),(1510,14942340134597927993410),(1511,14610298741271156064322),(1520,1261055728110698504),(1522,972890232742617221),(1525,495449291633688608),(1526,4169428084752600760352),(1527,72845455265533977341075596),(1528,14610330271413866733609),(1529,1445715960505622566),(1530,1004363196553461792),(1534,1612345848116158543),(1536,7674638256168252850309),(1540,1035950524204638342),(1542,1153060609606951141),(1545,279807698175895011507852148768),(1546,120410819035284),(1549,131957436039345),(1556,125909182619858),(1568,11806208971389683367967),(1569,1531277205324726301),(1571,1008892084880941089),(1572,3763487110841554223108),(1576,1153054010859307223),(1578,118761551274117),(1581,495449291163705399),(1583,1130507972356915350),(1584,11806353092076122857501),(1590,1139548160047816892),(1592,68009715161149554038136982),(1596,1153054010859307221),(1599,188022797295635),(1603,1153060609606557853),(1607,207263780880439),(1609,70125593703468927250366550),(1611,1445708812404686877),(1615,1720437186975244343),(1617,1080994217999245484),(1618,74357129229057803179778183),(1619,9335137996365948010660),(1623,1720437186975506519),(1624,1135039063399170237),(1626,111225344864159681416273961),(1627,118211795894468),(1628,15369691349),(1630,1585329197751713809),(1633,140754468626620),(1636,16913301628),(1637,207265525981278),(1644,125359358943328),(1646,15302656096),(1649,210014103625815),(1650,1013432525396369528),(1653,124808865546388),(1654,1585320401457225760),(1658,127008962683044),(1659,8892402627796626940069),(1663,999917878961954963),(1664,1067448230181314708),(1675,1040432129908023431),(1679,9076870068535266394247),(1681,227056735281214),(1682,463924093772111927),(1683,111225344855152482161532969),(1688,139104060399804),(1690,175926222913567),(1694,1441205211435089968),(1695,8523368653935823323305),(1698,210013633912911),(1709,59848285192545700758487175),(1714,210014304714799),(1718,85769960726549),(1724,53332152950839),(1730,9445872502350774812829),(1734,1153060608398893261),(1738,1261061224729313297),(1739,4169401061502011736081),(1741,549700692145365843807275499662),(1758,1153045214162182303),(1762,33615920458638984961565922998374854480223581601833),(1767,1139536613564719249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2694931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x159c0108c7f0001 0x349c26c845b042a 0x25ec38d87b713a2 0x1d4c3aa85f31962) (w 0x16544b6874d0ea2 0xd2c17782f7169a 0x25c47782c101c6 0xf441380c103ae)) (q (w 0x243c26889590b82 0x32e449a802f12c2 0xfb4675801512d2 0x2bc2d486710cc6) (w 0x120c0d040019142 0x103c68f843b046a 0xfb400385d1029e 0xf62638663002a))) (q (q (w 0xf400081f70451 0xfb405785a919d6 0x83c0554001804a 0x31446b8055020e) (w 0x2dc0b2403d92b2 0x23bc19a82c1156e 0x684303896d007a 0x256441385951142)) (q (w 0x177c1fd83f70812 0x19c433680eb037a 0x1efc21c82a30cc6 0x1cbc2518c2901e6) (w 0x24d400089430a0a 0x25a41f680071972 0x1052000c025002a 0x1c1201ec2fd0c0e)))) (q (q (q (w 0x23bc1ab82c100ae 0x14dc2ca85f307a2 0xd143bb85790aee 0xf40d08409090e) (w 0x25a4614866d098e 0x256421c8001005e 0x11042ef88a10ba2 0x250c39784a30a0a)) (q (w 0xf61f68025002a 0x15609181d7019d 0x15e4b686810001 0x317c0d0816d0d4d) (w 0x2641d98409144e 0x1b146c68d851ab6 0x15940128015000e 0x87c2ef8057007a))) (q (q (w 0x40446b8849065a 0x25e26f80f5020e 0xfec3cc88770435 0x25c00c89930dfa) (w 0x406c8025005e 0x5c2988911007a 0x26845918258812f 0x3437982b30572)) (q (w 0x79c17d8a9b1696 0x25c45085c100c6 0x1a6c017896102a2 0x544b4803d01b2) (w 0x15c000803b12b2 0x1e64381805a801b 0x1bf41af83530566 0x79c28382fb1696))))) (q (q (q (q (w 0x243c45085c100c6 0x86a04bc0d912c2 0x1e642b784930ef6 0xbc37986fd12f6) (w 0x23ba04cc03d004a 0x1cca055c357065a 0x6c05582ff163e 0x26410b813111ae)) (q (w 0x34413809701b2 0xf402b803b12b2 0x544b4802f0002 0x36029803d0a7a) (w 0x24d401e802f0fc9 0x9f200dc0f51972 0x292467687df19c6 0x28642728a1b0f1a))) (q (q (w 0x14e4d4853d0c26 0x134407a801b01aa 0x1a6c0178961121e 0x256400a8969007a) (w 0x24d402b80010076 0x16b4402401b9972 0x361465e88d704b6 0x1c362853d1a4a)) (q (w 0x544b4803d0aca 0x32e449a803b12b2 0x23bc3c6801b0002 0x40415a409780ae) (w 0x258448780971092 0x256400a8969007a 0x32e449a80570076 0x4b204bc00111de)))) (q (q (q (w 0x4c45a68485020a 0x209c06a83570256 0xbc48788ef012e 0x32e449a800d0002) (w 0x1bcc3a6801512d2 0x16c541812a812f 0x258448780d50a7a 0x24d40068001005e)) (q (w 0x544b4803d1972 0x2122006c78d0de6 0xd1408080910eca 0x14243518b8900a6) (w 0x125422f8dcf038a 0x15b465e856f100a 0x209c298837d0a7a 0x13443c68097001a))) (q (q (w 0x940178961121e 0x544b4803d0d36 0x15c000803b12b2 0x3600d8cb9126a) (w 0x544b48caf0079 0x15c000803b12b2 0x6e4d08cb9126a 0x1424351400d801a)) (q (w 0x13440a88dcf04fa 0x16a204bc69b002a 0xc04b81a101de 0x2e60484870016) (w 0x1a6439186c516b5 0x2b415780f50eca 0x6e45cb8053012a 0x16c4138531012e)))))) (q (q (q (q (q (w 0x2c10d88a100aa 0x124c24a821105da 0x33b465e856f100a 0x1bcc3c687b30ada) (w 0x256400685330036 0x1a6c65c89350076 0x401e856500ae 0x243c4b0802f004a)) (q (w 0x541f684d112d2 0x3628683968017 0x6e03e80e702f1 0x3142012c4991799) (w 0x58c39d402f8d6e 0xee33386690d26 0xf621084730b69 0x422029cc9718c1))) (q (q (w 0x1a540fc40558196 0x1adc17b86aa80af 0xd54002807680b7 0x140c33483910092) (w 0x19e454340058816 0x2f421c800506ee 0xc3c2cc840b1a7e 0x11b430384af0022)) (q (w 0x1aec2818ad90396 0x12404f82ac800b 0x1a541c882690462 0xf1c1e683c10d4e) (w 0x94400381cb0d76 0x4418783f90872 0x12bc23681ed0af6 0x18a435d850315b2)))) (q (q (q (w 0x181c0028603088e 0x16e45e587ba80ef 0x253c4ac83a31676 0x442b28909136e) (w 0x180c01f860715b2 0x1435d8503076a 0x9dc0ec400580ee 0x992002c6bb000a)) (q (w 0xfe00286bb04e6 0xfc0ec827315b1 0x1635d8503000a 0x1224002801f0a91) (w 0x194094403f800a 0x72c35988050fc2 0x41c0d6854b0746 0x24d44308a470336))) (q (q (w 0x1a4c00283b50aca 0x32c1cf83ef07ce 0x1aec1b7866909ae 0x1de006803f0a0a) (w 0x1403b80230d59 0x1aec1cf83ef07da 0x161b3803f0a0a 0x1de002867b150d)) (q (w 0x1f6282872f07e5 0x23e4643825501dd 0x1f433484c70532 0x1c614872f01e6) (w 0xfc282800500ee 0x153443040058d76 0x1de1b3800c807f 0x2a3a03ec0231211))))) (q (q (q (q (w 0xecc54540978a3a 0x92204cc11d044a 0x70c006409f8a06 0x2b633c88c68157) (w 0x2be3fb80d70ff1 0x2de002817f1191 0x64a05ec1d3062d 0x152449a405180a2)) (q (w 0x24d42b282190183 0x3560fb800c819f 0x1b8a06bc00b129d 0x1344ed85590aae) (w 0x246449c8bc90a02 0x1d2433d86790cee 0x63404789c681b3 0x118422140e38322))) (q (q (w 0xedc5b389c501d3 0x283c691887f0732 0x69c14340ef8c26 0x6d40ce883e820b) (w 0x48e0da8c46823b 0x1fda093c6791075 0x1ac2094c8050cf2 0x51e08b812d8cf2)) (q (w 0x30020a7c04b084d 0x1b820a9c093097a 0x1b820abc81b0046 0x19d44cc415989ce) (w 0x20a40ac815682b7 0x26640d3812302b6 0x55e302805a8247 0x184404d84130921)))) (q (q (q (w 0x18fc35183f50926 0x17cc3058d011a4e 0xd8204dca3f0582 0x185419083890a06) (w 0x5660e1800d0b96 0x56435487b50135 0x70c00681950b96 0x48c2a9815705ee)) (q (w 0x26c04f88048137 0x26e09181b10aa6 0x201424480eb0639 0x3ac0ed805e813f) (w 0x37633c80dc82b3 0x26c04fc09f0252 0x55c0ac825b0362 0x62c0e383b50246))) (q (q (w 0xed4091815702b2 0x144545409b838e 0xfd404f81170aa6 0x55c12d81c70a56) (w 0x4a4040847a80a3 0x199c1fa86cf0852 0x7f430481db13c6 0x56404d805110e6)) (q (w 0xed40e3825b02ae 0x48c0d881c3032a 0x4a406e848880a3 0x1a8c62f8c6c8137) (w 0x2ac45758c71044a 0x45c17b809b01d6 0x17c04d409f8762 0xac03d409b813e))))))) (q (q (q (q (q (q (w 0xfd4232832b02e6 0x26452e402b85ee 0xac08b809b0aa6 0x154c2f2402b838e) (w 0xa7c009800f07ba 0x1a4c301824b0012 0x16c35b8ba90cd2 0xed4028802b080e)) (q (w 0x48c0d881c3032a 0x3f400d402b800e 0x2442028c0e30b5a 0x2fbc184801b029e) (w 0xc9c0288ce50106 0x5d2028c4c1038e 0xc24040847d030a 0x16e26083b30762))) (q (q (w 0x7740418bef04d1 0x23c0288ce508fa 0x6c488874501c6 0x3392028c05b0982) (w 0x1724049870d0106 0x5ca03dc4c10612 0x14404dc13901c2 0x146402805b00f6)) (q (w 0x4b40a3808f0311 0x16e0a8817301d6 0x3ac09681670c71 0x157c007407b82a2) (w 0x136c3c5409f822e 0x27c1ed83df0cf2 0xb7403d81790106 0x130402d813d0276)))) (q (q (q (w 0x5d202dc09b0036 0x20416f817900f6 0x16e260805b0762 0x4c1ef83250ce5) (w 0x3c53183430312 0x15542a7816b0106 0x1724049870d02a6 0x3f418483b105aa)) (q (w 0xac02d84c1038e 0x65409181b100a2 0x48c0ca8051080a 0x2202028c02b0362) (w 0x1460158051093e 0x4e40c387150891 0x20c32383f502e2 0x19ac19986a30afa))) (q (q (w 0x1c0918195097a 0xed401580510d82 0x144202880480a3 0x2512015c1b10056) (w 0xac4a1867501b2 0x19d45dd402b836a 0xdac09340518056 0x14442586d7107a)) (q (w 0x4740828bbb033a 0x4441d402b8056 0x16e42480518cf2 0x1c8411e827101dd) (w 0xcec3e387b70f82 0x1a443e587571a7a 0x15203dc2c10b96 0x3d4368812b0402))))) (q (q (q (q (w 0xe2403d82071516 0x1f2c3ab86fd1a7a 0x210c34f86910696 0xb0402085cb022a) (w 0x20fc0e1800d1092 0xac0e384df00b6 0x1b5c42440558c62 0x1564258055107a)) (q (w 0x1b5c020813f024d 0x16c028883e80b7 0x212436b883d001a 0x70c4258055108e) (w 0x15635b8a0080a3 0x16e46480230805 0x218203dc00707b5 0x112422784550046))) (q (q (w 0x1ee2040c7a5000e 0xf7c03d8081196e 0x1784006407b800e 0x27e08985d68103) (w 0x128a06cc0130f21 0xbe40a040dd8976 0x38e0dc864681c3 0x3102077c023003d)) (q (w 0x443ae40fd833a 0x4561ca8368820b 0xea01ec41f0079 0x184c2e9403b800e) (w 0x48e16c800c823b 0x32093c5dd0019 0x1764006412d8bbe 0x4ee167800c8273)))) (q (q (q (w 0x32036c06d0019 0x88c006413d843a 0x1ce039800c827f 0x8b2006c2530019) (w 0x8cc11741418466 0x53e1198204828f 0xcd20a9c23305d5 0x8cc2f141578466)) (q (w 0x56e0da851482b3 0x1ee270807b03d1 0x13da0aecced07f9 0x19843a384fd083a) (w 0x1b942cb859107d2 0x9a20b1c59707e2 0xfa091c1230276 0x154c41d403f8aa2))) (q (q (w 0x23c0a3413b922e 0x2d402380b082cb 0x1e14014807a808f 0x17442c1860d0906) (w 0xa6205868908de 0x1572058c2af0019 0x2f205ac40f027e 0xe8205ec3a301fe)) (q (w 0x4c03d4167802a 0x231a004c009001e 0x3e46f800502fe 0x1a8a009c09302c9) (w 0x11c05980830122 0x24624a8542808f 0x2c201ac3f10069 0x6a411c40b1840e)))))) (q (q (q (q (q (w 0x3609f800c8167 0x28ba09fc4ef17c9 0x13fa0b2c5830ba2 0x24640a80910a72) (w 0x5b61a289f31949 0x5be0738b0b0211 0x1f4a0b6c00702d9 0x5c617b81fd0c12)) (q (w 0xd610080710069 0x1c6031802117c1 0x220b9c9bb194d 0x6242ac816b0632) (w 0xe141d9809307d6 0x28fc0dc811b06e2 0x15646cd416b800e 0x46c256809508fa))) (q (q (w 0x1e5a04ac0070372 0x2c54341778a82 0x35a005c687124a 0x2206bc9590b72) (w 0x271c0ba41858aae 0x180c04180e3010a 0x12fc51f81b910c2 0x1bf44e880908107)) (q (w 0x235a042c7e10fbe 0x1ea048c00502fe 0x25404140e181c2 0xdf44f7408382d6) (w 0x13ec2d18008812b 0x1c13440e38a06 0x5d600389b082d7 0x2ca20c3c0070615)))) (q (q (q (w 0x1c42e4189800e 0x63e0038b608317 0x2ed20c9c0070b69 0x1c1d84195800e) (w 0x66600384aa832f 0xc720cdc0070b75 0x1c2f6419d800e 0x69e0038262834b)) (q (w 0xb720d6c0070c99 0x1c3a041b1800e 0xf6003803c8387 0x48a0e2c00713e5) (w 0x64c0824007800e 0x140c35b81430f36 0x253c2fe8d30820b 0x7261ca89828247))) (q (q (w 0x24920e5c6851069 0x4c0c841d1873a 0x1adc63c40138646 0x18436941d38912) (w 0x181c304808880c3 0x76604888ee8113 0x371439141dd92da 0x28616086130142)) (q (w 0x30e2a380c30011 0x15b20f1c4a70011 0x1b403d41e58e7e 0x199c653407380e6) (w 0xb2c20c41e7981a 0x19ec00541e9886e 0x7b60e786fe8017 0x256a0f7c26d13ad))))) (q (q (q (q (w 0x2dc47041f18e26 0x3e007892683ef 0x25120fbc1f7126d 0x16c46c41f988ea) (w 0x7ee10488f080b7 0x7fe49c817f12a1 0x1bf409580391685 0x24a201cc6910f96)) (q (w 0x3c48c41f783ee 0x80e0088922801f 0x78a102c1970afd 0x15640c841e38966) (w 0x82e237811f091e 0x6cc161849d0151 0x64c364420d80ca 0x329c289866d0012))) (q (q (w 0x27e04f892e8327 0x4c401c80fb00c1 0x33c49940398256 0x33e0b3862c80c3) (w 0xc4403d806b008d 0x1ae0f18189008f 0x11a07dc5590309 0x1a34071404783c6)) (q (w 0x69c461412b8236 0xa426581f482cf 0x6162818689023e 0x1b141de824b035d) (w 0x6260058565072a 0x69e00582f70d51 0xa446c862d082d 0x3ac0728ba71052)))) (q (q (q (w 0x545c6804d0a02 0x2c49b84c312ca 0xe544c680688053 0x1a44665896a80d3) (w 0xc40f880cf002a 0x137c29e8d7900b6 0x24da014c00b0052 0xa601489450022)) (q (w 0x16fc309870b0d21 0x6bc67a81f0835f 0xa426f801512d6 0x17aa0d7c00b01aa) (w 0x323c5b7831b008a 0x1d0c08383950e16 0x1bf4160872100e2 0x1162e586910f96))) (q (q (w 0x14142e883ff0385 0x1c6005858307da 0x6bc00a804512d5 0x2ac02d40458052) (w 0xa426f8045035f 0x2ff405041c38016 0x1c8c30982750c86 0x544b58b4d0582)) (q (w 0x283c4d087b70386 0x1f2c3e087c70eae 0xac0f880cf0d22 0x137c022805b0062) (w 0x2c48985870052 0x11600580768053 0x7e2050ccb9126d 0x10440f8807104be)))))))) (q (q (q (q (q (q (q (w 0x1a443e080c511b2 0x1dc00a896b0b96 0x28401488f109be 0x1b421e40298016) (w 0x134280812d081a 0x1682026c00b07da 0x1d0c3ce8317178e 0x2092038c7e10fb6)) (q (w 0x1594362824b00d2 0x1f044d080a3076a 0x1a600580230d22 0x1a2050c00b0155) (w 0x141426a4069882e 0x16fc04f80688157 0x822034c0231266 0x2ac494806900ee))) (q (q (w 0x4b46498a290cda 0x13442c3801507da 0xa4011804d01aa 0x19c408440698016) (w 0x2c07582f7061a 0x13403481ae80ef 0xed40ab404d8016 0x1e843108b1e80d3)) (q (w 0x110a055c30f0292 0x1a7c391849903de 0xb042338cb50576 0x26843e587570056) (w 0x1a443e387b70f82 0x3c2067c00b0c26 0x266c0d341af8016 0x78e06282088387)))) (q (q (q (w 0x134410482c10311 0x2220c4c0231266 0x69c023867102de 0x20ac1e785a902f2) (w 0x92c29881bb182a 0x2c1cf83ed01d6 0x73c3d48bf08113 0x30520bcc12f0486)) (q (w 0x1743c18009037a 0x22c3fc81bf02f2 0x15cc0f08201013a 0x160c67a85d102ca) (w 0x8e428380ab03e2 0x624044881b0352 0x23dc04f8685107a 0x1f2c39086fd0eae))) (q (q (w 0x1f244e887c11342 0x5449985cb0d22 0xa40118cb9009a 0x78a044c00b07da) (w 0x161c01881f1019e 0x5449985cb09a2 0xa40118cb9009a 0x22402d40158016)) (q (w 0x55a00accb9002a 0x2dc0268089861e 0x8c65c80151252 0x3ac079409f8052) (w 0x12441b40ab8016 0x1fe43ab84390356 0x2df406187bd0812 0x17cc30380590e46))))) (q (q (q (q (w 0x3b41bd866300f6 0x3cc61480dd0ad2 0xb041f6872f0a0a 0x206c00581c700c2) (w 0x16c01881f10156 0x5449481f7013e 0xa4011804d1972 0x5600580010016)) (q (w 0x79a014c00b0189 0x2c06a86b7024e 0x56c04b876a8093 0x14f40da890f12c2) (w 0x2c07581c2809b 0x2c15280de80b3 0x5633a801480c3 0x204bc2031265))) (q (q (w 0xcfc000c00b002a 0x27e0008aee802b 0x9ba055c00115f5 0x184c58f85410ace) (w 0xc542ce86ee816f 0xeec40c874d12fa 0x6d41a582f70c6a 0x2c33a8927072a)) (q (w 0x329c48e86670d52 0x19d449389af08ee 0x35431880010b0e 0x2b433c800b024e) (w 0x35e405640c38002 0xed40ab80c2818b 0x242ac816c8187 0xdb432f860701ce)))) (q (q (q (w 0xbdc18383931986 0x33e0058313147e 0x1b7c367813d0335 0x16dc2df891d0b06) (w 0x1b140678819082e 0x248c48f8565076a 0x1a1441d8675124e 0x37e00580d50002)) (q (w 0x248c06f85cb0085 0x19e40da8001122e 0x406280c3015a 0x4078863c8087) (w 0x30e00088df0016 0x73c5b58bcf092d 0x31653e8a5f1b2a 0x30e02186790185))) (q (q (w 0x365452f80210171 0x11a010c00b0586 0x11e51f8119035a 0x79206fc08f0376) (w 0x41c29e847f0606 0x6c03d80df122e 0x247c53e80210fee 0x25ec3e587210dfa)) (q (w 0x1a443e489d10f82 0x54434d89230b96 0x1a1441d81bb0136 0x11a010c00b073e) (w 0x26c00d807b011e 0x6e005839f0376 0x1fdc00d801f122d 0x1a1441d80210366)))))) (q (q (q (q (q (w 0x446f809f008a 0x22c23d81408043 0x167c24186270ae6 0x47c0b285d1037e) (w 0x245c2c1846f0dbe 0x314077891d0fee 0x14742938507016e 0x161c01088190352)) (q (w 0x1f04342883b123e 0x1f244e887cb0dfa 0x172c34887c70f6e 0x27c34d8923008a) (w 0x4061804311be 0x15a010c00b0292 0x33458340478016 0x15b45e781cf14b6))) (q (q (w 0x6a411c850714fa 0x7c48b801b1032 0x27c0108bb30fee 0x1f2c3e486fd13a2) (w 0x20ec02285cb0d22 0x247c49188df0d0a 0x30c02180010292 0x2b84062401f8cf2)) (q (w 0x8628f85190366 0x7e000801f0159 0x25b42fe82f702e5 0x35400089250a42) (w 0x2122021c00b024e 0x329c336862302c6 0x44c4b689350bfa 0x10c02288ef0156)))) (q (q (q (w 0x449280d5024e 0x235c034800b12d2 0xd344924043803e 0x25202bc01f0002) (w 0x10c47780570d72 0x58a021c01f12d2 0x15e2fe84cd0cda 0x249406a867f12da)) (q (w 0x176c3ca89350002 0x7b2045c00b12d2 0xcf405d813700c6 0x5845928a7100a6) (w 0x1504250846308ba 0x148c311856d0ae2 0xe544e581a916da 0x2a245b785f680a7))) (q (q (w 0x36c3ab87430dfa 0x258404580530f32 0x188c42483950352 0x14e00089250a46) (w 0x23bc4b481af0699 0x44928d6d00a6 0x52446b8043104e 0x3fc1634043803e)) (q (w 0x33c1b688490196 0x1b14290896d05ee 0x23bc6bc89350aca 0x14e0058001124a) (w 0xd3400580d5019d 0x35402986231092 0x24d42b286310d8a 0x23bc00089251af2))))) (q (q (q (q (w 0x1de40a640538016 0x36c00e88151886 0x4c407c810300ce 0x7629181b509a6) (w 0x1d543cc88150299 0x6d400e86fb0dfa 0x7424a8176803b 0x209c6b685230eb2)) (q (w 0x6d41ca8b6d00a6 0x2584000892511de 0x7c46b8149008a 0x2144ba401d8086) (w 0x3592029c19f0a8a 0xfd401b808d052e 0x2a405380790f02 0x1c9c4d086eb0dce))) (q (q (w 0x147c37986f90a82 0x1eb46ca8d970a32 0x6cc03282c3093a 0xc4c023801b100a) (w 0x24940298849147e 0xbdc31889610002 0x4d40b440638016 0x2db45998ae50e02)) (q (w 0xe8c2fd8545010a 0x82033c0ff033e 0x1ba437586f70f26 0x863c08079041a) (w 0x1bb405480790f01 0x12740108bb30f32 0x20140d980650586 0x28fc18980470036)))) (q (q (q (w 0x32c06880671092 0xbdc03488ef00c6 0x524089896d126a 0x235c4b08001124a) (w 0x7c00e80430c62 0x7c055800b02a2 0xfa43a3816c8037 0x8600585930b3e)) (q (w 0x258400080531249 0x2b8411c83d680a7 0x1bdc4e883631886 0x1d443aa89a11392) (w 0x27a45b6874d0e9e 0x23bc16081a9072a 0x6c41389610b0e 0x249446b8043003a))) (q (q (w 0x13f2031c01f0002 0x3d45fa84f70846 0x2564309820f0a16 0x19c417980210ba2) (w 0x2c31886650cde 0x1004483878c8043 0x1b2c5e7875f0166 0x150407c8103039e)) (q (w 0x83c2e08beb0a16 0x5c1ba89590c26 0x4492852312c2 0x182435540678352) (w 0x2c1cf81750786 0x25642998bec80f3 0x2fc03c820b031a 0x2c5403386e500f6))))))) (q (q (q (q (q (q (w 0x6a431880210212 0x1eb440281bf073e 0x148c0298849126a 0x44928d6d104e) (w 0x3840b540218016 0x14cc0c88093011e 0x82c4ac861317d6 0x7f410081750dca)) (q (w 0x24d403181bf0042 0x6a4318811312da 0x14c42487ad100a 0x6c6b688270a46) (w 0x10c00e8001124a 0x2c00f814911ae 0x7c00089250cfe 0x7600580348037))) (q (q (w 0x3aa00fc00b0211 0x2c07240218016 0x10e0058120806b 0x6f2029c00b01d9) (w 0x2c0e340638016 0x1e600581fc80cf 0xbba042c00b0401 0x2c1cf408b8016)) (q (w 0x23e00582f6811b 0x61a049c00b0609 0x2c18940958016 0x2a6005832e814f) (w 0x2e2055c00b06c9 0x2c02040ad8016 0x2ce00583808083 0x92a05bc00b0705)))) (q (q (q (w 0x2c08540b98016 0x2fe00581a48177 0x76a061c00b018d 0x2c01840c58016) (w 0x17e005805e8063 0x39a063c00b0529 0x2c06a40cd8016 0x1460058050819f)) (q (w 0xaa04dc00b0135 0x2c0b8402b8016 0x2e005816e81a3 0x250c00d80010e69) (w 0x27c4b640d58036 0x1a400a80d50092 0x3e33c800e802b 0x19d400d80498002))) (q (q (w 0x141a6409f802a 0x27c492801511de 0xc7c00ac0d50002 0x5600a89690002) (w 0x27e00082e9118d 0x4ec0384015802a 0x16fc05e8679193e 0x1cb41ca84df0c26)) (q (w 0x5406a800f0a06 0x3e33a801b0002 0x23bc38c84c91009 0x327c4774071800a) (w 0x2c205ec96d000a 0x1c6407e8a8d15e6 0x2f43f087570e86 0x2c64b6800511de))))) (q (q (q (q (w 0x2c442484b700e1 0x25b400288ef072a 0x3c49289590cfe 0x33c00a8001025a) (w 0x61406a400f81aa 0x3e00780150c62 0x564b6800511dd 0x124007c069001d)) (q (w 0x35400780150036 0x457d8675001f 0x13c48b400f801e 0x5600786790002) (w 0x1b1a00dc0011249 0x4007867f0912 0x302007c0150036 0x3c04f40158002))) (q (q (w 0x6e16083ca801f 0x13ca024c2c11a69 0x284007404f8dfa 0x27e577892480e3) (w 0x3c2ed8d310325 0x126a058c0011076 0x119c2d38d450bea 0x12fc2ed86570c22)) (q (w 0x8f415782bf0fee 0x1e43b68205040e 0x137c051806703c2 0x448e80710b86) (w 0x2e1205ec00f0062 0xa6c15387f70bb6 0x24c04a8457040a 0x20ec05e80b10696)))) (q (q (q (w 0x1d5c3908a0f1342 0x1a443e587c10346 0x137c05180671232 0x247403885c311e6) (w 0x2c600780310002 0x70400940bd94ee 0x4ec22b82050fee 0xe241cd87571076)) (q (w 0x24c34885ef0f96 0x170c05880bd0696 0x137c015807100ce 0x26bc0078031123a) (w 0x449389230b0e 0x3a2009c001124a 0x119c4e2872303de 0x26843db8b4d0576))) (q (q (w 0x1f2c3e087c70eae 0x1704160802b0b0e 0x24e3098071001e 0x4c2e089250d22) (w 0x3c0188001123a 0x404f401380e2 0x4e009809f8d36 0x18940ca40b18cf2)) (q (w 0x20146e780d10012 0x1c415782bf0cae 0x48c5e285db0bfa 0x43205ec587011e) (w 0x186c37b89d101ee 0x34d44d987510eaa 0x3061cd8b6d0a8a 0x2f441385230715)))))) (q (q (q (q (q (w 0x28c01580710182 0x2564487801309be 0x1fd205ec00f0062 0x12c1f28451018a) (w 0x51c4f6862f162a 0x12fc0418657054e 0x415782bf100a 0x1c4007803100ce)) (q (w 0x15a025c5db0bfa 0x2d040b540578bb6 0x19c053807b0132 0x1d1c01d86a88107) (w 0x22c2ed85fd07ca 0x3c02b811b0d1a 0xb5415386568077 0x12fc01d840d028e))) (q (q (w 0xc402e8065100a 0x8142ed85fd00e2 0x3c033805700f2 0x22c0418d6d14ea) (w 0x8140cb82070096 0x15c0f08079010a 0x1c403380bd1092 0x4c4a1800f0056)) (q (w 0xee058896912da 0x28442d785db02cd 0x712025c00f0062 0x33fc303866d0186) (w 0x140c09584f709ea 0x154c007811b0d1a 0x25a4025896c80af 0x279201dc03b0162)))) (q (q (q (w 0x256430982c10056 0x12e038800f0062 0x28ec066801d1009 0x9ac13a82710106) (w 0x25b426f80a30156 0x3c01889590b82 0x2faa00ec15100e2 0x148c0c18c13004a)) (q (w 0x28c015801d104e 0x1704487801309be 0xb044a189b31092 0xc44ac861300e2) (w 0xe3c1cc8389001e 0x7601d80b10096 0x184c03885c117e5 0x2d341a5801c804b))) (q (q (w 0xe242bf8207004a 0x212401580670096 0x1c416089431366 0x3c01889590c26) (w 0x212200ec03b0162 0x25b400e801b00ae 0xac01880b112b2 0x6e038803b001e)) (q (w 0x4e00d867f0025 0x1940574015802a 0x78415781b10486 0x1a5430884cd0cae) (w 0x435486af0cce 0x206200dc5db00e2 0x6c1a5808f02be 0x14f4433856f0926))))) (q (q (q (q (w 0x1c8401588f3123e 0x27443e089a10f96 0x170c00986910f92 0x3c0188001123a) (w 0x9e401c401380e2 0x119c1df81290e52 0x184415781b10302 0x28442d7881900c2)) (q (w 0x4c48c80b70d6e 0x248c48f86c7135e 0x1f044d0858711e6 0x1bf40eb87570576) (w 0x24742e186910f96 0x5400089250062 0x27c038800f0056 0x24a009c015073a))) (q (q (w 0x170434880130cea 0xc4000891d124a 0xe740098071001e 0xa446f4013802a) (w 0x6009800f0002 0x3c33c802911dd 0x32000c0010026 0x135c03d807300c6)) (q (w 0x19dc492400d8152 0x4e33a8a02801f 0x1a140bd40158002 0x6e00082e30002) (w 0x3fc5dc86f31715 0x6d400d88d71092 0x760e588c08037 0x231a012c7b11191)))) (q (q (q (w 0x74012801b0f5e 0x1ea00dc00119ba 0x3ec059850113b6 0x6c5c78bc9006a) (w 0x413d8001169e 0x7602080a08037 0x9601a805300f5 0x3374000801d0035)) (q (w 0x7633c801b8002 0x15bc1de80a5025d 0x2ee4522874d0de6 0x2d7a018c1b5072a) (w 0x114000801b003a 0x3364000801b8082 0x6c4a1401d8002 0x7ea00dc001003a))) (q (q (w 0x7608984df1af2 0x33b418184790e61 0x29144cb856f0592 0x454018826d0526) (w 0x2e9462d8395036a 0x52429e896111de 0x72018c107061e 0x7600d80310cea)) (q (w 0x403e8001131d 0xc405088d68063 0x19d400ec01b003a 0x76000801d1406) (w 0x16403b8605029d 0x1daa018c00118aa 0x33b408981e50896 0x46644035836a))))))))) (q (q (q (q (q (q (w 0x29045868a048073 0x20ac67b842d0c22 0x34c40d38009178a 0xc40478605024a) (w 0x1e1c29288048077 0xfec24584e30be2 0x180c327843b0012 0x20ac60a81a7178a)) (q (w 0xec0a78033004e 0x405c80230a7a 0x81c512823e8077 0x201462f8065036e) (w 0x18140ce80ab034e 0x53c3a2825b04d6 0x7c0f0815112c2 0x1060008067011e))) (q (q (w 0x179c1fd80ad12ed 0x2f14402843b00ca 0x2c0138c150372 0x212402080170066) (w 0xe241cd8399071e 0x166448781130076 0xb4011894f0b7a 0x7840a8853d036a)) (q (w 0x4033808f003e 0x10ac41581a68017 0x2e4018800b0c96 0x274c1c7895e8017) (w 0x2540af828d14a6 0x5e0da853d0696 0x10b41338a411009 0x20ac4cd81550012)))) (q (q (q (w 0x181409286a90d26 0x14f40ad8017036a 0xb6011890f12c2 0x10ec1fd82410099) (w 0x9c60a8bc50756 0x14f4016814f0066 0x253c2de8599036a 0x266a013c0010046)) (q (w 0x1a9a016c82b0856 0xb601686a90c96 0xadc1ac815f13a5 0x9a018c1b50a7a) (w 0x14f40ad8017005a 0x9e011890f12c2 0x294c3a5834f0c39 0xe641c78724805b))) (q (q (w 0x7c01880270077 0x2c413815b002e 0x8c4b0890f0a7a 0xac4502400b80ce) (w 0x14741a78ad10e4a 0x6d429e852702be 0xc40da853d005a 0x209c0ad80310076)) (q (w 0x243c29e800b0042 0x362005c02312c2 0x33ac60a8603158a 0x66401980c7034e) (w 0x7c2ea868b029e 0x5e0008067011e 0x19a4562824d0011 0x181469881a70cce))))) (q (q (q (q (w 0x26345808f002e 0x1bdc4e88b310069 0x1d443aa84451342 0x270c39282bb0e9a) (w 0xc40da853d0e72 0x14f40ad80310076 0x256200bc961121e 0x209c010800b0012)) (q (w 0x235c00d8023002e 0x2600d80390046 0x2e477802311e1 0xe4004802312d1) (w 0x7400d80890016 0x1b1c00781f28013 0x6c26f81130012 0x2e2004c0150002))) (q (q (w 0x10444ad400f8d72 0x34c0ae401d92da 0x41c39c85350c1e 0x1a9436d878d0352) (w 0x209c4ac85bd041e 0x8c0078961129e 0x4083853d003a 0x21240c78804801f)) (q (w 0x173c01c808d0046 0x3c2ea8a190de6 0x3e29e8107155e 0xa400ec05b11ad) (w 0x1d4022800f004f 0x4c00d800909be 0x448440098002 0x6c00481d1001f)))) (q (q (q (w 0x2e943c48c5a8013 0x2400d853d036a 0x2d3c00d800b072a 0xa6000801b0226) (w 0x44a785cd12a1 0xa4050801c805b 0x209a00ec01b09be 0xe401180b9002e)) (q (w 0x18c4362800b003a 0x44c5a7801b0012 0x2e00a80010036 0x640374017808a) (w 0x97c379878d14fa 0x524083853d0e72 0x1aa00cc1a9061e 0x84023809b1562))) (q (q (w 0x2343188019104e 0x2abc42481bf12c2 0x41c2968023100a 0x5c00480390a7a) (w 0x137c013801b0016 0x4009800b0036 0x44c00789248013 0x243b780090036)) (q (w 0x260008cdd0002 0x1e08280bb000d 0x400480111255 0x2e000894f1212) (w 0x19d400584df0059 0x19dc005c001129e 0x5e25a812a801f 0x62a003c6b7000d)))))) (q (q (q (q (q (w 0x2040034019804a 0xfc017400792da 0x6e35b808f1402 0x244b680050111) (w 0x1e004800f000e 0x32401e807f0389 0x52c2768043020a 0x2fc05d83a505aa)) (q (w 0x38c02a84b50c06 0x19c35b85030286 0x4fc01f401d8d1a 0x73400e8ac9005e) (w 0x140c25d85810036 0x5a00dc96d0d6e 0x140c46b801b0aa6 0x76400483b512da))) (q (q (w 0x24007896d000e 0x2c33e800f126a 0x2c3418096800f 0x2efa003c0070012) (w 0x2c00481df0122 0x74a00bc00f000e 0x2c5df811119ca 0x2400b800709be)) (q (w 0x1c00781d1001e 0x1c0078968800f 0x240088908800f 0x445d7400b8002) (w 0x2c000894f0012 0x2332005c00104f6 0x254447281ff000a 0x772002c0010aca)))) (q (q (q (w 0x1600480050cee 0x171410982790391 0x41c4b081490c26 0xed402f8999104e) (w 0x6401b80070c62 0x24007800b11ae 0x306c00640118002 0x10fc23484830342)) (q (w 0x18c409c840f016a 0xc0048505000e 0x441c3400d80da 0x2664006895901ae) (w 0x235c083805f0032 0xed4007800b0c62 0x360008009000e 0x3c006801512d9))) (q (q (w 0x36000810f00d2 0x400680130009 0x7a2006c0a1000b 0x36f406e86a307ce) (w 0x137c0038631028a 0x400485050016 0x135c37e8b348023 0x12bc65a81a10f7a)) (q (w 0x1414002802b0926 0x5600386130012 0x642bc87670595 0x14431881590a0a) (w 0x1c0068959023a 0x249400481dd000a 0x4005800f0226 0x12f45788014802f))))) (q (q (q (q (w 0x1442828511002e 0x342e38959023a 0x240ee8005000e 0x2c0078113124a) (w 0x8940b540158002 0x1aa4145869518be 0xc9a00bc0630086 0x1aa43318095044a)) (q (w 0x19c00b899b09ae 0x242828019000a 0x1ef4065804e802f 0x328c1418723003e) (w 0x19c31885f30d42 0x400382c1000a 0x5c1c489e48037 0xb2c1f380870036))) (q (q (w 0x7042ba8153100a 0x17c160802b002a 0x184c001850502fe 0x1440088019022e) (w 0x7740028959023a 0x1c318800d02b2 0x25b40058113124a 0xe0008009001e)) (q (w 0x7ac0998c4909d5 0x1c1c4bd871b02fa 0x12430b874d0ea2 0x152c1cd8101044e) (w 0xb04002802b0016 0x2cd400f4011800e 0x1c6c37b809d03c2 0x2541de80650ea2)))) (q (q (w 0x345c1408389100a 0x44028811703aa 0x209c01b80030b32 0x19c318805f0032) (w 0x14015817f129e 0x2c089892512da 0x2400781dd0582 0x4003800d0b8e)) (w 0x10026 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h36 h44 h58 h59 h63 h64 h92 h100 h110 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2694931 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3913,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z929,(R Z1787 u36 36),Z2792⟩,⟨⟨Z287,(R Z4012 u124 124),Z287,Z287⟩,(R u85 Z1108 85),(R u101 Z1986 101),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u12 Z519 12),Z4088,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u92 Z1317 92),(R u100 Z2251 100),Z3449⟩,⟨Z753,Z1544,(R Z2487 u110 110),Z3719⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3954,(R u1 Z43 1),(R u1 Z43 1)⟩,Z971,(R u100 Z1850 100),Z2838⟩,⟨⟨Z353,(R Z4031 u124 124),Z353,Z353⟩,(R u85 Z1159 85),(R Z2034 u36 36),Z3199⟩,⟨⟨(R u12 Z566 12),Z4119,(R u12 Z566 12),(R u12 Z566 12)⟩,(R u92 Z1373 92),Z2341,Z3515⟩,⟨Z786,(R u63 Z1571 63),(R (R Z2615 u49 49) u59 59),Z3792⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3973,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1014 u28 28),(R u100 Z1870 100),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z440 65),Z4050,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1200,Z2057,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨Z656,Z4137,Z656,Z656⟩,(R u85 Z1481 85),(R u63 Z2390 63),Z3578⟩,⟨Z812,(R u92 Z1638 92),Z2654,Z3858⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3992,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1066 85),(R u37 Z1908 37),(R u121 Z2936 121)⟩,⟨⟨Z491,Z4069,Z491,Z491⟩,Z1225,Z2188,Z3341⟩,⟨⟨Z693,(R Z4156 u124 124),Z693,Z693⟩,Z1522,(R Z2433 u127 127),Z3645⟩,⟨Z883,(R u101 (R u65 Z1704 65) 101),(R u100 Z2692 100),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3940,(R u65 Z23 65),(R u65 Z23 65)⟩,Z941,(R u100 Z1798 100),Z2797⟩,⟨⟨(R Z296 u69 69),Z4018,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1112 85),(R u101 Z1996 101),(R u121 Z3039 121)⟩,⟨⟨Z528,Z4094,Z528,Z528⟩,(R u92 Z1328 92),Z2276,Z3465⟩,⟨Z771,Z1553,Z2574,Z3746⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3959,(R u65 Z65 65),(R u65 Z65 65)⟩,Z981,(R u100 Z1856 100),(R Z2853 u127 127)⟩,⟨⟨Z379,Z4036,Z379,Z379⟩,(R u85 Z1170 85),Z2045,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R (R u12 Z587 12) u44 44),Z4124,(R (R u12 Z587 12) u44 44),(R (R u12 Z587 12) u44 44)⟩,(R u92 Z1421 92),Z2345,Z3524⟩,⟨(R u12 Z790 12),Z1582,Z2627,Z3817⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3978 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u92 Z1020 92),(R u101 Z1890 101),Z2890⟩,⟨⟨Z455,Z4055,Z455,Z455⟩,Z1205,(R u121 Z2102 121),Z3318⟩,⟨⟨(R Z666 u69 69),Z4142,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1496,(R u63 Z2399 63),Z3612⟩,⟨Z819,(R u92 Z1645 92),Z2662,Z3863⟩⟩,⟨⟨⟨Z173,Z3998,Z173,Z173⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1932 101),(R u121 Z2940 121)⟩,⟨⟨Z503,Z4073,Z503,Z503⟩,Z1230,(R (R Z2195 u44 44) u59 59),Z3394⟩,⟨⟨Z703,(R Z4162 u124 124),Z703,Z703⟩,Z1529,(R (R Z2456 u44 44) u64 64),Z3663⟩,⟨Z898,(R u100 Z1750 100),(R u37 (R u21 Z2716 21) 37),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3945,(R u65 Z31 65),(R u65 Z31 65)⟩,Z946,Z1808,Z2806⟩,⟨⟨Z333,Z4023,Z333,Z333⟩,(R u21 Z1131 21),Z2009,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z550,(R Z4098 u124 124),Z550,Z550⟩,Z1358,(R u101 Z2317 101),Z3500⟩,⟨Z775,Z1558,(R Z2589 u122 122),Z3760⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3964,(R u65 Z70 65),(R u65 Z70 65)⟩,Z986,(R u100 Z1862 100),Z2859⟩,⟨⟨Z403,Z4041,Z403,Z403⟩,Z1187,(R u100 Z2049 100),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R (R (R u12 Z591 12) u28 28) u44 44),Z4128,(R (R (R u12 Z591 12) u28 28) u44 44),(R (R (R u12 Z591 12) u28 28) u44 44)⟩,(R (R u92 (R Z1443 u76 76) 92) u124 124),Z2354,Z3551⟩,⟨(R u12 Z794 12),Z1591,Z2644,Z3825⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3983,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u92 Z1035 92),(R u101 Z1895 101),Z2901⟩,⟨⟨(R u12 Z463 12),Z4059,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1216,Z2117,Z3323⟩,⟨⟨Z671,Z4146,Z671,Z671⟩,Z1504,Z2413,Z3616⟩,⟨(R Z828 u76 76),(R u92 Z1651 92),(R u100 Z2676 100),Z3874⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4002,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1081 21),(R u101 Z1941 101),(R u121 Z2944 121)⟩,⟨⟨(R Z507 u76 76),Z4077,(R Z507 u76 76),(R Z507 u76 76)⟩,(R u121 Z1268 121),Z2215,Z3427⟩,⟨(R Z719 u110 110),Z1536,(R (R Z2461 u44 44) u64 64),Z3670⟩,⟨Z920,(R u100 Z1754 100),(R u101 (R u85 Z2746 85) 101),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3950,(R u1 Z37 1),(R u1 Z37 1)⟩,Z967,Z1817,(R u63 Z2815 63)⟩,⟨⟨Z343,Z4027,Z343,Z343⟩,(R u21 Z1144 21),Z2025,(R Z3155 u127 127)⟩,⟨⟨Z556,Z4115,Z556,Z556⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2330,Z3508⟩,⟨Z781,(R u63 Z1562 63),Z2594,Z3764⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3968,(R u1 Z90 1),(R u1 Z90 1)⟩,Z999,(R u100 Z1866 100),Z2869⟩,⟨⟨(R u1 Z408 1),Z4045,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1195,Z2053,Z3305⟩,⟨⟨Z645,Z4133,Z645,Z645⟩,Z1447,Z2386,Z3572⟩,⟨Z805,(R (R Z1628 u28 28) u64 64),Z2648,Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3987,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),Z2909⟩,⟨⟨(R u12 Z473 12),Z4063,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1221,(R Z2167 u122 122),Z3333⟩,⟨⟨Z689,(R Z4151 u124 124),Z689,Z689⟩,Z1514,Z2426,Z3620⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1672 1) 37),(R u100 Z2683 100),Z3881⟩⟩,⟨⟨⟨Z247,Z4008,Z247,Z247⟩,(R u85 Z1104 85),(R u37 Z1961 37),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u12 Z515 12),Z4084,(R u12 Z515 12),(R u12 Z515 12)⟩,(R u121 Z1280 121),Z2220,Z3436⟩,⟨(R Z723 u110 110),Z1540,(R Z2483 u110 110),Z3708⟩,⟨Z925,Z1763,Z2768,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3914,(R u65 Z19 65),(R u65 Z19 65)⟩,Z930,(R Z1788 u36 36),Z2793⟩,⟨⟨Z288,Z4013,Z288,Z288⟩,(R u85 Z1109 85),(R u101 Z1987 101),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u12 Z520 12),Z4089,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1320,(R u100 Z2254 100),Z3454⟩,⟨Z757,Z1545,(R u121 Z2516 121),Z3721⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3956,(R u65 Z62 65),(R u65 Z62 65)⟩,Z972,(R u100 Z1852 100),Z2839⟩,⟨⟨Z371,Z4032,Z371,Z371⟩,(R u85 Z1166 85),(R u100 Z2042 100),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R u12 Z567 12),Z4120,(R u12 Z567 12),(R u12 Z567 12)⟩,(R u92 Z1375 92),Z2342,Z3517⟩,⟨Z787,(R u63 Z1572 63),(R (R Z2616 u49 49) u59 59),Z3793⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3974,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1015 u28 28),(R u37 Z1873 37),(R Z2884 u64 64)⟩,⟨⟨(R u65 Z443 65),Z4051,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1201,(R u121 Z2093 121),(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z657,(R Z4138 u124 124),Z657,Z657⟩,(R u85 Z1482 85),Z2391,Z3579⟩,⟨Z813,(R u92 Z1639 92),Z2656,Z3860⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3995,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1068 85),(R u37 Z1909 37),(R u121 Z2937 121)⟩,⟨⟨Z492,Z4070,Z492,Z492⟩,Z1226,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3351⟩,⟨⟨Z698,(R Z4157 u124 124),Z698,Z698⟩,Z1524,(R Z2434 u127 127),Z3649⟩,⟨Z894,Z1712,(R Z2695 u124 124),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3942,(R u65 Z25 65),(R u65 Z25 65)⟩,Z943,(R u100 Z1799 100),Z2799⟩,⟨⟨(R Z298 u69 69),Z4019,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1128,(R u101 Z1997 101),(R u121 Z3040 121)⟩,⟨⟨Z531,Z4095,Z531,Z531⟩,Z1331,(R u37 Z2278 37),Z3467⟩,⟨Z772,Z1554,Z2580,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3961,(R u65 Z67 65),(R u65 Z67 65)⟩,Z982,(R u100 Z1858 100),(R Z2854 u127 127)⟩,⟨⟨Z400,Z4037,Z400,Z400⟩,(R u85 Z1171 85),Z2046,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R (R (R u12 Z588 12) u28 28) u44 44),Z4125,(R (R (R u12 Z588 12) u28 28) u44 44),(R (R (R u12 Z588 12) u28 28) u44 44)⟩,(R u92 Z1422 92),Z2347,Z3525⟩,⟨Z791,Z1584,Z2641,Z3821⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3979,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u92 Z1026 92),(R u101 Z1891 101),Z2896⟩,⟨⟨Z459,Z4056,Z459,Z459⟩,Z1213,(R u121 Z2106 121),Z3319⟩,⟨⟨(R Z668 u69 69),Z4143,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1500,(R u63 Z2401 63),Z3613⟩,⟨Z823,Z1646,Z2665,Z3864⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3999,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1076,(R u101 Z1934 101),(R u121 Z2941 121)⟩,⟨⟨Z504,Z4074,Z504,Z504⟩,Z1233,(R (R Z2196 u41 41) u59 59),Z3395⟩,⟨⟨Z705,Z4163,Z705,Z705⟩,Z1530,(R Z2457 u44 44),Z3665⟩,⟨Z899,(R u100 Z1751 100),(R u101 (R u85 Z2736 85) 101),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3946,(R u65 Z32 65),(R u65 Z32 65)⟩,Z954,Z1809,(R u63 Z2811 63)⟩,⟨⟨Z334,Z4024,Z334,Z334⟩,(R u21 Z1133 21),Z2011,(R u121 Z3137 121)⟩,⟨⟨Z551,Z4099,Z551,Z551⟩,(R (R Z1362 u25 25) u28 28),(R u101 Z2320 101),Z3501⟩,⟨Z776,Z1559,(R Z2591 u122 122),Z3761⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3965,(R u65 Z71 65),(R u65 Z71 65)⟩,Z989,(R u100 Z1863 100),Z2862⟩,⟨⟨Z404,Z4042,Z404,Z404⟩,Z1189,(R u100 Z2050 100),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z619,Z4129,Z619,Z619⟩,(R (R u92 (R Z1444 u76 76) 92) u124 124),Z2382,Z3563⟩,⟨(R u12 Z795 12),Z1596,Z2645,Z3826⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3984,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1038,(R u101 Z1896 101),Z2906⟩,⟨⟨(R u12 Z470 12),Z4060,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1217,(R (R Z2139 u41 41) u44 44),Z3325⟩,⟨⟨Z678,Z4148,Z678,Z678⟩,Z1506,Z2415,Z3617⟩,⟨Z830,Z1656,Z2677,Z3875⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4003,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1083 21),(R Z1957 u110 110),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z509 u76 76),Z4081,(R Z509 u76 76),(R Z509 u76 76)⟩,(R u121 Z1271 121),Z2217,Z3432⟩,⟨(R Z720 u110 110),Z1537,Z2478,Z3689⟩,⟨Z922,Z1755,Z2753,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3951,(R u1 Z38 1),(R u1 Z38 1)⟩,Z968,(R u100 Z1845 100),(R u63 Z2823 63)⟩,⟨⟨Z344,Z4028,Z344,Z344⟩,(R u85 Z1156 85),Z2026,Z3158⟩,⟨⟨Z557,Z4116,Z557,Z557⟩,(R (R Z1366 u28 28) u59 59),Z2332,Z3510⟩,⟨(R u12 Z782 12),(R u63 Z1563 63),Z2600,Z3784⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3970,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1010 u28 28),(R u100 Z1867 100),Z2878⟩,⟨⟨(R u1 Z417 1),Z4046,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1196,(R u100 Z2054 100),Z3306⟩,⟨⟨Z647,Z4134,Z647,Z647⟩,(R u21 Z1449 21),Z2387,Z3574⟩,⟨Z806,(R (R Z1629 u28 28) u64 64),Z2649,Z3831⟩⟩,⟨⟨⟨Z139,Z3988,Z139,Z139⟩,(R u85 Z1060 85),Z1905,Z2910⟩,⟨⟨(R u12 Z474 12),Z4065,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1222,(R (R Z2168 u110 110) u122 122),Z3335⟩,⟨⟨Z690,Z4152,Z690,Z690⟩,Z1515,(R Z2429 u127 127),Z3635⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1692 65) 101),(R u100 Z2685 100),Z3883⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4009,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1105 85),(R u37 Z1969 37),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u12 Z516 12),Z4085,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1282,Z2221,Z3437⟩,⟨Z724,Z1541,(R Z2484 u110 110),Z3710⟩,⟨Z926,Z1765,Z2778,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3915 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,Z932,(R u100 Z1796 100),Z2794⟩,⟨⟨Z291,Z4014,Z291,Z291⟩,(R u85 Z1110 85),(R u101 Z1988 101),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u12 Z521 12),Z4090,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u92 Z1325 92),(R u100 Z2260 100),Z3458⟩,⟨Z764,Z1546,Z2537,Z3722⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3957,(R u65 Z63 65),(R u65 Z63 65)⟩,Z979,(R u100 Z1853 100),Z2842⟩,⟨⟨Z372,Z4034,Z372,Z372⟩,(R u85 Z1167 85),(R u100 Z2043 100),(R Z3206 u122 122)⟩,⟨⟨(R u12 Z570 12),(R Z4121 u124 124),(R u12 Z570 12),(R u12 Z570 12)⟩,(R u92 Z1377 92),Z2343,Z3521⟩,⟨(R u12 Z788 12),Z1574,(R (R Z2618 u49 49) u59 59),Z3795⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3976,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u92 Z1017 92),(R u37 (R Z1888 u5 5) 37),(R Z2885 u64 64)⟩,⟨⟨(R u65 Z447 65),Z4052,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1202,(R u121 Z2096 121),(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z660,Z4139,Z660,Z660⟩,(R u85 Z1490 85),(R u63 Z2392 63),Z3602⟩,⟨Z817,(R u92 Z1643 92),Z2658,Z3861⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3996,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1069 85),(R u37 Z1913 37),(R u121 Z2938 121)⟩,⟨⟨Z495,Z4071,Z495,Z495⟩,Z1227,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3380⟩,⟨⟨Z700,Z4158,Z700,Z700⟩,Z1525,Z2435,Z3651⟩,⟨Z896,(R Z1735 u36 36),Z2700,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3943,(R u65 Z26 65),(R u65 Z26 65)⟩,Z944,(R u100 Z1800 100),Z2802⟩,⟨⟨(R Z326 u5 5),Z4020,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1129,(R u101 Z1998 101),(R u121 Z3041 121)⟩,⟨⟨Z532,Z4096,Z532,Z532⟩,(R Z1339 u122 122),(R u37 Z2285 37),Z3488⟩,⟨Z773,Z1556,Z2586,Z3758⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3962,(R u65 Z68 65),(R u65 Z68 65)⟩,Z983,(R u100 Z1859 100),(R Z2856 u127 127)⟩,⟨⟨Z401,Z4039,Z401,Z401⟩,Z1180,Z2047,(R u63 Z3231 63)⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4126,(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,(R u92 Z1425 92),Z2348,Z3545⟩,⟨Z792,Z1585,Z2642,Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3981,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u92 Z1030 92),(R u101 Z1892 101),Z2899⟩,⟨⟨(R u12 Z460 12),Z4057,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1214,(R u121 Z2109 121),Z3321⟩,⟨⟨(R Z669 u69 69),Z4144,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1501,Z2409,Z3614⟩,⟨(R Z824 u76 76),(R u92 Z1649 92),(R Z2671 u36 36),Z3866⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4000,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1078 21),(R u101 Z1937 101),(R u121 Z2942 121)⟩,⟨⟨Z505,Z4075,Z505,Z505⟩,Z1234,Z2207,Z3399⟩,⟨⟨Z709,(R Z4165 u124 124),Z709,Z709⟩,Z1532,(R (R Z2458 u44 44) u64 64),Z3666⟩,⟨Z906,(R u100 Z1752 100),(R u101 (R u85 Z2742 85) 101),Z3901⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3947,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z959,Z1810,Z2813⟩,⟨⟨Z335,Z4025,Z335,Z335⟩,(R u21 Z1142 21),Z2019,(R u121 Z3138 121)⟩,⟨⟨Z554,Z4100,Z554,Z554⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u101 Z2322 101),Z3505⟩,⟨Z777,(R u63 Z1560 63),(R Z2592 u122 122),Z3762⟩⟩,⟨⟨⟨Z87,Z3966,Z87,Z87⟩,Z995,(R u100 Z1864 100),Z2865⟩,⟨⟨Z405,Z4043,Z405,Z405⟩,Z1191,Z2051,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R Z643 u5 5),(R Z4130 u124 124),(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R u92 (R Z1445 u76 76) 92) u124 124),Z2383,Z3564⟩,⟨(R u12 Z796 12),Z1606,Z2646,Z3828⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3985,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1044 21),(R u101 Z1898 101),Z2907⟩,⟨⟨(R u12 Z471 12),Z4061,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1218,(R (R Z2164 u110 110) u122 122),Z3327⟩,⟨⟨Z681,Z4149,Z681,Z681⟩,Z1511,Z2417,Z3618⟩,⟨(R u21 (R u1 Z836 1) 21),Z1659,(R u100 Z2679 100),Z3878⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4004,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1085 21),(R u37 Z1959 37),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z512,Z4082,Z512,Z512⟩,(R u121 Z1274 121),Z2218,Z3433⟩,⟨(R Z721 u110 110),Z1538,Z2481,Z3690⟩,⟨Z923,Z1757,Z2765,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3952,(R u1 Z39 1),(R u1 Z39 1)⟩,Z969,(R u100 Z1846 100),(R u63 Z2824 63)⟩,⟨⟨Z346,Z4029,Z346,Z346⟩,(R u85 Z1157 85),Z2031,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z558,Z4117,Z558,Z558⟩,(R u92 Z1369 92),Z2333,Z3512⟩,⟨(R u12 Z783 12),(R u63 Z1566 63),Z2601,Z3787⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3971,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1011 u28 28),(R u100 Z1868 100),(R Z2880 u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z4047 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1197,(R u100 Z2055 100),Z3310⟩,⟨⟨Z648,Z4135,Z648,Z648⟩,(R u21 Z1455 21),(R u63 Z2388 63),Z3575⟩,⟨Z807,(R (R Z1631 u28 28) u64 64),Z2651,Z3832⟩⟩,⟨⟨⟨Z141,Z3990,Z141,Z141⟩,(R u85 Z1062 85),(R u37 Z1906 37),Z2911⟩,⟨⟨(R u12 Z475 12),Z4066,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1223,(R (R Z2169 u110 110) u122 122),Z3337⟩,⟨⟨Z691,Z4154,Z691,Z691⟩,Z1516,(R Z2431 u127 127),Z3642⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1698 65) 101),Z2686,Z3884⟩⟩,⟨⟨⟨Z284,Z4010,Z284,Z284⟩,(R u85 Z1106 85),(R u37 Z1970 37),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u12 Z517 12),Z4086,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1288,Z2222,Z3439⟩,⟨Z747,Z1542,(R Z2485 u110 110),Z3715⟩,⟨Z927,Z1782,Z2790,Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3916,(R u65 Z22 65),(R u65 Z22 65)⟩,Z936,(R u100 Z1797 100),Z2796⟩,⟨⟨(R Z295 u69 69),Z4017,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1111 85),(R u101 Z1995 101),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R u12 Z522 12),Z4092,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u92 Z1326 92),(R (R Z2272 u76 76) u124 124),Z3460⟩,⟨Z765,Z1547,Z2541,Z3724⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3958 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,Z980,(R u100 Z1855 100),Z2851⟩,⟨⟨Z378,Z4035,Z378,Z378⟩,(R u85 Z1168 85),(R u100 Z2044 100),(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z4122,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,Z1393,Z2344,Z3522⟩,⟨(R u12 Z789 12),Z1580,(R Z2619 u59 59),Z3816⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3977,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1018,(R u101 Z1889 101),Z2887⟩,⟨⟨(R u65 Z450 65),Z4054,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1203,(R u121 Z2100 121),Z3317⟩,⟨⟨(R Z665 u69 69),Z4141,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1493 85),(R u63 Z2394 63),Z3604⟩,⟨Z818,(R u92 Z1644 92),Z2660,Z3862⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3997,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1073 85),(R u37 Z1914 37),(R u121 Z2939 121)⟩,⟨⟨Z502,Z4072,Z502,Z502⟩,Z1228,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3384⟩,⟨⟨Z702,Z4159,Z702,Z702⟩,Z1527,Z2437,Z3661⟩,⟨Z897,(R u100 Z1749 100),(R u37 (R u21 Z2710 21) 37),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3944,(R u65 Z27 65),(R u65 Z27 65)⟩,Z945,(R u100 Z1801 100),Z2803⟩,⟨⟨Z331,Z4021,Z331,Z331⟩,(R u21 Z1130 21),(R u101 Z2000 101),(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z538,(R Z4097 u124 124),Z538,Z538⟩,Z1341,(R u101 Z2316 101),Z3495⟩,⟨Z774,(R u63 Z1557 63),(R Z2588 u122 122),Z3759⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3963,(R u65 Z69 65),(R u65 Z69 65)⟩,Z985,(R u100 Z1861 100),(R Z2858 u127 127)⟩,⟨⟨Z402,Z4040,Z402,Z402⟩,Z1182,(R u100 Z2048 100),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z4127,(R (R (R u12 Z590 12) u28 28) u44 44),(R (R (R u12 Z590 12) u28 28) u44 44)⟩,(R u92 Z1431 92),Z2353,Z3547⟩,⟨Z793,Z1587,Z2643,Z3824⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3982,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u92 Z1033 92),(R u101 Z1894 101),Z2900⟩,⟨⟨(R u12 Z462 12),Z4058,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1215,Z2112,Z3322⟩,⟨⟨(R Z670 u69 69),(R Z4145 u124 124),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1503,Z2412,Z3615⟩,⟨(R Z826 u76 76),(R u92 Z1650 92),Z2674,Z3868⟩⟩,⟨⟨⟨Z179,Z4001,Z179,Z179⟩,(R u21 Z1080 21),(R u101 Z1938 101),(R u121 Z2943 121)⟩,⟨⟨(R Z506 u76 76),(R Z4076 u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,(R u121 Z1265 121),Z2214,Z3417⟩,⟨Z714,Z1533,(R (R Z2460 u44 44) u64 64),Z3668⟩,⟨Z908,(R u100 Z1753 100),(R u101 (R u85 Z2745 85) 101),Z3902⟩⟩⟩,⟨⟨⟨⟨Z35,Z3948,Z35,Z35⟩,Z962,Z1811,(R u63 Z2814 63)⟩,⟨⟨Z336,Z4026,Z336,Z336⟩,(R u21 Z1143 21),Z2020,(R u121 Z3150 121)⟩,⟨⟨Z555,Z4114,Z555,Z555⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z2325 u110 110),Z3506⟩,⟨(R u12 Z778 12),Z1561,(R Z2593 u122 122),Z3763⟩⟩,⟨⟨⟨Z88,Z3967,Z88,Z88⟩,Z996,(R u100 Z1865 100),Z2866⟩,⟨⟨Z406,Z4044,Z406,Z406⟩,Z1193,Z2052,Z3304⟩,⟨⟨(R Z644 u5 5),Z4131,(R Z644 u5 5),(R Z644 u5 5)⟩,(R (R u92 (R Z1446 u76 76) 92) u124 124),(R u63 Z2385 63),Z3570⟩,⟨Z797,Z1608,Z2647,Z3829⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3986,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1046 21),(R u101 Z1901 101),Z2908⟩,⟨⟨(R u12 Z472 12),(R Z4062 u124 124),(R u12 Z472 12),(R u12 Z472 12)⟩,Z1220,(R (R Z2166 u110 110) u122 122),Z3328⟩,⟨⟨Z688,Z4150,Z688,Z688⟩,Z1512,Z2421,Z3619⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1666 1) 37),Z2680,Z3880⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4006,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1103 85),(R u37 Z1960 37),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u12 Z513 12),Z4083,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u121 Z1277 121),Z2219,Z3434⟩,⟨(R Z722 u110 110),Z1539,(R Z2482 u110 110),Z3707⟩,⟨Z924,Z1758,Z2766,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3953,(R u1 Z40 1),(R u1 Z40 1)⟩,Z970,(R u100 Z1847 100),Z2829⟩,⟨⟨(R Z348 u69 69),Z4030,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1158 85),(R Z2033 u36 36),Z3186⟩,⟨⟨(R Z559 u76 76),Z4118,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u92 Z1372 92),Z2340,Z3514⟩,⟨(R u12 Z784 12),(R u63 Z1569 63),Z2613,Z3789⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3972,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1013 u28 28),(R u100 Z1869 100),(R Z2881 u64 64)⟩,⟨⟨(R u65 Z437 65),Z4048,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1199,(R u100 Z2056 100),(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z651,Z4136,Z651,Z651⟩,(R u85 Z1475 85),Z2389,Z3577⟩,⟨Z811,(R (R Z1632 u28 28) u64 64),Z2652,Z3854⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3991,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1064 85),(R u37 Z1907 37),(R u121 Z2935 121)⟩,⟨⟨Z484,Z4068,Z484,Z484⟩,Z1224,Z2170,Z3339⟩,⟨⟨Z692,Z4155,Z692,Z692⟩,Z1517,(R Z2432 u127 127),Z3644⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1703 65) 101),(R u100 Z2689 100),Z3885⟩⟩,⟨⟨⟨Z286,(R Z4011 u124 124),Z286,Z286⟩,(R u85 Z1107 85),(R u37 Z1972 37),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u12 Z518 12),Z4087,(R u12 Z518 12),(R u12 Z518 12)⟩,(R (R Z1309 u25 25) u28 28),Z2250,Z3445⟩,⟨Z751,Z1543,Z2486,Z3716⟩,⟨Z928,Z1785,Z2791,Z3911⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
