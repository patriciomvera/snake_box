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
private def s2695528 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15771959336) (lf 155655) (lf 155655)) (lf 127005338443943) (lf 14027432133) (lf 696373)) (node (node (lf 113811198828687) (lf 123159664394326) (lf 113811198828687) (lf 113811198828687)) (lf 35737416622121) (lf 9076798002144061571270) (lf 3522841)) (node (lf 118208171532423) (lf 12819325083) (lf 141302345490641) (lf 3211615)) (node (lf 8191210140627843104918) (lf 1597507) (lf 1958123) (lf 123155772080156))) (node (node (node (lf 10000343173) (lf 105565330604086) (lf 10000343173) (lf 10000343173)) (lf 10920940888539839889416) (lf 14966972615) (lf 2072701)) (node (node (lf 10403094675) (lf 131956697071716) (lf 10403094675) (lf 10403094675)) (lf 132503030833321) (lf 1794139) (lf 3457321)) (node (lf 153933775536136) (lf 33538661785629) (lf 130307497435301) (lf 3285391)) (node (lf 6509830161) (lf 117111747289221) (lf 8855504637150434525356) (lf 117658348077086))) (node (node (node (lf 11208302727) (lf 123158187999296) (lf 11208302727) (lf 11208302727)) (lf 1417379) (lf 123709085573265) (lf 17249050849)) (node (lf 5704425477) (lf 12148170917) (lf 68725987057693) (lf 3473719)) (node (lf 981886983952621714) (lf 7084401006900703232156) (lf 9076870068535266394310) (lf 3473791)) (node (lf 303139) (lf 118211393151111) (lf 1974385) (lf 548899))) (node (node (node (lf 11342520455) (lf 15436636262) (lf 11342520455) (lf 11342520455)) (lf 15906218149) (lf 14430134419) (lf 3350935)) (node (lf 3691175955) (lf 12819292327) (lf 123710025195735) (lf 3162443)) (node (lf 846764701413228692) (lf 105015911309471) (lf 16175145191) (lf 125353990062096)) (node (lf 125905424130181) (lf 1044953874766004360) (lf 2056439) (lf 1925283)))) (node (node (node (node (lf 1204357) (lf 105565196386356) (lf 1204357) (lf 1204357)) (lf 127005338427527) (lf 15906480269) (lf 16577781975)) (node (node (lf 114908697043081) (lf 15772336214) (lf 114908697043081) (lf 114908697043081)) (lf 35737416605737) (lf 9076798002144061472918) (lf 3391773)) (node (lf 963857191810515078) (lf 9224227824150620029082) (lf 1153045214564909264) (lf 3440993)) (node (lf 2214846493) (lf 1630403) (lf 68727060930661) (lf 15771861020))) (node (node (node (lf 13221601413) (lf 117659958689846) (lf 13221601413) (lf 13221601413)) (lf 11879653543) (lf 16040714383) (lf 140754468946156)) (node (node (lf 14161207443) (lf 131956831289446) (lf 14161207443) (lf 14161207443)) (lf 106114751733905) (lf 14967070875) (lf 3244331)) (node (lf 50029859676187) (lf 103916399665309) (lf 1062975421309026468) (lf 3482023)) (node (lf 106113677910173) (lf 1630279) (lf 7584211047) (lf 10604077086))) (node (node (node (lf 11208417415) (lf 15772155968) (lf 11208417415) (lf 11208417415)) (lf 1925295) (lf 132506252353741) (lf 141304224555201)) (node (lf 117108525670547) (lf 12148056213) (lf 6510338139) (lf 3350935)) (node (lf 51131384602653) (lf 35738356244511) (lf 9076870068535266164902) (lf 86871082516496)) (node (lf 1466531) (lf 14027382981) (lf 13577312605488510992432) (lf 14227767331))) (node (node (node (lf 756683911430455428) (lf 16107044931) (lf 756683911430455428) (lf 756683911430455428)) (lf 3154436111) (lf 117112149942421) (lf 3514795)) (node (lf 5838725143) (lf 1581239) (lf 123710025097375) (lf 3342667)) (node (lf 1302559) (lf 11806208975238779502624) (lf 16175145189) (lf 131951059927056)) (node (lf 8412490009117514285188) (lf 1695949) (lf 2056419) (lf 16912769148)))) (node (node (node (node (lf 1335431) (lf 117659824472116) (lf 1335431) (lf 1335431)) (lf 8486285992611741450374) (lf 6375989319) (lf 2023641)) (node (node (lf 7674566190327676371080) (lf 126458870415456) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446953) (lf 14564384981) (lf 3490079)) (node (lf 2214780949) (lf 68723839311931) (lf 1153045214162190496) (lf 3539297)) (node (lf 4362346527) (lf 11953868503918561476612) (lf 139104396091621) (lf 10940039198))) (node (node (node (lf 7231862348606289805445) (lf 12214689846) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15637749925) (lf 62128917192781) (lf 140754468831420)) (node (node (lf 1220629) (lf 16912449643) (lf 1220629) (lf 1220629)) (lf 12148170899) (lf 53332555817045) (lf 3375413)) (node (lf 102815008792731) (lf 139101174472885) (lf 1612349146718330950) (lf 3187075)) (node (lf 123708011454623) (lf 12027736546106338197510) (lf 7449927727) (lf 11274616867))) (node (node (node (lf 1122313) (lf 14228676692) (lf 1122313) (lf 1122313)) (lf 3288703013) (lf 15101206673) (lf 1157563658807279808)) (node (lf 117110136348821) (lf 1396149973036613654) (lf 53332690001951) (lf 3473729)) (node (lf 103914654638235) (lf 4362592311) (lf 57731273498665) (lf 98965710602256)) (node (lf 55528357437477) (lf 15638077639) (lf 141303419363565) (lf 15033172003))) (node (node (node (lf 112710479126669) (lf 117661971955796) (lf 112710479126669) (lf 112710479126669)) (lf 16040468655) (lf 117112082825364) (lf 3227913)) (node (lf 47832446984211) (lf 1581225) (lf 1008928926708908190) (lf 3539285)) (node (lf 122606352326807) (lf 1441187619047604256) (lf 15638241449) (lf 92369446043676)) (node (lf 30239724216359) (lf 1794255) (lf 1859763) (lf 11274838056)))) (node (node (node (node (lf 873787397950718084) (lf 12080472116) (lf 873787397950718084) (lf 873787397950718084)) (lf 57727112224777) (lf 14027448519) (lf 140753999036632)) (node (node (lf 7674638256168252833928) (lf 138553498501216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849705) (lf 15101272277) (lf 3309863)) (node (lf 1261025489326342152) (lf 68723839311925) (lf 13134568226422339960868) (lf 3457383)) (node (lf 4362346525) (lf 15369674949) (lf 139104396091565) (lf 105563719991326))) (node (node (node (lf 2617434119) (lf 12885450816) (lf 2617434119) (lf 2617434119)) (lf 8560081976655523119240) (lf 15101206735) (lf 25636356158)) (node (lf 1946329093) (lf 6863008549520194945170) (lf 68725987057749) (lf 3522869)) (node (lf 120409073901723) (lf 103915996946589) (lf 1612349146650951718) (lf 3506557)) (node (lf 123708011454609) (lf 15503909063) (lf 131407143362735) (lf 12214255651))) (node (node (node (lf 2751537157) (lf 15033983072) (lf 2751537157) (lf 2751537157)) (lf 11879686309) (lf 14430150867) (lf 3252619)) (node (lf 954862087519248530) (lf 1396149973036613654) (lf 6376087639) (lf 3178821)) (node (lf 103914654638229) (lf 4228309039) (lf 15638257893) (lf 13087408144)) (node (lf 88255274378863047984037892) (lf 1044953874766020804) (lf 9445818464107210014896) (lf 15435874339))) (node (node (node (lf 87420906365063) (lf 14227955796) (lf 87420906365063) (lf 87420906365063)) (lf 16040583343) (lf 188022797295638) (lf 3408153)) (node (lf 100615985488019) (lf 12819341499) (lf 1585320401457348640) (lf 3473751)) (node (lf 105014032031887) (lf 12953559201) (lf 1908905) (lf 10469531676)) (node (lf 56628540203047) (lf 1679437) (lf 1024085) (lf 123156577386536))))) (node (node (node (node (node (lf 548883) (lf 131952670539816) (lf 548883) (lf 548883)) (lf 127005875314855) (lf 15906513101) (lf 2023655)) (node (node (lf 927828394321764486) (lf 125358687682646) (lf 927828394321764486) (lf 927828394321764486)) (lf 62125695688745) (lf 8191327264458147414166) (lf 3244315)) (node (lf 118209782210711) (lf 16845889723) (lf 123710025113761) (lf 3318163)) (node (lf 8191210140627843104910) (lf 565315) (lf 1925347) (lf 125354795368476))) (node (node (node (lf 11074084997) (lf 12214362166) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331929608) (lf 16040714439) (lf 1711436585126035516)) (node (node (lf 12013707411) (lf 138553766936676) (lf 12013707411) (lf 12013707411)) (lf 106114751766673) (lf 6241869851) (lf 3506473)) (node (lf 1269787) (lf 95509714816837451367415836) (lf 1062977070778040516) (lf 3375473)) (node (lf 6510092321) (lf 125907840311429) (lf 9298240007368015970476) (lf 123155906297886))) (node (node (node (lf 13355786375) (lf 125357211287616) (lf 13355786375) (lf 13355786375)) (lf 1925293) (lf 15101206733) (lf 17249050817)) (node (lf 5704687637) (lf 12148170901) (lf 105181121517887267174711324) (lf 3506487)) (node (lf 1286173) (lf 9298023808194401632412) (lf 9076870068535266394278) (lf 3506559)) (node (lf 319523) (lf 127007486173319) (lf 62129856716849) (lf 1597475))) (node (node (node (lf 9731907717) (lf 876611) (lf 9731907717) (lf 9731907717)) (lf 15906349229) (lf 14698569875) (lf 3416479)) (node (lf 5838659603) (lf 12282290327) (lf 123710025195679) (lf 3244363)) (node (lf 846764701413228684) (lf 105015642808479) (lf 1908967) (lf 126453501706256)) (node (lf 125906229502117) (lf 647235) (lf 2023651) (lf 16107044899)))) (node (node (node (node (lf 1335429) (lf 12080144436) (lf 1335429) (lf 1335429)) (lf 127005875298439) (lf 1062963875027648652) (lf 16577781943)) (node (node (lf 114910844559501) (lf 131955757547606) (lf 114910844559501) (lf 114910844559501)) (lf 62125695672361) (lf 9076798001593970114710) (lf 3440925)) (node (lf 963870386419851410) (lf 1548349) (lf 1013431976446263456) (lf 3473761)) (node (lf 18144022470673) (lf 1728707) (lf 62129722662989) (lf 131951865233436))) (node (node (node (lf 11074183301) (lf 123157516910646) (lf 11074183301) (lf 11074183301)) (lf 11342766217) (lf 8781650092566125265038) (lf 1153060609606910140)) (node (node (lf 12013756563) (lf 138553901154406) (lf 12013756563) (lf 12013756563)) (lf 132504104607889) (lf 14698569883) (lf 3260715)) (node (lf 10404369013426366930962) (lf 139100906021045) (lf 1062977070777794724) (lf 3539313)) (node (lf 123705863954589) (lf 56630687948871) (lf 7584211023) (lf 15771877406))) (node (node (node (lf 13355901063) (lf 131954281152576) (lf 13355901063) (lf 13355901063)) (lf 1925307) (lf 123709085556881) (lf 17248952545)) (node (lf 117110136283283) (lf 846776247694688404) (lf 53332690034719) (lf 3375425)) (node (lf 85837127537679366701088780) (lf 4362592315) (lf 9076870067985174806694) (lf 9663963152)) (node (lf 1859747) (lf 15637995717) (lf 13577312605488510795824) (lf 14228414548))) (node (node (node (lf 1155085) (lf 16107724912) (lf 1155085) (lf 1155085)) (lf 11879702695) (lf 118761551708356) (lf 3547567)) (node (lf 3691175943) (lf 1499305) (lf 122610245099679) (lf 3178833)) (node (lf 86441664369572614550798358) (lf 1441187619047702576) (lf 132506789388457) (lf 138548129792016)) (node (lf 8412526037914533249156) (lf 1679555) (lf 2056403) (lf 98967321215016)))) (node (node (node (node (lf 1597575) (lf 123157382692916) (lf 1597575) (lf 1597575)) (lf 8486322021408760414342) (lf 7449731143) (lf 2105577)) (node (node (lf 7674638247921714299016) (lf 15033262176) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62125695639569) (lf 15101272279) (lf 3522847)) (node (lf 1543675913) (lf 33539064504349) (lf 15504023779) (lf 3391845)) (node (lf 6509830175) (lf 14295867589) (lf 132507057823949) (lf 92369580261406))) (node (node (node (lf 1105927) (lf 15772074038) (lf 1105927) (lf 1105927)) (lf 11879653513) (lf 53331750395921) (lf 7449862207)) (node (node (lf 1946329107) (lf 16913358972) (lf 1946329107) (lf 1946329107)) (lf 12550856883) (lf 68725987057755) (lf 3391797)) (node (lf 120407194837147) (lf 106115557073053) (lf 1612349146718330918) (lf 3219847)) (node (lf 106113677893777) (lf 14430101703) (lf 132507192058063) (lf 11275624488))) (node (node (node (lf 1140924423) (lf 14362001475) (lf 1140924423) (lf 1140924423)) (lf 7315267629) (lf 16174948497) (lf 3162371)) (node (lf 117110136283269) (lf 170428463505446) (lf 6510338127) (lf 3506497)) (node (lf 86322065875085) (lf 4362592303) (lf 62129454243881) (lf 100065222246416)) (node (lf 29139809902597) (lf 14564335813) (lf 141303419363537) (lf 15033720928))) (node (node (node (lf 112710479093893) (lf 123159530176596) (lf 112710479093893) (lf 112710479093893)) (lf 12819226791) (lf 118761551593620) (lf 3227925)) (node (lf 47832447049751) (lf 105565331554472) (lf 1004422578034032798) (lf 3359063)) (node (lf 122608365609119) (lf 1441187618913386528) (lf 1974505) (lf 98966515908636)) (node (lf 30239321546759) (lf 1794243) (lf 1728691) (lf 13087604776)))) (node (node (node (node (lf 1089541) (lf 15772057652) (lf 1089541) (lf 1089541)) (lf 57727649128457) (lf 14966989007) (lf 16980599003)) (node (node (lf 1204243) (lf 126459138850916) (lf 1204243) (lf 1204243)) (lf 106114751783057) (lf 15101272277) (lf 3375401)) (node (lf 153933775552532) (lf 35738221912093) (lf 130307497681061) (lf 3539303)) (node (lf 6509830173) (lf 14295801989) (lf 139104127590605) (lf 10603749406))) (node (node (node (lf 4765048839) (lf 13087801408) (lf 4765048839) (lf 4765048839)) (lf 385069) (lf 16174948559) (lf 210014103650366)) (node (lf 3557007381) (lf 1482805) (lf 53332555767837) (lf 3359031)) (node (lf 837756402579759250) (lf 139100905971885) (lf 128108608413863) (lf 3359103)) (node (lf 864779649745649808) (lf 14430036103) (lf 1080995317913796814) (lf 12215148598))) (node (node (node (lf 2751602697) (lf 15301640259) (lf 2751602697) (lf 2751602697)) (lf 15906250925) (lf 14698586323) (lf 3260675)) (node (lf 954862087519248516) (lf 1396149973036613654) (lf 6376054863) (lf 3227975)) (node (lf 103914386137229) (lf 4228309023) (lf 15638257893) (lf 116557896908816)) (node (lf 88255274414894044026257412) (lf 972891882010476680) (lf 8892402629997261095088) (lf 15436374118))) (node (node (node (lf 96217938927759) (lf 15772319828) (lf 96217938927759) (lf 96217938927759)) (lf 16040452239) (lf 188022327394326) (lf 3424537)) (node (lf 118208171532435) (lf 12685107379) (lf 12986944728738600452128) (lf 3490135)) (node (lf 122606218043535) (lf 12953460897) (lf 893035) (lf 13087506460)) (node (lf 56628540137479) (lf 5436448837) (lf 1024053) (lf 125355600674856))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138549740404776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127004935774343) (lf 15906480325) (lf 2023639)) (node (node (lf 1187857) (lf 126458199326806) (lf 1187857) (lf 1187857)) (lf 35737416622097) (lf 9076798002144061571222) (lf 3293467)) (node (lf 118209782145159) (lf 12550824091) (lf 141302345490593) (lf 3375457)) (node (lf 8191210140627843072142) (lf 581699) (lf 2056427) (lf 126454307012636))) (node (node (node (lf 13221568645) (lf 13087719478) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331913224) (lf 16040845519) (lf 141304224768237)) (node (node (lf 14161191059) (lf 15435915366) (lf 14161191059) (lf 14161191059)) (lf 132504104607917) (lf 14967070931) (lf 3522857)) (node (lf 17044376608787) (lf 106115557187741) (lf 1062977070778040484) (lf 3441009)) (node (lf 53330676293649) (lf 125908377182341) (lf 9298226494919463764140) (lf 125354929586206))) (node (node (node (lf 11208351879) (lf 126456722931776) (lf 11208351879) (lf 11208351879)) (lf 1433763) (lf 16174948557) (lf 141304224686305)) (node (lf 83418980840616371454885892) (lf 12685058213) (lf 1826911) (lf 3522871)) (node (lf 33537051025429) (lf 1564735) (lf 8781695141208057757862) (lf 3539327)) (node (lf 1351843) (lf 127008023044231) (lf 62129454063665) (lf 1335363))) (node (node (node (lf 11342520453) (lf 1925187) (lf 11342520453) (lf 11342520453)) (lf 15906218125) (lf 1744981) (lf 3449251)) (node (lf 2080563207) (lf 9076653868811560468630) (lf 123710025162959) (lf 3260747)) (node (lf 846763051944411276) (lf 864796144299327662) (lf 15638257833) (lf 9664552976)) (node (lf 125906229436549) (lf 745539) (lf 2023635) (lf 16107462768)))) (node (node (node (node (lf 1597573) (lf 13087703092) (lf 1597573) (lf 1597573)) (lf 6715398561535624495238) (lf 5436465223) (lf 16577650871)) (node (node (lf 97317584773257) (lf 138552827412566) (lf 97317584773257) (lf 97317584773257)) (lf 62126769446957) (lf 123709622509781) (lf 3522845)) (node (lf 963870385950048390) (lf 35738222026805) (lf 1153045214564909216) (lf 3490145)) (node (lf 35736342749213) (lf 1859779) (lf 62129722662957) (lf 138548935098396))) (node (node (node (lf 13221666949) (lf 125356540198966) (lf 13221666949) (lf 13221666949)) (lf 11879653541) (lf 1712209) (lf 140754468946108)) (node (node (lf 14161240211) (lf 16107044971) (lf 14161240211) (lf 14161240211)) (lf 7084346957107568115856) (lf 16846119067) (lf 3309867)) (node (lf 10404369013426501148690) (lf 139100906021021) (lf 1892455) (lf 3252619)) (node (lf 106113677910161) (lf 56630687883271) (lf 7584210991) (lf 131951999451166))) (node (node (node (lf 13356032135) (lf 138551351017536) (lf 13356032135) (lf 13356032135)) (lf 1053944579064430754) (lf 132505178579089) (lf 17248952513)) (node (lf 99516339626117) (lf 1499191) (lf 53332690001999) (lf 3408193)) (node (lf 85837127663781805736280076) (lf 35738356211759) (lf 1908841) (lf 10939924496)) (node (lf 1351717) (lf 13356277897) (lf 13577312605488242360368) (lf 14362001443))) (node (node (node (lf 86321394720901) (lf 16912449603) (lf 86321394720901) (lf 86321394720901)) (lf 12819243183) (lf 118761551708308) (lf 3383707)) (node (lf 5838659591) (lf 1581237) (lf 122609976598687) (lf 3391829)) (node (lf 86441664369572614550765582) (lf 1441187619047702560) (lf 1908965) (lf 10469269532)) (node (lf 8412526040113556504708) (lf 1794253) (lf 2056371) (lf 100066832859176)))) (node (node (node (node (lf 1335443) (lf 125356405981236) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 7449862223) (lf 2105561)) (node (node (lf 7674638256168252850316) (lf 15772418144) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446929) (lf 15101272279) (lf 3178789)) (node (lf 2214780937) (lf 35738221977645) (lf 8634112179769926238370) (lf 3359079)) (node (lf 53330676293663) (lf 15369609413) (lf 132507057823917) (lf 98966650126366))) (node (node (node (lf 2617319431) (lf 131953610063926) (lf 2617319431) (lf 2617319431)) (lf 15637815465) (lf 62128917192721) (lf 25636487262)) (node (node (lf 3556941843) (lf 138554572243056) (lf 3556941843) (lf 3556941843)) (lf 12282388627) (lf 53332555816989) (lf 3473717)) (node (lf 120407060603027) (lf 139101174472877) (lf 1612345848116068390) (lf 3391869)) (node (lf 123705863938193) (lf 15503843527) (lf 132507192058031) (lf 12080021539))) (node (node (node (lf 2751537159) (lf 14362894422) (lf 2751537159) (lf 2751537159)) (lf 4094009381) (lf 132506252353681) (lf 3187075)) (node (lf 810733704834072708) (lf 170428463505430) (lf 53332689936415) (lf 3522881)) (node (lf 103914386186381) (lf 4362592287) (lf 62129454227497) (lf 105562780467216)) (node (lf 55528894308389) (lf 15638077637) (lf 141303419347153) (lf 15301640227))) (node (node (node (lf 25840603766799) (lf 125358553464916) (lf 25840603766799) (lf 25840603766799)) (lf 11745419407) (lf 1761367) (lf 3277079)) (node (lf 47832446984199) (lf 4228358203) (lf 1843297) (lf 3408215)) (node (lf 105014032031895) (lf 12953575585) (lf 16175145129) (lf 100066027552796)) (node (lf 56628540153895) (lf 1925339) (lf 1126035161941164210) (lf 116559507521576)))) (node (node (node (node (lf 1409359877) (lf 131953475846196) (lf 1409359877) (lf 1409359877)) (lf 10920688686960707141640) (lf 16040730831) (lf 16980598971)) (node (node (lf 1812127763) (lf 15301697636) (lf 1812127763) (lf 1812127763)) (lf 132504104607919) (lf 1777877) (lf 3408169)) (node (lf 153933104447496) (lf 68723839311917) (lf 130307766132933) (lf 3309933)) (node (lf 53330676293661) (lf 15369543813) (lf 139104127590573) (lf 13087522846))) (node (node (node (lf 9597689991) (lf 116561118134336) (lf 9597689991) (lf 9597689991)) (lf 10994736881380318609442) (lf 14027448465) (lf 210014103650366)) (node (lf 5704491029) (lf 33538661720085) (lf 68725987057741) (lf 3408183)) (node (lf 981886983952629915) (lf 139100905971869) (lf 127008828350631) (lf 3383707)) (node (lf 1008911880453062800) (lf 15503777927) (lf 1080995317913600174) (lf 12885426211))) (node (node (node (lf 9740061023700435124228) (lf 15302418532) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12684992677) (lf 14295916691) (lf 3293443)) (node (lf 1237015) (lf 12282388647) (lf 6376054815) (lf 3293511)) (node (lf 6936696433977169445004) (lf 106115691405471) (lf 128108608659625) (lf 117657408552976)) (node (lf 125905692598437) (lf 1044953874094915720) (lf 9445818464106941382832) (lf 1925155))) (node (node (node (lf 113810124972175) (lf 131955623329876) (lf 113810124972175) (lf 113810124972175)) (lf 8781505959783715618958) (lf 1540282755446259734) (lf 3473689)) (node (lf 118209782145171) (lf 12685107355) (lf 1585320401457250336) (lf 3539287)) (node (lf 7010483411371519295630) (lf 17248559265) (lf 909419) (lf 116558702215196)) (node (lf 88859811120685952352403462) (lf 6241787981) (lf 827477) (lf 126455112319016))))) (node (node (node (node (node (lf 1106053) (lf 100067638165556) (lf 1106053) (lf 1106053)) (lf 127005875364007) (lf 13758931085) (lf 2023607)) (node (node (lf 97316510998665) (lf 14362173526) (lf 97316510998665) (lf 97316510998665)) (lf 62126769446959) (lf 9076770979996205891734) (lf 3326235)) (node (lf 819742003734659206) (lf 16845856923) (lf 141302345375905) (lf 3408225)) (node (lf 1318945) (lf 1614019) (lf 1941613) (lf 10469859356))) (node (node (node (lf 11074117765) (lf 116560447045686) (lf 11074117765) (lf 11074117765)) (lf 11342766245) (lf 14966972559) (lf 141304224653501)) (node (node (lf 10403111059) (lf 15772467302) (lf 10403111059) (lf 10403111059)) (lf 132503030833297) (lf 16846151899) (lf 3195179)) (node (lf 32437673631771) (lf 139101174472891) (lf 1044961022799544484) (lf 3457393)) (node (lf 88521357631633) (lf 8412670172895966150788) (lf 1957999) (lf 126454441230366))) (node (node (node (lf 13355835527) (lf 12885778496) (lf 13355835527) (lf 13355835527)) (lf 1532079) (lf 14027432081) (lf 141304224686273)) (node (lf 99516339626131) (lf 12685058197) (lf 53332690034775) (lf 3277117)) (node (lf 51131384569883) (lf 35738356244535) (lf 9076843046387410583718) (lf 85771570872336)) (node (lf 1368227) (lf 8486466157489704943750) (lf 13577312605488510992464) (lf 1597603))) (node (node (node (lf 11342585993) (lf 1597547) (lf 11342585993) (lf 11342585993)) (lf 4228259887) (lf 1531274456545656852) (lf 3482023)) (node (lf 3691241495) (lf 1499317) (lf 123710025162911) (lf 3293515)) (node (lf 846764701413179532) (lf 1581121) (lf 16175145189) (lf 15771762704)) (node (lf 6641602578041397330052) (lf 12175328519692063703106) (lf 2023603) (lf 16912449571)))) (node (node (node (node (lf 1204359) (lf 116560312827956) (lf 1204359) (lf 1204359)) (lf 8486322024707362447522) (lf 7449747535) (lf 2105591)) (node (node (lf 6493974569610265067656) (lf 125359358771296) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416572945) (lf 14564384981) (lf 3359007)) (node (lf 963870386419851398) (lf 35738222026781) (lf 9445746397715736690848) (lf 3514795)) (node (lf 2214846481) (lf 1613893) (lf 110016824868412175078228012) (lf 10603487262))) (node (node (node (lf 13221798021) (lf 126456051843126) (lf 13221798021) (lf 13221798021)) (lf 11342749833) (lf 62128917192783) (lf 139105000063164)) (node (node (lf 7748434236364146507923) (lf 16108052592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8855301943827497320616) (lf 1126021967331868826) (lf 3326251)) (node (lf 87421711769747) (lf 106115557138589) (lf 61029808136231) (lf 3449251)) (node (lf 123705863954577) (lf 12027664488512300269574) (lf 7449927759) (lf 138549069316126))) (node (node (node (lf 7305658333200028598407) (lf 14227767363) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417261) (lf 16175079633) (lf 17248821441)) (node (lf 117108525670533) (lf 34638307581975) (lf 6510338135) (lf 3440961)) (node (lf 85837127663781805736230924) (lf 35738356211743) (lf 62129454243941) (lf 92368640737296)) (node (lf 29140078370853) (lf 14564335815) (lf 13577312604388730732592) (lf 14362632278))) (node (node (node (lf 95118293082253) (lf 16913031292) (lf 95118293082253) (lf 95118293082253)) (lf 11879702671) (lf 972894631594852500) (lf 3178761)) (node (lf 5838921751) (lf 1482921) (lf 1008928926708973774) (lf 3424597)) (node (lf 88521357615255) (lf 11806208975238779502624) (lf 15638241449) (lf 10940022812)) (node (lf 1368103) (lf 1695939) (lf 1859795) (lf 105564391079976)))) (node (node (node (node (lf 1597587) (lf 126455917625396) (lf 1597587) (lf 1597587)) (lf 26940786663433) (lf 7449731087) (lf 1908953)) (node (node (lf 7674638256168252850312) (lf 131956428636256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318524493969) (lf 1777879) (lf 3309861)) (node (lf 2214764553) (lf 35738221977629) (lf 1876069) (lf 3424615)) (node (lf 2214830097) (lf 13758931077) (lf 139104396091597) (lf 100066161770526))) (node (node (node (lf 4764803079) (lf 138550679928886) (lf 4764803079) (lf 4764803079)) (lf 15637749897) (lf 12396716465226540220432) (lf 25636487230)) (node (lf 5704425491) (lf 12550824083) (lf 53332555767885) (lf 3506485)) (node (lf 120407194820755) (lf 139101174472861) (lf 13208364209916567142438) (lf 3416479)) (node (lf 123708011454621) (lf 13893165191) (lf 132507191861423) (lf 12080930868))) (node (node (node (lf 1140924421) (lf 15033172035) (lf 1140924421) (lf 1140924421)) (lf 7315365933) (lf 8855446076609906966672) (lf 3227907)) (node (lf 954848892909928580) (lf 170427993604118) (lf 6510338079) (lf 3547567)) (node (lf 88521223348365) (lf 4228341815) (lf 132506789404901) (lf 9664225296)) (node (lf 55528088969221) (lf 15637979273) (lf 9445818464107210014928) (lf 15302156388))) (node (node (node (lf 43432789811215) (lf 126458065109076) (lf 43432789811215) (lf 43432789811215)) (lf 16040452263) (lf 188022797295686) (lf 3375385)) (node (lf 84023517546408279781031942) (lf 4094124059) (lf 53332690051153) (lf 3424599)) (node (lf 122606218076311) (lf 12953559217) (lf 16175145129) (lf 105563585773596)) (node (lf 30239724199943) (lf 1053962173398220994) (lf 1024101) (lf 117659019165736)))) (node (node (node (node (lf 4630585349) (lf 138550545711156) (lf 4630585349) (lf 4630585349)) (lf 10920940892388331929636) (lf 14027448463) (lf 16846119099)) (node (node (lf 10134659219) (lf 15772450916) (lf 10134659219) (lf 10134659219)) (lf 132503030849681) (lf 1843417) (lf 3424553)) (node (lf 153933775552520) (lf 68723839311901) (lf 128108474179749) (lf 3342701)) (node (lf 4362346513) (lf 125908377247941) (lf 139104127393965) (lf 116558836432926))) (node (node (node (lf 10134560903) (lf 117660629778496) (lf 10134560903) (lf 10134560903)) (lf 1433773) (lf 132506252353743) (lf 17249050865)) (node (lf 3556941829) (lf 1387141674136010772) (lf 53332555702301) (lf 3424567)) (node (lf 981886983818403986) (lf 139100905906333) (lf 131407143297191) (lf 3441023)) (node (lf 1335331) (lf 127008023109831) (lf 1076488969238724782) (lf 12886237248))) (node (node (node (lf 9731907719) (lf 15435874371) (lf 9731907719) (lf 9731907719)) (lf 11611185293) (lf 14698602707) (lf 3326211)) (node (lf 2080563219) (lf 12282388631) (lf 105784551419033653416149022) (lf 3342663)) (node (lf 720662262378037388) (lf 106115691307167) (lf 16175145191) (lf 123154966773776)) (node (lf 125906229469349) (lf 1044953874766020744) (lf 9445818463007429755056) (lf 1335403))) (node (node (node (lf 96217938911367) (lf 138552693194836) (lf 96217938911367) (lf 96217938911367)) (lf 1450033) (lf 1540282755446259734) (lf 3490073)) (node (lf 100615985488007) (lf 16845873339) (lf 1585320401323032608) (lf 3277149)) (node (lf 8191075032088930599054) (lf 9445602264933595480224) (lf 1941739) (lf 117658213859356)) (node (lf 96218610196615) (lf 5436448781) (lf 827445) (lf 11275165736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6360c6834f06d9 0x1c2245bc30b0c5d 0x22ee33d88b98e5e 0x10aa45ec35b0c71) (w 0x50427481850096 0x22fe123826d04e2 0x11f2389c7370e25 0x47c33b866d0de6)) (q (w 0x230e268847c9183 0x14d2462c73d0de5 0x199e37c86670e32 0x19dc463c73d0d75) (w 0x46c465c2d51193 0x22f2467c0c3119b 0x1cdc39a48d189ae 0x15402c80048e6b))) (q (q (w 0xd640f882d291a7 0x1aa40ec823d03e3 0x195c32a86590d2a 0x150a0ecc0050ca6) (w 0x46a34ac5e70be2 0x16a431b48d581de 0x2366462867691af 0x1cfc31c48db88f2)) (q (w 0xfda46ec6f70cca 0x6246fc4e909c6 0x11ac236802d0192 0x238e2f5846c91c3) (w 0x3cc16a48e58c52 0x23a639e873a91cf 0x1374475c8dd08f1 0x179424448ed81e6)))) (q (q (q (w 0x13941d984838906 0x34c1cd846e8913 0x230e07488c291df 0x23c6336873b0c75) (w 0x207440f85911029 0x190c320884091e7 0x2264327884c91eb 0x178431448f791ea)) (q (w 0xd741af824c91f3 0xd7e24e880e86bb 0x1a2247dc49d1079 0x23f638386898e6e) (w 0x1c1247fc7370d99 0x240e39d89018e7a 0x1cec31c490589fa 0x13f2483c6cb0cda))) (q (q (w 0x1ca437c49098e0a 0x1cfc31e490b8e32 0x1bb231ec7170cca 0xe641ee490d8e6e) (w 0x24462c88522921f 0x11dc480c9010de5 0x23c647887049227 0x1c3248ac3b90a8d)) (q (w 0x246636989178e1e 0x23fc359491b89fa 0x24761dc848691ff 0x1d0a48fc4e70909) (w 0x1c1c27f49218cd2 0x18e2376c6ed0cc6 0xe4c2354923920a 0x249e48d8372924b))))) (q (q (q (q (w 0x18e2494c3bb0905 0x1cf4365492b86a2 0x24be22783de925b 0x19b4498c6cb06e1) (w 0x24d631b89338e76 0xb4c49bc8c70d95 0x11ca49dc3711273 0xd441b8493d8726)) (q (w 0x52c47e84fe927f 0x25062c3862e91fb 0x1c544a1c73d0e45 0x18c24a3c5cd128b) (w 0x244c27e49498b22 0x25361cc88149297 0xf9c35687030dcd 0x32c00c494f847a))) (q (q (w 0x254e198862c92a3 0x1a2c33286ef08cd 0x1aba0a5c4bb0296 0x11b2332c23d0cc2) (w 0xcf4316468b88b2 0x1bbe30e824c8d5f 0xf7a4aac5a90c75 0x1aca4abc3dd0802)) (q (w 0x165c31849598e6e 0x25761dd848692b7 0x1cea4afc2b50031 0x24cc31d4961925a) (w 0x2596499863892c7 0x121a47fc8ff06e5 0x141431649678be6 0x25ae39e871492d3)))) (q (q (q (w 0x8f24b6c61b095d 0x250c39d46ad8d5a 0x16fa4a1c6370e77 0x10142eb496f8846) (w 0x118c09a84ae92e3 0x19b438a8530826b 0x25d649988d692e7 0x11e24bbc5e10c59)) (q (w 0x1c144bcc66d0de6 0x1e443ce801892f7 0x25f649b836c8f3b 0xafa4a8c0d312a1) (w 0x23fe0ea829111fe 0x11ca4bfc35106d9 0x9840f389818056 0xe642918527044e))) (q (q (w 0x71c40885ff1106 0x116c49e83f69307 0x260c4a8c95108da 0x11ca4c1c889038e) (w 0xfdc00c8393019e 0x2616470845b08ba 0x222c1a882911275 0x1441f049878c7e)) (q (w 0x24dc1684989885a 0x262e1a8893a85a3 0x1aec4c6c35105a5 0x25f4169498f8cda) (w 0x1cdc34e499186a2 0x1cbc36749938d66 0x12a427749958d3e 0x6140be8421132f)))))) (q (q (q (q (q (w 0x11fc33586fc9333 0xe64293499b8d8a 0x267e22d83f6933b 0x26424d0c61f0be9) (w 0x33c00c49a3833a 0x2386470845d08e6 0x1bcc4d2c4cf08ed 0x71c4a849a78cda)) (q (w 0x1acc15f4951893a 0x62331c663039a 0x11b4242802d013e 0x1bec23b49a988d6) (w 0x133c16986c30cd2 0x1cbc37b49ab86a2 0xdca4d6c73f0def 0xd541b849af862e))) (q (q (w 0x1bcc23b49b1832a 0x1cbc35f49b38cda 0xb4c4dac73f0d7f 0x1cb432b49b78c72) (w 0x26ee00286a91373 0x148c29382610b45 0xcee19d824c937b 0x1c944dfc72f0d3d)) (q (w 0xcae195833a9383 0xf9c00289b90dc5 0x26e609984ae8677 0x9324e1c59b0a45) (w 0x102a196c32d067e 0x93400c859f005a 0x4cc09880a107ee 0xcfe196816702c6)))) (q (q (q (w 0xfdc00c861b0269 0x69c19f807100da 0x271e4818638938b 0x6140bf830106c9) (w 0x197e330865e8603 0x1bea330c3670ca1 0x272e36189c98e1e 0x87a4e6c06307c1)) (q (w 0x26da4e7c55503aa 0x186c2fa49d186a2 0x129627784a513a7 0x18741fb859f0499) (w 0xcb4318862d0c36 0x135c1ad89b689df 0x13e448c836c93ab 0x244e48984f893af))) (q (q (w 0x27662ee825b0bad 0xdc24edc4910c31 0x27642d249dd8522 0x177443e49d98bae) (w 0x8324efc49d079e 0xb5a4f0c26b0452 0x3bc23e89e39396 0x279e24e882693cb)) (q (w 0x279a4f4c4cf13c9 0xea44f5c8fb1356 0x9fc1b949ed83de 0x279441049ef8bba) (w 0x27c618f899093cb 0x47a340c66b0d01 0x10d427e49f381ba 0x27de05e877293eb))))) (q (q (q (q (w 0x27e632c86570009 0x27720c0c1310301 0x1fda4fdc1a306a2 0x68c4d5835113ba) (w 0x27fe02d811e93fb 0x1a9234fc8b90d3d 0x19ac36246a58cd6 0x22e6100824c8d8b)) (q (w 0x8f2335c66b0d71 0x1aa411e46b99376 0x1b8e37183e68d53 0xca619c83290499) (w 0x1c2c19cc7290e4d 0x26ee27f85cf0e4f 0x19e2500c5fd1145 0x210a359c6b30e6e))) (q (q (w 0xa444e747378bfa 0x280e30087ea939f 0x2072502c0bd0f15 0x180440a4a078c02) (w 0x18044044a098bfa 0x27de06189f69417 0x201a506c0ab0571 0x263c3824a0f8c02)) (q (w 0x119a508c1a309fa 0x1b3c1b846ed8dda 0x196432b88d29427 0x19662ce85248caf) (w 0x1dda469c0e705b1 0x47a50ac1a30336 0x286616c8a179192 0x19e250dc1ef1319)))) (q (q (q (w 0x194c0024a1d921a 0x180440f46538caa 0x213250fc2e70cab 0xd6c4694a2185d2) (w 0x28964f1847a9447 0xea441b8a2781de 0xee444682e703de 0x1a8639486a09453)) (q (w 0xea44d24a2b8cfa 0x28be4f48836945b 0x28c646a88d908f5 0x248431a4a3381de) (w 0x28a432a49218df6 0x28d625d84f89453 0x1c1251bc19b09f1 0xc7c1b64a39934e))) (q (q (w 0x28f6075811e9477 0xb5a514c5f91451 0x7bc4f24a3f81de 0x190c1dc883f099e) (w 0x282a520c3a91452 0x190c5208a4385ce 0x4cc1fb4a419452 0x69c19f8163088e)) (q (w 0x1cbc33d433f865a 0x46c522c6cf0cf7 0x1b44af84a4948f 0x1dcc3a8833f138a) (w 0x10b421a83b50f2a 0x13e427e83550976 0x1b2c382829106e2 0x80c103866d0fd6))))))) (q (q (q (q (q (q (w 0x133c4d288070de6 0x204440d881d1356 0x71c27a83a90712 0x68c29e804d03de) (w 0x257e4d58774867f 0x25c4cc805113e5 0x10b421a8753034e 0x19b433b870509fa)) (q (w 0x269441a87970de6 0x13d41d484cf1356 0xd3c16c49f38346 0x1fb41aa89dc9493) (w 0x1b2c3618a49106a 0x1bcc37d866d0cd2 0x27cc0d188c301d2 0x9d4139826b0cd3))) (q (q (w 0xb9c4af82ef041a 0x1340f781c70752 0x18fc5208601067e 0x1bee30183b91452) (w 0x12ec461c4cf1225 0x29040d183a90df6 0xbbc4c387f68df7 0xcfc37d82e71052)) (q (w 0x18fc52081a30c02 0xee451481ef0c06 0x1bee3008810867f 0xea450d89a51051) (w 0x244e37986bb0772 0x1bea4c3c1c713c1 0xea448982e7134a 0x1dd2489c6f30772)))) (q (q (q (w 0x80433449dd8976 0x257c277827504e6 0x20cc2ee88c30976 0xea41c489871052) (w 0x14ec02681ef038e 0x18a2334c1a30a7e 0x1dca461c57f0b0a 0x133c37d495f8c02)) (q (w 0x13bc4af84bb09f2 0x19a410382e71186 0xed41e781c70712 0x180c514833f0c32) (w 0x1c140d183b90a76 0x2042334c9130cda 0x222c30089fd05de 0xb344c385dd1356))) (q (q (w 0x244c33686cb0cd2 0x14fc02681ef0752 0x180c19f8619079e 0x20a219fc3b90a76) (w 0x19a641f83cf85d2 0x1e5a489ca431041 0xba4507495f81d2 0x27a2489c91305da)) (q (w 0x1bee17686fb03de 0x1bec41f84cf13c9 0xee419f8913059a 0x21c219fc1ef0752) (w 0xcfc37dc3b9093a 0x27b429d86030c32 0x180c30c833f040e 0xcfc4ef49138a76))))) (q (q (q (q (w 0x180c29f853b0c32 0xa444d7877c93bf 0x127443d87f509de 0xe24365835f076a) (w 0x71c10682e70c32 0x26cc29d8603009a 0x68c19f83a9099e 0xcfc47d891313be)) (q (w 0x26be301853b0c32 0x1bca4efc5ff0f49 0x26941b9892d925a 0x21ec277877d062e) (w 0x68c1da849d06be 0x186419f83a90712 0x71c489820d05ce 0x9fc301853b009a))) (q (q (w 0x186419f88fb135e 0x27aa277c53b0c06 0x7bc1d484ef0406 0x14ec3018619067e) (w 0x180c30c833f0df6 0x127430c44ef8a76 0x209c4f486fa9227 0x186427782e91226)) (q (w 0x14ec0f786030752 0xee443844ef867e 0xea437dc8271356 0x190c41e89af83de) (w 0x252a4f0c33f09de 0x252e26783a9085a 0x1df24f4c3a91471 0xd5418b879f138a)))) (q (q (q (w 0x19b4365837106e6 0x10d43ad8a2d0de6 0x133c4a589e909fa 0xee41da8871094a) (w 0x81c16e87f50522 0xe2440789e10406 0x1340e384f50c06 0x18fc43e887b0a7a)) (q (w 0x13bc321883d0346 0xb9c37d44a5867e 0x20f40f783a9094a 0x129619f84ef0c86) (w 0xe2424884591351 0x1bee02681c70c06 0x1bec1da849d1305 0x14f429d804d0712))) (q (q (w 0x260a37dc4cf098a 0x14ec0268389076a 0x1854277494b8a7a 0x186c49283f69353) (w 0x10b41f049c58bea 0x11cc382802109fa 0x6437983930cda 0x116c22e89a507ee)) (q (w 0x1fbc40081a3138a 0x13f24f0c3a90712 0x285405881211312 0x1c1433b88e108e6) (w 0x26264cf89c491c3 0x22ba470c64311c1 0x227c424881b139e 0x23841c983991312)))))) (q (q (q (q (q (w 0x269c31f86430d36 0xee41da894b13c2 0xe2410189a905ba 0x7bc0e386030752) (w 0x190c29e853b009a 0x238627784a50df6 0x20b24a5c5c309f9 0x267e40389898bfe)) (q (w 0x260c1d489e51356 0xe241dc83b5133a 0x14f429d804d03de 0x210a37dc6430df6) (w 0x89c37d49838bfe 0x190c47084a505e6 0x13be252849d09de 0x1341c483b512a1))) (q (q (w 0x2386248868a8df7 0x254625286fb09dd 0x9244d4c2e70419 0x1340e3821512a2) (w 0x200437d495189de 0x1294277895105de 0x13be2fb87fa894b 0x1bea4a8c3a50a4d)) (q (w 0x1bcc23d46fb8492 0xbbc37d89a88de7 0x13e237dc04d038e 0x17dc43a49a9899e) (w 0xcfc17389ae938b 0xbb441e49af8df6 0x1bee19f86fb135e 0x203c25285fb10fd)))) (q (q (q (w 0x48219fc33f0df6 0x1aec16b49af817e 0x17ec41b466d8cda 0x2786517888c939f) (w 0x26124f2c12f02c1 0x1340e38389093a 0xee42fd89e0930b 0x278625281ef0752)) (q (w 0x13f24f4c1a70ea5 0x2882480c47d1202 0x27ae4f084a50bf6 0x19da4f6c3a508e5) (w 0x17fc45149a7934e 0x114c1f0839913e7 0x484028805b0ed6 0x12740d188b5134e))) (q (q (w 0x198c4ce49a78176 0x23fc1b988a30d9a 0xc5c05d89a70522 0x22341da89850f1a) (w 0xcfc29e853b0752 0x201445989eb0346 0xee425289e10406 0xd5426b86388a7b)) (q (w 0x269e26787f68cc7 0x27ae22e82b50be9 0x3244fec12f015d 0x130438289a8941f) (w 0x1bcc3b9873d0336 0x207c40d80ef130a 0xea44f088071022 0xee41da86fb094a))))) (q (q (q (q (w 0x161c31146f3867e 0x1d4440e84530bb6 0xdcc13f828f0522 0x1c3438786d30e72) (w 0x130418f84cf09f2 0x20244c281a30ee6 0x14fc408881b0fd6 0xbac1dc83b50df6)) (q (w 0xcfc29d86f305d2 0x14f440f433f8bf6 0xcfe25286fb067e 0x21d2252c60110fd) (w 0x1cf434d453b8bfe 0x177229fc6bb0a7b 0x117423645db8c7e 0x1bce1ad88ec8d77))) (q (q (w 0x190c37dc6011079 0x1ce630088268e1b 0x5824c2c60110e1 0xc142fa49a98266) (w 0x17e441349e1860e 0x28a614783729437 0xb6e16d89cb08f5 0x19424e5c5f9101d)) (q (w 0x1cec2e44a2d8b82 0xa0c51cc635145f 0xb441b84a418b5a 0x290e202852485a3) (w 0x6645194a4b8a4e 0x8c1f04a4d817a 0x291e5238372949f 0x294618f819906e5)))) (q (q (q (w 0x294e26e83550c71 0xd440738a1711a5 0x250e4a185c8942f 0x25a52ac0bd0ee9) (w 0x16a431a4a5780f6 0x49c094894e94b3 0x296e397873e8253 0x180c2ac85130a8d)) (q (w 0x297e272848094bb 0x298622f84e10901 0x3f4531c461090d 0xccc1264a658c1a) (w 0x108c2de4325864a 0x17244a285308667 0x1724397872494cf 0x16a42c485330e2e))) (q (q (w 0x29a626e88bc8e4b 0x1722535c5a90a61 0x18f42994a6d8b52 0x29c6221851094df) (w 0x1c5a539c573115d 0x18f42984a5b94b6 0x206c46f879494eb 0x1ca438c48df901a)) (q (w 0x1ca621f850e8e33 0x143253bc4e70a1d 0x14f438a4a7989c2 0x1c562b9887c8a7b) (w 0x9f203ac0750251 0x4c41844a7b80f6 0x29fe4d6847894fb 0x18aa540c13102c1)))))))) (q (q (q (q (q (q (q (w 0x16a443b4a838b22 0x16a42994a8590fa 0x137453f8a68950f 0x2a26021854694ff) (w 0x12545c4030a21 0x114404b465f8cbe 0x2a3e1de83de951b 0x2a463a189c908fd)) (q (w 0x2a4e148828f0ed1 0x10aa36ac6d70da9 0x3c0854a9580fa 0x1cbc38b410b821e) (w 0x1c5e262850c821f 0xc9e19a83270499 0x1d54397c2931095 0x1a4e36b8692952f))) (q (q (w 0x24ca54cc51d0c51 0x14a2499ca5306aa 0x2a763148a9b8bd2 0x7a254fc4dd0c71) (w 0x97e0e2802704be 0x83a109c1c70425 0x72415c420f838e 0x16fe2c085be8573)) (q (w 0xf1a2ddc5810b75 0xe3428a43c78712 0xe9e1c383a68a2b 0x832244c4930911) (w 0x71c108420d838e 0x16f62c085bc8423 0x168a2d0c57f0b41 0x15fc2d245a38afe)))) (q (q (q (w 0x7a60e281e88b4b 0x7aa0f3c1c503cd 0x7140f641eb838a 0x25be2c0896e83db) (w 0x28324edc60513b5 0x16041994a0d860a 0x163e2bd858e8667 0xeba0fec1c303f9)) (q (w 0xe141d843af870a 0xe461c183908763 0x285a0edc1c103b5 0x153c3924aa18322) (w 0x9be13788be8e4b 0x120ecc1c103b1 0x196c002465d8cba 0x196e353823c800b))) (q (q (w 0xf9a11ec6ab0479 0x1b941f346a78dc2 0x1b8637383e68d57 0x1a3a1f3c6e907cd) (w 0x1c3c33f468f8e7a 0x1a4638786908cff 0x1a9a346c6d70d19 0x1ccc32d46a78e62)) (q (w 0x19c639686708cb7 0x1b6a339c72d0ce5 0x1c8400246d78e5a 0x8f6390823c800b) (w 0x1a12355c7210d55 0x1c0c36e46858e06 0x1976381865c8db7 0x1a1a36ec7030dc1))))) (q (q (q (q (w 0xfbc00c46878d92 0xe2e1c5801887df 0x621c3c3870031 0x219c00c46c98f86) (w 0xe061c080188dc3 0x621c4c3890031 0xfac00c438d871a 0xfce1f9801887d7)) (q (w 0x62372c7f30031 0x214400c46e790ba 0x1c0e41d80188dd3 0x62387c86f0031) (w 0x215400c472190d6 0x1cc641280188e5b 0x62399c8610031 0x203400c473d90b2))) (q (q (w 0x1d663ac80188f87 0xfda00cc77b0031 0x1f1c1fb4017802e 0x3600683f68ef7) (w 0x1dea009c01307ed 0x72c28a43f78fc2 0x1dee0e48a0c8a2b 0x1b820dfc1bf0d91)) (q (w 0x1f141c046c98fbe 0xe360e5838c8703 0x1b9a370c7b30dc9 0x1f2c37446e58fae) (w 0x1ba63df87028dcf 0x1c82381c7e90e1d 0x1f3c396470f8fca 0x1cb63dd87308e43)))) (q (q (q (w 0x1cf2398c7db0e65 0x1edc3e147338fa6 0x1d363a687588e7b 0x9ba00cc76f0031) (w 0xe6c1c5426f801e 0x11b4239845d0eb3 0xc5c18c878c8f87 0x15a41cc83e08f8f)) (q (w 0x1b1416a47f3889e 0x18b2412c745101b 0x17ac41dc5a104c6 0x23942368473080a) (w 0x21561ad88e690a3 0x2166227857707bd 0x217640e85a9102d 0x218618c831f0ee5))) (q (q (w 0x101441dc83b0c51 0x1d40b6486788d6 0x1d60b6807702d6 0x10d411289c10b9d) (w 0x121a03bc29300b6 0x2874233486b81ba 0x12ec05e812110df 0x162c21889ba917f)) (q (w 0x270613085a09377 0x18c4316825b0ddd 0xa8c14d824c8ddf 0x283607089f88547) (w 0x16a450ec1f50a65 0x18e2552c8771547 0x10c41f34aa78992 0x31c3734aa9885e)))))) (q (q (q (q (q (w 0x16842f6862e9557 0x97c03780710596 0x17ac2434aad82ce 0x2ac62e1863a955f) (w 0x170c55484c90c69 0x2ad62e186369567 0x173a55bc0b90241 0x132c27c49419282)) (q (w 0x47c16782228997 0x173431984fc859f 0x2aee14883729573 0x2af62bd857d0b91) (w 0x2afe0e181c1043d 0x186c275845f1371 0x2b0e340872a9583 0xac423080fb015d))) (q (q (w 0xb3a562c0c7025e 0x2ae2167c6a50d02 0xb3c55cc7110e56 0x3dc0028674958f) (w 0x1b7438e858e800b 0x2dc075865e81ef 0x19d6090811f0182 0x1c7607080b70235)) (q (w 0x2b2602c80550cbd 0xf9a33ac71d0cea 0x13fc27e84b709a6 0x2b2e33a871d9552) (w 0x2a9c566c90309f1 0xf9a567c4b10992 0x173c2e6858b0b56 0x2aa438583390b17)))) (q (q (q (w 0xb52385c6751596 0x7cc32f8ad181c2 0x2b24112822303ae 0x1c7435081f395a2) (w 0x19f433d88c70e12 0x13e2384c70b0cee 0x1c76258870b8992 0x46a265c4b10995)) (q (w 0x18b206fc0b701be 0x8f43634ac98c3a 0x12dc4dd423d8646 0x2a9c554858a8647) (w 0x2c423641f383e6 0x1b1e25a870a8b17 0x1c2e3aa81a70eed 0x46a4ddc4c50c71))) (q (q (w 0x1aa2569c0e10166 0xd1c1a682cf0cae 0x1b541b9831b06e2 0x1a0456986a5157e) (w 0x2b4e0fa85348caf 0x2b561ad84d70c75 0x2b5e06580d30701 0xf6a56cc3511071)) (q (w 0x26ec2404adb876e 0x2b76068846c9377 0x2a8a56fc0b30cb9 0x1ba24a3c5a9128e) (w 0x2b860068013002e 0x2b8e03680630131 0x47a572c43109fd 0x2832072c05501ca))))) (q (q (q (q (w 0x123c2424a0d81d6 0x1e12574c45915cf 0xd5c3324aeb8772 0x2b52559cab3156a) (w 0xb5255ac4d71296 0xd6c16a4aed81ce 0x4044944aef81ce 0x2b5420b81289253)) (q (w 0x1a4439f816d02d6 0x135c1ad86c30d7e 0x1afe4748676882f 0x39c25f841705a9) (w 0x1a4c0b5441786b6 0x2acc094874515e3 0x135c1ad842f0862 0x2ace4e2887e8253))) (q (q (w 0x120a4aec10112b9 0x1a9c3754af389da 0x22b44348437886e 0x18241dc84808d4f) (w 0x29ee1b18a7a8dd7 0x2bd60e181c10441 0x2bde02c80c10241 0x104620884150a61)) (q (w 0x130a1c8c3fb0721 0x27e437f80b70166 0xd7220ac6e30d56 0x17b43164af98b32) (w 0x2bf61988afb8596 0x15022bec57d0c69 0x11642384aff8772 0x13f420786349603)))) (q (q (q (w 0xbc1c34b0389a6 0x2c1e4708826960b 0xd26188834906d9 0x1b9251ec0551479) (w 0x2c2600680170026 0x2c2e0eb80590449 0x2c3622c848f1239 0x1dd441380d1160d)) (q (w 0x2c3e0698702960f 0x892588c6a10445 0x2c12589c1211456 0x40c1724b05838a) (w 0x3742628482962b 0x2b864248ae0962f 0xcea58cc0170711 0x2bdc26580e501be))) (q (q (w 0x2c7600686e49637 0x2be61bf8af90bbd 0x2c7e14082890d59 0x2c862da82070a85) (w 0x5c00680130e41 0x26541114b239112 0x414243499586e2 0x11b2592c60d0776)) (q (w 0x1b541b64b278196 0x2cae483836c9653 0x18ba522ca450241 0x18f450e4b2d8c3a) (w 0x2cbe46382d48c7b 0x2cce1b88b318d96 0x88259ac53d0445 0x232c08f4b378a7a))))))) (q (q (q (q (q (q (w 0x14d259cc35b01ce 0x197c1d781d7166e 0x75e0fa80e101d6 0x25ac16c86331439) (w 0x7d408f8677118e 0xf9c36b81d68c67 0x6b41bf41d78dc6 0x6b457c4b378556)) (q (w 0x6b632382ab08a6 0x154450e84130a69 0x1164375441383ea 0x169c31a46eb891e) (w 0x14d436f83ae95f3 0x1a044b586750826 0x104e0fa87110e0a 0x1c4420986811479))) (q (q (w 0x15841dc83de9677 0x11642478924967b 0x2d064da88d0967f 0x1d14340858b0231) (w 0x18743154b4391a2 0xdc410b8a22968b 0x18e210bc6d50d8a 0x23245684acd959a)) (q (w 0x1b8c1f389f90cea 0x2d1e2fc88a28ceb 0x29141b84b498c7e 0x169c13f85da948b) (w 0x37c57b89f89697 0x17f441340df81ca 0x2d36173882081cb 0x2c123c4c33d0f11)))) (q (q (q (w 0x17dc41b4b4f8026 0xd4416a4b51905a 0x19dc5aac8c716a7 0x2d66362871a96af) (w 0x2d6e26984c90db9 0x1b8a464c8c905b1 0x18da5aec4d30992 0xfe433a4b5f91d2)) (q (w 0x8844c7869a96c3 0x227c0098b1c96c7 0x2d96248846a963b 0x1d1431d4b6788b2) (w 0x2dae48c84f896d3 0x256e31f833d12b5 0x2db627584ed15c1 0x15440fa8b350a69))) (q (q (w 0x1b0c33f8118966b 0x19ec48b8b1a96df 0xdc42d586cf0da6 0x28ac08f4b1b92c6) (w 0x17f443e4a2b8446 0x1b54167837096e3 0xb3e14884fd0e22 0x1c7427c84b70ce9)) (q (w 0x2dce25c84f88ceb 0x104c25b843309fd 0x132431980eb03ae 0x75e59d84f909a6) (w 0xa76152829d0499 0x2382152c8bb09f9 0x17f441e441381a2 0x68c50a88430826))))) (q (q (q (q (w 0x34406980188867 0x10ce17684328c67 0x2c625bac5fd0f05 0x1eba58cc3b30776) (w 0x2dde3d2863f0bee 0xee43cf84591375 0x2a8c55387a71596 0x25ac474867b122e)) (q (w 0xdc436586cf0da6 0x1eb42aa829106a2 0x1e9424b860516ee 0x1e5c3c787a90f36) (w 0x5725bbc2e70f32 0x2c1a5bcc2cb04be 0x85c5a14b0788ca 0x135c3bb88bd0e8a))) (q (q (w 0x104c1ad80e708b2 0x1daa209c497160e 0x20b25a1c7610bee 0x2df64138b7b8bfa) (w 0x22ac1d4855115a5 0x85c59e83df0e36 0x17dc4268b3900a2 0x2d2443a4b3d86b6)) (q (w 0x114c2fe875a9693 0x104c5be8b49167a 0x184c17384970c7e 0x4c387441396ee) (w 0x26ea59ec8af002e 0x1b2c2d488e915d6 0xd3c148837112c6 0x2b743bb87750f16)))) (q (q (q (w 0x125c302845909ae 0xa441918b1a9377 0x20c43dc83550aaa 0x209c41688351046) (w 0x2b52191c4d71042 0x1d1433a84fd081e 0x16402a82170e22 0x22b43f1887d1672)) (q (w 0x19d61ad84d710d2 0x39c33a82911665 0x1afc565467586b6 0x1afe1ad8acf156a) (w 0x1c4455ac6c515dd 0x155438446bf8d7e 0x1afc4218709959e 0x20e4423883d1096))) (q (q (w 0xc8c1ad86750f7a 0xb9c20989bb0647 0x51408c441396ee 0x39c349821702d6) (w 0x1d14495414586b6 0x19dc365818d028a 0x135c073835b165e 0x210c2fb884c828b)) (q (w 0x18fc5a88145042f 0x1afe06583888ceb 0x49402a81d10d71 0x5ac4ca821f024e) (w 0x121c2a480dd03de 0x1a3c4df83b91616 0x16b436586cf105e 0x258c1b885a70b52)))))) (q (q (q (q (q (w 0xd5426b85550522 0x20d441188310f72 0x1732092c821105a 0x4a427d41279552) (w 0x271c141828b082e 0x4a607384d706b6 0x18bc2de823f0b41 0x2b8442284a70a92)) (q (w 0x124216843d128e 0x17c240848707be 0x32c16386e90776 0x2494477860511c2) (w 0x210c2aa849708b2 0x1d5442581291096 0x5143de8839108e 0x116433a8651024a))) (q (q (w 0x184c17384970c0a 0x21fa094c4f516ee 0x18fc5a485f70bfa 0x2ddc20981290646) (w 0x1164477412985ce 0x111c1cb83e08507 0xecc27684808827 0x12a41c98b18882f)) (q (w 0x2bc2378ae9090e 0x116415880cb01f6 0x257439646758506 0x20cc22c82830cea) (w 0x17c1ef468f8f76 0xf7a4ddc3bb0d73 0x3345564aeb887a 0xe9c1ee4aad867a)))) (q (q (q (w 0x1a3c0724b1b92ae 0x125c302882d16ef 0x18ca5bfc12905ce 0x2e0647086338196) (w 0xc7c387863f0e05 0x1b2c1b8836d0522 0x3ec3748351165e 0x2e0e302848701ba)) (q (w 0x2e1637285f70e05 0xa0c5c280cb11c1 0x125c22c895d170f 0x274c1fb4b898c0a) (w 0x2e2e1c683890392 0x2e244928b8d964e 0x105c4ae8b811706 0x125c30284590506))) (q (q (w 0x114c03183de9703 0x150413b820c971f 0x2e3c5a14b918a8e 0xca40ae4b8f970a) (w 0x69c5718133053e 0x21ec3be800d02bb 0x22ca194c4530016 0x19ec5094b938bee)) (q (w 0x1e0c0ae8b1c9427 0xa419485fd113e 0x18c1f08397005a 0x5765a1800b08a6) (w 0xca60068b931639 0x2e3c1d9815d1709 0x1e0c2fb878c82bb 0x13d4328815d158a))))) (q (q (q (q (w 0x2d0e148870882bb 0xe04364870f06a2 0x1b9c37486e5037e 0x2e560d38aac8d93) (w 0x12025cbc77d0eb6 0x160c2f7800d09d6 0x120426289229733 0xb2c3c4800c9247)) (q (w 0xb449185f308be 0xf74216843d005e 0x1e2603183df12ae 0x1d5c3b28a930e11) (w 0x248e3a587690ec2 0x2ab23c4c3510f12 0x1c2e3aa87770e16 0x1e2a209c0630825))) (q (q (w 0x1e1c3bc876d1686 0x8545ca8aad86a2 0x1e0c5608b1c972b 0xecc4918413172a) (w 0x2e5c38583510f12 0x1df2385c2150d92 0x2b143bb8783155a 0x18140ae863f0e16)) (q (w 0x5765c08613092e 0x1d6c009805f12ad 0x114c1ef470b90f6 0x1d82491c05f0f13) (w 0x2e564918aad8bfa 0x2a4c5cbc3510e11 0x1d843b2c7570eca 0x17c3aa874b0ed2)))) (q (q (q (w 0x13b43858b951636 0x4044ae848308be 0x125c30280070776 0x2e0e2308b828e17) (w 0x1c2c24b8b8f0012 0x1d9c00b4b8f8c7e 0xe3c1f08453088a 0x2434090846700a2)) (q (w 0x13e438887070d02 0x3ec24284c509d6 0x117c194476788c2 0x37426284850653) (w 0x1a04383811b09f2 0xe3c23386f1121a 0x114c031841307c2 0x2f43b38b85155a))) (q (q (w 0x2e3c1d98ab30976 0x1c2c24b86050c7e 0x1d9e5c186c88de3 0x21dc1488555128d) (w 0x251e43a883d10fa 0x251c25d80bd0dd9 0x10f41c78b991722 0x104c1ef83dd085a)) (q (w 0x1d6a376c21500c6 0x1d2c3b487610eca 0x1bb43b347658eaa 0x18f2376c4970c0a) (w 0x21dc1a885550b52 0x18f643a883d10fa 0x15f43ee8b43113d 0x2db400b8b3d06a2))))))))) (q (q (q (q (q (q (q (q (w 0xe3c1c183e1088e 0x23a4090846700a2 0x1c1c3828681121a 0x12ec05e84f90e22) (w 0x121426284eb0c7a 0x18f6364846101f6 0x155455186570e35 0x20f443e88770522)) (q (w 0x195e43a8879109e 0x226c14881f51315 0x1b261dc85fd1142 0x1c6c3b3c6811595) (w 0x15542508aa31676 0x211c4258ae1108a 0x1b2442187bd1072 0xecc31e84130cae))) (q (q (w 0x1bc43b286ed0772 0x2dfc5c0870b02ba 0xb9c24b86050252 0x18fc09241298c26) (w 0x181422c8b0716a2 0x20b43cb80e5092e 0x115a092c61305ce 0x17d20aec3df12ae)) (q (w 0x125c5c344578a2a 0xfd425384568943 0x238427885490586 0x1241ef843b0ba6) (w 0xeec2408487007e 0x181427a863f0942 0xb0e3098459092e 0x12040ae841b07bd)))) (q (q (q (w 0xfd62c1851482bb 0x1a40ae83b31719 0x115e22c89250506 0xeec243803f02b9) (w 0x1164161865108ae 0x125c302821509ea 0x2c6a0aec0850c26 0x941ec42c380d2)) (q (w 0x13c421d845787be 0x41c243848308be 0x1e9a250c2c30012 0x16c1478b351672) (w 0x195e0fa89d48c7b 0x18f4364c799108a 0xf6231ec3a90772 0xfa421d86ed874e))) (q (q (w 0x121c241845f09e2 0x12840038b1b007e 0x85427a8b490c7a 0x128604284970c0a) (w 0x1eb43cf828f172d 0x1e943cd87a90f1e 0x57425083230f32 0x4a430982e7024a)) (q (w 0x18145c0868e824b 0x4945be815d892e 0xd44599432385ce 0x18f624380dd0943) (w 0xd440fa85511329 0x18f2378c8770d1f 0xca6004828f0652 0x2db4570845f0901))))) (q (q (q (q (w 0x115c21d84450652 0xca604282150586 0x259231ec6f110e9 0x1c2e14786f186a2) (w 0x211425c855103ad 0x20e4423884d107a 0x1c2c0ebc8430f7a 0x17bc02084c50a8e)) (q (w 0x4044ae8b1b0906 0xca602d8329000e 0x1f5442d8b611639 0x118422f85fd113a) (w 0x28f457b80dd090a 0xdc4367867b023e 0x13141a884d30992 0x16c147870b0c7a))) (q (q (w 0xca41dc83b303ae 0x16c24b86050c7e 0xca6147872e83af 0x245c08f8b1709f9) (w 0xdc436786d30cf6 0xb0c22b842d06a2 0x10d416742c3842a 0x22a2167c05b0aaa)) (q (w 0x13142a382cf0d1e 0x2c6c24185ef0082 0xb0c003810112ba 0x216194805b010a) (w 0x1b4c33d89171595 0xd441b88acf0d9e 0x1f5442d88a110ea 0x2161948085113a)))) (q (q (q (w 0x155421a8ac70e11 0x20e4423883d1096 0xca402d88430f7a 0x22943ec87088587) (w 0xb3e59a88a910be 0x1f5442d8acb1141 0x19ec48b82cf113a 0xdc456786cf0da6)) (q (w 0xea41dc863d06a2 0x75c19482c3010a 0x16c092815d0646 0x181417386130252) (w 0x135c4b14085892e 0x7d4168412586aa 0x5160a287ac8253 0x11ba0aec2910941))) (q (q (w 0x2dc445041d78196 0x1c6c362898c8587 0x1c22167c1f51546 0x2a8c55f8abd10be) (w 0x1b444b589bf0672 0xd441b886cb0d9e 0x1c743b343238522 0x21145518b3b0e36)) (q (w 0xe22264c83d1096 0x11641dd83cb03ae 0x111c1ed463d8506 0x1eb2347c063072e) (w 0x41a32bc8a90cae 0x1204025863d002a 0x1bc2384c45915d2 0x131436486570522)))))) (q (q (q (q (q (w 0x125c3028b890e12 0x195e2b9856316a2 0x1b2645085f71169 0x21dc43f81f50e49) (w 0x195c36482910646 0x15cc173856316a2 0x181404286190a9a 0xd444ba4657892e)) (q (w 0x1b2414886571136 0xb9c2b9856316a2 0x125c30280850c32 0x1abc3ba4217842e) (w 0x2ddc3cb46578976 0x20bc14885a9024a 0xb9c410882d106a 0x21430c85630ae6))) (q (q (w 0x1c3a364c4970c0a 0x1e2c0a2867512ba 0xa0c22c88af0fca 0x39c2d487a6828b) (w 0x13141a884a112c6 0x19d60a282910e12 0x2ba424080fb1715 0x11644ae8417124a)) (q (w 0x128431e886a8de3 0x105c37884eb07ee 0xa0c0a282910cea 0x51622c892515ba) (w 0x2db43628a230f31 0x7d455184810e36 0x1efc42588450c7a 0x153422c8925028a)))) (q (q (q (w 0x18f65ac82d8828b 0x85c36481450585 0x186417385730ac6 0x19d63028497010a) (w 0x2a94191885b1595 0x245c5538abf157a 0x23a433d89bf0672 0x1b3c36886d312d6)) (q (w 0xa441a883710d96 0x1b240a2854d0cea 0xb9c2b98563042e 0x181424b80850c32) (w 0x20e442384c88647 0x51419188430f7a 0x15cc2b182170d92 0x21430c82e70a9a))) (q (q (w 0xe2a042c4970c0a 0x240c31a414588c2 0xbb4042421789f2 0x20a2191c433010b) (w 0x2232219c32305ce 0x132619188830bee 0x258a33ac5fd10e1 0x43c36746c986aa)) (q (w 0x18b4163846c8de3 0x1c2630c85e10bca 0x19d431f870b893a 0x19d626483231106) (w 0x23a44df833903e5 0x1b2c36786d1118e 0x1554148835106e2 0x214c3e686751116))))) (q (q (q (q (w 0x20fc0d18883110e 0xdc20f9c4330646 0xa441a88aa30de2 0x15cc2b1888b110a) (w 0x68c21981f30a9a 0x1e820f9c323107e 0xbb40f9443381ce 0x1bc620e85bc8ceb)) (q (w 0x1cbe073834f05a9 0xeba208c41109f9 0xd3c0b643af8076 0x1034298416d81ce) (w 0x13f2207c411081e 0x39c524441189aa 0x1d961cc81e889ab 0x143a3b3c19d1469))) (q (q (w 0x21ae27487a98872 0x250a4a3c421078d 0xee453249438b12 0x29263228628946b) (w 0x2a22552c5910c51 0x164c2954a898082 0x25ee4bd84f8955b 0x1b82559c71914d5)) (q (w 0x135c4aa4ac78086 0x1c9c27f4acb86aa 0x13144944b078b9a 0x1d961cd8764962f) (w 0x2c762ca81e30a49 0xcfe2a0833f0a85 0x148a59ac5130a49 0x1b8259cc5590a26)))) (q (q (q (w 0x121a59dc0f901fe 0x1d942394b4388b2 0x32c3704765893a 0x296c2994b4981a6) (w 0x1564289833e96a3 0x3bc23c4b598c06 0x11f4485853096c3 0x125c1dc83d89217)) (q (w 0x2dde22c846a96e3 0x12645bfc39908d5 0x1a2e246868a9703 0x177a5c1c8c508f5) (w 0x51c0b54b85889e 0x26b64d68a58828f 0x143a5c3ca5b0c6d 0x3bc23d4b89889e))) (q (q (w 0x1ab4342812a971b 0x2e3e28985f48d0b 0x11aa5cac5ff10b5 0x18044278b978736) (w 0x21b25ccc3810956 0x2e763208b9b8bf6 0x21b45cfc5f9109d 0x2e8e300884e9743)) (q (w 0x29c5cc4ba58922 0x12a42558ba5090a 0x125c2424b998c0a 0x12a425580a7174b) (w 0x144c42f4ba78c0a 0x2eae327850c9753 0x2eb61ce83b907e9 0x14ac31382630685))))))) (q (q (q (q (q (q (w 0x7942b682cb0c32 0xd0e30283b90a2a 0xa4429a89450b9d 0x17542c388690aa6) (w 0xf8430c852b085a 0xb2401081f50ada 0xee41a1885f0a2a 0x21941c285f5175a)) (q (w 0x1fc417688390c0a 0x149c42d434385de 0x1c6429a854d0aa2 0xe140fa82d70d82) (w 0x19d428588568c4f 0x217c313839d0792 0xd0c2f882c10772 0x41c0b781330272))) (q (q (w 0x208c242848101ba 0x11d425484ab095a 0x1fc45d383810c0a 0x4e65cc880b05de) (w 0x4e21a1c5f910d9 0x66c45f4139892e 0x12ec437811a8c4f 0x21a2437c0bd0336)) (q (w 0xd6c0b5415d82ba 0x234426b87450d26 0x2346300880a917f 0xbbc3f8494585da) (w 0x2e9e177880a9733 0x46a5d6c0bb0235 0x17dc42d4baf8346 0x2ece24d846c9763)))) (q (q (q (w 0x2e8a56ccbab15b1 0x67c3ab4bb58936 0x142c5d584511072 0x1b2a5dbc49f030e) (w 0x2e0e14a83711706 0x114441c88690eae 0x14342858bab0c96 0x127c077838515b2)) (q (w 0x186256cc4a9176e 0xdc21eac46b07aa 0x1b54099879b069e 0x2e3405e86fd0ef2) (w 0xa541ea884f1466 0xe14283844f10d2 0x12a45db849f0956 0x21a41a88b829773))) (q (q (w 0xe145dc85090c96 0x12a45db849f01de 0x237423f4b8395b2 0x1e6c1a78bb989ba) (w 0xe145c18757035e 0x28ca5c1cad901de 0x1de44278bbb817a 0x193c0db850907aa)) (q (w 0x2edc56c8b831072 0x12a42558385093e 0x2b6624e8b9687ab 0x2e0e05e84bb08cd) (w 0x2b6423680a10701 0x23725dbc4ab093a 0x20e45dec4cf06a2 0x2efe1c28b8d0c86))))) (q (q (q (q (w 0x1de45df86af11a1 0x213c2fc8b8310da 0x2e3437a890d176e 0xe0c1c283d510ae) (w 0x202a1eac853095a 0x23444274bb78bf6 0x208c09c83d49783 0x2f0e2d38b5887ab)) (q (w 0x3cc52984dd1521 0xe145c64a91870a 0x1d9e2678766978b 0x1a040cc80bd11a9) (w 0x1bf25e3cbc50dfa 0x3bc5c6880d901a 0x2e5a5e4c38506a2 0x1e6c09b83810c22))) (q (q (w 0x1bf436282d506b6 0x12ac1c280ef171a 0x23443218952826f 0x4dc42785f910da) (w 0x214c1ea8bc91072 0x4de25688230272 0x4e622784930a11 0x11ca1eacb8d10a5)) (q (w 0x12b606784ab8736 0xc5c308c19d12fd 0x25fe36a897e9797 0x6125e6c3b50a81) (w 0x133c46e40818102 0x2f461c28bcf934a 0x1bf25e9c83906a2 0xe145dc4af195e2)))) (q (q (q (w 0x2bc423f4bb981e6 0x2f5626e8af1870a 0x2f5e00b800d0701 0x9840f34bd9887e) (w 0x2f76097877897b7 0x2b4a48ec6091239 0xcdc3164ad3870a 0x2f662248bd897bf)) (q (w 0x11ba5f0c52108e1 0x13a40404be38732 0x2f961dc83dc8103 0xe02376c4570dd9) (w 0x14c25f3c0a1019e 0x20325f4c5a9170e 0x2f743cd4beb81de 0x2fb622c8b9697bb))) (q (q (w 0xe045e888530922 0x2f9c3e14bef86a2 0x17ac31682fd027e 0x1f14320849b172e) (w 0x134457847c38702 0x2fbc42b4af181e6 0x166c31747c38f86 0xf841ee8419001a)) (q (w 0x214c24b839d0ada 0x189c5e881f300a2 0x180440582ef0fe2 0x4fc17e830706a2) (w 0x20e41c188650ef2 0x2f440f281f297df 0x33417782cb0fe2 0x234441c8351067a)))))) (q (q (q (q (q (w 0x17f442d4bef97de 0xdc455884fc97e3 0x272436a87050e86 0x269426786fd118a) (w 0x213c5f783809563 0x208c09b88390f86 0x13a4201800c97df 0xcf44684bf38a22)) (q (w 0x2fde17e813f17eb 0x2f125f9cbf30a19 0x125442980ef101a 0xd440a081ab17e6) (w 0x2194318862d0c3a 0x18b2406cbf70c82 0x2fdc406813f060e 0x213c5f788570c82))) (q (q (w 0xe0409b88230f86 0x190435747c39072 0x59c0b78484901b 0x149c006802909da) (w 0xbbc3f881f30b36 0x214c16086150c26 0x3342f88865177e 0x17cc357880d10ae)) (q (w 0x17b419e862f0bce 0x1dec1828141027e 0xe0409b88230f86 0x59c014847082df) (w 0x5040d48ba317ce 0xe0431685eb0c3a 0xbb440583370c86 0x18b2014c16f026e)))) (q (q (q (w 0x236408d43058c86 0xbf418383048ef7 0x4dc0b78029027e 0x121421084868053) (w 0x5be3028ae6827f 0x2e8a183c0c31465 0x146c4e047c391c2 0xb2c316862f0c7e)) (q (w 0x18142fa87c31016 0x146e05580ad0142 0x18bc2cd891d07e9 0x2b430280ab0bea) (w 0x146c3168615014e 0x216c2fe884e8157 0x2f7246cc59b0a37 0x2b9e0ca8a33833a))) (q (q (w 0x21a45dc8a331561 0x18b4320863f10ae 0x2692519c351070a 0xd441c2885717d6) (w 0x2ac51988529563 0x213a055c3051072 0xc161c2849b149a 0xc145e3846d109d)) (q (w 0x4bc5dc879a860b 0x28405683050ef2 0x2364318430586a2 0x1214272801711c2) (w 0x19041828853092a 0x29c05680a110ca 0x1a4c073816a860b 0x1e6c26b86390e8a))))) (q (q (q (q (w 0x11342ef48d990ae 0x21a42cd863f0ace 0xa3c14880850eae 0x9fc40582ef0fe2) (w 0x1b541b68371062e 0x13b431c80170e8a 0x2e944298865098a 0x1de45e7835110a6)) (q (w 0x215c57388d9025e 0x48c1c28351060a 0x11fa042c0a7015a 0x3bc0cd80bb0ef6) (w 0x133c1c282ed1016 0x2ed42368ba2860b 0x202c182844d90ae 0x125448f430585da))) (q (q (w 0x23663e188528ef7 0x202c0568779060a 0x1784042883905da 0x1b1447343058142) (w 0x3cc26e847f0dfa 0x1e6c1ad87c310a6 0xbb44058305025e 0x2ac2f080851072)) (q (w 0x1862042c0a1070a 0xc162b180ab8c06 0x1f0e366890d1705 0x1dec42b835106da) (w 0xe0c3bc813d0332 0x23844278bf50c0a 0xc2c05380ad0142 0x29343bc413d85fa)))) (q (q (q (w 0xe14300880b067a 0x664185897e85fb 0xe143bc8b8d0dfa 0x126c57888568707) (w 0x1e6c236834f0322 0xbf44278383025e 0x284091813d10a6 0x66c518413d815a)) (q (w 0x2ec22680ef070a 0xcc43bc880b11b2 0x21409e8839066e 0x208c01480a1015a) (w 0x7945d84029826e 0x2b41c5839b0062 0x1443e2849d08da 0x1ac0778681023e))) (q (q (w 0x2e3437e868d029a 0x2b5c4708853070a 0x130409185fb1016 0x1de442b819b10da) (w 0x2b61768838810b 0x17ec4058085063e 0x8e2042c77910da 0x1fc209ec1cd04fe)) (q (w 0x12aa0a6c85f15a6 0xa4042838117ce 0xbb45db43319046 0xcc2226c8390707) (w 0x64c45f4331893a 0xcc4097879b01ce 0xa40918823010a 0x2cc41b6408590ae)))))))) (q (q (q (q (q (q (q (w 0x1a360ca84f88663 0x21601480851741 0x2fa245fc86517b1 0x24ac22648d9870a) (w 0x2eda48fc7190e82 0x2b4c4bfc7f105de 0x2e7a48fc4c5123e 0x157c30c8a318936)) (q (w 0x192c48f885f0c06 0x180c2af8618923f 0x293632585089467 0x247e45f891f1462) (w 0x2f52518ca3110d9 0x15640554ae786b6 0xe0e1c1886c95e3 0x21b430c85591761))) (q (q (w 0x2ec44364b838c06 0x7944a88b9e9743 0x1de43cd812f0702 0xdac1b8831f0322) (w 0x4321c0c3510daa 0x1c040c284df08ea 0x1de432d879b025e 0xc7418881870322)) (q (w 0xf8c1b58371063e 0x21b41f288630f82 0x43604284f50052 0xb6407783b910a5) (w 0x9cc08686cb118e 0x150c0f7820d04ea 0x24ac31b85a70b5a 0x144c5c883810e8a)))) (q (q (q (w 0xa445c186131742 0x217c17786030fe2 0xd442fd88d91016 0x21a451883831072) (w 0x21b409b8085123e 0x11fa086c8230052 0x139c42983e381de 0xa441b881910f36)) (q (w 0xbbc36a86f70fe2 0x24ac40587450e7e 0xe0c41c83510bf6 0x11fe262886d070a) (w 0x4321eac49507a9 0x4dc48f886908fe 0xa44368823010a 0x137e5e28852821b))) (q (q (w 0x217c42d85130701 0x1fc414885530aaa 0x24ac405874505de 0x196e262854d0bf6) (w 0x154c42f849f0155 0x20e4178864f0fe2 0xf5232dc54d0cb6 0xe141f143d5870a)) (q (w 0x186430288528e03 0x2b248fc3d50e02 0x247c4e487431256 0x21a432585fb1016) (w 0x2b62a684c50cb6 0xe0232dc8bf1499 0x21a414885531752 0xbbc32d88390fe2))))) (q (q (q (q (w 0x213c42d849b05da 0x17ec40585f90bee 0xe06056854d0dfa 0x144c5c883b909bd) (w 0x155442f885b0c06 0x196c3f888690aa6 0xf54056854d05de 0xa4436810d0702)) (q (w 0x2edc4118085026e 0x1212014c02910da 0x502042c4810096 0x158c4ae851513c2) (w 0x214254800f0ada 0xa424884590c0a 0x10142d040ad90ca 0x213c2ac8bf0821b))) (q (q (w 0xf042414137815a 0x251441c43818202 0x1c6c36281f5131a 0xf562a687f115a6) (w 0x217c1ea856f17e1 0x208c056884f026e 0x1e6c24b8928815b 0x215c43488391596)) (q (w 0x1d04320863f0c86 0xbbc46841378e32 0x1164248808487ab 0x4dc29c44df8c0a) (w 0xe1431f88690b52 0x145624b8618826f 0xf543f881f5026e 0x4de26f884f0c0a)))) (q (q (q (w 0xd0a1eac55311b1 0x4de26f884f026e 0x5ac1a1c6910d85 0x39c26a8191069e) (w 0x263c3828b728cb7 0x139c42b87418346 0x7d4262865b0f36 0x196c4ae879a917f)) (q (w 0x22fc42784590922 0x25fc262860503ea 0x196e22681370246 0x20e42d4835114e9) (w 0x22fe31f864310d2 0xeec1cc806107b9 0x153c300885b109e 0x18fc321886905e6))) (q (q (w 0x247e40586050c32 0x21a441c835111b1 0x124431f8643123e 0x202c300884f13b6) (w 0x154c3f848d99046 0x186431f82ef10d2 0x22fa48fc605092e 0x247c28a88bf870a)) (q (w 0x1314302882311b2 0x208c09b865b10da 0x16f209bc0ad0052 0x151c2a08209084a) (w 0x106c22f80128cb7 0xf7c4ab84870906 0x1040248605092e 0x1254325861891b3)))))) (q (q (q (q (q (w 0x124428d491f8c0a 0x152421284f08a37 0x21408080490952 0xf14302851b090e) (w 0x11fa28dc5130bde 0x186404288690c82 0x17bc28d8495123e 0x1644292447f8c0a)) (q (w 0x251646c85468a37 0x4dc42f83c508fe 0xa44118865015a 0x12424340ad8c0a) (w 0x18ec2d38548826f 0x133c4d5835103de 0xe0e321838288ff 0x1d0c1c1892b1071))) (q (q (w 0xe144d284cf1392 0x82437883de92ff 0x144c52e8a890a82 0x180c2b183bd1742) (w 0x215c320864b1357 0x6ac28649e192fe 0x208c4f083049463 0x278605688530052)) (q (w 0x202c176847f1071 0x2f144e487430c02 0x127424f884f10ae 0x214c1c28563077a) (w 0x208c01480ad0c06 0x127c42b447f93c2 0x2936162852493c3 0x11cc2f2851d0c31)))) (q (q (q (w 0x29d642888e591ca 0x106c2794b839766 0x2e8e28685110952 0x2b9a548ca911071) (w 0x215c0918ba3030e 0x214c3cd80f313c2 0x2b9c3278a9095cf 0x2a4642b88530f36)) (q (w 0x202c573c3d51731 0x21a441c85fb06a2 0x1904325864f10da 0xf561a883d49733) (w 0x208c0568bc910a5 0x4c2548baa9747 0x2e960d8886b14e2 0x21945d28ba31071))) (q (q (w 0x215c4f08b991522 0xa4056847f10be 0x15b45d840299046 0xd4422649e190da) (w 0x7d4513444d97a2 0x289e1c282f10fe2 0x2f4a548c3990a45 0xe144d24a27944e)) (q (w 0x2b451388529733 0xa423f885f1046 0x2b61cc8b008053 0x2d9223fc6c516a5) (w 0x27d25b2c4590732 0x10ec1f04ba38342 0x2ea62f5862c974b 0xd0e0b5834305a9))))) (q (q (q (q (w 0xdb2545ca8b0c61 0x139c4944bb18332 0x12a6254850c976b 0xdb25dbc4430a15) (w 0x2efe1a78bb98322 0x2f5a5e3c39908e5 0x16445a24bc98026 0x2f264328bc8968b)) (q (w 0x149a5e7c2650b45 0x19244a94bd18a26 0x13842728bc892a7 0x3cc4cd885497a7) (w 0x11ac2f5862890ab 0x2f5620084031337 0x2f545e4845b12d9 0x21a455986c097af))) (q (q (w 0x15942ba8aed10be 0x139c30c879b0a9a 0xd445ce83850c0a 0x2f665f587009567) (w 0x2f644298ab305e5 0x208c15d836706a2 0x16c5b74ab3898a 0x39c17887f115da)) (q (w 0x1e6c3bc80bb06b6 0x6e40d881b70eae 0x14440c38ab31072 0x2ace4118b9d0a12) (w 0x2b4c42f855f02b9 0x1cbc3f886c10e32 0x1e6c177854d01ce 0x214c30284e70c32)))) (q (q (q (w 0x20e4262835117b2 0x576288818705da 0xc7c18e82690d09 0xd2426a816d02d6) (w 0x1e6c0738191177e 0x1bdc380885309ce 0x1cfc36a86c50d26 0x20e41a8892b0e8a)) (q (w 0x574320864f10da 0xc43187c1098a 0x1c40b1400387ca 0xa543bc8757036a) (w 0x2efc1b8830b063e 0x21a4320886d0052 0x64441183510c96 0x1cba0aec64f1072))) (q (q (w 0x20e40ae86cb118e 0x142a0aec8230c9e 0x7bc4c841638356 0x180c28985590a86) (w 0x17dc42f85a710b6 0x1b2c47488d70c6e 0x1de418f819906da 0xd440ae879b02c6)) (q (w 0x193c43688691072 0x202c00186410c96 0xc28488231566 0xe4118ab31016) (w 0x20e40aec0ef16a5 0x14e40fa87f105e2 0x180c429885f0b52 0x29aa0b1c3850c0a))))))) (q (q (q (q (q (q (w 0x15bc5ca416d8a9e 0xd2642a879a84d3 0xf96262838509c6 0xf945e484e90691) (w 0x2f4c42984c5070a 0xd2641180030a12 0x21a2131c2630b45 0x15645d0468595ce)) (q (w 0x26f41cc8b9e8e03 0x1c045d088650a26 0xd44342885f10da 0x193c41c8b9d1016) (w 0x190441180030c96 0xf245c840038692 0x2e8442f89bd1356 0x1864327883907aa))) (q (q (w 0x2194227886913c2 0x188410a80031046 0x1a1621c8bc88693 0xd242f485ef095d) (w 0xd2600186850052 0xa42f085e5095d 0xd2600186850692 0xde442982fd1071)) (q (w 0x2f5c316845f109e 0x1a141f8861b095e 0xc01488230a1a 0xbf61a4886d0c82) (w 0xd2601484af0d09 0x214c1f2c3e51791 0x208c17e8bd30836 0x9a430c42fd8006)))) (q (q (q (w 0xbf43f882ef1016 0x9a45ce8ba684d3 0xa134c2fd0fe2 0x9a42f285e10692) (w 0xbf420d83e485fb 0x208c134860510a6 0x127c00184430006 0x15e42b1814c8007)) (q (w 0x5362a688230e32 0x215c4118bc50ce9 0x216c2ff880b0006 0x1be42bc856d0fe2) (w 0x68c183414d829a 0x202c24e8839109e 0xe14177861905e2 0x9a600188571046))) (q (q (w 0x133c41189211789 0x217c2d4800310ae 0x9a60a682690c06 0x202c17689fb1071) (w 0x186424e884f0c02 0x534001885702c6 0x1b5436287191046 0x208c5e286fd0df2)) (q (w 0x17320b1c2690fe2 0x181428a42698522 0x5340b1885305fb 0xc4bf8856829b) (w 0x19820b1c823029a 0xc0a685c10c42 0xc1c1c18838860f 0x23645c84307829a))))) (q (q (q (q (w 0x1fc4191851314ba 0xc42b886505de 0x158c42983b90c0a 0x170c3628b688647) (w 0x271c25082d509fa 0x1bac48e84c501ba 0x202c300884f08b2 0xc42b81a30646)) (q (w 0x534321883906a2 0x58c42984971046 0x2e421a4c30710da 0x158c1dc8605128a) (w 0x271c2e284fc8707 0x12042628963117e 0x215c0d185a906a2 0x180442784590006))) (q (q (w 0x181424b82ef1016 0xd2442f83d50fe2 0x21b40a686431072 0x58c4298823060e) (w 0x216c2a788be87cb 0x11ac2578399098a 0xf941d98bc90c36 0x18044278b3f08b2)) (q (w 0xf543f882ef1016 0xa424b834910be 0x190c41c816310a6 0x208c0a6830710da) (w 0x5361a886368053 0xe0a0b1c9050c75 0x257456b43078a26 0x1e6c5cf845917c6)))) (q (q (q (w 0x21b433a81f513aa 0xc8c31f87f110be 0x215c411861905de 0xa443485730006) (w 0xc8e24b860508ea 0x18fc5cd434991a2 0x202c1a4884f13b6 0xa443485730646)) (q (w 0x214c0018ab08647 0x217a1a4c8230646 0x208c30c8a270c06 0x214c2b9800310ae) (w 0xa4434863f0646 0x12741768bc08053 0xa61a488390052 0xc42b844d1045))) (q (q (w 0x21b2001c32310a6 0x2522001c0030052 0xe641ec4029867a 0xd262db85d88647) (w 0xdb21eac3b507bd 0xe645bb43e5833a 0x145622f8484889b 0x148a2e1c2710b7d)) (q (w 0x17bc330c52717b6 0x1be622783e08d0b 0x13c2380c60d05c9 0x18c1ed472f87da) (w 0x115c20283a68eaf 0x30c46a479b87b2 0x3400b86e68f83 0x512411c87b0026)))))) (q (q (q (w 0x18242418485078a 0x215613885bc828b 0xf842118043078d 0x1824586485f87b2) (w 0x219624d861890c7 0x974436c02f03cd 0x18a42f485250a46 0x97631f85911292)) (q (w 0x2cb245fc43d1529 0x4a468c24d065a 0xb5246cc4390886 0x3459e492181de) (w 0x17bc4924945915e 0x26ae20683b092ff 0x14fe4c6853f157d 0x192c3f182910aaa))) (q (q (w 0x133c23c49e18386 0x289e36189c913f7 0x2a560778a6b85ae 0x70c4f087d10cea) (w 0x1ee417687bd0a2e 0x278617787b105ce 0x15cc3f182910a7d 0x1d2a29fc1c30a9a)) (q (w 0x1441d487e30f12 0x88429a8aa3051e 0x1b043508719157e 0x180c3ec898d0aa2) (w 0x70c4f0853f0c32 0x1ee417687bd0382 0x2ac617787b105ce 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,1744450650320982405170890815881220),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(20,9445872508951535722653),(58,26125523834744210752942738446213621525698821931025),(59,34156139369260885760835601),(64,68009715161149554038136982),(66,9076798002144061571207),(85,140753059504344),(86,125908511531156),(111,983009019136208714960434626591),(114,116560447184950),(123,2515288693821595319438654726225964),(133,117659959279767),(134,1080994217999245484),(135,3449191),(146,4058720581117305683999),(147,67798091991572551582523688412303081520),(148,255035295425001063863829135382),(154,1126021967331434643),(155,74356907868128918665224327),(156,1153054010859307223),(158,8560050449806849876005),(159,9076770979996205965462),(162,69823657410009289765077124),(163,5801001907481576369783034735730710),(165,240186059803931909357631078412),(166,210014103412791),(174,170430141308983),(177,4058720597062372016160),(182,1612350795918647366),(183,999917329072144534),(192,67102393593621030745907350),(198,11806208974138932191261),(214,5132046387553528776555256953954449),(223,80273342496803),(235,7969952822025031950483),(236,421967749281312230811706925688909971111940),(237,10773348927599370608644),(243,810742502202318980),(244,1026915284316102788),(245,1026919682362613892),(246,1026919682631049348),(248,170427993677865),(249,8412580088252323250217),(254,10847144912193109417990),(262,819750800968704134),(263,1035927981531660455),(264,1035923583082487942),(265,1035927981128999046),(267,495449291633688608),(286,2515281252579394438835855339831324),(302,9335137996365947633832),(303,125355601207437),(305,1135039063399170237),(308,111225344864159681416273961),(311,4564081965550534640428572447301767),(321,972895731307683973),(334,8892384591956164354210),(337,8633945523490613641361),(338,1265564827913945120),(348,837769598330101906),(353,131956697890928),(359,4169432591648816554025),(360,19647332212727234408218646),(365,3210048754887929675798),(382,17181769943),(384,549703412597448901392638066830),(386,17181761752),(387,8634116683918504018088),(401,8560320693277451485382),(402,8633945525139679756445),(403,9335106449725394895010),(404,1080969466973855761),(405,9335106447525834768546),(406,9335106447525364908189),(408,2398355985748178763798),(409,131957435981998),(412,3481969),(413,2150158270771006118228631549427716),(415,9076870068535266394209),(417,28412044404924499362005014),(420,77380144848956864486310063),(430,8633945526239057166495),(431,119309091897396),(448,8191327264457945768071),(449,8634116682269236576424),(451,887298196832829572),(452,896305396087570564),(453,950348591616016516),(454,124804368744580),(456,1459212464192790532),(467,1026937276964839556),(471,1468220762757849127),(472,1468229558850871302),(483,1035945575865442438),(487,117660696887350),(490,8560329700476370673800),(497,1540282755446259767),(498,11806353092076257116189),(499,15053020595190753755202),(501,923326993851793540),(503,932334193106534532),(505,986377388634980484),(506,15436906723),(507,119860593524899),(519,108211847831768195266109472),(520,12986944721041146249247),(521,1044953874564259973),(522,168797668150216573936684183447023231483908),(523,9076770979996205965471),(537,963857187447693335),(539,277330608654923736974124138512),(550,125908578656469),(555,1044953874766020741),(575,238048629940246),(577,999917878962077846),(580,123709488226454),(592,292764215570333718),(594,138552693194805),(596,9445746396066468855963),(597,118761551200389),(598,118761551274117),(612,9298185933376967065641),(613,12986944727088862855199),(618,1396151622304055327),(623,122060220833927),(631,125355600879656),(650,9076798003793396162710),(653,9335137996365948010660),(669,125358553333813),(670,2941225),(671,1049374450996551715),(702,25636462686),(709,118761551708181),(711,13429788191944442740780),(720,1080994217999302828),(721,1135039063399170220),(722,1135037413527748780),(733,131957436235982),(734,131957436039342),(735,131407076245678),(737,131407076245681),(749,9335137999664684073136),(776,11806353092076122857501),(787,436895897662758920),(793,959366236432547868),(798,1616826354777767958),(809,14351864145614343290884),(810,138550545711189),(811,5192923331759285186911614091829302),(812,9335097462319832473764),(813,609139043437913678975786860679),(814,14942159955973048942596),(815,15089733908562725355524),(816,70126147164355531113824388),(817,210013230997535),(818,15089914065743839068194),(819,1544791853705510950),(820,117653516058678),(821,3547445),(822,227052842434582),(824,3252489),(825,3252501),(826,1026920227353051177),(829,3449113),(831,3514649),(832,3547417),(834,70126147096801536703266948),(835,3350811),(836,3416349),(837,123709488275604),(838,12986944728738600329247),(839,972890232742617221),(840,3514655),(841,3547423),(842,1071984270166614182),(847,2892073),(848,3481897),(850,3547433),(851,72539681652918763341316112),(852,14610298719827390726178),(853,14794766178158820032578),(854,14905446625006743552034),(855,1153060609606459549),(857,2531609),(860,8560262142083242008711),(861,118761551200403),(863,64382642513860942950875268),(866,3547447),(867,1585320401255530525),(868,4058707070318423572511),(874,3547457),(875,3252551),(877,3318087),(878,14942340130748496445506),(880,756685010740740136),(881,14610298737421724516418),(882,1026900988382969956),(883,954843394345042004),(884,864771401797632064),(885,127008492937429),(886,70126110225840185393381574),(887,77380587561783242991714466),(888,131957436063918),(889,5838921759),(891,3449175),(892,8892375602351109079176),(893,116561117970485),(896,7932955736241568268438),(897,1134987379439861884),(900,9445872504002861244597),(901,1153060608398762165),(902,1157564206682734645),(903,1080944183911415920),(905,3416421),(906,128107332632660),(907,1153045214161797215),(908,3481959),(910,1585320401255964704),(912,963850593599782998),(914,4612194981816907989030),(915,3023201),(916,77380144799411771631329440),(918,819735405523927094),(919,1008928925903593630),(920,1035908187637710950),(921,1008886589873487968),(922,3416445),(923,125357211164736),(924,116560446799925),(925,3137905),(926,810728206269186100),(928,37782510954692559942115366),(934,657604719426961424),(939,7969930297429825036421),(940,7859263343234412331142),(946,959361289905545364),(947,12986944724889839869981),(957,9076811512392851906710),(964,8892375597402098376840),(973,71637415128356456358346950),(974,711649014467035166),(980,9445746397715736682656),(992,10330568541177865740320),(993,1445708812404686877),(995,1134992872366907445),(1017,8892362091552227106952),(1030,1139548159779184797),(1041,981901280825409620),(1042,210560637919254),(1053,9445872513900076630220),(1064,77380587588826833606058132),(1066,131957436039345),(1068,8892344072204706979976),(1070,1080990366486618164),(1071,72241878047170970334658756),(1072,810733703222796349),(1073,127008023158934),(1074,1153056760108163285),(1075,5192923331761425261497769799622866),(1077,9445746394416597434527),(1078,887308094182588581),(1079,436895897662758934),(1115,139105000063037),(1116,70730683680981960566825122),(1117,2892057),(1118,210013029589023),(1119,8781650092015765151889),(1120,3468379737510031573000),(1121,17181941995),(1122,3383639),(1123,3383607),(1124,1265545583842869270),(1125,154485544902678),(1126,279253415614398484),(1127,3136225745947647541270),(1128,76473266007766068068892829),(1129,1396149973036613663),(1130,1261055728110796820),(1131,210014305050686),(1132,1053966022494265479),(1133,154487692648470),(1134,23019110462),(1135,8302039248048467902494),(1136,14430150804),(1137,138003206545556),(1138,77380587539280640433873044),(1139,1396163717401862175),(1140,3383679),(1141,51682885484566),(1142,47832917008415),(1143,972894631594729605),(1144,194071185047614),(1145,8744567407048492089396),(1146,141304223498304),(1147,141295566454848),(1148,140754468921580),(1149,119309897203776),(1150,240188175866838092727716053004),(1151,279804976653788186213557207060),(1152,29319919505397767626555414),(1153,3137889),(1154,1724931989905735712),(1155,21542715454),(1156,1855536379099480096),(1157,33249297426092078395867158),(1158,3416405),(1159,8560320693277451403400),(1160,9335137996365948010692),(1161,140753999036629),(1162,9076843046387410722982),(1163,3514721),(1164,2892097),(1165,1445708813008764960),(1166,1040450275608510614),(1167,132506722246871),(1168,170430141284407),(1169,8892375597402098376839),(1170,118761551708365),(1171,29319919473864323226796064),(1172,999917878961758343),(1173,210013029670967),(1174,2810177),(1175,8892375602351109095560),(1176,1855518784765689888),(1177,391848904930623519),(1178,495431697299800096),(1179,2629943),(1180,176475777458214),(1181,2398355982998929981472),(1182,118761551667348),(1183,1441187618577842208),(1184,911200342696349283335164002352),(1185,37783101322570960462135344),(1186,1080983771162443888),(1187,1035950524204638342),(1188,1153060609002873020),(1189,106389641590200916993515552),(1190,959375034605666356),(1191,2150158270771006118241827568320546),(1192,8560320698775009263749),(1193,1139548159779283125),(1194,1720437186975481918),(1195,1044953874564694152),(1196,3416373),(1197,1139543210634682525),(1198,9076770979996205572231),(1199,819741999438938135),(1200,3137857),(1201,4058707070319363227680),(1202,423374103261872160),(1203,9076770979995400429718),(1204,9335178524913900683425),(1205,3383655),(1206,1139532766213980314),(1207,131407076188334),(1208,77380144857964063808397509),(1209,1860047126223708230),(1210,4169428067158266871840),(1211,140754468921532),(1212,227055460081686),(1213,3579091739247999451158),(1214,1400655222401368096),(1215,124809067012301),(1216,972894630655074437),(1217,125357210992693),(1218,117661971955765),(1219,100067437764742),(1220,125356539822133),(1221,292764215570382880),(1222,170428664832038),(1223,227053513662502),(1224,292766964819214368),(1225,2531625),(1226,257511175503540295367743766536),(1227,1008928926440472731),(1228,554661822473859659052858130574),(1229,9445872506201884500164),(1230,1044961022799683748),(1231,125356540854326),(1232,9076816018191502762162),(1233,3578961117264472227869),(1234,188022998622278),(1235,963862685744357416),(1236,8080520668986331078804),(1237,1468229559052197894),(1238,188573828309086),(1239,1261037034869424133),(1240,1441205211434975263),(1241,227055460081734),(1242,3137847),(1243,51681207705638),(1244,9224371956382669463709),(1245,8560262145932203794567),(1246,623994323983129723818510745796),(1247,3449129),(1248,1080994217999302821),(1249,9335097462319832735940),(1250,125358553669716),(1251,23690199102),(1252,3514711),(1253,116560313163828),(1254,8560262142083107790981),(1255,138550679355445),(1256,51681409032230),(1257,9335160511064878760114),(1258,53330005245983),(1259,29319919527907518889558048),(1260,5192920853161189796119410466488524),(1261,140753059373269),(1262,6715317457704702353462),(1263,125354929201182),(1264,141299391701027),(1265,188569935462422),(1266,6936696435076882399379),(1267,119309226115126),(1268,6715340009791994380304),(1269,9224480046622218576019),(1270,1031443076219043973),(1271,6491004971315210977273829407555616),(1272,4611978782642287149085),(1273,138553766936629),(1274,12987016787982039646225),(1275,98966516178965),(1276,14647012050793696116740),(1277,188022998622230),(1278,63475173286816934754680979),(1279,1261030437799772177),(1280,138553766936661),(1281,98967321485352),(1282,1080949679992774677),(1283,131953475846229),(1284,15302295637),(1285,105565196558400),(1286,14647012062339642089476),(1287,64383048328718116948459667),(1288,3579091732649453477926),(1289,1265547233580154912),(1290,105563586043937),(1291,2398324448454615752712),(1292,2287643984012358369288),(1293,116560447381558),(1294,13208364209916567019561),(1295,138550747037781),(1296,138550747037760),(1297,170427993604127),(1298,391851654179504150),(1299,170980568391702),(1300,11806208974137992675345),(1301,31433842382079912250097672),(1302,1157563657733275761),(1303,14130714927699797540912),(1304,9445746397715736289437),(1305,140753663484120),(1306,1040450275608289427),(1307,1585320401457348637),(1308,4169459615997977411632),(1309,11806479192865823260701),(1310,1261038134985228295),(1311,170430141227046),(1312,4169450606599027941417),(1313,8560320698774472663204),(1314,2398355979149565394952),(1315,2398346971950310670356),(1316,1139548160853377249),(1317,1044961022799618212),(1318,8707908163813707849909),(1319,8560262142083107954821),(1320,1441220604597764125),(1321,210012559908895),(1322,819740899793092629),(1323,62870636662092569238446216),(1324,210014305050718),(1325,3137895),(1326,127008962560166),(1327,74357239914028594649227462),(1328,9076811514592278274246),(1329,9076770979995400192147),(1330,972895730301067411),(1331,34156213174255431560249392),(1332,210012559826975),(1333,436896996302045206),(1334,13577312604388730921008),(1335,4058752127208505458726),(1336,1153045214162165920),(1337,15772491888),(1338,77380587588820236334948500),(1339,77379554463065167451390111),(1340,9445746396066469306528),(1341,71937838568131166416920721),(1342,75564874335441879278280861),(1343,47832447049750),(1344,6936818032816711508116),(1345,9445872513900143747260),(1346,1080990368634101844),(1347,1612350795985772582),(1348,9076843046387410083975),(1349,77380587521266241387331744),(1350,8301827554674377605256),(1351,8560329700476370092167),(1352,1062977070778040533),(1353,1080943079768596521),(1354,53332152868902),(1355,8855301925678172479529),(1356,9445872513899606876357),(1357,1130533264211607716),(1358,9445872506202756776100),(1359,210012559884319),(1360,292764214899236872),(1361,13208377720715449131049),(1362,1153060609606951141),(1363,210013231210558),(1364,123314603042287727034376258),(1365,64079746868077093224218708),(1366,8892375604549394137252),(1367,9261373529272213880982),(1368,118759403331619),(1370,29058588703),(1371,1261025489796005893),(1372,1069614349934332331267163815968),(1373,11806425149670160670752),(1374,1657386792460812336),(1375,1333122667527872547),(1376,1139531116677685405),(1377,3023129),(1378,968373436358566035),(1379,7342560826347343609896),(1380,140754468438203),(1381,14093821435703349223455),(1382,436900847075967008),(1383,436899197338763296),(1384,170428463505427),(1386,1720435537305067551),(1388,14295908485),(1389,7969930302377627287687),(1390,972894631594729629),(1391,122406174359337265258348548),(1392,981897982156210240),(1393,7674638256169058181253),(1394,12987016787981905797152),(1396,1108007568553975958),(1397,8560262141533486194824),(1398,170428463505439),(1399,20804198431),(1400,140752992379096),(1401,7969961827575153287318),(1402,1333122667058061320),(1403,1261054627659644933),(1404,25637544030),(1405,9445872479811256221844),(1406,9445872482560035291284),(1407,9076870068535266394327),(1408,118211795779732),(1409,1720568578212225056),(1410,108312969494662),(1411,279807698175895011507852148768),(1412,8634103167071704154212),(1413,10920940921525859852293),(1415,76170185763930494244798588),(1416,15680200863405396246536),(1417,31433842382078812738453512),(1418,74356870862035935812698271),(1419,972895727683428447),(1420,70730204196258027511496836),(1421,70126110225840184721735812),(1422,8892375604550803300525),(1423,122105418783587037975224354),(1424,74357830281905344559374511),(1425,981902380337037398),(1426,972895731106373767),(1427,972894631594729619),(1428,1950094376940568608),(1429,423374103261970464),(1431,227053312335894),(1432,176475777458198),(1433,2398355982998929932310),(1434,1062977070912282788),(1435,77380144655278989489987729),(1436,129757876101316),(1437,6752265023136403062824),(1439,14430150861),(1440,170980568129567),(1441,9076770979996407218326),(1442,9445872508951535780027),(1443,138553766740053),(1444,7859128219301800099880),(1445,9335137996364537782321),(1446,105565263495222),(1447,70730204155725630730969234),(1448,1724939137402593318),(1449,170428664832022),(1450,227053513662486),(1451,154485746229270),(1452,130857387728993),(1453,14942340134597927993410),(1454,14610298741271156064322),(1455,27716862014),(1456,188022797295671),(1457,31434469634430462828249096),(1458,15369691349),(1459,14430150852),(1461,1445708813008863264),(1462,8228216242957416915008),(1464,1044962121573073092),(1465,12987070831177568526368),(1466,125354795245596),(1468,4624854909797813294788254985568404),(1469,125356540076086),(1470,125358554136630),(1471,125908578640082),(1472,125909182619858),(1473,77380587588825184338616468),(1474,9445818463007429894320),(1475,24092983358),(1476,9445818456959444779168),(1477,5132058759699407531524040141357188),(1478,188022327394359),(1479,9224480049372071608498),(1480,609136625549358428175966994566),(1481,16913358949),(1483,118761551708293),(1484,188022998622275),(1489,1585329197751713809),(1490,8892375597402702774408),(1492,140754468626620),(1493,1013431976446140576),(1494,1261037034869596182),(1495,1261061226339942420),(1496,1441187619047702557),(1497,123709354033300),(1498,1013428677843869831),(1499,1013431976446238880),(1500,1441187619047702559),(1501,3210116313280386695197),(1502,1544788004341030967),(1505,127008961847393),(1507,125908578640020),(1509,11806353092075787296797),(1510,9076870068535266394319),(1511,1135039063399170189),(1512,1044962122512498852),(1514,9445872495206566863053),(1519,1153060609606557853),(1520,8744788132365077880980),(1521,1031443076219551892),(1522,8560329700476840345736),(1526,118761685950597)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695528,get4 s2695528 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695528 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125c3e88a950f99 0xb9c3dc8ab1093e 0x272423c4a958386 0x239c0798ab18d86) (w 0x2b4e2fd87b49567 0x2b5e362874511ad 0x1f9a573c8e914a5 0x2b9c3654b0d8bf6)) (q (w 0x2cb62fb87d495cf 0x2cb229ec53d0a65 0xa3c5224b2d8ab2 0x55c0494a4580b6) (w 0x123c1414157812e 0x2cf626284788507 0x4825b4c4cf0c69 0x70c49d4b6f80b6))) (q (q (w 0x1b0438c85329277 0x2e562b987e296ef 0x15340e185330b52 0x4c00b81be9737) (w 0x154c3f14b9d801a 0x180c54187d9173f 0x2a5430c87d50bc2 0x153417787b1093e)) (q (w 0x16445cf4ba18c82 0x178c30185250fb2 0x127c54a86190faa 0x2e8416282ef0f62) (w 0x2d8a54ac6410a9a 0x1ec454a81c10386 0x1ee417687bd05de 0x2eec3b64a9585ce)))) (q (q (q (w 0x144440687cd030e 0x1f242f086050752 0x1144384861907be 0x14402d874b093e) (w 0x1ee417787b1152a 0x1ef2384c64105ce 0x1ee438482ed0a7e 0xbbc3d8470985ce)) (q (w 0x1b1416b47098e12 0x2d8e4f18478952b 0x3bc38489fb0fa1 0x1b0c4e482e70f72) (w 0x1ee40e180ef05ae 0xbf43e64b9f85ce 0x78c32c4b9f973e 0x158c5cd87d883c7))) (q (q (w 0x3bc16b86c10e32 0xb9c3dc8b9f0386 0xbb42b681f29737 0xbbc3d88b9f1736) (w 0x26720f9c7090fa2 0x144c57f4b9b8bde 0x2e7e087853295ff 0x70c46b85a916a1)) (q (w 0xa440d1893a96a3 0x18fc3f182ef0f62 0xd440f987090fa2 0x7ca384c2e70f72) (w 0x1c243de41f38c86 0xc1c3ea41f383e6 0x1f74596861913c2 0x18140f987e705ce))))) (q (q (q (q (w 0x2d42384c49505de 0x192c3f183510aa6 0xbbc3d882e70f72 0x2e5249dc2ed0f7a) (w 0x1862596cabf0522 0x1c243ec893b0a7e 0x181417387b9092a 0xbb43de82ef0f62)) (q (w 0x1c260f98a2c8a7f 0x14d402883a90f11 0x1a8438c874b0442 0x26344c586c1051e) (w 0x70c30c87090fc6 0x15b40d186050382 0x1f4423a81f30992 0x1ec417687bd0a7e))) (q (q (w 0x125c17387b905de 0x2b1457181be8e13 0x1db449481a708a6 0xa3c18f84c50e96) (w 0x26443c789b704fe 0x125c4ea83511316 0x70c38485530fc6 0xbbc3d882e70f72)) (q (w 0x1f440d181f30fce 0x1c2617687bd0a7e 0x26341a889b50c6d 0x1e2617387b90386) (w 0x1c243ec8b590b4e 0x1ef429f87d10992 0x7cc17782ed0f62 0x13b45ce44c988ea)))) (q (q (q (w 0x296229fc7dd09d6 0x1ec5464709898a 0x1343a5820d130e 0x1504028805b030e) (w 0x169c10e898b0a86 0x29a43c482910f1e 0x1f543ec87e30a26 0x278449d864b0c1e)) (q (w 0x1ef417787b10382 0x1d1436086a105da 0x1f3407782d70d8a 0x70c17387b90992) (w 0x26741648be28e97 0x24ba3c4c5510faa 0x14d457a83a900a2 0x1f6446b87e30f12))) (q (q (w 0x21942f185e50c06 0xd442fc87c90936 0xbbc3d881f30fce 0x1c6435082ed0f7a) (w 0xb5c36287450d82 0x1ee426487cd01de 0x7ce3a581c305ce 0x1a840f9854d1659)) (q (w 0x1ef407782d70d82 0x70c17782ed0f62 0x13243e682e70f72 0x14d60e18a3e83e7) (w 0x18d452c8bc30fb1 0x1e260e18a868e97 0x1ef23eeca950e89 0x1ee40e182ed13a2)))))) (q (q (q (q (q (w 0x13243e684cf05ce 0x27420f9c1f30fa2 0x289c29a44c9899e 0x7cc569492f81de) (w 0x240e481874a9277 0x148a4f0c40307c1 0x1e243ec4a278806 0x1f6624f86188f13)) (q (w 0x99620482650b41 0x1ed2516c4b715c9 0x14d251fc1f30c02 0x2c415f86b1118e) (w 0x18b423687b90616 0x21942f085e50c0e 0x1ed40e086410936 0x1f9c51f87c903e6))) (q (q (w 0x24bc3dc41c19276 0x14d60e087d105d2 0x70c30384c90f71 0x14d43de81c10fa2) (w 0x29a62ff87d48993 0x28fc3e484c91225 0x7cc2ff87b48993 0x28fc24e87c8951b)) (q (w 0x1d2e474874a952b 0x133c31f89030fc5 0x1f4449d87e70992 0x8434249038382) (w 0x11cc23583e105d6 0x17144c583990f72 0x70c48184fd085a 0x1f8c51f87c903e6)))) (q (q (q (w 0x1f9c26484cf0c7e 0x14d43de81a31276 0x240e54a81c10fa2 0x1ee44c585c51421) (w 0x1f542aa87b105d6 0x18fc3f181c31206 0x24ec3f384c9099e 0x1f4429a87bd0346)) (q (w 0x1d2c34d49038382 0xa445468abf0faa 0x24bc3dc82eb0f62 0x1f8c29a87bd1206) (w 0x1f9c26484cf0c7e 0x7060e087d11276 0x1c6a264c1c313a1 0x15bc53445358cd6))) (q (q (w 0x7062b681c08adf 0x7060e08a8d0fa9 0x295a3a5c56d0fa9 0x106c2884297852e) (w 0x24be1aa836c9207 0x274622784990a21 0x2c3252bc42d09f9 0x2a360f987b50c7e)) (q (w 0x2a344ed856714d1 0x28fc3e481f30f6a 0x1d2a51fc1c10f9a 0x7043e689db0bfe) (w 0x2c323a5c1f30f6a 0x7cc3da874b0c86 0x1f542ac87888e97 0x7043e689db0bfe))))) (q (q (q (q (w 0x1ed455f869b12d6 0x28fc3f1829103e6 0x40c29f8ae88f13 0x2cfc1b883550f1e) (w 0x1e2432087d10346 0x181455f86a10da2 0x7cc17981c10f9a 0x28fc3f18291042a)) (q (w 0x1d2c3de893b0fce 0x155422687d48a7f 0x124451f87e30a7e 0x137a226c1c10f9a) (w 0x32426481bf098a 0xc5c3b688e1172e 0x19043e881a31322 0x1ed40e1893b0fce))) (q (q (w 0x1ee44ed845903e6 0xbc43de849105d6 0x11343d881c10f9a 0x1ed422687b10ade) (w 0x18043e441bf83e6 0x6fe0f987b5037e 0x17642ef841d0b7d 0x165c22485de8383)) (q (w 0x7ce52d8a588387 0x5ba204c409179d 0x124c5da416f88b2 0x132624c897e889b) (w 0xcfa29fc4990fe5 0x18143bd433f8c06 0x1d2e3018b8e8adf 0x9ba3b6c5531545)))) (q (q (q (w 0x15ec07b426f87e2 0x4960ca812481ef 0x36a3bdc19f1489 0x152206cc0d90012) (w 0x287206dc5450bc6 0x117459345458aa2 0x9762b3825c8a93 0xf9a3c4c09f14c5)) (q (w 0x2b7a3c7c4b1096e 0x2f8205cc1bf0172 0x18b43188afb0bd6 0x2d3a3d8c0d1067a) (w 0x17742db87b5802e 0x1684118822d07a6 0x934017840503d2 0x714130846d08e2))) (q (q (w 0x16142f5861d0c36 0xcf43578afb0c62 0x9940b3422d81a2 0x177a3dcc6310463) (w 0xb5a153c599054e 0x77c3f787bd83ea 0x164459c852b108a 0x119c2fe838f1086)) (q (w 0x1bd448686fd0d8a 0xe3e41080ef08f2 0x6842ee829f0ea9 0x10ec126811b0b6e) (w 0x18743188ae10b32 0x1abc4ad833d0c36 0x1efc1c784bb0eee 0x11e437e86811092))))))) (q (q (q (q (q (q (w 0x3bc24f8841099e 0x20fc2b982e71042 0x50214fc8fb092e 0x5940b380090356) (w 0x1aba004c25f03d2 0x252439b41418c36 0x2524116883d0c7e 0x18c20b2c33d0c7e)) (q (w 0x3bc5a6425f880a 0x18fc2b9870a871f 0x1c2e22885108deb 0x142239bc0ef13c5) (w 0x133c42087c9889e 0xa7c39b8479098a 0x5943bb80bd03ea 0x208407782ef0fde))) (q (q (w 0x1bd441e863f05ce 0xa7e14f86188e6f 0x2f439b88450c06 0x5943bb86f5107a) (w 0xa7a39bc63f0ae6 0x2f439b883f0c0a 0x5943bb86f5107a 0x11ea0b2c63f0ae6)) (q (w 0x236c08d429f81c6 0x1cde17a82d28deb 0x14223e6c89f1611 0x11e23e8c44f0932) (w 0xeac19d47d581c6 0x6fc23c847701c6 0x1afe06986be8677 0x1f8e07984dd08f1)))) (q (q (q (w 0x14323f3c5a704f9 0x123423547f39206 0x173412980f691b7 0x241452c40f78b8e) (w 0xd44598836a8b8f 0xfc02184829207 0x18241dc8a60920b 0xd6c07982d89277)) (q (w 0x1d5e1cd875692ff 0xec226cc4d90c69 0xff427c49e38dbe 0x18fc30c43fd89fa) (w 0x6fc3294a1d8c0a 0x197e0df865e8ca7 0x19724fcc1bf13f1 0x6fc356465d837e))) (q (q (w 0x1d60df80748d5b 0x1aa2332c1bf0cc9 0x6fc00246a9837e 0x253e0df894e800b) (w 0x8f251fc1bf163d 0x6fc06f423d837e 0x10560df841481bf 0x2ee20dfc1bf1419)) (q (w 0x3243704a0d86aa 0x21fc31f887c948b 0x16ac2d788a894c7 0x1aae35586fe8b5f) (w 0x1d1237fc55b15fd 0xd543318a699652 0x153c5374663832a 0x194c3374a6f8b52))))) (q (q (q (q (w 0x3bc37a466f80ba 0x4c3994a8d817a 0x2a5644a8017001a 0x18a2551c65f07cd) (w 0x2ec3be4abf8bda 0x71c45c4ad38186 0x2b7e07486f49173 0x91c1a04ae38322)) (q (w 0xf142a34341847e 0x1b8a572c609040a 0xf6a57ac4cd098e 0x2bfe1cd84730042) (w 0xc262f485f10611 0x18dc10f89bf0e7d 0x2c262d4855303ea 0x2c362bf85850c55))) (q (q (w 0x150258fc1d50449 0x160c2c08543009a 0x1b8c36b83b0964f 0x2ca60fa82d28763) (w 0x235a469c1f511a5 0x15fc5484b2d91d2 0x15b42924a918b06 0x160c2bf821f039a)) (q (w 0x2d36340811c9663 0x2c325a7c5ff1035 0x17ec4594b0d8c86 0xbb4586881b16a3) (w 0x3bc336437786ee 0x2e5602d8222961b 0x22ca4f1c65f13c5 0x180440d4b9d8c5e)))) (q (q (q (w 0x149443685229743 0x160c2bf8243174f 0x2ee6024820c976b 0x225432584550bad) (w 0x160c2bf8581067e 0x12c02383009777 0xab45dd82ae808f 0x2eee1bb82490486)) (q (w 0xe22250c0ef0941 0x1282016c02d0142 0x2ef423e40a18346 0x2ed444f447d899e) (w 0xabc2af8bba8943 0x2eee1bb82490486 0x180c2b282290a85 0x8a65dd85830b02))) (q (q (w 0xdc246dc45911b5 0x2e725ddc3550322 0x15fc2c2830b0632 0x2efe1778ba0973b) (w 0x17d415c80a311c1 0x3bc444860508b2 0x161440d8b9d1206 0x20cc13f85830496)) (q (w 0x21ec17783771092 0x19d2125c2eb177e 0x186432588950142 0x90c157827f05e6) (w 0xddc42482cd0492 0x133c50842b99002 0x175c2168455112a 0x2846302860f1112)))))) (q (q (q (q (q (w 0xab42bf85810572 0x7d41248243055e 0xddc4248229114e 0x160450842b99002) (w 0xeec4914a118afe 0x28444484610716 0x18642fa864b112a 0x2ed401782c11422)) (q (w 0x7d415c85230a4a 0x160c2bf87e10b0a 0x8a4453884904fe 0x90c15782ad1002) (w 0x2d42114c24906ee 0xddc12182af0c7e 0xb9c30c881b0492 0x92c11488330c0e))) (q (q (w 0xae62ff889e8453 0x160430a84530bad 0x90c15782ad0afe 0x92c114824906ee) (w 0xd1406e82e48453 0x1f860d183708497 0x29ca508c2e7169d 0x92412182af0b82)) (q (w 0x8a411a822906ee 0x4de02681368453 0xdca11ac49910b1 0x15fc2924243857a) (w 0x284425042bd8b06 0x8321bbc2e705d6 0x12863018543164e 0x15fc2c286291165)))) (q (q (q (w 0x9242c084a09423 0x17ec40d42498b06 0x2482539c2ed0943 0xbbc250497d92fa) (w 0x3bc33a4b279422 0x231c4df82d91662 0x68c1b886cb0d9e 0x73415e4b318522)) (q (w 0x7d43928b09113e 0x20041248291114e 0x29cc4248351164e 0x8a42ec88af1422) (w 0xddc419857f0b02 0x190c53988b28453 0xae440d43778452 0xd44412863a8573))) (q (q (w 0xae22ecc4cf01de 0x20cc17382b99522 0xcfc45385a90bb2 0x18fc45785830b02) (w 0x190444a83771092 0xaf433a47258452 0x225417782c11002 0x222422c85f50c82)) (q (w 0x183c2c185850e4a 0x2cc215cc2b90452 0xbbc40081f50aa6 0xcfc453863f115e) (w 0x160c2c08641112a 0xddc424822906a2 0x1c9615c887b1742 0x30c44f88b711fd))))) (q (q (q (q (w 0xbac40d8801176a 0x21ec392883305ce 0x225445781a30572 0x15fc2c286410c7e) (w 0xae61bb88490452 0x14bc4db47259726 0xd442ec84cf08fa 0x2c5c3a0452f81de)) (q (w 0x11843d5887b160a 0x7d444489d508b2 0x20cc40085f50a5e 0x161417382ef0582) (w 0x185430783771092 0x229c15c88b30452 0x160c2918581067e 0x1c9444f82bd0afe))) (q (q (w 0xb0615c88b30942 0xd4445382911611 0xbbc41982491002 0x22bc1bb884905ce) (w 0x8a416088950c96 0x1c9444f82bd039a 0x8a615c88b30942 0x2962124cb6b06e5)) (q (w 0x209449542b992c2 0x230a15ec35101de 0x227a160c2290c26 0xb045c943778ada) (w 0x235c4b0836a8583 0x8a416083768943 0xb060df86a88453 0x142a1bbc4cf07c5)))) (q (q (q (w 0x28fa1f1c4e7091a 0x3e4507457f8cba 0x46a2c0c45d056a 0x11442854583837e) (w 0x183e148836a8b0b 0x13e427e84b31551 0x38c076865e8967 0xc74146836a8e4b)) (q (w 0x1eae55484fc8e83 0x2d82400c8e914b1 0x130451b481b918a 0x3bc01a82d69067) (w 0xd4c1a586ac9093 0x222606789ec90f7 0xb6229bc1ef0a6d 0x10bc3c7489583de))) (q (q (w 0x229e46289fa913f 0x22be02a80ed0239 0x13f4459c9ab08ed 0x81c2da80da916f) (w 0xa632280289187 0x25862c885690bbd 0xafa4d5c20b0a8d 0x18e24dbc1cf062a)) (q (w 0x73c0ec49ed86ae 0x1e402741d983aa 0xbd617a8638941f 0x28460e78321057d) (w 0x148a51bc5e90a45 0x3c416a4a738aae 0x2a462ce81e681e3 0x932539c51314e5)))))))) (q (q (q (q (q (q (q (w 0x8a41ae424d8452 0xcb6114832c86bb 0xc924dec2291379 0x8a44ec43258452) (w 0xc9e114832693b3 0x32195c2290655 0x8a4377400d8452 0xa8e11482a28ddf)) (q (w 0x5a009c2290025 0x8a40d640178452 0xa76114829c835b 0xe0a584c2291631) (w 0x8a418343838452 0x236611488d8860f 0x1ed2468c22911a1 0x8a445c47b58452))) (q (q (w 0x22e6006873c8453 0x1cb21a6c34d0d59 0x1c0a58bc00d002e 0x23640068b19802e) (w 0x1cc2593c4430872 0x2cc600680170026 0x2d3e42581a90f15 0x22e600b80131171)) (q (w 0x15ac0ee85950a49 0x2d8619c85c896a3 0x2dae00680170dc1 0xc25c9c0c3100d) (w 0x15745e84b9d80da 0x340098b189743 0xc3418a86ac9633 0x2efe18f8770976b)))) (q (q (q (w 0x143a5e0c0c31025 0xa841264bc588a2 0x15dc11c82998532 0x2f26098824c8543) (w 0xcb40b3816100de 0xd8c1b0824c979f 0x7fc03f804e86c3 0x113c2bb85dc80ff)) (q (w 0xd8e0098b6a83ff 0x93258bc013162d 0x10341f34a819502 0x13f438e83fd0e4a) (w 0xe1426781110182 0x2f4630e824c96d7 0x2f4e05b80c10cbd 0x2f5e27184e91171))) (q (q (w 0x6061b081810499 0x15ac51bc591146d 0xa741bf4bd9954a 0x2f76199854297b7) (w 0x1e02393c7270b99 0x3b432e4be1817a 0x11e45b5847697cf 0x205a5b5c9c9122e)) (q (w 0x2fa652c86351786 0x150a0eec1dd0cb1 0x199c5c646598b6a 0x2fae267897a8ccf) (w 0x2ef62678bbd08f1 0x15ac2924bef81de 0x16741264bf18b22 0x2fd636a872a97e7))))) (q (q (q (q (w 0x5725a6cb4d0df9 0x17e441b4bf78d8a 0x2fee50988d497f3 0x2ff61d681fb05b5) (w 0x24025ffc5f91131 0x2406266842f0756 0x207a600c5fd111d 0x17f440a4c038bf2)) (q (w 0x3bc5de8808980b 0x47a604c807180f 0x6644664a139426 0x302e26282bc919b) (w 0x2332606c0511431 0x1904518877313ee 0x1e5426285f9103e 0x3bc24f88ed11d6))) (q (q (w 0xbc440482eb100e 0x201c1a882ef1026 0xbbc178880905d6 0xbc40778809177a) (w 0x233617582ef100e 0x8a612682290cb1 0xf1a32cc6011199 0x23361ee83e10832)) (q (w 0x15c40f0839d0a55 0x303e2f1852691db 0x246627f891906e5 0x13fa608cb870a65) (w 0x1442609c1a1086a 0x127c5c444498892 0x6441a788ce9713 0x305e2688ae2982b)))) (q (q (q (w 0x30661d683ab1545 0xdc260dc4350b99 0x246c60ec1a5052a 0x258a48dc435034a) (w 0xd1c1a64285850a 0x307e1aa8954869b 0x2b8a0a3c149028d 0x6944fa414989ba)) (q (w 0x10d414a872715c7 0x2fc40e183a69843 0x115c1ec822f0466 0x1f920e1c44f10b2) (w 0xcfa42cc1c517e2 0x74c0ec4af995f2 0x2fc62f08a8283b3 0x15040f783a91449))) (q (q (w 0x10a41804a258a86 0x2972611c5b9084a 0x9e4612c27b1332 0x20b2613c5bd04ee) (w 0x15b46024c298ada 0x309e6118c269857 0x2bb24ffc1a113fd 0x6b41bf8795068a)) (q (w 0x114c2ed85b5064e 0x1a044ff87510556 0x3bc23c86fd0d8a 0x133c32187b7100e) (w 0x196450186010ac6 0x2fa46024327940e 0x3bc23c89c90e86 0x133c1938601100e)))))) (q (q (q (q (q (w 0x1d42193c2ed05d2 0x1bf40d9868113fe 0x3bc54684790ee6 0xc9c3008187100e) (w 0x196417682e91406 0x6845b74327899e 0x281e22985de8bb7 0x6844fa88bb0bb5)) (q (w 0x3bc0fa8b62951b 0x133c1768817100e 0x2dbc17687ea96df 0x1964193860105d2) (w 0x2d365a68478864f 0x2dbe1d481ef14b9 0x204a616c5630fb1 0xbb46154c2f85da))) (q (q (w 0x190c617849f0c32 0x21b2618c3270c02 0x2a0c2918525066a 0x30ce2718b1690db) (w 0x3a426e81890de9 0x29c45eb8baa8313 0x2eae0d8849f0c86 0x29fc3ca4c358f2a)) (q (w 0x29fe07782ed1756 0x30ba61bc2ed102d 0xbb44034a7f94fe 0xc9c618860714fe) (w 0xba440343278c02 0x15b43ec4a7f85da 0x18d45e188448fb3 0x11e44e4874314b2)))) (q (q (q (w 0x1f644204bc3899e 0x212c2fe88431786 0xc9c300880902ca 0xc9c3008809071e) (w 0x1542178414985f 0x25ec27e8a2d0e3a 0x1bf434080c1023e 0x133c23c88c50e0a)) (q (w 0x17f45e188428dfb 0x180440481651096 0xe3c61788f5064e 0xe3e19386011012) (w 0x2114535c1f514d5 0x3bc32c87ef0c06 0xc9c1c786071042 0x16c1948b109787))) (q (q (w 0x6bc08d87550cfa 0x12a42574329830e 0x21ac5388ae109c6 0x6243cc849f0652) (w 0x5943578777017a 0x23d442086011012 0x20840fa80ef1786 0x17943018607108a)) (q (w 0xc9c3f7838f0bc2 0x16cc06d41898cb2 0xca61da8854864f 0x602254ca7d0499) (w 0x81c6124181884a 0x1abc0c085bc8d5f 0x19c14b418186c2 0x1abe24f882a852f))))) (q (q (q (q (w 0x282e3f782ef1415 0x30da588c601102d 0x21b25e1c6030c02 0x180440a881d11e6) (w 0x17842a686210aa6 0xbb45e186430bc6 0xbb41788a0305e2 0x21b61c781890bfa)) (q (w 0x154c17981651095 0x21140c48a0b042a 0xe3c303886d0c06 0x5960b288088313) (w 0x149a1c7c27b1331 0x149a436c5231522 0x119a479c39d03ca 0x1242a3401f803e))) (q (q (w 0x1ed421d85de88cf 0x148c30d829d072a 0x2a0c5a285e90a4a 0x7845d0429d8b22) (w 0x1d1452c4a03873a 0x2a465ee85469417 0x1bba5d0c4cf11d5 0x81c254429b8536)) (q (w 0x151a254c60b05ca 0xb7434a824d071e 0xac0f5438f8566 0x1bbe0778ba08d2b) (w 0xb5a14ec5690539 0x113c4b04ba196ee 0x2f0e1ae8bda92c3 0xc9a359c6b3057d)))) (q (q (q (w 0xe544e14327876a 0x16cc1fb824c9387 0x186c30e833f0b6a 0x2f6e2cb85990bd2) (w 0x932254c3610951 0x2c843188c258b32 0x30be31685e90c3a 0x177a5e6c5b31799)) (q (w 0x2e9c29283d304b2 0x1e021e9c5670a46 0x1c0f34c318332 0x282612e8a08986f) (w 0x2cd261cc61b0c5d 0x17a457c4b358aae 0x18c42c38a3895f3 0x30b63018c2c9473))) (q (q (w 0x10e461dc4e90a11 0xd842f8838e987b 0x189410388d0871f 0xe3e1c784a905ca) (w 0x12a602d819f1625 0x18a2468c61d17e5 0x1545a64bf38b36 0x181c1794b4d81da)) (q (w 0x26d44aa4c3f8fb2 0x2d62594cb291883 0x19943d54c43984e 0x16a45ac882e8f57) (w 0x1c9444f4c458b4e 0x46c57b84f909fa 0x1b3c369867b122e 0x311e02a811e913f))))))) (q (q (q (q (q (q (w 0x1dcc2ce81a70301 0x169c10b84bb0c62 0x13d43db847516b2 0x154c51c4181899e) (w 0x20540c0885d102e 0x3741b9830b0bfa 0x1bd444f87950ea2 0x30240d18149151a)) (q (w 0xa44405881906ce 0x6062678189103a 0x874112855303f9 0xd4c34c887b04aa) (w 0x44c1b883730cba 0x1bf436986a301da 0x2dac05080b70182 0x62414886210346))) (q (q (w 0x20640c086a3899e 0x2f5a0c0c81d1016 0x301237ec50d14e2 0x204c0c48367187e) (w 0x18043f58a090302 0x69c127838e8303 0x188425d8773047a 0xc2c40988190f6e)) (q (w 0x169c5ac8814871f 0x158c1c782170bfa 0x190440984cf08ea 0x231419d438f8c0e) (w 0x1724589872300b2 0x8f611e825704aa 0x154c25d84b70962 0xe3c42e8817042e)))) (q (q (q (w 0xdcc1a2834b06a6 0x1e543a880dd06e2 0x2a345a686f5113e 0x188460481a30292) (w 0xa44405881906ce 0x204c267881d0312 0x202c40c86a30c82 0x6043208813103a)) (q (w 0x60650486010fd6 0x20ea19dc66b136d 0x2344318438f8806 0x18a2468c32d0c5a) (w 0x1cec55e438f871e 0xa1c5da473b8afa 0x111c038840a9413 0x249a5b5c59b072a))) (q (q (w 0x66447f41a5834a 0x24ee249893a924f 0x2fb237fc6090dfd 0x15841934bed891a) (w 0xf8e0d583e2864f 0x2e2242cc1cb10b1 0x19144b04b898c96 0x2c863058b2092c3)) (q (w 0x278a5e6c5611799 0x157c5ed49e3870a 0xec61c283b097b7 0x3052602c3851831) (w 0x3d45fe4c1581ce 0x1d60c5807481eb 0x8b20c5c6450385 0x15dc0c541c38f62))))) (q (q (q (q (w 0x8b63208c2c8317 0x269427e840d13c5 0x1a0437b891715ee 0x133c3a2873f0e86) (w 0x2ff62fe889a8f63 0x27a260cc2e70301 0x18fc41a8c43151a 0x85c25d86570eea)) (q (w 0x17f44168b590b4e 0x37407187b115f2 0x305c5a686f50f2e 0x8b441584cf0346) (w 0xd9c23a852d0ac6 0x18fc4a446578312 0xd4c11e47b1867a 0xdcc25b84b10696))) (q (q (w 0x16a444f821712c6 0x1ec441a85530522 0x20b45a686210286 0x133c00181a30bfa) (w 0x8f615d88310312 0x16442eb84530ea5 0x1a0441a85db0c7e 0x85c38885a7188a)) (q (w 0x8f43ba84bb0ece 0x68c2fe8c29105a 0x6242678657105e 0x30f45458b16847b) (w 0x1d9e19e81ab0282 0x1ec661e8c330a11 0x227e2c88a4d1505 0x1494368858716c1)))) (q (q (q (w 0x18b418582c506e6 0x20d42a982910b52 0x1f642f085e3113e 0x1dd40cc8b7b0ada) (w 0x6240a487970ece 0x8f441586af0c82 0x300211ec657105e 0x6240778bbd045a)) (q (w 0x186c1ca87b4858b 0x227c5e68b39166a 0x158c301863f0b22 0x12461346578a26) (w 0xed445f8a5d1722 0x1d9e28985630c06 0x1e452e804902fd 0x4cc09a83f3077a))) (q (q (w 0x69c3b38a950c36 0x1d9e11687d316d6 0x1d9c3c0819917f5 0x23ac148875f098a) (w 0x23cc32b88970ef6 0x8b43d182c50a26 0xd441b384750ac6 0x8f40778bbd0292)) (q (w 0x2ef460042c58312 0x1314475465781de 0xd443d38a310f6b 0x61c38b49e98312) (w 0x19fc4e488d508f2 0x27a40fa82d90d86 0x6240a480ef06a2 0x13145e287468e2f)))))) (q (q (q (q (q (w 0x11e40c3819f0332 0x1b0c33f89c911aa 0x1c5c5fe81f505b2 0xd4432b849f0c82) (w 0x93232bc0ef0312 0x1c5e2ef85d704e2 0x114c153833d168a 0x1d7c3c0863f0b22)) (q (w 0x235c0cf8199112e 0x1b1433f874511aa 0x1f4c0fa82d90d86 0x3bc5de83511122) (w 0x2fea153c56d0312 0x1e1445481990522 0x11441ef49e986a2 0x66402883a90e8e))) (q (q (w 0x235408e8b8d033e 0xb64361867f1392 0x203444f89e903ea 0x127c3ec85e10bc6) (w 0x195c2b682a70c82 0x3bc0c48351058a 0x232c46a423d847a 0x1c5a162c199054f)) (q (w 0x195e2f4843b03c6 0x8f60c08c190479 0x1dc238bc5fd0ff5 0x190424f8a31058a) (w 0x2ef447587f9098a 0xb9c3f6835101de 0x8f40c481490f26 0xb9c3f641498302)))) (q (q (q (w 0xb162208362847b 0x18b4318861d1849 0x19640a449e9865a 0x26d426e8c1e8293) (w 0xb9232cc35111ce 0x16f2473c5e10bda 0x1fc1ef80db083e 0x1fe1de8205009e)) (q (w 0x278a488c5691221 0x2e825a6c5ab0b52 0x2f162d48b618aa6 0xd441534bfb83ea) (w 0x10e40064bfd81de 0x3bc1534c178886 0x30963368676854f 0x2dea613cbef162d))) (q (q (w 0x2ef45bd4c3381de 0x1dd2619c1891866 0x310e05e8c3f97de 0x175c0f185b70499) (w 0x2d1432b41e38bd2 0x30cc6138a830b22 0x310c19e895b0282 0x16de2b9863f0312)) (q (w 0x16445418b4503c5 0x50454a843b1802 0x16dc5f0833d12b6 0x268a0f1c5730c7e) (w 0x2fbc3dd45b783ea 0x78e0c481e30fa6 0x20c43f686a31069 0x82452e45d78006))))) (q (q (q (q (w 0x2fbc2eb4657877a 0x1a8e0c481e30baf 0x67c52e81ef1431 0x2a543af83b500b6) (w 0x144c47989c30ece 0x1abc1a883670ff2 0xdac12a81da9347 0x1a5c35086cb043e)) (q (w 0xb6432e86c1118e 0x22440fa855301ea 0x300428b89a301eb 0x11d430b86150282) (w 0x1fe414880030576 0x131437987a3112e 0x1abc077835111d6 0x2f8406080b70312))) (q (q (w 0x60460c81e30d46 0xbc1f041db8292 0xb2c2cc81e90046 0x179c21d8a830c56) (w 0x50430c8c270bc2 0x2c431f857312b6 0x6242eb8c43067a 0x30045f8861883c7)) (q (w 0x7a619e863f0ae6 0x9560fa863d0ed9 0x175e02d819f1425 0x15b428988f30ecd) (w 0x145c2eb875f01ea 0xa443d184c51802 0x7a444b86f311d6 0x30405b835101de)))) (q (q (q (w 0x78c5f087f91056 0x60460c82bb0006 0xd9c0a4847503b6 0x15b41ee40f58312) (w 0x28fc10e41db873a 0x3b4172865d03de 0x220f1c0dd0226 0x18c457d861d04c2)) (q (w 0x1904406833d0282 0x2405e8b748013 0x2f43b840098162 0x3d400481488283) (w 0x17843ec40098302 0x29520f4c641101a 0xdc230bc1e905ce 0x1a843658223022e))) (q (q (w 0x1b0446382910aa6 0x7d444f82d90f16 0x15b43c285e10bc6 0xd44320822d0fb2) (w 0x5040c480bd01de 0x3d40a4861703d2 0x2ca2004c0090302 0x16b44b140f586a2)) (q (w 0xdc449684788283 0x3a40c884dd06aa 0x19ec424811e8303 0x30c60441e9918e) (w 0x16b631f8a328447 0x6241b382eb0445 0x5245e081490012 0x1e540d586fc8313))))))))) (q (q (q (q (q (q (q (q (w 0x2e4c4fb849f0de6 0x240a480c305d6 0x2417781890c82 0x526271850c8013) (w 0x18ea0c4c3bd0711 0x17c42d382e5068a 0xea406e854701b6 0x231447489a508f2)) (q (w 0x932111c4cf0c16 0x18b2195c32b1592 0x182c61746178bd2 0xcb234bc63f0c7b) (w 0x26941d486971186 0x1a8e31f89128d2f 0x1a8c43946af8efa 0xdb4125811a8ecf))) (q (q (w 0x17c411186cb0cee 0xc2c1968b21040e 0x92e30581a30c7a 0x1b9a196c22d0ecd) (w 0x5400580110d46 0x103421b463d8ac2 0x176c1fe84fd0d8e 0x231433f8917134a)) (q (w 0x75415f86b10d6e 0x21d442788790fea 0x18641af849d062e 0x92c35784cf0346) (w 0x17042b0860b0c7a 0x1584305832d0012 0x203a125c63f0012 0x223a196c8750bfe)))) (q (q (q (w 0x17fc3db440d8bfe 0x92c179463d8fae 0x24196424b86ce 0x21ec0a086ac865b) (w 0x1a8e07186f48283 0x33c111820b0dc9 0x1e0c0d382310192 0xc2c18b87a50c5e)) (q (w 0x1b4c57c83731362 0x133c33b867f11d2 0x502118c8a10522 0x22da357c30d062a) (w 0x1b2c36988c5122e 0x197c36f86af06e6 0x48445780590cba 0x2a343b086a30462))) (q (q (w 0x216c44e88a10522 0x68c29684cf0bfe 0x32422e89fc8463 0x182c172820b0dc2) (w 0xccc2a346c79676 0x1d9e36d88b28dbf 0x11e2357ca090d5d 0x1fea3b3c76701da)) (q (w 0x8c611888498bfe 0x258c3658b4d1365 0x216e26781a30fc2 0x1c4c55c83910a31) (w 0x74410f869d0d4a 0xd4c43d81fd0b1a 0x194c34c86d910b6 0x14b402a80590cba))))) (q (q (q (q (w 0x155440588190346 0x5020fec81d0522 0x2be417a89410ece 0x74446288e90672) (w 0x48458986770cfa 0x14b4004830b03fa 0x1a8c14885551032 0x74640e84cf0346)) (q (w 0x13f421789e308ed 0x23144df89171616 0x1b2c36786d301da 0x1a8c0e88373148e) (w 0x20542aa8291099e 0xcb4118881d0fd6 0x74612581a30a5a 0x21ca0fec5ff1141))) (q (q (w 0x19044324231845a 0xbd643a888f0497 0x24305832d8bfe 0x203c12588128723) (w 0x182c00481d10722 0xf4a0e8c99f0ac6 0x144c2d6863f0b22 0x98401587648723)) (q (w 0xe644ce852310da 0x21ec19d874487a7 0x1a8c4b1865d0c6a 0x15414881a3099e) (w 0x13643d5433b80b2 0x25644748711136e 0xd4c33c86770d02 0xcec4b181210696)))) (q (q (q (w 0x21f4148833b899e 0xe441e9884f10f2 0x68c2ac85130012 0xcea1c8cb590b4e) (w 0x8c219dc2910346 0x11de2ac851307a6 0xe460e880090722 0xf4a28cc4410a15)) (q (w 0xe443fa858d8ab2 0xe460e885130012 0x241c8858d101d 0x20f20e8c1d10a26) (w 0x13f21c8c82705d2 0xef45c5458d8e4e 0x116c2a389eb172e 0x1bc457082070c36))) (q (q (w 0x18fc24e841d088e 0x180c2b189130c86 0x194e06486ba840f 0xef407f805f141d) (w 0xba44c446998416 0xba4404469d9306 0x1aee0e8869d100e 0x180c2b189130461)) (q (w 0x13f445d811a8db3 0xe42389c4d101d2 0x1aec289855907a6 0x25420e8c1d10012) (w 0xdfa35dc3a51302 0x7f440e429b8536 0xdb450483708e4f 0x1264385476590f6)))))) (q (q (q (q (q (w 0x144c2ad899c8e17 0x61420d80968ecf 0x35423647ab80fa 0x186c22d89eb172e) (w 0x128e2518aa890db 0x18b2457c2eb03a1 0x244c41348b397b6 0x22de30185650012)) (q (w 0x46c461c8a70ced 0x89c3b38988925b 0x256e1cc89889283 0x10b43a9806707c2) (w 0x267e41a84fd13ea 0x1974329801b0e59 0xc18b86af0eea 0x4f415f49a39062))) (q (q (w 0x14403f89a306e6 0x1b54340866b0242 0x12744a0899f0e22 0x37407480ed0f2e) (w 0x20d42b28009104e 0x1bd426781a30d46 0x68c45b863f099e 0x22bc403882b1042)) (q (w 0x2b9c506407f83a2 0x180c2b2824a827b 0x1fc17588270cd7 0x74417881d10012) (w 0x746146887a80ff 0x22be28981e112a1 0x17b42f98867157d 0xc3c18d86ac8bdb)))) (q (q (q (w 0xdb40e8837290cf 0x74411d8bb483a3 0x1d9632e823b8eca 0x2d5245bc0c90e79) (w 0x3244f2494181de 0x268e301824a933f 0x2972335c66b1079 0x144c51249a597ba)) (q (w 0x17fc31b82f50b4e 0x1b143a286030aca 0x245a98baf06a2 0x9441b949b181de) (w 0x1fa128c315057e 0x1fc0778b571362 0x280c0c48a5c9363 0x17fc5b1884303de))) (q (q (w 0x133c40d41898f7e 0x285432981889037 0x133c40d86770236 0x20f433588fb1082) (w 0x1fc00480ef1362 0x9f45e481828313 0x19da335c41d0836 0xbc40c449b19036)) (q (w 0x27964d88bae8313 0xbc412588091026 0x62440786030aca 0x626004807f01de) (w 0x1fc4fac2cd05e5 0x158c48949fd8312 0x284e30187f51413 0x190c504c6031411))))) (q (q (q (q (w 0xdfc1948a5c951b 0x248416b834503de 0x21d45ac8ab101de 0x158c19b81ad0bfe) (w 0x1f2c3cf875b0efa 0x61c0cd8193151a 0x2408e811b00b6 0x230c267864301de)) (q (w 0x2450986d901de 0x27f4321807f0312 0x203c54689fc80ff 0x2f1a03fc00900fe) (w 0x5c1c341898932 0xe941cf83f70026 0x45c02a8764835b 0x88a08bc0b5017e))) (q (q (w 0x2f9c08f42038406 0x1b2c33b81170476 0x1e0a194c0b5017e 0x4443b248c38bfe) (w 0x1d9605a80bf01da 0x26e2490c0ed188d 0x2ae630d89fd88b6 0x1e0255fc0ef13f5)) (q (w 0x20aa101c7750406 0x2b262b289a305d6 0x2f3a4fdc8c513f6 0x1d4c21681a7052e) (w 0x1b4c48b8ae309fa 0x20d43cb8765099e 0x1eec41888211056 0x3a408882eb0006)))) (q (q (q (w 0x2ec058820313f6 0x80e2b289a305e2 0x11b4329875908e5 0x1974019849d052f) (w 0x208441a81a30476 0xc3dd88310eea 0x80c3658ac905d6 0x2d405f80bb0162)) (q (w 0x16b2101c2f100fe 0x80e101823b893a 0x2410182eb104d 0x126c57888508407) (w 0x90c11247598c82 0x19fc35086d30487 0x278a4d1c11f0cfa 0xe6c23d87330066))) (q (q (w 0x136c24e865308e6 0x1d6405d87810a5a 0x11e405880bf016a 0x754447447b918a) (w 0x136e2a68559044a 0x11dc17a8555163d 0x1b3c4df82f589b6 0x1fc00481130eca)) (q (w 0xa4444988570c06 0x45c17a44778ff2 0x11dc23d86cb0d36 0x225c42087f90522) (w 0x243ac88571126 0x80c301807f0162 0x157c12e832c822f 0x80c3018009022e))))))) (q (q (q (q (q (q (w 0x1e4c25586c6822f 0x73c0f142f58ee2 0x1b3c1a5887b137e 0x1974148876510b6) (w 0x78e05a80ed017e 0x2ec05882970f15 0x78c14b8776865b 0x82c17a8b99065a)) (q (w 0x88c16e82e1038e 0x229c0748563093a 0x2c446288e90afa 0x78e26780bb0c06) (w 0x117422d83f70711 0xed41de839b0726 0x12741ef83e108da 0x144216820b8ac6))) (q (q (w 0x2c40d1811f09fa 0x82a14bc7050cee 0xcfc1c582071512 0x11cc32985ef0736) (w 0x1d5447d856308da 0x1efc3bb87ef13fe 0x180c0588009052e 0x78c33b84cf0176)) (q (w 0x2a240e3838a840f 0xf342f7845d0a8e 0x82c2368473004a 0x963018563093a) (w 0x81c08884fd085a 0x133c05881e30e0a 0x45c101807f05e6 0xba441541118476)))) (q (q (q (w 0x4465468110822f 0x8720f1c0090461 0x1b3c43d89bf039e 0x44c3b2865d10b6) (w 0x88c0f788a701da 0x78c0d183290ac6 0x209c05a80bf0522 0x21f43fa8879109e)) (q (w 0x231434b42078012 0xc2c4f7420b8abe 0x10b44f48c2f0b6a 0x82c365870509fa) (w 0x157c0f184cf0346 0x1df41c882070c7e 0x2408888270f96 0x80c03f80bb0c06))) (q (q (w 0x289420e8a948223 0x11b423985ef0726 0x131455c849d004a 0x27243f187a308f2) (w 0xbc44208b530d86 0x3bc30180b10aca 0xbca101c0bb0f02 0x2410186d90c86)) (q (w 0x2c43ac8111059a 0x16e4378420380fe 0x116c1c9854115c2 0x11b423983c90bde) (w 0x158c30188fb004a 0x241018bbd151a 0x444077807f0162 0x78e0f182038476))))) (q (q (q (q (w 0xa6c19f827911a1 0xcdc32186170f72 0x19dc4ff875b0366 0xbc43fa85631036) (w 0x2c40f18bbd107a 0x1df43e5811101de 0x1fc05d80090406 0xaac4598a0683c7)) (q (w 0xcdc50989ff0eb6 0x206c41e867705e2 0x18fc2af8231177a 0x24101877d03c6) (w 0x444077807f0176 0x126c2d687588223 0xcfc20e88b883c7 0x942f7845b0726))) (q (q (w 0xd7c23684730ac6 0x2440781e31026 0xd2c51f41e38162 0x1fa101c37306da) (w 0x257a03fc11103c6 0x1a94121411181de 0x12fc4a741e38daa 0xa4414a874e840f)) (q (w 0x82c54988028417 0x24603c8090843b 0x4a111c35b1565 0x2f0a118c401083a) (w 0x18b4318861d0b32 0x8944c982be8477 0xa5e22d846c8487 0x19b216ec45b08d5)))) (q (q (q (w 0x309408d42e183ea 0xca605d86f485eb 0x8ea196c0ef0336 0x26c408d423b8352) (w 0x3cc170439181de 0x5f44cb818481e7 0x27fa170c07b0f56 0x116c2fa440181de)) (q (w 0x11de0e481cb07ee 0x11c223dc32d0ee1 0x34009838b01aa 0x166c0d683f7002e) (w 0x12ae17487ec88e3 0x244a26dc2e91059 0x66c1c8457d8ae6 0x16662ff889a8723))) (q (q (w 0x6b230bc6b30241 0x19b65528bd90c36 0x16cc0d6861b1549 0x16ce2c88b591672) (w 0x1784316837913a1 0x1a6e2f5846a8d2f 0x77414c83490499 0x15ac2c885e90c3a)) (q (w 0xd260fa86668533 0x16e410483c30a95 0x14240d884f28787 0x199e21c850889e7) (w 0x27c06a46b38932 0x126422185088d8f 0x9742f48a4c8db3 0x159c2c88aa51292)))))) (q (q (q (q (q (w 0xe3c1bc85108eb3 0xd9c4fa47658c5a 0x1ee626286f48f57 0x92a21fc43f1875) (w 0x23945d947e38bc2 0x2a6416e485b8936 0x147434d48b38c36 0x266a28ec6310c5a)) (q (w 0xe2a472c1ad08e2 0x2fcc009894987ee 0x11ac32988890bd6 0x1f8a472c1ad11ca) (w 0x147624d862d0a3a 0x8ea12ac35b04a9 0x12fc27f423b866e 0xa0614083708fc7))) (q (q (w 0x1edc11d819b0ee5 0xa061a9828092bf 0x18b246ac19b11a9 0x10c43f1469b8d36) (w 0x130e35584c28fc7 0x2ada355c0590e49 0x1644d7499380b2 0x266e4748b02932f)) (q (w 0xdca4f1c8011135 0xd8a4f7c31b0512 0x20024fac447087a 0x12d455449fb899e) (w 0x1362503c4fd09f2 0x10f41ea4a138b52 0x28960778bac87ab 0x28fe05f80b50cbd)))) (q (q (q (w 0x26724d7c9af0cb9 0x341c545718ae2 0x7140e58570949b 0x2a360fa89908ae3) (w 0xf62013c02703cd 0x1eb254cc3e10086 0x1a8a4a2c945187a 0x111400640b5816a)) (q (w 0x6d42c24ab38876 0x18bc4e082ca956f 0x2704202862e9383 0x148629082ca9383) (w 0x3b402a83ad1181 0x11f6077847c875b 0x2702460c3510fd9 0x2b7423985eb0be6))) (q (q (w 0x2706068833d0c2a 0x1682564c2ed00fd 0x12342404ae384be 0xa44092448d88b2) (w 0x16ce31f85b295cf 0x22d257cc5630a81 0x201257dc8990c96 0x138c2854b038bf6)) (q (w 0x14662748518963f 0x226443f853f1145 0x16242aa85c88a7f 0x1504026820c8b13) (w 0x179c53e404d8a86 0x2e041c745e78bc2 0x172a5a2c61b089e 0xd441b885cb97ea))))) (q (q (q (q (w 0x221441485a9052a 0x181c41f888b0eba 0x113c1c787d90c0a 0x18a42c3842d185a) (w 0x172c1b74b4d8c36 0x21f41a882950b52 0x209c41e875b10ee 0x1f642f28607168a)) (q (w 0x24616844f071e 0x18a41858587169a 0x10b40c3861b0c5a 0x14340d781b10a12) (w 0x186c1f6883a86df 0x2d1617185428b97 0x18b422883790375 0x143425781510c36))) (q (q (w 0x186c316850906de 0x5442f287d882a3 0x1424227861b071e 0xdbe4a086ca82a3) (w 0xd921c7c35112f9 0x6443a4494184f2 0x63c3aa497d833e 0x5420c7c97d0f32)) (q (w 0x18c24bec4e10926 0x244084b4d866a 0x108457f4b57901e 0x1cfc0f78b9e95ff) (w 0x2e4e2ff888296eb 0x18c25cfc3b30901 0xcd40134bad86f2 0x166c2058631153a)))) (q (q (q (w 0x9e3248443072a 0x2e7a19ac4e50ccd 0xe2a333c4e50926 0x13943d44a9d88ae) (w 0x2441147a98926 0x17bc2404b9f9646 0x1cf25e0c527181e 0x13840a84bc38c02)) (q (w 0x121c27381069793 0x2c2417486050902 0x2f3e32484931792 0x2f3c5ecc3350025) (w 0x2f3e32484931792 0x1ea424481b1020d 0xe2a5edc01107ee 0xba45ed8bcf17b2))) (q (q (w 0x2f3e32484931792 0xfc1ed837904bd 0x124c3248a710886 0x17ac3b24bd98776) (w 0x9c3028573090e 0xeec2bc84930c92 0x1d962f08aae804f 0xeec3b28953004d)) (q (w 0x1d9431440278926 0x166c013879a92a7 0x124c3248953167e 0x9e5ec83bb0886) (w 0x1b9c0e28afd1785 0x6dc06b802707d6 0x19245e78b3f14e2 0xbc43f640278926)))))))) (q (q (q (q (q (q (q (w 0x5c006802692a7 0x9e24986491792 0x16ae26985ab0c75 0x1a04060801f0241) (w 0x7e383890d0e22 0x7608f801d0235 0x197a383c3510661 0x231c33d8ad1003a)) (q (w 0x1502486c6cb0d9e 0x2abe30185130ab2 0x1a2a57ec1ad08d5 0xe2c240468b81a2) (w 0x192c5194bc38712 0x2f662ff86e4979f 0x2f6e4148009104d 0x163e332871f0b1d))) (q (q (w 0x149a38fc3170cc5 0x67c5144bdd8ab2 0x2f8633a87f69453 0xee40e381cb0a8d) (w 0x19825f3c7cf0c12 0x61c5c446618ace 0x2fce2fb86e497e3 0x2cd24d2c5591349)) (q (w 0x16442944b358b22 0x2672294c1cb038a 0x2fd60e581c50ad2 0x292a604c6010f95) (w 0x14942d181cb038a 0x2cb659686ca9497 0xd543968b150f21 0x2c0e4801506a2)))) (q (q (q (w 0x303e1a281c70022 0x72c0e282411495 0x190c19b825e9497 0x30961ab86369833) (w 0x14c2613c5a90249 0x292a1d7c533075e 0xbbc3d94c2f8ada 0x30ee6178bf29867)) (q (w 0x2c00a85c10c42 0x26746044c438022 0x72c0e287d70ada 0xbf43904c478bfe) (w 0x31264ce87cb0012 0x16414881a31329 0x1b84374835103ea 0xb9c17782ed0e5a))) (q (q (w 0x1f2c0048be70e62 0x2c00a856d133a 0x1fa40e581c50022 0x310e62387b71886) (w 0x282619c6751865 0xbbc39686e10522 0x4400a800b05ce 0x1edc6218c331897)) (q (w 0xbb43df4c33988e 0x30ce62387b71866 0x2c4e0d182911625 0x310e2b1807f17cd) (w 0x4400580151891 0x311e2b681cb038a 0x190c39e85ff0fae 0x44005801505da))))) (q (q (q (q (w 0x30ee61d87e89893 0x2c00a85c11892 0x170461d4c498022 0x30ee008800b002a) (w 0xa5411c80670e99 0x44005801504fe 0x1f82626c1c7038a 0x313249bc2d5126e)) (q (w 0x313614887b30af2 0x312c5f34937926e 0x49a5f3c5631886 0x1f7c3e28aa70b52) (w 0x3ac47483390cbe 0x24dc36586d101c2 0x30cc3e283510fc2 0x30ec5f38731189a))) (q (q (w 0x2c00a8c490dd2 0x235c39841278022 0x1b2c4748c3b17ce 0x543748c4d0fc2) (w 0x197e62480110016 0x1c403e85eb08ed 0x69c04c809708da 0x1d34216876f00a2)) (q (w 0x2c405d89a3093a 0xcec3738c210b1a 0x1f3c0848009099e 0x1b841578c0f0b52) (w 0xb9c17580dd0e7a 0x181c32f834505ca 0x2f9c39881270e5a 0x1ba40d18c3b189a)))) (q (q (q (w 0x5412085c11892 0x71c008800b0392 0x4263ef87c5048a 0x1f6c62186510155) (w 0x12742b886e50a9e 0x4242a682ef09ea 0x2c00885c106ce 0xbbc39e8c09002a)) (q (w 0x49e008800b002a 0x1f6c3eb8be71495 0x49c37085530aaa 0x1704008800b002a) (w 0x311a093c1090a9a 0xcfa157cc2f0c86 0x153c3ed86030dbe 0x49c3df82af0dca))) (q (q (w 0x542e081090a9a 0x72c0e380110016 0x6c453b4109848a 0xabe1ad8b28824f) (w 0x2a4219dc6031349 0x9140e581c70b82 0x56428841c78c06 0x158c0e3447784be)) (q (w 0x1e440d5876e838f 0xdc41b9834f063e 0x311c31e4571830e 0x4243e98c3b0c82) (w 0x18c4571869a8c7b 0x197c163863c8cbf 0x170424d8c4710a2 0x1f4c61d86410482)))))) (q (q (q (q (q (w 0x16a4517465f8212 0xcf431888d70b0e 0x181430c854d0e62 0x1904173872d06a2) (w 0x1f2c0048721092a 0x1b8414881c70cbe 0x1f4c61d863d05de 0x5462486e90212)) (q (w 0xda2084c0110016 0x664165830b1272 0xa44084801901ae 0x1cb4370835103ea) (w 0x197c31e82e705de 0x312437481c70e62 0x4400581c9002a 0xd408e4019838a))) (q (q (w 0x181424a848081af 0x7bc2a587308213 0x1e742738108838f 0x641c583890322) (w 0xda62fc86e68393 0x2a5231ec47f0e89 0xfbc1f981c90346 0xf720e4c01907d6)) (q (w 0xc64198465f80ce 0x1dbe24b8bc28dbf 0xfbc1f984f509e2 0x2be23c8c6050032) (w 0x25d44b187310b4e 0x641c4838d0522 0x1f1417586e08f8b 0x1e4454a8109098a)))) (q (q (q (w 0xe241f9879d06aa 0x641c583eb07de 0x121a3c8c6050392 0xe243c88103092e) (w 0x1e4630280190716 0x263c4aa85a7038d 0x641c4838d12c6 0xd441b886cb11d2)) (q (w 0x71c262876e838f 0x18140e480190522 0x1cf23cec7910e5a 0x124437388cf05de) (w 0x13142458bc301ba 0x72400c838b0712 0x1e4439683510c0a 0x197a245c79d0dc2))) (q (q (w 0xa543a684970af2 0x1e74370848b038e 0xe1c30287910e5a 0x71e0e480190712) (w 0x16f20e4c82512a9 0x122e2a3854104ee 0x2f62237c49108dd 0x18141c4848b0ab6)) (q (w 0x170400c83ef071a 0x197c176873c8cbf 0xfbc1f581c715c2 0x1b9a32fc01907e6) (w 0x1e46372874d8bfa 0xfbc0e382ed15c1 0x1e7600c83f307d6 0x1f1637186d7075d))))) (q (q (q (q (w 0x1f2e24886010dcd 0xfbc0e382f115c1 0x1f7e00c83eb07e6 0x121a428c6c51415) (w 0x1f2e16b80dd0f96 0x1f2c3b784c510a1 0x1cb43ef86e103ea 0x1cc4302838b0712)) (q (w 0x643ce873d0cbe 0xfbc0e38ae105d2 0x197e00c83eb07e6 0x2e423b7c8250c71) (w 0x15b44de479d8ac6 0x1f7e1b487028f97 0x2fca3cec6030f39 0xe1c1f586210f96))) (q (q (w 0x1f2e2e0838d0032 0x2e7c467c49d08d5 0xe2c1c387cb0e06 0xfac1f783f30cbe) (w 0x126c23543ef8032 0x24de27280848f97 0x26f249cc4e10109 0xd341b84955944e)) (q (w 0x24602f80909347 0x26962b183b50dd9 0x11b24dec49b1705 0x12f427f4a0b94ea) (w 0x96413081c0897b 0x147c0f541c1847e 0xbc0f54259805e 0x2e0228fc4730312)))) (q (q (q (w 0x15b4513c3990d0a 0x126c28f802b03d6 0x2e5c1cc81ea8a3f 0x1a542394a2f88d6) (w 0x260212cc2590ada 0xe643424695805e 0x1a540f58a2f04b2 0x26420f808e83d7)) (q (w 0x164c291408f8366 0x13ac28a40998ace 0xbc015846e84b3 0x8fc2de446f88b2) (w 0x150421284808d2b 0x109424149818c12 0x119c5c84a2f8846 0x18241df8a5e88cf))) (q (q (w 0x75e22e81d69497 0x2f7252fc4e10a29 0x17541f04a758a26 0xb841358a0e9523) (w 0x2872170c0791332 0x1ab2507c4970ae6 0xc8a356c28116b6 0x1fc40843238ada)) (q (w 0xecc0064aa78772 0x2a454e43b39612 0x28bc4c0841d0092 0x2d642898a5d0916) (w 0x2a61dc84970c0a 0x122c1f4841d1349 0x17143f04a9d95f2 0x2d544e386cb09fa))))))) (q (q (q (q (w 0x120448e84c501ba 0x68c1a88a9d0bde 0x15543f582eb100e 0x1edc1dc80a9102a) (w 0x125c302854d0b82 0x58c2e2896295c7 0xc403588fc8b8b 0x3644fb81230976)) (q (w 0xecc560896d0ee6 0x7841f0859b085a 0x197c1ce806511da 0x1204242808501f6) (w 0xc64078b570f6e 0xe740f083b31781 0x117c230838b1386 0x1e5401889290bde))) (q (q (w 0xd442e284c509ae 0x205417588070346 0x21742a9854f0fd6 0x204c4048ae3102e) (w 0x125c30c86410c86 0x17043db8b570c0a 0xd444b140318a9a 0x36c14a819f0b4e)) (q (w 0x2024033822b0ea2 0xee4175880705e2 0xa440d1858c80cb 0x3662fb881480d7) (w 0x362091c0091805 0x48c40841e18ada 0x23b64da897e8247 0x16a41a88b870a89)))) (q (q (q (w 0x66c2c582f491fb 0x1a5c5ef88130ee6 0x12742be85e10bca 0x202417887eb03ea) (w 0x11d45ab863f06a2 0x3074337469781de 0x39c568811f003a 0x202c3f582eb100e)) (q (w 0x5b401d8ae70cdf 0x1b543628681021e 0x307c53787450e7e 0x283c40e881710ba) (w 0x135c40f846516ae 0xb8c403403b86aa 0x169c36580db16aa 0x3741aa812506e2))) (q (q (w 0xf7c4e38a5692db 0xa543f5875100ce 0x17bc243896d0522 0xec2b183b9153a) (w 0x207424b86050a2e 0x207c2328b57141e 0x135201dc35509ae 0x19bc175880703f6)) (q (w 0x1b5436286810fd6 0x307c4b187450522 0x15b4054881710ba 0x1edc1aa803b102a) (w 0x11945ab8a0f103a 0x1dc4d7103e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,212945636025492529259076435972),(4,16979255381),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,1335409),(14,153933775552517),(15,1589821251701178373),(18,127007888900244),(19,9335065929424517562561),(20,9335137994716411764893),(22,7342691439533838475398),(24,9335007363381666324532),(29,445695894422196144473697943583),(35,549705528586604144961552375943),(38,609138438975003871658447847592),(50,4706091021331741777379280428974132),(53,279807698175895012607363915817),(58,389300641935232441916208542080267184160785),(59,34156139369260885760835601),(63,139103724535895),(64,68009715161149554038136982),(66,9076798002144061571207),(71,62569032400989367489888392),(72,7674566198024459092103),(76,1085493419445952708),(80,436896996973273136),(84,72544109506585374148018273),(85,140753059504344),(86,125908511531156),(90,423386197285666835),(92,1823994134915096582),(107,1261029337617039367),(108,125356406186036),(109,1071984270166769830),(111,119996218156275477900427295),(114,116560447184950),(120,1396163717401862163),(121,15237474523478155927583),(122,4169428083101386858537),(123,500916249433740747871160036878566971506754),(132,1013431976379171014),(133,117659959279767),(134,1080994217999245484),(135,3449191),(136,100066162040855),(139,123158255108150),(145,117659824463924),(146,495449289687171103),(147,77379554463065167451660447),(148,255035295425001063863829135382),(154,1126021967331434643),(155,9076770979996205637767),(156,1153054010859307223),(158,47833118375967),(159,9076770979996205965462),(160,8194373286364155847656212084916256),(162,69823657410009289765077124),(163,708130115659372115451963482134),(164,9445746396066468855967),(165,240186059803931909357631078412),(166,210014103412791),(168,9445872500154973249752),(171,62870636581021727692275848),(174,170430141308983),(177,4058720597062372016160),(178,1139543209761308724),(182,1612350795918647366),(183,122060220833942),(192,47833118277663),(196,125909182619796),(197,626470505997975950501093097641),(198,11806208974138932191261),(199,105563720646689),(210,29319919473864323226796049),(214,1031444175731146949),(223,1787965339640979460),(224,9445818460808271995045),(225,1153060607123431581),(227,7932757550916841644097),(228,4169428083101185531926),(232,122113314206249757130063904),(235,972894630655205523),(236,51509734935509093791522631834990166022),(237,1031443075212312709),(238,9335097462319832473769),(240,128105185255476),(241,8782540869556344792471200375939080),(243,810742502202318980),(244,127254679916888011026120711),(245,972894629581357221),(246,1026919682631049348),(248,170427993677865),(249,197369921331294),(254,131956697071669),(255,9445818464106471358633),(257,122113314174702019414401056),(259,17614238568165740544017971682778382365),(261,756683909819277361),(262,819750800968704134),(263,1035927981531660455),(264,1035923583082487942),(265,1035927981128999046),(267,495449291633688608),(270,1080956279209861169),(273,51682885427231),(276,4990069519723467428909853051265186),(278,16980435169),(280,1076480171736342663),(282,8892344070555439538312),(285,77380587593311188155621533),(286,99517077045288),(289,257509664014224383754369138696),(292,29319919527907518755242016),(293,1139545961226051797),(294,102266259734690),(296,96725429056282854917668884),(298,4169428061659299307542),(300,9076784491345179041942),(302,1139543212245287080),(303,1153060606586691772),(305,1135039063399170237),(306,131957302001805),(308,111225344864159681416273961),(311,557135889458790364289495687303),(320,1441187618040913952),(321,118211795656837),(322,33248928320056223494045713),(331,120411020501140),(332,633901773933556344464017268898),(333,633901771793504325789705044113),(334,77380587593330981445533858),(335,188022327394323),(336,72844643581776435227148424),(337,869296994543485073),(338,1265564827913945120),(339,391847256132943892),(343,4169428083100715655199),(348,176479200403550),(350,51682885509175),(352,262463237744594295481530769412),(353,131956697890928),(354,68010121075103512023670824),(359,4169432591648816554025),(360,19647332212727234408218646),(365,3210048754887929675798),(366,120411020501188),(368,37222724788102937235504225288597864583),(378,247718872373968916),(382,17181769943),(384,549703412597448901392638066830),(386,17181761752),(387,1040457422433861800),(388,1022421581635739802),(401,1031443076219535558),(402,869298643609600157),(403,132506654990502),(404,3468379728164182794262),(405,9445872475962495828130),(406,3579091736497073070109),(408,2398355985748178763798),(409,131957435981998),(410,1153045214162247887),(412,3481969),(413,8855477612803756769446),(415,1071984270166999137),(416,864795044384989340),(417,28412044404924499362005014),(420,3837386685926659776553),(422,14905446628856175190060),(430,869299742987010207),(431,119309091897396),(432,860288145685758111),(433,981897982156013608),(436,954843394345042045),(439,176477455261751),(443,1540284404713701431),(448,8191327264457945768071),(449,1040455773166420136),(451,887298196832829572),(452,896305396087570564),(453,950348591616016516),(454,124804368744580),(455,391848905736118304),(456,436896996301971476),(467,1026937276964839556),(470,3800452665380647993351),(471,108210888628098510292172878),(472,32040297760945562395926534),(473,981902929958592674),(481,9076838540037728886919),(483,1035945575865442438),(487,117660696887350),(489,76473118411324070309560488),(490,8560329700476303057032),(497,8302003224201131188381),(498,11806353092076257116189),(499,15053020595190753755202),(501,923326993851793540),(503,80273342496881),(505,986377388634980484),(506,15436906723),(507,119860593524899),(510,1585320401457225760),(512,10330613578273650974737),(516,138554573168781),(518,125359358738485),(519,108211847831768195266109472),(520,12986944721041146249247),(521,1044953874564259973),(522,20605184100368234123130393486312914948),(523,9076770979996205965471),(537,963857187447693335),(539,277330608654923736974124138512),(543,9445818456959042052255),(548,9445818456959042035872),(550,123709487833223),(555,1044953874766020741),(563,609136625549358428175966994583),(567,118211795525765),(568,626469297182805273467113865372),(571,5192923324204753314573764546240661),(573,415995004885944479400992350248),(574,436896997308899383),(575,238048629940246),(577,999917878962077846),(580,123709488226454),(581,74357793388417197140459718),(582,9076811516241478590662),(592,4169428067158266970160),(593,1010193228122421061514877747227),(594,138552693194805),(596,31434469602905265302306833),(597,106114146811944),(598,118761551274117),(601,8276094665860639745236720700375072),(606,12987070831176628936736),(609,2515281262251981731506388558430236),(612,124809670992077),(613,12986944727088862855199),(618,1396151622304055327),(620,210014103625815),(621,125357278396470),(623,122060220833927),(631,125355600879656),(633,5192853997446933175976016775487649),(650,9076798003793396162710),(652,8302007724499002450065),(653,9335137996365948010660),(654,9445872502354197782716),(655,1013427026227691685),(656,71637304308265030409142420),(660,1139543212245418147),(663,463924093772111927),(666,2941237),(667,13208620918393929523270),(669,125358553333813),(670,1337629569448730662),(671,76171218578922891765350484),(674,13208364209366676987945),(676,118761551470739),(695,1013428127752511638),(696,792349633234360415119676465200),(702,140753999110357),(703,2150098845719447346883892655210500),(704,959367336615452819),(705,119996218070701037062356996),(706,1013431976445870225),(708,111225787599531549271654441),(709,118761551708181),(710,279807698175895012607363776544),(711,307042076882518952194490089516),(716,126459138850869),(720,1080994217999302828),(721,1135039063399170220),(722,1135037413527748780),(725,1720437186572705854),(726,139104396042456),(727,131956831281231),(729,9335137995816192090209),(731,31133418816193965720936477),(733,131957436235982),(734,131957436039342),(735,131407076245678),(737,131407076245681),(738,279807698212788500753776361504),(739,4169428084752600662048),(741,1153060608935755995),(747,2398355979150169391121),(748,495449291163705399),(749,1261061224729313297),(755,9113547359708362563741),(758,77380587588826833606058163),(775,11806425149670295044137),(776,11806353092076122857501),(779,2213847999418753777672),(787,436895897662758920),(793,959366236432547868),(798,210560839245846),(809,118761551274131),(810,138550545711189),(811,127008962371719),(812,4169428079253096161311),(813,609139043437913678975786860679),(814,1823994134176776196),(815,968354193227153521),(816,72846230258488446756913284),(817,53330676514847),(818,1842030525603495980),(819,1108009217821393103),(820,117653516058678),(821,284510456374389121731173684360022534103182),(822,77380587593330982787858601),(824,3252489),(825,3252501),(826,1026920227353051177),(829,3449113),(831,3514649),(832,3547417),(834,70126147096801536703266948),(835,3350811),(836,3416349),(837,1013428127954018461),(838,12986944728738600329247),(839,972890232742617221),(840,3514655),(841,3547423),(842,131957436039341),(843,626470504300325985636774764596),(844,1040432129908023431),(845,9445872495206566756540),(846,125348620976181),(847,2892073),(848,3481897),(849,423386195876282387),(850,3547433),(851,72539681652918763341316112),(852,1783483730447679532),(853,15089828501748629823497),(854,435579043897374346502137561992874783219744),(855,1000289707808124493122297569312),(857,1153045214564884687),(860,8560262142083242008711),(861,8560320698775210991749),(863,7859209291242790887558),(866,3547447),(867,810733704968315012),(868,4058707070318423572511),(874,3547457),(875,3252551),(876,1153045214564884685),(877,3318087),(878,14942340130748496445506),(879,37781330218940160975044630),(880,756685010740740136),(881,14610298737421724516418),(882,1026900988382969956),(883,954843394345042004),(884,864771401797632064),(885,127008492937429),(886,70126110225840185393381574),(887,53332152926263),(888,131957436063918),(889,5838921759),(890,423386195876298772),(891,3449175),(892,8892375602351109079176),(893,116561117970485),(894,77379554463045922776670260),(895,130857387729111),(896,7932955736241568268438),(897,1134987379439861884),(899,292766964819165206),(900,210021687107687),(901,1153045213960470673),(902,1157564206682734645),(903,1080944183911415920),(905,3579060207449847095316),(906,128107332632660),(907,125355600551976),(908,3481959),(910,1585320401255964704),(911,436884901539864605),(912,963850593599782998),(914,1842020080779714564),(915,131956697628784),(916,77380144799411771631329440),(918,819735405523927094),(919,1008928925903593630),(920,1035908187637710950),(921,1008886589873487968),(922,3416445),(923,1396149423549374502),(924,116560446799925),(925,508965588745044016),(926,810728206269186100),(928,11806479219254303899693),(933,1126026915805282482),(934,954843394345042021),(939,7969952820925654245509),(940,1153060609002873000),(946,1130522268155822230),(947,127008962683044),(950,1612350795918270505),(951,51681207705622),(957,292768063391170577),(964,9076770979995400183955),(967,123314344747336099095494722),(968,1026937273072009348),(973,71637415128356456358346950),(974,8523413684433464918150),(980,1153045214095073440),(981,98967321321527),(984,633893310161398324366849335350),(986,122601385476118),(988,1004350547807092756),(990,1396172513025007638),(992,10330568541177865740320),(993,1445708812404686877),(994,59485184138906111196437249217209663554),(995,1134992872366907445),(996,1153054010859307224),(997,123709354033348),(998,1026940575633997924),(1000,1153054010859307221),(1002,188022797295635),(1004,140753999012065),(1006,210560168017942),(1007,1135023664128901252),(1008,1441205211435089968),(1009,12987016787980898795549),(1011,7010555477762455486575),(1017,1153045214162182304),(1024,227056735281246),(1030,1139548159779184797),(1037,227055661408311),(1041,981901280825409620),(1042,210560637919254),(1049,1585335794821480477),(1053,9445872513900076630220),(1060,125355600289832),(1064,170981642264670),(1066,131957436039345),(1068,1139536611148849264),(1069,9445872502354197782676),(1070,1080990366486618164),(1071,72241878047170970334658756),(1072,810733703222796349),(1073,127008023158934),(1074,1153056760108163285),(1075,14905446628856040898589),(1077,9445746394416597434527),(1078,5132058764535590479379367881769116),(1079,436895897662758934),(1085,1819512527936544812),(1092,1031443076219117701),(1098,1396207697866973206),(1103,633901773896662857967342469301),(1107,227055661408278),(1111,8560329707623531487365),(1113,77380587557302186171629781),(1115,64381941429492603098791988),(1116,981897982156111924),(1117,2892057),(1118,210013029589023),(1119,8781650092015765151889),(1120,819747495520755752),(1121,125354794983452),(1122,3383639),(1123,3383607),(1124,1265545583842869270),(1125,154485544902678),(1126,70126184012817578937352326),(1127,14295908548),(1128,9445872502350774812829),(1129,11437445230550092947487),(1130,10330613578273650876436),(1131,210014305050686),(1132,123709689569415),(1133,123709488275652),(1134,23019110462),(1135,8302039248048467902494),(1136,14430150804),(1137,138003206545556),(1138,633901773121796015282944852148),(1139,1130507972356915350),(1140,3383679),(1141,51682885484566),(1142,1724926489730007071),(1143,972894631594729605),(1144,194071185047614),(1145,1044961022799421573),(1146,141304223498304),(1147,141295566454848),(1148,140754468921580),(1149,119309897203776),(1150,4169428086949677555753),(1151,279804976653788186213557207060),(1152,34155954870289456265691158),(1153,292766964819296278),(1154,999917878961578119),(1155,21542715454),(1156,1855536379099480096),(1157,33249297426092078395867158),(1158,1012731970867714610004028997638),(1159,8560320693277451403400),(1160,1139543212245663940),(1161,140753999036629),(1162,9076843046387410722982),(1163,3514721),(1164,29319845686888028388589600),(1165,4169401061503622692881),(1166,1040450275608510614),(1167,132506722246871),(1168,1261055727171272711),(1169,8892375597402098376839),(1170,118761551708365),(1171,279804976653788186213557182484),(1172,999917878961758343),(1173,210013029670967),(1174,436896994758410260),(1175,1441187618913255455),(1176,1855518784765689888),(1177,391848904930623519),(1178,495431697299800096),(1179,74357239914028594649227399),(1180,74357239927539943622721671),(1181,127008694296791),(1182,118761551667348),(1183,1441187618577842208),(1184,1076465876877131958),(1185,37783101322570960462135344),(1186,633897843965308315147845894174),(1187,1035950524204638342),(1188,65894242622850078675615876),(1189,106389641590200916993515552),(1190,959375034605666356),(1191,262470492037476332793191841836),(1192,8560320698775009263749),(1193,106115086336040),(1194,76171182117838041390915780),(1195,1044953874564694152),(1196,3416373),(1197,959375034739507253),(1198,9076770979996205572231),(1199,5192923329039607916678805560131617),(1200,1139543212245655728),(1201,4058707070319363227680),(1202,423374103261872160),(1203,9076770979995400429718),(1204,9335178524913900683425),(1205,3383655),(1206,315820421977371989117543865531183235596319),(1207,131407076188334),(1208,77380144857964063808397509),(1209,1860047126223708230),(1210,4169428067158266871840),(1211,140754468921532),(1212,227055460081686),(1213,3579091739247999451158),(1214,1153060607929049303),(1216,574474002033400409435856822470),(1217,125357210992693),(1218,117661971955765),(1219,100067437764742),(1220,125356539822133),(1221,292764215570382880),(1222,170428664832038),(1223,227053513662502),(1224,292766964819214368),(1225,1261030437799829509),(1226,257511175503540295367743766536),(1227,1261037035473600517),(1228,554661822473859659052858130574),(1229,1860180166660710432),(1230,1044961022799683748),(1231,7859159740101816459411),(1232,9076816018191502762162),(1233,1000352269719158940294464241696),(1234,69823878770936528099729612),(1235,963862685744357416),(1236,8080520668986331078804),(1237,74357498236005667501957255),(1238,188573828309086),(1239,1002816059063739972813825572870),(1240,154487893975095),(1241,227055460081734),(1243,11363487112520941248532),(1244,9224371956382669463709),(1245,8560262145932203794567),(1246,9445872508401511735444),(1247,3449129),(1248,77682819043730490698145949),(1249,1139538264443338957),(1250,125358553669716),(1251,23690199102),(1252,3514711),(1253,116560313163828),(1254,8560262142083107790981),(1255,138550679355445),(1256,1153054010859233440),(1257,9335160511064878760114),(1258,53330005245983),(1259,29319919527907518889558048),(1260,633901471333153050184327495884),(1261,140753059373269),(1262,6715317457704702353462),(1263,125354929201182),(1264,8744801644812892143752),(1265,15238046558150294536286),(1266,3579060199205053317140),(1267,119309226115126),(1268,9445872508947844579485),(1269,9224480046622218576019),(1270,210013029621815),(1271,11806208965891655467037),(1272,4611978782642287149085),(1273,138553766936629),(1274,981899629007347752),(1276,1787965337157812228),(1277,1860048775423991895),(1278,9224371956382870790301),(1279,1261061224729329681),(1280,138553766936661),(1281,127008962322565),(1282,1080949679992774677),(1283,8276094662233603991441753449431069),(1284,17181761749),(1285,9445872508400907755668),(1286,175926223011871),(1287,16980517079),(1288,11363433064927097757716),(1289,1720437186975457367),(1290,105563586043937),(1291,2398324448454615752712),(1292,2287643984012358369288),(1293,116560447381558),(1294,1139543212446908631),(1295,138550747037781),(1296,138550747037760),(1297,170427993604127),(1298,10330568524685056933917),(1299,70126147159861277335289988),(1300,1441187618913329169),(1301,31433842382079912250097672),(1302,12987016787981436035104),(1303,1076479072627450006),(1304,9445746397715736289437),(1305,140753663484120),(1306,1040450275608289427),(1307,9335183037310225391812),(1308,633901771608690064996455661616),(1309,11806479192865823260701),(1310,1261038134985228295),(1311,1842008535035191302),(1312,4169450606599027941417),(1313,8560320698774472663204),(1314,64381498707634834069553192),(1315,2398346971950310670356),(1316,1139548160853377249),(1317,8523409190731657134287),(1318,65894242622850079749456006),(1319,8560262142083107954821),(1320,1441220604597764125),(1321,210012559908895),(1322,819740899793092629),(1324,210014305050718),(1325,3137895),(1326,127008962560166),(1327,9076811514592278274198),(1328,9076811514592278274246),(1329,1157541660789178452),(1330,972895730301067411),(1331,34156213174255431560249392),(1332,1724914395572043808),(1333,3800466176180469702678),(1334,13577312604388730921008),(1336,1153045214162165920),(1337,1085497268072390852),(1338,127008962543780),(1339,77379554463065167451390111),(1340,9445746396066469306528),(1341,71937838568131166416920721),(1342,75564874335441879278280861),(1343,12952453172),(1344,465518049390865852198492020884),(1345,9445872513900143747260),(1346,1080990368634101844),(1347,1612350795985772582),(1348,9076843046387410083975),(1349,77380587521266241387331744),(1350,3800322046148986871840),(1351,8560329700476370092167),(1352,77682376308364122011500680),(1353,1080943079768596521),(1354,1008926177124515936),(1355,8855301925678172479529),(1356,1044953874766004359),(1357,1130533264211607716),(1358,4990067043843388867178495693455558),(1359,210012559884319),(1360,292764214899236872),(1361,262470492037476332790507159556),(1362,1153060609606951141),(1363,1139537712673882164),(1364,123314603042287727034376258),(1365,64079746868077093224218708),(1366,8892375604549394137252),(1367,130857387729094),(1368,170980367065110),(1369,132505782591621),(1370,29058588703),(1371,1013431976445845649),(1372,9335052420825128099997),(1373,11806425149670160670752),(1374,1657386792460812336),(1375,188022998622263),(1376,1139531116677685405),(1377,3023129),(1378,968373436358566035),(1379,7342560826347343609896),(1380,139103724642391),(1381,14093821435703349223455),(1382,436900847075967008),(1383,436899197338763296),(1384,170428463505427),(1385,116558701961237),(1386,1720435537305067551),(1387,170981642264638),(1388,14295908485),(1389,7969930302377627287687),(1390,972894631594729629),(1391,423386195876372500),(1392,981897982156210240),(1394,8560329705974398263431),(1396,1108007568553975958),(1397,8560262141533486194824),(1398,170428463505439),(1399,20804198431),(1400,140752992379096),(1401,7969961827575153287318),(1402,119687567288493311217205314),(1403,1261054627659644933),(1404,1108016365720846534),(1405,1157563651021733984),(1406,8449590689239293116622),(1407,8228220751505920745605),(1408,118211795779732),(1409,138549739823144),(1410,108312969494662),(1411,279807698175895011507852148768),(1413,10920940921525859852293),(1414,227054990057510),(1415,76170185763930494244798588),(1416,126455917625429),(1417,279805884528767029303580983304),(1418,74356870862035935812698271),(1419,981897982156128310),(1420,1135026966690889852),(1421,70126110225840184721735812),(1422,8892375604550803300525),(1423,8302021240248908120223),(1424,8892375605650314944687),(1425,981902380337037398),(1426,972895731106373767),(1427,1135030815786934396),(1428,4169428083101185531945),(1429,423374103261970464),(1430,176479200403518),(1431,227053312335894),(1432,1035947774888738918),(1433,2398355982998929932310),(1434,1139543212379906212),(1435,77380144655278989489987729),(1436,129757876101316),(1437,6752265023136403062824),(1438,188031454339094),(1439,14430150861),(1440,170980568129567),(1441,9076770979996407218326),(1442,74357719601440902302064791),(1443,138553766740053),(1444,7859128219301800099880),(1445,9335137996364537782321),(1446,1153060608667033773),(1447,8855162322339282550812),(1448,1085493419445690537),(1449,170428664832022),(1450,227053513662486),(1451,1139528367697461300),(1452,130857387728993),(1454,14610298741271156064322),(1455,27716862014),(1456,34156213151710491227504662),(1457,423386197419933718),(1458,15369691349),(1459,14430150852),(1460,210014103674967),(1461,1139536613564719249),(1462,8228216242957416915008),(1463,127008961519655),(1464,1044962121573073092),(1465,12987070831177568526368),(1466,1724970473886646375),(1467,1400679964231917606),(1468,4624854909797813294788254985568404),(1469,125356540076086),(1470,125358554136630),(1471,125908578640082),(1472,125909182619858),(1474,9445818463007429894320),(1475,24092983358),(1476,132506252460192),(1477,5132058759699407531524040141357188),(1478,188022327394359),(1479,9224480049372071608498),(1481,125358687567925),(1482,10920940892388331929617),(1483,118761551708293),(1484,188022998622275),(1485,1044961021927252132),(1486,59243416400319521383055493),(1487,9335034403677772824780),(1488,4058752127205888016406),(1489,1585329197751713809),(1490,8892375597402702774408),(1491,71335183677961894102401192),(1492,140754468626620),(1493,9335065917328144457780),(1494,1153060608667033761),(1495,1261061226339942420),(1496,1441187619047702557),(1497,123709354033300),(1498,14905446628856040955950),(1499,1013431976446238880),(1500,819750800968704151),(1501,175926222913567),(1502,436896996973273110),(1503,6198808639032118452264),(1504,574473397422916649530787659940),(1505,609133602681357510002217107588),(1506,4169428061659299364886),(1507,125908578640020),(1508,9445872500154771898583),(1509,11806353092075787296797),(1510,1108018014988288207),(1511,132506655138008),(1512,1139548706112372898),(1513,1842018981268070406),(1514,9445872495206566863053),(1515,8302039248048468779060),(1517,1139528367697477686),(1519,1153060609606557853),(1520,8412679167448890220630),(1521,1031443076219551892),(1522,8560329700476840345736),(1524,115460865192692907003068468),(1525,436899747228549142),(1526,123709488275589),(1527,53332152950839),(1528,132506252460065),(1529,1026900988382969981),(1530,132506520821923),(1531,238050106417207),(1532,138550679609398),(1533,508963386433019926),(1534,391848905400385556),(1535,138553498271829),(1536,125359358738517),(1538,262474421489161483201370275844),(1539,7084360425569547378740),(1541,122601385500727),(1542,5054687129612434276374),(1544,495453140528119846),(1545,1585329197751697425),(1546,382841706145816607),(1547,123709689569413),(1548,1139523418888609949),(1549,111225344864159682556985361),(1550,11806425167262682431505),(1551,14093821435703147896863),(1552,34156213156237184156049425),(1553,591805161882311353947127013526),(1554,210014103363639),(1555,4169428084750654242847),(1556,128105319268406),(1557,128105184927796),(1558,17181761761),(1560,1008892084880941089),(1562,9335065917328143581214),(1563,810742502202318983),(1564,139104060399804),(1566,1153045214162182303),(1567,6715317457704299536412),(1568,1400681613432176702),(1570,8449428503021012918326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695528 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fac0738255102d 0x18641788a7f0ac6 0x207424b86050c86 0xea0fdc81f141e) (w 0x2d5c0fd8809032a 0x1eaa01dc81f08ca 0x2d7452c4195842a 0x10c421783af0dae)) (q (w 0x25ac474833904d2 0x206440586cb0da2 0x283c40e80310012 0x95640f846516ae) (w 0x7bc1d4896705c9 0x2962298c5330a62 0x172421882570d5a 0x14c44b5872304d2))) (q (q (w 0xd1430288191016 0x125c01889750696 0x283c40e829106e6 0x14c212bc81f16ae) (w 0x95412b873f021e 0x205c42e8975068a 0xa4401884970c0a 0x6544038103103a)) (q (w 0x2d5c01d8795141e 0x2a7212ac81f08ca 0xee448e80a90bde 0x201c08182550ac6) (w 0x125c30287b7032a 0x207c2328b57141e 0x2e1a0cac03b0f2a 0x103c3e2425586a2)))) (q (q (q (w 0x2d7c3824257945a 0x9541a88acf04ae 0x2064405881710ba 0x283c40e80310012) (w 0x6543f582eb100e 0xc640f846516ae 0x22e432f868f0ea1 0x131427580fb1236)) (q (w 0x1204243895d082e 0xee40548a9d0bde 0x15e440383510062 0x1edc0ca87eb05d6) (w 0x283c40e84970c0a 0x1e5440f846516ae 0x1862018c1a30076 0xc440486431856))) (q (q (w 0x11945ab84970c0a 0x7ec61a4031903e 0xd5449a403b903e 0x1422054c2910322) (w 0x139c081848307a2 0x202417980a90f2a 0x21742bc87eb0076 0x204c3208c2d0c32)) (q (w 0x125c507881d0062 0x207c2328b570c0a 0xb9400382108063 0x5cc0b880d50682) (w 0xe4c36c845d0d36 0x6ac43688b9124a 0x1bf44de8c3d0bda 0xd7c407881f0c82))))) (q (q (q (q (w 0xee1fa86070062 0x28e418582b91575 0x13140b8c2910aa6 0x5c20b9c1a3103a) (w 0x5cc0b78811099e 0x2074018880f103e 0x1d5c3a841718346 0x1ac61083a9085a)) (q (w 0x20441f784cf1216 0x37408180ff01f2 0x18c46640f98aa6 0x29620b9c0070736) (w 0x21b20cac8e716ea 0x26641c988b9034e 0x1e41ef83e1076e 0x1d440b9873d00be))) (q (q (w 0x21740358c21085a 0x204c40b881d0aa6 0x13ac1d9848680d7 0x5ce22c8b3f15d2) (w 0xd140ca89eb00d5 0x5cc40884cf12c6 0x68c07c81710c26 0x1edc1fa803b1026)) (q (w 0xc41af880f103e 0xa4442e82f30c0e 0x1fac40e85531012 0x17bc467403b902e) (w 0xec2b6839907a6 0xee018880f103e 0x5ca035c63f0af9 0x1fc40880f98206)))) (q (q (q (w 0x1ac1af87b70076 0xc440782f30c0e 0x25b4431403b903e 0x158c55388111026) (w 0x203c40f807f045a 0x2a20b8c1910062 0xec3ca817110ba 0x181c035881d0522)) (q (w 0xc4407881f05e6 0x197a01dc8090fd6 0x5cc4ae80fb172e 0x283c0fd881d0f2a) (w 0x207c3db860508b2 0x656018835f101e 0x7ee0fa885105ad 0x2cc25a8c0506ed))) (q (q (w 0x13e41fe88dd0ee6 0x1a5c11d82f5003a 0x1c140fd881d12be 0x204c2678b0d0cee) (w 0x7d440c87b71756 0x203c3218a09102e 0x3bc40f87eb0062 0xec53f81951022)) (q (w 0x84437987948423 0xec53f81951022 0x1d143628aec8077 0x8462d4835115aa) (w 0x257407d8b970e79 0x116430287b702e6 0x1684130823882e7 0x27c1f98c39040a)))))) (q (q (q (q (q (w 0x106c1cd88e109e2 0x1941ef827f07ba 0x2a9c375886302e2 0x1edc28b8211102e) (w 0xc2c507881d167e 0x135c5aa86cb06da 0xd440b9879501ce 0x68c1af82eb100e)) (q (w 0x207c302824b1026 0xc4407803b0af2 0xf72032c1951012 0x20541cc82dd0766) (w 0x30743a8806500ce 0x1e540738b550d96 0x2024409835102e6 0x2cfc0ca824b103a))) (q (q (w 0x207c3db8605141e 0xbac4038579101e 0x196018835f0076 0xec1758223100d) (w 0x1e54032881109ba 0x237c3e8883a82e3 0x17842f289251702 0x203c40f864110ca)) (q (w 0xec2bc803106be 0x2022018c17102d2 0xbac40382f10a5e 0x194408807f102e) (w 0xc4409803b103e 0xee31f87588063 0x51408080fb1785 0x51600380d480cb)))) (q (q (q (w 0x29da0b4c351100d 0x25ac2994171835e 0x6561aa897482e7 0xc2002c0b70009) (w 0x17dc01840b781b2 0x88e57880d88423 0x193c10887d91029 0x2ac451142398c0a)) (q (w 0x26211dc0ef09ba 0x2e2446f8099872a 0x29fc11d87950362 0x8ee32787d90bc6) (w 0x8ec40e885d16c1 0x1fac53f81f501de 0xbc411c8811102e 0x205211cc03101b2))) (q (q (w 0xa9211dc5f717d2 0xa960d089ff086a 0x2da215cc2931729 0x114c2ee85a70fba) (w 0x15cc4ff87510556 0x7ec586881d0cee 0x1fac182881703ea 0x29fc07784cf05e2)) (q (w 0x27243a1823a85cb 0x207423c84cf0062 0x3bc26782e50c9a 0x159c30c423b94fe) (w 0x17e401842e58c9a 0x7d42a9853286ef 0x43c183881710ba 0xb9440e8be90e7e))))) (q (q (q (q (w 0x1fac1748211102a 0x20443028a7f05e2 0xe9453a43d18476 0x272c2378211102a) (w 0x135c3ca84c500ca 0x20441e887b70c0a 0x203a032c0310476 0x2e842fc80dd02de)) (q (w 0x207442e85530062 0x7d4108881505ca 0xf442628065102e 0x1fac11d88110c0a) (w 0x362032c2f114fe 0x17e41af40d98ace 0x88a032c0650062 0xc41bb880f0936))) (q (q (w 0x19440982390c9e 0x121425385f480cb 0x11b4111c09f0146 0x8e6289860908b2) (w 0x120211dc59314e5 0xd7e302849108b2 0x18ea1d2c59514e5 0x13f21e8c4d706aa)) (q (w 0x151a1f9c4d70326 0xee4289855b04ee 0x16ec237c5bd0c12 0x95e38e82568a63) (w 0x1cba2c9ca2f117d 0x1cc205459587d2 0x18840184073872e 0x144c2ae8ae4872f)))) (q (q (q (w 0x7860f080308817 0x17b61a888250299 0xe22309c0cf116d 0xd7c26f816f013e) (w 0x135c4e3868c8713 0x2d9405b44df86a2 0x51600781448cbf 0xb6235802d095d)) (q (w 0x12445cb838911c1 0x6d4285438988b2 0x1a3613c85bc8cdf 0x1a3e289855d03b9) (w 0x1a5e60f8a5b02d9 0x8bc2a383cd14e9 0x180c289856d0456 0x1b5e2238090879b))) (q (q (w 0x204437ec0bb0efd 0xea429b8b148e3b 0x40c24284830be6 0x14fe29f88b48a6f) (w 0x2132385c1b50e15 0xef44d5472f85da 0x118c4d047ab8c16 0x20f418f877c8f6f)) (q (w 0x6459a87e48f8b 0x17e444647dd838a 0x1f743f4482590e2 0x645fa87e48fbb) (w 0x149c4a8838690a3 0x1c3e1f7870e90bb 0x26aa42ec85d03ca 0x1f921e2c60b078a))))))) (q (q (q (q (q (q (w 0x117c4e9486d8032 0x212c5148768916f 0x13744b148b99006 0x31c066870e89bb) (w 0x1fd400487f6917f 0x23765498a96919b 0x223246fc1ad0a45 0xe641d248e78bf6)) (q (w 0x167e2cf8b4c874b 0x242e4c9892113f1 0x7142c885690a49 0x71600c87e50396) (w 0x27e406280d705b1 0xb6a062c673037e 0x4c40c140d781de 0x6600c88588397))) (q (q (w 0x22ba16dc52910d9 0x34430945298aba 0x184e320885a8abb 0x249228ec6410a39) (w 0x124c19a46738932 0x1f963018af8866b 0x26f242cc45f1271 0x1274191485b8c82)) (q (w 0xa76323829c8647 0x163a00cc0190531 0x12740f542998af6 0x15ee1df898083d7) (w 0x269219dc5130675 0xa3c254458f87d2 0x175e14785d68953 0x19aa389c1930e25)))) (q (q (q (w 0x180c54e441f883e 0x22be061881e8cd7 0x276211dc3950475 0x34387491b92e2) (w 0x2546099812f1273 0x257e441800910e9 0xf6226dc0ef09b5 0xcfc1da85b90de2)) (q (w 0xe7429349678ac6 0x156c48a496d8ab6 0x2a0a48ac6090a26 0x191e32385911536) (w 0x53236bc0710dad 0x25c60cc835114d2 0x4724bfc567123d 0x14324c0c0590182))) (q (q (w 0x17dc416499989ce 0x26962258b309343 0x24442864114f1 0x11044d249ab836a) (w 0x26943208510934b 0x221424a81b51356 0x190438549a58012 0x4f2385c9a510ee)) (q (w 0x18b43d388450616 0x2cc430d84e317be 0x190424d87f30a1a 0x4f6442800910ee) (w 0x140c0a884391661 0x126c3208bd5027a 0x4f6442800910ee 0x205c0ac851d0b31))))) (q (q (q (q (w 0x190409e85110386 0x221400488770936 0x216c2f2806a827b 0x21dc24d813d08da) (w 0x11da09ec8850012 0x23842728b3117aa 0x2f243ed88db0712 0x11de09e84950c82)) (q (w 0xa5426289071775 0x165c20188a90a12 0x2cc2281c3550c82 0xcf458847db866a) (w 0x1e9a23bc47710ee 0x6dc0d588450a06 0x11dc31887db1516 0x1d8c32084951792))) (q (q (w 0x24ba09ec13d0e16 0x137223bc355120e 0x139c3d744dd86aa 0x140e0ae8aef111a) (w 0x3bc36189c91679 0xe7c4f945038a06 0x1c2e24a845908d6 0x2c643858c1510fd)) (q (w 0x139c27084e50f5e 0x1f6e2b9891e8e17 0x1eba48fc6cb1775 0x1d140a6456f8ade) (w 0xe224d2cbf7125f 0xbbc40f870b0fd2 0xbac41b82f1109a 0xbbc40f84a5100a)))) (q (q (q (w 0xa5449f470b900a 0x162c08d49ab833e 0x112c2208b1908b6 0x21fc0da849b0a16) (w 0x213419887c10f8e 0x3bc177881f05e2 0xbac41b870b111a 0x126c2c247c1900a)) (q (w 0x1dac3e08187136b 0x19fc46386cb1356 0x2234281815d0d86 0xbac41b83510e16) (w 0x129440282f1109a 0x1f0640282ef103e 0x213443f85030fa1 0x20dc385888d05e2))) (q (q (w 0x22d427a8afb05d6 0x207c30088050f82 0xb3a281c80505de 0x1f06455870b8aa6) (w 0x94236845b164d 0x66459949bd8936 0xbcc4de80d10f1a 0xd4410a82cd06ce)) (q (w 0x1f0407785030522 0x39c2b747c18a06 0x1b2c5aa856f81ba 0x1a2c3c6819906e2) (w 0xa443e0888d08b2 0x854166836705e6 0x2762345c3510a06 0x151628b85450b4e)))))) (q (q (q (q (q (w 0x1c642a28b811145 0x7d433982d90d82 0x113c45585e506a2 0x2bec519857d0ae6) (w 0x13d4077868b116a 0x22d22a2c5030936 0x151444687db0d16 0x2d5448f87ae8a8b)) (q (w 0x17bc084856f09ce 0x140c10a83830772 0x29c0c14109859a 0x1ec13c8703030a) (w 0x151c19d8543077a 0x144c0d785630c06 0x1f942338c22814f 0x7bc06b83a90916))) (q (q (w 0x85428988f3014e 0x180c1b382cd0a06 0x131450081af0ac6 0x175c47587af0ed6) (w 0xbcc44680ef0de6 0xd4438588ab0212 0x21fc1b382cd042a 0x140c14885c10a8a)) (q (w 0x13145f8811e814f 0x27241ef847900a2 0x35c36183a90cfe 0xd440fa80ef05b2) (w 0x1f6c22788ab111a 0x22d457d8a330ae6 0x140c27a849f014e 0x426500887e814f)))) (q (q (q (w 0x17fc19dc2ed0061 0x1f642b7c8a30a8b 0x13d405388f7109a 0x1f065fd85028d17) (w 0x2f8c1cc80210cc1 0x22d4451887f0a7e 0x207c2ff87c10c02 0x1a2c2f185e505da)) (q (w 0x2134281821509ea 0x49a010c49f014e 0x1ebc3028a5f164e 0x37407780e7111a) (w 0x23dc426849f0042 0x15ba010c4f5014e 0x29c47b884d15e2 0x8601088ab09ea))) (q (q (w 0x126c43f86010675 0x86053884d0042 0x20dc053c2e70061 0x228c2ff80a6824f) (w 0x15f43ec81088a7f 0x181c27a88b515f6 0x29b2084c021106e 0x22ac2c3856f8aa6)) (q (w 0xafc0e687670a56 0x1b3436889590672 0x1e343e381991576 0x1a12345c3990522) (w 0xe6434587cb095a 0xaec0848503042a 0x15b401088371442 0x17fc45184a5093e))))) (q (q (q (q (w 0x29e0108837014e 0x22bc43f818913e5 0x8441b82e7103e 0x2e02010c0a70162) (w 0x1c444cd40a788b6 0x20da084c6770d02 0x2fbc44c4503943e 0x1954397868b8042)) (q (w 0x7ea281c5030cab 0x26520fdc0ef099e 0xba441b428f851e 0x195642686550e5f) (w 0x10023e0c0c315bd 0x116c5c747cb9362 0x93458c82b30c3e 0x1fa43058b21179a))) (q (q (w 0xace11d83a50a26 0x70a1d2caf5140d 0xedc1ef41c39382 0x1f962fc85028c17) (w 0x1aae08d86ab0241 0x131c1f38aa90979 0xe3a1f3c4b3099a 0x2e021c7c199063e)) (q (w 0x17dc40a856d1736 0xe3c40382eb0a3e 0x289a1c7c397103e 0x1dcc05b8499095a) (w 0x197c408838f05d6 0x1ae205bc0651012 0x158c5b8438f877a 0x19410a82f2872f)))) (q (q (q (w 0x12f60fa8c108967 0x147e4038065180d 0xf9a188c3110661 0x7dc35cc917121a) (w 0xa1c3f082d10da6 0x1b4a0fbc1a301de 0x31235cc0ef0d72 0x1a04078801d0bf2)) (q (w 0xc7c1f387110d8a 0x1d041b686a90cca 0x7dc07781a30622 0xc40328809100e) (w 0x1ae2062c8191016 0x31436586cf03d2 0xc440588190346 0x201c07780651012))) (q (q (w 0xd401b80d6818b 0x3bc46580ef023e 0x1aa4338805c806b 0x1b2c1b88295050e) (w 0x7408f8311165e 0x12cc40c80351196 0x202418e880701de 0x2024198803100ca)) (q (w 0x7640380ef00ca 0xddc4078c0b1369 0x740c3819f0ea2 0x202440380c51026) (w 0xe84239401d80ca 0x2f5c36b855d0e7a 0x1ed201ac49b0ca6 0xd601a879501d2)))))))) (q (q (q (q (q (q (q (w 0x1d4414a819f12c9 0x13140328809006a 0x205c2ac80b6806b 0x8441488975102a) (w 0x19440482eb0fd6 0x1dcc0cc801d803a 0x1d4201bc0651012 0xd400e819f136a)) (q (w 0xd60328809006e 0x7601a81870039 0x7401ac377101d 0x202405b8168803b) (w 0xc42b689cb00ca 0x761088815003a 0x6ac0c388610e0d 0x1bcc26287950a1a))) (q (q (w 0xbac40380ef057a 0x19440480310936 0xd400e881d0c96 0x192c4328034806f) (w 0x364303801d103a 0x12cc018801d103a 0x272a00ec0370fd6 0xc400e88110cbe)) (q (w 0xc632f8034803b 0x2e6a01ac4c51599 0x205401bc8cf03d6 0x48c40782150422) (w 0x204a02ec1e10062 0xc4408801d0a3e 0x203a00ec7eb05d6 0x48c108805d129a)))) (q (q (q (w 0x266a00ec01d0062 0xc636586d3122e 0x67418f84c11231 0x1963288af080bb) (w 0xeca05bc0df0dc5 0x106459140c587ee 0x52459140d98806 0x17fc00e40df94e2)) (q (w 0x47e0658b0e81e3 0x48e42c89370025 0x600083b1053d 0x5a628985571639) (w 0x2ba0f0c4bb10fd 0x934372845b05f6 0x1f403d80790f9a 0x932057c7d702fa))) (q (q (w 0x1ec3e689fd05fe 0x1bc3eb807d02f6 0x3fc372417b80e2 0x17ec45141e98b02) (w 0xcbc19b801d03d7 0x7dc5de884283ef 0x84624e846c83ef 0x7a441680dd03ed)) (q (w 0x1bc036815b015e 0x7de0388155034e 0xa7e27184e90f99 0x220c08080fb0dc9) (w 0x60c14f888f03ee 0x1bc0d380af02f6 0x5540ad806d00e2 0x13b427587cc815f))))) (q (q (q (q (w 0xf0c297889a82f7 0x116c22e838b0f9a 0x220c10885e50bde 0x1f5c14f888f02f6) (w 0x8460d1833083ef 0xc2c10889b5111d 0x7dc0bf80dd1086 0x210c416836500f6)) (q (w 0xd141ae836105f2 0x1f5c0ad8155015e 0x1b4038806f034e 0x226044842a815f) (w 0xf041398279009e 0x4cc0808013030a 0x69c4cf81610dca 0x5ec03d80af00da))) (q (q (w 0x2fbc416415580e2 0x176413f87e682b7 0x9bc04b41f78142 0x7dc447426f8882) (w 0xfc024882d04de 0x1b94009817503d2 0x2bc0d3807b133e 0x5d6099807100da)) (q (w 0x25a044c0430111 0x9b4044804f0832 0x5d40c2827304f2 0x58437281330026) (w 0x1b403881a7133e 0x554441807b015e 0x7a40fb882c82eb 0x69c136826b05c2)))) (q (q (q (w 0x223c441807b00da 0x10453d815a83ef 0x7dc04b4087810e 0x554441807b010e) (w 0x106c212829f111e 0x69c05789a90f9a 0x56a043c17500e2 0x223c04386e50b02)) (q (w 0x5544418175053e 0x1f5c540806d00e2 0x21e0d380af00de 0x8340fd854b1135) (w 0xaac15488a10ff6 0x7ec4504155905a 0x8342a5889b0c9a 0x25c033882d0ff6))) (q (q (w 0x220c447815506fe 0x1fea0aac309048e 0xaa444d88a103f6 0x12404b854b0556) (w 0x7a44168155007e 0x4c42f3830902fa 0x4c6441888f034e 0x20b40be80dd16c5)) (q (w 0x1043728581025e 0xa8c04b827d03de 0x10844418131049a 0xa7c0bd84250836) (w 0x1f3403e806d098a 0x1c40d380af1352 0x1bc043884306ba 0x107c04b41318fae)))))) (q (q (q (q (q (w 0x556372803f0092 0x60c0c282a3025e 0x210c1ae81310396 0x26a43e6807d010e) (w 0x1c403781a70fae 0x7aa043c0af00da 0x129c2e982650c5e 0x1fea098c41b0f9a)) (q (w 0x223c45081fb05e2 0xc242a5889b0c9a 0x4c413e824d0bce 0x2bc3eb815706fe) (w 0x124025803f00de 0x7a44168bbd1086 0x34400e829f111e 0x5ec441817d01ba))) (q (q (w 0x32437280790306 0x21c0a981a700da 0x158c32d413180e2 0x22843fd81fb1136) (w 0xaac15485e70612 0x2ef442181310546 0x12c4478883105a 0xa7c0bd80dd03d2)) (q (w 0x69c3eb818302fa 0x1e40a980af00e2 0x1b404380c90dca 0x223c05088828097) (w 0x24ba057c29f02f6 0xb5421586c50b4e 0x11c4fe80dd0f9a 0x93418180af02fe)))) (q (q (q (w 0x69c13f808b04da 0x1b9403c815300e2 0xd1403680870192 0xd84416835d1086) (w 0x11e03787d70096 0x272455f8451111d 0xb5444181570d86 0x5fc06e8101007e)) (q (w 0x1b9403c8153034e 0xd1403680870192 0x1f5c0258361105a 0x220a023c04700de) (w 0x5ec447808797de 0x210c4168047053e 0x1f5c025835d06c2 0x2d1a023c07100de))) (q (q (w 0x11c43a804b8012 0x22e038817b1106 0x1f32025c04b1105 0x4cc09782a302aa) (w 0x69c0c181cb030a 0xd74045806d00e2 0x29f2057c7d700de 0xc94372861f056e)) (q (w 0x1ec03c87cd049a 0x1f5c1ae80af00fa 0x2be036807100de 0x934372861f0269) (w 0x1f403d80790f9a 0x1b4038806f0fae 0x2ef444741318116 0xfc416888304de))))) (q (q (q (q (w 0x1f3437280ff0202 0x4cc097824d01ba 0x4c40c181cb030a 0x1c403781a70fae) (w 0x2bc421808b00da 0x223c080808681ff 0x25c20c8441009e 0x2504139826d0112)) (q (w 0xd844168843049a 0x40402540878fae 0x21c12383010113 0x5fa043c7d706c2) (w 0x21c3e681330112 0x11c43a8071034e 0x1bc07f80af0116 0x5fc07d804a810f))) (q (q (w 0x69c04386e5025e 0x22c036804710ea 0x118c18184ae808f 0x5e43e6824d0dca) (w 0x11c03e807b00f2 0x1c4036808b01fe 0x72023c7d700de 0x21d4063804b8c02)) (q (w 0x11c0d3815f0192 0x180443a4047825e 0x11b422d8ae080df 0x1ee0688071927a) (w 0x22d203ec0090fc9 0x21f2043c6430bf6 0x140c43f408980fa 0xbb400e408b911a)))) (q (q (q (w 0x21f42f28b7e812f 0x17fc45086010fb2 0x193c04b80af893e 0x3fe300887c818f) (w 0x22a2098c56d0c31 0x4c40fe4135860a 0x29ac40141558c0a 0xba441a813501de)) (q (w 0x4d617881551116 0x225c09a849d01fd 0x33c064870e826b 0x31c043813482ab) (w 0x17ec0454087812e 0xcb43be8337018f 0x1d6a09ac871099e 0x1e7c33b8b3713fe))) (q (q (w 0x1dbc379881b068a 0x21c409a84cf01de 0x193430087f5104e 0x198209ac2e905e2) (w 0xe645f1899d0056 0x29aa015c49d0ae6 0x2824416889b09b6 0x15f42f185e50056)) (q (w 0x4d42ff82bb0c9a 0x25c04382f105d2 0x178c2f2802b1092 0xbc409a864d0afa) (w 0x2e4c04b82bb010e 0x15f42f185e50056 0xbc432682bb026a 0x15cc17e8097010e))))))) (q (q (q (q (q (q (w 0x25a09ac0870c9a 0x113c28841578bf6 0x57e300887282b7 0x56a0bac5fb0041) (w 0x57a0adc64d093e 0xb942f185e50056 0x5e615d85ff111e 0x2204439800917fd)) (q (w 0x56c0bc8497093a 0x25c043813505e2 0x4d65a08aee810f 0x14ec2be837912ed) (w 0xa720adc64d0c02 0x56e0ad81c506f2 0x21ca0bcc5f90fe9 0x125c06341838bf2))) (q (q (w 0x19342be8619030b 0xac06341c58ae6 0x7142f185e50c0a 0xae043815b0576) (w 0x27ca0e2c1791009 0x21c0ad802b0bf6 0x22a2015c09705e2 0xb5c45a81f500fe)) (q (w 0x289433b88c70bf6 0x22a20adc0ef003a 0x19dc43e80f31412 0x1da426884010f82) (w 0x1e2c5a781b30f5a 0xdf4057889702b6 0xbc4401818706ce 0xbb400e82e9106a)))) (q (q (q (w 0x4c2057c02b010e 0x7f424b860506fa 0xbb400e80af1116 0x1c3a043c0870056) (w 0x138c4dc40af889a 0x56e1db83d881e7 0x1c3a07cc48f01f1 0x115a082c10501fa)) (q (w 0x720d9c5610772 0x297c1d941cb8bf6 0x183424980fd14ca 0xfdc270813881fb) (w 0x1df209cc4590cce 0x3e20f4c4b90982 0x7744e740f98c1a 0xbbc00e85590a26))) (q (q (w 0x14941cf85a283bb 0x7ae2ac851314ea 0x20dc0fbc2ef0395 0x9b64e7801c84d7) (w 0x8e4329847111bd 0x1fc4148ae507de 0x29742a1842304d6 0x15642898603044e)) (q (w 0x9ae294883505de 0x23841f780a30be9 0x1fc4148ae508b2 0x9ac29281eb0c4a) (w 0x156428986030a52 0x20d40ee82ef15e2 0x28e177801d0e72 0x74051863f139d))))) (q (q (q (q (w 0x209a051caf105de 0xb2423941dd97f2 0x7740f5c7670732 0xc1c5ed41dd84da) (w 0x28e0ee80a308ca 0x270c4b382dd162d 0x156431f85130732 0x2bc40ee86411056)) (q (w 0x2f6a051c0a3104e 0x28c0eec49d092e 0x126c4138bf904d7 0x9b2137c0a31056) (w 0x124450d427384d6 0x9e613588370146 0x20840d184cf042d 0x144c137833f0b4e))) (q (q (w 0xbb413c88290ab2 0x12e44f3427384e6 0x9ac41b80a304e6 0x2ed410140a384de) (w 0x125c04542038502 0x156457882b304d7 0x9ce24b8a3484df 0xacc3d5808b070e)) (q (w 0xbc3ee85590a26 0x9bc2e885230a4a 0x9be2ac8513067e 0x5a13cc2e70395) (w 0x9e4137429d8f6e 0xd9c27a806484df 0x118c3a5406584de 0xa7e2d18ba684df)))) (q (q (q (w 0x1940c2c49d0309 0x2f92032c2e7003a 0x8c4c282a3892e 0x156403f839d12da) (w 0xb9c00e851300ca 0x7403f89848553 0xaa4387827305ce 0x144c2ac87ab00ca)) (q (w 0xaa6173804a84e7 0xf4a139c2730145 0x144c173827305d6 0x9ce05180650ab2) (w 0x9cc31f82eb0eb1 0x1d2a032c0a300ca 0xf1458282b508c2 0x20f2139c5590a26))) (q (q (w 0xaae17482a98552 0x16cc159c5fb1099 0x194173801d0556 0x2822155c0a305d2) (w 0x1fc15942b58ca2 0xb56173801d0567 0xaa603282a90145 0x124422c857b08dd)) (q (w 0x28c16a883f0552 0x1942ac8513067e 0xba405140658556 0x19044be406580ca) (w 0x79c01182a28553 0xb9c59c8a7504c2 0x8fc14f42ab8ab2 0xefc00688b70666)))))) (q (q (q (q (q (w 0x180c16f82e314ba 0x41417385590a26 0x180c08283a3168a 0xb5615585590a26) (w 0x57a16fc3a30019 0x1d92170c4950922 0x2e9c139823f0666 0xb9c2ac85130a4a)) (q (w 0x1e8c0c886c884e7 0x2a5428a8259098a 0x1fe444b88410522 0x122c11f833285c7) (w 0x10141718641053e 0xb845788a2f04e6 0xaac16a86ff0b4e 0x742ac85130c06))) (q (q (w 0x28c03282e905ce 0xaae2fc883c84e7 0xb9c32081cb0041 0x1fc32842d595e2) (w 0xba457882d51102 0x190444042d585ce 0x8444c42e180fe 0x28c032827905c7)) (q (w 0x220424d898485cb 0xbee004888085f3 0xb54172807f05f1 0x194173801d04e6) (w 0x17ec17142738146 0x74139803b05ab 0xbac03280a305ce 0x23c427c40658146)))) (q (q (q (w 0x9ce32081748147 0x1e7a172c5f910e9 0x1944d042f98bf2 0xbfe175883705fb) (w 0x396414849101c9 0x2dea181c2ef00fd 0xc0c072430980ca 0xbac032882d05fe)) (q (w 0xbfe175830881cb 0x36c3cb85a707a1 0x1e240e3820512ba 0x19dc47488e1172e) (w 0x432181c3b908b2 0x81461c80db0d2a 0x1e2433181c70616 0x2c5c27588e10f2e))) (q (q (w 0xa8c1ef839b0836 0x162c181811900a2 0x116459f86eb01ba 0x1fc41488630772) (w 0x15940d1883500ca 0xbc4410882b0c06 0x39417f882705de 0x1594055865105d6)) (q (w 0x9b20e3c2f101ca 0x159405582ef0c82 0x3960e382eb01ca 0x71e256865307dd) (w 0x19ec37180011215 0xc425a84bf118a 0xdcc12486cb0d9e 0x1972000c4cf0346))))) (q (q (q (q (w 0x19ec3ea8b0b1242 0x1b2c36788c5137e 0xbfe3ea890a84db 0x1c443828681118a) (w 0xa043548665140e 0xc3c18d814104da 0x19d43ba84cf0002 0xbcc14881a30386)) (q (w 0x282441586431042 0x20c4001852d045a 0x20d407287ed0aaa 0xbf441b8065105a) (w 0x40328b7c8003 0x120c2f784668003 0x9b61df84e51496 0x2181c5f71085))) (q (q (w 0x1fd20e5c1cb05ce 0x8b401043098c02 0x243bf41cb8396 0xb9c39343118efa) (w 0xcfe2f787aa864b 0xc921aec2e701e1 0x2e4a192c00100ca 0xacc334436180fe)) (q (w 0x17e415a87f48567 0x3943fb807f100a 0x417382e90396 0x1fc15a808a81cb) (w 0x11b215ac01d0bf6 0x21c424e81c7067e 0x158c17482b50e3a 0xb9c00e80c30162)))) (q (q (q (w 0x10b438987ae856b 0x1dac0e3838f0d32 0x23fc24e84a90f8e 0x228c04581d50aaa) (w 0x7403f81a30ac6 0xb9c00e85fb05ce 0x72c03282b51726 0x4173801d064a)) (q (w 0xacc00e40e581ca 0x39400082e905ce 0x1bc1ae800081cb 0x4173801d00ca) (w 0x1fec2fe87f483ab 0x218c5cb81048567 0x3940ea84590922 0x17dc40240e58002))) (q (q (w 0x7215ac7fb03ab 0x17e440243258cea 0xd962fc89c4867f 0x249a1b8cc0110e5) (w 0x24721bbc3170176 0xd74447437d8bde 0x19400081cb01ca 0x1ccc1cd89cc8003)) (q (w 0xb9c00e40e5871e 0x3c617680f08397 0x20dc00081dd0b59 0xd8404542fd85fa) (w 0x194301857d092e 0x451982e7003a 0xb9c00e85fb05fa 0x19429f436185fa))))))))) (q (q (q (q (q (q (q (q (w 0x41b0863f05fa 0xb9c17e40018bf6 0x2aaa000c001003a 0x1bc2032c77d019a) (w 0x10417ec3df0ba6 0xb3452e879d04ee 0x2aa13bc5130002 0x1e6c31743618c82)) (q (w 0x34c179437f885a 0x1934519439f88e6 0x188c12983728743 0x19e433f87350da6) (w 0xa540d24253863a 0x36c11883de834b 0xfba1d1c3dd063b 0xec64708653019e))) (q (q (w 0x131406e863d0c75 0xede1a88481090e 0xeda1e0c8e90299 0xee424b80db0b4e) (w 0x12a1e1c0010c06 0xbec439404b85de 0x134199827685f7 0x144c00082cd0c06)) (q (w 0x1ba026caf10ab2 0x82c1b5406f8bfe 0x242fc86548667 0x21321b5c83f107a) (w 0x12740f543c58bf2 0xf465218a7483d7 0x22521e9ca89151d 0xfde24380db01ba)))) (q (q (q (w 0xb3424b837d0705 0x22fc5bc437d8002 0x1e8c0c3895d02ee 0xa443658bbb127e) (w 0x19d447a889716aa 0x11d42d683050c82 0xdf406e85f1060e 0xb341c185ef0902)) (q (w 0x180c1dc82ef0002 0xdfc27e4177867a 0x1fbc46081a3138e 0xbb419e81770ff2) (w 0xc1c2b183050c82 0x17bc24084c50bd2 0xbbc00082cd0706 0x24c20bbc6030772))) (q (q (w 0xd445aa82910332 0x19d447a88970f02 0xdf406e81770566 0x41668475060e) (w 0x16b4182864105de 0xace4e3894a82ef 0x133c2ec80a114c6 0x41a886210012)) (q (w 0x186c158826e86ff 0x195c2dc8b9f0e1e 0x2d64479804d1386 0x158c2d682ef0a26) (w 0xc14320817705f6 0x20f40d1837e84df 0xbec13786750012 0xbbc3208177119a))))) (q (q (q (q (w 0xaaa0bbc2ed060a 0x1b5c374426f97de 0x9bc00042fb8826 0x9321bfc01d05da) (w 0x5a411d85b5053a 0x1e7415884230ca2 0x416686030e42 0x144c47987cf05da)) (q (w 0xef413b42b18ac6 0x1fdc33a8b590562 0xc1417784f506fe 0x740bb808b0ac6) (w 0x158c13b8aae8563 0xdfe0bb882484ef 0xfaa0c0c18105f1 0x2544097844300e6))) (q (q (w 0x59c0b084090302 0x24fc30781870616 0xed41de88bf06de 0x1ce148835110da) (w 0x2eda0b0cc1708ad 0xfbc46c86ed1816 0x158c0d5813302c2 0xa440c041338002)) (q (w 0x4be09781328303 0x163c0be868d01b5 0x236401f803d0082 0xf62b181611636) (w 0xe3403485f7008d 0x3cc0b08b1b007a 0x17bc0c081ab025e 0x1cc13b866b0bd2)))) (q (q (q (w 0xdfc04582ef0002 0xc142b182ed0ca2 0x1f1201ec01d02ee 0xa4401e89030bf2) (w 0x3bc0bb808b05da 0xf6000801d06fe 0x13143b481af0b09 0x1bcc47585d70f5a)) (q (w 0xdfc0778351007a 0xc1417686510002 0x22c155801d02ee 0x5e400e817705da) (w 0x740bb808b05de 0x158c13b86ec807b 0xf43258182808f 0xac40bb808b060a))) (q (q (w 0x2acc0d9403d803a 0x3ec27586510e66 0x1b141fb40738202 0x24ac02387450ba6) (w 0x13142b186510b2a 0x120403987a3069e 0xee416683830bde 0x4420837d0c06)) (q (w 0x2dcc5aa870480e7 0x1fbc40287f50346 0x11d40bb82ed0cea 0x13141be80dd060e) (w 0xb341c185ef0902 0x180c1dc82ef0002 0x16f413d8094825f 0x9d404a413390aa)))))) (q (q (q (q (q (w 0x4cc06d8bb9130e 0x11c203803f00d2 0x14140b0839707be 0x2f3c49d826d0a02) (w 0x17bc240812f00e6 0xf41c183b906fa 0xbbc00082cd02ee 0x180c2b182ed060a)) (q (w 0x5c083403d803a 0x9b426484e70246 0x11641be86eb1276 0x416686030706) (w 0x3bc21940478ac6 0x1d14340811900e7 0x63c06d85a70c6a 0xf7c58f80510082))) (q (q (w 0x2c41de838f0026 0x14142a4846d0e1e 0x23bc33984c50a02 0xd4410e82d0812b) (w 0x63c0398303025f 0x7bc02083df08a2 0x4ec12385bd01b6 0xc02039c3bd001e)) (q (w 0x82402283df0a0e 0x1161de80490082 0x82c4d58a510e8d 0x1e2c18f88b88267) (w 0x5343a286d50266 0x1622099c4510606 0x212c42187550526 0x23a419c814d0fde)))) (q (q (q (w 0x250a09dc6770cfa 0x220c1a88a930aaa 0x3bc41f87f71116 0x61c028813b0232) (w 0x4cc285838f07be 0x1cc02280db0b4e 0x11b425780b101a2 0xef4009848b0bd2)) (q (w 0x25433981eb059a 0x8b401082ef008e 0x180c176803d179e 0x400e8563060a) (w 0x1ce2a4870e808b 0xf44778bcf008a 0xc7c3074045803a 0x1b542fb87fb0f06))) (q (q (w 0xc7c4b840958e8a 0xd440a680950f16 0x1ce5e78072812b 0x4640778095107d) (w 0x142c05880d1030e 0x169c212813b08da 0x1cc1c7804101b6 0x10e41da83df00a2)) (q (w 0x8417688ef008a 0x158c5e7822d03d6 0xbbc01e80470002 0x34c1c54045803a) (w 0x158c30183d3004a 0x2932023c45d0bde 0x1ce221843911b2 0x11422d845d008e))))) (q (q (q (q (w 0xf400e8bcf10da 0x11e0068948808b 0x1ba4399847d0e41 0xdf444040958752) (w 0x201208cc0dd01de 0x68c5f54133977e 0x36c0f7898a8277 0xa442d0823f0b7a)) (q (w 0x1ac30d88970c5e 0x223c1de85f705c6 0x11b41cc8387058e 0xfb422d82dd11de) (w 0x1f4c2a4800107e2 0x180c2b182ed1082 0x20b0c2ef0ff2 0xfc18e41198232))) (q (q (w 0x11641be813716ce 0xe8a0bbc5630c06 0x1e8a0bec03f0092 0x6f4549830109ba) (w 0x109419385b90852 0x8c40688013071e 0x169c235846d0726 0xb342a380db0bde)) (q (w 0x180c17688410002 0xbbc0bb88810ff2 0x5f62b1816102fa 0x4c21d83d5025d) (w 0x7bc02083df12ae 0xbb4420800102fa 0x58417781190ac6 0x1ccc2f788ee8233)))) (q (q (q (w 0x416681190f3a 0xe7a08cc54905de 0xa5c009412f8736 0x34449e80e5087a) (w 0x6640cf87810ebe 0x210439983bd0232 0x158c176812f0a92 0x39600082cd05de)) (q (w 0x1ec3aa843d0049 0x68c50a81a101a2 0x1554515411985da 0x7bc149805b01de) (w 0x36c3aa883f1086 0x10f40bb884b16b2 0x41f8843b083a 0x19d20b0c7ef0ac6))) (q (q (w 0x2c416487670722 0x58403d80710eee 0xbb417780010fde 0x2c44f240718232) (w 0x150203dc00101de 0x11cc2f7845b0462 0x1ec33a416188da 0x5de1c8800080f7)) (q (w 0x6343a28693028d 0x271c365863b09f6 0x36c4608b550b4e 0x4dc06e84c50f26) (w 0x11641be86eb12ba 0x1ec3b881770fee 0x2c416480d10ece 0xb34216807102c2))))))) (q (q (q (q (q (q (w 0x180c08c82ef0002 0x5dc3fb40718ac6 0x176433a407b8ee2 0x169c177800100f6) (w 0x1d543e5883e80f7 0xdf406d807b0fde 0xfc02080b101a2 0xc8c1c783df004a)) (q (w 0xbb4177800100e2 0x1e72012c0e50ac6 0x4bc2a48025071a 0x416682ef05da) (w 0xee41de8094804b 0x1142a4812f004a 0x416682ed007a 0x1482012c01d05de))) (q (q (w 0x22e201ec5f308d2 0xd443a286d50666 0x4cc3f74041829a 0x1c60098938808b) (w 0x4ea03dc19913e1 0x5c03840db81de 0x396225866e80e3 0x2a8a08cc5f70041)) (q (w 0x4be57b8a3d145a 0x18ec3f082890d59 0x19fc47486d3184a 0xd4416680030cee) (w 0x2dbc5c641338346 0x1cfc36286f705b2 0x3bc1a8814d0e8a 0x144c1e841378002)))) (q (q (q (w 0x7bc06b413b8ab2 0x169c55785430752 0x21044408351026e 0x940008603093e) (w 0x9424b85590a26 0x9424a837081af 0xd94281413781ae 0x35c2fe88830012)) (q (w 0x127c43940d7826e 0x20fa06bc0d7004a 0x7209bc841092a 0x127406b414785de) (w 0x35e00e82ed004a 0x11a0a6c49102f1 0x12d44bd40478026 0x2fbc06b4161898e))) (q (q (w 0x9424b88710002 0x1274012808711f6 0x125c5f04177804a 0x5f606b8025003a) (w 0x2f420c0c4971115 0x1f740b4889f0b6a 0xbbc0be851316b2 0x240c0855f0c7e)) (q (w 0x35c012801d0c42 0x17e4135416982ee 0x5dc012846502d2 0x127404b826e82d3) (w 0x5de00080d7004a 0x160a0c0c497110d 0xc51e8af717a6 0x125c3fb418d859a))))) (q (q (q (q (w 0x127424b8870831f 0x940bb85f90367 0x6f624b802482ef 0x169c49f83c10d95) (w 0x5f40c78b590522 0x6f4176883f0346 0x11941358009003a 0x9406b816902ee)) (q (w 0x7ae00e82ef0002 0x23ea104c49d10fd 0x6cc10480db1592 0x35c012800103d6) (w 0x176447d40db82ee 0x1c144a541eb8012 0x23ec5aa81a30142 0x3bc00484cf03d6))) (q (q (w 0x2d740c6878e83d7 0xa44099896309a6 0x20fc2d381a306a2 0x63c25b81bd16b2) (w 0x7ac0c081b302fa 0x9400082cd0006 0x25c06b816901b6 0x9aa06bc01d05de)) (q (w 0x5dc06b80db893a 0x18040d94025804a 0x9415d807f01af 0x5a630080248267) (w 0x8320bbc5ff0049 0x16e452e8227186e 0xaec00082cd0846 0x1594179417d804a)))) (q (q (q (w 0xaec00082cd0156 0xfca055c133004a 0x60626b835b138e 0x6b20decab50e89) (w 0x14a45b387330472 0x15642bd82f30816 0xb8444784590a26 0x416680ab0c82)) (q (w 0x2ae09980250576 0x2ac0f5c6430609 0x4cc0f540ab8266 0xec418b878283d7) (w 0xbcc06e82050662 0xd442b188630786 0x228442184590346 0xaec03f82cd1106))) (q (q (w 0x2ac09985ad004a 0x2c8a102c00103d6 0xf340be82dd0546 0x1fc3b383991386) (w 0x156428980250576 0x2d64179868f0266 0xb3405581eb040a 0x2ae01282bb0002)) (q (w 0x16b403f853110e1 0x21cc5ac80250576 0x21d4099855906c2 0xf7a0bec1770156) (w 0xefc20e8a5d0456 0x21cc1798b5902fa 0x156457883610c86 0x5dc055887110ea)))))) (q (q (q (q (q (w 0xaec03f8001059a 0x2ae0b48133004a 0xbf2099c1b11331 0x1bfc48a83cd0402) (w 0x416683b9060e 0x79a0b4caf10ac6 0xe5409d8403149e 0x13411f829f174e)) (q (w 0x9415d865105e2 0x2bc428985630156 0x158c5488b38809b 0xe8417983cd15e2) (w 0x9415d8001059a 0xf242e98aae8277 0x8a415b829c82fb 0xf4c1ef8095002a))) (q (q (w 0x280c5a8813b02fa 0x8ec5e682f3079a 0x2bc40b4804d0742 0xaec16686030a26) (w 0x62b18001004a 0x228a026c5fb0049 0x4055804d02ee 0x601280ab02ea)) (q (w 0x2026c44300e1 0x60558025030a 0x962ed88bb1825 0x37a04ac1f70041) (w 0x1d743d081af09d2 0x1b5436289ab15de 0xd442d4863b0e8a 0x20fc44588851052)))) (q (q (q (w 0x249441d40ab898a 0x31040ae40df9702 0x209c43b813b86a2 0x2406f887d107a) (w 0x17842f286050156 0xbc424f82eb0c32 0x404a86410af2 0x13a42df40ab898a)) (q (w 0x19c11981bb03fe 0x5141a08947046a 0x11b431689d102b2 0x1be42cb83a680cf) (w 0x1c0308a49154a 0x19c0c58421078e 0x18642f085e30bca 0xbbc2ba8001143a))) (q (q (w 0x21c04a864b093e 0x2e12033c0ab0b82 0x25bc138823f0b4a 0x25622786ed13b2) (w 0x1814055c2730c31 0x5463208150828b 0x5a61aa8b2d1419 0x5d623080fb0909)) (q (w 0x5de577835b15ad 0x2a1417589a5104d 0x5f600082f1107a 0x1f220c2c3510dbd) (w 0x5f624f817d0c96 0x2aa0c5c6410c31 0xbbc00e8579093e 0x12c0be88710c0a))))) (q (q (q (q (w 0x1f44038417d80ce 0x19040a886d90d66 0x5f40fb82e3035f 0x19e24f806709ea) (w 0x5f603888d90c15 0x6ee07d81010dd1 0xeba0f5cb771319 0x16a438d87450b56)) (q (w 0xecc276859283ff 0x8163028a608403 0x8263c981910fdd 0x83630d802d08d9) (w 0x19940b184a30145 0x1a4c506816b05ee 0x1d14143828d0daa 0xd5426b8acb024a))) (q (q (w 0x1fb2051c1a30b52 0x28c3c981030bda 0x1fbc06e87ff0fe2 0x16a432087f90c86) (w 0x43fe863f1006 0xcbc00e4125900a 0x15143ac87fa82c7 0x5ae0ab864d100a)) (q (w 0xaa024c0490425 0x29c41b1402b8b82 0x6c424f886b0292 0x5dc255421d8c9e) (w 0x5ac40180010ffa 0x5e20bbc21d0f26 0x243fa421d893a 0x874402818f093a)))) (q (q (q (w 0x3c607887fa843b 0x2d9a0dec1bd15a9 0x13b41c441ad835a 0x18643d988b3035a) (w 0x6f43c983090c0a 0x1fb400087fd0b52 0x1fe4078880305d2 0xbb400e816b02ee)) (q (w 0x55c402821d0c86 0xb741cc85ca81e3 0x1a6c19b847a835b 0x6b41b189a70726) (w 0x1fb40bb87f902d6 0x190c176801d05d2 0x3c446687f7043a 0x21220bbc157100a))) (q (q (w 0x2dfc41d42278262 0x89c2f085e50453 0xbb400e816b100a 0x3c4466821d0c86) (w 0x5dc1f48157100a 0x55e05888d481e3 0x2b1a0b5c0cf1489 0x17bc1ec83e10d76)) (q (w 0x5de1cc846b08ba 0x1fea10ec2970589 0x2b64082422796ca 0x123c3028b4308b2) (w 0x23040e441058b82 0x131406e81050fda 0x18141af87fd1686 0x3c43f783a90002)))))))) (q (q (q (q (q (q (w 0x34400e4105891e 0x188402283190393 0x43fe422b8fde 0x8c640185a9045b) (w 0xa0c4ae81d70dc1 0x18140bc84590726 0xe243fa4233803a 0x18e43a1891716e6)) (q (w 0x1e4c278835509ae 0xfb41f484f50f66 0x3c43f788050346 0x8d40a68232846b) (w 0x20ca119c8051606 0x8d63698917134e 0x253c38884cd1065 0x55c0b0868104a6))) (q (q (w 0xb9c3f680ef068e 0x8d41b6837304ce 0x3443b881a30982 0x1fbc3ff87f10456) (w 0x55e00e87f701e2 0x1fbc000852f0ff9 0x7411e816181e2 0x17ec11987f7046b)) (q (w 0x1f43fb4233900a 0x28341aa89068473 0x13141b184eb0f26 0x3c43f7816f027e) (w 0x720b7c4590c0a 0x40c5a487ed030a 0x37433187930202 0x8ac3f781a302de)))) (q (q (q (w 0x201419f87f501e2 0xffc0ab41018466 0x13042fd814f09fe 0x1fd411587ef0346) (w 0x1a2407880b10472 0x1dc434087110cf2 0x1fd42fd801d01a2 0x9e43f640d18472)) (q (w 0x34408d80ef029f 0x1fbc0d180b10fee 0x53408040d181e2 0x2bca068c80501a2) (w 0x1ecc12c83630766 0x46e27683628203 0x34606888e10389 0x1fdc40285fb0469))) (q (q (w 0xb2c00e414d81a2 0x35615d80d482af 0x72066c0cd0039 0xb1c00e40cb8196) (w 0x34e069801c82df 0x720c2c2c90039 0x79400e41c583be 0x79615d82f283bf)) (q (w 0x7b20f3c2bb03cd 0xcf400e41ed8576 0x8d656e801c8467 0x7211dcac50039) (w 0x23bc00e423d8a92 0x99e5a4801c84a7 0x72135c6330039 0xaec12e426d901a))))) (q (q (q (q (w 0x9be15d868484bb 0x72138c2830039 0x1afc00e40298052 0x9d6479801c84e7) (w 0x7203fc2bb00fd 0xaec47242778656 0xa0e15d86c684f7 0x720ebc1d70039)) (q (w 0x22fc00e428d90ba 0xde15d8036853b 0x720e1c1c30039 0x19400e411f823e) (w 0x7601e801c80cb 0xb0201ec00110ed 0x2a1a0f8c2d703e2 0xa8e445829f8aa6))) (q (q (w 0x22140fa829f010d 0x1fdc1b386690002 0xa7e360871905e2 0x154c2d4853d0441) (w 0x159c0e081e68557 0x164155888b0c8e 0x22140fa801b03a6 0x17fc44186430002)) (q (w 0x1fdc04b83670cd2 0x28dc54142b185e2 0xa7c0f842b78ace 0x7d442988870626) (w 0x19a45088001110a 0xbc43fb809706ce 0x1cdc0f842b18562 0x1d7403b88808577)))) (q (q (q (w 0x6a40ec829b0102 0x1e8406e80e101d6 0x288c16b834506ae 0x214c3e7888705a6) (w 0x1de19b86310b0e 0x222c5918553053e 0x220c15b88d10b36 0x18c4316861b0bfe)) (q (w 0x19a40fa80970f9e 0x221417887f706ce 0x20619b86430002 0x2f7c2f581b308d9) (w 0x2c406186fd10e2 0xa8a0d4c643012e 0x1fdc000888504ba 0x220c0fa86c10e32))) (q (q (w 0xd9c33480970bfe 0x444282f10fee 0xa2c02c81f08537 0x1a840f8c21f0442) (w 0xd5c0ec82bf0d6a 0xb4c42988870616 0xa6c16b80eb01c2 0x974445855303ea)) (q (w 0x25c0d485ff1106 0x444283670cd2 0x1ac2110c2f10fee 0x5ce0fa82bf02e6) (w 0xaec145c0590555 0x1dc3bf81730642 0x186c30e824d1646 0x16a41ab81d90b3a)))))) (q (q (q (w 0x88412f86310c5a 0x221c12e888b0aa6 0x220c32188530f9e 0x38416981a90bfe) (w 0x25c14d82d701d6 0x221417887f703ea 0x1de1b386690002 0x1bf415f830b0561)) (q (w 0x76403b80810efe 0x221c07082d306ae 0xa6c16b80eb10a6 0xbc43fb81f5012e) (w 0xd9c3348001110a 0x21c2a981f080ef 0x76403b86b50d42 0xb5c1ab80e101d6))) (w 0x214c443829b05a6 0xd9c33481f5012e 0x444282f10fee 0x3bc09711ce)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,231),(1,1491011),(2,1744497695669990578228173090111492),(4,16979255381),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,77380587638373577205080233),(14,71637304380335269904613428),(15,1589821251701178373),(16,16913277052),(18,4169401060402500108305),(19,9335065929424517562561),(20,9335137994716411568180),(21,1974465),(22,41542878105493658759592678039093420166),(24,176478126465056),(26,1004356049392091168),(27,8560320691627042865205),(29,139104396026024),(30,14227914836),(32,594269253495078621742218313783),(34,9298023796647515365416),(35,981900731069595794),(36,1035927981128999063),(37,1384533),(38,1080987620258488526),(46,4612122911576070422557),(50,7822090597270244720668),(51,1843369),(53,139104731668693),(55,15302557749),(56,131956026753228),(57,8302016733900568805522),(58,389300641935232441916208542080267184160785),(59,14362878038),(61,562985691240513565),(62,712789),(63,139103723774005),(66,9076798002144061571207),(67,1581168),(68,131955623329879),(69,138552828133500),(71,62569032400989367489888392),(72,7674566198024459092103),(74,42540407629094653273488819960795529420),(75,1581108),(76,132506520928461),(80,436896996973273136),(81,279806489213181894436600406038),(83,125909182669013),(84,508967235394805791),(85,1108013066783227957),(86,125908511531156),(87,8855450583504914628740),(90,423386197285666835),(91,46525130010744942251767831227258896415),(92,1823994134915096582),(98,981902930092851399),(99,138552828133429),(101,117107988783156),(102,86321663090740),(104,1135025314872434728),(105,117107988668468),(106,702643465285042229),(107,14563328053),(108,8744738593318865789014),(109,16913211516),(111,633901773896658350518551879890),(114,8302034751047588880529),(120,12953387048),(121,9224385467181551575197),(122,4169428083101386858537),(123,500916249433740747871160036878566971506754),(124,968391030155264159),(126,8302003219251651166355),(127,131955623329845),(128,609131789255685063614542299176),(130,7933059310782297727016),(132,154487893909536),(133,117659959279767),(134,1080994217999245484),(135,3449191),(136,100066162040855),(139,123158255108150),(140,16913277029),(141,67405658192317795200655400),(143,9298118361792853803060),(145,74357239914028594649202823),(146,9482594820175705374760),(147,138546787041332),(148,255035295425001063863829135382),(151,32156158279432902574545803394912750932297896951826),(152,140753999012056),(153,9445746394417134575775),(154,6510010399),(155,977386678698819648),(156,633899657944365072098554118307),(157,4169428083102863335479),(158,1139537164662710374),(159,9076770979996205965462),(160,8194373286364155847656212084916256),(162,1044958823105355829),(163,1384500),(164,9445746396066468855967),(165,240186059803931909357631078412),(166,138549740183592),(167,92367365783592),(168,1139534415682822360),(170,1080981019094589574),(171,846774597487591476),(173,8560262142083846406279),(174,170430141308983),(175,123159530176565),(176,756658069551112232),(177,106115556941876),(178,1139543209761308724),(180,508963387104264223),(181,7859069666459330330664),(182,1612350795918647366),(183,12684795956),(184,77379554463065167451381905),(186,9076798002144061153427),(187,70126147119328882568003624),(188,116559507857448),(189,8412719718539650654308),(190,594281344856536917092724703367),(192,53331683106847),(193,123159530414176),(194,11074183220),(196,125909182619796),(197,1139545961226051800),(198,123627313031444987096932384),(199,119308286607400),(202,4169428067157327216671),(210,34155733495845923638968337),(214,9445872508401109106901),(215,1139534415682797781),(217,14563328084),(221,7932964730244871258176),(222,60479649538079),(223,1787965339640979460),(224,9445818460808271995045),(225,9335133490566223077428),(226,125905424130100),(227,972894628037574769),(228,117108525670452),(229,1499188),(232,122113314206249757130063904),(234,138549740216360),(235,972894630654926900),(237,1031443075212312709),(238,139102785028150),(239,125905155432500),(240,9298113844446847803421),(241,8782540869556344792471200375939080),(242,105565331456053),(243,774711505958502453),(244,954848891298914397),(245,4058752127206559244326),(246,1026915284114505781),(249,197369921331294),(251,1384573),(253,4169428084752130695209),(254,131956697071669),(255,1069678725566299741441546174526),(256,4422100148680436111855486193811601),(257,122113314174702018944639008),(258,1013430327178879174),(259,17614238568165740544017971682778382365),(260,864783498035396641),(261,756683909819277361),(262,5131999341297973902823682334802054),(263,1035927981531660455),(264,3578961118364319539222),(265,1035927981128999046),(267,495449291633688608),(270,4564077015301608681995395000311848),(273,609134811717862121814629720211),(275,968391029148123176),(276,633901773896658345570548203724),(277,64382384200889967424544808),(278,11275124776),(280,131952670531624),(281,139100905775156),(282,972894631594532916),(284,117659019157544),(285,968361341596360756),(286,118761551192116),(289,257509664014224383754369138696),(292,29319919527907518755242016),(293,1139545961226051797),(294,102266259734690),(296,96725429056282854917668884),(297,972894631594336308),(298,197369719693367),(299,3992312526887182991684512591041003833197608992),(300,9076784491345179041942),(302,1139543212245188661),(303,1153060606586691772),(305,1135039063399170237),(306,131957302001805),(307,7859069662060276514856),(308,111225344864159681416273961),(309,959348643239198748),(310,1139548159778988084),(311,70126147096801535897665589),(312,118211795263540),(313,7859209280796557885492),(314,1044961022799028276),(315,9445872472114070831156),(316,1499261),(317,633901773121796015282944852021),(320,1441187618040913952),(321,702644564997996597),(322,33248928320056223494045713),(325,4169428053962516627461),(326,4868352778273971378809521342300212),(327,257511175503508768520681955336),(331,120411020501140),(332,37480722248663321169739820),(334,1080950232232017972),(336,72844643581776435227148424),(338,4169401061502011752465),(339,391847256132943892),(340,139103322202327),(341,4169428053962516627464),(343,4169428083100715655199),(345,34156250018198482768502816),(346,138553767297064),(347,9445872508951535845564),(348,10920981455571303841809),(350,51682885509175),(353,131956697890928),(359,4169432591648816554025),(360,19647332212727234408218646),(362,16912220213),(365,139103590449315),(366,120411020501188),(367,1031444175261311109),(369,16912449632),(370,125358553669732),(378,247718872373968916),(381,38551993385850399525043654512704888896),(383,8052963448264860111174443603329053),(385,125357211492416),(392,1139528367697264668),(402,1026874047126208553),(404,3468379728164182794262),(406,3579091736497073070109),(410,140752589611215),(412,3481969),(413,12953026612),(415,138549740085288),(417,28412044404924499362005014),(420,3837386685926659776553),(422,14905446628856175190060),(430,1499237),(433,981897982156013608),(434,15302557821),(436,954843394345042045),(437,117661972824128),(439,176477455261751),(440,125359359688800),(443,4169419059958408093725),(448,8191327264457945768071),(451,887298196832829572),(452,122060220833954),(453,950348591616016516),(454,124804368744580),(466,555406626740450912682315862942615488167965),(467,1026937276964839556),(470,3800452665380647993351),(472,7969961830870936502385),(473,981902929958592674),(475,609131789255712101701691908151),(482,138551350698048),(483,1035945575865442438),(487,117660696887350),(489,74357498236005668710121607),(497,8302003224201131188381),(498,11806353092076257116189),(499,8276094665860639745236720230613024),(503,80273342496881),(506,15436906723),(510,1585320401457225760),(518,125359358738485),(519,108211847831768195266109472),(520,12986944721041146249247),(522,20605184100368234123130393486312914948),(523,9076770979996205965471),(539,277330608654923736974124138512),(543,9445818456959042052255),(548,9445818456959042035872),(550,123709487833223),(555,1044953874766020741),(571,423374103127523359),(575,238048629940246),(577,999917878962077846),(580,123709488226454),(582,9076811516241478590662),(592,4169428067158266970160),(594,138552693194805),(598,118761551274117),(606,4058752127206357917737),(609,2515281262251981731506388558430236),(613,12986944727088862855199),(618,1396151622304055327),(620,210014103625815),(622,4058675545121031979039),(623,436899745752342559),(631,125355600879656),(633,5192853997446933175976016775487649),(641,138546787311701),(650,9076798003793396162710),(652,8302007724499002450065),(653,9335137996365948010660),(654,1139536614907355324),(663,463924093772111927),(664,1080995317578129614),(666,2941237),(667,487325227694884052937059739584920042668135),(669,125358553333813),(695,13577312604388663361577),(696,792349633234360415119676465200),(702,140753999110357),(703,2150098845719447346883892655210500),(710,279807698175895012607363776544),(716,126459138850869),(719,1153060606586658989),(725,1720437186572705854),(727,131956831281231),(731,31133418816193965720936477),(733,131957436235982),(737,131407076245681),(738,279807698212788500753776361504),(739,4169428084752600662048),(741,1153060608935755995),(747,292768063391186961),(748,495449291163705399),(749,1261061224729313297),(776,11806353092076122857501),(777,1139536614907355284),(779,2213847999418753777672),(787,436895897662758920),(809,118761551274131),(812,4169428079253096161311),(814,1823994134176776196),(819,1108009217821393103),(822,77380587593330982787858601),(825,123709354033357),(829,3449113),(831,3514649),(832,3547417),(835,3350811),(837,1134975281657290807),(840,3514655),(843,34155954888307702462160927),(845,9445872495206566756540),(846,125348620976181),(847,2892073),(848,3481897),(849,423386195876282387),(850,3547433),(851,72539681652918763341316112),(852,1783483730447679532),(853,123622995624126564679286804),(855,1000289707808124493122297569312),(857,1153045214564884687),(861,8560320698775210991749),(866,3547447),(874,3547457),(875,7563885733583007129735),(877,3318087),(878,14942340130748496445506),(881,14610298737421724516418),(882,1026900988382969956),(883,954843394345042004),(884,864771401797632064),(887,53332152926263),(889,5838921759),(890,423386195876298772),(893,116561117970485),(895,130857387729111),(896,7932955736241568268438),(897,1134987379439861884),(900,210021687107687),(901,508963387104223273),(902,1157564206682734645),(903,131951194325124),(906,128107332632660),(907,125355600551976),(911,436884901539864605),(912,963850593599782998),(914,1842020080779714564),(916,77380144799411771631329440),(918,819735405523927094),(919,138551418126390),(920,1035908187637710950),(921,1008886589873487968),(924,116560446799925),(925,508965588745044016),(934,954843394345042021),(939,7969952820925654245509),(946,1130522268155822230),(950,1612350795918270505),(957,292768063391170577),(967,123314344747336099095494722),(968,1026937273072009348),(973,71637415128356456358346950),(980,1153045214095073440),(984,633893310161398324366849335350),(988,1004350547807092756),(990,1396172513025007638),(993,1445708812404686877),(1000,1153054010859307221),(1004,140753999012065),(1005,16175079639),(1007,1135023664128901252),(1009,12987016787980898795549),(1017,1153045214162182304),(1024,227056735281246),(1041,981901280825409620),(1060,125355600289832),(1064,15369674915),(1069,1139542662221308052),(1071,72241878047170970334658756),(1074,1153056760108163285),(1075,14905446628856040898589),(1077,9445746394416597434527),(1078,1966243),(1079,436895897662758934),(1085,1819512527936544812),(1092,1031443076219117701),(1107,227055661408278),(1113,77380587557302186171629781),(1118,210013029589023),(1120,819747495520755752),(1121,125354794983452),(1122,3383639),(1123,3383607),(1124,1265545583842869270),(1127,14295908548),(1129,11437445230550092947487),(1131,210014305050686),(1133,123709488275652),(1134,1080969473349263401),(1136,14430150804),(1137,138003206545556),(1139,138552827101237),(1140,3383679),(1142,1724926489730007071),(1146,141304223498304),(1147,141295566454848),(1148,140754468921580),(1150,4169428086949677555753),(1151,279804976653788186213557207060),(1152,34155954870289456265691158),(1154,999917878961578119),(1156,1855536379099480096),(1159,8560320693277451403400),(1160,1139543212245663940),(1161,140753999036629),(1163,3514721),(1165,633901471333153050184327495877),(1168,1261055727171272711),(1169,8892375597402098376839),(1170,118761551708365),(1172,999917878961758343),(1173,210013029670967),(1174,436896994758410260),(1177,391848904930623519),(1178,495431697299800096),(1183,1441187618577842208),(1186,633897843965308315147845894174),(1187,1035950524204638342),(1193,106115086336040),(1194,76171182117838041390915780),(1195,1044953874564694152),(1196,3416373),(1197,959375034739507253),(1198,9076770979996205572231),(1199,1139536064413335652),(1200,1139543212245655728),(1201,4058707070319363227680),(1204,9335178524913900683425),(1205,3383655),(1208,495431697165639709),(1209,1860047126223708230),(1210,4169428067158266871840),(1211,140754468921532),(1212,227055460081686),(1213,3579091739247999451158),(1215,132506520920279),(1216,1261054627659563013),(1217,125357210992693),(1218,117661971955765),(1220,125356539822133),(1221,292764215570382880),(1223,227053513662502),(1224,292766964819214368),(1225,1261030437799829509),(1227,1261037035473600517),(1230,1044961022799683748),(1232,125356540403766),(1233,1000352269719158940294464241696),(1235,963862685744357416),(1237,1441214007528054801),(1238,188573828309086),(1239,1002816059063739972813825572870),(1241,227055460081734),(1243,11363487112520941248532),(1244,9224371956382669463709),(1245,8560262145932203794567),(1249,1139538264443338957),(1252,3514711),(1256,1153054010859233440),(1258,53330005245983),(1259,29319919527907518889558048),(1261,140753059373269),(1262,6715317457704702353462),(1263,125354929201182),(1264,8744801644812892143752),(1265,15238046558150294536286),(1268,9445872508947844579485),(1270,210013029621815),(1271,11806208965891655467037),(1273,138553766936629),(1274,981899629007347752),(1276,1787965337157812228),(1277,1860048775423991895),(1279,1261061224729329681),(1282,1080949679992774677),(1283,8276094662233603991441753449431069),(1285,9445872508400907755668),(1287,16980517079),(1288,11363433064927097757716),(1289,1720437186975457367),(1290,105563586043937),(1291,2398324448454615752712),(1292,2287643984012358369288),(1293,116560447381558),(1297,170427993604127),(1301,31433842382079912250097672),(1302,12987016787981436035104),(1304,9445746397715736289437),(1309,11806479192865823260701),(1311,1842008535035191302),(1312,4169450606599027941417),(1315,2398346971950310670356),(1321,210012559908895),(1322,819740899793092629),(1324,210014305050718),(1327,9076811514592278274198),(1329,1157541660789178452),(1331,34156213174255431560249392),(1336,1153045214162165920),(1346,1080990368634101844),(1350,3800322046148986871840),(1353,1080943079768596521),(1356,1044953874766004359),(1359,210012559884319),(1360,292764214899236872),(1362,1153060609606951141),(1364,123314603042287727034376258),(1366,8892375604549394137252),(1371,1013431976445845649),(1372,9335052420825128099997),(1373,11806425149670160670752),(1374,1657386792460812336),(1375,188022998622263),(1376,1139531116677685405),(1377,3023129),(1383,436899197338763296),(1384,170428463505427),(1385,116558701961237),(1386,1720435537305067551),(1389,7969930302377627287687),(1396,1108007568553975958),(1397,8560262141533486194824),(1398,170428463505439),(1403,1261054627659644933),(1406,8449590689239293116622),(1407,8228220751505920745605),(1408,118211795779732),(1410,108312969494662),(1411,279807698175895011507852148768),(1417,279805884528767029303580983304),(1426,972895731106373767),(1428,4169428083101185531945),(1429,423374103261970464),(1437,6752265023136403062824),(1439,14430150861),(1445,9335137996364537782321),(1449,170428664832022),(1454,14610298741271156064322),(1458,15369691349),(1461,1139536613564719249),(1462,8228216242957416915008),(1471,125908578640082),(1472,125909182619858),(1474,9445818463007429894320),(1476,132506252460192),(1477,5132058759699407531524040141357188),(1478,188022327394359),(1481,125358687567925),(1483,118761551708293),(1484,188022998622275),(1486,59243416400319521383055493),(1489,1585329197751713809),(1490,8892375597402702774408),(1492,140754468626620),(1494,1153060608667033761),(1495,1261061226339942420),(1496,1441187619047702557),(1497,123709354033300),(1498,14905446628856040955950),(1499,1013431976446238880),(1504,574473397422916649530787659940),(1506,4169428061659299364886),(1507,125908578640020),(1509,11806353092075787296797),(1517,1139528367697477686),(1519,1153060609606557853),(1521,1031443076219551892),(1526,123709488275589),(1527,53332152950839),(1529,1026900988382969981),(1532,138550679609398),(1533,508963386433019926),(1534,391848905400385556),(1535,138553498271829),(1542,5054687129612434276374),(1545,1585329197751697425),(1548,1139523418888609949),(1549,111225344864159682556985361),(1552,34156213156237184156049425),(1555,4169428084750654242847),(1556,128105319268406),(1560,1008892084880941089),(1566,1153045214162182303),(1567,6715317457704299536412),(1570,8449428503021012918326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695528 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2062f28399119d 0x5ce0fc82871315 0x15b430c80811309 0x2062ff80d71106) (w 0x35e01e80091109 0x2ba026c4390099 0x17bc5f140af8476 0xf840218273051a)) (q (w 0xbfa021c1d707b2 0x1b2c36788c50cf6 0xf944f7887a8353 0x67436e86e30352) (w 0x6a625f84b5099e 0x24844fc80b90d45 0x264c1a5887b0d52 0x4241f289ef0502))) (q (q (w 0x133c0ce81a90062 0x2ce05986a28063 0x3f405cc4590ce5 0x4e41c340fd802a) (w 0x17dc381864511b6 0x2d945f686e50e1e 0x124c22c8b250c1a 0x5a07ec0b901fa)) (q (w 0x12242418015005a 0x17845cb828301aa 0xb605c84590926 0x41c52f80c5090d) (w 0x31624986670246 0x2e407e84590c0a 0x13840168514820f 0x8f404f8489002e)))) (q (q (q (w 0x3e05c8493001e 0x2e2c37285f7023d 0x113405c8b6504e2 0x139c24684590cce) (w 0xb45cb80d4805b 0x124c00781070c0a 0x113c1f1400f88b2 0x181409180c50e1e)) (q (w 0x124c00784ad0192 0x11b405c80fd08b2 0x212a007c4590926 0x24281402d810e) (w 0x2e629886fe813f 0x1c2062c5fb013d 0x18fc20c85ef1386 0x1a6c1f083dd119e))) (q (q (w 0x22345c9839905ba 0x6cc178883f0632 0x20fa07ec57910e2 0x2e4a083c31705e2) (w 0x41c3bf80c917c6 0x3f4030872108ba 0x32643881b30036 0x23a400088d71109)) (q (w 0x3f61a8836d0d96 0x91c55281ed0541 0x1ac4f485e1047e 0x7bc07e888b0c7e) (w 0x1c8403081a31322 0x22043e78653095a 0x20a4178883f00ce 0x41e43881b305d6))))) (q (q (q (q (w 0x21c42b68399006d 0x6cc5e388708213 0x26742f7846a823f 0x6cc08f81850247) (w 0x47e43883990ada 0x21c41cc81b30245 0x36429141238ada 0x8bc2f783e107ba)) (q (w 0x48c01b82dd119e 0x36608f88710732 0x163208fc077107d 0x12d410341238526) (w 0x61621e8ada8273 0x6a6287808d0bb9 0x17bc22e86bb01a9 0x15a41cc846b08e6))) (q (q (w 0x1845d2801283b3 0x116c137838b0132 0x11ac44486530bde 0x7642b4839910a2) (w 0x4c21d815a83b3 0x21441c5846a82b7 0x75e1cc81d903ae 0x56e0ad84451531)) (q (w 0x7b613a85ef04a5 0x7b41cc815b03ad 0x2dfa0adc56903b2 0xf720adc15b08b6) (w 0x11a0ebc3bb120a 0x56a023c45d08b6 0x17c0c2415b893a 0x173c56185da830b)))) (q (q (q (w 0x1c120ecc293086a 0x248451f41ed93f6 0x26ca0f8c3e70d56 0x130a0fcc4cd0756) (w 0x27241fe874309b2 0x25e423c897b0e0a 0x81e48084cf0b52 0x85a051c0e90145)) (q (w 0x46a074c5a9033a 0x834240411b89d6 0x105c4ae811b00e2 0x11643d9806b124a) (w 0x1dc208dc6050922 0x1fbc0b582670e3e 0x2f8c3fd416b81e2 0x41426b816b0d2e))) (q (q (w 0x1ac00788030ff2 0x3c43f780010ffa 0x1e4c302849108b2 0x1a5c113416b8236) (w 0x1ff40358803020a 0x1e4c07887ef0002 0x5ac04284c50236 0x41622c86050922)) (q (w 0x13942708afd09dd 0x1fe4402849108b2 0x1ecc1c4810501a2 0x1dc44b8814e820b) (w 0x1ff42d480f10fde 0x1464023411b8002 0x794020823501ca 0x46c0d582790fda)))))) (q (q (q (q (q (w 0x170424d80f10fde 0x10600087fd0b52 0x200c023c64b0fa1 0x1cc28540418082) (w 0xa5c32981ab046a 0x10411580450632 0x126c07887ef0f66 0x13428440418c42)) (q (w 0x1040d7802081cb 0x54407240418936 0x5a2072c49b0c82 0x43fe8ab7008a) (w 0x24ca022c0f10fde 0x200c07280450416 0x4143fb80f10fde 0x61c02087930936))) (q (q (w 0x112c10e4047808e 0x13741b6820b0456 0x1d1436a83550936 0x201408287f714a6) (w 0x200c10480f10fde 0x1434320864b0462 0x126c07880470a16 0x502020c0410f26)) (q (w 0xc6c1878867050e 0x13f421786dd03a2 0x20040ce86cb0e0a 0x200c07484bf096a) (w 0x14bc3f6860700d6 0x43fe87f10ffe 0x1fbc0a681050fee 0x1fe408289a701e2)))) (q (q (q (w 0x14bc3f640478082 0x3c43f780010ffa 0x3963fc81050fee 0x54c0bf40e98082) (w 0x69c59d80790122 0x1e4051879280f3 0x1534610874f13ea 0x12b40e381ad1416)) (q (w 0x17042d4849d1226 0x43fe87f10ffe 0x1dc44d380f10fde 0x1fdc074814d008e) (w 0x1e602087f9020a 0x53403c806b1005 0x70a03cc0410ff2 0x1e431f87fb0bfe))) (q (q (w 0x11c3b880e90c0e 0x10602087f9029a 0xe640e5826f119d 0x127425680410ada) (w 0x106023877101d2 0x15b41cc80370395 0xdc09d87ec806f 0x3c43f780010ffa)) (q (w 0x10426281050fee 0x82c1eb8092806f 0x16a44b1818b084e 0x434132825b06c6) (w 0x1a6c12f88c10bc2 0x7940b789690c62 0x172c0268511030e 0x43fe864110b6))))) (q (q (q (q (w 0x10426280f10fde 0x11e01b849d0b82 0x1e608281610fed 0x2122023c04701c9) (w 0xde02381cb006e 0x1794316816f1765 0x1fe403581e50bc2 0x18fc07887ed00f2)) (q (w 0x1ac30380371006 0x1fba01bc0371006 0x10426280f1057a 0x11e08287f70fda) (w 0x1f6203cc0370569 0x5343fc80470c0e 0x5da023c079006e 0x11c280849b0ada))) (q (q (w 0x10401b814d0ff2 0xde01b81d48083 0xde01b80410ff5 0x68c12b404182f2) (w 0x27c2d487f10ffe 0x1f62023c0370fea 0x1fdc03cc6050c82 0xdc3fa809f100a)) (q (w 0x11c3fc40918082 0x1d0c08789170122 0x3c43f78a590e7e 0x14d429c40478082) (w 0xc2c0f783a9057e 0x18bc3808487039a 0x17a42f885ef0a56 0x4044e1859b072a)))) (q (q (q (w 0x72c3c980c30206 0x17141a288c106aa 0x62c3fc85a90346 0x3c43f78605092e) (w 0x10404f87f7100a 0x11c2a680370fea 0x1fd401d833e8083 0x1060208803006e)) (q (w 0x11e4bf80d10ff1 0x1b603680cd02cd 0x11a020c0410459 0x183429b40478076) (w 0x181409284848123 0x11410589748127 0x17bc2fc8092808b 0x10426280370fea))) (q (q (w 0x181423a818f0262 0x1e4c10480448147 0x72c1f788c101f6 0x18842fd865104ea) (w 0x131424280850126 0x15b400087fd0082 0x11c40180f10fde 0x181423a818f0262)) (q (w 0x135c3fc40458146 0x24141ca879302fa 0x21626281d71252 0x15b40ed80231781) (w 0x8c4f04093873a 0x148c04985270766 0x117c042838b073a 0x15b4051804508c2))))))) (q (q (q (q (q (q (w 0x13143d98047031e 0x1fd411c84750082 0x77c0ab4041806e 0x11e3e18610808b) (w 0xdc3fa80410e2d 0xfc041827c806f 0x18743b2824d0092 0xde41bd83750c5a)) (q (w 0x8dc43681b90c92 0x3c166879b07b6 0x110c202859f0266 0x16ec324849314e2) (w 0x166c000859707d2 0x1d845088074807f 0x17fc348889d0f06 0x2bb435e86c312b2))) (q (q (w 0xb3400180e706b6 0x9f2020cad313be 0x10413b837b06ea 0x20c03380370426) (w 0x42dd803f0776 0x6dc0dc886d098a 0x167c2cb859b0a12 0xfe4221813314e2)) (q (w 0x3c32482cd07d2 0xcd4013403f8926 0x1ea201fc649007e 0x10601f8649175a) (w 0x1040138bad14e1 0x9e3248493007e 0x6c40a4886b1045 0xd6c2f1879f1386)))) (q (q (q (w 0x154c25e87d90ada 0x2401e8a850a76 0x19c07880010c92 0x1dc04385c1093e) (w 0xcea01fc097004e 0x29c13d40418c42 0x13cc28840498932 0x126432485cb009a)) (q (w 0xd6c594889a80eb 0x17fc44187a500fe 0x1d43598c3d098a 0x19241b3802b005a) (w 0x10401f8499004e 0x352013c067006e 0x1cc3598bdf15fe 0x62402485eb08ba))) (q (q (w 0x9c4288b81014e 0x192401f84990082 0xfe2ff895e804f 0x1061b783511761) (w 0x80a024c1f302d9 0x2ada039c9970cba 0x7843c640758926 0x2774413407f83d2)) (q (w 0x3416f8aac8107 0x14942f4862a810b 0x24e2c885670c7e 0x251c00383a71531) (w 0x18a428485970f36 0x18642f0844f0002 0xec3208573093e 0x1c2c4454007842a))))) (q (q (q (q (w 0x18b2051c001110a 0x1c061c46d02de 0x127c30c85e10bca 0x15cc31f88830bfe) (w 0x21c2003c2150076 0x19c01b404b8096 0x181c0f24007800e 0x16430b40cd8c32)) (q (w 0x9745c940bf817e 0xec19240d1842a 0x1c440821501a2 0xee0a38036800f) (w 0x19b2068cb93000e 0x18fc0688aa50032 0xda00cc007006e 0x1e00c80070096))) (q (q (w 0x10d42ed8ac30b99 0x12e01383ce8033 0x72c30081091725 0x344051882881a3) (w 0x1c01b8077107e 0x20a2072c14701a3 0x222c2d482eb12e2 0x3a61858001110a)) (q (w 0x3940688601020d 0x3ee175882881e3 0x1c07480f10efd 0x3a608f830b01a2) (w 0x7fc23f80c9037d 0x2ed42a786a90db6 0x3f4441830d062a 0x214c443860101b2)))) (q (q (q (w 0x68c0b983510af2 0x444280671102 0x20fc04080e90c2a 0x222c06880e500ee) (w 0x1e06880fb000e 0x1c8a03bc1c5006d 0x8341d940819002 0x3261dd8459167e)) (q (w 0x1d7a068c1a31861 0x283c38740d98346 0x3a6007836881cb 0x2e242ee827f0ae1) (w 0x24ac31b84c50b4e 0x231c36286cb0e8a 0x1efc0fa835105b2 0x192c04385730e62))) (q (q (w 0x1c84077844f0002 0xe1c01b83ef0e1e 0x394074870281e3 0x3a6428838681cb) (w 0x30a07dc3ef010d 0x19c2f085e5019a 0x1fa4322806b0ae6 0x3ec387849917e6)) (q (w 0x7dc07840c3870e 0x146c30387030e5a 0x1c3c325856710ca 0x30c0728b05071a) (w 0x181c078872c8187 0x192c04f87d900ce 0x1c8406186e70e1e 0x2341ef40cd81ca)))))) (q (q (q (q (q (w 0x177c1e38511055a 0xfa4202808700ce 0xe9c227849f0ae6 0x30c000864b019a) (w 0x9041f7870f01ca 0x1fa2033c387048a 0xe1c3878bf3141e 0xd743dd408d8e42)) (q (w 0x1efc00087310a5e 0x1ccc372838701f6 0x3a4033c08d00ce 0x19c28d87de811b) (w 0x234387838d160a 0x19e033870f0ace 0x127403585e508d5 0x1b943a680670e1e))) (q (q (w 0x236381806705b6 0x233a061c2f1006d 0x236046838b00ce 0x132066c577006d) (w 0x9ac032404d889e 0x39624a820480cb 0x362074c4ed0701 0x69c36b40d9833e)) (q (w 0x3ee31f82b681e3 0x88a07ec4910761 0xd4410840a5814a 0x41621a81a48203) (w 0xbea083c4550351 0x16a40544109834e 0x43e2bc80368153 0xda08dc56b006d)))) (q (q (q (w 0x18401b411f85d6 0x18610a820e806f 0x1a2092c21503cd 0x8540f24069842a) (w 0x50604f82068267 0xe34488808d0f21 0x236381870f00ce 0x98409241478bf6)) (q (w 0x41a0a6c5230a4e 0x217c1ec8069128e 0x113c24f803b07c2 0x40a380670ae6) (w 0xea034c70f0c96 0x2fbc3744107828e 0x1cca0a7c3ef010e 0x1a623a814f00d2))) (q (q (w 0x51c03481cb0e59 0x53e0a381ca80d3 0x234580807b04d5 0x439881f500ce) (w 0x53c39680970dd2 0x51c0348721020e 0x27ca033c08d06d2 0x4452406982b6)) (q (w 0x2134507883e80f7 0x2f7a046c02d010e 0x115c03341078c36 0x144c298841d07a6) (w 0xee430486ff0ab6 0x53e385803a828f 0x19a0a6c5ef0299 0x33e4708653019e))))) (q (q (q (q (w 0x546144834d05a5 0x54e02c81d30485 0x586148887b0941 0x1b34112811500e5) (w 0x1adc4ac86a10cfe 0x5840e789b70d6a 0xa442a981530cba 0xe640a688ce80e7)) (q (w 0x5c03341158ada 0x209a006c00d0026 0x4e41e802705d2 0x3200bc02f0249) (w 0x13a4006402f8892 0x6ac3a441538292 0x440334161836a 0x1042005c0150016))) (q (q (w 0xa5460d4011885e 0x59e1ce8b9c802b 0x28b400884cb016d 0x77c03181668023) (w 0x5460a889a2816f 0x59e388871b081d 0x1c20b4c8c9175d 0x5ae00583b315d6)) (q (w 0x2920b9cb6503f9 0x2cfc5b2800d07ea 0x116414180d5027e 0x116424888e1172e) (w 0x4fe2fd84a4814b 0x148a0bbc4eb0019 0x2a942f4851b002e 0x80400640178b22)))) (q (q (q (w 0x5e60058ac116d6 0x16c00a81e30e55 0x17fc43a81790eb6 0x209c3cf81030346) (w 0x125c38585a9184e 0x238443e85530522 0x29200acad30162 0x5e2052c6050002)) (q (w 0x159c00b4103892e 0x4f444840178c7e 0x5f6007888e827b 0x2062c380810add) (w 0xf20bfc4970261 0x237400c41898e16 0x5fa00cc84b0eaa 0x4d43d3417f8c0a))) (q (q (w 0x1a0448b8010826b 0x30a2008c7450e86 0x161c533418f8bfe 0xf841d480230a56) (w 0x25ca011c39d08ae 0x173407287230752 0x15b4011842d009a 0x135c15740e5892a)) (q (w 0x67e0058388833b 0x10a07cc00b01f1 0x2c06440438016 0x3262ff82988017) (w 0x21da0d2c0b111c1 0x30c32841a78c02 0xea412a816c8353 0x16a422c8605076e)))))))) (q (q (q (q (q (q (q (w 0xb34013813282db 0x6be00081a6835b 0x6c63c5871f0f59 0x11644928b6d033d) (w 0x6f43cc86fb092e 0x30c42288410b52 0x6a44ed419f8002 0x47c41041a9821e)) (q (w 0x5120cfc19f0186 0x5160cf810f092e 0x16640008b65034d 0x5ec3d2419f8002) (w 0x2d941db800b037a 0x181422c816d124a 0x5e2005c5a9092e 0x2d4c3be817981ba))) (q (q (w 0x1b54362875b1796 0x235c49a8745052a 0x125c0d183510b52 0x2dac0b5417b8016) (w 0x5ee300817a834f 0x16a430081bd0f3d 0x6d40bd806e836b 0x3f4052400b8016)) (q (w 0x116424b860512ba 0x514005819e814b 0x5b45b2817c8017 0x2c448815f092e) (w 0x4fa005c1450002 0x2622005c00b0352 0x47c39c811f16ca 0x125c30280ab0016)))) (q (q (q (w 0x5cc07f400b821e 0x409a400b8016 0x15b40ce89de8157 0x1864321813281fb) (w 0x29407e80aa826b 0x125c1668135005a 0x4d42b6806f0c0a 0x2ae16684970c0a)) (q (w 0x2fec0df81d30515 0xb340018a110d52 0x12f41ac835703ea 0x2ba207ec5530b52) (w 0x20043de84c501ba 0x5543c64135918e 0x17fc45180ad01fa 0x1ebc22c895d1162))) (q (q (w 0x4d43588497033a 0x69430280011156 0x2c01680ab094a 0x4c40d6840c8157) (w 0x181405582e311ee 0x2ae2fd800b092e 0x1a72056c72f1099 0x1c3409840fd96ca)) (q (w 0x1a740568605092e 0x2ae05585fb01fa 0x24207ec3670265 0x16a44b588e90e12) (w 0x172421882988123 0x1ac4391825104d2 0xd2c1a980910d96 0x154c1488935068a))))) (q (q (q (q (w 0xa44613879f0b52 0x125c0d18601002a 0x19445b281af0c42 0x125c30285170262) (w 0x561b380fd09ea 0x17fc43a80a50f49 0x67c1488c270c02 0x33c0d84015802a)) (q (w 0x125c22c8b2501f2 0x2c07e801501fe 0x2d940af40158156 0x181424b81310c82) (w 0x2a43d1409185aa 0x400780a51122 0x2ac00a809100de 0x3c07f400b8016))) (q (q (w 0x2e00a800b112e 0x87c1f0844711b9 0x1c6c15586a500a2 0x166c2958533039a) (w 0x561ca85a90aa6 0x27ca037cc270f2d 0x2462fd815b141e 0x2442fd8a0f0949)) (q (w 0x68c194400b8016 0x7e421789088123 0x2ae1a5857e814b 0x1aa443d85b10509) (w 0x14c02b89f90cba 0x15e1a88b2a80a7 0x33e362874514a5 0x239a07ccc451069)))) (q (q (q (w 0x2fa07ec00b000e 0x7b450340bf83a6 0x2ec37a80bf0e4a 0x18c42c38a4081ff) (w 0x7b427c41358272 0xc2c1898321026a 0x254c2a980a501fe 0x20c400188210c86)) (q (w 0x8a207fc001105e 0x244c2f085e5124a 0x11cc22e80d4826b 0x27e41cc801b119e) (w 0x2942ff86e3105a 0x441788310006 0x20dc0ee809f104e 0x3b410b84bf096a))) (q (q (w 0x16a407f80910166 0x4196882f106e 0x15a00dc0fd099e 0x6c0168835062e) (w 0x6e0cd80fd099e 0x19dc38286ab140d 0x211442384cf13f6 0x47c17480bb1072)) (q (w 0xe9202bc001005a 0x3b4071872513f2 0x86455e8b990fc6 0xce448b82bf0242) (w 0x1b4c46289590cf6 0x1b2c36686cf0da2 0x2ec1488abb148e 0x2aa06ac317017e)))))) (q (q (q (q (q (w 0x2cc4eb824901da 0x22b426780310122 0x47c05f80d510d2 0x6c0cd8057062e) (w 0x2a3441a401b81fa 0x17ec00d40579152 0x40fd87848037 0x2ae2fd878c8123)) (q (w 0x1dd2048c0910185 0x24604880b385d2 0x3fe61f80d58eee 0x197402c81d31625) (w 0x1a8c07680730d5e 0x4862678553125a 0xe645f180230299 0x2c42ff87830ada))) (q (q (w 0x16a42c6842d0242 0x12743c38779099e 0x47c2a980d50522 0x1e1407f809f0efa) (w 0x7c209fc78b0002 0x1b3c369867b122e 0x4fc18c811f1576 0x1de43c580d501fe)) (q (w 0x6c005877f0f0e 0x3540488a1481ab 0x2c00d877f0f16 0x231c3de80c28037) (w 0x210400088910cee 0x15b4487409181de 0xd242ff83a9111e 0x21cc061849d0aa6)))) (q (q (q (w 0x21040008891013e 0x24408e80510bf6 0x210408b80bb01de 0x38c07680728123) (w 0x215c08f8291148e 0x20ac00088911126 0x2ec048831717fa 0x244068800b1102)) (q (w 0x6c44b88810f02 0x9c0c7401b8016 0xb3434e40738266 0x4d42b6810f00e6) (w 0x1c004849f0026 0x13d417186410016 0x1045ed40738036 0x62c2f085e501be))) (q (q (w 0x2c003849f021e 0xb8c09983170c82 0x1cc1b3801b09ea 0x23fc4f186ca8083) (w 0x14240c384c51576 0x172c058804d0a22 0x432087d910b6 0x6c24f8607023e)) (q (w 0x2441bb895e8123 0x10430387d9023e 0x13d417186410016 0x10603983170036) (w 0x21f409a856d03f9 0x1c00486410082 0x127c27a800b05c6 0x2ca020c5fb0036))))) (q (q (q (q (w 0x4d2039c0ab004e 0x24624d8641021e 0x2ae27a82e30622 0x4cc30381311185) (w 0xc44320849b0156 0x1cc00584f505c6 0x6e2fd80410036 0x4d2020c0071119)) (q (w 0x445588450c86 0x6140064073893a 0xe644c140ab85ba 0x2e8c3aa81090156) (w 0x6f445387990e0a 0x133c2d4865301de 0x30c4208821038e 0x43c08f849d00e6))) (q (q (w 0x2ce00580410036 0x27c05980c31079 0x1662059c00b0082 0x1ce00080730ada) (w 0x154c0ec81fb0ea5 0x3412d808f081a 0xf5c08680b104ca 0x4d408a85871832)) (q (w 0xba4318869b1416 0xcdc3218107095a 0x2b2047c49d0036 0x1cc04782e303f6) (w 0x1ce00580410166 0x127425681151305 0x1ce039801b0166 0x35c0fd82e917b5)))) (q (q (q (w 0x21fc439883d0002 0x10404f80b300e6 0x20ba039c02d0016 0x2244000811f17de) (w 0x50c0a0408f8002 0x1a0402989ae815b 0x1c4418a830d0d5e 0x14e0d18ba3020a)) (q (w 0x1d4c078895b0155 0x20c405680e300a6 0xcc001852f099e 0x44405640338346) (w 0x68c29780331062 0x12740e3811f0006 0x14e21e800c8067 0xea43af83df12ae))) (q (q (w 0x27243658b8d1356 0x131436188c71572 0x196409d815d0f46 0x71c01b80331056) (w 0x47c087800b0082 0x17bc4aa4033893a 0xe641f080ab919e 0x71c01b89f3093a)) (q (w 0x23c019849d021e 0x6c005804100e6 0x12b408a85988067 0x32201bc001093a) (w 0xd2c55d856f062a 0x1b2c391843106a6 0x133c453858d12c6 0x154c0d182910b52))))))) (q (q (q (q (q (q (w 0x284a059c037011f 0x28fc0f18aa90e8a 0x163407681210226 0x154c26781a30b52) (w 0x26b45cc40bb8522 0xa44267873b0176 0xdc05980bb8aa6 0xcc00580410036)) (q (w 0x12b408a403780e6 0xdc24e840d0167 0x6a019c0330036 0x35c4278879015a) (w 0x10404f887f0002 0x2f6a01bc1a30016 0x1cc01b80ef023e 0x27c019887310fe))) (q (q (w 0x23c01bc00b0082 0x21fc00080d710e6 0x10404f803300e6 0x1cc01b80bb0016) (w 0x21cc43f800101ae 0x2c020809f0066 0x429788a88067 0xdc08f8834806f)) (q (w 0x2c0208073112e 0x2cc0fe40378066 0x6c04f887d093a 0xdc019800b0082) (w 0x6b4059869c8067 0x8424d801b0122 0x26ac0b040378066 0x231c26286cb0a1a)))) (q (q (q (w 0x1ce0ae813b0cb2 0x22cc0ac87f304f5 0x23e24d86410a3a 0x13140ac80810c61) (w 0x172c02685090a22 0x4cc303824b011e 0x4f401b83670522 0x126c320800109ea)) (q (w 0xcc010809110b6 0x23c0fe40378036 0xdc41a86070496 0x6c42d8091035a) (w 0x209a01bc0330042 0x43c30c860700e6 0x427a813d093e 0x8400986410036))) (q (q (w 0x27c01b887d0066 0x1e7a039c00b0082 0x13428881ab0152 0x2f6c30387d90b96) (w 0x21f4039849f0e16 0x10404f80370026 0x427a813d0016 0xcc01086410036)) (q (w 0x1c2c44d401b8bf6 0x20f40ad89828067 0x180400d85c1010e 0x21cc0ad840c806f) (w 0x57436189c9157e 0x1ce07e80370036 0x20655285e90a35 0x209c00d815b1311))))) (q (q (q (q (w 0x23e4432407380e6 0x1f440c387b8811f 0x17945d980b113a2 0x6c06680fd10ca) (w 0x61c56982a68123 0x11e42628b891462 0x1bcc361879f1392 0x24424f815d06a2)) (q (w 0x3bc03980370036 0x11dc3cb409181fa 0x1f443d88187098a 0x165c185844f13a2) (w 0x178401b808f0c5a 0x6c066849b10ca 0x3cc21f802e811f 0x23c16a402f8356))) (q (q (w 0x1cc048882709ea 0x31407e4073823e 0x1a2c41b407380e6 0x6c039863f0bf6) (w 0x1ce08f80fd006e 0x5240a987290019 0x4ca006c49b0892 0x1cc00d85c1010e)) (q (w 0x223c00687a4811f 0x1d5c4918066801b 0x1ac00d409188a6 0x17ec034808f0c0e) (w 0x192c2be40698036 0x5a054c15b111e 0x17ec43f887b049e 0x6c300806910f2)))) (q (q (q (w 0x1974595803700e6 0xeb405a884f017e 0x1a4000860110ee 0x1cc26780370346) (w 0x704092401781fa 0xc2c07d8093073a 0x21fc5318715002e 0x180403480010bf6)) (q (w 0xfc039801b0b82 0x2c30085fb10fe 0x62c063401780d2 0x2c38a8873093e) (w 0x23c303801b0b82 0x3f403e801700d2 0x5e1d480908017 0x6e1ec8a99078d))) (q (q (w 0x20fa01bc1bf0d05 0x4c43f403f8096 0xfe01f888c8027 0x21f2025c01310e5) (w 0x111c0294069801e 0x51c230866680a7 0x1ce24986090172 0x23e00582330c5d)) (q (w 0x202048c00b0075 0x2c03b86450236 0x23c00e847280ef 0x2c0e4823308da) (w 0x7600581c911c6 0x49a040c52f1155 0xb8c5b280410a5e 0x2c42680011156)))))) (q (q (q (q (q (w 0x15b40558042811f 0xac00580db0732 0x5bc28e402b811e 0xb2047c00b0c26) (w 0x1d4a049c52f03f6 0x1dd4029819b0246 0x154c00e82dd085a 0x20d424e83990086)) (q (w 0x133c0e5800b01f2 0x30a2055c00b0126 0x145c04980ab0396 0xa943b140938016) (w 0xb74417805301de 0xe642b680430396 0x133c04988a9093a 0x28aa049c00b0002))) (q (q (w 0x1d7c0cb829300b6 0x20ac02980ef03ea 0x740e582dd0f02 0x12741cc856d0086) (w 0x24c44b88910aa6 0x56c005808f0002 0xac5b280410122 0xae18f85b6803b)) (q (w 0x28a029c0691115 0x2d94414809102b6 0x23e04b883e80d3 0x23a049c0971041) (w 0x1a6005806916ca 0x15b402180a70099 0x225c047c00b0732 0xb64362874511ae)))) (q (q (q (w 0x28e37780ef03ea 0x4051808f1121 0x56c24e83510dde 0x2f8a051c09100d2) (w 0x1742f787750392 0xe64021842d12aa 0x7431085171852 0x28c0ad88350522)) (q (w 0x7624e800b0122 0x74415849b011d 0x211200ec0a302b6 0x2f140164043812e) (w 0x1a4077815b03ea 0x4021801d0122 0x74049800b003a 0x2c0e5401d8016))) (q (q (w 0x3da00ec01d00bb 0x16a440084d309ee 0x116022806680d3 0x23e3c7818d0dc5) (w 0x27fc57b80390009 0x160d082b90bb6 0x2740968059006d 0x189c437804705ee)) (q (w 0x10dc1ff83fb0296 0x137c27c84ff09a6 0x1dec0cd8acf0976 0x4445e403786a2) (w 0xd0a01cc19309ae 0x2aa44f686870256 0x60426b8011159e 0x11e073819306b6))))) (q (q (q (q (w 0x19c49480e902ed 0x166005809904ea 0x298c0bf852f0081 0x21c00e803d107a) (w 0x1b140b384148133 0x12dc02ac0550436 0x19dc09481691302 0x39c26f8a1711a6)) (q (w 0x7d445887af131e 0x2761a881a3159e 0x77c04284eb1371 0x17bc4ae841700ce) (w 0x1fc11d80590bd2 0xf8203fc00b003a 0x9642ea80dd181a 0x77c1ce80850a56))) (q (q (w 0x17bc4ae841700ce 0x5d2042c00b00b2 0x27403f8085006a 0xec45581f506a2) (w 0x283c0bf84970346 0x27c020808d0c0a 0x2c2b380010132 0x20dc5078bda806b)) (q (w 0xd6001801d006a 0x17bc4ae80650089 0x2a3402c830b0be2 0x1df43cf86050476) (w 0xac4ea88710366 0x7d40d1856717de 0x2c00e803d0122 0x21c2fc801d107a)))) (q (q (q (w 0x11600e8a1a8057 0x25a015c0350056 0x59c35340358016 0xb442eb821b0d8a) (w 0x39c0c08aa11446 0xb41a881f50346 0x5a40bc876880b3 0x258a032c02d0ef6)) (q (w 0x10545ae88dd0b5e 0x37407581bf0206 0xd4401d81a30002 0x154168407f8016) (w 0x30403f8a1905b2 0x1e2c02c87ad00ca 0x21c45684bb096e 0xec0fa8497116a))) (q (q (w 0x44548351159e 0x27c020802d0346 0x156005801d10fa 0x1b1432e89ef02a1) (w 0xdc388801f0daa 0x19407080eb0f16 0xd440d188ad05ea 0x7443e84df0f5a)) (q (w 0x23744c5401f805a 0xec50c80dd0206 0x1da201bc00b06a2 0xdc028805b034e) (w 0x1eb400f8a051582 0xec0fa805509be 0x22d404f8041092e 0x4454801d10fa))))))))) (q (q (q (q (q (q (q (w 0xb40d180870ada 0x7443e85f90016 0x7e001802b106a 0x2c01d801d0311) (w 0x304c34f82b88057 0x14600580b6806f 0x4ba02ac00b029d 0x19ec48b8ad10b56)) (q (w 0x1b3c36988c711d2 0xd4449f8acf0d96 0x15403d82910346 0x7c005803b0056) (w 0x27c020402b8006 0x17c03180668077 0x1662fc803a80ab 0xa7403380510ea5))) (q (q (w 0x1a043528929000a 0x9a42c6872b098a 0x154c0d185c10006 0x8ec6138c45013e) (w 0x1bc00e88270076 0x4417883703ba 0xac00f80910522 0x26ec03340058016)) (q (w 0x10b421a80230ea6 0xec2a9823b000a 0xa44037801d104e 0x77400f8c450122) (w 0xac417856d106e 0x19a002c00b0002 0x8c4dd805182ea 0x85c2168753098a)))) (q (q (q (w 0x20c52a8b07004a 0x18140378c45000a 0x68c41b803b03ba 0xa442b6801d104e) (w 0x20bc00f80910aa6 0x112002c0010056 0x20f2002c0050056 0x8e005801d012e)) (q (w 0x2c0b182330ca1 0x19f419c8068804b 0x23a015c5530cee 0x171a022c4b70962) (w 0x11602284d3085e 0x1e6403681bb0205 0x61c0d081930eaa 0x12c425b802b008a))) (q (q (w 0x194442380250a2e 0xec0bf85c1012e 0x9600584f50046 0x26c11d80470f31) (w 0xae00588470286 0x1e640c9801115a9 0xac02a816b1582 0x5401280370eaa)) (q (w 0x125c04b88470ca2 0x170427a803b02fe 0x154c0fa856d0046 0x8c2fc800b0b52) (w 0x4600580010086 0x5d412c805502d5 0xbd43cc84c501ba 0x5400c8039042e))))) (q (q (q (q (w 0x154c2d480bd0976 0x28543bb865103ea 0x125c04b8847108a 0x427a860502fe) (w 0x442b680230b82 0x24401180590016 0x24c002801f0006 0x55a001c00b000a)) (q (w 0x2c06540058016 0x56005816e8023 0x77a00cc00b01a5 0x2c192401f8016) (w 0x96005826c8047 0x592014c00b0051 0x2c13a402b8016 0xe600581c2806f))) (q (q (w 0x2ba021c00b0539 0x23b454f400b8016 0x11e0008890808b 0xc4398a0f17fd) (w 0x1560018897003a 0xec00e80030305 0xc00e887300aa 0x7403b887e80ab)) (q (w 0x18e4bf805480bf 0x25841a8827f0251 0x240cc805f007a 0xa4003831101de) (w 0xb42004c01d0116 0x2e242ee818704fe 0x24ac31b84c50b4e 0x3bc16c86c50e8a)))) (q (q (q (w 0xf4438864b03ea 0x15a42fc844f06a2 0x1540318009003a 0x17e401e40098122) (w 0x1ebc01387988053 0x21c00e836a80bf 0x1d2004c00900c6 0x2a4c3a2892b098a)) (q (w 0x64426a81290d8a 0x18e0fa835101ce 0x14ac2f882630009 0x10c00f839d006e) (w 0x11340d5800b176e 0x124c03187ad09ce 0xc7c0cc8056800b 0x24445a80050f16))) (q (q (w 0x2402a80790ada 0x445440058a5a 0x240168009000a 0x222c00e8088800b) (w 0x20d2002c009000a 0xc002882b12fe 0x245ed8bf88013 0x16002801d104e)) (q (w 0x244002870b008d 0xd442040098006 0x2600180090017 0x24001807905c5) (w 0x7438580288013 0x7e00280090122 0x2112014c0351079 0x17e40044037806a)))))) (q (q (q (q (q (w 0x2600e801f0052 0xa2009c1eb0025 0x16400e803d0e16 0x2600280090122) (w 0x24400282910329 0x394028401f8322 0x1e5c273844d0c0a 0x154c2498291003e)) (q (w 0x1cc41785a90122 0x242e080031056 0xd44104003800a 0x20a2001c0090006) (w 0x74001882700fa 0xac1e240038012 0xa002c83d1096 0x64033400380ba))) (q (q (w 0xc18140098022 0x7600183648033 0x8a00fc0030585 0x242014c0910006) (w 0x17441540238046 0x36402d828e8087 0x283c44c40478ebe 0xa444b888f0bee)) (q (w 0x23f402140518006 0x224444780510122 0x2c00180010052 0x8c44040298052) (w 0x2132011c0030052 0xc4d040298102 0xc6c018824880a3 0xc60d184cf0512)))) (q (q (q (w 0x25da02ac0150c59 0x40431f806b0616 0xa600080ef0052 0x17842f2805508d9) (w 0xa441b863f00d6 0x20d2014c49d00ba 0xa4454852f00ba 0x17441b40298002)) (q (w 0xa6014802280ab 0xa4425802b1099 0x1745f780508053 0x6401480518046) (w 0x14bc41340198052 0x11d401d803d00ba 0x140118019003a 0x1762002c0350032))) (q (q (w 0x133c0d180a10566 0x661a880050046 0x24400c81fb1089 0x6600080050046) (w 0x20b2014c05d105d 0x166001805780ba 0x133c0188139042d 0xc402e87748063)) (q (w 0x1cec4b183530696 0x170401c84cf0522 0x17441040318006 0x16402483850062) (w 0x133c2a985a9014a 0xc2e08039142a 0x15404880010052 0xa600280230032))))) (q (q (q (q (w 0xa400c80511041 0x174413401980ba 0x20f401e809101ea 0x8c26784750076) (w 0x72002c019000a 0x1601a80050032 0xd240238011002d 0x17942a881f508da)) (q (w 0x12742be85730122 0x4448888f06a2 0x1444c80230c7e 0x4600280430006) (w 0x225c00880871081 0x23f40484011800a 0x440008891111e 0x140218003000a))) (q (q (w 0x223c2fb80050016 0x141b88003000a 0x1f6c45040058006 0x2e00180051106) (w 0x4631680151765 0x257c05485e10bca 0x228c322800b08ea 0xc450800509ea)) (q (w 0x1b2c51d8782802f 0x34463802f030e 0xb642f085e50f4a 0x2440fa80a9008a) (w 0x1432584f50936 0x3bc1a880011136 0x228400582e50006 0xc02b8003002e)))) (q (q (q (w 0x3601a88428017 0x12005c0030016 0x13d417180070fb6 0x1e00585f7000a) (w 0x1400585fd00a5 0x17dc0054007800e 0x4408c40178042 0x2c2be85e10bca)) (q (w 0xb42008c0050c96 0x3bc1a881991696 0xc442a881f50026 0xec06b8bdb004a) (w 0x1c23a800b0042 0x113c00880910002 0x192c2b986190bc2 0x2e12009c005093e))) (q (q (w 0x6c202891b0b86 0x4c310809507d2 0x11d424f844f0ae6 0x143258001000e) (w 0x462008c0030022 0x4400580870056 0x2512005c05d000a 0x3bc1a882d9019e)) (q (w 0x11ac41a81f504be 0x17404880151752 0x1c320885b0b96 0x1424d80011152) (w 0x1400b80030016 0x2c00f800b005a 0x226c005c2cf000f 0xf2008c003105a))))))) (q (q (q (q (w 0x2e2fe88270016 0x1742a68011001e 0x401080910316 0x3e00284950c0a) (w 0x4600380331059 0x404885f70006 0x3e02e800f0027 0x3c44185f70082)) (q (w 0x9c416400f8006 0xc451884305d2 0x17c0b88754802f 0x1b143528a230572) (w 0x1db40fa804d0e36 0x4dc1548821006e 0xb8c47a80350002 0x2442aa803f09ea))) (q (q (w 0x140078017000e 0xc006401780ba 0x3600b800f0bee 0x3e00180010021) (w 0x13a008c01305c5 0x109c61e80610216 0x1c41e583d7047e 0xe4c09a810d0a12)) (q (w 0x172c318869b009a 0x216c32080150012 0x1c2e080010936 0xc002800d08ea) (w 0x13d400880910003 0x15540054009800a 0x1c0048091001e 0xb8c000804a800f)))) (w 0x3400284f5013e 0xc0a000c091000e 0xd40018001000e 0xba))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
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
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have good : Claims4 f s2695528 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4029,(R u1 Z9 1),(R u1 Z9 1)⟩,Z969,(R u101 Z1932 101),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z346,Z4124,Z346,Z346⟩,Z1187,Z2217,Z3439⟩,⟨Z556,(R u85 Z1487 85),Z2469,Z3752⟩,⟨Z773,Z1659,(R u101 (R u85 Z2742 85) 101),Z3952⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4050,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1013 u28 28),(R u101 Z1995 101),Z3158⟩,⟨⟨(R u65 Z437 65),Z4144,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1221,Z2276,Z3512⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),Z1517,Z2586,Z3823⟩,⟨(R u12 Z795 12),Z1756,Z2802,Z3971⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4070,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1061 85),Z2046,(R u124 Z3302 124)⟩,⟨(R u12 Z474 12),(R u92 Z1316 92),Z2345,Z3577⟩,⟨(R Z670 u69 69),Z1547,Z2641,Z3884⟩,⟨(R u21 (R u1 Z836 1) 21),Z1809,Z2859,Z3989⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4090,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1109 85),(R u121 Z2106 121),Z3328⟩,⟨(R u12 Z515 12),(R u92 Z1372 92),Z2409,Z3661⟩,⟨(R Z720 u110 110),Z1591,(R u100 Z2679 100),Z3910⟩,⟨Z925,(R u100 Z1870 100),(R u121 Z2935 121),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4035,(R u65 Z21 65),(R u65 Z21 65)⟩,Z981,(R u101 Z1941 101),(R u121 Z3039 121)⟩,⟨⟨Z392,Z4128,Z392,Z392⟩,Z1193,Z2221,Z3452⟩,⟨(R Z560 u76 76),Z1496,(R Z2482 u110 110),Z3760⟩,⟨(R u12 Z778 12),(R u101 (R u65 Z1698 65) 101),Z2764,Z3956⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4055,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 Z1020 92),(R u101 Z2000 101),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R u65 Z447 65),Z4150,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1225,(R u101 Z2317 101),Z3521⟩,⟨Z622,Z1532,(R Z2592 u122 122),Z3830⟩,⟨Z806,Z1765,(R u63 Z2811 63),Z3975⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4074,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1068 85),Z2051,Z3306⟩,⟨Z492,(R u92 Z1328 92),(R u63 Z2385 63),Z3613⟩,⟨Z687,Z1556,Z2645,Z3897⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1845 100),(R Z2881 u64 64),Z3995⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4095,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u21 Z1141 21),Z2152,Z3337⟩,⟨(R u12 Z519 12),(R u124 (R u92 Z1427 92) 124),Z2417,Z3670⟩,⟨Z724,(R Z1627 u28 28),(R u100 Z2685 100),Z3914⟩,⟨Z932,(R u101 Z1889 101),(R u121 Z2939 121),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4040,(R u65 Z26 65),(R u65 Z26 65)⟩,Z985,(R u37 Z1969 37),(R u124 (R u92 Z3088 92) 124)⟩,⟨⟨Z401,Z4134,Z401,Z401⟩,Z1200,(R u124 Z2252 124),Z3465⟩,⟨(R u12 Z566 12),Z1504,(R Z2487 u110 110),Z3764⟩,⟨(R u12 Z783 12),(R Z1734 u36 36),Z2790,Z3962⟩⟩,⟨⟨⟨Z87,Z4059,Z87,Z87⟩,(R u92 Z1030 92),Z2025,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z459,Z4158,Z459,Z459⟩,(R u121 Z1271 121),Z2330,Z3563⟩,⟨Z647,Z1539,(R (R Z2615 u49 49) u59 59),Z3866⟩,⟨Z813,(R Z1788 u36 36),(R u63 Z2824 63),Z3981⟩⟩,⟨⟨⟨Z141,Z4082,Z141,Z141⟩,(R u21 Z1077 21),(R u100 Z2055 100),(R Z3314 u127 127)⟩,⟨Z504,(R (R Z1362 u25 25) u28 28),Z2389,Z3617⟩,⟨Z700,(R u63 Z1560 63),Z2651,Z3901⟩,⟨Z896,(R u100 Z1850 100),Z2887,Z3999⟩⟩,⟨⟨⟨Z288,Z4114,Z288,Z288⟩,(R u85 Z1159 85),(R (R Z2168 u110 110) u122 122),Z3353⟩,⟨Z528,(R u124 (R u92 Z1438 92) 124),(R Z2432 u127 127),Z3715⟩,⟨Z757,(R (R Z1631 u28 28) u64 64),(R u100 Z2689 100),Z3943⟩,⟨Z941,(R u101 Z1895 101),(R u121 Z2943 121),Z4020⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4044,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1005,(R u101 Z1985 101),(R u124 (R Z3099 u122 122) 124)⟩,⟨⟨Z405,Z4139,Z405,Z405⟩,Z1215,(R u100 Z2260 100),Z3505⟩,⟨(R (R u12 Z586 12) u28 28),Z1513,(R Z2564 u49 49),Z3789⟩,⟨(R u12 Z789 12),(R u100 Z1752 100),Z2794,Z3966⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4065,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1038,(R u100 Z2042 100),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨(R u12 Z470 12),Z1282,Z2341,Z3570⟩,⟨Z660,Z1543,(R (R Z2620 u49 49) u59 59),Z3878⟩,⟨Z823,(R u100 Z1799 100),Z2851,Z3985⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4086,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1103 85),(R u121 Z2093 121),Z3322⟩,⟨(R Z508 u76 76),(R (R Z1366 u28 28) u59 59),(R u63 Z2394 63),Z3632⟩,⟨Z709,(R u63 Z1571 63),(R u124 Z2675 124),Z3905⟩,⟨Z906,(R u100 Z1865 100),Z2907,Z4003⟩⟩,⟨⟨⟨Z331,Z4118,Z331,Z331⟩,(R u85 Z1170 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3433⟩,⟨Z550,(R u85 Z1475 85),(R (R Z2458 u44 44) u64 64),Z3721⟩,⟨Z764,(R u92 Z1644 92),(R u124 (R u100 Z2693 100) 124),Z3947⟩,⟨Z954,Z1905,(R u58 (R u57 Z2952 57) 58),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4030,(R u1 Z16 1),(R u1 Z16 1)⟩,Z971,(R u101 Z1934 101),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R Z348 u69 69),Z4125,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1189,Z2218,Z3445⟩,⟨Z557,(R u85 Z1488 85),Z2470,Z3756⟩,⟨Z774,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2745 85) 101),Z3953⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4051,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1014 u28 28),(R u101 Z1996 101),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4146,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1222,(R u37 Z2285 37),Z3514⟩,⟨Z618,Z1525,(R Z2588 u122 122),Z3826⟩,⟨(R u12 Z796 12),Z1757,Z2803,Z3972⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4071,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1064 85),(R u100 Z2048 100),(R u124 Z3303 124)⟩,⟨(R u12 Z475 12),(R u92 Z1317 92),Z2354,Z3578⟩,⟨Z671,Z1550,Z2642,Z3885⟩,⟨(R u21 (R u1 Z842 1) 21),Z1810,Z2869,Z3990⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4091,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1111 85),(R u121 Z2109 121),Z3331⟩,⟨(R u12 Z516 12),(R u92 Z1375 92),Z2412,Z3665⟩,⟨(R Z721 u110 110),Z1596,(R u124 (R u100 Z2681 100) 124),Z3911⟩,⟨Z927,(R u37 Z1878 37),(R u121 Z2936 121),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4036,(R u65 Z22 65),(R u65 Z22 65)⟩,Z982,(R Z1957 u110 110),(R u121 Z3040 121)⟩,⟨⟨Z395,Z4129,Z395,Z395⟩,Z1195,Z2222,Z3454⟩,⟨(R Z561 u76 76),Z1500,(R Z2483 u110 110),Z3761⟩,⟨Z779,(R u101 (R u65 Z1703 65) 101),Z2765,Z3957⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4056,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u92 Z1023 92),Z2009,(R Z3206 u122 122)⟩,⟨⟨(R u65 Z449 65),Z4152,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1228,(R u101 Z2320 101),Z3522⟩,⟨(R Z643 u5 5),Z1533,(R Z2593 u122 122),Z3832⟩,⟨Z807,Z1782,(R u63 Z2814 63),Z3976⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4075,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1073 85),Z2052,(R u124 Z3307 124)⟩,⟨Z495,(R Z1339 u122 122),Z2386,Z3614⟩,⟨Z693,(R u63 Z1557 63),Z2646,Z3898⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1847 100),(R Z2883 u64 64),Z3996⟩⟩,⟨⟨⟨Z247,Z4096,Z247,Z247⟩,(R u85 Z1156 85),(R (R Z2164 u110 110) u122 122),Z3339⟩,⟨(R u12 Z520 12),(R u124 (R u92 Z1429 92) 124),Z2421,Z3689⟩,⟨Z747,(R (R Z1628 u28 28) u64 64),Z2686,Z3916⟩,⟨Z933,(R u101 Z1890 101),(R u121 Z2940 121),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4041,(R u65 Z27 65),(R u65 Z27 65)⟩,Z986,(R u37 Z1970 37),(R u124 (R u92 Z3096 92) 124)⟩,⟨⟨Z402,Z4135,Z402,Z402⟩,Z1201,(R u100 Z2254 100),Z3467⟩,⟨(R u12 Z567 12),Z1506,(R u121 Z2516 121),Z3776⟩,⟨(R u12 Z784 12),(R u100 Z1749 100),Z2791,Z3963⟩⟩,⟨⟨⟨Z88,Z4060,Z88,Z88⟩,(R u92 Z1032 92),Z2026,(R u63 Z3231 63)⟩,⟨⟨(R u12 Z460 12),Z4159,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u121 Z1274 121),Z2332,Z3564⟩,⟨Z648,Z1540,(R (R Z2616 u49 49) u59 59),Z3868⟩,⟨Z817,(R u100 Z1796 100),Z2838,Z3982⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4083,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1080 21),(R u100 Z2056 100),Z3317⟩,⟨Z505,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u63 Z2390 63),Z3618⟩,⟨Z702,(R u63 Z1562 63),Z2654,Z3902⟩,⟨Z897,(R u100 Z1855 100),Z2893,Z4000⟩⟩,⟨⟨⟨Z291,Z4115,Z291,Z291⟩,(R u85 Z1166 85),(R (R Z2169 u110 110) u122 122),Z3415⟩,⟨Z531,(R u92 (R Z1441 u76 76) 92),(R Z2434 u127 127),Z3716⟩,⟨Z760,(R (R Z1632 u28 28) u64 64),(R u124 (R u100 Z2690 100) 124),Z3944⟩,⟨Z944,(R u101 Z1898 101),(R u121 Z2944 121),Z4021⟩⟩⟩,⟨⟨⟨⟨Z35,Z4045,Z35,Z35⟩,Z1008,(R u101 Z1986 101),(R u121 Z3137 121)⟩,⟨⟨Z406,Z4141,Z406,Z406⟩,Z1216,(R u124 Z2261 124),Z3508⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),Z1514,Z2574,Z3792⟩,⟨(R u12 Z790 12),(R u100 Z1753 100),Z2796,Z3967⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4066,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1044 21),(R u100 Z2043 100),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R u12 Z471 12),Z1288,Z2342,Z3572⟩,⟨(R Z665 u69 69),Z1544,Z2630,Z3880⟩,⟨(R Z824 u76 76),(R u100 Z1800 100),(R Z2853 u127 127),Z3986⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4087,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1106 85),(R u121 Z2096 121),Z3323⟩,⟨(R Z511 u76 76),(R (R Z1367 u25 25) u59 59),(R u63 Z2399 63),Z3645⟩,⟨Z714,(R u63 Z1572 63),(R u100 Z2676 100),Z3907⟩,⟨Z908,(R u100 Z1866 100),Z2908,Z4004⟩⟩,⟨⟨⟨Z334,Z4119,Z334,Z334⟩,(R u85 Z1171 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3434⟩,⟨Z551,(R u85 Z1478 85),(R Z2459 u64 64),Z3722⟩,⟨Z768,(R u92 Z1649 92),(R u37 (R u21 Z2710 21) 37),Z3948⟩,⟨Z956,(R u37 Z1906 37),(R u58 (R u57 Z2953 57) 58),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4032,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z972,(R u101 Z1937 101),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z353,Z4126,Z353,Z353⟩,Z1190,Z2219,Z3447⟩,⟨Z558,(R u85 Z1490 85),Z2471,Z3758⟩,⟨Z775,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2746 85) 101),Z3954⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4052,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1015 u28 28),(R u101 Z1998 101),Z3186⟩,⟨⟨(R u65 Z441 65),Z4148,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1223,(R u101 Z2313 101),Z3515⟩,⟨Z619,Z1529,(R Z2589 u122 122),Z3828⟩,⟨Z797,Z1758,Z2804,Z3973⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4072,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1065 85),(R u100 Z2049 100),Z3304⟩,⟨Z484,(R u92 Z1325 92),Z2382,Z3579⟩,⟨Z677,Z1553,Z2643,Z3886⟩,⟨(R u85 (R u65 Z862 65) 85),Z1811,Z2878,Z3991⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4092,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1112 85),Z2117,Z3333⟩,⟨(R u12 Z517 12),Z1393,Z2413,Z3666⟩,⟨(R Z722 u110 110),(R Z1601 u127 127),(R u124 Z2682 124),Z3912⟩,⟨Z929,(R u37 Z1882 37),(R u121 Z2937 121),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4037,(R u65 Z23 65),(R u65 Z23 65)⟩,Z983,(R u37 Z1959 37),(R u121 Z3041 121)⟩,⟨⟨Z396,Z4131,Z396,Z396⟩,Z1197,Z2250,Z3458⟩,⟨(R Z562 u76 76),Z1501,(R Z2484 u110 110),Z3762⟩,⟨Z780,(R u101 (R u65 Z1704 65) 101),Z2766,Z3959⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4057,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u92 Z1026 92),Z2011,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R u65 Z450 65),Z4154,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1229,(R u101 Z2322 101),Z3524⟩,⟨(R Z644 u5 5),Z1536,Z2594,Z3854⟩,⟨Z811,Z1785,(R u63 Z2815 63),Z3977⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4077,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2053,(R u124 Z3308 124)⟩,⟨Z502,Z1341,Z2387,Z3615⟩,⟨Z695,Z1558,Z2647,Z3899⟩,⟨Z883,(R u100 Z1848 100),(R Z2884 u64 64),Z3997⟩⟩,⟨⟨⟨Z284,Z4099,Z284,Z284⟩,(R u85 Z1157 85),(R (R Z2166 u110 110) u122 122),Z3341⟩,⟨(R u12 Z521 12),(R u124 (R u92 Z1433 92) 124),Z2426,Z3708⟩,⟨Z749,(R (R Z1629 u28 28) u64 64),(R u124 (R u100 Z2687 100) 124),Z3941⟩,⟨Z934,(R u101 Z1891 101),(R u121 Z2941 121),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4042,(R u65 Z31 65),(R u65 Z31 65)⟩,Z989,(R u37 Z1972 37),(R u124 (R u92 Z3097 92) 124)⟩,⟨⟨Z403,Z4136,Z403,Z403⟩,Z1202,(R u124 Z2255 124),Z3488⟩,⟨(R u12 Z570 12),Z1511,Z2537,Z3784⟩,⟨Z787,(R u100 Z1750 100),Z2792,Z3964⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4061,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u92 Z1033 92),Z2031,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u12 Z462 12),Z4163,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u121 Z1277 121),Z2333,Z3568⟩,⟨Z651,Z1541,(R (R Z2618 u49 49) u59 59),Z3874⟩,⟨Z818,(R u100 Z1797 100),Z2839,Z3983⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4084,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1081 21),Z2057,Z3318⟩,⟨(R Z506 u76 76),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2391,Z3619⟩,⟨Z705,(R u63 Z1563 63),Z2660,Z3903⟩,⟨Z898,(R u100 Z1856 100),Z2899,Z4001⟩⟩,⟨⟨⟨Z308,Z4116,Z308,Z308⟩,(R u85 Z1167 85),Z2170,Z3427⟩,⟨Z532,(R u21 Z1449 21),Z2435,Z3718⟩,⟨Z762,(R u92 Z1638 92),(R u124 Z2691 124),Z3945⟩,⟨Z945,(R u101 Z1901 101),(R (R u121 Z2945 121) u122 122),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4046,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1010 u28 28),(R u101 Z1987 101),(R u121 Z3138 121)⟩,⟨⟨(R u1 Z417 1),Z4142,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1217,(R u124 (R u100 Z2263 100) 124),Z3509⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1515,Z2579,Z3816⟩,⟨Z793,(R u100 Z1754 100),Z2797,Z3968⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4068,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u100 Z2044 100),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨(R u12 Z472 12),Z1305,Z2343,Z3574⟩,⟨(R Z668 u69 69),Z1545,Z2636,Z3881⟩,⟨(R Z829 u76 76),(R u100 Z1801 100),(R Z2856 u127 127),Z3987⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4088,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1107 85),(R u121 Z2100 121),Z3325⟩,⟨Z512,(R u92 Z1369 92),(R u63 Z2401 63),Z3649⟩,⟨Z718,Z1582,Z2677,Z3908⟩,⟨Z922,(R u100 Z1868 100),Z2910,Z4006⟩⟩,⟨⟨⟨Z335,Z4120,Z335,Z335⟩,Z1180,(R (R Z2195 u44 44) u59 59),Z3436⟩,⟨Z554,(R u85 Z1481 85),(R (R Z2460 u44 44) u64 64),Z3724⟩,⟨Z771,(R u92 Z1651 92),(R u37 (R u21 Z2716 21) 37),Z3950⟩,⟨Z962,(R u37 Z1907 37),(R u58 (R u57 Z2954 57) 58),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4034,(R u65 Z19 65),(R u65 Z19 65)⟩,Z980,(R u101 Z1938 101),(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z391,Z4127,Z391,Z391⟩,Z1191,Z2220,Z3449⟩,⟨(R Z559 u76 76),(R u85 Z1493 85),Z2481,Z3759⟩,⟨Z777,(R u101 (R u65 Z1692 65) 101),Z2753,Z3955⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4054,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u92 Z1017 92),(R u101 Z1999 101),Z3199⟩,⟨⟨(R u65 Z443 65),Z4149,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1224,(R u101 Z2316 101),Z3519⟩,⟨Z621,Z1530,(R Z2591 u122 122),Z3829⟩,⟨Z805,Z1763,Z2806,Z3974⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4073,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1066 85),(R u100 Z2050 100),Z3305⟩,⟨Z491,(R u92 Z1326 92),Z2383,Z3602⟩,⟨Z681,Z1554,Z2644,Z3896⟩,⟨(R u85 (R u65 Z868 65) 85),Z1817,(R Z2880 u64 64),Z3992⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4093,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1131 21),(R (R Z2139 u41 41) u44 44),Z3335⟩,⟨(R u12 Z518 12),(R u124 (R u92 Z1424 92) 124),Z2415,Z3668⟩,⟨(R Z723 u110 110),Z1606,(R u124 Z2684 124),Z3913⟩,⟨Z930,(R u37 (R Z1888 u5 5) 37),(R u121 Z2938 121),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4039,(R u65 Z25 65),(R u65 Z25 65)⟩,Z984,(R u37 Z1961 37),(R u124 (R u92 Z3085 92) 124)⟩,⟨⟨Z400,Z4133,Z400,Z400⟩,Z1199,(R u100 Z2251 100),Z3460⟩,⟨(R Z563 u76 76),Z1503,Z2486,Z3763⟩,⟨(R u12 Z782 12),Z1712,Z2778,Z3961⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4058,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 Z1029 92),Z2019,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z455,Z4155,Z455,Z455⟩,Z1230,(R Z2325 u110 110),Z3525⟩,⟨Z645,Z1538,Z2613,Z3861⟩,⟨Z812,(R Z1787 u36 36),(R u63 Z2823 63),Z3979⟩⟩,⟨⟨⟨Z139,Z4081,Z139,Z139⟩,Z1076,(R u100 Z2054 100),(R u124 Z3309 124)⟩,⟨Z503,Z1358,(R u63 Z2388 63),Z3616⟩,⟨Z697,Z1559,Z2648,Z3900⟩,⟨Z894,(R u100 Z1849 100),(R Z2885 u64 64),Z3998⟩⟩,⟨⟨⟨Z287,Z4100,Z287,Z287⟩,(R u85 Z1158 85),(R Z2167 u122 122),Z3351⟩,⟨(R u12 Z522 12),(R u124 (R u92 Z1435 92) 124),(R Z2429 u127 127),Z3710⟩,⟨Z751,(R Z1630 u64 64),(R u124 Z2688 124),Z3942⟩,⟨Z936,(R u101 Z1894 101),(R u121 Z2942 121),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4043,(R u65 Z32 65),(R u65 Z32 65)⟩,Z995,(R u37 Z1974 37),(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨Z404,Z4137,Z404,Z404⟩,Z1214,(R u124 (R u100 Z2257 100) 124),Z3495⟩,⟨(R u12 Z576 12),Z1512,Z2541,Z3787⟩,⟨(R u12 Z788 12),(R u100 Z1751 100),Z2793,Z3965⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4063,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u92 Z1035 92),(R Z2034 u36 36),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨(R u12 Z463 12),(R u121 Z1280 121),Z2340,Z3569⟩,⟨Z657,Z1542,(R Z2619 u59 59),Z3875⟩,⟨Z819,(R u100 Z1798 100),Z2842,Z3984⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4085,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u21 Z1085 21),Z2061,Z3321⟩,⟨(R Z507 u76 76),(R (R (R Z1365 u25 25) u28 28) u59 59),(R u63 Z2392 63),Z3620⟩,⟨Z708,(R u63 Z1566 63),Z2674,Z3904⟩,⟨Z899,(R u100 Z1860 100),Z2906,Z4002⟩⟩,⟨⟨⟨Z309,Z4117,Z309,Z309⟩,(R u85 Z1168 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3432⟩,⟨Z538,(R u21 Z1455 21),Z2437,Z3719⟩,⟨Z763,(R u92 Z1643 92),(R u100 Z2692 100),Z3946⟩,⟨Z953,(R u101 (R Z1904 u69 69) 101),(R u58 (R u57 Z2951 57) 58),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4048,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1011 u28 28),(R u101 Z1988 101),(R u121 Z3150 121)⟩,⟨⟨(R u65 Z434 65),Z4143,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1218,(R u124 (R u100 Z2266 100) 124),Z3510⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z1516,Z2583,Z3817⟩,⟨(R u12 Z794 12),Z1755,Z2799,Z3970⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4069,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1060 85),Z2045,(R u124 Z3301 124)⟩,⟨(R u12 Z473 12),(R (R Z1309 u25 25) u28 28),Z2344,Z3575⟩,⟨(R Z669 u69 69),Z1546,Z2639,Z3883⟩,⟨Z830,Z1808,(R Z2858 u127 127),Z3988⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4089,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1108 85),(R u121 Z2102 121),Z3327⟩,⟨(R u12 Z513 12),(R u92 Z1370 92),Z2404,Z3651⟩,⟨(R Z719 u110 110),Z1587,(R u124 Z2678 124),Z3909⟩,⟨Z924,(R u100 Z1869 100),Z2911,Z4007⟩⟩,⟨⟨⟨Z343,Z4122,Z343,Z343⟩,Z1182,(R (R Z2196 u41 41) u59 59),Z3437⟩,⟨Z555,(R u85 Z1482 85),(R (R Z2461 u44 44) u64 64),Z3746⟩,⟨Z772,Z1656,(R u101 (R u85 Z2736 85) 101),Z3951⟩,⟨Z968,(R u37 Z1909 37),(R u58 (R u57 Z2955 57) 58),Z4028⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
