import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2700383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 57349) (lf 57349)) (lf 30239724216359) (lf 7121298999747529801888) (lf 140202833862875)) (node (node (lf 110512261111943) (lf 92368640737296) (lf 110512261111943) (lf 110512261111943)) (lf 7315234829) (lf 43985364615176) (lf 132506789388489)) (node (node (lf 46730922074117) (lf 109963377180726) (lf 46730922074117) (lf 46730922074117)) (lf 3691421747) (lf 62128917192783) (lf 62129722499121)) (node (lf 7969822190145161560200) (lf 68723570860085) (lf 119311441764553) (lf 140754602934462))) (node (node (node (lf 10000343173) (lf 3227975) (lf 10000343173) (lf 10000343173)) (lf 100616656707719) (lf 11953868503918762827780) (lf 53332622835744)) (node (node (lf 5167521805) (lf 100065759117336) (lf 5167521805) (lf 5167521805)) (lf 7449468967) (lf 181425459019852) (lf 68726792429645)) (node (node (lf 954862087250813060) (lf 138551351017536) (lf 954862087250813060) (lf 954862087250813060)) (lf 34638307680295) (lf 123709085556937) (lf 9445818464107209818288)) (node (lf 6241296397) (lf 139101174472877) (lf 8255152219) (lf 3162371))) (node (node (node (lf 2582715319200744800263) (lf 3293523) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 26391030841352) (lf 43435608825863) (lf 59930162520133)) (node (node (lf 44533509529617) (lf 1736788) (lf 44533509529617) (lf 44533509529617)) (lf 26941189333009) (lf 14832771277) (lf 1080994217999302828)) (node (node (lf 118209782161559) (lf 139652204838996) (lf 118209782161559) (lf 118209782161559)) (lf 104465886920854) (lf 5839151123) (lf 138553767657652)) (node (lf 53330676293649) (lf 106115691372719) (lf 8389369947) (lf 3162383))) (node (node (node (lf 40134925950983) (lf 3342701) (lf 40134925950983) (lf 40134925950983)) (lf 483373) (lf 118211393151111) (lf 56631426072614)) (node (node (lf 3025491222364862709779) (lf 126455112319016) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 91882494649641645491191824) (lf 6375989263) (lf 132507192058063)) (node (node (lf 88520954929301) (lf 131956831289446) (lf 88520954929301) (lf 88520954929301)) (lf 4094124083) (lf 52232641470487) (lf 68726725247036)) (node (lf 29140078338053) (lf 35738289045536) (lf 139103322218701) (lf 3309861)))) (node (node (node (node (lf 1106053) (lf 3326259) (lf 1106053) (lf 1106053)) (lf 56628540153895) (lf 9445602264933327044768) (lf 140202699612375)) (node (node (lf 92919001325701) (lf 109960827043856) (lf 92919001325701) (lf 92919001325701)) (lf 12684992677) (lf 114912455614601) (lf 1080992019110461640)) (node (node (lf 5704687637) (lf 125356540198966) (lf 5704687637) (lf 5704687637)) (lf 3691405331) (lf 62128917192781) (lf 62129655382064)) (node (lf 14631002258) (lf 68723839311925) (lf 119311441666201) (lf 141304359002337))) (node (node (node (lf 11074117765) (lf 3162443) (lf 11074117765) (lf 11074117765)) (lf 127005875298439) (lf 125907840344261) (lf 123710025113761)) (node (node (lf 112711552868493) (lf 117657945423896) (lf 112711552868493) (lf 112711552868493)) (lf 11879702695) (lf 14631420108) (lf 13429788193594314162220)) (node (node (lf 30238247673863) (lf 123158724870216) (lf 30238247673863) (lf 30238247673863)) (lf 34088551858214) (lf 123709085556881) (lf 1007699)) (node (lf 414364153214615564) (lf 35738356244535) (lf 8255135771) (lf 3252619))) (node (node (node (lf 13355786375) (lf 3277151) (lf 13355786375) (lf 13355786375)) (lf 97318121824393) (lf 56630687948871) (lf 59380406698052)) (node (node (lf 7674566190327676371080) (lf 1884262) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695688721) (lf 15906611405) (lf 69826572574823)) (node (node (lf 963853893275631750) (lf 131955757547606) (lf 963853893275631750) (lf 963853893275631750)) (lf 106115288719529) (lf 51132995624981) (lf 8523833435)) (node (lf 123708011454617) (lf 140200551833775) (lf 68725987057741) (lf 3227927))) (node (node (node (lf 40133852209157) (lf 3285391) (lf 40133852209157) (lf 40133852209157)) (lf 1532077) (lf 1035945575462789254) (lf 131407143297191)) (node (node (lf 84672462880915) (lf 100067638165556) (lf 84672462880915) (lf 84672462880915)) (lf 132504104607919) (lf 14966989007) (lf 140203773452495)) (node (node (lf 119307817394327) (lf 139654083887216) (lf 119307817394327) (lf 119307817394327)) (lf 8254906427) (lf 51682885648406) (lf 69827243663423)) (node (lf 10773348923201055662084) (lf 141300197744829) (lf 1826911) (lf 3227943)))) (node (node (node (node (lf 1089541) (lf 3326271) (lf 1089541) (lf 1089541)) (lf 56628540137479) (lf 55530505183301) (lf 1843297)) (node (node (lf 110511187435657) (lf 125353990062096) (lf 110511187435657) (lf 110511187435657)) (lf 15906218125) (lf 7969930299079227113608) (lf 1080992018976014504)) (node (node (lf 99516071190661) (lf 139650191573046) (lf 99516071190661) (lf 99516071190661)) (lf 33538661720085) (lf 62128917192721) (lf 132507191877809)) (node (lf 4093861909) (lf 4094074925) (lf 123709622395033) (lf 141304358772929))) (node (node (node (lf 7231862348606289805445) (lf 3293515) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1384489) (lf 125907571875973) (lf 8302034753247350751392)) (node (node (lf 1216014783430647814) (lf 131951596797976) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12819226791) (lf 7315529805) (lf 132507057823917)) (node (node (lf 47832446984199) (lf 138551887888456) (lf 47832446984199) (lf 47832446984199)) (lf 105015777091751) (lf 132505178546321) (lf 679987)) (node (lf 4362346521) (lf 69823350956079) (lf 14967070875) (lf 3326211))) (node (node (node (lf 13355901063) (lf 3162467) (lf 13355901063) (lf 13355901063)) (lf 128105521225897) (lf 12027736546106405347334) (lf 1062977070777794724)) (node (node (lf 7674638256168252833928) (lf 98967321215016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605713) (lf 1695823) (lf 69826572574767)) (node (node (lf 18143619768329) (lf 126458870415456) (lf 18143619768329) (lf 18143619768329)) (lf 106115288703129) (lf 46734747664404) (lf 2072701)) (node (lf 123158188531856) (lf 35738356260913) (lf 6241820749) (lf 3244315))) (node (node (node (lf 40134926016521) (lf 3162491) (lf 40134926016521) (lf 40134926016521)) (lf 3288703013) (lf 40136939708425) (lf 127558852591782)) (node (node (lf 46730922074131) (lf 117659824472116) (lf 46730922074131) (lf 46730922074131)) (lf 106114751766673) (lf 16040714439) (lf 1144046262788341966)) (node (lf 119307817394325) (lf 12685107355) (lf 119311441649815) (lf 69827176546366)) (node (lf 125905692598437) (lf 141300197744817) (lf 69825498701911) (lf 3162411)))) (node (node (node (node (lf 2483200005) (lf 3293509) (lf 2483200005) (lf 2483200005)) (lf 10847144912193109417990) (lf 55530236715013) (lf 53332555735073)) (node (node (lf 7379382255801213173892) (lf 139647641436176) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228259887) (lf 8560262142083443753096) (lf 62129722662957)) (node (node (lf 810731505810817156) (lf 123158187999296) (lf 810731505810817156) (lf 810731505810817156)) (lf 32988905898004) (lf 123709085573321) (lf 141303419117745)) (node (lf 6241394709) (lf 106115557187765) (lf 1008925627771322520) (lf 141303419248833))) (node (node (node (lf 4764803079) (lf 3293521) (lf 4764803079) (lf 4764803079)) (lf 26940786647049) (lf 1026937276964839556) (lf 9445746396616225063072)) (node (node (lf 1187857) (lf 1474612) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 7315628109) (lf 139104127590605)) (node (node (lf 100615582834835) (lf 125358553464916) (lf 100615582834835) (lf 100615582834835)) (lf 855785096552431766) (lf 5839167571) (lf 2072757)) (node (lf 6510092321) (lf 11732696719620923932718) (lf 68725987057755) (lf 3326217))) (node (node (node (lf 13745036271623) (lf 3342691) (lf 13745036271623) (lf 13745036271623)) (lf 8560118005452542083208) (lf 127008023060679) (lf 56631493189671)) (node (node (lf 5570207763) (lf 116559507521576) (lf 5570207763) (lf 5570207763)) (lf 62125695639569) (lf 6375989319) (lf 13503521126143398363182)) (node (node (lf 17593863946260) (lf 126459138850916) (lf 17593863946260) (lf 17593863946260)) (lf 864792845495992472) (lf 14295802005) (lf 68727664902236)) (node (lf 55528357437477) (lf 292768064666468384) (lf 123709890978005) (lf 3178789))) (node (node (node (lf 79791760605864921497911300) (lf 3309947) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094009381) (lf 360328107062231048) (lf 128108608659625)) (node (node (lf 1677893637) (lf 131953475846196) (lf 1677893637) (lf 1677893637)) (lf 132503030800529) (lf 8781650092566125265038) (lf 1974385)) (node (lf 7969714099905612644488) (lf 35738222026805) (lf 122060287959190) (lf 141304358756543)) (node (lf 99517413499013) (lf 141300197728417) (lf 12913153249393756520526) (lf 3309867))))) (node (node (node (node (node (lf 155653) (lf 3326257) (lf 155653) (lf 155653)) (lf 25841275035655) (lf 9445602264933595545776) (lf 123710025162959)) (node (node (lf 84122371432581) (lf 98965710602256) (lf 84122371432581) (lf 84122371432581)) (lf 11879686309) (lf 114912455614661) (lf 132506789388457)) (node (node (lf 46732801155093) (lf 116560447045686) (lf 46732801155093) (lf 46732801155093)) (lf 3959857203) (lf 62127843434513) (lf 62129789829200)) (node (lf 1270064576834265106) (lf 8389107771) (lf 119311441764505) (lf 1153061708313116862))) (node (node (node (lf 11074084997) (lf 3260743) (lf 11074084997) (lf 11074084997)) (lf 127005875314855) (lf 11953940561512800755716) (lf 53332488618016)) (node (node (lf 9887797121270329483268) (lf 105563317338136) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228243471) (lf 1695949) (lf 68726792429613)) (node (node (lf 1237015) (lf 139650862661696) (lf 1237015) (lf 1237015)) (lf 34638307680279) (lf 132505178579145) (lf 9445818464106941382832)) (node (lf 6241624085) (lf 864795044787683500) (lf 6376087635) (lf 3187075))) (node (node (node (lf 9597689991) (lf 3342675) (lf 9597689991) (lf 9597689991)) (lf 26391030824968) (lf 56630687899719) (lf 59930162520101)) (node (node (lf 2951695233922430500872) (lf 1753174) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 62125695688745) (lf 15906513101) (lf 1135039063399170220)) (node (node (lf 118209782145171) (lf 123159664394326) (lf 118209782145171) (lf 118209782145171)) (lf 106115288719541) (lf 6107586579) (lf 8523849851)) (node (lf 10625756967207516176400) (lf 140200686117047) (lf 53332555767885) (lf 3244303))) (node (node (node (lf 13745036271621) (lf 3162479) (lf 13745036271621) (lf 13745036271621)) (lf 483375) (lf 127008023044231) (lf 60480052314150)) (node (node (lf 10134659219) (lf 131952670539816) (lf 10134659219) (lf 10134659219)) (lf 106114751783081) (lf 7449731087) (lf 132507192058031)) (node (node (lf 84122774184073) (lf 138553901154406) (lf 84122774184073) (lf 84122774184073)) (lf 8254890043) (lf 47834326425623) (lf 1153060608667254972)) (node (lf 55528894341157) (lf 35738154827808) (lf 1008927827197329612) (lf 3326245)))) (node (node (node (node (lf 1204357) (lf 3211583) (lf 1204357) (lf 1204357)) (lf 56627600613383) (lf 9445602263833815416992) (lf 140202699579599)) (node (node (lf 110511187370117) (lf 116557896908816) (lf 110511187370117) (lf 110511187370117)) (lf 15906218149) (lf 128106595147913) (lf 1080992019110461608)) (node (node (lf 46732801122309) (lf 126456051843126) (lf 46732801122309) (lf 46732801122309)) (lf 11289668611578937106450) (lf 62128917192777) (lf 132507192107241)) (node (lf 14631256219) (lf 4362575917) (lf 123709622493385) (lf 141304359002305))) (node (node (node (lf 11074183301) (lf 3195211) (lf 11074183301) (lf 11074183301)) (lf 819750800968704134) (lf 112713432342661) (lf 123709890961569)) (node (node (lf 112161729937549) (lf 123155503644696) (lf 112161729937549) (lf 112161729937549)) (lf 12819243183) (lf 1679437) (lf 13429788191944442740780)) (node (node (lf 47830433718279) (lf 125357748158536) (lf 47830433718279) (lf 47830433718279)) (lf 34088551858198) (lf 132505178579089) (lf 1007667)) (node (lf 414364152811913228) (lf 69823350956091) (lf 4501428942933745877018) (lf 3260675))) (node (node (node (lf 11208351879) (lf 3293535) (lf 11208351879) (lf 11208351879)) (lf 97318121808009) (lf 56630687883271) (lf 59380406698020)) (node (node (lf 7674638247921714299016) (lf 1966192) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416605737) (lf 14832738445) (lf 62129856897103)) (node (node (lf 1253401) (lf 138552827412566) (lf 1253401) (lf 1253401)) (lf 106115288719513) (lf 51132995510293) (lf 8523833403)) (node (lf 123708011454609) (lf 864796144299327662) (lf 6510321741) (lf 3277079))) (node (node (node (lf 40134925950981) (lf 3309935) (lf 40134925950981) (lf 40134925950981)) (lf 1532079) (lf 1035945575865442438) (lf 130857454854342)) (node (node (lf 1220629) (lf 105565196386356) (lf 1220629) (lf 1220629)) (lf 106114751766697) (lf 16040730831) (lf 140203773452463)) (node (node (lf 119307280507017) (lf 139654889193596) (lf 119307280507017) (lf 119307280507017)) (lf 8254873627) (lf 47834259308566) (lf 69827243532351)) (node (lf 10773348927599370608644) (lf 106115691389105) (lf 53332690034775) (lf 3260711)))) (node (node (node (node (lf 1409359877) (lf 3350935) (lf 1409359877) (lf 1409359877)) (lf 10846928735012546469894) (lf 42336097181701) (lf 53332690051153)) (node (node (lf 110512261177481) (lf 126453501706256) (lf 110512261177481) (lf 110512261177481)) (lf 8707709976289488437388) (lf 8560226109437932765320) (lf 1941613)) (node (node (lf 117108257235077) (lf 109964048269376) (lf 117108257235077) (lf 117108257235077)) (lf 32988906012708) (lf 101553310987325458780586000) (lf 132507057856721)) (node (lf 6241345557) (lf 68723570810925) (lf 1008925627905638600) (lf 141304224686305))) (node (node (node (lf 1105927) (lf 3342667) (lf 1105927) (lf 1105927)) (lf 26940786663461) (lf 117111747289221) (lf 9445746397716005191840)) (node (node (lf 95667176464518) (lf 138548666662936) (lf 95667176464518) (lf 95667176464518)) (lf 11745419407) (lf 6241755205) (lf 139104396091597)) (node (node (lf 10256632912558071889926) (lf 139651399532616) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 105015777091735) (lf 132506252353681) (lf 67076786634802)) (node (lf 6509830169) (lf 69823216705591) (lf 122060556427418) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3195235) (lf 13356032135) (lf 13356032135)) (lf 6789194545579406164104) (lf 12027736550504854511622) (lf 1892455)) (node (node (lf 1204243) (lf 100066832859176) (lf 1204243) (lf 1204243)) (lf 62126769446957) (lf 5436465223) (lf 62129856700463)) (node (node (lf 18143619751945) (lf 131956428636256) (lf 18143619751945) (lf 18143619751945)) (lf 101716973658265) (lf 50583239688212) (lf 68727732019293)) (node (lf 1351717) (lf 35738356260897) (lf 8389369941) (lf 3277083))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (lf 4094042157) (lf 44535120453641) (lf 130857387475110)) (node (node (lf 3556941843) (lf 123157382692916) (lf 3556941843) (lf 3556941843)) (lf 132504104607917) (lf 13893165199) (lf 1080995317645164718)) (node (lf 119307280490633) (lf 12819325083) (lf 122609976533143) (lf 69827176415294)) (node (lf 99517145063557) (lf 141300197744801) (lf 69825498701903) (lf 3195179)))) (node (node (node (node (lf 4630683653) (lf 3342661) (lf 4630683653) (lf 4630683653)) (lf 100617059377319) (lf 55531042086981) (lf 53332622934096)) (node (node (lf 7379454313395251101828) (lf 1245208) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449485359) (lf 647245) (lf 68727060930637)) (node (node (lf 954846693886673028) (lf 125357211287616) (lf 954846693886673028) (lf 954846693886673028)) (lf 103915996881045) (lf 132505178595529) (lf 9445818464107210014928)) (node (lf 4093911053) (lf 139101174472891) (lf 1794139) (lf 1157564759124345056))) (node (node (node (lf 2617434119) (lf 3342673) (lf 2617434119) (lf 2617434119)) (lf 26391030841380) (lf 1630279) (lf 6913040483)) (node (node (lf 26939175837705) (lf 1490998) (lf 26939175837705) (lf 26939175837705)) (lf 16040452239) (lf 7315496973) (lf 139104127590573)) (node (node (lf 118207768879251) (lf 126458065109076) (lf 118207768879251) (lf 118207768879251)) (lf 104465954168998) (lf 6107603027) (lf 1876181)) (node (lf 35736342700049) (lf 11732696719070832541742) (lf 6510321755) (lf 3244301))) (node (node (node (lf 22541129293831) (lf 3178861) (lf 22541129293831) (lf 22541129293831)) (lf 8560118009301034123400) (lf 118210990497927) (lf 61029808136231)) (node (node (lf 1812127763) (lf 117659019165736) (lf 1812127763) (lf 1812127763)) (lf 62126769446929) (lf 7449731143) (lf 13503584177088541343790)) (node (node (lf 13745371906056) (lf 131956697071716) (lf 13745371906056) (lf 13745371906056)) (lf 864792845361676440) (lf 990910679573102740) (lf 68727664902204)) (node (lf 29139809902597) (lf 35738289143856) (lf 139103322218715) (lf 3195173))) (node (node (node (lf 84122371432583) (lf 3342715) (lf 84122371432583) (lf 84122371432583)) (lf 3020201997) (lf 360328107062231048) (lf 132506789404873)) (node (node (lf 3556974613) (lf 138550545711156) (lf 3556974613) (lf 3556974613)) (lf 132504104607889) (lf 1712209) (lf 62129856946257)) (node (lf 7969822190145161576596) (lf 4362575931) (lf 118761685827734) (lf 140203773386943)) (node (lf 1026919682631073957) (lf 106115288670369) (lf 12913288357932669026382) (lf 3326251))))) (node (node (node (node (node (lf 155655) (lf 3277107) (lf 155655) (lf 155655)) (lf 56628003282983) (lf 9445602264933595545760) (lf 140202833862871)) (node (node (lf 92918464454789) (lf 100065222246416) (lf 92918464454789) (lf 92918464454789)) (lf 12685025453) (lf 128106595147973) (lf 128108474212521)) (node (node (lf 3556941829) (lf 117659958689846) (lf 3556941829) (lf 3556941829)) (lf 3557187603) (lf 53331750395977) (lf 62129789829168)) (node (lf 120409073868947) (lf 35738221977645) (lf 123709622509769) (lf 140203706269886))) (node (node (node (lf 13221568645) (lf 3293511) (lf 13221568645) (lf 13221568645)) (lf 127004935774343) (lf 11953940565911115702276) (lf 123710025212065)) (node (node (lf 95117487743109) (lf 109961363914776) (lf 95117487743109) (lf 95117487743109)) (lf 7449600047) (lf 1794253) (lf 68726792233005)) (node (node (lf 30238247673875) (lf 116561655005256) (lf 30238247673875) (lf 30238247673875)) (lf 30239992635415) (lf 114912724066449) (lf 9445818463007429755056)) (node (lf 270233571573268492) (lf 1135011022429913260) (lf 8255168603) (lf 3195139))) (node (node (node (lf 10134560903) (lf 3342685) (lf 10134560903) (lf 10134560903)) (lf 92919941079177) (lf 47833655336967) (lf 55531981545509)) (node (node (lf 2951695242168969052172) (lf 1835104) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 35737416622097) (lf 14832738501) (lf 1135037413527748780)) (node (node (lf 118209782145159) (lf 125358687682646) (lf 118209782145159) (lf 118209782145159)) (lf 101717107974313) (lf 12470404365078758055954) (lf 8389615707)) (node (lf 106113677861009) (lf 140200686117039) (lf 68725987057749) (lf 3162391))) (node (node (node (lf 40133315338245) (lf 3211631) (lf 40133315338245) (lf 40133315338245)) (lf 163831125229612) (lf 963883583378350214) (lf 131407277777095)) (node (node (lf 10403094675) (lf 138549740404776) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 4058707078566841466894) (lf 140203907735759)) (node (node (lf 88520954929289) (lf 139653412798566) (lf 88520954929289) (lf 88520954929289)) (lf 4228341811) (lf 52232641372183) (lf 2089087)) (node (lf 55528894275589) (lf 106115691421873) (lf 1135030266232520908) (lf 3162407)))) (node (node (node (node (lf 1204359) (lf 3277119) (lf 1204359) (lf 1204359)) (lf 30239724199943) (lf 1613893) (lf 1144037465621479630)) (node (node (lf 110512261111941) (lf 117657408552976) (lf 110512261111941) (lf 110512261111941)) (lf 12684992653) (lf 119310502109321) (lf 1049465172316979368)) (node (node (lf 99516071190675) (lf 131953610063926) (lf 99516071190675) (lf 99516071190675)) (lf 1482805) (lf 53331750363153) (lf 132507192107217)) (node (lf 2214813717) (lf 68723839311917) (lf 123709622493337) (lf 141304358904033))) (node (node (node (lf 13221666949) (lf 3244363) (lf 13221666949) (lf 13221666949)) (lf 1035923583082487942) (lf 125908377215173) (lf 123709890896033)) (node (node (lf 112161729912964) (lf 125354526933016) (lf 112161729912964) (lf 112161729912964)) (lf 11879702671) (lf 5436448837) (lf 139104396091621)) (node (node (lf 47832447000599) (lf 126457259802696) (lf 47832447000599) (lf 47832447000599)) (lf 30239925518358) (lf 132506252353737) (lf 811091)) (node (lf 1318945) (lf 35738356211759) (lf 14967087323) (lf 3293443))) (node (node (node (lf 13355835527) (lf 3318163) (lf 13355835527) (lf 13355835527)) (lf 101716168319113) (lf 12027736550504854519879) (lf 55531914428452)) (node (node (lf 7674638256168252850316) (lf 2064508) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 26941055115281) (lf 15906480269) (lf 62129856897071)) (node (node (lf 18143619768341) (lf 139652339056726) (lf 18143619768341) (lf 18143619768341)) (lf 101717107875993) (lf 50583239802948) (lf 8255135803)) (node (lf 105563922038928) (lf 1144019321196298414) (lf 8389402717) (lf 3293463))) (node (node (node (lf 22541666230281) (lf 3342703) (lf 22541666230281) (lf 22541666230281)) (lf 12483674284) (lf 1646665) (lf 130857454854310)) (node (node (lf 1677893651) (lf 109963242962996) (lf 1677893651) (lf 1677893651)) (lf 97318390276241) (lf 14027448463) (lf 131407143362735)) (node (lf 88520954912905) (lf 4501284810151336230938) (lf 51682885550102) (lf 69826438225983)) (node (lf 99517413531813) (lf 106115691389089) (lf 69825498701915) (lf 3309863)))) (node (node (node (node (lf 2483101701) (lf 3178821) (lf 2483101701) (lf 2483101701)) (lf 10847144912193109426215) (lf 55531042054213) (lf 53332690051105)) (node (node (lf 110512261243017) (lf 131951059927056) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 8560262138234951729288) (lf 68727060930661)) (node (node (lf 117110136316053) (lf 116561118134336) (lf 117110136316053) (lf 117110136316053)) (lf 32988906012692) (lf 101553901283135817486237712) (lf 132507057660081)) (node (lf 6241624091) (lf 8389107765) (lf 1008925627905638552) (lf 141304224686273))) (node (node (node (lf 1543577607) (lf 3211601) (lf 1543577607) (lf 1543577607)) (lf 22542605918217) (lf 1026937276964864197) (lf 9445746397716005126304)) (node (node (lf 113261375783055) (lf 139648178307096) (lf 113261375783055) (lf 113261375783055)) (lf 16040452263) (lf 7315497029) (lf 139104396091565)) (node (node (lf 10256777027746147745798) (lf 117661971955796) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 101717107859607) (lf 8855378520966094717072) (lf 2072805)) (node (lf 4362346513) (lf 69823216672815) (lf 1810525) (lf 3178761))) (node (node (node (lf 7305658333200028598407) (lf 3228003) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560118009301034123428) (lf 118211393167559) (lf 61029808365639)) (node (node (lf 1543675923) (lf 105564391079976) (lf 1543675923) (lf 1543675923)) (lf 35737416572945) (lf 6376005711) (lf 69826438291535)) (node (node (lf 144128933447761928) (lf 138553498501216) (lf 144128933447761928) (lf 144128933447761928)) (lf 106115288604825) (lf 14832804037) (lf 68727731888189)) (node (lf 29140078370853) (lf 35738356162593) (lf 8389369933) (lf 3326235))) (node (node (node (lf 79790579942186610048679940) (lf 3219847) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288702989) (lf 44535120437257) (lf 132506789404901)) (node (node (lf 5704425491) (lf 125356405981236) (lf 5704425491) (lf 5704425491)) (lf 106114751733905) (lf 16040845519) (lf 1144046262788145326)) (node (lf 119307817394313) (lf 104466222637210) (lf 122060287959238) (lf 69826371108926)) (node (lf 125906229469349) (lf 106115557105825) (lf 69825364451415) (lf 3244331)))) (node (node (node (node (lf 4630814725) (lf 3162439) (lf 4630814725) (lf 4630814725)) (lf 96218610196615) (lf 46734412128261) (lf 436900847076114464)) (node (node (lf 7379454317793767399558) (lf 92369177608216) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 4228243495) (lf 745549) (lf 68727060930605)) (node (node (lf 954862087250813074) (lf 126456722931776) (lf 954862087250813074) (lf 954862087250813074)) (lf 846777897163456660) (lf 132506252353743) (lf 9445818464107210014896)) (node (lf 6241624097) (lf 106115557138605) (lf 6376104027) (lf 1157564759124345024))) (node (node (node (lf 4764917767) (lf 3162451) (lf 4764917767) (lf 4764917767)) (lf 216195324652584968) (lf 47834058006599) (lf 194620404039779)) (node (node (lf 44531361882121) (lf 1572928) (lf 44531361882121) (lf 44531361882121)) (lf 1450033) (lf 3984911095072614285324) (lf 130307497500845)) (node (node (lf 100615582834823) (lf 131955623329876) (lf 100615582834823) (lf 100615582834823)) (lf 104465954168982) (lf 5704933395) (lf 1876149)) (node (lf 53328528744465) (lf 106115691405495) (lf 68725718605909) (lf 3293453))) (node (node (node (lf 22541666164743) (lf 3244397) (lf 22541666164743) (lf 22541666164743)) (lf 8560118009301034107016) (lf 127007083520135) (lf 60480052543558)) (node (node (lf 3422740499) (lf 123156577386536) (lf 3422740499) (lf 3422740499)) (lf 91880723694654925561987088) (lf 5302181903) (lf 13503584176538181550126)) (node (node (lf 17593863946248) (lf 138553766936676) (lf 17593863946248) (lf 17593863946248)) (lf 1531963) (lf 1761367) (lf 68727664771132)) (node (lf 55528894308389) (lf 35738289143840) (lf 123709890928845) (lf 3227941))) (node (node (node (lf 92919001325703) (lf 83572547584016) (lf 92919001325703) (lf 92919001325703)) (lf 7315234853) (lf 40136872591368) (lf 132506789404841)) (node (node (lf 5704458261) (lf 139650057355316) (lf 5704458261) (lf 5704458261)) (lf 8855234388183685070992) (lf 53331750412361) (lf 62129856946225)) (node (lf 7969822186296669536392) (lf 68723839311931) (lf 122060220711062) (lf 140754603065566)) (node (lf 1026919682631049348) (lf 141300197695649) (lf 12913288357382577635406) (lf 3178801))))) (node (node (node (node (node (lf 141838207991812) (lf 3309875) (lf 141838207991812) (lf 141838207991812)) (lf 30239321546759) (lf 9445602264933595480224) (lf 140202833862863)) (node (node (lf 110510650499205) (lf 105562780467216) (lf 110510650499205) (lf 110510650499205)) (lf 15906250925) (lf 110514274869385) (lf 132506789159081)) (node (node (lf 5704425477) (lf 123157516910646) (lf 5704425477) (lf 5704425477)) (lf 3959873587) (lf 62127843418185) (lf 62129789599792)) (node (lf 12483518610) (lf 4362575925) (lf 123709622509721) (lf 141304359002353))) (node (node (node (lf 10000375941) (lf 3342663) (lf 10000375941) (lf 10000375941)) (lf 127005875364007) (lf 117111747322053) (lf 123710025179297)) (node (node (lf 112709673787525) (lf 116558433779736) (lf 112709673787525) (lf 112709673787525)) (lf 4058562945784431820814) (lf 1794255) (lf 13429734148748914294828)) (node (node (lf 47830433718291) (lf 117661166649416) (lf 47830433718291) (lf 47830433718291)) (lf 34638307581975) (lf 132506252353741) (lf 1007715)) (node (lf 414348759649124364) (lf 1564735) (lf 6376087579) (lf 3227907))) (node (node (node (lf 11208302727) (lf 3211615) (lf 11208302727) (lf 11208302727)) (lf 128104447402149) (lf 56629748359175) (lf 59930162274341)) (node (node (lf 6493974569610265067656) (lf 1867876) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446959) (lf 15906480325) (lf 1957999)) (node (node (lf 819738705199775878) (lf 126458199326806) (lf 819738705199775878) (lf 819738705199775878)) (lf 101717107974297) (lf 1744981) (lf 8389615675)) (node (lf 123705863905425) (lf 140200551866551) (lf 6510321749) (lf 3211543))) (node (node (node (lf 22541666164741) (lf 3244399) (lf 22541666164741) (lf 22541666164741)) (lf 1433773) (lf 1035941177416278150) (lf 128108608413863)) (node (node (lf 10403111059) (lf 139649252048936) (lf 10403111059) (lf 10403111059)) (lf 106114751783057) (lf 14027448519) (lf 140203907735727)) (node (node (lf 101715631349911) (lf 138554572243056) (lf 101715631349911) (lf 101715631349911)) (lf 4228341787) (lf 51682885648454) (lf 69827243663455)) (node (lf 10773132750418941878276) (lf 106115691421857) (lf 1135028616763703500) (lf 3211559)))) (node (node (node (node (lf 9798992004) (lf 3309887) (lf 9798992004) (lf 9798992004)) (lf 56628540203047) (lf 46734412161093) (lf 1144036915530088654)) (node (node (lf 92919001391241) (lf 123154966773776) (lf 92919001391241) (lf 92919001391241)) (lf 15906349229) (lf 8560262142083443769540) (lf 1080992019110232232)) (node (node (lf 117108257235091) (lf 138550679928886) (lf 117108257235091) (lf 117108257235091)) (lf 33538661834789) (lf 62127843385361) (lf 141303419363561)) (node (lf 4093911067) (lf 8389140541) (lf 119311307448473) (lf 141304358904001))) (node (node (node (lf 13221798021) (lf 3260747) (lf 13221798021) (lf 13221798021)) (lf 1035927981531652230) (lf 117111478853765) (lf 9445746397716005191888)) (node (node (lf 1216014783430656015) (lf 126454038577176) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 16040468655) (lf 6241787981) (lf 132507057823949)) (node (node (lf 47832446984211) (lf 131954818023496) (lf 47832446984211) (lf 47832446984211)) (lf 34088551759894) (lf 123709085524113) (lf 811059)) (node (lf 2214797329) (lf 69823350956087) (lf 14832853147) (lf 3318163))) (node (node (node (lf 11208417415) (lf 3342687) (lf 11208417415) (lf 11208417415)) (lf 101716705222793) (lf 12027664488512367419398) (lf 59380406452260)) (node (node (lf 7674638256168252850312) (lf 2080894) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695672361) (lf 8707854109071898083468) (lf 69826572574799)) (node (node (lf 13745439023113) (lf 125359358771296) (lf 13745439023113) (lf 13745439023113)) (lf 106115288703145) (lf 50583239802900) (lf 13946306041455445753914)) (node (lf 123156108083344) (lf 1581121) (lf 68725718556749) (lf 3326231))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 40133852274697) (lf 40133852274697)) (lf 1417261) (lf 44535120453701) (lf 1071984270166769830)) (node (node (lf 29138736029715) (lf 116560312827956) (lf 29138736029715) (lf 29138736029715)) (lf 132503030833321) (lf 14966972615) (lf 140203773255855)) (node (lf 101715631349909) (lf 12819341499) (lf 122610110881943) (lf 69827176546398)) (node (lf 95119098552453) (lf 106115691323553) (lf 53332690001999) (lf 3326247)))) (node (node (node (node (lf 4630585349) (lf 3227973) (lf 4630585349) (lf 4630585349)) (lf 10847144907794660253702) (lf 46734143692805) (lf 53332689952801)) (node (node (lf 6198790635083801870468) (lf 138548129792016) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719399) (lf 8560262142083443769480) (lf 62129722662989)) (node (node (lf 117110136283269) (lf 117660629778496) (lf 117110136283269) (lf 117110136283269)) (lf 29140413874196) (lf 101553901350691461298487312) (lf 141303419314353)) (node (lf 4093911061) (lf 8389107757) (lf 977398781112287384) (lf 141304224555201))) (node (node (node (lf 2617319431) (lf 3244369) (lf 2617319431) (lf 2617319431)) (lf 26940786663433) (lf 1026932878649892996) (lf 9445746397715736690848)) (node (node (lf 113261375774854) (lf 1376296) (lf 113261375774854) (lf 113261375774854)) (lf 12819226767) (lf 5167947789) (lf 132507057627309)) (node (node (lf 10256777044238822162438) (lf 123159530176596) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 105015642742935) (lf 8855446076609906966672) (lf 2072789)) (node (lf 6509830161) (lf 11732417495893935570990) (lf 53332555817045) (lf 3211529))) (node (node (node (lf 1122313) (lf 3309923) (lf 1122313) (lf 1122313)) (lf 8560081976655523119240) (lf 127007486189767) (lf 61029808365607)) (node (node (lf 3422724115) (lf 109962437656616) (lf 3422724115) (lf 3422724115)) (lf 62126769446953) (lf 7449747535) (lf 69826438291503)) (node (node (lf 144128933447761928) (lf 139653010145376) (lf 144128933447761928) (lf 144128933447761928)) (lf 864792845495992488) (lf 121510330671253) (lf 68726792364093)) (node (lf 24741763391493) (lf 35738221944865) (lf 105181121531399715726983244) (lf 3244321))) (node (node (node (lf 79791760533807327459983364) (lf 3277179) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315267629) (lf 43985364631620) (lf 128108608659657)) (node (node (lf 46732801122323) (lf 126455917625396) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607913) (lf 16040714383) (lf 1144045712428351662)) (node (lf 6789122479188201341064) (lf 1548349) (lf 999917878962077846) (lf 141304358887615)) (node (lf 125905424130181) (lf 141300197728433) (lf 69825364418639) (lf 3260715)))) (node (node (node (node (lf 9463472261) (lf 3211591) (lf 9463472261) (lf 9463472261)) (lf 127005338443943) (lf 55531042021381) (lf 53332622934048)) (node (node (lf 7379454317793767399556) (lf 98966247473176) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 3154436111) (lf 745551) (lf 62129722466349)) (node (node (lf 954862087049461892) (lf 131954281152576) (lf 954862087049461892) (lf 954862087049461892)) (lf 1499191) (lf 123709085573265) (lf 8892402629997261095088)) (node (lf 4093812749) (lf 139101174472885) (lf 6241869907) (lf 1157563658807279808))) (node (node (node (lf 4765048839) (lf 3277139) (lf 4765048839) (lf 4765048839)) (lf 22542538801160) (lf 56630151028807) (lf 1876069)) (node (node (lf 26940249612297) (lf 1638472) (lf 26940249612297) (lf 26940249612297)) (lf 35737416622121) (lf 14027432133) (lf 139104127393965)) (node (node (lf 118207768879239) (lf 138552693194836) (lf 118207768879239) (lf 118207768879239)) (lf 101167352037526) (lf 6107619411) (lf 1745077)) (node (lf 53330676293657) (lf 140200686117051) (lf 6241869909) (lf 3326221))) (node (node (node (lf 40133852209159) (lf 3309933) (lf 40133852209159) (lf 40133852209159)) (lf 385069) (lf 127008023109831) (lf 60480052543526)) (node (node (lf 5570224147) (lf 125355600674856) (lf 5570224147) (lf 5570224147)) (lf 91882494582086001678942224) (lf 7449862223) (lf 140203907735783)) (node (node (lf 17593863929864) (lf 139653278580836) (lf 17593863929864) (lf 17593863929864)) (lf 4228358203) (lf 52232641470535) (lf 563017030879117372)) (node (lf 55528088969221) (lf 292768064666468384) (lf 139103322218709) (lf 3260709))) (node (node (node (lf 110511187370119) (lf 1179664) (lf 110511187370119) (lf 110511187370119)) (lf 7315365933) (lf 43985364631560) (lf 128108608430249)) (node (node (lf 29138736029701) (lf 105565330604086) (lf 29138736029701) (lf 29138736029701)) (lf 8855301943827497320592) (lf 62127843434569) (lf 62129856716849)) (node (lf 7969822190145161576584) (lf 4094124085) (lf 123709622509781) (lf 140754603065534)) (node (lf 1368103) (lf 141300197630113) (lf 123710025195735) (lf 3211569))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12a24b6c4430acd 0x1d0c3b9496f8c12 0x25ce29c856892e3 0x25d63ac87290a99) (w 0x25de1df83c504d9 0x124a4bcc7290ee5 0x40c18a497b8cfe 0x15d24bfc30112fb)) (q (w 0x1cbc19649818c16 0x110c2b649838cc2 0x1740338006930b 0xed41008328930f) (w 0x1f643fa81e904ca 0x1e843d387a30f52 0x1b243b84989800e 0x39607281869317))) (q (q (w 0x15a24c6c72b0655 0xc04195498f8e62 0x264e29c854e9323 0x15da4cac7430eb9) (w 0xc524cbc60308aa 0x266e1c3899981f6 0x24e23f5c8690fd5 0x267649e893f0d5a)) (q (w 0x267e1a9835111a9 0x20aa4d0c63b0cb9 0x72446249a390ea 0x269e1aa817f134b) (w 0x24624d4c7910c65 0x22f24d3c8dd134e 0x269e0bf89a70392 0x19324d5c6df0efd)))) (q (q (q (w 0x1a1448d49ad8e5a 0x23fa4d7c8d51226 0x234a4d8c8d5069a 0x26c64d8834b06aa) (w 0x228444e83491145 0x116433849b39362 0x16a41b58182936b 0x16a61e1833c86d7)) (q (w 0x26de45e88bb119e 0x1dba4dcc4590af5 0xc0418b49bb8e86 0x26fe394876e937b) (w 0x171c2a949c18ace 0x22741a788a29387 0x164448c49c5933e 0x16444ab49c79226))) (q (q (w 0x164446249c99266 0x1d0c3b849cb917e 0x273e22d8576939b 0x4d24e8c3af0ee5) (w 0xbac13649d38f8e 0x275e1aa88b693ab 0x276600a80131379 0xa7e151829f0651)) (q (w 0x18e2151c4270ab5 0x45447649db8a5a 0x1ab43b149dd924a 0x1ebe3d787cc93bf) (w 0x1f363b187371339 0x267c475835511a1 0x1ce439b88ee933b 0x1fe4426883093c3))))) (q (q (q (q (w 0xcfa4f1c2650942 0x138c4e049e58442 0xbdc20144e389ba 0x279e22d800e9383) (w 0x1fea4f4c3a70679 0xce23fdc2650f66 0x1cbc32649eb8442 0x1f2643787c893db)) (q (w 0x27be24a84bf092d 0x1f3a4f8c5e90c41 0xa0c13647cf8f66 0x27d6359876293e7) (w 0x18324fbc3af07c1 0x86c19c49f98b62 0x27f61e3826c93f7 0x23aa4f8c9f10af1))) (q (q (w 0x9724ffc8f30392 0x1a4c3b14a0185ee 0x273e2ff89ce9407 0x18ba502c7490ee5) (w 0x1cc42a84a078bc2 0x1fe63fc82649413 0xf32505c6c90ee9 0x1bda506c36f0562)) (q (w 0xa0c17f4a0f89e2 0x2846111833e85ff 0x13bc2d684c50951 0xbfa509c6370c72) (w 0xce412d82590792 0x18ec364865c85ff 0x285e177825c942b 0x286617581ed04b9)))) (q (q (q (w 0x286e09f813b001d 0x4e40074a1d9186 0xbdc12d4a1f827a 0x287c4884a218d0e) (w 0x28961ca875c9447 0x77418c4a278b9a 0x28ae34a87609453 0x2440bf4a2d8b9a)) (q (w 0x28c61d78328945f 0x28ce09180eb02f9 0x219251ac7310629 0x1b6451bc4a11346) (w 0x28ee43787a69473 0x20b251ec0070fea 0x28ee25080071476 0xc4a51fc38f0eb9))) (q (q (w 0x21bc4164a418602 0x2916393864a9487 0x972523c5f10acd 0xc041944085810a) (w 0x292e0ee864c9493 0x19223d8c7b30f61 0x29362a687b38e5a 0x159a527c1dd0475)) (q (w 0x1d0c3ac4a518a72 0x29561d78a4894a7 0x153a52bc72d0aa1 0x296e2e38a598212) (w 0x297648d84151225 0x297e48486951219 0x1c6a530c50b0c45 0xf82531c723050e)))))) (q (q (q (q (q (w 0x298c3624a6585ae 0xe241f14a638e36 0x29a6096856c94cf 0x572535c69d0eb5) (w 0x14443104a6d8246 0x29c620a854c94df 0x1a539c7290a9d 0x100a53ac7a90f4e)) (q (w 0x153a53bc2b10552 0x1b1253cc3170e62 0x29ee38e87230986 0x29f64958695125d) (w 0x11f253fc72b0659 0x105447a4a8180e6 0xe243ae48f591da 0x2a163fd886c9507))) (q (q (w 0x2402543c12302b1 0x1d62544c909082a 0x87c1364a8b896a 0x2a3e285847e951b) (w 0x40c4de4a9180e6 0x107c20b892a9527 0x28f651e8264952b 0xc5254bc50d0c45)) (q (w 0x2a0c1c48a998e56 0x11da54dc1031507 0x1fd41324a9d8a16 0x2a7e39783288feb) (w 0x2a862a787290eb1 0x57a551c7270c91 0x20b42504aa5835a 0xe661cc826c905b)))) (q (q (q (w 0x1534553c7290eb9 0x2aae20a84769553 0x2222556c103062d 0x2202557c50b0a22) (w 0x261a440c07300de 0x15423d3c7a90f4e 0x1cac3b947a9881a 0x1e8c3d08006930f)) (q (w 0x1e8e2e3854e8f43 0x187a558c5c70c3d 0xf0c3bf4ab38366 0x2ade091856c956b) (w 0x57255cc5e90c3d 0xeac5424abb8252 0x1dbc3b982a50db2 0x2afe034815e957b))) (q (q (w 0x572560c3010659 0x1cc41964ac380ae 0x1a543ac4ac58ad6 0x2b2607f815e958f) (w 0x15e2565c1dd047d 0x1cac3ae4acd8bd2 0x562568c315159f 0x1cc5654ad381de)) (q (w 0x23fc11188d495ab 0x4242e3899295af 0x2b6e084831495b3 0xe4c3ad4add872a) (w 0x268c4234adf8d3a 0x17f62fe89a38942 0x15aa570c0950301 0xb541f14ae38246))))) (q (q (q (q (w 0x2b9e394856695cb 0xe62574c695118d 0x10342ad4399873a 0xc5c397864a95d7) (w 0x2bbe2e9899295db 0x130c38e4af18212 0xacc05b4af38e46 0x2bde039824095eb)) (q (w 0x15ac57cc72d0cb9 0x1014173839895f7 0xbc44bb4afd8812 0x1dba57fc4050816) (w 0x174c2a74b018d92 0x1254296868a9607 0x9b2582c5850922 0x522583c3bd0782))) (q (q (w 0x15d2584c00b0012 0x17fc2ba4b0b8c06 0x2c3e0a1857a961b 0xa0e20582830639) (w 0xf0c588c6050f01 0x15f4313857a9627 0x2c5652e85508c4f 0x1d7258bc63b0cbd)) (q (w 0xcfa58cc7430ba6 0xc7258dc05100a6 0x179c3174b1d83a6 0x2c8627886f4963f) (w 0x2c8e36a86d713c5 0x8b2592c72d0cc1 0x11c0bf4b278562 0xcf458d8b269653)))) (q (q (q (w 0x2c9e0a0857b067e 0x1972595c2e90811 0x148431c4b2d8e4e 0x18da598c5e1165f) (w 0x2c62599c51d0c06 0x1a543ad4b35872a 0x2ce634a864e966f 0x199e2bd8667067d)) (q (w 0x5ea59dc123067d 0x120259ec17f0042 0x2d060388b3f8a1e 0x9b25a1c2a90811) (w 0x102c1de83c105e6 0x89c19d4b45880a 0x18ec2218660968f 0x2d2e363865c9693))) (q (q (w 0x26525a6cb250ad5 0xef41364b4f8b6a 0x2d4e1e1833a96a3 0xc725aac57f0af1) (w 0x2c725abc0210046 0x1e445894b5981d6 0x2d6e04b84969627 0x15aa5aec58702fd)) (q (w 0xaac4f94b5f8886 0x2d86024867093e7 0x1a3a5b1c6c91375 0x130c31c468f8ce6) (w 0x1a04296872296cb 0x1ec63d8800696cf 0x12025b4c5ff0aed 0xe9c2024b6b80e2))))))) (q (q (q (q (q (q (w 0xba41cc4b6d86ee 0x2dc6287870896df 0x2dce1e08b430675 0xe625bac229067d) (w 0x2dde20584090782 0x2de64b482d91131 0xcec37386df0459 0xf244fe4b7b8efe)) (q (w 0x2df615a833a93fb 0xcfa5bfc3c90efe 0x125a5c0c33d0562 0x18142bc4b8388ba) (w 0x7fc1d38338970b 0x1c125c4c775170f 0xddc58e4b8b8d92 0x2e363638784963b))) (q (q (w 0xce25c7c38f1631 0x27f419e4b918552 0x2e5631d86609727 0x2e5e44582d91279) (w 0x2e66296867b092d 0x2e6e49782d91111 0x2e7600680090235 0x9b25cfc5e90c65)) (q (w 0x2c0a5d0c3a10736 0x9ac1d24ba38212 0xabc3bf4ba584ce 0x2e442044ba79742) (w 0x11745cc4b918782 0x21fc1c78ae49753 0xe3c4874ae5919a 0x2eb61c789309757)))) (q (q (q (w 0x205a5d7c3a70f01 0x108c521c4a11486 0x2ece34a869b1763 0x2dbe5bb8b6f1689) (w 0x2dde1ce82f30815 0x25725dacb0312cd 0x2bd25dbc931082a 0x16144cb404b8096)) (q (w 0x2bd61a185a8932f 0x1f3250cc34f1431 0x17dc27147cd8ea2 0x2e9e1fb8ba689c7) (w 0x1a3d6c7ad000d 0x1eac00347a58f4a 0x1eae3f88264800f 0x9923f8c7f304c9))) (q (q (w 0x201418542658fee 0x1fde403830a8fe7 0x1282185c8090615 0x20ac25048059052) (w 0x202641784a0900f 0x1282414c8310941 0x21042a244a19066 0x20be41f85449057)) (q (w 0x1512418c8430a89 0x215431e4545907a 0x20f642c863c9067 0x18f241fc8530c79) (w 0x214431e484190ae 0x210e43b874e8c7b 0x1d3a428c87b0e9d 0x21c43a7485390f2))))) (q (q (q (q (w 0x1f0643987c08e9f 0x1f923e2c8730f89 0x21cc40e47e590e6 0x21564398862903b) (w 0x20123d5c8730f55 0x21cc2a2480590e6 0x18f6439863c8a8b 0x1f6a3a7c8730e9d)) (q (w 0x21d43d247db90ea 0x1fc643a87f08f4b 0x20fa403c875100d 0x21bc3ee483f90ea) (w 0x1fa643787e88fbb 0x208240bc86f102d 0x21bc419482190de 0x1f7e43487de9067))) (q (q (w 0x1a411c8691045 0x21a4132400790d2 0x2026434880884cb 0x20623dec84d0f79) (w 0x21344124819909a 0x20e64268838904b 0x1eb2425c84d1095 0x213441447ad909a)) (q (w 0x20ae426882a9053 0x1f8a408c8131021 0x204c3ea47e39026 0x1fbe40987ee8fab) (w 0x1efa3dcc8130f71 0x204c40147bf9026 0xc2e409830a9007 0xc5a409c3e5174d)))) (q (q (q (w 0x774576484d8e5e 0x21660ee864e90af 0x218e0ee89ed0625 0x2ea2434c6070951) (w 0x10bc007486f80fe 0xc141818a3c90e3 0xc6418a81db10e7 0x14b4218849890eb)) (q (w 0xe1c1f148778d02 0x21ee111867090f3 0x2c5a434c60110d1 0xc52576c6c91712) (w 0x4242a84b898602 0x2ee6089800e974f 0x1a545b84bbb821e 0x1a1c24b4bbd85b6))) (q (q (w 0x12d44f14bbf8a5a 0x192c32682771783 0x23b422188f69787 0x1e0415c83ca978b) (w 0x111453a4bc78efa 0x2f262b4856d0a82 0x3a5e5c2db07c1 0x14743174bcd827a)) (q (w 0xf1c4f94bcf8c0e 0x19f412d82590676 0x77418949f38446 0x204c1e2840897a3) (w 0xbc45a848139742 0x2d46205840505ce 0xb9c5e9c3c10811 0x10125eacb511742)))))) (q (q (q (q (q (w 0x1cac5e848139026 0x29825eccb3717af 0xadc0634bdb837e 0x20542104bdd8556) (w 0x192c393875897bf 0x14f429d8a3a97c3 0x2f9607e855297c7 0x57a5f3c50b0901)) (q (w 0x14243114be981fa 0xc740e9864c97d7 0x154c2a680eb0e5a 0x2fbe02e8be297db) (w 0xc525f8c5e90af9 0x82c51e4bf39412 0xb9c1364bf5840a 0x49453a42e785e2))) (q (q (w 0x2fe61d3840097ef 0x18ec36482090cbd 0x2ff618387fa97f7 0x2ffe33984590d21) (w 0x1282600c5ed1409 0x16aa601c5010a12 0x1d243b74c058e92 0x302634b8702980f)) (q (w 0x302e30b86ff0ee9 0x30360ad8237065d 0x1bfc60185ed180d 0x1db460484a0980f) (w 0x301c31085f30bda 0x1fea603c3b30ff6 0x1bfc60187710e96 0x3e40af46ff9802)))) (q (q (q (w 0x30461048b16981f 0x304e00387cb026d 0xeee3f8880b0775 0x8c40ff8bff0cd9) (w 0x30561838a3c97ff 0x305e11f832903be 0x24ec37c86c717fd 0x8e43254bff8412)) (q (w 0x4a4092872f182e 0x1bf45ff832f0652 0x2ffe16782c31272 0x153a60bc2d707c5) (w 0x1c3e54c1981fa 0x153c0338bee9837 0x14242e380fd02be 0x3f40ac4bef8a02))) (q (q (w 0x307e0a6832a983b 0x3086414885f0d55 0x153a611c4b50aa5 0x4a43d84c258a76) (w 0x57c0ae810101e2 0x4940788158984f 0x19c02e87b09853 0x1282614cc29184e)) (q (w 0x188c31085c30be6 0xcaa615cc291806 0x30be0928c2d8612 0x1fd2618c6410e65) (w 0x6b45434c338402 0x30de2db854c986b 0x16dc61cc5ed0c3d 0x22ec1e188ce9877))))) (q (q (q (q (w 0x30fe398832a987b 0x90a620c1bf1179 0x170c5f54c4380ae 0x30e62dd8c3897d7) (w 0x192432581df0841 0x311e1c583e2988b 0x2602624c2090cc1 0x3b43d64c4b88aa)) (q (w 0x90c3238708989b 0x313e039850b0902 0x278a628c72b0651 0x186c367874b0b86) (w 0x314e60087750ee6 0x315619782070f61 0x1cc62bc4150901 0x316e103832c98b3))) (q (q (w 0xcac08082071829 0x30366178c0d065e 0xeda62ec78b0f01 0xcf262fc8110e96) (w 0x107c5f14c618686 0x4a42a785530836 0x2fbe5f7862298c7 0x171c3114c658b8e)) (q (w 0x30ae61d8c2a98cf 0x2fda61dc6e90951 0x31a61968bf78252 0x294a635c07302b9) (w 0x243c52f8c6d8b8a 0x5346314c6f9206 0x314c60686150be6 0x302e60582cf0586)))) (q (q (q (w 0x1dc2606c6950c91 0x17143a187590dfa 0x2732605cc0b12ba 0x31bc605893f17fe) (w 0x102c2038343074e 0x1d943cd82bd035a 0x319a605c6110df2 0x100c1d388c10dfe)) (q (w 0xaf437c8c6f0686 0x1bfc5ff870298a7 0x24fc49c8695180e 0xb0c6058c531856) (w 0x1be43b2879b059e 0x171431146ff8c22 0x301e0d98c6497ff 0x24e4605c743166d))) (q (q (w 0x1bfc1bb8c07127e 0x245434a8c6c8dff 0xb5c37f89211236 0xd8c3fd8c028dff) (w 0x1d843ac86230e8a 0x242434a85c5180f 0xf0c3cd4c2b921e 0x2f82629c40b0802)) (q (w 0x26da631c6950b8a 0xb5c60e89b78246 0xb0c1678c2b0686 0x2f8260ec7390366) (w 0x6b40ae82390b9a 0xd0c57a8c530246 0x24e448189410d2a 0x1be43088c1d127e)))))))) (q (q (q (q (q (q (q (w 0x1bfe39c86ff057a 0xe6407e8a871701 0x30760d98c2b0686 0x307449f8a2d1271) (w 0xb0c39c86ff06ee 0x5342a746ff859e 0x1d643958729065a 0x171463186950466)) (q (w 0x300a516c8cd118e 0x188c38087590e8a 0x28b461488cd0b8a 0x1bfe39c86ff1182) (w 0x171434a81b3180d 0x1bfc490891b122a 0x1ce416b82c3059e 0xee4132880c8dff))) (q (q (w 0x2fba60ec35f145b 0x1ce40d988cd0b8a 0x1d145218c4497df 0x17343ac4c298e4e) (w 0x1c2428085091852 0x24e4614c695189e 0x1bfc39c8bef127e 0x6cc2e68c068dff)) (q (w 0x233416782c30d2a 0x301c380862297df 0x1ce45f788c6980f 0x30ae183873297df) (w 0xe0c622c7470eb9 0x314e3d687e0989f 0x2fbc4668c29118d 0x1bfe39c86ff0a8e)))) (q (q (q (w 0xb3c2e681b3180d 0x1ca460c4bef8586 0x2fbc61485c50eb2 0x1bfc4a2894b0d2a) (w 0x81432f46ff8e72 0xa6c3b84bef8d9a 0xa6c3ba4c078532 0x1b1c3904c298532)) (q (w 0x201c41a4c658ee2 0x31be35a897698db 0x2fa2638cc6d0a29 0x31446034be980da) (w 0x1ff2628c299052e 0x31d61708c738f56 0x1aa263bc4590ae9 0x11542544c7984ee))) (q (q (w 0x10843d8881a98f7 0x15e263fc01b18fb 0x1e1c3be4c818b02 0x1df2642c6df1907) (w 0x32144644c878dbe 0x1ec44134c859196 0x322e3c387809913 0x1e3c646c3c30f01)) (q (w 0x32463978660991f 0x324e0a28143001d 0x128264ac7391199 0xa5c19748039006) (w 0xa641944c978532 0x326e31d87329933 0x293264ec2730ec1 0x311264fc6a10836))))) (q (q (q (q (w 0x313c63a4ca186fa 0x12b455187589947 0x190c3994ca58d42 0x329e01e86608c87) (w 0x32a614d8297162d 0x32ae033810102bd 0x2f8a656c63b0c95 0x32be2a785530836)) (q (w 0x1364658c4df0cb9 0x329e01d8ca69967 0xca265aca751001 0xda41dc4cb7874e) (w 0x32ee36f87229973 0x248265ec63b0c91 0x13f44164cbf8e72 0x330e39c890e9983))) (q (q (w 0x331625984b90c9d 0x3b641680ed14e9 0x1512663c3b70ee1 0x3662a4859f01b2) (w 0x31e663c87fb10c1 0x1dca664c7270edd 0x33361d58ccb8e96 0x333e3c3878b123d)) (q (w 0x333c491879512d1 0x33462a58c7e999f 0x259c490878f12d5 0x12e43244ccf999e) (w 0x335636f878299a7 0x19ec66bc4590cd5 0x18ec6534cd98dbe 0x3376298849299b7)))) (q (q (q (w 0x11fa607c067181d 0x135c3b74cdf80e6 0x1d6a670c5f30c42 0xf72671c6a304e6) (w 0x1d4c3214ce58756 0x33a6551875a99cf 0x3a675c4fd08fd 0x1d5c3274ced805e)) (q (w 0x33c6039815e99df 0x338e3518a4519c5 0xd02679c5cd1929 0x17455d4cf5844e) (w 0x33e600c823e99ef 0x327267dc4b50941 0x1b7c3cf4c9d84ee 0x26e267ec7810f0a))) (q (q (w 0xba41364cff8b02 0x340e39f88c09a03 0xd04682c0530af9 0x34262f485769a0f) (w 0x342e25684b11499 0x1b453a88370a29 0x153c0af853d00ba 0x187c26a8d0b01fa)) (q (w 0x1bfe37f8cab0c46 0x48c41bc43b1a11 0x57423e861f1a13 0x11b403984150b32) (w 0x33cc308814b0dfe 0x17cc3b946ff8a8e 0x34363a5877099e7 0x340a687c6e50ef9)))))) (q (q (q (q (q (w 0x1bfe46381b30dfe 0x340e25684b112e9 0x3446414885f0d4d 0x21b436c4d1384fe) (w 0x345e34987249a2b 0x1d7268cc5c50c3d 0x1b7c3364d1b8e8a 0xdf46724d1d8cf6)) (q (w 0xafc16587f899cb 0x34861d883e09a3f 0x1b8c691c2270cd9 0x1bfe37f88c29a4b) (w 0x15f2693c0b70195 0x16642bc4d2988b2 0x116c0a2857a9a57 0x34be4fe87809a5b))) (q (q (w 0x15320c8c1910b55 0x25dc3c04d318a76 0x1dfa69ac78f1a67 0x34de3c782f312ee) (w 0x1d6269cc41908f9 0x136c3304d3b8d42 0x34f6104863b1822 0x34dc33d86df15e5)) (q (w 0x31da69fc78f0dbe 0x10ec2bb4d418b02 0x351622c84969a87 0x9026a3c4d50c3d) (w 0x173430f4d498406 0x17cc2f688289a97 0x17cc2f6882c9a9b 0x30de29d8c369a9f)))) (q (q (q (w 0x1c126a8c6c70ee9 0x1a543844d538dba 0x34061798d009aab 0x222a6abc50d0c41) (w 0x10ec2be4d598a1a 0x243a6aec1231ab7 0xddc5544d5f8b8a 0x1a545264bed97da)) (q (w 0x12b43244a4d8b8a 0x358e21584989ac3 0xf8a6b2c7450eb1 0x10e424a4d67871a) (w 0xad41154d6993de 0x123a6b5c6710cd6 0x123a6b6c497004a 0xae43794d6f8872))) (q (q (w 0xcba6b8c7810efa 0x12426b9c5770246 0x35d6043842b0a4a 0x23226bbc6c7162d) (w 0x5142bb4d798d92 0x1b945314d7b88b6 0x35fe27586f49afb 0x13f423b84d90c41)) (q (w 0x360e02f815c9b03 0xf826c2c0fd1605 0x32a41f04d87992e 0x32c621f8cb09b13) (w 0x362e20886a10c91 0x18826c6c63b1961 0xfc2274cb39966 0x108c40c885e9b1f))))) (q (q (q (q (w 0x351c3114d918d4e 0xeb410783289a8f 0x3656108832c9b27 0x1fe43fa87ad17ee) (w 0x135c269865c9b2f 0x11da659ccb31b33 0x219436d4d9b8876 0x367e16883e29b3b)) (q (w 0x15d26d0c21b0675 0x9f40f34da38c12 0x107c08085529b4b 0x1e14363865e9b4f) (w 0x1d6a6d4c75d0e4e 0x13c42334dab8712 0x17742ec84a89b5b 0x1eac42d86a69b5f))) (q (q (w 0x1c3e581329b63 0x36d60dc8ab09b67 0x18da6dbc3af07b9 0x13bc2354db98a32) (w 0x36f603f800e9b77 0x36fe04581110301 0x1e444bb839d0505 0x47c006809a8507)) (q (w 0xa1c17e4dc182fe 0x204e1e1881285fb 0xbf620582fd0ec5 0xe6c5d08d0117a5) (w 0x10545f64dc3968a 0x371634a8ce897db 0x1b7c69b4dc7882a 0x372e20a847c9b93)))) (q (q (q (w 0x180c6e6c04908cd 0x2d826e7c5790af6 0x1abc3924b61808e 0x374e0a085789ba3) (w 0x8b2409c78b1025 0x19a602982b50cd2 0x370a6eac78b0efd 0x142c3104dc38f2a)) (q (w 0x376604181809baf 0x1c226edc1410af5 0x13bc2334ddd8a22 0x37862bd85791bbf) (w 0x19726f1c083001d 0x2ac26f2c6cb087e 0x25dc2024de78bd2 0x2ae26f5cb771bd3))) (q (q (w 0x1140c04ded835a 0x48c4b94def82f6 0x1e8440a84229be3 0x37d607589929be7) (w 0xce40ff8b2512d9 0x25c44c283a70246 0xddc4ca4b258886 0x37e6285861a9bef)) (q (w 0x2f925bec2b916f9 0x13c1164dfb882a 0x37fe081854e9bfb 0x1ec2700c6cf0edd) (w 0x2f24701c1270256 0x1392702c82d0942 0x1b3c21e84e389c6 0x381e3ee882c89cb))))))) (q (q (q (q (q (q (w 0x8b2704c4150c99 0x383619c8e0b8552 0x2f52707c52d0e49 0x10542a94bd58396) (w 0xe3464e83e29c23 0x30bc1078c149c27 0x18c260ac32f0656 0x180c28c862f07fa)) (q (w 0x3856296863687fb 0x168c2a74e178b0a 0x4b42b54e198b3a 0x387607d81589c37) (w 0x6fc0ac4e1f8366 0x270e07e89c29c43 0x18ba711c5f11b69 0x18d2712c52d0b0a))) (q (q (w 0x19aa713c7930a66 0xd8c6154e2988ae 0x38b628e84a89c57 0x38be37286070f05) (w 0x424718c3870629 0x11f271ac3011c67 0x2540be4e3780ae 0x7d41a7831c9c73)) (q (w 0x35be6b68d6e9c77 0x383c29685850d66 0x3ec1ca83149c7b 0x10b621686509c7f) (w 0x18da4cdc3011335 0x13bc2bd4e418a3e 0xb541f04e438af2 0x391e3a189d09c8b)))) (q (q (q (w 0x392615e83a70811 0x392e2ba80510af1 0x15ea726c38912fd 0x1bc0ae4e4f809e) (w 0x391e2f88e469ca3 0x29ba729c3011c61 0x2d943b14a6f837a 0x1e5c0e4863296cb)) (q (w 0x395e0d883dc9cab 0xd4408f4e59871e 0x124272dc17f02f2 0x273272ec5210852) (w 0x1b40af4e5f8d92 0x4ec08680e89cc3 0x265c4e784a89cc7 0x3996302862e939f))) (q (q (w 0x21da733c1b507c5 0x39744e748778116 0x397603f813f08b6 0x1b0a734c0eb02f1) (w 0x17fc2d946c38522 0x39b61d783da9cd7 0x29aa737c08b0921 0xebc1954a6b871a)) (q (w 0x1c1a739c3011ce3 0x1c1a73ac2db0a1e 0xe241894e7785ae 0x39ee28d87229cf3) (w 0x19424ccc3011331 0x8c43464e7d83a6 0x39fe23385748d1b 0x1262740c5c50a99))))) (q (q (q (q (w 0xe1c1ee4e838a5a 0x3a1e03f817e9d0b 0x1e4c4ef4e89827a 0x3a2e1a58dc293bf) (w 0xce2746c2a10db5 0xdbc3b14e8f8786 0x376e0248dda9d23 0x5fa749c4a50c19)) (q (w 0x3a5e2c88e95812a 0x862687c6071a1d 0xe241ee4e998fd2 0x35b426384389d37) (w 0x14746be4e9d891e 0xcb26bec78d0946 0x4440074e9f931e 0x35451e4ea1821a))) (q (q (w 0xca46c9832d0752 0x3a9615786f49d47 0x15aa4eac2e313a9 0x1242354ea78a72) (w 0x3aa6247849909e2 0x155e01685570871 0x3aae25c859d0941 0x3ab61d983b513c5)) (q (w 0x197433082a10425 0x3ac60e0887e9d5f 0x1ec2759c1bf1135 0x2aa275ac0f70216) (w 0xe243554eb78b8a 0x176c7354eb983ba 0x146429084a89cd7 0x4b44c7832a9d77)))) (q (q (q (w 0x643d88eaa931f 0xc4c3ae83150eb6 0xa400f82529d7b 0xac01082528053) (w 0x21ce43983149d7f 0x1d72760c743144d 0x746d94ec38726 0xc5418c8301060a)) (q (w 0x161c2bb4ec58a96 0x19e443d4ec78282 0x4c462d81e890f7 0x1fe43fa87ad0fba) (w 0xc4c13e87609d93 0xfc2b54ecb8726 0x1142766c131065a 0xf046d04ecf89a6))) (q (q (w 0x27960a289e49da3 0x3b1a769c1b91a95 0xe3c1ee4ec78c0a 0x3b5e0d881589dab) (w 0x97276cc69517c1 0x3f45774edb80ae 0x26fe4df85689dbb 0x5fa76fc06d047d)) (q (w 0x12d423b4ee19bb6 0x3b960f682549dc7 0x3b9e36385e90f05 0x25da774c1c90811) (w 0x17c43b74eeb873a 0x17144c94eed8e86 0x1e3c36f8a7a9ddf 0x3bce0d7815e9de3)))))) (q (q (q (q (q (w 0x2caa77ac46f0c35 0x37ac5bb839912ee 0x2dde51b86da9657 0x9726f5c6e51cf5) (w 0x16444ed4e7b83de 0x3bde1bb8a0293b7 0x164a570c59115c1 0x3be60bd8177012a)) (q (w 0x2e82575c0eb15d5 0x2540bc4efb8dce 0x3bfe27486389dfb 0x1cca780c5f10c3d) (w 0x162c31c4f038e92 0x13ec3104f058a5a 0x3752784c5e91e0f 0x6fc1f14f0b8786))) (q (q (w 0x3c3e2e28ad09e1b 0x3c461aa80890301 0x1c92789c13b1371 0x26e278ac6b30a4e) (w 0x17845b24f178b12 0x71c299863696cb 0x1b0e26686c29e33 0x26aa2abc4c50aad)) (q (w 0x16247894f1b8f0e 0x21be2c8886e9e27 0x21da5e7c78d179d 0x173c64f48778b22) (w 0x39762c48e5c993f 0x2dba1fec58507f9 0x12bc69d4b6f8686 0x2cae3c78b2a9a77)))) (q (q (q (w 0x3ae25eac79717a9 0x9c46714eb984f2 0x359e1698d6699c7 0x38f2272c5f709c9) (w 0x2404f4e3d8f26 0x2c090409d813a 0x12bc685409f823a 0x4862578ca4823b)) (q (w 0x1392652c5cf1a05 0xb46b444e589fe 0x38c2bd402d892a 0x342e0ee89bc9a07) (w 0x3c762db85c30941 0x313278fc63b1495 0x329c51e40f981f2 0xc4c14c835f01aa))) (q (q (w 0x2924196823b062e 0xc4a626c2090602 0xc04626823b04e6 0x4c18b4c4d8412) (w 0x82411f8301189a 0xc5a626c1dd0c76 0x17411f4f2183ca 0x1e243be4f238416)) (q (w 0x3c9e104832c9e4b 0x15aa794c83910bd 0x110c795c541024e 0x1eb436887f89e5b) (w 0x1cac18283030ede 0x3cbe34c8647062e 0x3cc61af83610651 0xa6454fca9f0cbd))))) (q (q (q (q (w 0x110c32e4f338536 0x56a79bc63b1e6b 0x17842544f39825a 0x162c3174f3b8bb6) (w 0x161c78c4f3d8a5a 0x1cb42a74f198c0a 0x3d0609385689e7f 0x3d0e03e822104b1)) (q (w 0x3d160068009023d 0x49c7a3c4491475 0x17ea7a4c9730ace 0x19227a5c807108e) (w 0x3d3639684110d2e 0x37cc25085bd0a99 0xc241964f4f8f62 0x2a2c2a64f51825e))) (q (q (w 0xd4c77c4f538b9e 0x294426a847e9eab 0x9c40f54f57887a 0x37660888dd89eb3) (w 0x3d6e09d810d02f5 0x3d762c681c90301 0x14347afc1b70c45 0xad41294f618b9a)) (q (w 0x230c2f888ce9ec7 0x3d9e4ca88ce9ecb 0x187a7b4cd4b1199 0x291459b4f6b9eca) (w 0x3db60db887e948b 0x3dbe288850d125d 0x18ca7b8c34d1421 0x171430d4eff9dfe)))) (q (q (q (w 0x3dd6302857c9ee7 0x3dde2cf85a30c35 0x3de614b82a10e0d 0x215a700c7291c01) (w 0x9dc6104f7b8206 0x20ba7bec7030e0e 0xe343ae482f8b46 0x367e0dd8d9e9eff)) (q (w 0xcac194803b0269 0x13c0298576826b 0x11402485769f03 0x3e1622c8b0c9f07) (w 0x3e1e3a485f50edd 0x11427c4c98d0ee1 0x17dc4f14f8b904e 0xc0c4be4f8d8bea))) (q (q (w 0x14a428f84a892fb 0x1884257861e9f1f 0x3e4e27e89e29f23 0x3e563d687ed042d) (w 0x3e5e459834d121d 0x25127ccc5ad0c19 0x19dc66b4f9b8e76 0x31c416889e29f3b)) (q (w 0x19b27cfc6211f22 0x236a7d0c2230cf2 0x12827d1c94503ba 0x1e843da4fa59d6a) (w 0x7a27d4c0791f4f 0x1fa41094c5398a6 0x142c3834fab8fea 0xf8c1d48d1e9f5b))))))))) (q (q (q (q (q (q (q (q (w 0x1cbc32f4faf87ba 0x29227d8c209065a 0x15e27d9c20f076a 0x77418b4fb58286) (w 0x3bee77d8dd49f6f 0x3ee612d802304a9 0x3eee0e485870c71 0x314a5c0c3471701)) (q (w 0x3ef618983150032 0x20c17380a5018d 0xa3c143840685cf 0x3efe1a88dbe850f) (w 0x1b3c3b784d50e05 0x1544188864e9f83 0x10f42b34fc3882a 0x78c1894fc58bee))) (q (q (w 0x17bc2f5882c9f8f 0x3f2e14d86d89f93 0x3f362e9810915a1 0x28ea7e7c9fd0f09) (w 0x41c07a8fd1881e 0x10f429c8aef0a9a 0x163c2ad4fd3888a 0x12427eac42f0226)) (q (w 0x3f5e217855b0042 0x3f66180812d0655 0x25c27edc5c50a9d 0x1242324fdd8be2) (w 0x3f8633a866c9fbf 0x3ce27f1c1dd0485 0x20842284fe580e6 0x50419f4fe7905a)))) (q (q (q (w 0x195e32b83289fd3 0x9027f5c2090651 0xc047f54fed8412 0x5fc07181809fd7) (w 0x3fc659187709fdf 0x144a7f9c10302b5 0x350c3314ff598da 0x3fde34e89e29a87)) (q (w 0x37f619d8dfd0679 0x37727fcc1131eb9 0x44c0c04ddd8d2a 0x3ff62ce89e29ff7) (w 0x3e2a7ffc1cb0c71 0x10ec55b4f8b8f62 0x1cc470d4ab78682 0x400e0969001865a))) (q (q (w 0x15a2802c5410e65 0x43c0075007825e 0x2ca60278b28a013 0x402e09d810f02f9) (w 0x15aa806c14102fd 0x135451d500f9b66 0x404e4c38328a023 0x40560968c3f1c35)) (q (w 0x154a80bc3851f8d 0x159419750198622 0x9e413f864aa037 0xde41c287faa03b) (w 0xc0c1828bf4a03f 0x408e7258e7ea043 0x32461048c911461 0x278a644cc89089d))))) (q (q (q (q (w 0x409e1be9025871a 0xc244e9c7a513a5 0xe9c0918340a053 0x1de7d38076a057) (w 0x2d3622581311699 0x1fd27d3c1bf07c1 0x40be0f3902d8fba 0x40c63a285bd0eb1)) (q (w 0x25cc2a781231cd1 0x50419c4e698a72 0x40d62f49012a067 0x36ca81bc0730485) (w 0x406c809503981ee 0x406e10483af1922 0x119a727c0531c9d 0x1b344f1503b80a6))) (q (q (w 0x40fe18883e2a07b 0x1a54820c1dd1959 0x41163a1875aa087 0x1fb2823c5f11bad) (w 0x412e75790498f5a 0x41362ba843b1521 0x413e28585f10c35 0x278a828c10317e5)) (q (w 0x5fa829c6990d2e 0x134233505580f6 0x415e20a8550809b 0x365a82cc06917ed) (w 0x2fdc3fa505b81de 0x29a62f88a68a0bb 0x56282fc5b90c35 0x17145f65061824a)))) (q (q (q (w 0x2c962f88b24a0c7 0x1922832c0df0e65 0x26226d2c64d1b4a 0xc0c1895067824a) (w 0x41ae1838328a0d3 0x41b62f986d50edd 0x41be081841517e5 0x28ea838cce31479)) (q (w 0x16f469850738bea 0x304a83bc41520eb 0x31b428b5079860a 0x77c20f864c98db) (w 0x82c2258b94a0f7 0x12042598622a0fb 0x17c65a507f8a0a 0x343265ac2df00d2))) (q (q (w 0x1bec4e650818756 0x42162c28630a107 0x902843c0730901 0x81c53a5089853a) (w 0xb5c1ed508b8fea 0x423e0968972a11b 0x42463a2859d0eb1 0x424e4b9814d1325)) (q (w 0x187c31085b91805 0x1d1c1c0875aa12b 0x426636887f4a12f 0x278a84dc3770ec5) (w 0x2844233509d84e6 0x18ec20a8c0ca13f 0x428e16983daa143 0x429638382770e05)))))) (q (q (q (q (q (w 0x188a853c1bf1d35 0xdc80050a98b86 0x1f9a855c12d0072 0xe9c1ee50ad8fe2) (w 0x367e6cf8078a15f 0x1a6c3ac84af0e05 0x135426c8476a163 0x42b68568216a167)) (q (w 0x42d61d883ab0ff1 0x42de3648b2d1315 0x3d4a753ccdb1d4d 0x942ad50b98a72) (w 0x42ee26d84a0804b 0x121e24584870ca1 0x197a85ec5330e41 0x1b2458090bf8e4e))) (q (q (w 0x430e0dc8622a183 0x2d32862c13114e9 0xa9432f50c78422 0x44c0be50c9853a) (w 0x29241198312a197 0x4d2866c30107b6 0x162471c4c1b9836 0x10544268a4a9c73)) (q (w 0x13ec248484d83ba 0x433e13f87089497 0x26b2868c5891d29 0x1cc452d49ad882a) (w 0x162477e50d39c66 0x427e84f857c9dfb 0x1c1a86ac10b14e9 0x4ac0ad50d789b6)))) (q (q (q (w 0xfc12050d980ba 0x4376228803921b7 0x437440f85bf100d 0x435a86fc5390ace) (w 0x14e42b390df09a6 0x137c26a8706a1bf 0x438e0dd8bcaa1c3 0x435a872c01d0485)) (q (w 0x1ec441390dd1d9e 0x14e44b98567007a 0xf840cb83daa1af 0x43a626c856aa1cf) (w 0x1e02875c2070f49 0x112c2b550ed8f12 0x34c2877ce030f62 0x206c25084230b3a))) (q (q (w 0x43ce2d08732a1e3 0x159c87ac4db1375 0x112c75350f78bee 0x43e60dd80789d4f) (w 0x1254249852d0b29 0x43f60d8815ea1f7 0x42d42fb8fcb1a19 0x16f468d50ff8fea)) (q (w 0x134c2db882ca203 0x18842b38f910c3e 0x1a8c3ad51038a72 0x8247a88a3aa20b) (w 0x30561d68c14a20f 0x8fc12182970431 0x442e02e815aa213 0x8fa886ce030f62))))) (q (q (q (q (w 0x6bc03c510f807e 0x444e3a3875aa223 0x7ac120825f0431 0x231288ad1091eb2) (w 0x1fbc88451178f2e 0x1ce457788cca233 0x1354250511b81fa 0x49c7018df319be)) (q (w 0xaf4203511d8aca 0x44862568622a23f 0x4452891c8530e65 0x1e943d687e70fc2) (w 0x12842078f8aa24b 0xebc80d832f040e 0x14e42b584d90bea 0x3fb47ac823ea24f))) (q (q (w 0x1eb47c587e10412 0x8fc7ac8240a253 0x44b620784a0a257 0x44be00b84711be5) (w 0x136400b84711761 0x57a898c56b02b6 0x38648985133802e 0x153c2a884b312e6)) (q (w 0x18542a651358a72 0xe4222815d0846 0x14e47e4881714ea 0x7743ab8318a26f) (w 0xc6289cc8b91ef6 0x381289dc1dd070e 0xc6289ec43d0b7e 0x40c45c513f833a)))) (q (q (q (w 0xb0c7a490dea283 0xc0c35487f90b7e 0x774556831904fe 0x218420a88b91ef6) (w 0x4ac09387ad1c06 0x153c2a884b312e6 0x44f46f950df8a72 0x4ac2b3812721be)) (q (w 0x153c2a884b312e6 0x10f470250df8a72 0x437c2de91391be6 0x49c2a785510966) (w 0x14e42b389730256 0x44fc45c50dfa282 0x26ec26d89e2a27b 0x154400e913ca287))) (q (q (w 0x437c0808cab0a9e 0x447286fd11b0a72 0x15442598e1921b2 0x447689a85390a9e) (w 0x1aa489ec2c321c1 0x1eb43fc88610942 0xc14181901d221a 0x7743208aad0632)) (q (w 0x386486c88b91ef6 0x14e42a785510966 0x153c88e9139223a 0x443686f911b0a72) (w 0x128288ec7ad0fed 0x17d42fb87432172 0x443488d9140a273 0x446e88d88b8a21b))))))) (q (q (q (q (q (q (w 0x137c3f3865d2211 0x90c14b89e30fe2 0x1cbc1818273047e 0x90c88d8aad0632) (w 0x56c259801d0aca 0x153c2a88e191e72 0x4434000810100ce 0x37ca86fc53921be)) (q (w 0x10f4250510d895a 0x4ac0938e031be6 0x45160df8622a237 0x451e1c281e30631) (w 0x1dcc3ba85a12175 0x380c85dc7ad216a 0x12cc081841f228e 0x43ea8a4c12b024e))) (q (q (w 0xa948a1514b8cf6 0x22da8a1c9bb12e2 0xe487c514da1be 0x380c2b5815b02b2) (w 0xe488850f98f72 0x380c2b5815b02b2 0x12cc2fb84a10f72 0x105420f8e190a9e)) (q (w 0x444629c81030aa2 0xa942508811076d 0x1ce4459514f89b6 0x44161c69104a2a3) (w 0x276a8a9c1d90475 0x326c22851558f26 0x20b43d8882101ba 0x26ec3a184db0942)))) (q (q (q (w 0x2cc42544c9b807a 0x45668a6889aa2af 0x123a8adc3471725 0x16448aec67b0a5a) (w 0x2a24486890b22bf 0x458e33d848ea2c3 0x2bbc8b2cc951171 0x1ab43408724a2cf)) (q (w 0x1f643f79114a2d3 0xcfa8b5c63d107a 0x3544337516d868e 0x45be0f5823a9aa3) (w 0x45c620b843d1475 0x22e28b9c34b1d1d 0x1e5c20551758e72 0x7244669177873e))) (q (q (w 0x3bac204517986a2 0x1ec485d517b8816 0x112410289e2a177 0x3a6674c87f4a2fb) (w 0x4ca8a9d1530fe9 0x3c745d887cf0006 0x43928bfc5b70966 0xd2c2d450e5802e)) (q (w 0x43045c38a0a8b53 0x460e1148670a303 0x28ea8c2cb070679 0x461e08385bf0ba2) (w 0x36ca67cc01319f1 0x641215189820e 0x3548c4518b8026 0x14e42b3803d2313))))) (q (q (q (q (w 0x6647d7518d92e6 0x463e08387ad0346 0x20f28c8c1c710fd 0x461c3fa81d90892) (w 0xc9c429823b0e66 0xf641d483ad0646 0x16fc0d181990a72 0x1eb453a87b10ba6)) (q (w 0xf6601e80d5020e 0x159c01e80d5231d 0x22f48c689730a72 0x4422429d167229a) (w 0x136c381518f8fce 0x1644498519389a6 0xd448c3817b087a 0x1ce44aa88b30392))) (q (q (w 0x3542b3803d0ba6 0x14e44b988530246 0xc348b380eb229a 0x159c01e8db2a32b) (w 0x11c44e38e68a32f 0x14e42b3854d00ae 0xebc68f90e6a333 0x1eb48cb88bd199a)) (q (w 0x46542a6801b01aa 0x25cc29c8567007a 0x466e8a6830d22ce 0xe5c8cec2a50fe9) (w 0x2c644dd8971189e 0x25cc29c9196a33f 0x468616087f4a32f 0x23141a881c922ed)))) (q (q (q (w 0x468e8cf88b2a2ef 0x25c46278c9d2339 0x467c4aa519d9376 0x45c41938a04a33f) (w 0x1f8420a840f2256 0x14e42b3803d0f5a 0x467449851a592e6 0xf453a854d234a)) (q (w 0x46764b985390ace 0x24c4120832712e1 0x164402b91a5233a 0x48c0e4817b02ee) (w 0x467c29c854d12e6 0x1ce48d18351232e 0x6c01e8a752336 0x25cc06a854d0ace))) (q (q (w 0x459c075914d0a72 0xc628cad195061a 0x261a8cdc1d5070a 0xc5c18c824307a2) (w 0x40e28cec017003a 0x467485d50398216 0x46762a8919b0966 0xc628cad1951171)) (q (w 0x12828cfc1d504e6 0x1dd43b984db0e92 0x469e13b8242a347 0x465c1828e331179) (w 0x45c41d98a04a353 0x7740ea8df31312 0xf4180812f137a 0x154425989730ace)))))) (q (q (q (q (q (w 0x46a4502c5390a9e 0x1fa45809108a353 0xa5c4ef87f5123e 0x1cac181837704e6) (w 0x90c11f89191236 0x46744de83170632 0xc0ed841f002e 0x153c2a885b52352)) (q (w 0x25cc29c8567007a 0x46740849194a33b 0x44928ced14d232a 0x4692892c01b082a) (w 0x469629c856708e2 0x215c18c827f0d51 0x76c50251a983ba 0xd2c5a24a05937a))) (q (q (w 0x72439a890912b6 0x1cd446351ab8f2e 0xc1418b81dd235b 0x2c0410c51afa32e) (w 0xa5c3f891ab0fce 0x1cac181837704e6 0xc5c18c8243047e 0x46bc0ed841f002e)) (q (w 0x15444b98567007a 0x1dd28d5ca050a72 0x110c88451af8da2 0x31403b51b188e2) (w 0x332a8d9c243018b 0x7544c44ccb8766 0x4248d551b58602 0x46548ce914d22b2)))) (q (q (q (w 0x46ae0ee91b4a33b 0x450a8ced19d1189 0xc5446685bd0702 0x15442598567060a) (w 0x45f28a1c5390a9e 0x1fd43f491090b7e 0xc0c8cfc297233e 0x5c18b823f0486)) (q (w 0x25cc2b3803d03b6 0x14e42a785510966 0xc5c0ea9142a36b 0x40e48da9197060a) (w 0x25cc29c8567007a 0xe4c1da87f4a287 0x46ac18988cd12e2 0x28140858a751996))) (q (q (w 0x46548a18301025e 0x25cc2b3803d233a 0x1452502d14d0a72 0x12b46f98ecf17f6) (w 0x186c0db91a509a6 0x2ac4413883b0a9a 0x159c01e87b10b8e 0x46344b980d50a72)) (q (w 0xb3c4358fca97f7 0x136c3a587fb1052 0x170c3ba87732346 0x30dc61483270412) (w 0x648c5823f0a9a 0x46345fd80130036 0x159c4b9914d22ce 0x1dca435ca050a72))))) (q (q (q (q (w 0x21aa5fdc74b06be 0x21ae502853914b6 0x19aa502c7351511 0x45c28a1c6750dbe) (w 0x76c0ee8df30b7e 0x45f486b51958966 0x1fd416185bf0476 0x215c80e87570d52)) (q (w 0x21843f391b11be6 0x12cc3d88a750f4a 0x159c01e854f0aa2 0x1cbc18c89730a72) (w 0x90a86bc3170606 0x435c00b823f233e 0x12cc8ca83170606 0x159c01e854f0aa2))) (q (q (w 0x210286bc9730a72 0x10f4221917d9052 0x46544149122a32b 0x21043995123887a) (w 0x2064224874f232f 0x448c2118bb1102a 0x7745d185bf06fe 0xc1828317062a)) (q (w 0x153c2a884b321ae 0x21ac8b385390ace 0x435e1a5817a8e9f 0x255c48889c90392) (w 0x5ea4e4c8b51246 0x1fd2891c34b0b22 0x20b28cec2cf0586 0x46828cfc5cf0b7a)))) (q (q (q (w 0x466445142cd859a 0xa5c03b823ea333 0x468653a87f5059a 0x4492834c38120d1) (w 0x1d7a892c44308e2 0x45728d2c7470706 0x247c489891d138e 0x23da8d8c9191146)) (q (w 0x23cc47c88f522be 0x458448348f7881a 0x457e20688f715ea 0x457c44f8af51141) (w 0x9028afc40d2362 0x461c2a640c5818a 0x311e1658c46a2c3 0x46328dac0d51b65))) (q (q (w 0x43ca3a7c74f229a 0x77425991711082 0xc044de854f0aa2 0x8ea8dbc4430a72) (w 0x12cc6f94c339866 0x21428dcc54f0aa2 0x26f21b1c5a106c6 0x46e22d0c10b03b6)) (q (w 0x1eb429c8d0b236e 0x44b42a651bb8b42 0x46f625a8760a25b 0x29d48cf8f4f0a9a) (w 0x4bc08491baa37f 0x11c48b051bb8262 0x1d147e951618486 0x470e8c38a70a383)))))))) (q (q (q (q (q (q (q (w 0x60c03b81b50351 0x37cc24d849d2252 0x1f4429c83d90a9a 0x4716098812f14ea) (w 0xd4447985911789 0x466444d81771cd2 0x37cc25680c5035a 0x194c10480570a9a)) (q (w 0x3e2c89480b1230e 0x3ac29c85670246 0x4c40978a750f86 0xd4445c4bc592e6) (w 0x3e2c36d8c109cd3 0x1cca8ccc7b110da 0x19148e3c32906d2 0x25528e4c3070466))) (q (q (w 0x22ac48c88f322ee 0x191c0c8875ea2ef 0x824883823b0e8a 0x1fd2883c5671f16) (w 0x7643238201234a 0x5da8e5c2430482 0x23de4d288f706a2 0x2294457914b1161)) (q (w 0x46c48e5805711ee 0x15742a391070892 0x3ac2b3843b0246 0x25cc098812f14ea) (w 0x15342068c9f0c7e 0x466247bc5390ba6 0x6a2883cf8b1952 0xf6c39981c306d6)))) (q (q (q (w 0x44ac0618327064a 0x461c2a6847108de 0x9e413d825f0162 0x1f443e1916103d6) (w 0x1eb43f08a750fae 0x347c3a691708163 0x103c89583250e66 0xf3c429854d08e2)) (q (w 0x110c42080b10fc2 0x46ec8b3843d0f5a 0x25cc09781310ace 0x30e29c914d0e9e) (w 0x9cc13a81c30351 0xdac3a687f5059a 0x44ac10083250e66 0x1534238840f22e2))) (q (q (w 0x210405880c3230e 0x46ec8b3843d0886 0x1f5c3e885390ace 0x4bc3d687e114ea) (w 0x1d3c4b98131229a 0x12dc13c91c48163 0xea46f9823b0fea 0x439c2a68327075a)) (q (w 0x4bc53a853907b2 0x97c8b740c38262 0x12dc7c58bc50412 0x14e42b38df30936) (w 0x4c409787ad0fc2 0x98442841c392e6 0x210419281eb0e66 0x137422480c52366))))) (q (q (q (q (w 0x16fc0cc918709a6 0x30c0e1854d0342 0x1f843d885390ace 0x25cc098812f0f5a) (w 0x153424d8df28187 0xb5403b88532252 0x30c098812f079e 0x159c8dd91670162)) (q (w 0x21ac3a789730a72 0xd9c0d441a1a29a 0xb341838f310652 0x44a41048077017e) (w 0x37cc24d84b71f16 0x22e20e1ca750a96 0x45dc45e889b22f2 0x2c406182bd0342))) (q (q (w 0x159c8dd9167229a 0x1d3c43589730a72 0x44043a281908163 0x45ba061c5d30a72) (w 0x43748df8209072e 0x3f4c6f981c30936 0x2c42e9854d0186 0x14e42b391bb22ce)) (q (w 0x1eb43f087b1104e 0x25cc098914d025e 0x10f48e140b18e9e 0xea48a941918a72) (w 0x6868738327075a 0x14e42b391bb22c9 0x32b20e1c74f12e6 0xb3c37e87f52392)))) (q (q (q (w 0x3e2c8838c111952 0x1c1c47b427594ea 0x134c0c88a750342 0x4c43d884a109b6) (w 0x327c0618973025e 0x1d62061c5390ace 0xd9e19481a18e56 0x468410082990c8e)) (q (w 0x46741668d1f18ea 0x153462780c3193a 0x2c40c881c30ba6 0x4bc8a68a750f5a) (w 0x159c8dd91670262 0x41c3a789730a72 0x25cc2b391bb22ce 0x2b64058c5390e9e))) (q (q (w 0x6462e380b08187 0x70e01e801b2369 0x44a430e81b700ed 0x3bd46f9849b095a) (w 0x159c00d803d0386 0x14e44b980d50a9a 0x30c8b380b1229a 0xd4418e41c38322)) (q (w 0x1dc13a8fec859b 0x186c0db84d31d9e 0x1ec4413918d0c3e 0x644538854d083e) (w 0x70c058886b229a 0xf4061916701aa 0x2c64b985390ace 0x2332061c3031a3d)))))) (q (q (q (q (q (w 0x11fc2114191a35a 0x9d639a895e8387 0xdae207844522e1 0x443a1ecc5911c29) (w 0xd411f44dd8072 0x137626e856b0076 0xe1c71980c307b5 0x2172061c829216a)) (q (w 0x107c18291a914ea 0x153c2a88317198a 0x77426e810903ba 0x17ea30ec5390322) (w 0x1c2442386130186 0x466c2598c21100e 0x43842a785511c32 0x12d438440c385ae))) (q (q (w 0x30823a6cc030942 0x424061474f896a 0x30e30e80b10a72 0x246c3e1c3c318b9) (w 0x233c39a87d79212 0x2462429c8cd0bd2 0x2c2435c78b0f12 0x11fa429c0c310a6)) (q (w 0xc143d8836b00c2 0x1d9c36488330e66 0x272c27d84171efa 0x14e44628e550c6a) (w 0x17d441684a10bd2 0x226c2f889a50bee 0xe4418c48f7917a 0x445c45e4ad983aa)))) (q (q (q (w 0x15442da84b311ee 0x30c8a685390a9e 0x187442980b10be2 0x1ec2061c8cd0212) (w 0xc5c20f8eab060a 0x7742a7855110ae 0xc1426c900e8c3b 0x154418b861d083e)) (q (w 0x137408481dd0a72 0x453429c80c303ba 0x4bc07040c38162 0x137c331884081c3) (w 0x46dc25082010e66 0x1ec48d58ec91086 0x38400387ad2372 0x3b342d0837f032a))) (q (q (w 0x12cc18083151c32 0x75429c854f0aa2 0x4bc2b5461d937a 0x2c4084861c9087) (w 0x4244de461d8186 0x30e061861d03ba 0x278c0308d1f1a91 0x1eaa30ecbb11052)) (q (w 0x1a9c120885b057e 0x15ac73b80350076 0x187426c84d509be 0x214e36f8fe08c3b) (w 0x44043b084b50c39 0x15aa30ec5391942 0x12843e584d90266 0x42c29c8eb5000e))))) (q (q (q (q (w 0x18423e400781ee 0x2e8c06147cb888a 0x82433140c38a72 0x2d7c238911491ef) (w 0x1b248cb4bc58ad6 0x20643f047678ece 0x44ac70ac4231a93 0x15ac01a803b08fe)) (q (w 0x3b3e00084d909aa 0x184895803b0ad5 0x20a45d887e1088a 0x459277ac0011d9e) (w 0x1cf44ae4fd38186 0x1f843f68bc49fc3 0x44942b54bc581aa 0x403e00d85391b66))) (q (q (w 0x2f1480751079be6 0x6c2078ef51052 0x2f1600d8bb10a72 0x443e48387931219) (w 0x430a88ac0f5230d 0x4bc6165117895a 0x7400b823e985b 0x439a892cf510f62)) (q (w 0x4c240512985ae 0x454e01c912aa297 0x454c2b55161840e 0x1f6c3d28131040e) (w 0x459e16b8708a2a7 0x449440e820908a1 0x108c3f1881522c2 0x1e0a878c49d21e2)))) (q (q (q (w 0x1984363872f196e 0x12a28b0c20911ee 0x3154893516f8bb6 0x43fa62ac3af185a) (w 0x1eb487382bf0596 0x3154098912914ea 0x14e400d915310ca 0x315680d83af185a)) (q (w 0x406e0d1819907b9 0x43fe11887511fa5 0x471a893c0d5230d 0x32e43995129860e) (w 0x1cbc15283289973 0x82447b86610db6 0x6e489084a0a2ef 0x30b2890c01b0f62))) (q (q (w 0x1ec410080d71972 0x2046408801b224a 0x12847e488331dea 0x32e62f585f10bde) (w 0x1d84892c1970c45 0x12b425a88cd22f3 0x14e465c854b21fe 0x32e611880c30162)) (q (w 0x45e625684b522f1 0x437c65c8fd3178a 0x2c42f585ef0186 0x232a65cc54b0462) (w 0x9f40f551879656 0x32e474088cca32f 0x1fca65cd0ff0a72 0x1f7c31e873306c2))))))) (q (q (q (q (q (q (w 0x424488091970fb2 0x3f4c86f8bc50b4a 0x3b3c26e80050036 0x14e411880b10186) (w 0x1ccc238916a8fbf 0x403c06a80d70ad6 0x8c406190df0a72 0x18f439947f38036)) (q (w 0x3d3c21180d7102a 0x14e45e285a50fe6 0x3f4c86f80c30162 0x1fce3ef801b0462) (w 0x1f7c3f991b521d1 0x8c486f801b0162 0xd489547df8a72 0x43742b5803b0fe7))) (q (q (w 0x15aa7acc4dd1eb2 0x208c7ac91b508a2 0x17ec42388490fb6 0x127420784b514a6) (w 0x437c29c87df0936 0x8c47e980c30162 0x22823efc01b0a96 0xc74807c34306a2)) (q (w 0x32e43ef50e98732 0x1b7416187088fbf 0x174c2a6516b8e06 0x14e47e987df2333) (w 0x111487847df8462 0x14e40988ef50ad6 0x46a611880c30162 0x1d64880827f0d4d)))) (q (q (q (w 0xd444d28176a363 0x45ac8cb823aa367 0x44ac23a91b1233a 0x2c42d280c3064a) (w 0x469a192c3070462 0x1fe41cb875f04fa 0x15ac897912b0402 0x16943998307064a)) (q (w 0x44e441e84a10fb2 0x1e843d68df310c2 0x2c48d487b114ea 0x8c4061915310ca) (w 0x46cc45c43258a72 0x3d5c02b88bd1136 0x3b3c2b58df30246 0x14e407a832509b2))) (q (q (w 0x8c405890df0186 0x152c3ef8cb901d6 0xc9687f88cd0036 0x20fc4118f591021) (w 0x211c424884f0fb6 0x2332408c01b0bf6 0x12d4408882394a6 0xc9424d849d081e)) (q (w 0x8c406180b10a72 0x152c3ef8cb921fe 0x43fc2e988cc864b 0xc9629c83250a9a) (w 0x1a9a3efc7471855 0x1c9c3ac875d072e 0x18442d8ca7151e 0x20143d88b5f0886))))) (q (q (q (q (w 0x3d48bc84a11762 0x8c405885eb0bde 0x14e4740801b0b8a 0x74c15e823a9023) (w 0xc92424c31d0802 0x204687f88cd1022 0x403c42483772201 0x30ae4d28c3d21be)) (q (w 0x3d2c615820b220d 0x8c486f80c30162 0x153408380f501d6 0x15aa615c5390ba6) (w 0x1e94225820b0fe6 0x323c45847f38fb6 0x17a461588b51142 0x211c05885fb093a))) (q (q (w 0x437c07a81070fe6 0x30ae29c82310186 0x212265cc9a51135 0x313c34e837717ea) (w 0x17ec61590912202 0x211c2e980eb0162 0x30c07a81070fe6 0x32e461e900f0a72)) (q (w 0x15aa3f9c23121be 0x126c26c8ecf236a 0xc943f988bc9093 0x174c2a688491022) (w 0x437c05880c3020e 0x30c45c85390462 0x2dcc6fe47f38462 0x42e45e248498786)))) (q (q (q (w 0x1fcc2fa85f70e86 0x437c29c85d30a9a 0x1fce11880c30162 0x2d7a5e2c79916dd) (w 0x1b341dc4bf58246 0x1cbc8bb8c4f0652 0x82447b866109be 0x110c87885fa9857)) (q (w 0x202c4088c2b09b2 0x44e48a98865108e 0x174c2a680b10f62 0x2d3411880c319f2) (w 0x1fcc19282091ea2 0x2bbc87f88cd0a72 0x1872192d0ff119a 0x6e41c791211c26))) (q (q (w 0x2c42f585ef01ea 0x6c11883250b8a 0x278a30ec5391d02 0x1fce6508f7f2172) (w 0x1d8425a8ef5220d 0x174c1c7854d2202 0x2c429c80f5020e 0xc9411890df0186)) (q (w 0x439c193823a9023 0x15ac3ec8d1f232e 0x3b3426c87a10f5a 0x1d84423872b0bf6) (w 0xe3c8a991010eba 0x3d408385d3189e 0x8c406180b10a72 0x17ee408861d064a)))))) (q (q (q (q (q (w 0x17ec4088c552331 0x8c406180b10a72 0x1fe2192caef064a 0xc947e945fb875a) (w 0xb0463843258462 0xd42b542c18586 0x188c16090dd0482 0x278c3b08203032e)) (q (w 0x41f426e81d90c8e 0x17ac7e4882114ea 0x1d82160cc4f0bde 0x1a545f0861d963a) (w 0x137488e87329023 0x169484886470c82 0xc741a8889a963b 0x27fc8914b4d917a))) (q (q (w 0x2d3444f88e911d6 0x1c0c1bb915f08ca 0x13740e986470ec2 0x46d44e4803320fa) (w 0x137c2b588c50246 0x3d2c26884d909aa 0x30c2ae82c1163a 0x18fc11880b121be)) (q (w 0x327c08380f501d6 0x14e42a6832514e2 0xc2c61842c1989e 0xb043a1913914a6) (w 0x2c429c854d189e 0x3d419282310186 0xd412040c39326 0xa8414e89cc8583)))) (q (q (q (w 0x1d4e3a98c308617 0x1fd2061c5d30185 0x29d4873823b053a 0x191c35184dd2342) (w 0x15343b080f5020e 0xe3c6278aef14e2 0xc9486f85390ba6 0x3ab47a540c38186)) (q (w 0x2c76395875a9393 0x1f7c5a6d1a11865 0x30ae53a86410d46 0x1d7a5a6ca751699) (w 0x192c5a68727072e 0x1d7e26e8c2b234a 0x327c32390911059 0x41c3af8a750162))) (q (q (w 0x29c42a68b0301ea 0x14e411890df0ba6 0x1d825a6c0c3064a 0xa641b34c2b8ba6) (w 0x30ac0cb819f018a 0x8045a684d509c2 0x7640588a750fea 0x1d7c32386450fbe)) (q (w 0x29c458180f5020e 0x14e42a6823121be 0x2c619280c30ba6 0x191c05881a11d99) (w 0x153407a81070ebe 0x14e42e98b0314e2 0x2c619280c321be 0x2c605882311fa5))))) (q (q (q (q (w 0x23aa061d1150aa1 0x454444f40c5997e 0x1d8413c81e6833f 0xe62192c69518c6) (w 0x137c4d043678dce 0x153420d8f4b09b2 0x14e460c44e18a72 0x1e3c4a9475f9136)) (q (w 0x112c53a4b4d8f22 0x20b42b5810701ea 0x306629c8c9f0a9e 0xc0420d8ecd1f49) (w 0x22cc44f8e811dde 0x45042a74c318a72 0x22da619c5391136 0x35dc4644c558162))) (q (q (w 0x286477881ff14f6 0x22fc04a86871442 0x418c465878f05ee 0x2c44cf88cd0c7e) (w 0x1f7419288cc9433 0x153420f841b1f92 0x315418685391432 0x461a192c75f0162)) (q (w 0x233250cc14b1972 0xc946fa8a191022 0xc963af80b1133e 0x22e23afc3011d99) (w 0x264c192899f8212 0x1d7c75a4325917a 0x32fe53889329433 0x100a192c325119d)))) (q (q (q (w 0xe646f4436786ce 0x33e68bd82e305d6 0x35de04a86871d05 0x2efc0be843b15c5) (w 0x33e2571c591012a 0x3f444d4df58f22 0x3ad68a0889a9d03 0x101420582eb12ed)) (q (w 0x3bbe39e88c69d9f 0x267a778cecb1f79 0x11fa192c3251dde 0xc944c94ef5806a) (w 0x3d661a788b8864b 0xe6c4bb89d50811 0x3e963c58ecf0742 0x264a7e9c35513fe))) (q (q (w 0x1ce445c900f8212 0xef44ea4325864a 0x2f4a83ec40b080a 0x41f41cd8ba113aa) (w 0x23a408188a08737 0x286629c8a1897a7 0x2fdc0ae90ab14e9 0x286444f90dd81e2)) (q (w 0x4c464b50df97a6 0xeb461683e114ea 0x43fe70987f8a1e3 0x9b4754835d176e) (w 0x33f43c286e70e1e 0x441e1e7879f081a 0x29d41398bfd1d99 0xe9c61683e107ba)))))))))) (q (q (q (q (q (w 0x128441490f1220e 0x13ec25686171f92 0x17bc30885e90aba 0x2ff629c854d0bd6) (w 0x24c29886870931 0x704538887d114a 0x10348a28623115a 0x2c5c5d851078a9a)) (q (w 0x11bc3639123925a 0x91c2b587850932 0x48c0ff8223048a 0x22ec5c989fd0676) (w 0x441c27d84ad17fa 0x17a418e873d03da 0x103407585eb0bde 0x264c29c854d0036))) (q (q (w 0x16548ac83cf0f3e 0x91630885470aba 0x185c7e490df0941 0x6c2f585ef095a) (w 0x3dc1808ef0848f 0x30c444f83890ebe 0x2f4c12391451166 0x264c2f585ef0162)) (q (w 0x2b0a123c5390a9a 0x228434384991c06 0x31c2561c40d1512 0x384c1688bb708da) (w 0xf8c1ee83a90ff2 0x20a44c9801b21e2 0x2ff629c854d095a 0x1b1c3878ea92245)))) (q (q (q (w 0x48c2b5878508de 0xcec19e81ff0446 0x12b427d840d0aba 0x12845fe8ac3215e) (w 0x13ec25686171f92 0x1cf4122910706ee 0x17ac2f785e91866 0x264c29c854d0036)) (q (w 0x45641e7879f0df2 0x18442a3855d0b2a 0x380c89b856a848b 0x2b0c450863f01e2) (w 0x15742ca801b0a72 0x185c27d86110a8e 0x17bc2f584ad0942 0x2b0e65090fe8e1f))) (q (q (w 0x43c456190dd1165 0x185c7e488290e1e 0x6c2f585ef095a 0x441a387c5390a9a) (w 0x264c1a2870f0e7a 0x15742ca91590a72 0x1e7c61986110a8e 0x9161e782450c22)) (q (w 0x234c2cad0f11585 0x4c4890470f91ca 0x124c21d856b01aa 0x2b0c5db80950d0e) (w 0x1c3c39e88bb21e2 0x2ff600d840d0a72 0x15ac618cca71d5d 0x124c464843b0c76))))) (q (q (q (q (w 0x22fc04a868713e6 0xc7c45b8eef14e2 0x3f2441487e917fa 0x2c427d84ad0c2e) (w 0x10344c985eb0bde 0x18443cf85390a9a 0xc948618245079e 0x31c632381e897fb)) (q (w 0x3f241898ecb0fba 0x1d843ae84b50e56 0x23944688ef18712 0xf8c14c83dca15f) (w 0x437e1c490dd9586 0x23ea87fc8e9121e 0x43fc50c90f11586 0x264c29c854d0036))) (q (q (w 0x22e486f88cc9587 0x17bc25686171052 0x437e29c854d0bd6 0x243c878c3890ec1) (w 0xf4c4c650ff91d2 0x430a4c6d0b90ec2 0x2ff61928bfd21be 0x3f2441481b90e1d)) (q (w 0x445c00d85eb0bde 0x14e42a68353068e 0x20a40dc8ac28e1f 0x17ac2f78fc90942) (w 0x6c38790af069a 0xc9429c854d1326 0x2ff488b8ac38162 0xc9429c854d048a)))) (q (q (w 0x1ec401c856a848b 0x6fc0788e0302ba 0x6e42ca4bfd8a72 0x2ff445988a121bf) (w 0x17bc7e484a11052 0x14e42a6801b0bd6 0x451439e88aca20f 0x226a890c41b095a)) (q (w 0x17bc89084a117fa 0x14e42a6801b0bd6 0x23325fec3251326 0x14e42a6801b0b2a) (w 0x20a445d81b91326 0xc942f585ef1f92 0xb2b 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15786408082237463954542165518253727750),(18,8117540287059636330629),(20,6789194545579405975685),(22,574473094970082794893888102536),(37,13825794191),(38,1035941177416278159),(59,21761550277852453192908804),(66,70124486732194071404748933),(78,900812294652559497),(79,116560313385109),(88,5839167529),(97,3431477248763514880006),(98,105561438289972),(108,1751951388109856789),(112,26297162090371741957390355),(114,12483518613),(118,27203708975691972105781252),(124,222652782518278),(142,55531042119757),(144,68726255394893),(154,84023517582450822507331602),(200,1015908),(207,83571205636120),(208,68726725247027),(225,802215371554238147716746117124),(290,5213210693725490495024251779342421),(291,41874373711477071503465578518515720257),(306,220455974060076),(314,139654956302436),(321,631417429234200764237563035796),(323,9445800424966601416864),(335,30239925592079),(337,8117540287063462060180),(352,216195324652478471),(358,7121289988698641997972),(371,477901076598062975933941399685),(382,348491185430730741382270250912280632098960),(383,347127895805225232848442309977061838684296),(389,69827377356839),(402,4649007399122781249600),(433,15053110685878018875453),(435,5192928280801462217218529860952240),(437,27204041057644087159070738),(460,106115557138606),(461,77380587377133459648880800),(477,4648863265240792809516),(492,77380144799411770624311449),(510,68010194889103056108527801),(534,8707908163812835532964),(579,8707894637619850805385),(592,224306412503116),(622,391858250309730311),(624,2555838656237122409778069952454741),(625,38387453479846891496267846),(626,572019280922140745),(674,14351972260597132320786),(683,125359158239381),(714,5111617868379263239358437235793996),(720,382836208453361669),(724,1148524020133732502),(765,14905261980171605827628),(766,4649007398023202455628),(782,55617266090229096470249509),(787,1013428126947221654),(798,213861857525859),(801,4501496501875354517541),(811,4095641109555126394930),(819,70428452361209932601024662),(820,131404995559591),(838,1049465172316979241),(839,72544330876505513857974438),(865,138554573168781),(895,8412530502476195242009),(903,2810145734043266863788626733759081963594252309),(934,123314603001751481291939888),(935,37480722248671019093499948),(937,37782953708079925550424114),(943,391858251249393671),(947,1000293939306824141793743487026),(976,213856219611140),(977,53332018872340),(978,216055242866692),(979,1787951593732325385),(980,108307600261140),(981,213858904293420),(982,222652312633348),(983,3318039),(984,224851335888900),(985,59380406575172),(988,3350793),(990,3318029),(991,3350797),(992,3186959),(993,1148557008100139191),(994,3186967),(996,3252503),(997,391853304319385607),(998,77380587498732843845845076),(999,3350807),(1002,3350811),(1003,77078356079876674463203382),(1005,3219749),(1006,3252517),(1007,563003834994483255),(1009,3350821),(1010,3186983),(1012,3252519),(1013,3285287),(1015,3350823),(1016,216057927548972),(1017,2535603285634659092710122595033134),(1018,217707194990636),(1019,14905230450026009223186),(1020,222105241501740),(1021,224854020571180),(1025,167681563672652),(1026,213861052039244),(1027,216060075294796),(1028,220458121805900),(1032,55617266090229096805867612),(1033,9408978994412817670304),(1035,3252549),(1036,3318085),(1038,3187015),(1040,3252551),(1041,138546988810332),(1042,3318087),(1044,222657145061452),(1045,14942268070955837972498),(1046,217709342736460),(1047,14757823148216879308818),(1048,15052948535398095282194),(1049,218259904036963),(1051,972895727079120967),(1052,3318097),(1054,224307217989731),(1055,216060880781411),(1056,222108194734179),(1057,391858252256043027),(1060,633902377621486703160067424416),(1061,3318111),(1062,3726625148993387438100),(1064,15053110685878018850874),(1065,1148550411634647206),(1066,3187055),(1067,486444288650321940),(1068,486444289657053225),(1073,454900949786730537),(1076,140202833862860),(1077,1157565308946088000),(1079,8892371098750474723463),(1080,959377234770149510),(1081,18135842856281024290144260),(1082,18135842856281025699545094),(1083,8892362091551219982469),(1084,35737685065760),(1085,1040457421293019305),(1088,756683907134595081),(1146,8412616116498780954676),(1147,495452588557656105),(1206,463922444504809545),(1207,1148540514956067020),(1208,69827377741886),(1209,51682885672982),(1210,563009333223923780),(1211,140200686117036),(1212,69825297276990),(1213,69823140833611887920095368),(1214,382838957635182617),(1215,382838957366747161),(1216,1148536666665377990),(1217,463909248217432086),(1218,463922444504735766),(1219,69825297104947),(1220,21103522817663573781386730943262277636),(1221,572024230469492798),(1222,20771378162183769395907665825758453782),(1223,423386197889835033),(1224,34088551882774),(1225,50583374045204),(1226,69827377725500),(1227,1013428127551529110),(1228,32989040255001),(1229,35737819324441),(1230,833250047998459944),(1231,12080291861),(1232,60480052568134),(1233,192970331111500),(1234,106113677860960),(1235,534845713204365852970920181800),(1236,77077323035185857238147232),(1237,1153061708514517182),(1238,454910297179234340),(1239,8597047484457519939624),(1240,833250047998476328),(1241,833201119059836952),(1242,1044962121573015718),(1243,828731604964130839),(1244,1040450275608436886),(1245,69827377872990),(1246,30240126828564),(1247,572017632124526614),(1248,77380144655278989490192553),(1249,53332018757657),(1250,833265441161150488),(1251,8006751703237483102272),(1252,237713202851774116047855476780),(1253,119307280056392),(1254,69827377872958),(1255,68010047315148817164320903),(1256,572024229194113079),(1257,3172948079714691497988),(1258,106115355779241),(1259,106115288473640),(1260,30240126607365),(1261,77380144799410671112683673),(1262,7379386762146062336052),(1263,9335137994716412084412),(1264,16979230772),(1265,3320765255823988736044),(1266,968375087236718727),(1267,968384434159108228),(1268,101167351906367),(1269,7010591510957722353799),(1270,55529901023268),(1271,8560262140434176327816),(1272,7969961796232293253152),(1273,77077913371508819166044296),(1274,9445872508950931939516),(1275,571992890495336480),(1276,1144037465621381275),(1277,7010591510958125162646),(1278,140200551833772),(1279,6641553030194527731764),(1280,72846340790327503502999688),(1281,1153060607593250925),(1282,9334953321283770163254),(1283,77380587521269540660576461),(1284,46733808001044),(1285,572019281996005438),(1286,1144019321397624999),(1287,1144045712428294318),(1288,1040432681274646678),(1289,77379554463061318557016224),(1290,572019281996062790),(1291,72846340749789059542712456),(1292,15089828512194930057237),(1293,118207768879236),(1294,84122774044758),(1295,100615582834820),(1296,72845197092194933510815880),(1297,9371635123209427206198),(1298,68727664771125),(1299,68727664812085),(1300,454896551270359060),(1301,563012082607030332),(1302,4648867771589467684908),(1303,65289410679057909309161617),(1304,571992890495352870),(1305,7969822186295728988181),(1306,45633759518740),(1307,201766424133708),(1308,33854018585810625662386222),(1309,3320765255821304053764),(1310,2140029502323630850052),(1311,68727664771137),(1312,32989040255012),(1313,178676679950412),(1314,4612194984565687156772),(1315,572010484829143110),(1316,34088551882790),(1317,7969898772232433369169),(1318,4612194980717128228932),(1319,454892702644117542),(1320,51682885673030),(1321,69827377856604),(1322,571992890495377446),(1323,54431530385428),(1324,50583239802933),(1325,53332018872373),(1326,8412616123095850721344),(1327,8855464076159572877366),(1328,508960090381426720),(1329,633901471333153050184327495884),(1330,508942496181854240),(1331,562985691106377760),(1332,4685909891719534927897),(1333,563017031214440493),(1334,83015275585544),(1335,508960090515251217),(1336,454914145604223049),(1337,67626139820052),(1338,218254266122244),(1339,9445602263833815408807),(1340,414377898519330836),(1341,633901471333153050184327233708),(1342,8855464086055177527368),(1343,67623656407062),(1344,328801260268757017),(1345,563000535318700052),(1346,201764276387884),(1347,83015275585556),(1348,8412616117598292582454),(1349,563017029805252677),(1350,1040433780048076967),(1351,508960089106333704),(1352,4169401049959085973529),(1353,382836208453320729),(1354,1026930671908069381),(1355,436899746289025041),(1356,67623992074260),(1357,4612100396326712680473),(1358,508960089106333764),(1359,495452588020785190),(1360,563009333223923732),(1361,67627213692996),(1362,88512363921416),(1363,68725651431484),(1364,563000536661000252),(1365,454910296977907782),(1366,382835108740366361),(1367,900799097895395409),(1368,53332622876704),(1369,53332622934041),(1370,1153061708312879287),(1371,7342659925882056720471),(1372,122602056810528),(1373,247715573369208839),(1374,314473646348514927369418973228),(1375,328780366661976069),(1376,30240126844950),(1377,41874434491849262319238820426081280076),(1378,391851654179504150),(1379,563017031214735452),(1380,238708374114467845),(1381,454892702174330888),(1382,118761685434463),(1383,68725651243059),(1384,563000534983155732),(1385,238708374114582547),(1386,3726571094801937383449),(1387,8523260544995784310824),(1388,29140078370836),(1389,46733271146546),(1390,68725181423666),(1391,563017031214342189),(1392,68009493773195773224362132),(1393,4888617848253042591941692907774034),(1394,1134986275296976928),(1395,67626274054214),(1396,125352715100269),(1397,990910679572062229),(1398,455617248347862551842482069598),(1399,68725315903508),(1400,68725315903541),(1401,9445818464106941358256),(1402,1148524020133961878),(1403,328789163828887577),(1404,60480052420678),(1405,495452589698629654),(1406,77378373754333815486283921),(1407,77380661164111953577377937),(1408,572024230469492830),(1409,68725181661204),(1410,4665518777507808689520197888180360),(1411,106115691372716),(1412,117657945956485),(1413,1013428677844263110),(1414,1013430327178879174),(1415,972895730301067411),(1416,1153061707440644286),(1417,1148541614467588279),(1418,68916151280401209981665300),(1419,60480052568102),(1420,69827377668156),(1421,109413756493959),(1422,68726724984883),(1423,5192920848324896149784143857320140),(1424,1144046262788087982),(1425,38387490413869084560539692),(1426,455617247499303311754627047497),(1427,69521204589656107308613785),(1428,7969822193993922060423),(1429,9408924951217289207968),(1430,67627347927110),(1431,77379554481080115515695264),(1432,77380587521266241387438240),(1433,77380144799408473029337248),(1434,69827377668149),(1435,563017031214735420),(1436,563012082606833700),(1437,101167352037399),(1438,7969822190145161576581),(1439,508946894630821896),(1440,508946894631018513),(1441,77378373754333815083688096),(1442,77380144655277889710121120),(1443,1040435979876753583),(1444,463926292795432998),(1445,131398552535110),(1446,1157565304919687264),(1447,121504558719036),(1448,77378373745326616365760657),(1449,1148524020201087142),(1450,1013431976379195542),(1451,846777897163235461),(1452,846777897162416149),(1453,38551993393280761245843148327401603204),(1454,68010010282024888819695752),(1455,463918595878494230),(1456,127558852092039),(1457,572025879736934494),(1458,77380587521266241387331744),(1459,77380144857962415681773744),(1460,8302021240249378193558),(1461,360328106927792145),(1462,9445602261633180622909),(1463,9445818439364641202336),(1464,508966136420106257),(1465,9445602261634725044384),(1466,1040432681274491015),(1467,38085295888482371839295534),(1468,9372026932528314458153),(1469,633902378027301561982795448454),(1470,131403989049519),(1471,1153061704688918703),(1472,824258249356419222),(1473,70126220906302428157116551),(1474,1148541614534877334),(1475,828762946816958503),(1476,32989040254996),(1477,572019282331623472),(1478,140202632265839),(1479,69827377668161),(1480,77378373727311667563593878),(1481,1148519072331563158),(1482,56631627399206),(1483,8855391997672062066729),(1484,72846304040972138493558920),(1485,8855337954475728314409),(1486,116558434312327),(1487,9445746396616224669791),(1488,139101174472878),(1489,68725181661237),(1490,138551150149807),(1491,46734747664437),(1492,72846304040972138493051015),(1493,1135007166018068534),(1494,1135017062092513341),(1495,140754602934335),(1496,30226466255621554296102916),(1497,309519165997544756919897989124),(1498,9298239938638539014164),(1499,9298185943824139460677),(1500,959350843269857414),(1501,117108257235078),(1502,4612194980715517452305),(1503,72846082639502610793832584),(1504,32946549349750620708782124),(1505,250093509938992619872183500836),(1506,8892344059559316725920),(1507,9445881505702947012790),(1508,14647138180724011745284),(1509,508942496181780497),(1510,824242854582960260),(1511,9408924968811891458255),(1512,454896551270432809),(1513,6715425574331791884309),(1514,9335065917328413089937),(1515,553998283530739753),(1516,4612194980714644938793),(1517,4169401060404647960601),(1518,7047444454062500708488),(1519,14315051745353585434628),(1520,563009333827960868),(1521,3136320334185749331972),(1522,50583239688217),(1523,508960089106317320),(1524,382828510462550033),(1525,508960089911697440),(1526,55617265986633109827395657),(1527,508963389318750249),(1528,118210788769887),(1529,382843355748802580),(1530,680100174420918345),(1531,1787959290313760772),(1532,7121289990348714803263),(1533,69825297096763),(1534,448180238051469423393760796757),(1535,563003285440167968),(1536,69825498669118),(1537,1837530776884428881),(1538,4685896383670841393178),(1539,69827176046639),(1540,508967237811044429),(1541,572025879736918076),(1542,563012082607079492),(1543,22542136057861),(1544,495452590638030889),(1545,3173083187703512612868),(1546,2089249138005693364918512594763780),(1547,508942496047636512),(1548,2535556246633323142880785773215766),(1549,212944427136656475319624056836),(1550,4648867771589669011500),(1551,2287643990609495269397),(1552,37480722248671019093557292),(1553,490942942623146004),(1554,50583642480660),(1555,15089819488501457166344),(1556,69825296998447),(1557,68726725189692),(1558,47832917008403),(1559,34088551653395),(1560,88859848212345678522023959),(1561,810731501985128533),(1562,88520819679252),(1563,53332421550148),(1564,69825498669088),(1565,1148549312122929356),(1566,106115690905654),(1567,45633893752854),(1568,105559626096665),(1569,75319768064036),(1570,68725651243067),(1571,35737148137504),(1572,463924642386993193),(1573,1148536666665377993),(1574,463926290647785513),(1575,8389361723),(1576,69822679752751),(1577,30224768984008543076139012),(1578,11275001941),(1579,454910296977907720),(1580,3726625152843020312601),(1581,247725470047715335),(1582,1148557008100139198),(1583,123617351082568498106777646),(1584,869299193969549462),(1585,4612194980717128228900),(1586,633898146602546530435076145214),(1587,53332018855968),(1588,14646962519995230396420),(1589,328785314934104086),(1590,33853465129440271045066768),(1591,9408979020804653588671),(1592,88255606532848564664836100),(1593,167679415926828),(1594,33852284393686771224117264),(1595,1040453574210543817),(1596,307042983687456031321362907180),(1597,981902929958609095),(1598,25390246441303524050518020),(1599,25390246441303524251942918),(1600,999917329072070806),(1601,1148557009375576286),(1602,1148557008099475558),(1603,1153061708514517214),(1604,25994783138088232987705348),(1605,1148557009375445182),(1606,1153061707239137463),(1607,1148550411030372535),(1608,4685936903971114770473),(1609,118209782145156),(1610,1482876),(1611,30239858483222),(1612,247725470584791078),(1613,172884213632027008649969336541412208074756),(1614,68725651152941),(1615,68726255427661),(1616,68725651284027),(1617,309518863138783445221504286736),(1618,68725181653069),(1619,56631425687559),(1620,56631627227183),(1621,382828510462550021),(1622,59380540940324),(1623,30528771529027799841030148),(1624,463924644064911433),(1625,463924644199129120),(1626,18610672678221916912980718385530798089),(1627,105007051849766),(1628,106113677393944),(1629,77380661380308928101482672),(1630,59380540940356),(1631,76774168810667520975085650),(1632,14610258205025279508553),(1633,100067705847862),(1634,55531578957860),(1635,787368252881775604444546121774),(1636,69826371149918),(1637,69825297080375),(1638,69825297129531),(1639,1157494381789184064),(1640,28110329535436439895031814),(1641,454917444675936324),(1642,9445881516150925017278),(1643,1071984270166909129),(1644,1148550411634532553),(1645,56631627014151),(1646,72846340826363998915141768),(1647,360328107062009881),(1648,572024229395554336),(1649,68726255132717),(1650,572025876515348512),(1651,37782953708079925550268453),(1652,563009333827764284),(1653,436892599463755784),(1654,108312969494662),(1655,4612140933121606918180),(1656,328785314934104084),(1657,572024229395554366),(1658,1040435979809579158),(1659,247720521641435143),(1660,77380661164109754352869536),(1661,1837528577391312965),(1662,77078319199900433626169534),(1663,1040449725718405270),(1664,132504104681649),(1665,972895730300788883),(1666,999917325984645255),(1667,8191322747112812363911),(1668,972895723387936791),(1669,454893802491289620),(1670,69826370846779),(1671,1153061708514468047),(1672,33853944789827131569438764),(1673,33853944789827131569438781),(1674,15053047628335000698926),(1675,9445818460806795624557),(1676,563003286044188704),(1677,68725651497020),(1678,1148550411634417830),(1679,1819489987478298665),(1680,571992890025566240),(1681,1071984270166646959),(1682,1085495069048758447),(1683,515045322516465967765447049350),(1684,1040453574143320214),(1685,67708037221178442364682390),(1686,972895730502393991),(1687,1153061707239055532),(1688,50583642480708),(1689,1153061707239137452),(1690,1148550411030372524),(1691,1148550412104114353),(1692,454903699236519941),(1693,563017030409265229),(1694,463926292258414633),(1695,9408924972109419585729),(1696,1040453574143418569),(1697,67103352950408152362049574),(1698,70126220906306276918108296),(1699,53332488609824),(1700,2662693),(1701,68725987065888),(1702,1824027674583752780),(1703,1783495277937418316),(1704,70126220825214540153864254),(1705,906210194089666827543604756526),(1706,563012082606932016),(1707,436900845800652817),(1708,7822068058931142991945),(1709,122060220317767),(1710,122060219670551),(1711,9297978721614351212598),(1712,486444291670548557),(1713,70125667467949770584162437),(1714,68726725247067),(1715,563012080190726176),(1716,574473094970082794893887996036),(1717,8560329690579020873862),(1718,8560262142083443769477),(1719,574473094970082798742581878982),(1720,9445881515601102094542),(1721,67103352950434537419497510),(1722,7969916788280344584325),(1723,72846082639502610659614873),(1724,126452360945775),(1725,8191327264457543311495),(1726,77078319244940828349309135),(1727,1144046262788169902),(1728,436892599463739424),(1729,328780366661992455),(1730,68725181661209),(1731,2398355982998862823446),(1732,3800484178484821090336),(1733,563005485335814217),(1734,463926293332353097),(1735,12027664488512367419431),(1736,277331515718200808123054522372),(1737,463906499438460975),(1738,463901001544548359),(1739,2089231806845254059076751080964100),(1740,56631426162767),(1741,109406776270916),(1742,14462814868921438027822),(1743,43865984355344027380876936729304547332),(1744,855785096552505513),(1745,1148538315999994054),(1746,88255311515560969450618884),(1747,454914145603756037),(1748,631416522428858306711823810598),(1749,563017030878896181),(1750,1076486768202145926),(1751,123709890928846),(1752,33853944789819433645621292),(1753,1992356458997280194564),(1754,53332622876737),(1755,571992890830938144),(1756,77379554490087314904653984),(1757,1035950524204638342),(1758,905307647540011140),(1759,65289410679069454651039877),(1760,2408769074122888558802038175874258175773507716),(1761,9335137974922451017888),(1762,563012082606833724),(1763,4612194980716322824252),(1764,1148550411634352305),(1765,454910296508121096),(1766,1035941177416278153),(1767,69521536635570077278847113),(1768,77380144830940816776732848),(1769,999917878961954969),(1770,1148557009173881022),(1771,508960090515644448),(1772,65288783476248604302254213),(1773,7969961814377993674887),(1774,4612194980717127925777),(1775,1035950523265114246),(1776,8486475169636828758150),(1777,689131017068421254),(1778,508963389319012425),(1779,122602056753184),(1780,77380661164111953577476256),(1781,77380661380308926490812592),(1782,122606351818844),(1783,7969822190145161560199),(1784,83019436843093),(1785,30225949719762040749342724),(1786,77077322904561674486096032),(1787,103912372674652),(1788,508960090515800137),(1789,454914145604149273),(1790,8486358059002946240680),(1791,414377900465627161),(1792,572019281391935567),(1793,1842020078028251140),(1794,232759931426677612220204130308),(1795,161084493905996),(1796,454917444139032612),(1797,1035925232349929606),(1798,569509848836932696514374058118),(1799,77380144848956865694474416),(1800,454914145604149268),(1801,563000535318634528),(1802,10810242428942808555524),(1803,77380144799411771564171424),(1804,52232909922324),(1805,391858252256043033),(1806,29139205824534),(1807,53329870921750),(1808,436884899660742676),(1809,572010484829167681),(1810,77380144799411771899830473),(1811,76473450434700800018350225),(1812,1071984270166843593),(1813,441397847553171511),(1814,1085491219885859020),(1815,9445881516150522241214),(1816,35737685082132),(1817,46733606690866),(1818,46733606707253),(1819,75321446023236),(1820,64987179224159199817810068),(1821,8449478083853298245780),(1822,42041724001885539835292774635983650992),(1823,68723033915417),(1824,77379554490087314904318097),(1825,118761685901462),(1826,292768063391268881),(1827,4686035998007800373303),(1828,9445602261633180622897),(1829,122060287959175),(1830,4612068860133533720601),(1831,118761685573767),(1832,328780366661992465),(1833,35737819324436),(1834,76472860125378542650794137),(1835,35738289143833),(1836,68723839320089),(1837,4381525419301992256451824401318020),(1838,8449622213886123122823),(1839,572025879736934462),(1840,184665178586120209),(1841,968373436022988947),(1842,77380661308244735987212496),(1843,35738154827793),(1844,106115288473652),(1845,1139534415481462938),(1846,571992890830938160),(1847,65289669010057028514816133),(1848,571992890495352854),(1849,571992890495377430),(1850,508967235931873297),(1851,508967236401635369),(1852,562985691106394148),(1853,70124486732196270763475077),(1854,1062977070777794597),(1855,69521425955105635424600198),(1856,10201243669),(1857,72846340934460285912645768),(1858,35738289086496),(1859,65289410679057909309161607),(1860,65289410679070554162667655),(1861,9335137974922383720601),(1862,13503584177088541343783),(1863,9408708773487305867414),(1864,9445872506202152755387),(1865,1144037465621381325),(1866,65289410679062857581273238),(1867,68009493773195773224362134),(1868,30829748465705265861550086),(1869,562985691710398496),(1870,586853704731496090487578239174),(1871,423386197419933718),(1872,99516071190662),(1873,2089249138005804045390101610545156),(1874,1144046262788145329),(1875,463926292795531271),(1876,591805464962424588981524570308),(1877,1837528577726980174),(1878,38386715538020300621275180),(1879,88859848212345678522023942),(1880,79171347292193),(1881,83569393803297),(1882,98966247743509),(1883,563003285440069692),(1884,901253294632539205489865859109),(1885,123709689569481),(1886,2535603286540910613948541442342918),(1887,6789194545579406041221),(1888,69827377766453),(1889,563017029805056045),(1890,230282539526668469289428901894),(1891,9408852905718818726041),(1892,16617114660564635238629881849370001412),(1893,563000534513369133),(1894,391858251249369095),(1895,77380661164111953577451680),(1896,869295895434617001),(1897,68725987065921),(1898,68723839320096),(1899,35735805804564),(1900,563012082607030308),(1901,8560118009301034106889),(1902,68725315903513),(1903,184668477859242001),(1904,534855083523314630902685024391),(1905,490936345016475718),(1906,70124486754715918436475046),(1907,1153061705090981983),(1908,77379554359468630516039833),(1909,1148524020670898357),(1910,572025879535558743),(1911,1482852),(1912,20771155063107280694270749839542517764),(1913,13745237663752),(1914,360328107061862407),(1915,1153060607592603709),(1916,4543789653634645920312620712378516),(1917,9408979020801700774077),(1918,64987179156600257604927636),(1919,9445746396616225054880),(1920,572010485164728352),(1921,572011034853392434),(1922,77380144799410671918325920),(1923,114905475432480),(1924,122609573044256),(1925,1148557009173881015),(1926,436884902009765913),(1927,4612122914324513988628),(1928,65289115463598735545761925),(1929,1040449724912705683),(1930,77380587593332632860598448),(1931,1040449724912705686),(1932,77380661380305078736593041),(1933,1148557009375518910),(1934,1837521980522930254),(1935,463926291520200745),(1936,454892702778163205),(1937,463893304023654407),(1938,1148557009174143198),(1939,463901001544704022),(1940,2990417),(1941,47833453633555),(1942,463918595274121235),(1943,21103786615272209530562675806100832260),(1944,33539064520742),(1945,463901001477644326),(1946,495452590436966473),(1947,495452590638293065),(1948,391843405828882440),(1949,139103322218702),(1950,77380144799411771899814089),(1951,54432000286740),(1952,423386199231766547),(1953,70124486763719268796407943),(1954,116560313360519),(1955,255042852133805447216663412740),(1956,17115717215089039464917264092310323204),(1957,4649011904371877331020),(1958,508962288800735305),(1959,20771215885574268217015515326938398724),(1960,47832447107091),(1961,563017029335531597),(1962,4543789653634535239848178455068820),(1963,391859902127611912),(1964,106115288604724),(1965,65289927187903518518485139),(1966,68009936535594184767340680),(1967,53332488618001),(1968,68725986893841),(1969,72240106916522971331068040),(1970,139652338819167),(1971,139646366089276),(1972,138544975429664),(1973,1144031959606591520),(1974,9664471073),(1975,1080973868241920017),(1976,1040432130579177622),(1977,563003286044188752),(1978,1148541614467629206),(1979,53332421533776),(1980,62127776063527),(1981,3984951630216428855321),(1982,307043285955912527111399260236),(1983,563017029805154349),(1984,999917878961823879),(1985,999917878961578119),(1986,8523409192380991725769),(1987,69826371084375),(1988,572017629976780822),(1989,30830486416546749686530052),(1990,38386900045993434027507756),(1991,123709689569425),(1992,53332622811168),(1993,240187571441019956135555612716),(1994,30829305680793252013326340),(1995,9297992271997732044824),(1996,1144037465621504206),(1997,117662039179350),(1998,1071983720276877513),(1999,152462619176798679263589277488309508358176),(2000,1071983720276615337),(2001,8412679160296561352741),(2002,9408978994412817555616),(2003,436884902143983641),(2004,21762140573662811898560516),(2005,17531416839961858464342022),(2006,508967237542551600),(2007,14905261978522136944672),(2008,495452587550908438),(2009,572013781216305199),(2010,999917878961954963),(2011,454892702778335252),(2012,8560118009301034123397),(2013,77379554481079565961142425),(2014,247606143699950350403966746630),(2015,65289410719601851297374341),(2016,572024230469533775),(2017,32644723754748930249170997),(2018,572004986935435337),(2019,454896551270432813),(2020,1783478785128718412),(2021,13503521126143398363185),(2022,68725181481013),(2023,1148548761762848940),(2024,222854899623056136557652131844),(2025,5172640904928366745990497261060148),(2026,990909029500002437),(2027,66498890031625530464845957),(2028,391847256133115929),(2029,563003285440184340),(2030,572025878663061566),(2031,963883583378350217),(2032,138550612820068),(2033,454892702644117512),(2034,3210062261837581459476),(2035,30830929165428868883472390),(2036,968375087236694169),(2037,463904850171043881),(2038,463901001410486280),(2039,7969822190145161552008),(2040,314473646016419480950440149036),(2041,382835107062530056),(2042,29017540449518823783596048),(2043,309519165997544756920166334510),(2044,68009936535594184767242373),(2045,65289853400915678338285701),(2046,28715419661567709145317420),(2047,77379554481080115716956305),(2048,3210048751038498021398),(2049,391851654179504153),(2050,549493036447842323),(2051,423386199232012307),(2052,959350843269759108),(2053,65289927318509556509859976),(2054,65289927187904618030112904),(2055,50583374045237),(2056,28715308994614063085436932),(2057,572008833883758630),(2058,391851654649405465),(2059,454899300049502253),(2060,3394583752918373408805),(2061,51131653275669),(2062,55531914371117),(2063,1842007985816510510),(2064,31131795439656287464644612),(2065,8486502191785355886792),(2066,309512213530320782689804173358),(2067,37782252628212986168188974),(2068,25993934493259411985842180),(2069,100616454529047),(2070,161082346160172),(2071,17531343052985563626119172),(2072,68726725238869),(2073,7932955736791659626649),(2074,1004372540053184550),(2075,328789163828871193),(2076,25691666153874806527926278),(2077,1035941177416278183),(2078,279808000370424894123485380652),(2079,2398315446753254703125),(2080,486445391383273513),(2081,4612194981816908029993),(2082,69827377856572),(2083,4685981954812271992864),(2084,162179173105668),(2085,255045269358156281734655688708),(2086,549710667369576943814858579993),(2087,4685981954812607651913),(2088,382843355748802585),(2089,34156176249234388490338350),(2090,65288783381669163635449991),(2091,454910297112125460),(2092,14647043587536429703177),(2093,17114986961677228093904426061900455940),(2094,17531453733450004876681220),(2095,563003286044237904),(2096,247715573369307155),(2097,55617265986633110162939977),(2098,549493033964593171),(2099,172880058922299996417120099891054009958404),(2100,68723436593188),(2101,34088820334630),(2102,572024229798355023),(2103,3726625148993857298457),(2104,309515537338333352333466976260),(2105,314465485176787228646323568644),(2106,68725584339012),(2107,563005484866117705),(2108,25993897608793307228454916),(2109,454917444138770437),(2110,77378373745326616365834400),(2111,436891499951816712),(2112,69826370871355),(2113,4686036006805369921598),(2114,68010268698601747599925408),(2115,360328106927792153),(2116,283753167957860360),(2117,143617668984422448746939432964),(2118,508942496182009897),(2119,423386199433338905),(2120,68726725271643),(2121,3468402264857574121497),(2122,15053106176229332729888),(2123,68726724976693),(2124,14610393325660497461292),(2125,1153060608667254845),(2126,27203708975711765798461486),(2127,4503227308494622784180330819666054),(2128,4612194981816908292169),(2129,508942496182009901),(2130,62129789599789),(2131,4612122903329531928601),(2132,436895898468458528),(2133,391843405828792327),(2134,30829748429675369062522886),(2135,343034536893896134274706743554657862615044),(2136,563017031214809165),(2137,52232104517700),(2138,1819524072808636460),(2139,572019281995808830),(2140,563017029469773901),(2141,21103401209868102256751613842127110148),(2142,77380144857966263972266129),(2143,67627347927078),(2144,572019281996005414),(2145,53332488618049),(2146,14647106637931078631428),(2147,56630687752199),(2148,56631426015279),(2149,65289853400911829846261893),(2150,2398355985748178935849),(2151,508950742452011053),(2152,64987179224159200287596694),(2153,53332018733109),(2154,14647097629632178044934),(2155,65289115526649130328965268),(2156,391835709247488007),(2157,319781964573900807),(2158,14905532212092636463136),(2159,8195076442048978388899419623186436),(2160,62128782958640),(2161,508942496181723153),(2162,37936372719621),(2163,35738289045525),(2164,58337349301477045585756184),(2165,14499388562457818710020),(2166,1148557008301703358),(2167,123616465476733266517180420),(2168,563009333223759925),(2169,441403896880578610),(2170,572025878461669447),(2171,572025877991931983),(2172,8295720954246004785564738170028036),(2173,4888635183343634662821144357437576),(2174,35735805788168),(2175,76169042061271781012414518),(2176,68725584339004),(2177,14610258207224705490976),(2178,563017030409134125),(2179,343034868876376526845248242732063743549461),(2180,88859811120683203371794438),(2181,184661330094096391),(2182,30226134187202777844858884),(2183,9482765964655509372982),(2184,314467298860705093116236202009),(2185,68726724984891),(2186,418881499824300038),(2187,436899746557763649),(2188,123616428434603792144596998),(2189,2028463815869179212355103745040388),(2190,17531416866987303042596868),(2191,9445602264933595349041),(2194,436899746759024661),(2195,3431477246560800251910),(2196,441397847418920998),(2198,123313828206972439588618313),(2199,30225949715258441121996806),(2200,16617276999079299553541270503644381204),(2201,310765968152494085),(2202,3689740674640413638676),(2205,454899300049428500),(2206,508958989997170729),(2207,418863904819781652),(2209,1148550411634647238),(2210,436899746759057433),(2211,454899300049461268),(2212,1416234809803246058619917554695154723790725143),(2213,360328106927628293),(2214,92364815900697),(2215,274849892356520640150032039990),(2218,76473450434699699231654041),(2219,633901772974222062692798636192),(2220,92369177993301),(2221,9408663735841026416790),(2222,72846304040972138493558980),(2224,77380661294669605875671081),(2225,72846304000435343800713412),(2226,1015860),(2227,508966136890007593),(2228,77380587593330982452273328),(2230,824258248752439446),(2231,1139534415615606988),(2232,1825632291587963895034968969199622),(2233,9408708772936409096342),(2234,2072628),(2238,3763586205431351590988),(2239,136129065544298844013302790117086199996422),(2240,55617339886213690410459230),(2241,1044962120432017543),(2242,869295895434592406),(2244,3136189700106184990726),(2245,26391030702085),(2246,3468379745757845192725),(2247,118478493701241618152095750),(2248,123705863905296),(2249,62129655373895),(2250,30226798351064124178899015),(2251,10773389486384832880644),(2252,68725181661252),(2253,292763115857453076),(2254,1783487578738401321),(2255,1783494178157273166),(2257,15053115172981817532478),(2259,490917101146767368),(2261,2576009637333004807194080471728132),(2262,2072676),(2263,572019281391763503),(2266,1992356458997481521156),(2268,247613700556333164107648778244),(2270,563000536124137532),(2272,37783470176378294438010951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2700383,get4 s2700383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2700383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2632890c73d1211 0x3f8429c854d096a 0x6b47aa81232242 0x165420d84ad0c46) (w 0x3ac308855d0a8e 0x14e4192854d1326 0x285a2cacbfd18aa 0x2543438d2f03da)) (q (w 0x29c440888bf1196 0x165439e88cd118e 0x17a429c8c5517fa 0x916122899301d6) (w 0x23322cac72b0625 0x2c412288b91de2 0x264c29c854d0036 0x445c8834245864a))) (q (q (w 0x14e42a680b10e1e 0x91a387c3251326 0x445c192870f1586 0x91419285390a9a) (w 0xd1c1a29158848f 0x3f2441490de8e1f 0x263600d85eb0bde 0x263420d873d12bd)) (q (w 0x26364b585390a9a 0x23f450c8cfb21e1 0x91c4b58911131a 0x17ac29c854d1326) (w 0x3d92123c3250bde 0x15743878245848a 0x157412248fd848e 0x263647e8c32848b)))) (q (q (q (w 0x42bc4c6834d0489 0x153400d824711fa 0xc9405885391326 0x22ec70d889a848b) (w 0x14e41228f4b09b2 0x169451f8324848f 0x40743fc4247848e 0x438c16d83ad07c6)) (q (w 0x1ccc343830712ce 0x3aec31d80790926 0x44bc4988f8b0f6a 0x42ac23887a10f5a) (w 0x4b4206815d00ae 0x1fd247ece1b0876 0x1a64384498d982a 0x144c183898d05a6))) (q (q (w 0x3a9c41d873314ea 0x258c4b390ef0c76 0x24c249897b0d0e 0x18fc5388bb71d76) (w 0x386c21d812d081a 0x3c447e81bb112e 0x15344c9801b12aa 0x233247ec5390162)) (q (w 0x2b8c486497b848e 0x448431f88111512 0x3ac05888d3120e 0x263629c854d1326) (w 0x3d5c570808f1111 0x6b403a8f5502ee 0x1ed486e81b518aa 0x4c41c787a10f5a))))) (q (q (q (q (w 0x13642b5812301aa 0x3ac058855d0a8e 0x264c29c854d0036 0xe3c88047b58296) (w 0xc944c687b51e96 0x1ed64bd88cd048a 0x153425a838f0ec1 0x106c7f0897b8a72)) (q (w 0xc943da85390a9a 0x91c1a98c548f6b 0x91e192897b0f6a 0x166c2d288fd1fc1) (w 0x136412283251e96 0x23941a988b31c36 0x91c48787b50162 0x106c7f047b58a72))) (q (q (w 0x14e42a682470f6a 0x197433c890a848f 0x242426c84df0ca2 0xc4c0e986471e96) (w 0x1d74880872b0e4e 0x23a487f83890d26 0x103412280b111a6 0x14e419282470a9a)) (q (w 0xc4c3238fbc8f6b 0xc0487883891d96 0x15342a780f70ebe 0x2c43da88b90a72) (w 0xc944bd8325048e 0x23f632c82168f6b 0x25ee1bc83850ff1 0x1ed44c6c10911f5)))) (q (q (q (w 0x91e29c82470a9e 0xbbc18e828f1c1d 0x1a1c3c68d2f03da 0x29c440888a51162) (w 0x1cf445588b5115a 0x108c27088c88f6b 0x53c508881b08fe 0x13542b581231c06)) (q (w 0x6c1228f4b09b2 0x1c3c4c985390a9a 0x1c0c4ad44e1848e 0x34bc7e7878d0d8e) (w 0x1d841bb831d03da 0x12b425a895f129e 0x1cf43da84e10836 0x3ac12285e922b2))) (q (q (w 0x1c3c29c854d1326 0x30644a844e1848e 0x24a44a9809513e6 0x1ed629c8a710e1e) (w 0x125433f8c1912c1 0x10342c8809515c6 0x24b250bc5390a9a 0x24bc3c68c19190e)) (q (w 0x13642b287b5142e 0x315412285e90876 0x204429c8a7109c2 0x91c4c980eb0e1e) (w 0x24b457189608f6b 0x45b40ff8b9512a2 0x1ed42b581231422 0x29c42708c55048a)))))) (q (q (q (q (q (w 0x91c38788110a72 0x25a23dac99301d6 0x1ed44ab893315c6 0x91429c8a711022) (w 0x91c387899301d6 0x1cf446384e118aa 0x13842d28a3e89c3 0x40c47944e1864a)) (q (w 0x138461947b59156 0x28662ca875c942f 0x43c41c48ac38c8e 0x28aa60ac8d117fb) (w 0x23d457188f9071e 0x2ff431f853911e6 0x22e2515cc15069a 0x20640e14ae389c2))) (q (q (w 0x7a42b587e1006a 0x3b2c18984d909aa 0x4404003872b1e96 0x43c41c484b50eba) (w 0x285c0a58a2b15c6 0x3ac2a6801b09c2 0xc9405885391326 0x2334123831f048a)) (q (w 0x7fc5ca8962800f 0x164404a8bbe8387 0x91e222856a848b 0x1a192c5911aed) (w 0x267c2a740078e72 0x91a003c539000e 0x1a1c70742478262 0x267e2e3800689c3)))) (q (q (q (w 0x1c50bc5d31929 0xbe4343825a9457 0x267e4cf88c495c7 0x5f25fec7dd233d) (w 0x22e260ac0950b22 0x16445df4a2b9456 0x27ae09e89ea977f 0x7a260cc30d1d69)) (q (w 0x1f0c45e4c338fb2 0x21e267dc8bb119a 0x21cc0518d77858a 0x1f440c181a504f6) (w 0xc6400e8a750f76 0x33ec1c381b112fa 0x13642b5812b024e 0x14e444d85511e96))) (q (q (w 0x267c308859d0bd2 0x17442e98a2b0212 0x21ec48e47bb800e 0x271c74a891299f7) (w 0x3a9e3c88c8c9d2b 0x3dc42d98139030d 0x146429086f30952 0x271c489862f0a5a)) (q (w 0x2c52778c1c90c22 0xf1c39a8ef108da 0x1e243be87810792 0x14e449088d511fe) (w 0x4242da85e90162 0x72400385d31456 0x3212778c7bb133e 0x1e0432e83a71796))))) (q (q (q (q (w 0x46443c484d909be 0x18442f488cd1e96 0x3bc4719872f035a 0x28ac3dd899f0b3a) (w 0x321600385d10ba6 0x3bc647f8fa5121d 0x239446987c311a9 0x3a9e75389209eab)) (q (w 0x16447abc7351629 0x3a9c3c487c30c66 0x14e44d88f551de2 0x267c2da85e90162) (w 0x174c51581090f76 0x2812753cc85000e 0x243c3c486330b22 0x48c50888c8940b))) (q (q (w 0x136426f856b0cba 0x3154502834d1e96 0x3a9c5d38e330e5e 0x1eec2e985d1190a) (w 0x16742da85e90a72 0x267c3088a2b000e 0x23f647e87328f77 0x1f64399864503d1)) (q (w 0x3843d887a110a2 0x741bf81950722 0x174c4de83150aa2 0x1eec3af83010212) (w 0x167405885391456 0x18ec7574007800e 0x1e00388ce81c3 0x15428c82b70169)))) (q (q (q (w 0x2bd445e40558922 0xf48498db2816b 0x15342b3861f0036 0x14e44b9899301aa) (w 0x24720cac0070b8e 0x26bc33f841f1e92 0x226a3ddc9130a72 0x1c0ca8851a11e)) (q (w 0x267e3f380e0832b 0x13bc502c4f10ef9 0x6b477c4a2b88d6 0x151c4c980eb0c3e) (w 0x25cc09186110aba 0x1cca753c355190b 0xd8e3d8864506c6 0x65462a85c71d4d))) (q (q (w 0xd8a0cac8bd000e 0x154418b83151e42 0x159c01e903886c7 0x1c6da81949d4f) (w 0x36d607e88a0832b 0x22ec45c81230169 0x1c428800712e6 0x3abe0e48df4816b)) (q (w 0x264c0758df51df1 0x22f44d2855d0a8e 0x25526fac9730246 0x22f439c8eaf0ba6) (w 0x3154058899d1bea 0x37d60038195016a 0x1d742b391c111d9 0x14e44c980eb15c2))))))) (q (q (q (q (q (q (w 0x23ec76783770ba6 0x23ac4798fd30f22 0x267462a8df513fe 0x65400380b1016a) (w 0xf407e91b4816b 0x15344ffc01b0ace 0x1c4b989930a72 0x16aa50bc8b9142e)) (q (w 0x214450b45ab8e8a 0x52c8c44a17800e 0xca26fac5390a9e 0x37d41d690e7052e) (w 0x45c46f986a30fea 0x1d7425a872b0e8a 0x41c1c78a750ec2 0x153c2a68ca101aa))) (q (q (w 0x25cc29c8567007a 0x29c44634df38ba6 0x1a1c3914df5917e 0x2f344874eaf8a5a) (w 0x285c6f98c949d9f 0x30a05ac007016a 0x16fc29c843d06d6 0x2d605a88b88187)) (q (w 0x231250bc01d2371 0x30f419e4df3832a 0x22f27a4c123117a 0x2d27aac8bb0692) (w 0x3d544db4f7195e2 0x21448ac800712e6 0x40c81c49b7800e 0x14e47aac567007a)))) (q (q (q (w 0x3e9605a800712e6 0x1edc3fc8d7700f1 0x44bc3d287ad228e 0xc0c18c815f003a) (w 0x38cc1c380c30362 0x2edc43d89629aef 0x226c0938d769fa7 0x3e942a785510966)) (q (w 0x14e42b3803d0162 0x1c05a89b712e6 0x2d24dbc00710a2 0xbac2044d778212) (w 0x204a7d2c7910786 0x235446988e50392 0x1bcc3be48139362 0x124433f85190c52))) (q (q (w 0x99c5df87a9092a 0x1ea62c880951726 0x2b5c4f9867f05fd 0x30547a287a91456) (w 0x14e42ae8547012a 0x23fc0e380b11362 0x21ac6f88f570392 0x204c29c81c91242)) (q (w 0x11b47ab42ff8162 0x2e4c7d289211d2a 0xbfc77889730246 0x2c429c89b11026) (w 0x9e41b18c5285ff 0xc542a78551003a 0x1d7c4b9812f137a 0x35dc7b882ff0602))))) (q (q (q (q (w 0x65400380b10a72 0x26dc6f980b5061a 0xbfe29484a8832b 0x52c1b1c3871d89) (w 0x15442a787a9807a 0x3a5c49848138a72 0x243a435c14b1f2e 0x204c2b349f39fa6)) (q (w 0x35dc4db800712e6 0x233c05a81950a72 0x41f45c88ba0800f 0xeb416383e0816b) (w 0x204e14e8216832b 0x226a4dbcf51185a 0x28ae45c8c951dba 0xcb43b583b511f9))) (q (q (w 0x195442048fd8656 0x444c1b287530e66 0xd963a1876f17f6 0xdac39986551fcd) (w 0x159c8a7876e8ea7 0xc8c3a948418a72 0x20a41b28841025e 0x159c3b7803d09b6)) (q (w 0x25cc2e785bd0aa2 0x14e43a189711326 0x174c6fa4323800e 0x14e471d88c515c2) (w 0xddc58c4753934a 0x1c2f887531083 0x1ec48964753992a 0x3ac3a94ae1a22a)))) (q (q (q (w 0x2c668ca87328ea7 0x315464a875315dd 0x1d4e0588a2b133a 0x2b8608380f515c1) (w 0x1d4e45c87531179 0x26945dfc5c71909 0x28ac058899d18aa 0x92c2004c858ea6)) (q (w 0x48c0bb8841063a 0x1c4b88973074e 0x2c44ce8753190a 0x210664a8c551456) (w 0x27ca5dfcbbf1189 0x24c41b58443025e 0x16fc03e8e5b0b22 0x10ec0918547001e))) (q (q (w 0x25cc4c985510ace 0x2efe5df87390a72 0x87610e807d04a5 0x4340888323177d) (w 0x3154642884101d6 0x1d4c0588a2b133a 0x7f2191c8b9117a 0x1d4e129825b0d06)) (q (w 0x1532420c5911d11 0x209420e84510186 0x1f9c3f688070f4a 0x196c150803f042e) (w 0x14e42b58f89065e 0x1544009847c8187 0x105c7e8499d882e 0x1544283914a9457)))))) (q (q (q (q (q (w 0x21b420e84510db2 0x1fbc40387a5104a 0xa8410b87e70fda 0x404c3a484db0cb6) (w 0xebc4e8812f0eea 0x14e42b3803d0162 0x43e220ec00712e6 0x2c429c854b083e)) (q (w 0x3c408087b093a3 0x27464e89130977f 0x190439980d70fed 0x152c5d88ca114a6) (w 0x35e41487430036 0x1282320c4152269 0x15444c984b313a2 0x14e400385f70bea))) (q (q (w 0x274613883e28fef 0x3a042a886410fed 0x190619185391136 0x128487c81b12265) (w 0x264c2a88a2b0966 0x226c093812b01fa 0xc8c05885390c82 0x190600385f70bea)) (q (w 0x17dc2fa80b10185 0x30e00383af185a 0x1a9c3fbc6d10ee1 0x1fcc5298415216a) (w 0x14e42a580d71efe 0x1d0c85c882910be 0x17dc2fa85392332 0x325457780070646)))) (q (q (q (w 0x154420a8eee81af 0x28541c586aa8fe7 0x232421d83df1716 0xe9c508805505b6) (w 0x6b40e391911196 0xc944f58221027a 0x272c00780951d12 0x1561a988c5117e)) (q (w 0x14e45158ae10aa1 0xc8c00383af185a 0x30544a749eb8262 0x106c570c73d1256) (w 0x1ec425091150a9a 0x48c1a98539020e 0x107c5704aef8262 0x154425984a10f62))) (q (q (w 0x17c429c8aef1326 0xebc6168c5506a6 0x30c4f581310246 0x17dc32080d70646) (w 0x4642577c0070bea 0x5fc46581ad1796 0x22fc4e58325012a 0x3ac2a8840d118a)) (q (w 0x30c09189eb15de 0x19041a980d7075e 0x14e42f885f50bee 0x30e62a80070646) (w 0x35e061814b2319 0x14e43a185bd1631 0x14e406b87f2864b 0x1fce1a98ae08c83))))) (q (q (q (q (w 0x107c64a85bd1935 0x14e42b381230fe6 0x40741ef47f38966 0x1dd436b8b231f3e) (w 0x84c58b43df8c76 0xf7a109c3b10ed2 0x18ec39982131416 0x12cc099917f01ba)) (q (w 0x1f243f48fe70b6e 0x6b4310910309a6 0x1fcc30885b71df2 0x35c4c985510966) (w 0x3334058855d0a8e 0x14e42b3803d0246 0x1c19180c312e6 0x190462a83530296))) (q (q (w 0x2324224880481af 0xd4c508805510b6 0x1c2e985bf1176 0x25cc29c85670246) (w 0x154471184b3081a 0x3ac08681111326 0x30c62a864101ae 0x15600383230a72)) (q (w 0x2284457870f1421 0x1544893854c81af 0x3f142b38973007a 0x3c0a099c0070a72) (w 0xdac701911d107a 0x4cc0938417082a 0x333462a844301ae 0x14e42b3803d0246)))) (q (q (q (w 0x1c19180c312e6 0x3a042a840d780aa 0x27fa099c0550a72 0x30c09989730a72) (w 0x5c87e889a8427 0xe2c6cf90fc87bf 0x1e9485d8db30f6e 0x16de29c8567007a)) (q (w 0x12cc2db805507bd 0x25cc06b82131326 0x2c400383230186 0x49c44d40d78266) (w 0x30c02a897301ae 0x22e419180c3083a 0x15429c8ba680ab 0x35e13e83128187))) (q (q (w 0x42d43b886fd07b5 0x1d0c1c4875b15be 0x1dc47e583da8267 0x11fc38285168427) (w 0xf6c01a81b50eda 0x9c413d856b034a 0x28ac1b5818304fa 0xc64182830303d2)) (q (w 0x2c429c83871c66 0x20d42a585f100aa 0x1f8c40487d3100e 0x17dc2fa84b30942) (w 0x69620a8417000e 0x9ee3cc87931241 0x2d7c21d887b1191 0x1e5c05a81230ad6)))))))) (q (q (q (q (q (q (q (w 0x69446388bd134a 0x17c41a68539082a 0x69600385d3119a 0x3e34191cc0707b5) (w 0x745d89147216a 0x38cc18c872b0606 0x272c72a88bd070e 0x20a42e988cd034a)) (q (w 0x1542da854b0966 0x17dc2fa85f10bd2 0x26520d2c0c3000e 0x69480743df872a) (w 0x1c2f888c500aa 0xdac1828324834b 0x69445d4325882a 0x9f400e8c70834b))) (q (q (w 0xdae1c4875b0632 0x226a20ec6d10e09 0x44fc56445179bfe 0x44d47018017003a) (w 0x152c02a80b12222 0x17dc2fa84b30942 0x30e061889b000e 0x14e428b45b7834a)) (q (w 0x22dc02a81a50b6e 0x29d48cf41a58162 0x15442a680f70216 0xd941b583b68a2f) (w 0x201c41487dd1016 0x42e42a585bd233e 0x136c28b82a50e86 0x14e42b3803d1376)))) (q (q (q (w 0x3dc0858a3c86cb 0x26542a78ec317f6 0x26ec01e82a506ca 0x1d0c4b889730ace) (w 0x15400380b10a72 0x72405a4365834a 0x21ac05a8e9486d7 0x15422dbc611069a)) (q (w 0x15429c89731eaa 0x1ea42b34641834a 0x1e5c1b5470f8a72 0x11b422189f3117a) (w 0xdae21d8123069a 0x21ac2db87971d29 0x26ba2dbc34d0c22 0x125448f891d15da))) (q (q (w 0x271c04a82451422 0xdac2db81c91226 0x48c2b3843b0e1e 0x1c058853912e6) (w 0x10341b281a500aa 0x9161a686110c82 0x12cc2df911b06c5 0x159c20a8417007a)) (q (w 0x1540d289730a72 0x741e9831886d7 0x49c89791b902be 0x12cc2a585392292) (w 0x38cc1b18987007a 0x154003836b007a 0x6944b985390ace 0x1c3e67d8b148b6f))))) (q (q (q (q (w 0x16fc05a8e051971 0x27cc38783490f2e 0x11b420b8fc50886 0x48c30884b30a96) (w 0x1c3e29c85670876 0x107c79791931f15 0x49c48e887b1236 0x10ec02a80071146)) (q (w 0x25cc29c8567007a 0x57c0d788868f53 0x1eec87d80570126 0x151c451891f1226) (w 0x159c21d840d0aba 0x15c87d47bb8a72 0x232c0d6868702be 0x23343cb80b5117e))) (q (q (w 0x151c3dd83491136 0x10ec091840d0aba 0x2d629c8567007a 0x2c04250829d18bd) (w 0x1ea450584492182 0x1904259854b000e 0x1ea60d285390ace 0x1eee3f8880b076d)) (q (w 0x1dd461482770e96 0x136c8c987070ede 0xd248c08fe709a6 0x1c3c2df80b50f52) (w 0x48c2b3803d0b6e 0x1c058853912e6 0x12cc2a58365034a 0xc5a05ac2450c82)))) (q (q (q (w 0x171c462424583d2 0x1dd205ac8bb016a 0x134c26d87071c92 0x694753897286cb) (w 0x2d429c854f1bfe 0x146c37b40b580aa 0x190681c85508b6f 0xf48a6805506d6)) (q (w 0x2d44b985390ace 0x16f4192436b834a 0x3f143a190b90a2e 0x2e8417e43258a72) (w 0x1e5c6e18b9105fb 0x72419288e517aa 0x1c1b588d51362 0x48c469915900aa))) (q (q (w 0x25cc29c8567007a 0x16d40d280b1016a 0x1541b18640864b 0x14e42b3803d229a) (w 0xd8e05a81a512e6 0x238c8c083651fcd 0x16fc472879722aa 0x3ac2a884b31746)) (q (w 0x23544d881c902f6 0xc9446b859106c6 0x456402a80070b6a 0x159c01e812311a6) (w 0x2c405a89730a72 0x40e42a74325834a 0xf48a68055064a 0x2d44b985390ace)))))) (q (q (q (q (q (w 0x9e40f441a5834a 0x23721b1c315064b 0x15429c81a514b6 0x3f1a05ac0b1016a) (w 0x3aac399883d1f86 0xa743b583b30fe2 0xcb419587e70fde 0x14e42b2844311fa)) (q (w 0x11da0d2c5f70602 0x28ac2508365895e 0x15ac4ce812f0f62 0x14e43af80b1034a) (w 0x17dc2fa8055016a 0x196422841a5800e 0x1fb43b588250e66 0x159447e832d0656))) (q (q (w 0x7451d436b8bee 0x4242a883170966 0x6941b5856b025e 0xc0405885f50bee) (w 0x15400385390ebe 0xed48d140b1816a 0x9e43d88a750fea 0x3b1418b8bfb003a)) (q (w 0x4bc5d3854b0966 0x52c0588a5112e6 0x1c29c875f0602 0x2142003c0b500aa) (w 0x296405a80070186 0x101a003c0550a72 0x2c8433640559a02 0x194436180308163)))) (q (q (q (w 0x14842158490816b 0x69676883988187 0x46a1b5c5e91719 0x46e0718009027a) (w 0x2b8a228c46b0925 0x1b8c33645178126 0x1b0e0e08a968c83 0x1e3c17b83670f05)) (q (w 0x1c3e258847686cf 0x2b1a3afc6c91659 0x29d47e4476b9546 0x1f4e603841c8f53) (w 0x1b343f9c20f0cbd 0x214634d8ff6906b 0x1c12435cf791f29 0x3c9246ac70909ae))) (q (q (w 0x10a432848e38dd2 0x16b42f148fd8d5e 0xc8e1d883228bc7 0x56a4b9c2c70839) (w 0x1b1c337499380be 0x26be3748464933b 0x3a4d8c01d17e5 0xaa411749c79636)) (q (w 0x173c2de89e28553 0x27ae32285509397 0x30724f9c37717f1 0x294619689ff853a) (w 0x18e252cc3491d1d 0x148c3924a978a4e 0x2b8674e8e0e9547 0x2b8e0bf8fef1799))))) (q (q (q (q (w 0x28f2576c44b1e8d 0x10ec4ce4aef8422 0x2c563938772933b 0x1eda58cd02d03d1) (w 0xea42fd4b2d8fb6 0x2e4629384a88bf7 0x285c18c4ba38a3a 0x5418c4a1797e6)) (q (w 0x1ad45838402974f 0x2bea5e5c34905ee 0x46aa5e6c12b0896 0x14345b54bf983b6) (w 0x30560388a8e96d7 0x31563bf84f50f01 0x37f262fc1bd1cc1 0x21d253bc33b14ee))) (q (q (w 0x3bdc42b4c7195b2 0x10e42494c858632 0x325637087228873 0x1b7c78d8c6f0e39) (w 0x275412d4c6f9b92 0x33ee3758dd49937 0x35de58381390679 0x2b6a6cfc2af0de5)) (q (w 0xabc6914adb8602 0x2c60588670855f 0x2e841d0897719f5 0x348e296916899f7) (w 0x22ea6d9c3052371 0xc944bf4df1825a 0x146c64a43259526 0x37ce3708e28992b)))) (q (q (q (w 0x2c8a4cec1ff1339 0x37d63b9876f0756 0x1dfa6ffc1b907c5 0x1eb44bd4e238de6) (w 0x38ce41490b49c53 0x57271dc5011841 0xc0c4f14e4980ba 0x388e62a8e229cb7)) (q (w 0x2a3a1d1c36f0745 0xb1c4bd4e8980c2 0x3a56365903c9d1f 0x90274bc1d50625) (w 0x7543fc4e9d80c2 0x3b162c28f849d4f 0x374a768c6090af9 0x1a0447e4eef8b06))) (q (q (w 0x33462598cd091fb 0x343a778c34d1e85 0x1e3478c4d0f8f12 0x3c0e3c98f149df3) (w 0x348a78ac5832015 0x19ec6f94d238f26 0x31e613b8c789be7 0x33e20d2c34f0349)) (q (w 0xd241cd4cf9869e 0x31be3c78c6e8737 0x21221b3c34f06cd 0x1e545e548498686) (w 0x348e6918e3c9797 0x3d2271ec20f1e65 0x144db4f19863e 0x3cbe5f18f4e936f))))))) (q (q (q (q (q (q (w 0x35da799c039225d 0x7141734d778696 0x3d0e1ca8fcc85cf 0x2e7a78cc7651e31) (w 0x1ac51d4b9f835a 0x6742a94a3b8a0e 0x3d261d78fd89e8f 0x6ec7a7c06f02bd)) (q (w 0x3d5e13f87049eab 0x28ee23b8a3b08f9 0xc5a36eca850db9 0x155c2484f7183b6) (w 0x3f445245578302 0x23a608488e89eff 0x2a627c2c6bf0951 0x26743ba4f8b87a6))) (q (q (w 0x3e5e2f88a472026 0x19c27cfc34d1725 0x32127d2ca470876 0xc1418b4c8583ba) (w 0xc640f288729f87 0xdc10c4fc5a28e 0x31561e18c548433 0x2302015c02b0ab5)) (q (w 0x3f2e39b8fc7800e 0x23027e8c1230679 0x27a41ee4fd38e6e 0x3fde42b895e9fc3) (w 0x255a690c2bf1a41 0x246a3c3c7930f0e 0x3a3c1f0500b8e76 0x403e85a8e8f87ba)))) (q (q (q (w 0x404e43a83a70fed 0x224281cc1db2211 0x9c4384503d8e76 0x1b443f507d84fa) (w 0x7f2847c15f116e 0x3ee612a8fb90516 0x1c92155c2ab04d9 0xf72849c2f71796)) (q (w 0xe1c0d88ed72056 0x42be16990b4a057 0x19ba85ccc790c95 0x1dbc1d386c7156e) (w 0x17c47d2872912f2 0x3e960df9046956f 0x1fe27e2c97b1f89 0xf8a823c37b0716))) (q (q (w 0x12f2857c3dd215e 0x12f634b84110a0e 0x30162fa853f1809 0x42ee1bf83910ff1) (w 0x437618c81e310e5 0x794790841913d9 0x22fc037887e93db 0x5c32650df82be)) (q (w 0x42bc12f897aa1c7 0xb147d3500fa01e 0x43e61818314a15f 0x26fc21d86c70ce5) (w 0xd7c85650fb8ada 0x2e2414e90ab04f2 0x26f47ec832d1e72 0x26fa855c12d0602))))) (q (q (q (q (w 0x274418c499d933a 0x25e47cb49d1870a 0x6fc1ee4f978be2 0x43fe2588704a1fb) (w 0x1092881c7a5231d 0x12b423e5107902a 0x39260958e48a213 0x3b226c1c12b1b05)) (q (w 0x90a888c1dd03aa 0xeac68f503fa07e 0x4442889c3e307ba 0x14fc2b451118602) (w 0x426288bc5f5222b 0x141c38487070d3e 0x401a34fc82d233a 0x30e466050078a82))) (q (q (w 0x2922660cf910c42 0x316a84cc3b50402 0x7247454c5b8262 0x218c5758318a237) (w 0x1fec68a4aeb83ba 0x3cc08287ac9a2b 0x3bfc254511da176 0x448e1808bd0a243)) (q (w 0x102420582b11741 0x44ae0828f20a24f 0x31fe18c830518fd 0x231a793c3011e4d) (w 0x254510512d989a 0xd542014a2186aa 0x1ab47dc512f85ee 0x19f454683550e3a)))) (q (q (q (w 0x2a3617d81ce8d5b 0x3ee6449850d1259 0x100a1cfc39f1171 0x3bea1a7c2f7069e) (w 0x23fa77dc3a112ee 0x14444485131870e 0x99c13483caa267 0x44d614b8c748797)) (q (w 0x44de03980fb02bd 0x41044a851398366 0x216289fc8dd129e 0x18046435141881a) (w 0x25b43968f34a28f 0x3b9e7738afaa293 0x22dc8a5c1dd118d 0x8242219002a29b))) (q (q (w 0x453e07d8c84a007 0x4628a8c5190c5d 0x1484317515381c6 0x1bdc39051558b16) (w 0x181e30388e2a2b3 0x1fe2471c2e91741 0x411c7d7515f8766 0x45a62e586229f5f)) (q (w 0xafc1f0516b8a0a 0x226a7d7cfaf075a 0x18ec65951718366 0x325633d8c94a2ef) (w 0x8ea8bccf6d0c41 0x1b0210cc2430432 0x6dc43e517b850e 0x7141a58408a2ff)))))) (q (q (q (q (q (w 0x2c04394896ca30f 0x463610490c0a313 0x17ea860c1ff2181 0x463e1f183dd05a6) (w 0xc628b4c50922d1 0x218a8cac19d0332 0x31fe0ee8bd118fe 0x380a08ac1151171)) (q (w 0x19c564519980ce 0x1dbc15286d8a33b 0x15a401e8fe6a33f 0x16ec30f4fe78ace) (w 0x36f424851a18bd6 0x468e6eb88be9b7b 0x46960ce81991711 0x188430f85bb1805))) (q (q (w 0x46ae3648f86a353 0x102c20482b71741 0xbd404781c5019e 0x6e445e51b186aa) (w 0x463c0ca9046a367 0x396c18a518f9052 0x46d639f88b89cb7 0x3672862c12f2189)) (q (w 0x3cdc5a488070542 0x11dc00b84249b3b 0x205c7e44f3788fe 0x150442151b79e6e) (w 0x5c03a87b70f4a 0x110c863847708fe 0x210e8b4918e8f6f 0x1ec28c7c3a71d09)))) (q (q (q (w 0x3b28ddc0ff01de 0x79487140ed81fe 0x3ec81550e39592 0xc140958c52a057) (w 0xc540ac89d10632 0x57a629c38701f6 0x3ec6298ba7974e 0xef419d4c53870e)) (q (w 0x110c5404c9b9936 0x4706701881aa37f 0x43228e1c0f9208d 0x30fc5af51c58e5e) (w 0x1eb48628d94987f 0x471e1d485fb0fea 0x12a28e4c2711715 0x3a1228dc51b0a46))) (q (q (w 0x1a469c51cb8362 0x4ac225856c9a73 0x3d062a08f408897 0x412e2218f2d2095) (w 0x15b2629c1b118a5 0x4b480a8afb0eda 0x7d60fa88b8a02b 0xdd28e6c2bd1cd9)) (q (w 0x14c23251cf877a 0x1eb28e8c66b0cda 0x305a55fc0f9157e 0xd1419d51d38362) (w 0x7046ab51d58446 0x475e20a8a4c9aaf 0x15d278bc1411e2d 0x26aa8ecc6050b0a))))) (q (q (q (q (w 0x47761e191db8f1e 0x477e2be877b0cdd 0x1d728f0c08b2195 0x15fc2ba51e38b8a) (w 0xe9c2f48774a3cb 0x56a8f3c3390af2 0x1b8433551e98246 0x47b66b6800ea3d7)) (q (w 0x29d251aca350a9d 0x80484551ef81fe 0x47c63498daaa117 0x47ce53a85c11059) (w 0x1a9a25dc4bb0145 0x1cb42b351f5896a 0x1c128fbcd9909aa 0x422c63451f98d2a))) (q (q (w 0x31a618080ef01fe 0x35c25a1c2b11685 0xdc40c351fb8f12 0x39401851fd81ce) (w 0x3c13482910516 0x392c36084830912 0x47f43b187350aea 0x230a072c57901ce)) (q (w 0x14b40724483800e 0x12942418e6b0c5e 0x392c23340e58bb6 0x22ec73988b88913) (w 0x244c52e8476a3ff 0x10ec39c88cf23fe 0x15e42ba81230282 0x395427d9023190e)))) (q (q (q (w 0x18cc0e385350e6a 0x12942ed84a70c5e 0xe1c5f94e5581ca 0x395446151ff8212) (w 0x40c0af4e55800e 0x39540e68632a403 0x480e2ed862f0a66 0x22b420a8d9b0ae9)) (q (w 0x18bc27d88a51152 0x176c39a80e5000e 0xcd43364d9b9caa 0x1c54389870d0806) (w 0x51c0c38763077a 0x15e472580e723fa 0x18bc2538e6b2046 0x1bc62b47138bb6))) (q (q (w 0x1c4c4468945124e 0x1cd429992031b36 0x1c2ed862f09f6 0x1b02072c0e51caa) (w 0x1d8c13487138e6a 0x15e407391fd030e 0x129407284831cd6 0x11fa072cfd30bb6)) (q (w 0x27ea62bc15d1aba 0xc0483c4d9b8692 0x57c18a803500d2 0xd40af4e5582b2) (w 0x1d8c39a917aa0f3 0x1cc41828a16a2f7 0x480e0dd887e942f 0xf9c5d091fd13f5))))))))) (q (q (q (q (q (q (q (q (w 0x61c073909e93f7 0x1cd44f286c104d2 0xd244fd87631796 0x3c0a28d068d83) (w 0x1cd421a81fb0062 0x61c13483730156 0x33d413640ab894a 0x22040af4435960e)) (q (w 0x222473088d69103 0x10545a048819102 0x21f445888ad113a 0x3f4c75a8881114a) (w 0xe843b187350d6a 0x6142be8467086a 0x274055800d01ce 0x6b40e5809f0d82))) (q (q (w 0x176c39c84a5094e 0x16142bf85871cd6 0x1b063cb85ff01ca 0x1ad4440c3a10ec5) (w 0x15f4233843513f7 0x2ac00680e7030a 0x12942538535013a 0x119a04ec739013e)) (q (w 0x3419886910cda 0x1bd40c384070e6a 0x99c13483a105e2 0x61421a84668157) (w 0x45ea0c2c4a7001a 0x614198c18706e2 0x129c2b880ab160e 0x389c5ea8b13094a)))) (q (q (q (w 0x161431a839b013a 0x39ac07285870afe 0x2ae2ff85db0f2e 0x15f40a183330661) (w 0x2745ea8e270156 0x15fc2c38e6b094a 0x176c31a80e50b0a 0x1b043cb839b0bfe)) (q (w 0x23bc00388f0813b 0x55609181548157 0x230a0c2c6011919 0x15d204ecfcb013a) (w 0xa5c121433188aa 0xdc60ee80731596 0xcc221ac60322a1 0x2e82198c6030b0a))) (q (q (w 0x46122b8c3e71b42 0xef40c546c18286 0x2b2e0a1833d01d2 0x15e43128f850ec5) (w 0x3b6a5a0c585132e 0x2f2c344815f0516 0x15e431587630d76 0x2d04313903b0c06)) (q (w 0xe6c0d68349013a 0xf9c1f7879701fa 0x284419e9185067e 0x189e1a487970736) (w 0x2d06201837513a9 0xa2c129805702ad 0x7bc0148292991b 0x105459f4cf5801e))))) (q (q (q (q (w 0x6b41a48c8c9a0f 0x33d43cb80fd0736 0x2d0458383ef066e 0xd2456581890736) (w 0x514091809d0f2e 0x105465e46278c4e 0x27c2b886269683 0x151c3cb839b0e72)) (q (w 0xdd2313c3491fa6 0x32361f789d507ea 0x1aec4528d071159 0x94c1498057011a) (w 0x1dc267ac1ef0052 0x88c45786c9217e 0xe9c5838cf503fe 0x341e45883490806))) (q (q (w 0x22c26d0c34913c9 0xa41498bcb19ea 0x22d2014c1ef0692 0x13c439042939a0e) (w 0x18ac31684a90aee 0x2f2c3b185e10c4a 0x27c5658189191a 0xd247e985470e72)) (q (w 0xa4c3cb839b013a 0x100c5838029066e 0x32345ea887d1626 0x3c3cb839b0312) (w 0x1ce404f8acb1b42 0xd243138fd30a8e 0x1e5c1cd8571013a 0x120c7e940298692)))) (q (q (q (w 0x1a3a014c0290527 0x47b219bc43b0d8e 0x146422a8d7b1f6a 0x29e22b8c6030b0a) (w 0x2f9447a862783ba 0x237a315c8c701fa 0x18ae31588d71bf6 0x3ad444e86271159)) (q (w 0x3f4c39c862b113e 0x227a315c5b50052 0x18b644e88ad190a 0x1ce475a8c851171) (w 0x231c3cb8fd30c56 0x154434987b28d1f 0x2b2e82883770ec6 0x234446b88df082a))) (q (q (w 0x1e5c75a862d0d1e 0xa431587391fa6 0x18b61c881e88c57 0x12a2315c7350c55) (w 0x3214441468f8662 0x1ce445b8e611122 0x1cd407e868f0bc2 0x2743cb81ad0396)) (q (w 0x3f4c149862b0052 0x16143018db88053 0x2cc446bc4a91107 0x161404e87970052) (w 0xa644d82930c56 0x18dc2778c430aad 0x14647d182d909df 0x12a44788949111a)))))) (q (q (q (q (q (w 0x235a315c59111b6 0x1c31548d78392 0x13ba315c5911662 0x24e45cb851903ba) (w 0x2f5431584a911b2 0x2cc446b80ab2236 0x1ce42ef809d0b22 0xd2c0e487970e6a)) (q (w 0x7243cb839b0052 0x164459891210052 0xa40e4809d0f2e 0x2f545b982fc813b) (w 0xd2c3cb911b0736 0x251217ec0290392 0x1c459f84150e6a 0x236c4a4888d124e))) (q (q (w 0x2f5488d809d000e 0x7243cb834b0736 0x177c7e589350052 0x2cf46e044ef85fa) (w 0x13bc2c3814121ae 0x177c1cd8bd50e72 0x7241a5809d05fa 0x15d2014c7970052)) (q (w 0x180c04ec63709ce 0x161c0e487970952 0x15d217ec5db0bc2 0x24e2277c60308be) (w 0x1c45cb8fe30e6a 0x236444588ef0a4e 0x3bfc7dd89250952 0x7242c386330bfe)))) (q (q (q (w 0xddc56d45198f2e 0x18ac5b284a88c57 0x18cc2ff87971dfe 0x14643cb81c90b0e) (w 0x2dce39a890891af 0x234c4748bcb990a 0x14643cb802911ae 0x14a417ec2fd1172)) (q (w 0x17fc77f8fbb0952 0x1e5c0e485870c66 0x147c79d48d38a8e 0x235e1bf89888a3f) (w 0x72431b86030951 0x176c2f087970b0e 0x151c28f82fc91d3 0x147e46988e911a6))) (q (q (w 0x3cec3018e4105f9 0x161c0e487970bbe 0xbfc39b851885fb 0x3eec3198eff0bfe) (w 0x7243cb851f05fa 0x2b217ec7390b0e 0x449c5ee85291d7e 0x6041d08ba12362)) (q (w 0xbd4047840b0812 0x2b61aa81c90f2e 0x58c2338b690951 0x1cdc3a986ad1e8a) (w 0x9ac13387390b0e 0xb8c20482b91686 0x72417e83550f2e 0x14d48b78fba82c7))))) (q (q (q (q (w 0xbf42c380ad02c6 0x2a2423d40ad8f2e 0x11ea0b1c9011206 0x1ce44f088ed11ea) (w 0x1cd40b18b890e6a 0x3fbc02b857b0876 0x13ec39b811f0276 0x3ac05685e11f76)) (q (w 0xddc2c387390052 0xd543cb82e30816 0x5ea056c1c905fa 0xd542c380ad1436) (w 0x3c42056c1c905fa 0xb8c5a180ad1d7e 0xd542c381c90f2e 0x17fc07240ad85fa))) (q (q (w 0x161c5d08b64823f 0x2b425481c90f2e 0x2b62c38797023e 0x2b430181c90139) (w 0x455a04ec7970b0e 0x2744418587023e 0x12a204ec7970392 0x2cc444180ad823e)) (q (w 0x31ec58584a882c7 0xbf63cb8585023e 0xbfe4418c35132d 0x2b62c287970159) (w 0xe862f986cf0ee9 0x11ee374845f0cd5 0x56228cc3951331 0x1fd228fc15d0026)))) (q (q (q (w 0x43b2294ce131942 0xd465746ad8c0a 0x1d4e6d3815902be 0x214a067c1cb019d) (w 0x3a5a469d14300a6 0x6dc6a548e98726 0xd400b8be291eb 0x5640af85530a9e)) (q (w 0xdc01c866093c3 0x4092585ccdb02ba 0x28f25a1caa91942 0x147c0ae8307006e) (w 0x30bc6c3832b065e 0x241400389028a3f 0x2da6003891696cb 0x2f563fd88610d55))) (q (q (w 0x21425eec5091811 0x1734627875d0e8a 0x302674a870297cb 0x30d629f85f512d9) (w 0x3eb4383850f111d 0x1942176c2bd05da 0xc540e9872b23e2 0x24da621c3890632)) (q (w 0x25ba646c0070e6e 0x44a43f8496f8c16 0x113c5f18caf903e 0x32b413b823a99b7) (w 0xc1c3f84cf583b2 0x1b6c6538865065a 0x322266dc00719b6 0xcbc194803901ba))))))) (q (q (q (q (q (q (w 0x82471e90c91fda 0x341e1c483da9913 0xd926c3c5870c6d 0x1c0479b43658966) (w 0x268c2fc4da18d2a 0x36e63028f249347 0x47e26e0c3af1f11 0x16d43b04e2785ae)) (q (w 0x377c2bd4e418ab6 0x377e2c181411dde 0x390620686471c81 0x39866cc843f08ed) (w 0x306a74bc1b91b6d 0x3afe18080f70216 0xb7a76dc4d913c5 0x3bf41ab4eff9002))) (q (q (w 0x14f409a4efd82f6 0x3e2607b90d49f0b 0x3eee10884470cc5 0x2cba812c53d0a9d) (w 0x2a9c2a74b2f8bba 0x197c26c8cc8a077 0x1e443028d869993 0x56482c815e9b0f)) (q (w 0x427e1ca8bd8a0b3 0x3432639cc7305b9 0x40c42650d58766 0x103c34d8974909b) (w 0x197c6c7865ca1db 0x35962dc8d649b1f 0x1d5639587550629 0x2d5288dc5c51541)))) (q (q (q (w 0x51c2bc4b558c0a 0x448607e903a828f 0x449e2ff85d90c65 0x1e0a894c5d32075) (w 0x119c0a384f10786 0x56a0a3c7910c0a 0x280c3245151806e 0x154c39691578b6a)) (q (w 0x43b28bdd05706ee 0x13fc4d150ed8b9e 0x4043d651b18a0e 0x1d0c56351f181e2) (w 0x48164108d8ea3fb 0x15f2903c0731fe5 0x1ca4563460d8c1a 0x482e34a8856a413))) (q (q (w 0x2b7c1c981e30b29 0xe5407d8ad0a41b 0x48463648f34a41f 0xe0c1cb87d313c5) (w 0x159a909c5d50b82 0x186a90ac53f2122 0x392a90bc50b0bd6 0x17fc72552198c06)) (q (w 0x26a60e489a8a437 0x15aa90ec78d190d 0x1e24072521f8e52 0x438436789baa443) (w 0x21441cb875aa447 0x14cc7ff52258ff6 0x13c5a94fff8f32 0x2cda913c34315ea))))) (q (q (q (q (w 0x1d0c5298fc12426 0x174c5f652138d2a 0x48ae07787a4a453 0x362631d90c91b11) (w 0x1532916cacf17a1 0x17c82549ad935a 0x1724311504b80d2 0x47aa918c505245f)) (q (w 0xb5c7d651eb88be 0xae017802aa467 0x341a91ac2d70475 0x1cac59b4d0785ae) (w 0x48e61808e78a46f 0x48ee27884f50aed 0x48f602f803b02b9 0x315a8f7c0ef23dd))) (q (q (w 0x36bc015523f80e6 0x490e0d9815ea483 0x12a254bc5dd152d 0x2cce5998a97224e) (w 0x491613f827707c5 0x264255dc05f1575 0xe5418c5247874e 0xe04845524981f6)) (q (w 0x23a407780ff2497 0xc0419689bd1482 0xe5c34e8760a49b 0x187c26a8514a49f) (w 0x294419552518c46 0x20b48f98d1a94a3 0x49562568424a4a7 0x3b82733c38f1ccd)))) (q (q (q (w 0x17fc2bc4ee18696 0x496622c915ca4af 0x496e13982710631 0x32ea92ec38f1b6d) (w 0x3294311525f8f1a 0x35343fc52618b8a 0x2a8e35b8aa2a4c7 0x1792932c13b0af5)) (q (w 0x2da933c4a3094e 0xdbc1e642bb8576 0xae615c826c879b 0xf8208cc0090231) (w 0x2682934c7750c2a 0xa3c15c526b8876 0xae61b787250e46 0x2cca936cb4f0c69))) (q (q (w 0xba437b4b338afe 0xbd4042526f8e36 0x1dfc6cf8402810b 0x49c6183908a9b3f) (w 0x1c22937d26f0e49 0x322466d5273859e 0x49d67b6861e9913 0xd026e8c5231ba1)) (q (w 0x12246d15277877a 0xaee27b82ba8913 0x13de034805f14e9 0x49e62c3858d0155) (w 0x15d221bc73b086d 0x16246e9527b8b06 0x450c4698464a4fb 0x227e76e889ea4ff)))))) (q (q (q (q (q (w 0x321a76ecec50951 0x139c4c052818f1e 0x4a161d78770a507 0x365221bc4370ab5) (w 0x10ec32e4d95994e 0x19c2943c72d0aea 0x1bd422c8677056a 0x18148fd46f18de2)) (q (w 0xdb6183836ca3f7 0x320a749c4a31d25 0x1542641c6e50c16 0x4a260f584170032) (w 0x1dca8f5c67523d5 0x136c23b519fa33e 0x4a2e2f984fd0ede 0x11dc240803908a5))) (q (q (w 0x4a3e27e861aa51b 0x118c2bd52918be6 0x36de0df8db6a527 0x42f294ac143067d) (w 0x9285ec2fb0f32 0x407481740258226 0x193e13c864ea52f 0x2a5a94cc1ff1729)) (q (w 0x3408c4a978f32 0x36dc13983e08233 0x4a6e0df83af0a3e 0x3302728c1bd1ca1) (w 0x1e3c66a4cc19a9e 0xade15b80b699ab 0x362494eca750a51 0x10bc6498cfea53f)))) (q (q (q (w 0x32a45858a3ca543 0x1ecc82b52a38c76 0x48aa952c4150d2a 0x134c8fb522b81fe) (w 0xdbc14282aaa3ef 0x15ec2458dcc8557 0x150451d436f9c86 0x1cac4744a3b8a7e)) (q (w 0x544de4dcd94d6 0x22a2953cac901fe 0x2a12954c8f101f6 0x25c48cf8bfb054a) (w 0x2a163a185f51f0e 0x30c2955c0170841 0x30c62b685670e5a 0x460a956cfc71185))) (q (q (w 0x6c41f0518388c6 0x4ac694a800ea55f 0x2dd6007813d16e9 0x22a2890c5d32241) (w 0x236a959c8a7000e 0x165a95ac8d9000e 0x4f40a292b78e76 0x4ae611486710cee)) (q (w 0x4aee1c383951241 0xd0295ecf6d1189 0x3dd42cc52bf8786 0x341c48b52c18b2e) (w 0x4b0e4a488db1296 0x3b1c93c8f431295 0x21848fa52c5800e 0x24c49198954a58f))))) (q (q (q (q (w 0x23ca964c96711ca 0x23e447688d12466 0x2482468d2c91e86 0x4b1446888eb1e86) (w 0x4afc96086730d8e 0x8a443d86710cee 0x1cec460873d001e 0x19ce00787352572)) (q (w 0x21ee231845d256d 0x24d44788add1295 0x249456e893091a3 0x259c578894891d7) (w 0x21ec33948f1927a 0x6e4462487b801e 0x23e67e392c291e7 0xd2c1a083a724f2))) (q (q (w 0x1cd4114873d1636 0x118c39d859300a2 0x3c339845d10f6 0x3e7c0f88ef08b27) (w 0x21ec2c98add8cf2 0x164e007867300a2 0x14447c83a70681 0x118c11480ab001e)) (q (w 0x1cec0288add0e7a 0x1448b98735001e 0x2c6a055c00f0452 0x2ac007873d06b6) (w 0x19ce08188c086b7 0x14411492bf06b5 0x227c477435b801e 0xbb4478487b91f6)))) (q (q (q (w 0x21ee468887b11d6 0x227e49e8eb51769 0x2eb47bf8a1711d9 0x227c17689251226) (w 0x1314317887b0e62 0x7c412b8651097e 0x27f43bd87770d7a 0x1b1c39d87350682)) (q (w 0xd6c33c8fa114b2 0x117402480510156 0xcc39e863f08c6 0x164c00784a90452) (w 0x137c2ce8a388157 0x1dcc3b8829b0dfa 0x1d0c6d584b907b6 0x33a2176c389132a))) (q (q (w 0x163c8f0435b8712 0x109c2918498898b 0xa6425889e28b27 0x32841f183dd0ec2) (w 0xdc56246bd9c26 0x3ec77947778072 0x1afe35f888090f7 0x1d6c10984b9146d)) (q (w 0x1d742ce8743132a 0x27344b884df0e86 0x91e39882468427 0x220648c921d123d) (w 0x227e5ca8e8d1341 0x3e4a468c14d07b9 0x3e4430f86210b72 0xcac409832c91db)))))))) (q (q (q (q (q (q (q (w 0x47c429e905691df 0x1a43ec87e10f42 0x2d2c3c248f180be 0x141c4d148f98e4e) (w 0x104c3874a17a1c2 0x1fe41b287ad14a6 0x1f7a209c6d71646 0x104c2b083070cae)) (q (w 0x25c46168c3f0bea 0x104a2b0d0c70886 0x1db4803896d0a7e 0x110c86385610766) (w 0x1a9c20c84768827 0x106641484e509ae 0xd9452984b11dc5 0x135c77a8a748ac3))) (q (q (w 0x14fc2a089e30832 0x21844dd856d0ace 0x1fe43fd87f51f1a 0x25c415289ba8833) (w 0x1c3e3c58c548caf 0x4882140c2810975 0xf046cd44bb8c02 0xb9e13482e68c03)) (q (w 0x361a3efc5dd22a9 0x161421a4a378392 0x29663408dd0886b 0x2332562c58524b1) (w 0xaac15c4add8052 0x2bc609e8ee08573 0x3f0a4d6c4151359 0x1e548494b4b81de)))) (q (q (q (w 0x30fe2c48efc976b 0x11a262ac0732095 0x40c5654147828e 0x210e0dc884288d3) (w 0x34406482ad016d 0x2c1c4ea8ee48193 0xab611191d5077a 0x23ee459810311f5)) (q (w 0x9521a9c3531171 0xf62565c2f70692 0x451a1ecc7990392 0x16b44ed4d878f1a) (w 0x233a6cdc1c907b2 0x27f419d4dd19b0e 0x3ad66e4925e9d1b 0x2902770d17d0e65))) (q (q (w 0x3b8e1c9904504fa 0x3b9625087432449 0x47ac76284290951 0x16743ae4429958a) (w 0x1c49c4ef18e8a 0x3bf628290a89deb 0x17c3d88bbf20c1 0x3f3a5dfcc2700d2)) (q (w 0x309e134826b0de6 0x3e4e1a18b070675 0x8ea5b4cb691229 0x135c68a4c999932) (w 0x186c59182a50df6 0x3a7cfc9711376 0xd7c1954fa1827e 0x19dc4da436186c2))))) (q (q (q (q (w 0x3f0e08882cc936b 0x39127e7c6051c95 0x1cdc49d4e45836a 0x38644d15007800e) (w 0x401e8038946a097 0x43d2849c1031ea9 0x6644ca50a989b2 0x13544dd50f5832e)) (q (w 0xa94331514789ae 0x495423e5155853a 0x2db418a517d88fe 0x18da5b6c3010656) (w 0x130431b51d5a506 0x199c11651e18c66 0x199e2b98b1b067e 0x27da90ec10320ad))) (q (q (w 0x3a0a910c1bb05b6 0x99c3334a139426 0x260a333c57b230a 0x23473d52258412) (w 0x48ce0fb825c9cf7 0x1ec28e3cd93238d 0x4e4767525583b6 0x496633d846a9d9f)) (q (w 0x1dda767cecf121d 0x44744de4777806a 0x1e3c65d511d9482 0x497e7e491a89977) (w 0x3246648843b1ae5 0x35ce088810d138d 0x153c29d853d1455 0x162474352798aa6)))) (q (q (q (w 0x3d6c0074e87827e 0xd447df92b79d0e 0x4ec5c252b98b12 0x3e483052bf8b0e) (w 0x303c7d787ad20c3 0xe844214c0f8362 0x1ff40af806305be 0x411c3d587ad01f2)) (q (w 0x4944fb8c0118a2 0x4a6c1bd838b0252 0x303c1d781bf1b6e 0x3daa07cd29b0252) (w 0x2f8a421cdc3035a 0x10542a990570972 0x173c3968a70981f 0x1a042ab4f6b9b16))) (q (q (w 0x326e1118c9a8aaf 0x3ebe0ac919902bd 0x17ac2508c03245d 0x1b1284ad0950bde) (w 0x4112148c291099a 0x2652266c6a3203a 0x16e4602861f031e 0x17c432b418f8be2)) (q (w 0x34402182ba980b 0xdac3835199819a 0x442423f522f8c36 0x2194433880709ee) (w 0x1e3479e51098db6 0xb6e16d8e66a537 0x2f7a517c1c5145d 0x286c2bc4bdf900a)))))) (q (q (q (q (q (w 0x4b060df8bfe9ccf 0x4b0e34a8d651805 0x4b1620881210901 0x156a675c43d19d5) (w 0x2df46fe44338866 0x358e0468d6296fb 0x1882963c7fb258d 0x360c3d852c989fa)) (q (w 0x4b2e37987849b07 0x218425086a72061 0x4b3e0128ff8a59b 0x36928efc45923bd) (w 0x415c03488f10e5a 0x3e346fa52d182be 0x1af635e86229beb 0x198a969c5cd071e))) (q (q (w 0x1d6296ac2970536 0x4b5e2e4861b0962 0x48ca02ac79500a9 0x35743305233811a) (w 0x4b66398872d065a 0x108a96dc3ad0f55 0x300c6988e190036 0x359c29487fb102e)) (q (w 0x6545f5861f0c46 0x3e163988f849acf 0xdb63a583b306d9 0x1c7a939c69d24e5) (w 0x17bc30d52dd8d5e 0x6e496952df8a02 0x4b866ad8aaaa5a7 0x3242971c027001d)))) (q (q (q (w 0x4b42648c3af0412 0x1a424052d18362 0x264e0948992a5cb 0x31ca973c4a71ae1) (w 0x31ce381870704ee 0x3ab2026c4f30099 0x25e43b7839109ae 0x1ca429d84ad1712)) (q (w 0x186c0848a5b0aa6 0x80464c44f38b8e 0xd461a88b2a9933 0x1acc3b182ab0e41) (w 0xd461a888b88557 0x424974c3951711 0x4bb61cc88b8a5d7 0x3ad6296867b1d69))) (q (q (w 0xaaa977c73d1171 0x321c25486290c4a 0x3c6c6c386df0c0e 0x18a62598a8a8557) (w 0x8fa545c7371199 0x4946cb52f1829e 0x486c90c84a8a5e7 0x449e2bf9126a433)) (q (w 0x24fa123c24718b5 0x281a90dc5cd0b8e 0x1cdc77a4a078f26 0x278c3fb8d109deb) (w 0x4bd64b8877109be 0x12527b9c50b1ee5 0x1d7c58052a1a542 0x216634a88588ebf))))) (q (q (q (q (w 0x4a4a219c5dd0865 0xc2493852f7827e 0x4be630492e6a4e3 0x154a787c1031e1d) (w 0xac411752fba3ea 0x1c942db871ca5fb 0x2fe497889bc8b6f 0x3c9c1d981250252)) (q (w 0xa9a978c2091492 0xa7c36b820f1c7a 0x4a9c5fb52ff876a 0xa9e62882a6a603) (w 0x4c0e39b80071279 0x4932622c3811889 0x16d4916524d83ba 0x4c1e25a8d90a60b))) (q (q (w 0x45042ad53098c8e 0x36428a0c5b50eae 0x2a842a9801d0c8e 0x11646de530b937a) (w 0x2bba6dec5891e26 0xc044c8832d053a 0x4c36304857895df 0x4ada151c5dd0545)) (q (w 0x4a48084dbf9b7e 0x14f429d8017095a 0x2ac40ac862302be 0x171c07e87a31386) (w 0x351c3a947a38366 0x9b44bb83748ea7 0x43409d8e389a8f 0x7cc04281cea023)))) (q (q (q (w 0xe542e68ace810b 0x3c4c5934acf9c7e 0x3a1c8688b3d001e 0x435a868c1410b12) (w 0xd0c45c52b79776 0x40161829004a61f 0x4c461a4867f1935 0x48cc6b18e7b0d89)) (q (w 0xd2417b86871c1e 0x358e29687990052 0x37f2697c6051a5d 0x411445a4e7b974a) (w 0x1a4c919c15d1166 0x2f140d68625099e 0x7c53b83771cf6 0x10ac061867b00ae))) (q (q (w 0x17fc2b984a91ada 0x16146b1852d0c06 0x5040918d2f160e 0x4c4e0148799230a) (w 0x2df298ac4c90d89 0xfd470787210cf6 0x35b25bec52d0f32 0x1c8a6b6c67b08b2)) (q (w 0x15c629685710dee 0x180c21a91e50bcd 0x283c25184a7086b 0x180c27c4a0f8dee) (w 0x2a8445344f988aa 0xc407581591166 0x121424585b50bb2 0x495c586862f0246))))))) (q (q (q (q (q (w 0xa2c27c84a90bfe 0x1c8434986b70522 0xf040598571141e 0x72c1f78b070786) (w 0x2d1453b81ad0392 0x35b401487990012 0x2d162c28d630a5a 0xa3c507ca0f0e41)) (q (w 0xa458383c107ca 0x37f21f2c52d0f32 0x2df42044dfd85d2 0x4c4c7124b7d8f32) (w 0xa43cc828f262a 0xf946fe8b7ca627 0x4c4c39e8e7a96fb 0x2c4c0148a7716fa))) (q (q (w 0x16146b1852d1ada 0x1a045a24b7d8f32 0xf041f28d010ae2 0x1e645898b7d077a) (w 0xf9629685851ada 0x1bdc25484c90e41 0xfb44cb92570c72 0x1e6419983c107d6)) (q (w 0xfae29685851ada 0x13e425485d90e81 0x132414381cb0166 0xd0c0048029262a) (w 0x5741ca88b28167 0xe548224287a466 0x30c02b828689f3 0x9b493b81230ae6)))) (q (q (q (w 0x17fc0d684a90d6e 0x2cc71283fd0c72 0xa43cc86930e16 0xfac1a188b90696) (w 0x358c004822d07ca 0x14b42c28d6d0d02 0x1e640148571141e 0x2ce29685851ada)) (q (w 0x5744598f43114d 0x15c24585770246 0x7ec04f8e0f0062 0x10ac3ef84c90996) (w 0x27e2c288b914b2 0x38741ca89951169 0x26340ac41fb9172 0xa40fd88b3127e))) (q (q (w 0x12a492b85d90246 0x1e642da8625013e 0x6b42c28d630052 0x7ee7fb88e6813f) (w 0xa1e472885712b9 0x257a0fdc4f903f5 0x26ec582896524d6 0x1c8426786c7003e)) (q (w 0x29642158e250bd2 0x7e29685851ada 0x239c4af80fb10ad 0x1a4c27c83fd916a) (w 0x21ea00fca59003e 0x22cc472889700da 0x38942ff84a9003e 0x22e41a58d63013e))))) (q (q (q (q (w 0x2e9420381cb04ce 0xd0c01480b30b0a 0x7e1f283eb0f32 0x128c25384550869) (w 0x22cc7f9893e813f 0x22d47f989408167 0x177402b80b307be 0x48c2b984a90186)) (q (w 0x18e493b85ff0b6a 0xfec6808e0b0c6e 0x35b46b18009003e 0xf941a188b90696) (w 0x1e642968585013e 0x3ec45c401f8052 0x7e589801e8167 0x49221efc2f31545))) (q (q (w 0xe5451443e583a6 0x2cc00388d91272 0x3d0c49a43eb861a 0xfac1f288fc886b) (w 0x4c4422843eb886a 0x128c0048687011a 0x14b41f584358856 0xfae014801f119a)) (q (w 0x22c74192590185 0x10ac25180090b22 0x236c5f4888c88a3 0x6b40e58fc7126a) (w 0x4acc1f588b9178a 0x7c228852d086a 0x183c69f846a87d7 0x162c3ef85dd1fae)))) (q (q (q (w 0x1e6425184a507d6 0xfae00f80090a5a 0xf0c0c28e2f0951 0x19ec74141858f32) (w 0x3f5c2ad846b0042 0x2429684a90bb2 0x457221ac42f0b16 0xfec706445188ae)) (q (w 0x208c1fe43ef87de 0xa2c01881171172 0x122c34982910d8a 0xfbc391872116ce) (w 0x18dc79e85b51612 0x1e646dd84f107b2 0xa40c280090a5a 0x10bc21a84511ac6))) (q (q (w 0xd0c5ab41178b16 0x26541bb83951172 0x16d401488cf119a 0x10bc08b8fd70922) (w 0x45e0c2852d0b16 0xa4631b85ad0c71 0x3e8c1ecc10314f1 0x1c4a043fb926a)) (q (w 0x4ab2228c94d086b 0x232c00f83eb022e 0x45e2068e7c803f 0x3d9a1f5c6811c1d) (w 0x2dbc45c448b872a 0x23343cc848b0ae3 0x1e6478285b50052 0x917)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,712789),(15,8301940162809553789040),(18,8117540287059971874949),(20,139103321989303),(21,990910679572848773),(22,574473094970082794893888102536),(37,13825794191),(38,126457260597391),(42,76473450290568017609179296),(59,21761550277852453192908804),(66,4706073683522247402188351992955013),(78,1139534415212847257),(79,9445867996554876018889),(85,42374010715946587046437488984683856004),(86,76472860093845647872565441),(88,9372026980913873535142),(89,12079800341),(90,5111761501465224958596606862622853),(97,68010047270111171421732997),(98,105561438289972),(100,62871743399174749788635270),(103,68009752068149049088393352),(107,490925348289396781),(108,1751951388109856789),(112,88859848225856477404135430),(114,9445872500154973249752),(118,27203708975707365537128454),(124,572010483352526873),(138,117108257234996),(139,1062977070776754213),(140,98966248267911),(141,954863736451145863),(142,55531042119757),(143,9445872500154771898583),(144,68726255394893),(153,14905541237437054328885),(154,84023517582450822507331602),(163,42373807876991340385280623517013000326),(170,680061137596874760),(177,77380587521266242058526880),(194,9408924968810817527991),(199,572025878663094359),(200,1015908),(202,508942495712141344),(207,83571205636120),(208,68726725247027),(210,869298644213735593),(225,9298194932881452474438),(250,125905424130100),(253,76775202017500028272549908),(265,38388006963242141405921340),(268,88859811120687052333850660),(270,55617081744409742328144007),(290,722987208043732522256977526788),(291,391853303446970375),(306,220455974060076),(314,139654956302436),(317,1157557610485874752),(320,1207024624592855044),(321,631417429234200764237563035796),(323,76170739107692163929382932),(328,9445746396066469249184),(329,2072790),(335,30239925592079),(337,8302007727800557576340),(339,38387453335714109019439118),(340,1035927981732978822),(341,77380661434357071432392865),(342,70126220802706441380470953),(343,1044962119425335471),(347,113262516625542),(348,9445818460806795747517),(349,16040190086),(352,216195324652478471),(358,7121289988698641997972),(365,68727060570129),(371,7121222419309793493125),(374,4686036000755103023157),(382,9335065929424383320257),(383,77379554458557169306640404),(389,69827377356839),(401,572024227247915055),(402,722987209224346665920328048644),(408,123709488226505),(411,72544146260428394725236807),(423,77380144655278989490167977),(424,9408924951215678365748),(425,101716168220724),(429,4612172462717045055541),(432,33539064520726),(433,722987208043732520057752944644),(434,51132458672198),(435,77077913330981370791895209),(437,140200484135007),(438,571990141984759834),(439,8597218685024631701641),(440,3726571094802340061209),(460,106115557138606),(461,9445872482560169549984),(463,139101174472756),(464,572019281593229374),(465,864796144500637868),(477,4648863265240792809516),(485,105565935550637),(486,1144019321397625006),(492,414377898519330841),(495,77380144830927622167339181),(498,90718098333721),(501,77380144848955216427032752),(503,569510755494376892792799674502),(509,564565343267658930588402229273),(510,76775202017514872887935029),(521,314474553005990649944881946668),(524,21104030004183221446174349064369717292),(526,572019282331172911),(532,8892371100951109099721),(534,8707908163812835532964),(537,8302007727800557142149),(538,139652204838999),(539,66498890031623331374071940),(540,4706083592785844875715963922743428),(549,463922444504342535),(552,139652339761278),(564,633901772789227628772026916889),(573,1148545463832207567),(577,1753173),(579,8707894637619850805385),(580,631418941461512557183219908808),(581,628946386039599171460331397280),(592,224306412503116),(605,1148557008301678808),(606,4169419074803425943564),(610,7859218300090709098629),(614,572025878931587117),(622,391858250309730311),(624,77380144848953015792959657),(625,38387453479846891496267846),(626,572019280922140745),(631,1040455223477985487),(633,4685909895568832258101),(635,1787969185918369801),(636,69827377856565),(651,8892235968219517862033),(652,68723168157721),(653,132505782591689),(655,19647332212725034982252566),(660,14610384306913283522592),(674,14351972260597132320786),(683,328070919960109289829040995808194529009800),(688,572025877320769606),(696,9445818439364641030196),(713,72846340893926240267346056),(714,67623992074276),(720,382836208453361669),(724,1148524020133732502),(725,4612109407376003186714),(731,5192925804921273141655914646208686),(753,1008928926910283980),(765,1819489987813892140),(766,4649007398023202455628),(768,869295345141883030),(771,1148557008704381135),(774,76775054668776904565768342),(782,55617266090229096470249509),(787,3726656680787848798228),(788,68727664648261),(789,103909553528885),(790,88255274455431388676268036),(798,213861857525859),(800,1085495069048692902),(801,4501496501875354517541),(807,486444289657118765),(811,69827377741871),(819,4726353624198287716819880534933654),(820,131404995559591),(825,116551789518869),(838,1049465172316979241),(839,1013429777355866313),(847,980486898678163469707078221865),(854,1148557008301646014),(862,309514329667076999896604573728),(863,9445872497405053116589),(864,7932969247590541787283),(865,436899746289295377),(878,38085258954455229361668140),(888,76775645059170552631640265),(895,8412530502476195242009),(903,1148557007093506231),(905,1139542663026540716),(934,123314603001751481291939888),(935,37480722248671019093499948),(937,30528956027997583424299028),(938,563017579627978772),(943,572019281996005446),(947,1000293939306824141793743487026),(949,4612194984565687418948),(955,47832446869511),(963,1157564208629399648),(976,213856219611140),(977,53332018651161),(978,216055242866692),(979,1787951593732325385),(980,29319956398883712532529156),(981,213858904293420),(982,222652312633348),(983,3318039),(984,224851335888900),(985,59380406575172),(986,8264952076524132671509),(987,255041945181172799619350069264),(988,3350793),(989,2361467000100808409132),(990,3318029),(991,3350797),(992,3186959),(993,1148557008100139191),(994,3186967),(996,3252503),(997,391853304319385607),(998,77380587498732843845845076),(999,3350807),(1001,572024230469533743),(1002,3350811),(1003,77078356079876674463203382),(1005,3219749),(1006,3252517),(1007,9445746397715535339721),(1009,3350821),(1010,3186983),(1012,3252519),(1013,3285287),(1015,3350823),(1016,216057927548972),(1017,495452590436704303),(1018,217707194990636),(1019,572024230469156911),(1020,222105241501740),(1021,224854020571180),(1025,167681563672652),(1026,213861052039244),(1027,216060075294796),(1028,220458121805900),(1032,55617266090229096805867612),(1033,10847144917140509089798),(1035,3252549),(1036,3318085),(1038,3187015),(1040,3252551),(1042,3318087),(1044,222657145061452),(1045,14942268070955837972498),(1046,217709342736460),(1047,14757823148216879308818),(1048,15052948535398095282194),(1049,218259904036963),(1050,508963389318815791),(1051,972895727079120967),(1052,3318097),(1054,224307217989731),(1055,216060880781411),(1056,68009493773203469805756551),(1057,5152358509833079397642551681622108),(1060,633902377621486702610177392800),(1061,3318111),(1062,3726625148993387438105),(1064,37783101318059662709833774),(1065,1148550411634647206),(1066,3187055),(1067,486444288650321940),(1068,4612194980715181809705),(1073,454900949786730537),(1076,140202833862860),(1077,279805279438555332391464910852),(1079,8892371098750474723463),(1080,959377234770149510),(1081,18135842856281024290144260),(1082,18135842856281025699545094),(1083,8892362091551219982469),(1084,35737685065760),(1085,29138735996936),(1088,77077544396099341609861184),(1089,9445746393866841956512),(1103,110621361578704934185582662),(1128,2398355985746165424149),(1129,1148550411634647175),(1130,62129655373872),(1131,172880058983147226134990868334546285281284),(1137,1139543209829441713),(1140,562979093835259945),(1141,9298113886226611609650),(1142,309514329740787404001386004512),(1143,88859811125191751070040070),(1144,10810246937490304999433),(1145,15032918049),(1146,68725987065873),(1147,495452588557656105),(1148,9408839381171007447110),(1149,9297969744653746610197),(1206,463922444504809545),(1207,140202699579596),(1208,69827377741886),(1209,572019282331312175),(1210,563009333223923780),(1211,140200686117036),(1212,69825297276990),(1213,1819489987679658030),(1214,382838957635182617),(1215,382838957366747161),(1216,1148536666665377990),(1217,463909248217432086),(1218,463922444504735766),(1219,69825297104947),(1220,21103522817663573781386730943262277636),(1221,572024230469492798),(1223,423386197889835033),(1224,34088551882774),(1225,328793011045695495),(1226,69827377725500),(1228,32989040255001),(1229,35737819324441),(1230,574473998380395573308752715798),(1231,118478530806414892184436742),(1232,60480052568134),(1233,3542202753600629358668),(1234,106113677860960),(1235,534845713204365852970920181800),(1236,77077323035185857238147225),(1237,1153061708514517182),(1238,454914145604149284),(1239,77077839584549018143350918),(1240,3136216737647807332357),(1241,833201119059836952),(1242,1040457422434017446),(1243,10847144930335655264275),(1244,1040450275608436886),(1245,69827377872990),(1246,30240126828564),(1247,572017632124526614),(1248,77380144655278989490192553),(1249,53332018757657),(1250,833265441161150488),(1251,896317493198602372),(1252,237713202851774116047855476780),(1253,37782363340203724858834988),(1254,69827377872958),(1255,68010047315148817164320903),(1256,292763115857379348),(1257,3172948079714691497988),(1258,106115355779241),(1259,106115288473640),(1260,30240126607365),(1261,77380144799410671112683673),(1262,7379386762146062336052),(1263,9335137994716412084412),(1264,27808430148951556166459412),(1265,3320765255823988736044),(1266,968375087236718727),(1267,968384434159108228),(1268,101167351906367),(1269,3726688205987186515988),(1270,454903698095767557),(1271,8560262140434176327816),(1272,7969961796232293253152),(1273,7121271971551084273725),(1274,9445872508950931939516),(1275,571992890495336480),(1276,1144037465621381275),(1277,9445872508950931841197),(1278,140200551833772),(1279,4648867771589668995111),(1280,72846340790327503502999688),(1281,1153060607593250925),(1282,1153061707239252167),(1283,76473450434700799750308045),(1284,46733808001044),(1285,572019281996005438),(1286,1144019321397624999),(1288,1040432681274646678),(1289,42540184500303976261194066740095746184),(1290,572019281996062790),(1291,279803466603453438483109584944),(1292,563000534983155748),(1293,118207768879236),(1294,84122774044758),(1295,100615582834820),(1296,8892235973167320187033),(1297,9371635123209427206198),(1298,68727664771125),(1299,68727664812085),(1301,27203967239142594794635270),(1302,4648867771589467684908),(1303,65289410719603500095029393),(1304,571992890495352870),(1305,7969822186295728988181),(1306,414377898989232148),(1307,9408852905719489896601),(1308,33854018585810625662386222),(1309,2292127711867563191954186176897030),(1310,2140029502323630850052),(1311,68727664771137),(1312,32989040255012),(1313,178676679950412),(1314,4612194984565687156772),(1315,572010484829143110),(1316,34088551882790),(1317,7969898772232433369169),(1318,4612194980717128228932),(1319,454892702644117542),(1320,38083524775852071021019158),(1321,69827377856604),(1322,571992890495377446),(1323,54431530385428),(1324,9445818459157327061168),(1325,53332018872373),(1326,8412616123095850721344),(1327,8855464076159572877366),(1328,508960090381426720),(1329,633901471333153050184327495884),(1330,508942496181854240),(1331,562985691106377760),(1332,4685909891719534927897),(1333,563017031214440493),(1334,83015275585544),(1335,508960090515251217),(1336,454914145604223049),(1337,67626139820052),(1338,218254266122244),(1339,633894820470041541673427067048),(1340,414377898519330836),(1341,633901471333153050184327233708),(1342,8855464086055177527368),(1343,67623656407062),(1344,328801260268757017),(1345,563000535318700052),(1346,2576175538527269983786079416197164),(1347,83015275585556),(1348,8412616117598292582454),(1349,1745020),(1350,8892339555959286538392),(1351,508960089106333704),(1352,4169401049959085973529),(1353,382836208453320729),(1354,1026930671908069381),(1355,72846082639509208333557920),(1356,67623992074260),(1357,4612100396326712680473),(1358,508960089106333764),(1359,495452588020785190),(1360,563009333223923732),(1361,77380144830927622167199917),(1362,88512363921416),(1363,68725651431484),(1364,563000536661000252),(1365,454910296977907782),(1366,382835108740366361),(1367,900799097895395409),(1368,53332622876704),(1369,53332622934041),(1370,1153061708312879287),(1371,70126220757660545743331415),(1372,122602056810528),(1373,328793011515498503),(1374,314473646348514927369418973228),(1375,14942191480071398768646),(1376,30240126844950),(1377,37782953708079374922121269),(1378,8892371098751414640836),(1379,563017031214735452),(1380,238708374114467845),(1381,72846340790326953747202212),(1382,118761685434463),(1383,68725986730009),(1384,563000534983155732),(1385,238708374114582547),(1386,3726571094801937383449),(1387,8523260544995784310824),(1388,29140078370836),(1389,46733271162933),(1390,123708011634812),(1391,563017031214342189),(1392,348489191426497603892315798599155198771376),(1393,65288783485255803556921476),(1394,1134986275296976928),(1395,67626274054214),(1396,125352715100269),(1397,66498890031566697129222185),(1398,31133160660864922755940356),(1399,255033179546553311831286497284),(1400,65289927228437014676447367),(1401,9445818464106941358256),(1402,1148524020133961878),(1403,328789163828887577),(1404,60480052420678),(1405,495452589698629654),(1406,77378373754333815486283921),(1407,77380661164111953577377937),(1408,572024230469492830),(1409,68725181661204),(1411,106115691372716),(1413,3800484196624749502471),(1414,1013430327178879174),(1415,972895730301067411),(1416,1153061707440644286),(1417,1148541614467588279),(1418,69825632911422),(1419,60480052568102),(1420,30225285519868054475153412),(1421,109413756493959),(1422,68726724984883),(1423,5192920848324896149784143857320140),(1424,1144046262788087982),(1425,38387490413869084560539692),(1426,455617247499303311754627047497),(1427,69521204589656107308613785),(1428,7969822193993922060423),(1429,9408924951217289207968),(1430,2400521),(1431,77379554463064067738771616),(1432,77380587521266241387438240),(1433,9445818456958974992544),(1434,69827377668149),(1435,563017031214735420),(1436,563012082606833700),(1437,101167352037399),(1438,7969822190145161576581),(1439,508946894630821896),(1440,486445391383535689),(1441,2535529008627654552108231844962350),(1443,1040435979876753583),(1444,463926292795432998),(1445,29139474259987),(1446,1157565304919687264),(1447,121504558719036),(1448,77378373745326616365760657),(1449,1148524020201087142),(1450,1148541614467752086),(1451,846777897163235461),(1452,846777897162416149),(1453,38551993393280761245843148327401603204),(1454,68010010282024888819695752),(1455,463918595878494230),(1456,127558852092039),(1457,572025879736934494),(1458,117661972742198),(1459,77380144857962415681773744),(1460,117661972824128),(1461,436889300593090577),(1462,633883637574033531911652163604),(1464,508966136420106257),(1465,139100435546166),(1466,8523224525000831811716),(1467,38085295888482371839295534),(1468,9372026932528314458153),(1469,633902378027301561982795448454),(1471,1153061704688918703),(1472,824258249356419222),(1473,70126220906302428157116551),(1474,1148541614534877334),(1475,828762946816958503),(1476,32989040254996),(1477,572019282331623472),(1478,140202632265839),(1479,69827377668161),(1480,1085491219885859022),(1481,1148519072331563158),(1482,56631627399206),(1483,8855391997672062066729),(1484,72846304040972138493558920),(1485,8855337954475728314409),(1486,116558434312327),(1487,9445746396616224137249),(1488,139101174472878),(1489,132506252427473),(1490,138551150149807),(1491,2213847997219260760069),(1492,72846304040972138493051015),(1493,1135007166018068534),(1494,1135017062092513341),(1495,140754602934335),(1496,30226466255621554296102916),(1497,309519165997544756919897989124),(1498,626470506219260305545947963561),(1499,9298185943824139460677),(1500,959350843269857414),(1501,117108257235078),(1502,4612194980715517452305),(1503,15089819498398605377561),(1504,32946549349750620708782124),(1505,250093509938992619872183500836),(1507,9445881505702947012790),(1508,14647138180724011745284),(1509,633901772789592403298406965268),(1510,495452589698260999),(1511,9408924968811891458255),(1512,454896551270432809),(1513,6715425574331791884309),(1514,37480722248663321169739820),(1515,553998283530739753),(1516,4612194980714644938793),(1517,4169401060404647960601),(1518,508967237811183693),(1519,27203930345656096844718084),(1520,563009333827960868),(1521,3136320334185749331972),(1522,37783101318063511000547374),(1523,508960089106317320),(1525,508960089911697440),(1526,55617265986633109827395657),(1527,508963389318750249),(1528,118210788769887),(1529,382843355748802580),(1530,680100174420918345),(1531,1787959290313760772),(1532,314454301432251563378183651334),(1533,69825297096763),(1534,1319623416538112078),(1535,563003285440167968),(1536,69825498669118),(1537,1837530776884428881),(1538,572025878663061551),(1539,69827176046639),(1540,279807093676060184251115978796),(1541,572025879736918076),(1542,563012082607079492),(1543,269901457077455982749745725444),(1544,495452590638030889),(1545,3173083187703512612868),(1546,4169401049959085973521),(1547,508942496047636512),(1548,83568588398613),(1549,212944427136656475319624056836),(1550,4648867771589669011500),(1551,2287643990609495269397),(1552,37480722248671019093557292),(1553,490942942623146004),(1554,50583642480660),(1555,77077876473537964384149687),(1556,69825296998447),(1557,68726725189692),(1558,47832917008403),(1559,34088551653395),(1560,88859848194340626935234600),(1561,14315123785353289572356),(1562,572013783632502857),(1563,53332421550148),(1564,69825498669088),(1565,1148549312122929356),(1566,106115690905654),(1567,4361215774716056631100103262912660),(1568,105559626096665),(1569,70126147029208501911461908),(1570,68725651234869),(1571,35737148137504),(1572,463924642386993193),(1573,1148536666665377993),(1574,463926290647785513),(1575,8389361723),(1576,69822679752751),(1577,3689740663647176556569),(1578,31133455808768451700531209),(1579,67103315448891718815129608),(1580,3726625152843020312601),(1581,391843407506776071),(1582,1148557008100139198),(1583,436871705521192977),(1584,869299193969549462),(1585,4612194980717128228900),(1586,633898146602546530435076145214),(1587,53332018855968),(1588,982941922646356913473246666773),(1589,328785314934104086),(1590,33853465129440271045066768),(1591,9408979020804318355649),(1592,2213848004916915896326),(1593,279807697290302658488111005712),(1594,33852284393686771224117264),(1595,1040453574210543817),(1596,37480832969660160073408558),(1597,981902929958609095),(1598,25390246441303524050518020),(1599,250089278182088114108220383238),(1600,999917329072070806),(1601,1148557009375387855),(1602,77380587498685011130130452),(1603,1153061708514517214),(1604,6328005190341552690588798599800251839134675065161369608568836),(1605,1148557009375445182),(1606,139103254085719),(1607,1148550411030372535),(1608,549710667369639997507639894057),(1609,118209782145156),(1610,9445818460256972906672),(1611,30239858483222),(1612,247725470450524196),(1613,70126220802706441380372616),(1614,68725651152941),(1615,68726255427661),(1616,68725651284027),(1617,309518863138783445221504286736),(1618,68725181653069),(1619,56631425687559),(1620,56631627227183),(1621,382828510462550021),(1622,59380540940324),(1623,98833301684659791205859366),(1624,463924644064911433),(1625,463924644199129120),(1626,18610672678221916912980718385530798089),(1627,105007051849766),(1628,106113677393944),(1629,77077913376038258994585776),(1630,59380540940356),(1631,76774168810667520975085650),(1632,14610393316862055751712),(1633,100067705847862),(1634,55531578957860),(1635,787368252881775604444546121774),(1636,4685968447311387877414),(1637,69825297080375),(1638,69825297129531),(1639,1157494381789184064),(1640,3431418694817707868166),(1641,454917444675936324),(1642,9408924972110560370878),(1643,1071984270166909129),(1644,1148550411634532553),(1645,772461571086615318675224158595885870416136884858881622020),(1646,72846340826363998915141768),(1647,360328107062009881),(1648,572024229395554336),(1649,68726255132717),(1650,572025876515348512),(1651,37782953708079925550268453),(1652,563009333827764284),(1653,436896997912944648),(1654,108312969494662),(1655,4612140933121606918180),(1656,328785314934104084),(1657,572024229395554366),(1658,463926289976598566),(1659,247720521641435143),(1660,9445881489759290073248),(1661,1148557008704118973),(1662,77078319199900433626169534),(1663,1040449725718405270),(1664,132504104681649),(1665,972895730300788883),(1666,999917325984645255),(1667,4612194960923569856553),(1668,972895723387936791),(1669,454893802491289620),(1670,69826370846779),(1671,1148557009375469775),(1672,33853944789827131569438764),(1673,33853944789827131569438781),(1674,33854018585804027250196524),(1675,9445818460806795624557),(1676,563003286044188704),(1677,68725651497020),(1678,1148550411634417830),(1679,1819489987478298665),(1680,571992889958408224),(1681,5132046386948807711423298992128176),(1682,1085495069048758447),(1683,515045322516465967765447049350),(1684,1040453574143320214),(1685,67708037221178442364682390),(1686,972895730502393991),(1687,9445881507353757933740),(1688,50583642480708),(1689,1153061707239137452),(1690,1148550411030372524),(1691,1148550412104114353),(1692,454903699236659205),(1693,563017030409265229),(1694,463926292258414633),(1695,9408924972109419585729),(1696,1040453574143418569),(1697,67103352950408152362049574),(1698,70126220906306276918108296),(1699,9408708775685725192346),(1700,2662693),(1701,68725987065888),(1702,1824027674583752780),(1703,1783495277937418316),(1704,70126220825214540153864254),(1705,906210194089666827543604756526),(1706,563012082606932016),(1707,436900845800923153),(1708,7822068058931142991945),(1709,122060220317767),(1710,122060219670551),(1711,9297978721614351212598),(1712,486444291670548557),(1714,68726725288027),(1715,170159960834390842209610598082578957656096),(1716,574473094970082794893887996036),(1717,8560329690579020873862),(1718,72846304000439192561197189),(1719,574473094970082798742581878982),(1720,9445881515601102094542),(1721,7342632904285299613845),(1722,7969916788280344584325),(1723,869295344940425363),(1724,126452360945775),(1725,8191327264457543311495),(1726,77078319244940828349309135),(1727,1144046262788169902),(1728,436892599463739424),(1729,123615875117845025237647364),(1730,68725181661209),(1731,1148550411634614491),(1732,463926291318824992),(1733,563005485335814217),(1734,463926293332353097),(1735,98531513046213137300832328),(1736,277331515718200808123054522372),(1737,463906499438460975),(1738,463924641380319239),(1739,2089231806845254059076751080964100),(1740,56631426162767),(1741,77380144799410121357140121),(1742,2555860939762476901350322098241609),(1743,5192928280498898779469990621315256),(1744,6571810230749138735093132105924657),(1745,1148538315999994054),(1746,88255311515560969450618884),(1747,454914145603756037),(1748,631416522428858306711823810598),(1749,563017030878896181),(1750,1076486768202145926),(1751,123709890928846),(1752,33853944789819433645621292),(1753,2028451434957481429006789376000004),(1754,819738700769837077),(1755,4685909879624235933721),(1756,1148557009174143191),(1758,69823399119555766512722052),(1759,65289927264466362860568729),(1760,572017630178107414),(1761,9335137974922451017888),(1762,563012082606833724),(1763,4612194980716322824252),(1764,1148550411634352305),(1765,454910296508121096),(1766,4612194960922965811241),(1767,69521536635570077278847113),(1768,1085494518890586238),(1769,999917878961954969),(1770,1148557009173881022),(1771,508960090515644448),(1772,65288783476248604302254213),(1773,7969961814377993674887),(1774,4612194980717127925777),(1775,69521167687169556727668870),(1776,8486475169636828758150),(1777,689131017068421254),(1778,508963389319012425),(1779,122602056753184),(1780,77380661164111953577476256),(1781,77380661380308926490812592),(1782,122606351818844),(1783,7969822190145161560199),(1784,100061396803607),(1785,132506654990537),(1786,21103969142100037119945102567420575788),(1787,103912372674652),(1788,508960090515800137),(1789,454914145604149273),(1791,53330676514864),(1792,572019281391935567),(1793,1842020078028251140),(1794,232759931426677612220204130308),(1795,161084493905996),(1796,454917444139032612),(1797,1035925232349929606),(1799,77380144848956865694474416),(1800,454914145604149268),(1801,563000535318634528),(1802,10810242428942808555524),(1803,77380144799411771564171424),(1804,52232909922324),(1805,391858252256043033),(1806,29139205824534),(1807,53329870921750),(1808,436884899660742676),(1809,9445881515601101832366),(1810,77380144799411771899830473),(1811,4612194985665198825513),(1812,19647295310230786880356356),(1813,441397847553171511),(1814,1085491219885859020),(1816,35737685082132),(1817,38386715538020300755558444),(1818,46733606707253),(1819,75321446023236),(1820,64987179224159199817810068),(1821,2515298598248603998723620597235756),(1822,56628540219439),(1823,68723033915417),(1824,534854477731978009061391564837),(1825,118761685901462),(1826,35738288988177),(1827,4686035998007800373303),(1828,391835709717291015),(1829,122060287959175),(1830,4612068860133533720601),(1831,118761685573767),(1832,436889297707253777),(1833,35737819324436),(1834,25994598616594405698773012),(1835,35738289143833),(1836,68723839320089),(1837,222852783929026279072388710420),(1838,8449622213886123122823),(1839,572025879736934462),(1840,463924642991120452),(1841,968373436022988947),(1842,77380661308244735987212496),(1843,999917878961709188),(1844,106115288473652),(1845,1139534415481462938),(1846,571992890830938160),(1847,65289669010057028514816133),(1848,571992890495352854),(1849,571992890495377430),(1850,508967235931873297),(1851,508967236401635369),(1852,562985691106394148),(1855,69521425955105635424600198),(1856,10201243669),(1857,72846340934460285912645768),(1858,35738289086496),(1859,7933005276386017091719),(1860,4169401049959085973511),(1861,9335137974922383720601),(1862,1148519072331563174),(1863,14905478154053499658272),(1864,9445872506202152755387),(1865,139653010940109),(1866,34156250045217882449068076),(1867,572010483352567863),(1868,30829748465705265861550086),(1869,562985691710398496),(1870,328789163828887559),(1871,423386197419933718),(1872,99516071190662),(1873,2089249138005804045390101610545156),(1874,1144046262788145329),(1875,14905230449475850674213),(1876,591805464962424588981524570308),(1877,1837528577726980174),(1878,38386715538020300621275180),(1879,77380144857960215047700649),(1880,79171347292193),(1881,83569393803297),(1882,9408924972110761763009),(1883,563003285440069692),(1884,901253294632539205489865859109),(1885,123709689569481),(1886,2535603286540910613948541442342918),(1887,212951378718396210410770571270),(1888,69827377766453),(1889,563017029805056045),(1890,1040455223679312073),(1891,9408852905718818726041),(1892,16617114660564635238629881849370001412),(1893,563000534513369133),(1894,391858251249369095),(1895,9297848146914588983350),(1896,1148538315932745878),(1897,68725987065921),(1898,68723839320096),(1899,35735805804564),(1900,563012082607030308),(1901,28715308972093318854197292),(1902,8523409190181297291465),(1903,184668477859242001),(1904,302088200883787143912926838834),(1905,572025875844210733),(1906,314474553079719074496963362862),(1907,633902376145341804362129260566),(1908,77379554359468630516039833),(1909,1148524020670898357),(1910,572025879535558743),(1911,999917329071923353),(1912,68725852823612),(1913,13745237663752),(1914,139103522553943),(1915,1153060607592603709),(1916,9408924968811555397777),(1917,1148557009375207613),(1918,436895898267099168),(1919,119687788433222472697184272),(1920,572010485164728352),(1921,9335137996365679403184),(1922,77380144799410671918325920),(1923,114905475432480),(1924,122609573044256),(1925,1148557009173881015),(1926,436884902009765913),(1927,4612122914324513988633),(1928,65289115463598735545761925),(1929,1040449724912705683),(1930,7933059319581075726472),(1931,1040449724912951449),(1932,1148519072330678295),(1933,1148557009375518910),(1934,1837521980522930254),(1935,463926291520200745),(1936,454892702778163205),(1937,463893304023654407),(1938,1148557009174143198),(1939,463901001746030614),(1940,2990417),(1941,47833453633555),(1942,463918595274121235),(1943,2535548814156867580247910194921476),(1944,33539064520742),(1945,3689691127350883926025),(1946,495452590436966473),(1947,97926681115946059326627910),(1948,391843405828882440),(1949,139103322218702),(1950,77380144799411771899814089),(1951,54432000286740),(1952,51682885181459),(1953,8389304373),(1954,116560313360519),(1955,382843355815747604),(1956,4685864843627626668057),(1957,4649011904371877331020),(1958,508962288800735305),(1959,328780366661976081),(1960,47832447107091),(1961,563017029335531597),(1962,328798508603834385),(1963,508967235126427693),(1964,106115288604724),(1965,65289927187903518518485139),(1966,68009936535594184767340680),(1967,53332488618001),(1968,68725986893841),(1969,72240106916522971331068040),(1970,139652338819167),(1971,139646366089276),(1972,138544975429664),(1973,563005484463398985),(1974,9664471073),(1975,1080973868241920017),(1976,238718270792957957),(1977,4612194978517903646793),(1978,1148541614467629206),(1979,53332421533776),(1980,62127776063527),(1981,3984951630216428855321),(1982,307043285955912527111399260236),(1983,900803494062653461),(1984,999917878961823879),(1985,999917878961578119),(1986,84023517686049007905202200),(1987,69826371084375),(1988,1787975784867209222),(1989,4538191810746502094868),(1990,38386900045993434027507756),(1991,123709689569425),(1992,53332622811168),(1993,869295345544560806),(1994,30829305680793252013326340),(1995,70126220505421030774784055),(1996,1144037465621504206),(1997,117662039179350),(1998,1071983720276877513),(1999,21104030004186244424891751680094715948),(2000,968358042658816132),(2001,8412679160296561352741),(2002,38387564173822132165812249),(2003,436884902143983641),(2004,21762140573662811898560516),(2005,17531416839961858464342022),(2006,508967237542551600),(2007,15089828488004130512916),(2008,495452587550908438),(2009,572013781216305199),(2010,999917878961954963),(2011,454892702778335252),(2012,8486403073003550941265),(2013,495452588758982663),(2014,247606143699950350403966746630),(2015,65289410719601851297374341),(2016,572024230469533775),(2017,7121289988698641997957),(2018,122105234316143551899140102),(2019,1736791),(2020,1783478785128718412),(2021,2072663),(2022,68725181481013),(2023,1148541614534877319),(2024,104465954168855),(2025,2072660),(2026,990909029500002437),(2027,66498890031625530464845957),(2028,391847256133115929),(2029,563003285440184340),(2030,572025878663061566),(2031,963883583378350217),(2032,6789226060324658446368),(2033,454892702644117512),(2034,3210062261837581459476),(2035,252568181091784311385539313736),(2036,968375087236694169),(2037,463904850171043881),(2038,463901001410486280),(2039,7969822190145161552008),(2040,314473646016419480950440149036),(2041,382835107062530056),(2042,29017540449518823783596048),(2044,68009936535594184767242373),(2045,65289853400915678338285701),(2046,28715419661567709145317420),(2047,8892344074404938391697),(2048,3210048751038498021398),(2049,3800421132487614603289),(2050,549493036447866899),(2051,139103657705574),(2052,959350843269759108),(2053,117110874079296),(2054,65289927187904618030112904),(2055,14905541230836763238432),(2056,64987179224165797961343123),(2057,31737894567476054181607139032082579462),(2058,4685936913317299150873),(2059,454899300049502253),(2060,3394583752918373408805),(2061,51131653275669),(2062,55531914371117),(2063,1842007985816510510),(2064,31131795439656287464644612),(2065,8486502191785355886792),(2066,50583239294995),(2067,37782252628212986168188974),(2068,25993934493259411985842180),(2069,824249995636416537),(2070,161082346160172),(2071,17531343052985563626119172),(2072,68726725238869),(2073,7932955736791659626649),(2074,1004372540053184550),(2075,328789163828871193),(2076,727939572700690847966047551493),(2077,563000536660934676),(2078,117107652853776),(2079,19647000139804861551255560),(2080,486445391383273513),(2081,4612194981816908029993),(2082,69827377856572),(2083,222105711386670),(2084,162179173105668),(2085,29017724939481407440912404),(2086,549710667369576943814858579993),(2087,4685981954812607651913),(2088,382843355748802585),(2089,34156176249234388490338350),(2090,65288783381669163635449991),(2091,454910297112125460),(2092,14647043587536899481620),(2093,17114986961677228093904426061900455940),(2094,17531453733450004876681220),(2095,563003286044237904),(2096,14942110415278106107910),(2097,55617265986633110162939977),(2098,549493033964593171),(2099,172880058922299996417120099891054009958404),(2100,68723436593188),(2101,34088820334630),(2102,572024229798355023),(2103,3726625148993857298457),(2104,309515537338333352333466976260),(2105,314465485176787228646323568644),(2106,68725584339012),(2107,563005484866117705),(2108,144128933514870791),(2109,454917444138770437),(2110,62127776047141),(2111,436891499951816712),(2112,69826370871355),(2113,4686036006805369921598),(2114,68010268698601747599925408),(2115,360328106927792153),(2116,283753167957860360),(2117,17531453724441157293981700),(2118,508942496182009897),(2119,756683904383131668),(2120,68726725271643),(2121,3136275291041106698257),(2122,15053106176229332672544),(2123,68726724976693),(2124,571987392802971689),(2125,1153060608667254845),(2126,27203708975711765798461486),(2127,563012082606710825),(2128,4612194981816908292169),(2129,508942496182009901),(2130,62129789599789),(2131,4612122903329531928601),(2132,69827377619015),(2133,30830818381368988665061396),(2134,30829748429675369062522886),(2135,3578961118363446878225),(2136,563017031214809165),(2137,52232104517700),(2138,1819524072808636460),(2139,572019281995808830),(2140,2515296119950599907164331102814244),(2141,222105442885678),(2142,8892402629996791210129),(2143,67627347927078),(2144,752170964343382110),(2145,53332488618049),(2146,1787976884513071108),(2147,56630687752199),(2148,56631426015279),(2149,65289853400911829846261893),(2150,2398355985748178935849),(2151,508950742452011053),(2152,7933005276387560652953),(2153,53332018733109),(2154,69826370822199),(2155,65289115526649130328965268),(2156,391835709247488007),(2157,319781964573900807),(2158,30527590793274302167826436),(2159,900799092458987540),(2160,62128782958640),(2161,3726683684792017559557),(2162,37936372719621),(2163,35738289045525),(2164,58337349301477045585756184),(2165,14499388562457818710020),(2166,563012081533165641),(2167,123616465476733266517180420),(2168,563009333223759925),(2169,441403896880578610),(2170,69827377242133),(2171,572025877991931983),(2172,32989308690452),(2173,8523143429417253658646),(2174,436884902144081945),(2175,508967236468842544),(2176,68725584339004),(2177,252556090025577527100190015492),(2178,563017030409134125),(2179,14315123807345938309124),(2180,20937612838337926415639070233078210578),(2181,184661330094096391),(2182,30226134187202777844858884),(2183,9482765964655509372982),(2184,1764713253186938012756388855562244),(2185,14905541204448148529184),(2186,51683154124822),(2187,69825095983126),(2188,123616428434603792144596998),(2189,563009333559468052),(2190,247727119650816006),(2191,9445602264933595349041),(2192,68725181480985),(2193,454896551404675113),(2194,436899746759024661),(2195,9445746396066402181280),(2196,68725181480980),(2197,55528894382085),(2198,1026877343580725289),(2199,77380144655278989490069657),(2200,864791188107345973),(2201,8412363878087015538769),(2202,33852284393686771089858576),(2203,328791912607907865),(2204,436889299586457625),(2205,454899300049428500),(2206,508958989997170729),(2207,69521647352037471857410101),(2208,4381527881580363850244113905917993),(2209,1148550411634647238),(2210,436899746759057433),(2211,69827377635407),(2212,495452590168531017),(2213,125347882672165),(2214,125355600289829),(2215,77380587498685011130130457),(2216,175654130839355399),(2217,810731505945059460),(2218,56629546967087),(2219,77380587354569826074599492),(2220,5192925804921273132636621099106478),(2221,9408663735841026416790),(2223,14905541203348301398060),(2224,77380661294669605875671081),(2225,72846304000435343800713412),(2226,1015860),(2227,508966136890007593),(2228,62128917159968),(2229,53331481927712),(2230,824258248752439446),(2231,1139534415615606988),(2232,10201341985),(2233,9408708772936409096342),(2234,2072628),(2235,463926293466570784),(2236,79171347529808),(2237,633901768398830475038046003220),(2238,97926681115942210632744964),(2239,684626314707345432),(2240,55617339886213690410459230),(2241,1044962121572868231),(2242,869295895434592406),(2243,77378373754333265394868369),(2244,4685981958111276752969),(2245,26391030702085),(2246,4685981958111276490793),(2247,105007722962976),(2248,123705863905296),(2249,62129655373895),(2250,51130847756321),(2251,10773389486384832880644),(2252,8818480512723420586124),(2253,292763115857453076),(2254,238713322386694149),(2255,110621398517234025747955790),(2256,53332421566496),(2257,900782054391398432),(2258,51130982113313),(2259,490917101146767368),(2260,1837530776884461600),(2261,572019281995980887),(2262,2072676),(2263,572019281391763503),(2264,34155696606866874814832713),(2265,12885696545),(2266,1744948),(2267,2028481149447986733830678185058374),(2268,247613700556333164107648778244),(2269,1842001386330562566),(2270,563000536124137532),(2271,3800421132488487018521),(2272,1463717709329129476),(2273,2398351474449956642822),(2274,56629077106735),(2275,2089303610390326816050881071562756),(2276,4685981960860659458085),(2277,35738289086489),(2278,797206957395509303),(2279,869298094726373530),(2280,8781695141207252517064),(2281,508942496047636505),(2282,633902377437149884406499500192),(2283,4612194980717128228937),(2284,1148541614467653830),(2285,1148550411634352318),(2286,1148550411634352311),(2287,631419546256445735178121560214),(2288,9445746397715736666272),(2289,563017030140862524),(2290,1013431976379195590),(2291,534855083523314634201018392686),(2292,83014805782536),(2293,1085494519158989007),(2294,70125667467947571359662214),(2295,1787958190802116614),(2296,1824004580007124998),(2297,37782363308677425270931460),(2298,13429734148748914237484),(2299,56630687965263),(2300,563012083211083824),(2301,77078356133924276428005582),(2302,572025879736918108),(2303,46733808115765),(2304,382835107532316680),(2305,79169199546393),(2306,119989946344372805151866952),(2307,3136275284443231625238),(2308,563012082607030355),(2309,4612194980714175078420),(2310,563012082606710829),(2311,68725651185689),(2312,4685981958111545188425),(2313,69827377897573),(2314,563009333156831302),(2315,4169401060405856100425),(2316,1013428677844238471),(2317,138552692973661),(2318,3726625153942532038681),(2319,67625804152854),(2320,4685981937217938071569),(2321,572025879736737840),(2322,463909248217456662),(2323,1148524020133961863),(2324,6789217039383924482121),(2325,1769943792292634630),(2326,4612140932571314167849),(2327,77076031272140709898616880),(2328,563003284903239712),(2330,508942494772543524),(2331,563012082606768179),(2332,562985691240636452),(2333,1076479072627450006),(2334,328784215422476295),(2335,67103315448891719419166745),(2336,8302007727800624390277),(2337,53327991832584),(2338,59927746158624),(2339,105007051874326),(2340,68723033800729),(2341,2535452245765937192140834678652932),(2342,37782658352987170354176022),(2343,68727060791341),(2344,831929559901807477600748306448),(2345,980486292923918516938743005188),(2346,15089675365617135403014),(2347,1013430327178879126),(2349,29140346839060),(2350,572025876515315744),(2351,123325043930958643830816800),(2352,563003285440143392),(2353,38386973868998525884678188),(2354,972895730300821651),(2355,138553499295951),(2356,38387453493360987906490416),(2358,633893310382759229058416877628),(2359,5192925804921273141655915116216513),(2360,2029371555881054167044),(2361,563012081197359145),(2362,79171347529820),(2364,3394583758416736583686),(2365,999917329072046233),(2366,999917328266616985),(2367,77077913371533560258347208),(2368,1148550411634589889),(2369,1148536666665394383),(2370,572024230267854903),(2371,8191327264451435749459),(2372,722987209224468274106188791845),(2373,4686022487208381456452),(2374,98531217821736868141146180),(2375,436900847076106313),(2376,572010485164662857),(2377,1040450275608019079),(2378,968375087236694163),(2379,2048766024654777453000669905854468),(2380,91816133959750),(2381,77077913344508114606137545),(2382,309512817513480117954294104068),(2383,2535556246633323030260554022305796),(2384,4706091021635264702561671072637064),(2385,2089338270595290063989420543066116),(2386,4612194980716322824212),(2387,247727118711201797),(2388,963869286505037845),(2389,11953868503918762827785),(2390,1753300),(2391,35738289045529),(2392,7932928714642998476932),(2393,117661972496408),(2394,117661972627496),(2395,534854479392446216914869600390),(2396,7933005281335228760217),(2397,138551350501429),(2398,15033565217),(2399,1148541614467260563),(2400,4612122914325856264217),(2401,15053106176229601189969),(2402,563005483926495240),(2403,33853944789815585354924076),(2404,436900846203641888),(2405,77077876473537964384174254),(2406,1010196855121254340687550840876),(2407,557139516568452740987592319109),(2408,2048733841840902485388977934376980),(2409,563003285775695937),(2410,56629546852399),(2411,563017030140936269),(2412,8191322699277344890918),(2413,14351859657960319279148),(2414,72846562326921515114274992),(2415,508960090381541455),(2416,67103315764159089451073609),(2417,81923415318662),(2418,360328106927661061),(2419,9445881515601102094555),(2420,68723168157716),(2421,68725181440053),(2422,106115557081140),(2423,1876020),(2424,4685936895723972141081),(2425,2089231806845254059076751081005060),(2426,21104030036376312445122396702735024172),(2427,1040450275608043655),(2428,9445881515601102069975),(2429,901254202544546668358113001492),(2430,1035932929870848134),(2431,572013781216280623),(2432,14646962521644095184919),(2433,139104327958615),(2434,8154023886062407295017),(2435,33853944789817235360546820),(2436,33853944663714794848952324),(2437,20771459291821579207615637477575196692),(2438,1148538315999994006),(2439,106115288719412)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2700383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x423c059c73f0165 0x18960d686870b5b 0x18e602380450671 0x16b60e581ad0b59) (w 0x13d475485551e79 0x16b417b8eaf192a 0x162c29687990c4a 0x61424581cb0952)) (q (w 0x184465c448ba55a 0xd0c1ca88b889eb 0xe9c3ae8377080a 0x4ada2aac74312e2) (w 0x22cc767834b1082 0x18dc2da85e90aaa 0xc7c46784f51e0a 0x162c29687990052))) (q (q (w 0x122e95681850916 0xa2c37b82231595 0x3abc27086c504ce 0x1e6401482f70d0e) (w 0x8a43348b5a89c3 0x22cc27c88b48453 0x156407481231c3a 0x3c04b88b91d06)) (q (w 0x1a4c338845d0e7e 0x3cf42d88291035a 0x13840148a630452 0x17647ff84a70e76) (w 0x14b42c587991b36 0xfd48e78d008453 0xa440c282291c1e 0x3cf42d8852d0b16)))) (q (q (q (w 0x1b12114c7990bb2 0x8a437b926f04ce 0x14b43cc802914c6 0x61639d84a7030a) (w 0x3ffc0c286251135 0x122c6cd85d90522 0x4ab42c5852d0f32 0x31ea0c2c01f1196)) (q (w 0x16140a18b0f24ae 0x16140a289ce8453 0xa44114800e8523 0x7ea0c2c01f030a) (w 0xd0433487210d26 0x3a0c33383ef07da 0x3ac07188b9161e 0x1cfc39d800f012e))) (q (q (w 0x34b43028fff0ab6 0x1f7c2ee8b2f084e 0x194c2c2852d0f32 0x7ee2c28d2c812f) (w 0xf0468086b722b1 0xa4625183bd160e 0x156c0758097050d 0x121434984c90e82)) (q (w 0x19a452c8af30e42 0xd0458780291c16 0xcf41a58c611172 0x14b42c28b850522) (w 0x7ec00781430f32 0xa4419e83490ca6 0x7ec0078143170a 0x161429687990ca6))))) (q (q (q (q (w 0xf7c6499184812f 0xa1e3cc83490d0e 0x19ec3908b130ded 0x99c1798aa30d6e) (w 0x128c2968799230a 0x33c76f889287df 0x7fc1168e0b0566 0x2e141b782910682)) (q (w 0x7ec47088af03ba 0x1e64340867b12b2 0x22e41a585850a5a 0x33e14383ef0686) (w 0x2594937869309f1 0x128c296802912c6 0x33c1ef8d2f1172 0x26e41f783430f32))) (q (q (w 0x25e04b8c930b0a 0x522067c58b0545 0x38c8a9860f244e 0x1f7c59780cf0392) (w 0x129425187990b16 0x2e4c37b4149a55a 0x28443008eaf07be 0x1e641a482f70d0e)) (q (w 0xad455a41fb8946 0x7ec69f8341045a 0x183c1e18af50232 0x1f7c59780cf0392) (w 0x25c0a492ad0b16 0x7c0c284a3094a 0x7e45f88cb0f32 0x270204bd09713c5)))) (q (q (q (w 0x9f418c41198692 0x6161c990450293 0xe0c59192051a9d 0x188c4ca8d3b072e) (w 0x1d0c4a389450c76 0x7ee2f985ed0be2 0x50c00780850801 0x2161a189e518c2)) (q (w 0xe5c1c183a71fe1 0x188c4ca80851a76 0x7ec6fb88c9118e 0xbdc34382ad0e7a) (w 0x6cc3a1814b0686 0x3ca435340858bda 0x1bfa0fdc4b10a2a 0x17c404288b70e7a))) (q (q (w 0x22fc00f88cb1566 0x21646685cd1172 0x63c52992d71f3d 0x1d0c4ca83970706) (w 0x3c4c116418f8b9a 0x3a840078e39050f 0x7e60fc8fc28547 0x1624151845b0af5)) (q (w 0x7e40a0833f1702 0x5045c091850732 0x27cc4ca42a38686 0x3db417d82ad92e2) (w 0x3d942e6861f035a 0x226c15187650686 0x233446588bf1172 0xa1c0074085810a)))))) (q (q (q (q (q (w 0x7c04288c4850f 0xd3c6e48e0a810b 0x6945bd42a38806 0x2d349138b530546) (w 0x6961a189570786 0x323c2f481ad1ed1 0x1fc2159c3431656 0x1b6c43288070d4a)) (q (w 0x1d1432f866109b6 0x1d843ae8c4f0e4e 0xacc4b589650b9a 0xe645838295168e) (w 0xddc0d2834303fe 0x2d4c46741a5873a 0x2d4a0d2c343034a 0xf0c3c792270546))) (q (q (w 0x232c04281a5119e 0x21645c8343003e 0x148c551867b0521 0x1ce404241a58786) (w 0x1ed453c40859172 0x3c5c5934291861a 0x774148834b0b12 0x23744a789371286)) (q (w 0x49f44214291991a 0xa8e2da834b0bc6 0xace081914d14f1 0xa4415188c11136) (w 0x2c1c0d28735003e 0x22fc3ca83bd1a02 0x1cdc04285b51196 0x1e5458386b50ec6)))) (q (q (q (w 0x2540e741a59196 0x2ed42db85311936 0x6941a486870736 0x7c5838d010d6a) (w 0xef44658795117e 0x6961e08ba10782 0x231c65681dd116d 0x1e542da87630d26)) (q (w 0xacc7e942919196 0x46404282911136 0x232c39a8795034a 0x32344a142919192) (w 0xd0e09b815a8547 0x1084955800301fe 0x216c42f87c51032 0x12d463f901d0d52))) (q (q (w 0x77478f8f23195a 0x16d41ec434f8c76 0x29da1b7c1dd190a 0x69408c82910696) (w 0x24d2148c8cb0f2a 0x10ec2b688430b8e 0x1d8c7b287151ade 0x12942d782a31faa)) (q (w 0x48c0a08169143e 0x35dc19e91cf0312 0x3a2c20182f31a02 0x19ec3ca87350696) (w 0x370c546840282d3 0x3dec49a43998f2a 0xfbe95988db128a 0x19c419a89f90af9))))) (q (q (q (q (w 0x1a4c6f983ef08b2 0x1e5408c87630e6e 0xe647e5867b0e6a 0xcd430643ef82d2) (w 0x19ec22c8df30ce2 0xcd62d781690732 0xcd4454873707f5 0x1cd48e783ef0b6a)) (q (w 0x5a47e587950232 0xe6629881ce866b 0x15413686b50e4a 0x1e540b483351a02) (w 0x21400f82910cf6 0x5a646588bf034a 0x215a148c67b1a49 0xc3446d89452552))) (q (q (w 0x231c1a788c8866b 0x226c159c2b3116e 0x2143a8831f1f96 0xba414884030696) (w 0x1e540d28119117e 0x22ba1a7c5b51196 0xfbe44e88ad2082 0xd3e39a834f02d1)) (q (w 0xc7c30f85f10565 0x1a4c1fe81ad0ea2 0x154148834f0ec6 0xd2c45f873504d6) (w 0x4640b482e90806 0x2144658795034a 0x746598bde8567 0x32f42e385cb0b76)))) (q (q (q (w 0x238446f8cad0c76 0x453c2e387cc87f7 0x6b404282b307f6 0x5a413580550522) (w 0x22fc39a81a50232 0x1e541a787630d26 0x46400f913f1196 0x6940b48291010a)) (q (w 0x1d8c34988bf0e6a 0xfbc4658795069e 0xa441a787630d26 0x5a417484030696) (w 0x21445f81190e6a 0x1560d288cb0f2a 0x38740af803518e1 0x253c46f81b301f6))) (q (q (w 0x5a607d83188233 0x438c86e42b383ba 0x18ec0d980fb1616 0x23721a7c2b311c2) (w 0xddc08c834f0566 0xcd208ccba1052a 0x1c74337869308b2 0x19ec37182271f96)) (q (w 0xba43ca814b0232 0x3e8c65641199742 0x77495a4227928a 0x89c39b8ef5195a) (w 0x50419e4227a00e 0xfbc1a582270567 0xaca113cba10522 0x82c11d42b38696))))))) (q (q (q (q (q (q (w 0xc0c0848c7f18f2 0x218c5e88319096a 0x227445688af03ba 0xa8c7838720866b) (w 0xfbe77a8944869f 0x253446d8bd70edd 0x1c4df894087f7 0xfbc09183fb0e6e)) (q (w 0xd3c36382b50672 0xacc0d682a31eca 0x1a4c19a834b1d16 0x7c08c8291044e) (w 0x6943ca8751117e 0x2e84174829506ee 0x1cd404288cb00aa 0x288428b81ce8233))) (q (q (w 0x4641a4839b0436 0x22fc00f80551742 0x25f202ac8cb0f2a 0x25ec889411986f2) (w 0x3bc7de41a59a42 0x1cac6d54227862a 0x3fc0778d828523 0xcd66a6900e8567)) (q (w 0x1ecc5e98a890aa1 0x45021a7c9091512 0x7745f0885701d6 0x4440868b748737) (w 0xa46148831487df 0x246c48a884d1225 0xff69828aea87f7 0x13f425082b31f5d)))) (q (q (q (w 0x187c3108f910b72 0x117637f88b88567 0x6046f781391bc5 0x1a54522448582f6) (w 0xfee1fd88a28917 0x440a252c52d1425 0x10f420c44c9a47a 0x117c33744e1957a)) (q (w 0x324c4dc44f58dc2 0x145e09188ee8a2b 0x4452291cca513c5 0x17343b045558bd6) (w 0x16b634a876a8ab3 0x4c609884450ad9 0x3afa04bcadf012d 0x295418b85af8076))) (q (q (w 0x16c618083af1ce6 0xc0419585af0651 0x39cc091857c8b5f 0x16ee09d85788b6f) (w 0x178e1959271065d 0x180618983932495 0x183657f8eeb15f9 0x1a546748e410915)) (q (w 0x18965b08b828c1f 0x171434a861d18c5 0x199e0dc83e08c3b 0x245a334c12d1185) (w 0x1d244d1466f871e 0x2ce41bb8b588d03 0x1a9620a8dc7254a 0x1aa6374860b0ef9))))) (q (q (q (q (w 0x2252362cc2f14e9 0x1a740d046e19ede 0x2142371c32b0bc6 0x171c3a946f78d9e) (w 0x1a456446ff8366 0x42b414a80b08e2b 0xcb238ec65303fe 0x3ab2300c3010c02)) (q (w 0xe245c44739881e 0x1fd46348fe48e7b 0xc04096832d0402 0x1d0640291068e7f) (w 0x1d6a3b5c7010481 0x1cfa06bc39301ae 0x1fd239fc30111d2 0x23a45c4875b98d2))) (q (q (w 0x281481147b38602 0x13ac58f47b58aea 0x4b9c6b8877d0946 0x26540cc83148f9b) (w 0x6661c7830124ba 0x33a418a854b0ec1 0x1c242578e948fbf 0x103462144af8e0a)) (q (w 0x129c2518b1e9047 0x1a5491b87de9083 0x210e10492348fbf 0x1d8a44ac3a925b5) (w 0x150c53a47138e26 0x18146b845438e66 0x1a6c79b489d9896 0x1a8441648d98d2a)))) (q (q (q (w 0x4147668a751f7a 0x1d84394874501e6 0xe54765875d1712 0x134c57348db8602) (w 0x23761ca88db0eba 0x237e03480ff02b5 0x238620488e30809 0x154a471c9c51171)) (q (w 0xed477248e58c8e 0x273486a90b10bee 0x23f63a18f871376 0x1cbc39689eb1559) (w 0x30a4383498d8206 0x344c52949978da2 0x1d0c2e2856123c6 0x281a4dcc5f30bda))) (q (q (w 0x4b224dfc4a90a4e 0x182424449c18bde 0x274472d4489894e 0x129e1ee83e30532) (w 0x10ca4e2c5b90c3d 0x41ca219c58d0226 0x273e2b0856d1e56 0x27963688c070e0d)) (q (w 0xe041818c0b044d 0x38fa4f5c74315be 0x27ac3fa8a75060a 0x2b7c4e7847313ca) (w 0x273e272805f0e86 0x27ea4f9c1ad223d 0x110c80a49f98f2a 0x281613e8b8a93f7)))))) (q (q (q (q (q (w 0x283e0d880fb13a1 0xf8c6d582710b29 0x12022cac385248a 0x15aa508c6290a0e) (w 0x455451d8ee101ba 0x47e4239847514ea 0x1fdc4f2869f2162 0x13943a186d1180e)) (q (w 0x3b9234fc06b00c2 0x21445298a138baa 0x20ca34fc4e50d3e 0xedc39991670d2a) (w 0x1eb4862880d01ba 0x49cc3fc87f504ca 0x462432b856908e6 0x14fc2fa856712e2))) (q (q (w 0x1ac03087430d3e 0x3769418a3680d7 0x22e20f6c1ed1171 0xc7445c4265873a) (w 0x43608688b8863b 0x22e2088c1111171 0xd1445c41f383e6 0xd1e1a388b8868b)) (q (w 0xd621cec30d0749 0xc341ab4359861a 0x7f618681fc86af 0x22e218dc31b1171) (w 0x2d5c45c43a595ea 0x28861868ba48d3f 0x22e2514ccc31171 0xa0c45c4a3b98c2)))) (q (q (q (w 0x291659588b88507 0x22e2531ce631171 0x3d6c45c4a8d9d42 0x2ad66ec88b89547) (w 0x3d1255ecbed1171 0x3efc45c4ac9861a 0x2b9e5c088b89597 0x22e257ad0631171)) (q (w 0x45b445c4afda2b6 0x204640888b895ff 0x22e21b3c3671171 0x43a445c48499092) (w 0x2c2667c88b8960b 0x22e21d1c30d0745 0xc3461f42cd859a 0x23ee18688fa963f))) (q (q (w 0x22e2593cf931171 0x48a445c4b2b9ae6 0xfbe1f788b8968b 0x22e25a3d2b91171) (w 0x7e445c4b4d9b7e 0x2d5e80888b883f3 0x22e2186c30d069d 0x187445c434f8c1a)) (q (w 0x187635288b88c1b 0x27dc62890471cad 0x3c82352c1b1075e 0x2ab245cc41f1412) (w 0x5c00a85510e62 0x2d662c384889413 0x125a5adc2d90485 0x14b43cc89db0aae))))) (q (q (q (q (w 0x2b246f745578392 0x2d86094910a9593 0x3f0481887d3012d 0x25e64f87430d2a) (w 0x1dc44b884df1345 0x2fdc0ad47d38e86 0x2dd68728bb296df 0x26c608589b10631)) (q (w 0x11fc0ff83370ca1 0x10340e986930e0e 0x2d6c5b8850f0482 0x1be416c8071167e) (w 0x21ea038c23108da 0x426482e433780de 0x2fe259fc301065a 0x12fc3284b5b8766))) (q (q (w 0x3dc225fc6af0e4a 0xecc59f46af81fe 0x2cfe0ed81d51492 0x42441af8c072139) (w 0x27348228fc10e0a 0x2dc63a190b11376 0x236a5bdcaf30951 0x237430d48db8b9a)) (q (w 0x236e2e688db0bde 0x23764568dc51161 0x22763c485851139 0x278a448c2db1121) (w 0x459c15284d70242 0x3512090c6951c4e 0x3b149734b7d8b0a 0x181431b8e171d76)))) (q (q (q (w 0x11647378dbc9703 0x422c74e87ac9707 0x1a748169196974b 0x16046254bb58d2a) (w 0x2f4e1a3833c978b 0x15cc1278249067d 0x1b1c24c848f0e3e 0x22dc3b784270d0e)) (q (w 0x411434983fd0952 0x9263a185e90712 0x1a541a090c112b1 0x7c4b884f9074e) (w 0x38c8da873b08da 0x340c22c8fb50bd2 0x7a127c0cf0b0a 0x93c4ae8963142a))) (q (q (w 0x10ec39b873b08da 0x33c2c28d0308b2 0xd2494c833e849f 0x7c1ca8bd911ce) (w 0x93c4b5895f12ca 0x46d439b873b08da 0x116421d80e31626 0x38e06785851a06)) (q (w 0x257c45a92371c7d 0x3f548da83951626 0x1cec236801f001e 0x25aa127c5851a5a) (w 0x93e014824f1626 0x16147eb8b0d1d75 0x116450a8962891f 0x257400f848f0876)))))))) (q (q (q (q (q (q (q (w 0x34b439d846d001e 0x123e12780290b0a 0x46d4473cae909f1 0x93c39d846d003e) (w 0x38c114424f891e 0x92446540e3849e 0x161446388c916c6 0x23342ff85e90662)) (q (w 0x148439b88bd119e 0x2c3c114860508b2 0x1cec2c291b51f6a 0x1a4c148422981c6) (w 0x3ac0078027099e 0x2a2c21391b50712 0x148406780e3117a 0x9262c28d2d0452))) (q (q (w 0x32c38b8c270f39 0x18bc3188499039a 0x7343ce8632849f 0x93c296852f184e) (w 0x9c0c3826b016e 0x156c2ff85b30042 0x3f5421787370952 0x38c19885851a5a)) (q (w 0x34b400782490452 0x92476e82290b0a 0x4ba446640278662 0x46d439b80271176) (w 0x33e067802781d6 0x9c90c88710ab5 0x16ca013c585019e 0x12a42ff857901ce)))) (q (q (q (w 0x16140678331004e 0x17742ec868e804f 0x178463d4027804e 0xb544fb40cf8bb6) (w 0x3a7c4ce856c81c7 0xca43978c4881cf 0x313c00e902e830f 0x73634a8be10b5a)) (q (w 0x8a63be83f30f09 0xd42124cead1399 0x18243be424f838a 0x121c246857487e7) (w 0x29d47c8882c890f 0x22f2246c0ff029a 0x2314247c8bb0052 0xa445d44cf919a))) (q (q (w 0x2cc407284a88b5b 0x133a072c5851106 0x1172267c3b1076a 0x18148ea45b3a5de) (w 0x2a84611930a8bbb 0xcb46ca89d28bff 0x61a347c7310a7a 0x7548d341878412)) (q (w 0x28dc26089a88e2f 0x33bc4d648838c0a 0x4fc0bc499d882a 0x23824d4c07f0b12) (w 0x12e435348e18f2a 0xe243ae8dab161b 0x2f7e67089e297af 0x40c25f0c05d0485))))) (q (q (q (q (w 0x100a5f4c49d1b22 0x2e7a174c78f05d2 0x22546194b9f8b6a 0x2fe6396868e97db) (w 0x308e15082a51491 0x1d843a386951631 0x1c1a613c75d1d96 0x2c32614c2c31846)) (q (w 0x984834909703ba 0xd2c8978a76961b 0x30fe5f1921c94ef 0x31861bf839120b9) (w 0x243a638c387122d 0x13042f24c79872a 0xe542e68ad08bcb 0x32562888f5e990b))) (q (q (w 0x241264dcf6d0c45 0x188a334cdf10cd2 0x2b3c4664cb38b9a 0x330e6498a3a997b) (w 0x33be7d78e492375 0x1b2c2248af90acd 0x381c0f445678bde 0x8d4810831695f3)) (q (w 0x63e2f8818e99f3 0x16e413b8ce517bd 0x6fc19183e30b92 0x1d0c1c489951b56) (w 0x2f7e611877084ef 0x188c96984d51da5 0x34062e6875d0e8a 0x1c12681cebb0c5d)))) (q (q (q (w 0xe14169831304fa 0x349601f8faa9a27 0x346a51fc5d3147d 0x414268dc9e31396) (w 0x208e1c481031046 0x46ba696c4f702bd 0x9c45204d3b8762 0x358e28587029a8b)) (q (w 0x374a6b9c4ff0e05 0x2afc3524d778b0e 0x40c2d746a58362 0x364640f928c9b07) (w 0x1b244f28f79217d 0x36ee0848a349b37 0x49e468881971df9 0x26e4529844704fe))) (q (q (w 0x17b42f985c523c6 0x207c6c749b98e86 0x34343b887f10e4e 0x301c14b90be9b7b) (w 0x371636b89cc9b7f 0x7a429d840f1c0d 0xf642a78553003a 0x8345244dd98206)) (q (w 0xec4c8420d876a 0x1cac7654de39492 0x37ce7c492789be3 0x1f1c3d18ead1f09) (w 0x27826fbc53b100e 0x3ada6fec553095a 0x17141c490f11586 0x1b6e36d8d8e9587)))))) (q (q (q (q (q (w 0x22e26c7c8071b21 0x42cc94748b98216 0x193e13f864e9b23 0x372a703d0191359) (w 0x3694000801508a6 0x128440387e3103e 0x114e3968e090a76 0x134e24084d31b95)) (q (w 0x238a6d2c7570aa5 0x265455e8dfb071e 0x4b42471c5d31e86 0x12ec6814dcb81fa) (w 0x340e2c286050f12 0x30ea4fac5e113e9 0x340c6dc889d0bc2 0x58e2c281629877))) (q (q (w 0x18146418a070951 0x161408f852d119e 0x30ec4674a078f2e 0x1e5c2c2811f140e) (w 0x1cdc4a04a078526 0xa4c65c81629877 0x45d265cc7970c22 0x230424880572402)) (q (w 0x14840138cb908b2 0x161459881ad098e 0x5542bd4e098f2e 0x124402b917501f6) (w 0x6b429084c71972 0x5563cb85851662 0x232c503875f1191 0x178431785e90d66)))) (q (q (q (w 0x38243cb85210b0a 0x55617e81550876 0x1d8c1bb8999073d 0x55419880ad0bc2) (w 0x1cdc9568cb90f2e 0xbf604e92ac82ab 0x131e44d83318e6e 0x105460c917b15b5)) (q (w 0x1dd42d285f88a43 0x264c607475f8ee2 0x26f44c681e50c92 0x281e08188c7082a) (w 0x7947038cd3187d 0x281a598c415131a 0x3f4c26884c70e6a 0x229a263c155117e))) (q (q (w 0xddc5c480fb1832 0x1e5c2f086b30ec6 0x10544c68648940f 0x1a4c607c8bf118e) (w 0x5543cb876313be 0x131c8b7897f06ee 0x148629088ac93bf 0x277c4528c3f8e6a)) (q (w 0x281c46081550f2e 0x148217ec73705fa 0x1e5c2f087630d72 0x1cdc453862b114a) (w 0x1aec29049df82aa 0x12a42ed87630e26 0x2294453862b13be 0x1cdc17e84c70f2e))))) (q (q (q (q (w 0x1aec607452182aa 0x16d43b186930e26 0x40c4bf83770aa6 0x1ae635c88c693bf) (w 0x192417e815513be 0x154c2da87630d26 0x1cb44bf83770f2e 0x231a4efc1030aa2)) (q (w 0x148235dc7130d76 0x1aec3b1471393be 0x131c3cb84a90bb6 0x14844bf837705fa) (w 0x178435c8762898f 0x25fc1bb8797098e 0x18fc60744c78a42 0x176c32387128bb7))) (q (q (w 0x14840aa8a93098e 0x45d419887371182 0x3d640f9831c82ab 0x131e07e8ef28663) (w 0x1a92290cba50ff1 0x2cc22edcabb185e 0x10548378a931cc2 0x1786180863b1b2a)) (q (w 0x471c193854116bd 0xeb41d485208d4b 0x5c34b8c7c8a43 0x2f7a325c64d0c96) (w 0x1eb40d246b9876a 0x6fc53341a5a33a 0x247c458895312ce 0x42041d88f8c8d77)))) (q (q (q (w 0x1b2472f8b632162 0x138a389c74314d6 0x138e8a386d50bee 0x43e23efc3890fbd) (w 0x277e1be8ca10a96 0x39e444a89b11865 0x3b22503c3010712 0x2904082819306da)) (q (w 0x265477186b91712 0x2cc61ca83010e86 0x1e825efc3af05d9 0x23ba607c1250252) (w 0x303c5608ff3006e 0x30ce19287d90fca 0x31f61da8ee322bd 0x230265ccd5f1205))) (q (q (w 0xd545004cd38b8a 0x280684b87f886ab 0x19c26afc5c71205 0x22024d7c66d135e) (w 0x4762440c9190c0a 0x1b1c6894e0788b2 0xe9c50387851196 0x30ca503c3010656)) (q (w 0x3ac6214c338602 0x28962da8a249887 0x45ac0348bf71981 0x2412660c15f02b2) (w 0x1e2704c1550052 0x15ea705c1370006 0x97445b4e0d8092 0x1e44141878084bb))))))) (q (q (q (q (q (q (w 0x174c7b342838c0a 0xa0c34f83771c2f 0x161c0c088cd1182 0x44446281c922ea) (w 0xa0e8da88c31cd2 0x39a40e48aa3001d 0x230c14188c50b0e 0x4fc0b992928507)) (q (w 0x351e0c48d469c4f 0x1eb4627924f0ff1 0x7d445b4e2f81ea 0x3ac89488c09caf) (w 0x389c4b24e5b86ee 0x22dc02b89711fda 0xaf44b8891100fa 0x1e64202840b074e))) (q (q (w 0x3e0c2f486051cb6 0x37bc09f817f15e2 0x72404e8587119a 0x488c93c4e5b9cd2) (w 0x2434442891105b2 0x3fb446442d99202 0x1f445b80571c4e 0xaf41568b789c4f)) (q (w 0x23042e982d91c4e 0x17a430288b71cb6 0x3e0c075807b00fa 0x23346f7817f15e2) (w 0x72404e85871d0e 0xa0c019813f118a 0xa0e4618e69236a 0x186c15680c11131)))) (q (q (q (w 0x39a403d85cd0c3e 0x20c44c42d9857a 0x186c15680c1001e 0x46d466982bd0c3e) (w 0x3067348aa305b2 0x17344ca8e171281 0x46d4007869f06ee 0x2a8c06085e91f06)) (q (w 0x3d8444c40c19cd2 0x17344ca82d99266 0x39a434f808306ee 0x2bd4977895e9547) (w 0x385e73489411266 0x8243fe88550db1 0x1dc437c823f05c2 0xc741d3879b03a6))) (q (q (w 0x4a441bb84010816 0x18441e78c9d132a 0x31443a182bd0ea2 0x2e470b8cd3117e) (w 0x5cc02b8e690136 0x22dc06085831546 0x334c5f882ac85c3 0x1ec02482d91cd2)) (q (w 0x3042c1816b05c2 0x3d8445f40c1857a 0x3040e2816b90fe 0x27c4286887e8183) (w 0x7140b28175117e 0x4bbc49542d9835a 0x20c007810d1022 0x17345cd88cb00f6))))) (q (q (q (q (w 0x2fc2170ce6906a2 0x3c30d843b0276 0x15e24f8c50b151e 0x102c18e877902e6) (w 0x1cac3ae83770802 0x8fc194812303a6 0x39a414b8299192e 0x328a0b9c2bd00ae)) (q (w 0x2e403d808313e2 0x2e664e8057079e 0xf3c6278f6118e9 0x2abc64d49f1993a) (w 0xb840b980b913e2 0x46d490d40b985b2 0x22dc06087510172 0x59455c85788173))) (q (q (w 0x16242e68b47035a 0x2e614188c30172 0x462c0ef903b1271 0x1d843a3827d2116) (w 0xddc97785cd0eba 0x34c08691b5059a 0x346c46040c183a6 0x1d1c13e84d50962)) (q (w 0x1d743b0861f0c46 0xddc8da85cd1eda 0x596734869f0106 0x8040b280c1001d) (w 0x22dc02b82430482 0x4fc5f8861e8183 0x1ec2e68f6d0092 0xa0c46180b90182)))) (q (q (q (w 0x2e6789800e8093 0x2bd4060d2ef1211 0x240473491b51206 0x5ce7b0888482cb) (w 0x301c46386a11471 0x17b42f9877114a6 0x8f470b8743055a 0x39a40a58b0503a6)) (q (w 0xb66086800e847b 0x1be416c921b0479 0x7145a882f10f36 0x194c34f91b50136) (w 0x8b41d392ef04ca 0x2c1c1e083c303fe 0x5940a0833f1476 0x1d4445b86111cd2))) (q (q (w 0x5cc480416580ae 0x4fc03d8047067e 0xa1a023ce6902ca 0x50419f8a3b0782) (w 0x11c045807f1176 0xa0c4618e690092 0xfbc3458d68808f 0x1be408881151656)) (q (w 0x504042817d25de 0x230c2c4846d1cd2 0x59655c85768093 0x15d20b9c26503f1) (w 0x8244c1843b0b12 0x7e645b81231192 0x222c5cb8ddd1271 0x18348998622847b)))))) (q (q (q (q (q (w 0x8f645b88cb047a 0x22ea143c99512bd 0x230c023804903f2 0x2b2c2e681ad1572) (w 0x286c46182830b12 0x11646b541f99186 0xb6433d823c85b3 0x2b2c2e681ad038a)) (q (w 0x3c08891b525de 0x39a409d813f03f2 0xa0c02380490b12 0x279c0b240499186) (w 0x44408685cd02cb 0x124517817d1eda 0xa0c4618e690b12 0x13f46884047808e))) (q (q (w 0x7e60a083a48093 0x6b40e28d590c45 0xb668da88c0847b 0x1b82170d2ef118d) (w 0x2bd446343c1955e 0xb6497783ef917e 0x45941418e69008e 0xfdc7b18784808f)) (q (w 0xcc44bb856f25da 0x5cc0f980891e22 0x39a409d813f001e 0x1bbc23342d99612) (w 0x15be3c2857d0dd6 0x15bc2bbc5e924e9 0xfa65a392ed07d2 0x7b412589770801)))) (q (q (q (w 0x1f404783e9063a 0x173473482d902ee 0x92e5849175119a 0x1bca0c4c6090311) (w 0x1e142be846108c6 0x275417183750312 0x341412941898802 0x25dc3bc83f103da)) (q (w 0xc6c1fb821c85b3 0x1f416c818925da 0x444086800f027e 0x6267348b090496) (w 0x6b410ec3c10c45 0x5860b081648497 0xf9c0f68173059a 0x16245ab81ad12ee))) (q (q (w 0x17340c481c50496 0x5967349175119a 0x2d5c0d6811102c1 0x1dfa0b0c5891cd2) (w 0x4bb41fc83f51ec6 0x4fc00781f30662 0x2540b281611c72 0x6240e2824b16ae)) (q (w 0x39a48ba88cd0b9a 0x7cc4f38d6882cb 0x254343835525de 0x6267348b570b12) (w 0x93c69a85cd0aed 0x45d446681ed0497 0x5c47c0424f82ca 0xd9c1f392fd063a))))) (q (q (q (q (w 0xd440d6861f0bd2 0xd54129867d0b9a 0xbdc0fc8e69049e 0x230c0b29175119a) (w 0x26aa0b8c283008e 0x390c0c58467077e 0xd440ba9265261a 0x1f4007813b14c6)) (q (w 0x5940c4878f02e2 0x230c0238283236a 0x5c40b9824a82e3 0x230c0b29175119a) (w 0x25020b2c283008e 0x2654553895f197e 0xddc34185cd02e3 0x4440f9833106aa))) (q (q (w 0xe5c5914173a36a 0x14ec207865f189e 0x154c79f895f12b2 0xab20bacabd0a9e) (w 0x2c5c35086d724c6 0x8f45298c4f072e 0x5d44a089391276 0x2f8a0bac5cd1cd2)) (q (w 0x327c8368033152a 0x3c2a785530e86 0x2774499892b125a 0xc74075810d02ea) (w 0x1a0c0ff817106ee 0x39a41aa82530cfa 0x230c0c4817305ee 0x11c8da85cd02ca)))) (q (q (q (w 0x2af446341718506 0x173473488bf1182 0x46d40c4817103ea 0x459414180471186) (w 0x45d40b588cc82e3 0x230c04791b50312 0x5ae0b880470506 0x5c68da85c71181)) (q (w 0x39a41988fa11c71 0x6b40e2821c82e7 0xbd40b88c9a82eb 0x102a0c4c2f50782) (w 0x3d9a0bace6902ea 0x5c40c4817506ee 0x45d446686110f36 0xddc408828682eb))) (q (q (w 0x4bbc0b088cb02e6 0x23340ba8b57168e 0x5940b5817122ea 0xa0c4618e69008e) (w 0x5860a08ae6808f 0x41520b2cdad0f09 0x3f1c023416b838a 0x486c30f4047a36a)) (q (w 0x5ce2c68fc682e3 0x17343b092df17c9 0x6262e68f0082eb 0x7d63c88b091091) (w 0x2da03ec07d116d 0xbc417380d109da 0x7e604181c504ce 0xadc05b8a210801))))))))) (q (q (q (q (q (q (q (q (w 0x31e06380d109da 0x156210ec73b1211 0x271c45d423d872a 0x3c54007813f0af6) (w 0x22dc17b82528497 0x26f44b381d303ba 0x4ba4498895d1bae 0x2552127c047035a)) (q (w 0x724023824f25d2 0x393c2bd85e913ce 0x3c5439b873b1c96 0x5f4075817f0496) (w 0x96445b424f827e 0x3724273872284b3 0x1e3c8a186df24fe 0x130438d42838cea))) (q (q (w 0xab62a48ce6850f 0x19b421d81ff2001 0xade36f812d0cd6 0x3432166c34b2065) (w 0x27bc25442d986be 0xcc60a08afc8637 0x345206ec58701b9 0x261c942835189be)) (q (w 0x133c3fb43558e56 0x283c14c887286cf 0x5641f1803507ba 0xdd607d838702be) (w 0x1c461814116b9 0x6b48da88c51182 0x226c0dc808f068e 0xf9e0da887e877f)))) (q (q (q (w 0x163495643bf877e 0x8b40298b291d8e 0xfa61a38ae715fe 0x230c00781731569) (w 0xfa40a0813d0272 0x6b40da88c510fe 0xefc44d83470372 0x6c444d41738362)) (q (w 0xfa675988c4877f 0x4ab21f8ceb11189 0x21fa1fac58d0b0e 0x20e00781b50106) (w 0x5ec6f781810272 0x1ec1f343f7835a 0x454546811b02fe 0xd1c0d683f507ee))) (q (q (w 0x6fc447407b91e6 0x704455411b90fa 0x1ec1df41c18376 0xf4c8418a5280f7) (w 0x13ec31a926d0b6a 0x38642fc43e7835a 0xfde01388c087eb 0x2d921fcc79313e9)) (q (w 0x1a44e744618e6e 0x13dc653815a88c7 0x14f4207882d24f2 0x153c2a98e191bca) (w 0x451445044e79e7e 0x16bc6f1927889db 0x15be3c68e648a93 0x22da2bbcef11389))))) (q (q (q (q (w 0x105423445af8d0e 0x19ae023889a88d3 0x2cba08dc1c10235 0x182c63b41c18b16) (w 0x1b862c28b808d0f 0xba2375c5871105 0xd1c59542e9878a 0x1bbe2c48b4c878b)) (q (w 0x2e0a3bfc78d1a5d 0x240fc479b8b12 0x20460138d2283f3 0x3c82155c7890555) (w 0xa6c6df48498216 0x1bde36886f68537 0xc8a148c3890521 0x112427143238e86))) (q (q (w 0x138e0ed91108893 0x2822441c69b1b41 0x40c75f488b8202 0x24e631d8b0a91e7) (w 0xff24c1c49f1509 0xbac45b439b8736 0xbbe17788b685d7 0x22da0f7c1ef116d)) (q (w 0xb8c45b41ed83da 0xbd617a88b685c7 0x22da17bc2f7116d 0x19e445b46838d06) (w 0x1a1634288b68cf3 0x22da33ec67d116d 0xd2445b467f8cfe 0x27167ac88b68693)))) (q (q (q (w 0x22da17cc2f9116d 0x94445b42e585ca 0x23e04788b684a3 0x22da049c093116d) (w 0x22445b4095812a 0x20604088b68113 0x22da0f9c1f3116d 0xd1445b434d869a)) (q (w 0x86e10d88b6868b 0x22da10fc21f116d 0x88c45b4225844a 0x7c60f888b68447) (w 0x22da0fbc1f7116d 0x93445b408d811a 0x88611088b6849b 0x22da1a9c353116d))) (q (q (w 0x94c45b425584aa 0x96e12d88b684a7 0x8aa12bc257116d 0x8c4116422b8462) (w 0x1a461188690845b 0x26a345c2310d15 0x8c41ab409b8462 0xd5e07e86fe8463)) (q (w 0x411237fc12515a5 0x96a38bc3930e2e 0x88c33848b785ee 0x162404a8494938f) (w 0x16bc0498cdc892b 0x40c22e81e6939f 0x193c6d38e110fc6 0x3adc2e284a1133a)))))) (q (q (q (q (q (w 0x267631f9075193e 0x275648d873b1229 0x9724eec221001d 0x29da0b6c16d02de) (w 0x308c3f9416f8786 0x8ae158822a8fe7 0x27c620a838f1d6d 0x26b475b83111c21)) (q (w 0x41ba188c4150b8a 0x40c20a8b411b4a 0x41a401d907093eb 0x77456a83711fc6) (w 0xd2419c4a0980e6 0x5349264a0f8446 0x338c89a4a1b9a16 0x479251cc243047e))) (q (q (w 0x15fc0138605028e 0x28ee1a48408828f 0xc4c63f873109b9 0x29de0c287ba89bb) (w 0xd520d2ce490349 0xcac19783070542 0x135477886bc86ab 0x294c2fe46bd8c46)) (q (w 0x24e494f4a859aca 0x14fc877886c952b 0x3cb42218d9d113e 0x4a148828354913f) (w 0x467a1aac743075e 0x204c0eb9037059e 0x2f2439484431d5a 0x4c474f856d131e)))) (q (q (q (w 0x219441687e90ad2 0x75e0969117100e 0x91c540801b0f61 0x263e7e588cc9027) (w 0x23bc000917d099a 0x3ab44fd815b1026 0x14e42af832b09ee 0x1284398872d0a82)) (q (w 0x445c41688170fd2 0xc5a266c1d7025a 0x14e607f815b002a 0x8e011824d2561) (w 0x9361a680892561 0x36ca2a0c349116d 0x12cc21148138e62 0x14b45be48b78aa2))) (q (q (w 0x46e08d815e9547 0x27f419981ef04b1 0x2c1a199c08d23be 0xd2412c833b03de) (w 0x2abe1a68fe893fb 0x1e840ac819d2049 0xdd255ac993181e 0xdd607d8387174e)) (q (w 0x40943d64ab98362 0x27142014abda3e2 0x184c4f289e29597 0x2b4e3a185c90be6) (w 0xb9617782e504d9 0x252573c5c521e1 0x2bf60bd81790462 0x2d60fb84310169))))) (q (q (q (q (w 0x2bfe04a85af092d 0x2c16111834916a5 0xd2423280510679 0x35ca584c9c7160e) (w 0x13fc79b4b0b8d96 0x13dc3d8882d1036 0x332594c06900be 0x45f2021c0d10086)) (q (w 0x1abc7708e050abe 0x346416881700e6 0x157e4a590451299 0x4b470d86591581) (w 0x3e340eb46598e5a 0x1a6c34e83830da2 0x22fc4ca8a5311fa 0xe0e45d88cd1196))) (q (q (w 0x1d9a34ec791119d 0x13347728829060e 0xe0c2ea921303ae 0x23f436886cf117e) (w 0x22ec88b88cb119a 0x230c3cb87990d3a 0x3cc59843838cd2 0x232c1ca92131712)) (q (w 0x230c46784cd919a 0x1e643cb889b008e 0xe0e45d87910706 0x19a64ca85c11425) (w 0x3fe23b3c10f21ad 0x3ac8094a138112 0xcc6f7807d0c72 0x18e609c87668067)))) (q (q (q (w 0x4b3c5718033001d 0xd2c0e4858d0c72 0x1d742da88c10067 0x1d0c56f8007072a) (w 0x1e6446583831186 0x257a3b3c797119a 0x2de444c8fe300e2 0x284c242805700e3)) (q (w 0xd2c0e481131ff2 0x16343cc879112d2 0x1f40b58070890b 0x2b8c0078a2300ae) (w 0x24cc2c68639090a 0xd2c3b3845112d2 0xe0c18f87990392 0xe0475e40718f22))) (q (q (w 0x2f3485884190e5e 0x110c9088adf16e2 0x1d0c22486c916c6 0x233446588bf1e5a) (w 0x35e4465416b9136 0x110c8aa4485939a 0x1e640b589cd117e 0x1b2446187678f2e)) (q (w 0x1e5c038869d119a 0x1b5c3b34a239192 0x288c4a4896102d6 0x1c43cb8799119a) (w 0x21d44f540718d3a 0x1a761c0800101fe 0x25c43dd83031c7d 0x1d9e3a18adf0cae))))))) (q (q (q (q (q (q (w 0x28442b2807308c5 0x7a2231c7430ac2 0xc0c834869d01a2 0x1d0c56f816b1f1a) (w 0x12843f180072426 0x226c7e588cd08c6 0x17d445f84e50df2 0x5ae111833a81a3)) (q (w 0x72c17a840900e2 0x143c57b887f0692 0x279445d83a7053a 0x34435c8c070fee) (w 0x23144148133117a 0x15742fa8f6508c6 0x23343a1889b0eca 0x1c645f84e51f96))) (q (q (w 0x2b7c702869d13c5 0x1a6c27c40d18e86 0x34632b84e501a2 0xc6437d801d0901) (w 0x29d41c48dab01fe 0x2b7c3fa87bb09ee 0x118c666876688c7 0x127488b81d70256)) (q (w 0x195c4b88f4101a2 0x1d0c27280711376 0x3f2c44d88cd117e 0x88c59d90fa80e3) (w 0x2b8c03e800e81a3 0x2694509863903af 0x19a2231c58d069a 0xe2417683230756)))) (q (q (q (w 0x23044628463117a 0x3447b28fcb119a 0x13942ae8765069a 0x9042228e9888c7) (w 0xb5c34d841900d6 0x36ac1918dcd0756 0x22f43a1838905da 0x2312035cfcb119a)) (q (w 0x26542da80331d82 0xe54466874315be 0x1ac7e588cd1182 0x22ea019c31f08c6) (w 0xcc37c8fcb099a 0x232445f800700e2 0x48c1a58b868067 0x2bec45e8663090a))) (q (q (w 0x233445f84430e26 0x194c03886f91f96 0x22ea035c0330d92 0x1b247e588cd11fa) (w 0x7a2019c06b0066 0x41a418a806b8032 0x1f6c3f883810606 0x7de0fb825480e3)) (q (w 0x50419c8e4f1bc1 0x2de13580b68833 0x93a135c6950735 0x51419c446380fa) (w 0xe1485144858442 0x13ac31291ec899b 0x11647ce86770de2 0x408401d910289cb))))) (q (q (q (q (w 0x3edc4f6815b060a 0x143e56a807303ba 0x189601c803d02b5 0xff2334c3c31475) (w 0xf24116469d8712 0x3c7899295067a 0x5f4045809500fe 0x48c560407f8282)) (q (w 0x1a1c6d1831a8793 0x1c6438883f28637 0x1bee1118aae8de3 0x10ec0919225120d) (w 0x182c4c08e431ba6 0x22ac4a884890952 0x3e0411647119286 0xe5439b89548e27))) (q (q (w 0x1d9e1d38cfc8e33 0x1e1247ec3871f99 0x3124363872f196e 0x4524c0c20911ee) (w 0x183c59b80eb1532 0x74c15e8252822b 0x288e04490ca93db 0x28ee09e822122e5)) (q (w 0x2a665c480eb0c1d 0x241c595c73b129e 0x1cdc0be89550282 0x1c664a987191776) (w 0x2e2448381410b51 0x24dc0848955072a 0x11649504b2f808e 0xf0c6614b318cfe)))) (q (q (q (w 0x2b1e47c8ac69677 0x350a5a0c69509f1 0x46048f385e903fe 0x376c1274b478d92) (w 0x118a127c34b0012 0x7f2231c00913ae 0x96c12c82eb13fa 0x42da4fec67f0446)) (q (w 0x139241bca0b106e 0x8c40884b4d9e26 0x3242118c17902fe 0x2b8a5abc209206a) (w 0x7cc18e4ae39ff6 0x1147064b5d8222 0x936111824c96f3 0x4a5419e82b10459))) (q (q (w 0x32344aa42b18286 0x97415482589703 0x2e0e2568c6c8553 0x2e1e111867d04b5) (w 0xb0c8fc82a1149d 0x7e605281f8972f 0x2e6e00e801b1379 0x1a5490690971459)) (q (w 0x2e241c084e2974f 0xe0487c4bc9937a 0x15ac26c85689893 0x41a492a84a08ad7) (w 0x1092428c8510d36 0x4e42d44c7f902e 0xc8619086a4991b 0xb2c68f85fb20d5)))))) (q (q (q (q (q (w 0x88c33c86708d4b 0x326e1d88dc4992f 0x1600280ef10e5 0x26844dd90c91db5) (w 0x1d0c31d8b230ee2 0x112e2f8844a9947 0x31d265bc06d098d 0x422c527823f00b6)) (q (w 0xe441bf911d01e6 0x448c0ee8fb71932 0x8b211fc3012256 0xbcc7469185009e) (w 0xf0c20182e905ee 0x4bb410d8b26809f 0x171c53c422d84ca 0x13a593c1dd0212))) (q (q (w 0x119c768404f8692 0x32fe304927d0282 0x2c9c33e82e516f5 0x45d478d86df078e) (w 0xa1a5bdc737122a 0xe8c59387630cfa 0x24545bd83cb0d66 0xfcc78d8c831236)) (q (w 0xa1e8ba87370dbe 0xdfc53a87f30fe9 0x21240f18a35204a 0x42431d8301137a) (w 0xf2e0f689768747 0x34d402286b10871 0x279c25486091da2 0x1c34385800d0012)))) (q (q (q (w 0xf0c1a48484808b 0x7f614481fc8873 0x1c8a144c3f30951 0x8a2242c6e52506) (w 0x271452286e50c16 0x2b2c1e5831c8dcb 0xf24511470b938a 0x3c54129800f03fe)) (q (w 0x2c9c13a43c98b06 0x19f410f864084eb 0x1c361048a9e8c83 0x180c22f85870ae9) (w 0x246c0aa87d68c07 0x1fce014890a8faf 0x481c424c72d194d 0x288e6ec854f24f2))) (q (q (w 0x2a7e0aa80291201 0x24540aa80291205 0x2f1c2618e9096f7 0x35dc08f862f0952) (w 0x3cec3568587013a 0x4762261c6050d52 0xb92067cd03019e 0x18be38d87210d1a)) (q (w 0x2424349909b20dd 0x24044508735061a 0xe446fd8a228d53 0x49e2511c0fd146a) (w 0x56c424c54f1092 0xe446ec4bc780e6 0x2e42661ca351bf6 0x161c5ac856f179e))))) (q (q (q (q (w 0x1ac417787248adf 0xe1c6dd42ef8d06 0x147628e88408e4b 0x2e463028fcf1cfd) (w 0x2f3e43b8e5d001d 0x32fc2bc81670551 0x3a0c676842b0bce 0x2bfc04a845b13ce)) (q (w 0x14b42c286050b5e 0x47dc44f442ba57e 0x31546c58d3908fe 0x33c22f3c63b0886) (w 0x8404c4cbf81fa 0x4be437584a88043 0xd3e0e5834e8133 0x399c29a81f91a65))) (q (q (w 0x3742c38a370dd6 0x37404c45358c0a 0x275c0e4840a8133 0x33364eb8ee8946f) (w 0x1bac06e8b590951 0x258c28c88ae81bb 0x334e0918f748dd7 0x8248b0832f0876)) (q (w 0x2bcc7164cdd8c0a 0x361c33e82f71976 0x18146434ce78dbe 0x343635b87209a0b) (w 0x18e41a58a1303ad 0x18ba0ebc58d0392 0x1a0c147828d2332 0x102415c83bd160e)))) (q (q (q (w 0x225c0e5853316a2 0xae617b8349066e 0x1cc429f86af1c09 0x12fc25443bd92da) (w 0x9545068ccc897f 0xbdc4eb8a3703ae 0x176475d462f8cfa 0x21a42c586370c66)) (q (w 0xfb412a41c18382 0xa2c0228b11045e 0x3ad43028d3507be 0x1c8c3738deb1c1e) (w 0x1162d7852d05ee 0x1f603e8089001d 0x7be19f81ef13b9 0x3a3a145c41523fd))) (q (q (w 0x6fc1ba43df8f5a 0x8840a2833e87db 0xa1412e4145868a 0x298c007808916ba) (w 0x7b497786890316 0xd4c198814504d2 0x9a613990ce8443 0x1f62142cc2f07bd)) (q (w 0x228a192c325156a 0x108c83a43318f46 0xe3c35e43df8202 0x18e62e286338c3e) (w 0x1af68699175119a 0x27760f487dd10b9 0x4bca35ec1b90d79 0x2a5498349d193a2)))))))) (q (q (q (q (q (q (q (w 0x41d481880f10202 0x167e2cf90f2941b 0x20a41d4901b1f89 0xc0480b859f13c6) (w 0x23b46c689e294c7 0x48c42bb83a917da 0x364c1c48e9b0b2a 0x1cf491c80190602)) (q (w 0x1af635e88c091db 0x1ffc403917700e1 0x16542bb829905be 0x6fc1c490a714ce) (w 0x231435e88bc80e3 0xf740a091308d7b 0x17741d3923b035a 0x1e248fd86ad1b72))) (q (q (w 0x6b48c745dd8b0e 0x18146bb890e956b 0x230c2eec5dd17db 0x1ed268ac6bd000e) (w 0x346e2c386050f12 0x3452691c2931199 0x346c4904d159c6a 0x345635e8d1516d2)) (q (w 0x3452697c34d2019 0xe9c8e54d159e86 0x34ce48788a10d5a 0x334e21d8cd302b1) (w 0x3a1269ccab91165 0x34e435683a7077e 0x22a26a1c6bd1a2a 0x34540038d431572)))) (q (q (q (w 0x21846f28bd69a87 0x7a43ec87e3100a 0xc642e7827d0e5e 0x2a6c1488755062a) (w 0x44044d8889b0206 0x27d446e47558712 0xe243aa863f082a 0xb1c36987068eab)) (q (w 0x1f6440287ab09fe 0xa4418c827d03d2 0x371c87681030232 0xe248808961115e) (w 0x350c1c489b10eaa 0x24e407046d39a2a 0x1fa43eb8bbf19a6 0x20b42508735035a))) (q (q (w 0x16d42e885bf0c6a 0x36e426884eb1446 0x2474302878923f6 0x379457c40e18206) (w 0xc64395872f15be 0x43b44d89101062a 0x2c2c3ab8f3e8c6b 0x295c32f47559bca)) (q (w 0x1c0c14b92d508de 0x1d5c4e58e95095e 0xe4c3aa8dd90b7a 0x42848768c490c6a) (w 0x228c08180e11242 0x1b4c5b4891d123e 0x1772070c6bd1a2a 0x1c49389131c6a))))) (q (q (q (q (w 0x11bc8e588a488df 0x24c435683a71226 0x3847a18007124e 0x346c46640e18d7a) (w 0x25745db8dca88df 0x11bc0cf917525de 0x67e07086bd1a46 0x6040bd80891439)) (q (w 0xb6c894919101d6 0xe3c1a98587000e 0x1af40cf80e11196 0x364c6ca8e2e81c3) (w 0x41e083872b0e4e 0x4162237d1211135 0x2aec2fd87f523e2 0x34b2257c3ad07a6))) (q (q (w 0x2aec3fc87f523e2 0xe3c23745dd832a 0x386241819f01c2 0x3f44c9875524f1) (w 0x38445e419f8ba6 0x26fa070c8c1117e 0x34cc687858716b2 0x35da237c605121e)) (q (w 0x329c7f946358c0a 0x7a43ec87a100be 0xc5418c872f060a 0x18d444d810320de) (w 0x23243bf826f1362 0x1b4c71a846e8da7 0x230c45f86bd01c2 0x3cec3b1446f800e)))) (q (q (q (w 0x1ad63c68c830d6a 0x12a413683731cd5 0x320c1fc86b50dce 0x2334136c6ad1b72) (w 0x384237837386ee 0x2f5a237cd230d7a 0x3d0c23746b593ba 0x2eac894446fa2ca)) (q (w 0x47840d68ed48da7 0x1e0428e83a70952 0x3843c6858716b2 0x11bc3a886bd0c0a) (w 0x448423740e19136 0x120c237838f01c2 0xa847d540e19182 0x38607088bc88df))) (q (q (w 0xb3228ec2eb1bd1 0x3c2c1e186f3056a 0x38446688bb0e1e 0x36546f28a2a8d7b) (w 0x1cb429e853b0aa6 0x232c52d85c70212 0x22fc0238301118a 0x1af646480e10d7a)) (q (w 0x1af4387cf43008d 0x6cc6f346bd81c2 0x1f5e44d88cd0f86 0x1af407088bb118a) (w 0x26fe3d188c491bb 0x237635e88dd1136 0x1a2412e82eb1a8d 0x50c0f9869f0436)))))) (q (q (q (q (q (w 0xe9459d8b5325de 0x15d21d2c349045a 0x139c0a9847f0876 0x142c7b98a610bd2) (w 0x139e44d88cb0b8a 0x23120cfc19f2241 0x23242cc88bf09ce 0x5ba273c6bd11ba)) (q (w 0x357c90d86899df6 0x3844484469f8f1e 0x5bc48781090e6a 0x233235ec78f008e) (w 0x139c34f86bd1df6 0x1a24483469f81c2 0x240235ec78f12aa 0x1a7c3c789310d12))) (q (q (w 0x1a2627380e10d7a 0x1cd42e383a3118d 0x100c1d38de3119a 0x319a34fc78f0c56) (w 0x102c0d6869f1f72 0xe8a34fc78f0c56 0x1cd44fc894f0b6a 0x378c34f895112aa)) (q (w 0x102c1d38977038a 0x11c344862b0806 0x139c3c782f713ae 0x7bc12e468981c2) (w 0x1c3c070469f9726 0x3bec02746898d12 0x1e3c45988a1009f 0x22ec02788cc8d7b)))) (q (q (q (w 0x30fc459404f8f1e 0x17840c8470f8f1e 0x13c46491650e1e 0x4bbc456404f917e) (w 0xf0c17789088bc3 0x17a427d878112ee 0x6cc3c78d1917fe 0x3d0c4e28af50bc2)) (q (w 0x134434184be85df 0x2a4c6ec88c703a6 0xc0476583111136 0x17143c7848905ee) (w 0x1a242cc804f05de 0x12fa387c0e109ce 0x22b437286831cae 0x1e8c244878f05ee))) (q (q (w 0xbbc38789c515ea 0x139c3448599009e 0x13e46288bf01c2 0x30f4177c6ad1199) (w 0x139e7a184bf8eca 0x6bc0ab87551091 0x36d403791210ba6 0xe920abc90d110a)) (q (w 0x55c45043a5a5f2 0xd3c25f83a51216 0x1e4404c84e7138a 0xc96192897e82af) (w 0x23321d2d1a50aa5 0x42842f044bf82aa 0x12fc97588b1115e 0x13c3c8809902ae))))) (q (q (q (q (w 0x83c6d844e781c2 0x313c6c2819f25b2 0x2a8425a9121072e 0x83e2e980fd0aa6) (w 0x437c10781af1125 0xd3c27380fd168a 0x55c25f92eb138a 0x38402787910c0a)) (q (w 0x3d0c35e4157917e 0xae615c890e841f 0xae2136cefb04d9 0x9b43c8820f1e86) (w 0x38402780dd02ae 0x37497588cc81bb 0x384027815704da 0x4bf4010825281bb))) (q (q (w 0xd3c201870b173a 0x2714647826503da 0x38417b8791008e 0x8406e88be8043) (w 0x13c30281571a6a 0x3eb2010c8c101c2 0x13e20082bd171a 0x3765cd89d917cd)) (q (w 0x16e42e487571811 0x2304010848281c3 0xc0476585fe8043 0x7b671a88bc82af) (w 0x22f2136c12315dd 0x56215cc8c521a6 0x3d0c5f64403a602 0xae471a80cf09cf)))) (q (q (q (w 0x10c462140cf8042 0x3c342808d016a 0x1f7c6bd8fb5115a 0x2d645888a11166) (w 0x191c2118d4903d1 0xc645f985cf04fa 0xe2454d82911362 0x2d446685ff8206)) (q (w 0x22742c2860508da 0x226c72688cc816b 0x3cea05ac89d016a 0x3d0c45946839906) (w 0x1a242ff8d388d13 0x1e34712868308da 0x306439e45ff8c0a 0x2d62ff80b48d7b))) (q (q (w 0x1e3471286831a71 0x33c05a45ff8c0a 0x2d645e80210572 0x14b431b88410855) (w 0x1e3471286830b0a 0x2d446040cf8c0a 0xea4169905a816b 0xc0487e8f0d1712)) (q (w 0xb4e0df92a7032a 0x10ae6248db10521 0x120a31bc86d0db5 0xeea05ac8c1016a) (w 0x1a0e6248315238a 0x1b6e46680b522e9 0x44a43b0801b1765 0x13545d58eb72202))))))) (q (q (q (q (w 0x241c65c861f0c46 0x1fa372c1ad0ea2 0x1bbc3728145151a 0x1b96236858906a6) (w 0x3c40808a950181 0x2ffc68c84d51bfa 0x22844838cb9037e 0x1ec31c40c18ea2)) (q (w 0x18e61c791208203 0x1b9406081011189 0x30605a80210db6 0x242c8ba810112c5) (w 0x30605a80c112a2 0x4ec15481f3001d 0x40ea372c353027e 0x1b940be80eb1756))) (q (q (w 0x1d4404a858906a6 0x37f450685fc8e1f 0x346426a8ca51c26 0x1c3c45084ed037e) (w 0x1c23689071972 0xf14016470f8ea2 0x2542c492ef00fe 0x3c494e43c5868a)) (q (w 0x37f46c489391b4e 0x187c26a889b118e 0x1ec2e292ef0c46 0x16bc38783c5118a) (w 0x843b286db1196 0x22f446480c1016a 0xf163d1889a8183 0xd4c37781ad0c65)))) (q (q (w 0x32846b346338b8a 0x18cc23683e90b8a 0x7441a92968e1f 0x14a23aac63b181a) (w 0x79c0df87dd032a 0x293400e838d115e 0x318c34a87610eaa 0x171465086330e1e)) (w 0x2d401086db118a 0x6338182 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,18135842856281024625795076),(3,712789),(15,1013416031312281672),(16,1148544363045388328),(17,64986515060305552884154408),(18,8117540287059971874949),(19,123709488275657),(20,139103321989303),(21,990910679572848773),(22,574473094970082794893888102536),(25,900789752046477365),(33,7674638256168252833927),(34,348491517758024483265260529258380429369384),(35,12953264180),(36,2271899776764275864466550958923820),(37,13825794191),(38,126457260597391),(39,42373645538478490197035969347823870025),(42,9372085506265330876488),(53,10773348923201055662101),(56,20771459319059886849321321115104256016),(59,21761550277852453192908804),(61,100609676443681),(62,84122438541352),(63,631414709962808406561548083348),(64,110510113611816),(65,5645361287426258509857),(66,869295340913229876),(68,84121834528808),(70,110510113595432),(71,84122371432488),(73,110510650499112),(74,110511187370024),(75,4686036006804833083445),(76,633902377990588240362607222937),(77,7379346223155702169641),(78,1139534415212847257),(79,9445867996554876018889),(85,42374010715946587046437488984683856004),(86,76472860093845647872565441),(88,9372026980913873535142),(89,14294392853),(90,9408875422067284418600),(91,113262248190086),(92,8523364146484884848772),(96,5172583969057026186272611389325352),(97,68010047270111171421732997),(98,105561438289972),(99,41874596827893487865555931572860928053),(100,62871743399174749788635270),(103,5172611205551648142463878906978344),(104,69822255308792517060386856),(107,563017027187785773),(108,1751951388109856789),(110,4169401049958079438853),(112,2535581006038756241241284419207212),(113,4685765758937326682129),(114,77380587521269540593410208),(115,70126220505419381507285014),(118,27203708975707365537128454),(124,572010483352526873),(128,6752071334263135936564),(131,2535605767862077854311389273186325),(134,84122639949876),(136,84122639835188),(138,65289853261284845751672892),(139,1062977070776754213),(140,382841706414252057),(141,67705454357171723634376712),(142,55531042119757),(143,9445872500154771898583),(144,2535581005434034950906802281480233),(152,423386198628032519),(153,14905541237437054328885),(154,84023517582450822507331602),(162,968374534258720808),(163,5172583969359257645680422563233926),(164,490925348289355796),(170,139103321989175),(171,309518863138878033458666840084),(176,968374536943902772),(177,9445872500154503340192),(178,77077507502615598076510342),(180,32988905898009),(181,1040435979876753448),(182,70124191530241297738801192),(183,633902378027481710916028260505),(184,1135023660840239136),(185,9408875406115842981921),(186,4612194978517433679918),(194,572025875709927444),(195,463909248687333417),(196,572025878663061536),(199,69827377766487),(200,1015908),(202,508942495712141344),(204,572025876515315765),(207,37783101291035315830972441),(208,68726725247027),(210,314463066513378650913555816466),(224,9445881507353623863456),(225,9298194932881452474438),(230,309519165702405844644403707944),(235,8301994206005082398760),(246,105558820970549),(247,55617339989817375044288552),(248,125905692565544),(249,90718635196456),(250,77077507516122547593936948),(251,70126146975193350708174888),(252,869289846107152517),(253,277331515718223329419927584784),(254,1026924629963341877),(262,571987392802971655),(263,42374030995869427851645387711673860120),(265,38388006963242141405921340),(268,88859811120687052333850660),(269,100617059360808),(270,117110202990646),(271,127005338427432),(272,42374010713467382311155293366526574632),(273,127005875298344),(274,127004801294376),(275,247606143699950350403966803974),(276,1148548761762930849),(277,860287595594170409),(278,869298644212678696),(280,4381475898375874837300597534793769),(286,68726725287989),(287,4132525571261367492649),(290,722987208043732522256977526788),(291,391853303446970375),(292,314474552969038610054706028588),(293,534855084593230286928034693174),(294,69823399006939383589814312),(295,65289927318514506325500039),(296,128105521225768),(297,6789194543930004275240),(298,8560118009300832780328),(299,8560081975006121230376),(300,8560118003803140194344),(301,8560118009300832550952),(302,8560118009300698333224),(306,106115557072948),(308,62127776178221),(309,65289853135177458309832745),(310,373889023844109959390608637956),(314,76776124165537134694277161),(315,4686035998006323879961),(317,1157557610485874752),(320,1207024624592855044),(321,77077913371533560258298049),(322,2292073236158125441925010654543876),(323,348491518001453017426631343840412144771136),(324,9445881514500583702732),(325,454910296508080181),(328,563009331411722260),(329,2072790),(333,69825900978223),(335,30239925592079),(337,139103255052384),(339,38387453335714109019439118),(340,574473698252265853157117050920),(341,9408979020804251197601),(342,309517956776590751757066608661),(343,1044962119425335471),(344,69521167556555819269013545),(345,2535541389237046989971260516335641),(347,77077913376038250873282585),(348,123158187909173),(349,16040190086),(352,216195324652478471),(358,7932969250889076621465),(361,279805582297312136092923109401),(364,69826370838587),(365,68727060570129),(368,819252),(369,106114751782952),(370,132503634845736),(371,7121222419309793493125),(372,9408924951217557668015),(373,106114751766568),(374,4686036000755103023157),(375,1148541614467563644),(378,106114751537192),(379,132504104607784),(380,132503030603816),(382,9335137992515239993397),(383,77379554458557169306640404),(389,69827377356839),(390,564561110920413586165705654325),(392,4612140935321771122741),(397,631419546256450246475001675912),(398,846777896022474804),(400,2089303612808252278287980057387012),(401,572025876515356719),(402,2028451432236771145569320629862404),(408,7084234324779846860855),(409,42373848456665525965448584906792804392),(410,314470925711986937148620578848),(411,40135731388433),(417,688320655740154108318809391110),(418,101717106917416),(419,101717107744820),(420,106115288719400),(422,101717107744808),(423,77380661308229890432180276),(424,33854018585813373099032620),(425,101715093651496),(426,314474553042879642188718202902),(427,55531847458841),(428,864792845495762997),(429,4612172462717045055541),(432,33539064520726),(433,722987208043732520057752944644),(434,51132458672198),(435,4686031508153813434415),(437,140200484135007),(438,571990141984759834),(439,633901768398830464041117491220),(440,3726571094802340061209),(441,9408924968811555160125),(442,35737684934681),(449,9482639881464035418294),(460,8892339564756990173336),(461,65289853135174709530763305),(462,1135011022429847605),(463,139101174472756),(464,572019281593229374),(465,31133566511757489231798278),(466,3136252767545411772436),(477,4648863265240792809516),(478,2089320948200522316165638569402393),(479,10201079841),(480,1080973871396167761),(482,83569393967159),(484,292678229979794023500957958566930932998184),(485,9408708777334387671080),(486,1144019321397625006),(492,414377898519330841),(495,6571810226819465743062533304164373),(498,90718098333721),(499,5192853998652575074272923622055969),(500,123155503390753),(501,77380144848955216427032752),(502,53330676457497),(503,68916151244394404202061876),(504,123154966519841),(505,1153061708313092311),(506,105784551419031454325784596),(507,123709488177236),(508,1139543211977056444),(509,564564738362135384879714967593),(510,65289853135170858488602665),(513,14646962521644095184916),(521,314474553005990649944881946668),(524,569517707998534892515566739609),(526,572019282331172911),(532,8892371100951109099721),(533,2535578529251208416403032958664724),(534,8707908163812835532964),(537,1013427027905290373),(538,139652204838999),(539,66498890031623331374071940),(540,9408807857626910089256),(548,572025879065714767),(549,4685936918815997894663),(552,139652339761278),(553,138851988951687378464763212895256414945320),(558,8412152194057900466201),(560,139102583701558),(561,65289927318514504312086568),(564,633901772789227628772362461209),(567,33549831559837081724575750),(573,1148545463832207567),(577,1753173),(578,633902378027490730761478856880),(579,584376917737195180433704517769),(580,9408875425917187055816),(581,563012082606768164),(582,16118796218247631296296920847959080966),(583,139103320932406),(586,70125630542932577147363368),(592,224306412503116),(594,5192893615759762727192692924874888),(595,222852783929048800919285923860),(599,1724185575203496784798129922080793),(605,1148557008301678808),(606,4169419074803425943564),(607,123708011151415),(609,77380661434351573471518873),(610,7859218300090709098629),(611,46730922041352),(612,138847336004556071919163742092154506379268),(614,508942496181952557),(615,572025328839942191),(617,3726625152293264719880),(622,2048738796925900810285083424792612),(624,95044101807844200755873942023685154646499299877568556),(625,215419098289421144135301373970),(626,628946084029577262529404018834),(627,631425590664182853044086947893),(630,55011733039563781911879734),(631,1040455223477985487),(633,4685909895568832258101),(634,8892375605649576943782),(635,1787969185918369801),(636,69827377856565),(647,250085952824341857444951171092),(650,8523368657784315240580),(651,88861619117782906542817286),(652,68723168157721),(653,132505782591689),(654,633902376256405123707021033512),(655,19647332212725034982252566),(656,1480776852314290057359377903534084),(657,309512213788597724866498904108),(660,14610384306913283522592),(666,633902377990565716865905598617),(668,238718269719232517),(672,72846340790326953545629736),(673,119990389043708725337047044),(674,14351972260597132320786),(676,1866194634915262452093659770167320),(682,53332421566486),(683,4888617852787141735421440280436872),(684,68726725287996),(687,9372081014205542219836),(688,572025877320769606),(691,508963389251969103),(693,47834259382294),(695,631422266302691426389590605977),(696,9445818439364641030196),(699,563003285842657312),(713,72846340893926240267346056),(714,562985691106353184),(719,53882311630898),(720,382836208453361669),(724,1148524020133732502),(725,4612109407376003186714),(726,139103321989174),(727,132506789158952),(728,314462765019847561098163421208),(729,436896446344929305),(731,67103315980346163873636405),(733,999917878961709203),(749,38386088290167302222250009),(750,18777069626037140017056602823397154834),(752,83569595023384),(753,2287643987311497232388),(754,1135030266232520913),(755,2555893128923655251886275522117657),(765,1819489987813892140),(766,4649007398023202455628),(767,5172611204040121869980732947439669),(768,309501634506904309066553769988),(769,1040455223410811033),(771,1148557008704381135),(774,455606669324540663159470071860),(775,65289853238766847614820412),(782,55615199897253658359308340),(786,39034340671495),(787,3726656680787848798228),(788,68727664648261),(789,103909553528885),(790,88255274455431388676268036),(791,42540448193913558160839751870822162472),(793,42373807874515158517945247896596652072),(794,1148541614467506329),(795,67797240162556243585988085001572909102),(796,68725181521945),(798,213861857525859),(800,132506654728232),(801,4501496501875354517541),(805,2292162378722356362563332591394822),(807,55529901105197),(811,69827377741871),(812,3800475183379724541977),(819,53330676531248),(820,77380661164109204261437480),(821,12952436760),(823,963875881762865213),(825,116551789518869),(828,128108608659496),(830,132506789404712),(831,128108608430120),(832,38387933104204405648506956),(833,2555893126202096233561735108591636),(834,128108474212392),(835,9408879927867479810249),(836,1134990674685763608),(837,1080992019110461481),(838,1049465172316979241),(839,2089330851418863430236513182613508),(840,1080992018976014377),(846,65289853135170858824146985),(847,5172588908726744377874029592248360),(850,14905261975772955222054),(852,5192923322693005627122384485400629),(854,1148557008301646014),(855,238718270792998917),(858,20771662165439750361644698742741573636),(860,572024226576769071),(861,623994323614014656020375576624),(862,5608373195094731710517),(863,9445872497405053116589),(864,7932969247590541787283),(865,436899746289295377),(866,14646994047940528488452),(873,76169041813561155311288340),(878,38085258954455229361668140),(880,9445881507353758081184),(881,309519165370229344977742381060),(882,4706088545451736921545129555558440),(885,9298194924633638494261),(887,7933005276386017091636),(888,9408924965513020973233),(891,38388006967750691788636218),(893,1040449723704746024),(895,247727118711201811),(901,633902376256405119307027480616),(902,495452588020785193),(904,42373807874515460454288265825774542872),(905,69521425955105633276846121),(906,328791912003870725),(907,4686035973815725793288),(908,326708295009515755557023440246645673689141),(910,5152326320672601464858069680054278),(914,50583239663669),(924,2576088874563385199977861585756204),(926,562985691240636436),(927,309511306651407560689439809561),(928,30226466282644251840389124),(934,123314603001751481291939888),(935,37480722248671019093499948),(937,30528956027997583424299028),(941,143617669242685874627529613333),(943,105785695184723516353790014),(947,77078319199900433626169407),(949,4169455097550714748936),(955,47832446869511),(959,9408924968811555643564),(963,1157564208629399648),(973,8523364150336397279385),(976,213856219611140),(977,53332018651161),(978,216055242866692),(979,1787951593732325385),(980,29319956398883712532529156),(981,213858904293420),(982,222652312633348),(983,3318039),(984,224851335888900),(985,309503145848709327832360493081),(986,77380661330763833635692744),(987,255041945181172799619350069264),(988,3350793),(989,2361467000100808409132),(990,3318029),(991,3350797),(992,3186959),(993,1148557008100139191),(994,3186967),(996,3252503),(997,391853304319385607),(998,5192928284126045281299337727115476),(999,3350807),(1001,38388006891177951707627582),(1002,3350811),(1003,77076142267887364789248085),(1005,3219749),(1006,3252517),(1007,4612194980716322758709),(1009,3350821),(1010,3186983),(1012,3252519),(1013,3285287),(1015,3350823),(1016,216057927548972),(1017,9335088452919339302966),(1018,217707194990636),(1019,572024230469156911),(1020,222105241501740),(1021,224854020571180),(1025,167681563672652),(1026,213861052039244),(1027,216060075294796),(1028,220458121805900),(1032,626470506219336878835113705648),(1033,247613700187312731283102154756),(1035,3252549),(1036,3318085),(1038,3187015),(1040,3252551),(1041,70126146709430938135601177),(1042,3318087),(1044,222657145061452),(1045,14942268070955837972498),(1046,217709342736460),(1047,14757823148216879308818),(1048,15052948535398095282194),(1049,218259904036963),(1050,508963389318815791),(1051,65289927034751441219412030),(1052,3318097),(1054,224307217989731),(1055,216060880781411),(1057,4169428067157797052452),(1061,3318111),(1062,3726625148993387438105),(1064,20771479616322655425964912011175411718),(1065,1148550411634647206),(1066,3187055),(1067,486444288650321940),(1068,4612194980715181809705),(1073,454900949786730537),(1076,140202833862860),(1077,279805279438555332391464910852),(1079,8892371098750474723463),(1080,959377234770149510),(1081,18135842856281024290144260),(1082,18135842856281025699545094),(1083,8892362091551219982469),(1084,35737685065760),(1085,29138735996936),(1088,77077544364574144218267712),(1089,802222928558244474498472001585),(1093,382835107062423557),(1096,8412363884684957745217),(1098,1751935993403334700),(1102,77078356133924276428005577),(1103,20937612818534210665140840690178269188),(1115,802215372033894032627111985156),(1116,55531041890309),(1128,2398355985746165424149),(1129,1148550411634647175),(1130,62129655373872),(1131,172880058983147226134990868334546285281284),(1132,802222928558244474498941788230),(1133,4612122915423690072104),(1135,328791911534084101),(1136,9335137974922853679264),(1137,4686036000206689476648),(1138,4021845122214286106644),(1139,1026890542418370613),(1140,562979093835259945),(1141,9298113886226611609650),(1142,2535556245423696234383770617446432),(1143,88859811125191751070040070),(1144,10810246937490304999433),(1145,25995041347460474903633926),(1146,68725987065873),(1147,495452588557656105),(1148,9408839381171007447110),(1149,9297843628468399939605),(1150,68725181521973),(1180,463926289104052231),(1206,463922444504809545),(1207,140202699579596),(1208,69827377741886),(1209,572019282331312175),(1210,563009333223923780),(1211,140200686117036),(1212,69825297276990),(1213,1819489987679658030),(1214,382838957635182617),(1215,382838957366747161),(1216,9408839333338694475817),(1217,314474553042879636692636508204),(1218,463922444504735766),(1219,69825297104947),(1220,21103522817663573781386730943262277636),(1221,572024230469492798),(1222,454917993894682649),(1223,1015895),(1224,34088551882774),(1225,328793011045695495),(1226,69827377725500),(1227,572019281391910959),(1228,32989040255001),(1229,35737819324441),(1230,2535551293664018798293225742827545),(1231,118478530806414892184436742),(1232,60480052568134),(1233,3542202753600629358668),(1234,106113677860960),(1235,534845713204365852970920181800),(1236,7933005263191407755399),(1237,1153061708514517182),(1238,454914145604149284),(1239,77077581330131986209357958),(1240,46733271146501),(1241,833201119059836952),(1242,1040457422434017446),(1243,10847144930335655264275),(1244,2576175538527306917812122180821065),(1245,69827377872990),(1246,30240126828564),(1247,123151007014937),(1248,436896997912944672),(1249,53332018757657),(1250,106115287646248),(1251,1044962120432017448),(1252,237713202851774116047855476780),(1253,37782363340203724858834988),(1254,69827377872958),(1255,8892235975917911023656),(1256,1148576860777745168995188323105316881930813444),(1257,3172948079714691497988),(1258,105559827841088),(1259,106115288473640),(1261,77380144799410671112683673),(1263,4612068862333228113973),(1264,27808430148951556166459412),(1265,3320765255823988736044),(1266,572024230469304367),(1267,968384434159108228),(1268,101167351906367),(1269,314474553079579449162203340806),(1270,6789149491433337847845),(1271,8560262140434176327816),(1272,4612140935321771122753),(1273,9445602264933594439713),(1275,571992890495336480),(1277,4685936913317500477465),(1278,4685801179857093708947682840977448),(1279,4648867771589668995111),(1280,14905532220887924064300),(1281,1153060607593250925),(1282,4685981958108189401125),(1283,347127895602235227455603122599702449946646),(1284,2535551286409246197309061845893124),(1285,572019281996005438),(1287,8523265061247782141992),(1288,4612235519709502054408),(1289,68009936535594184767217704),(1290,572019281996062790),(1291,279803466603453438483109584944),(1292,563000534983155748),(1293,37782658352987170354241561),(1295,100615582834820),(1296,138551150108725),(1298,121504424476725),(1299,68727664812085),(1300,100063880069172),(1301,27203967239142594794635270),(1302,4648867771589467684908),(1303,65289410719603500095029393),(1304,571992890495352870),(1305,7969822186295728988181),(1306,414377898989232148),(1307,77379554359467530467352616),(1308,2535578529552997117917126090424328),(1309,9408708772935536533544),(1310,2140029502323630850052),(1311,68727664713793),(1312,32989040255012),(1313,178676679950412),(1314,9408924951217289035828),(1315,572010484829143110),(1316,34088551882790),(1317,7969898772232433369169),(1318,4612194980717128228932),(1319,454892702644117542),(1320,38083524775852071021019158),(1321,69827377856604),(1322,571992890495377446),(1323,54431530385428),(1324,9445818459157327061168),(1325,53332018872373),(1326,8412616123095850721344),(1327,8855464076159572877366),(1328,508960090381426720),(1329,16783491353206144923873190786567094278),(1330,508942496181854240),(1331,562985691106377760),(1332,4685909891719534927897),(1333,563017031214440493),(1334,83015275585544),(1335,508960090515251217),(1336,454914145604223049),(1337,67626139820052),(1338,218254266122244),(1339,2576175524018721153735848651767828),(1340,414377898519330836),(1341,633901471333153050184327233708),(1342,8855464086055177527368),(1343,67623656407062),(1344,328801260268757017),(1345,563000535318700052),(1346,309517654397570906560058212428),(1347,83015275585556),(1348,8412616117598292582454),(1349,1745020),(1350,84122639843380),(1351,508960089106333704),(1352,4169401049959085973529),(1353,382836208453320729),(1354,2535556246633323030260554492166148),(1355,72846082639509208333557920),(1356,534854476883373738474619723829),(1358,508960089106333764),(1359,1139534414206214216),(1360,563009333223923732),(1361,72846340961486832418758792),(1362,88512363921416),(1363,68725651431484),(1364,563000536661000252),(1365,454910296977907782),(1366,382835108740366361),(1367,968374536339922984),(1368,53332622876704),(1369,53332622934041),(1370,105014165512245),(1371,70126220757660545743331415),(1372,4362510361),(1373,328793011515498503),(1374,14942277077601376845828),(1375,14942191480071398768646),(1376,30240126844950),(1377,4612140935321771057205),(1378,8892371098751414640836),(1379,5172564151737207293625306995982406),(1380,65289816507427530919174197),(1381,77378373754336014173110312),(1382,118761685434463),(1383,68725986730009),(1384,563000534983155732),(1385,2576175538829316989266697464004652),(1386,3726571094801937383449),(1387,8523260544995784310824),(1388,29140078370836),(1389,46733271162933),(1390,123708011634812),(1391,563017031214342189),(1392,348489191426497603892315798599155198771376),(1393,65289853400928323191906440),(1394,1134986275296976928),(1395,4612172460519162650677),(1396,125352715100269),(1397,66498890031566697129222185),(1398,31133160660864922755940356),(1399,255033179546553311831286497284),(1400,65289927228437014676447367),(1401,9445818464106941358256),(1402,55615199843208263807606836),(1403,328789163828887577),(1405,495452589698629654),(1406,4381498184319708211448209474748469),(1407,72845750562080487002808360),(1408,572024230469492830),(1409,68725181661204),(1410,1148544911525994536),(1411,106115691372716),(1412,4706091021030469692809835504304168),(1413,508966138433626185),(1414,110016861775403971802210345),(1415,972895730301067411),(1416,1153061707440644286),(1417,1148541614467588279),(1418,69825632911422),(1419,60480052568102),(1420,30225285519868054475153412),(1421,109413756493959),(1422,68726724984883),(1423,4361215774716056541024262223462453),(1424,1144046262788087982),(1425,38387490413869084560539692),(1426,455617247499303311754627047497),(1427,454916894383054889),(1428,18777373904276899189622926607334391817),(1429,4543794605694857548699910128721973),(1430,2400521),(1431,631425590627289397339509432416),(1432,571993588077164205907767263272),(1433,9445818456958974992544),(1434,69827377668149),(1435,563017031214735420),(1436,563012082606833700),(1437,9408807857626910064692),(1438,7969822190145161576581),(1439,38385424153325907137044505),(1440,572025879736918069),(1441,2535529008627654552108231844962350),(1442,6788964824609578360884),(1443,534855083523314625403381751911),(1444,463926292795432998),(1445,29139474259987),(1446,628946084029577262529404018841),(1447,121504558719036),(1448,77378373745326616365760657),(1450,1148541614467752086),(1451,534855081420025466296696496169),(1453,314455812589526081664652034054),(1454,6936804518167793008680),(1455,463918595878494230),(1456,247720521171632135),(1457,572025879736934494),(1458,117661972742198),(1459,77380144857962415681773744),(1460,117661972824128),(1461,436889300593090577),(1462,633883637574033531911652163604),(1463,14646962506250126950404),(1464,572025879736991852),(1465,139100435546166),(1466,2535581007851886648687804327264297),(1467,38085295888482371839295534),(1468,118761685328007),(1469,1139534415010627648),(1470,70126220946838673564442760),(1471,1153061704688918703),(1472,123153624596567),(1473,33853465129440271045009424),(1474,1148541614534877334),(1475,72846303856306410151280680),(1476,32989040254996),(1477,572019282331623472),(1478,140202632265839),(1479,69827377668161),(1480,77077507516135194125517000),(1481,1148519072331563158),(1482,56631627399206),(1483,4612194980714175127593),(1484,72846304040972138493558920),(1485,37936842579973),(1487,9445746394409080692769),(1488,139101174472878),(1489,132506252427473),(1490,8214556646256115929675977248096260),(1491,311998673001197845845612339246),(1492,72846304040972138493051015),(1493,1135007166018068534),(1494,1135017062092513341),(1495,140754602934335),(1496,30226466255621554296102916),(1498,309519165997400627436425879556),(1499,9298185943824139460677),(1500,959350843269857414),(1501,117108257235078),(1502,4612194980715517452305),(1504,32946549349750620708782124),(1505,250093509938992619872183500836),(1506,1148536116775346377),(1507,255043456522937286536722587668),(1508,309511305987302251089151295506),(1509,633901772789592403298406965268),(1510,495452589698260999),(1511,72846230253995293899169938),(1512,454896551270432809),(1513,855784544783220788),(1514,37480722248663321169739820),(1516,4612194980714644938793),(1517,4169401060404647960601),(1518,508967237811183693),(1519,4686036000755102965813),(1520,216195324518277127),(1521,3136320334185749331972),(1522,37783101318063511000547374),(1523,508960089106317320),(1524,2535578529251761908807683696590852),(1525,508960089911697440),(1526,77078319172873883428552758),(1527,508963389318750249),(1528,118210788769887),(1529,382843355748802580),(1530,680100174420918345),(1531,1787959290313760772),(1532,255041643134230372695291396100),(1533,69825297096763),(1534,1319623416538112078),(1536,69825498669118),(1537,1837530776884428881),(1538,572025878663061551),(1539,69827176046639),(1541,572025879736918076),(1542,563012082607079492),(1543,1751930493294796804),(1544,495452590638030889),(1545,3173083187703512612868),(1546,4169401049959085973521),(1547,508942496047636512),(1548,83568588398613),(1549,212944427136656475319624056836),(1550,4648867771589669011500),(1551,2287643990609495269397),(1552,37480722248671019093557292),(1553,61026586763311),(1554,50583642480660),(1555,20771479574223626224264158461368246276),(1556,4169324478868675223593),(1557,68726725189692),(1558,47832917008403),(1559,34088551653395),(1560,88859848194340626935234600),(1561,252569994295902161458660843524),(1562,572013783632502857),(1563,53332421550148),(1564,69825498669088),(1565,139654956302420),(1566,106115690905654),(1568,105559626096665),(1570,68725651234869),(1571,35737148137504),(1572,68723436593172),(1573,1148536666665377993),(1574,463926290647785513),(1575,8389361723),(1576,69822679752751),(1577,3689740663647176556569),(1578,31133455808768451700531209),(1579,67103315448891718815129608),(1580,3726625152843020312601),(1581,391843407506776071),(1582,1148557008100139198),(1583,436871705521192977),(1584,18438148129687273660932100),(1585,4612194980717128228900),(1586,633898146602546530435076145214),(1587,53332018855968),(1588,982941922646356913473246666773),(1589,328785314934104086),(1590,33853465129440271045066768),(1591,9408979020804318355649),(1592,963875879145414709),(1593,279807697290302658488111005712),(1594,33852284393686771224117264),(1595,1040453574210543817),(1596,1135007165749575733),(1597,981902929958609095),(1598,14905541237433698803765),(1599,14647165200672710238212),(1600,999917329072070806),(1601,1148557009375387855),(1602,68725986730004),(1603,1153061708514517214),(1604,6328005190341552690588798599800251839134675065161369608568836),(1605,1148557009375445182),(1606,1148524020133732499),(1607,1148550411030372535),(1608,549710667369639997507639894057),(1609,118209782145156),(1610,62128917282833),(1611,1040457421293019176),(1612,247725470450524196),(1613,572025879065534511),(1614,68725651152941),(1615,68726255427661),(1616,68725651284027),(1617,314474552710833739215743172652),(1619,56631425687559),(1620,56631627227183),(1621,382828510462550021),(1622,59380540940324),(1623,98833301684659791205859366),(1624,463924644064911433),(1625,68725986951200),(1626,18610672678221916912980718385530798089),(1627,46731995848721),(1628,9298113876332685008950),(1629,77077913376038258994585776),(1630,138544975093785),(1631,382846103252631577),(1632,38386973769907787465433108),(1633,227806659780197648862632157204),(1634,55531578957860),(1635,787368252881775604444546121774),(1636,4685968447311387877414),(1637,69825297080375),(1638,77379554359468629978980392),(1639,1157494381789184064),(1640,3431418694817707868166),(1642,9408924972110560370878),(1643,1071984270166909129),(1644,1148550411634532553),(1645,772461571086615318675224158595885870416136884858881622020),(1646,633902377437118297076432035881),(1647,360328107062009881),(1648,572024229395554336),(1649,68726255132717),(1650,572025876515348512),(1651,77380661380308377942892584),(1652,563009333827764284),(1653,436896997912944648),(1654,108312969494662),(1655,15089828494601804316697),(1656,328785314934104084),(1657,572024229395554366),(1658,463926289976598566),(1659,247720521641435143),(1660,255031667983396377978766172164),(1661,1148557008704118973),(1662,77078319199900433626169534),(1663,1040449725718405270),(1664,563003284097826848),(1665,9408979012007419896009),(1666,9445881516150925041879),(1667,4612194960923569856553),(1668,972895723387936791),(1669,454893802491289620),(1670,77380144857950869467300013),(1672,33853944789827131569438764),(1673,4169459592355054501933),(1675,9445818460806795624557),(1676,563003286044188704),(1678,1148550411634417830),(1679,1819489987478298665),(1680,571992889958408224),(1681,1753212),(1682,21460573363691889757585447),(1683,515045322516465967765447049350),(1684,1040453574143320214),(1685,67708037221178442364682390),(1687,65289927183388373549121576),(1688,50583642480708),(1689,5172571586935332482974719544836149),(1690,1148550411030372524),(1691,1148550412104114353),(1692,1134990677303107637),(1693,572019281391788079),(1694,463926292258414633),(1695,9408924972109419585729),(1696,1040453574143418569),(1698,270246217769164845),(1701,68725987065888),(1702,1824027674583752780),(1703,1783495277937418316),(1704,70126220825214540153864254),(1705,906210194089666827543604756526),(1706,563012082606932016),(1707,436900845800923153),(1709,122060220317767),(1710,122060219670551),(1712,486444291670548557),(1713,508967238280945737),(1716,574473094970082794893887996036),(1718,72846304000439192561197189),(1719,574473094970082798742581878982),(1720,9445881515601102094542),(1722,7969916788280344584325),(1723,1013431976378949785),(1724,126452360945775),(1725,8191327264457543311495),(1726,77078319244940828349309135),(1727,1144046262788169902),(1728,436892599463739424),(1729,3173222820734921252885),(1730,68725181661209),(1731,1148550411634614491),(1732,463926291318824992),(1735,252566972018359216770139103300),(1736,436899746692014148),(1737,463906499438460975),(1738,463924641380319239),(1739,2089231806845254059076751080964100),(1740,56631426162767),(1741,572019281995890735),(1742,2555860939762476901350322098241609),(1743,5192928280498898779469990621315256),(1745,1148538315999994054),(1747,454914145603756037),(1748,631416522428858306711823810598),(1749,563017030878896181),(1751,123709890928846),(1752,33853944789819433645621292),(1754,819738700769837077),(1755,4685909879624235933721),(1756,1148557009174143191),(1758,2576138397605417973879515526840364),(1760,572017630178107414),(1761,9335137974922451017888),(1763,4612194980716322824252),(1766,4612194960922965811241),(1767,69521536635570077278847113),(1768,1085494518890586238),(1769,999917878961954969),(1770,1148557009173881022),(1771,508960090515644448),(1772,2028468767024947240043588029317145),(1775,69521167687169556727668870),(1777,34088551882759),(1778,508963389319012425),(1781,77380661380308926490812592),(1782,122606351818844),(1784,563017579560869933),(1785,119989282180510362326441990),(1786,21103969142100037119945102567420575788),(1787,2576106206026424949663344349339692),(1788,508960090515800137),(1789,454914145604149273),(1790,27808430162463454560198676),(1791,53330676514864),(1792,572019281391935567),(1793,1842020078028251140),(1794,232759931426677612220204130308),(1795,1148544913673740489),(1796,1139534415145738326),(1797,46196027622608640038666204618059489286),(1800,454914145604149268),(1801,563000535318634528),(1802,10810242428942808555524),(1804,52232909922324),(1805,391858252256043033),(1806,29139205824534),(1807,53329870921750),(1808,436884899660742676),(1809,9445881515601101832366),(1812,19647295310230786880356356),(1813,441397847553171511),(1816,35737685082132),(1817,38386715538020300755558444),(1818,46733606707253),(1819,75321446023236),(1821,2515298598248603998723620597235756),(1822,56628540219439),(1823,68723033915417),(1824,534854477731978009061391564837),(1825,118761685901462),(1826,35738288988177),(1827,4686035998007800373303),(1828,391835709717291015),(1829,122060287959175),(1832,436889297707253777),(1833,35737819324436),(1834,25994598616594405698773012),(1836,68723839320089),(1839,572025879736934462),(1843,999917878961709188),(1846,571992890830938160),(1848,571992890495352854),(1849,571992890495377430),(1850,508967235931873297),(1851,508967236401635369),(1856,10201243669),(1857,72846340934460285912645768),(1860,4169401049959085973511),(1865,139653010940109),(1866,34156250045217882449068076),(1867,572010483352567863),(1869,562985691710398496),(1870,328789163828887559),(1873,2089249138005804045390101610545156),(1874,1144046262788145329),(1875,14905230449475850674213),(1877,1837528577726980174),(1878,38386715538020300621275180),(1883,563003285440069692),(1884,901253294632539205489865859109),(1885,123709689569481),(1888,69827377766453),(1889,563017029805056045),(1890,1040455223679312073),(1893,563000534513369133),(1899,35735805804564),(1900,563012082607030308),(1904,302088200883787143912926838834),(1905,572025875844210733),(1907,633902376145341804362129260566),(1910,572025879535558743),(1911,999917329071923353),(1912,68725852823612),(1915,1153060607592603709),(1916,9408924968811555397777),(1917,1148557009375207613),(1918,436895898267099168),(1919,119687788433222472697184272),(1921,9335137996365679403184),(1924,122609573044256),(1925,1148557009173881015),(1927,4612122914324513988633),(1929,1040449724912705683),(1930,7933059319581075726472),(1931,1040449724912951449),(1932,1148519072330678295),(1933,1148557009375518910),(1934,1837521980522930254),(1935,463926291520200745),(1936,454892702778163205),(1937,463893304023654407),(1938,1148557009174143198),(1939,463901001746030614),(1942,463918595274121235),(1943,2535548814156867580247910194921476),(1944,33539064520742),(1945,3689691127350883926025),(1946,495452590436966473),(1948,391843405828882440),(1949,139103322218702),(1952,51682885181459),(1953,8389304373),(1955,382843355815747604),(1956,4685864843627626668057),(1957,4649011904371877331020),(1958,508962288800735305),(1959,328780366661976081),(1960,47832447107091),(1961,563017029335531597),(1962,328798508603834385),(1963,508967235126427693),(1966,68009936535594184767340680),(1968,68725986893841),(1970,139652338819167),(1973,563005484463398985),(1974,9664471073),(1977,4612194978517903646793),(1979,53332421533776),(1980,62127776063527),(1982,307043285955912527111399260236),(1983,900803494062653461),(1988,1787975784867209222),(1989,4538191810746502094868),(1990,38386900045993434027507756),(1991,123709689569425),(1994,30829305680793252013326340),(1995,70126220505421030774784055),(1996,1144037465621504206),(1997,117662039179350),(1998,1071983720276877513),(2002,38387564173822132165812249),(2003,436884902143983641),(2004,21762140573662811898560516),(2005,17531416839961858464342022),(2006,508967237542551600),(2008,495452587550908438),(2009,572013781216305199),(2010,999917878961954963),(2011,454892702778335252),(2013,495452588758982663),(2016,572024230469533775),(2019,1736791),(2020,1783478785128718412),(2021,2072663),(2023,1148541614534877319),(2024,104465954168855),(2025,2072660),(2026,990909029500002437),(2028,391847256133115929),(2029,563003285440184340),(2030,572025878663061566),(2031,963883583378350217),(2032,6789226060324658446368),(2033,454892702644117512),(2034,3210062261837581459476),(2035,252568181091784311385539313736),(2037,463904850171043881),(2038,463901001410486280),(2039,7969822190145161552008),(2042,29017540449518823783596048),(2046,28715419661567709145317420),(2047,8892344074404938391697),(2049,3800421132487614603289),(2050,549493036447866899),(2051,139103657705574),(2052,959350843269759108),(2053,117110874079296),(2055,14905541230836763238432),(2061,51131653275669),(2062,55531914371117),(2063,1842007985816510510),(2064,31131795439656287464644612),(2066,50583239294995),(2067,37782252628212986168188974),(2068,25993934493259411985842180),(2069,824249995636416537),(2072,68726725238869),(2075,328789163828871193),(2076,727939572700690847966047551493),(2077,563000536660934676),(2078,117107652853776),(2079,19647000139804861551255560),(2081,4612194981816908029993),(2082,69827377856572),(2084,162179173105668),(2085,29017724939481407440912404),(2086,549710667369576943814858579993),(2087,4685981954812607651913),(2088,382843355748802585),(2089,34156176249234388490338350),(2091,454910297112125460),(2095,563003286044237904),(2096,14942110415278106107910),(2098,549493033964593171),(2099,172880058922299996417120099891054009958404),(2100,68723436593188),(2102,572024229798355023),(2103,3726625148993857298457),(2106,68725584339012),(2107,563005484866117705),(2108,144128933514870791),(2109,454917444138770437),(2110,62127776047141),(2111,436891499951816712),(2112,69826370871355),(2114,68010268698601747599925408),(2115,360328106927792153),(2116,283753167957860360),(2117,17531453724441157293981700),(2118,508942496182009897),(2120,68726725271643),(2121,3136275291041106698257),(2122,15053106176229332672544),(2123,68726724976693),(2124,571987392802971689),(2127,563012082606710825),(2130,62129789599789),(2131,4612122903329531928601),(2132,69827377619015),(2133,30830818381368988665061396),(2134,30829748429675369062522886),(2135,3578961118363446878225),(2136,563017031214809165),(2138,1819524072808636460),(2139,572019281995808830),(2140,2515296119950599907164331102814244),(2141,222105442885678),(2142,8892402629996791210129),(2143,67627347927078),(2145,53332488618049),(2146,1787976884513071108),(2147,56630687752199),(2148,56631426015279),(2150,2398355985748178935849),(2152,7933005276387560652953),(2153,53332018733109),(2154,69826370822199),(2156,391835709247488007),(2157,319781964573900807),(2159,900799092458987540),(2160,62128782958640),(2162,37936372719621),(2163,35738289045525),(2165,14499388562457818710020),(2166,563012081533165641),(2170,69827377242133),(2171,572025877991931983),(2172,32989308690452),(2174,436884902144081945),(2175,508967236468842544),(2178,563017030409134125),(2180,20937612838337926415639070233078210578),(2182,30226134187202777844858884),(2183,9482765964655509372982),(2188,123616428434603792144596998),(2189,563009333559468052),(2192,68725181480985),(2193,454896551404675113),(2194,436899746759024661),(2195,9445746396066402181280),(2196,68725181480980),(2197,55528894382085),(2198,1026877343580725289),(2203,328791912607907865),(2204,436889299586457625),(2205,454899300049428500),(2206,508958989997170729),(2211,69827377635407),(2212,495452590168531017),(2213,125347882672165),(2216,175654130839355399),(2218,56629546967087),(2219,77380587354569826074599492),(2224,77380661294669605875671081),(2225,72846304000435343800713412),(2226,1015860),(2227,508966136890007593),(2228,62128917159968),(2229,53331481927712),(2232,10201341985),(2234,2072628),(2236,79171347529808),(2238,97926681115942210632744964),(2239,684626314707345432),(2241,1044962121572868231),(2243,77378373754333265394868369),(2245,26391030702085),(2246,4685981958111276490793),(2248,123705863905296),(2249,62129655373895),(2250,51130847756321),(2253,292763115857453076),(2254,238713322386694149),(2255,110621398517234025747955790),(2256,53332421566496),(2257,900782054391398432),(2258,51130982113313),(2260,1837530776884461600),(2261,572019281995980887),(2262,2072676),(2264,34155696606866874814832713),(2265,12885696545),(2266,1744948),(2267,2028481149447986733830678185058374),(2268,247613700556333164107648778244),(2269,1842001386330562566),(2270,563000536124137532),(2271,3800421132488487018521),(2272,1463717709329129476),(2273,2398351474449956642822),(2275,2089303610390326816050881071562756),(2276,4685981960860659458085),(2278,797206957395509303),(2280,8781695141207252517064),(2281,508942496047636505),(2283,4612194980717128228937),(2285,1148550411634352318),(2286,1148550411634352311),(2289,563017030140862524),(2290,1013431976379195590),(2292,83014805782536),(2293,1085494519158989007),(2295,1787958190802116614),(2296,1824004580007124998),(2297,37782363308677425270931460),(2298,13429734148748914237484),(2299,56630687965263),(2302,572025879736918108),(2305,79169199546393),(2307,3136275284443231625238),(2308,563012082607030355),(2309,4612194980714175078420),(2311,68725651185689),(2313,69827377897573),(2314,563009333156831302),(2315,4169401060405856100425),(2317,138552692973661),(2319,67625804152854),(2320,4685981937217938071569),(2321,572025879736737840),(2325,1769943792292634630),(2326,4612140932571314167849),(2327,77076031272140709898616880),(2328,563003284903239712),(2332,562985691240636452),(2335,67103315448891719419166745),(2336,8302007727800624390277),(2337,53327991832584),(2338,59927746158624),(2339,105007051874326),(2340,68723033800729),(2343,68727060791341),(2344,831929559901807477600748306448),(2345,980486292923918516938743005188),(2347,1013430327178879126),(2349,29140346839060),(2351,123325043930958643830816800),(2352,563003285440143392),(2355,138553499295951),(2356,38387453493360987906490416),(2361,563012081197359145),(2364,3394583758416736583686),(2365,999917329072046233),(2366,999917328266616985),(2368,1148550411634589889),(2370,572024230267854903),(2371,8191327264451435749459),(2372,722987209224468274106188791845),(2373,4686022487208381456452),(2374,98531217821736868141146180),(2376,572010485164662857),(2378,968375087236694163),(2381,77077913344508114606137545),(2385,2089338270595290063989420543066116),(2386,4612194980716322824212),(2387,247727118711201797),(2390,1753300),(2391,35738289045529),(2397,138551350501429),(2398,15033565217),(2399,1148541614467260563),(2400,4612122914325856264217),(2401,15053106176229601189969),(2402,563005483926495240),(2403,33853944789815585354924076),(2405,77077876473537964384174254),(2406,1010196855121254340687550840876),(2411,563017030140936269),(2412,8191322699277344890918),(2414,72846562326921515114274992),(2415,508960090381541455),(2416,67103315764159089451073609),(2417,81923415318662),(2418,360328106927661061),(2420,68723168157716),(2422,106115557081140),(2423,1876020),(2424,4685936895723972141081),(2426,21104030036376312445122396702735024172),(2427,1040450275608043655),(2428,9445881515601102069975),(2429,901254202544546668358113001492),(2431,572013781216280623),(2433,139104327958615),(2435,33853944789817235360546820),(2436,33853944663714794848952324),(2439,106115288719412)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2700383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x344236dd2ef12b5 0x384c88d84d51c32 0x3ac930861f0c46 0x1b940bf817d035a) (w 0xc7c04a858906a6 0x1b6c2d7889b0b8a 0x41d400d8be88db7 0x384c26a85fd1bfa)) (q (w 0x6fc9608d1924c2 0x1c23687650db6 0x1b942bc401b8b8a 0x18da36dc0950b12) (w 0x362429487fb1042 0x135436d88af0c76 0x187c3118e130bd2 0x1714650800708da))) (q (q (w 0xc7c46585af0eca 0xd4c372817e8c6f 0x6b41f480950b12 0xc7c46585af0c6e) (w 0x2a5446446378036 0x6fc6d3875301e2 0x45942e2801b0c6e 0x2d40108633118a)) (q (w 0x6e24188bd0182 0x30aa060c89d0041 0xb6c8c846339756 0x44a216dc3530dde) (w 0x174c51f838f020e 0x233416d889a820f 0x18de3028dd285b7 0x1be406082db0041)))) (q (q (q (w 0x1c2205ac0b50036 0xb6e81888d50a46 0x2332291cdb50da5 0x1be406080b50c72) (w 0x18a474a40b58036 0x14ec9438c4f249e 0x36142e985530e52 0x2d445e462981fa)) (q (w 0x232c067889a816b 0x148c51440cf8042 0x2a1c2bc452391fe 0x1e3437081ad01fa) (w 0x161405a80cf1196 0x6e00d80210c0a 0x120a05ac66f1855 0x1e8c487401b8036))) (q (q (w 0x2a9c7ed40cf92aa 0x6c46046d38b8a 0x1b6e0dc91a08037 0x14e12c80530551) (w 0x125c21885bb13cd 0x187c27d85e90932 0x1cd42c4921b0c46 0xaa601080950d0a)) (q (w 0x3fbc17a92e3018d 0x6b47b68ac90302 0x1cd459782a9018f 0x6c4eb80950b12) (w 0xaa600388c30042 0x14ec2f48e95250d 0x296c558837f0722 0x2db22ddcbeb15b6))))) (q (q (q (q (w 0x5fc0c0812301d6 0x1b963c585bb035a 0x162437280c70b75 0x6c4eb8021012a) (w 0x12a42da86be818f 0x365497c89770746 0x18ec1bb878b1b3e 0x253c56d8b2f1896)) (q (w 0x232c45d8301018e 0x6c4eb85890552 0x1c46188c90042 0x1c04c88c2818f) (w 0x26600d80c70f22 0x171c31d8d950745 0xf12063c301115a 0x26645d88c50132))) (q (q (w 0x227430285850f99 0x2643c880071186 0x5b204cc01b0042 0x1fc5c981ef05d6) (w 0x32342c4814121a2 0x446c466407f8692 0x154c20686510d26 0x5b690d8a7903a6)) (q (w 0x1cd40b68f4312a9 0x264342807f1832 0x2cba03fc0210036 0x17a43798f0b02e2) (w 0x49f4721821b035a 0x1624166814121a2 0x6c1a483c30042 0x1e2c5bf8e2282db)))) (q (q (q (w 0xd5c4ae41718786 0x231444d81711e86 0x6c1a4807f02da 0x26400d8b130132) (w 0x266977807f8906 0x183439480eb1fb5 0x171452f89090eb2 0x232c33580cf0f46)) (q (w 0x231400d807f138a 0x26603f809922ea 0x233417092091fb5 0x2c5a067c0eb2436) (w 0x44841cb81cd0d9a 0x22ac4aa894f0ba6 0x7fc18e80cf12a2 0x2cec19d92ef03e6))) (q (q (w 0x2641e1822d22ea 0x1fc4e280471196 0x26844ae407f8036 0x3043e6409992c6) (w 0x1fc3c886050b0a 0x2304241801b0042 0x3067e8815880ff 0x26f462483931631)) (q (w 0x1a5411e40cf9712 0x5c60d9916882db 0x1ac412e84870ca1 0x12a43048d3503e2) (w 0x16bc17b8deb14b2 0x28cc19641cd8f1e 0x96c0e981ff137a 0xc0404a858904ba)))))) (q (q (q (q (q (w 0x22ac06388ae83df 0xbdc2d781cd03de 0x7364eb889a818f 0x1fc01088bb018e) (w 0x8ba063c4830036 0xba412e82550102 0x22ea0f7c2f70b5e 0x1a7a063c0c7137e)) (q (w 0xd2404a8c8d0282 0xc7c17b85af041e 0x31c03f80210906 0x40c06041f18036) (w 0xd2420481ad03e2 0x1e3c17b80c70786 0x1b82060c01b00fe 0x304241801f008a))) (q (q (w 0x1e3c37c802108da 0x116460801b00fe 0x16440e484a50aad 0x3062d7809513ae) (w 0xbdc56583cb03dd 0x1be404289c50f1e 0x2d9c1cc40c788da 0x4bb43738a7b0e46)) (q (w 0xe7c023878f148a 0xbdc4e280c704ca 0x6c03f80450b5e 0x7b445d401b8042) (w 0x11637d889a8043 0x228a03fd0d31189 0x84111807f155e 0x88c81540c78036)))) (q (q (q (w 0x231a0f7c01b03db 0x7bc45e41f1a0ae 0x862418021018e 0x139c063c7890985) (w 0x281c46641ef8036 0x2e1409180c703de 0x6c31f86050b0e 0x7bc71a88a083df)) (q (w 0x1f7c46641ef8042 0x83e44d80c7118e 0xe2467482ad1551 0x10544b3873d2472) (w 0x22c44ad8301018e 0x7bc107892f121a 0x34ca0f7c0210036 0x19e471a814b1046))) (q (q (w 0x24243ef8d32841f 0x83e107814b1c6a 0x7bc1078e351219 0x7be45e80210036) (w 0x7bc5b28e3516d1 0x83e41188cc83df 0x6c39a80450cf2 0x31c5f6404583de)) (q (w 0x8b414588ac845b 0x35dc4528f43063e 0x88c022902b0c0a 0x22f401081ef0036) (w 0x22a425d820e808b 0x2ac19f834d0b2e 0x1ba4006800900a2 0x19e4338866d135e))))) (q (q (q (q (w 0x36003801b0446 0x249c006828b1289 0x1c0f7804516d2 0x10c405c400d8042) (w 0x89422c867f092a 0x162418d4045936a 0x2ae22c867f012a 0x24c08d41ef9136)) (q (w 0x100c3fa411b80ae 0x29241d683d3041f 0x74c08d825903fe 0x22ec4bf89bd04f2) (w 0x7bc081867f0232 0x19fc4e380ab06b2 0x6c00688bd08b2 0x381c46141198906))) (q (q (w 0x464003801b001a 0x320c1438288801b 0x1be43b28921199e 0xb945c341198dbe) (w 0xcec09c83c700fa 0x46e111834d067e 0x19b20f7c78d1a09 0x19f436f82258446)) (q (w 0x840f78482845b 0x22ea006c01b001a 0x86006801b160a 0x229445891d71159) (w 0x3dc29e81f0845f 0x374285886a83e3 0x29246f181f1050f 0x27cc6eb41f1874e)))) (q (q (q (w 0x317436385e91f5a 0x1cd40f8878b1baa 0x3400d865319f6 0x22fc4658021119a) (w 0x309c14c922e83e3 0xddc3698a411b06 0x374180855d009e 0x188c0d68f730bd2)) (q (w 0xa1a027c5c50a16 0x29246f188f3204a 0xe9c0e6804e8513 0x475c06e8c330512) (w 0x1574006801b0ca6 0x7c401088cb0b8a 0x82027c8c5117e 0x6c02780ab078a))) (q (q (w 0x12a2027c483118a 0x1b7c3c783f308f6 0x7c6081911a839b 0x171430d85e92501) (w 0x32ec63784fb119a 0x13c17b867d118a 0x14d2027c00d0036 0xa263c88ce70156)) (q (w 0x181c67d8f3b1405 0xaa63c8890f061a 0x13fc3f3851725c1 0x14f47a68be30f4a) (w 0x2edc4ae85511e42 0x4a9a156c9310602 0x18fc192801d074a 0x259c4988993055a))))))) (q (q (q (q (q (q (w 0x3d0c45988fb137a 0x339c302802102aa 0xa2470386530f22 0x6c006804f0906) (w 0x2422010d165001b 0x4bbc483890115ea 0xab61a9804f8df6 0x40448991d71235)) (q (w 0xb8631c89188203 0xb840808639123d 0xab445d92ef1136 0x406010800d0036) (w 0x14042848a851a31 0x32e49778a5f0c46 0x23fc48388a1037e 0x3a156c751121a))) (q (q (w 0x4a540a2833b0666 0x2ac15683450446 0x6c01081010cfe 0x13a080c55d001a) (w 0x45d4466835319b2 0x13e00d800d0202 0x242427684fd1339 0x240465c92ef1512)) (q (w 0x336447f89071142 0x45d4466804f044a 0x6c08086df0cfa 0x430a027c55d001a) (w 0x24ac4ad850b0b8e 0x79c59680748203 0x110426d86991cea 0x13fc00a8aab2326)))) (q (q (q (w 0x3a03ac41509a6 0x1d82040c081011a 0x40457a8695175a 0x4062e2875106a6) (w 0x49842808a7d1509 0x6fc9608bdb1a32 0x17142ae8101045e 0x10546c884528203)) (q (w 0x24bc4ad8f6b14e2 0x4062e2855d0202 0x20143d582c711a9 0x1d8480e81e70fb2) (w 0x1a54322801d2062 0x22b464f8c63149a 0xf7a117c5c51942 0x37f44f188172586))) (q (q (w 0x384c28085290ff6 0x6fc960819524c2 0x232c2e28ca1045e 0x4bbc080846d0156) (w 0x406006801b0ca6 0x8be8eb92ef1235 0x8bc48980ab0661 0x3400d8101123e)) (q (w 0x13e4628021009e 0x2ae977835307dd 0x40645289f11159 0x1c7c15e87671f4d) (w 0x13542fe90310d26 0x187c93084fb0bd2 0x1b7c3b281bf2582 0x402117c5c50cfa))))) (q (q (q (q (w 0x8bc66c92ef0156 0x22f48b291750aba 0x231400d804f001a 0x1e8c335404f8906) (w 0x340278b051176 0x2bcc0e6404f8036 0xbdc3c786df0cfa 0x13e02788c48157)) (q (w 0x2012080c00d25dd 0x79c3ec88f109a6 0x297c319422f8032 0x18e445e42ad91fe) (w 0x45d415686fb1136 0x8400d800d0202 0xd4c30e88ca8203 0xab670388c7117e))) (q (q (w 0x1d400c8bfd03cd 0x4a9459c8975071a 0x22b420a8dc70d2a 0x1cbc60f85dc80eb) (w 0xe341be84af01e2 0x10546e392a5181a 0x1d64658075118e 0x4a9459c864f045d)) (q (w 0x228c8768dc720ee 0x1d4440891b14ba 0x22fc1568e070c22 0x8408092ef1c0e) (w 0x230c027800d0036 0x1c05a4021800e 0x1e34293871b0d26 0x23349778d7d0952)))) (q (q (q (w 0x19f46c381ef22ea 0x3400d80210dbe 0x18744524021809e 0x233486f88b1115a) (w 0x1c2c20580eb035a 0x4bbc4bb82eb04ca 0x181470391750f02 0x1e442418ce7069e)) (q (w 0x13c0108047138a 0x36460801b001a 0x6e3f489b714e9 0x19c44d78051067d) (w 0x3a72010c2230cf2 0x2ebc7f5404f8416 0xc5c08b855280a3 0x2d62238e8880eb))) (q (q (w 0x388c15a82cd0fad 0x22ec3c58c3d1e16 0x1d4403f8765117a 0x197c3968a5a8203) (w 0x3fac1d38dd50d8e 0x13ac6b741178412 0x1df434584a308aa 0x79e3c587351ae2)) (q (w 0x40415c81171191 0x40600680071186 0x17a44668f73117d 0x4047a188cc822f) (w 0x8be07b90248203 0x3c9c05a80dd13a5 0x40608088c484cb 0xab63028d771175)))))) (q (q (q (q (q (w 0xefc1f042b58202 0xb5c46686ad074e 0xad408088bd001a 0x341c60c86828573) (w 0x22f43b283891b9a 0xad615a800d0572 0x22ec15a8b130201 0x233435e88bc856b)) (q (w 0x1e243c885790b0e 0xad479380510246 0x40600681010c0a 0x3c9c15ac1230af1) (w 0x232408088ca8573 0x16a445e41018906 0xb1e45d814100fe 0x11fa170cf8910e5))) (q (q (w 0xb9627f80610882 0x26f2174ce35058d 0x2c9c8d6430d846a 0x9a460e431b801a) (w 0xc6e18d88cc863b 0xe04192c74723c5 0x274c16182c08663 0x422c5248ac1145a)) (q (w 0x23a42e2822f0662 0x52c2ae87650636 0xb1c2d082e90602 0x375a160c8c5001a) (w 0x1e2c1b742c787d2 0x22f444d8c19235a 0xb0400690d3119a 0x45c82688be85d3)))) (q (q (q (w 0xc3c03a86770b32 0x482c1ec8693118e 0x226c60c8f0f03e2 0x40417485c50ea2) (w 0x1d646282c1001a 0x337c54084ff1455 0x1d603a88ca83e3 0x1e440e486e10a69)) (q (w 0x233447e88bc8583 0x1d408080c70582 0x423477b8704818f 0x55415442c185ae) (w 0x1cd416083fb1626 0x3cec36383a71a06 0x1e243038db90d5a 0x31c00680750202))) (q (q (w 0x230c4658f43119a 0x31e8b28075800e 0x1a3c01c8caf089d 0x34f45ca81df106a) (w 0x3fb410481d90c76 0xb5c46488c71086 0x105c84583288073 0x153c2a990250e62)) (q (w 0x439c1bd838b033a 0x2e32080c2d7211a 0x8241978fb1074e 0x368c6ba84a883b3) (w 0x11642c48e670d0e 0xaa646a851283bf 0x187c1d385e90f01 0xb062e282d707c2))))) (q (q (q (q (w 0x2ed416d42e98372 0xf3c3cf82e885b7 0xba600680c70ea2 0x1d4199c0471179) (w 0x1743b542e985d2 0x17f479790310416 0x2784655863f01e2 0x15743b2889b08ba)) (q (w 0x188c28485010a16 0x45c446485c50c3e 0x3403a80c705d2 0x244c0ef888681e3) (w 0xb04311850b0a22 0x3403a80470f3e 0x3c406385c50ea2 0x154c3808b7483bf))) (q (q (w 0xb0628585c52236 0x17f481886950bc1 0x187c31184d50a12 0x77c2e2855d0eca) (w 0x1d42d98075018e 0x22ea0efc00d0aba 0x14ec16042e980f6 0xcca160c5011fb6)) (q (w 0x45c40ef80750372 0x35d405c41df83be 0xcee22c85891352 0x45e0d683f1022e) (w 0x45c489833b110d 0x186c28882c101d6 0x11c68c81ad1ee6 0x25bc2f485c50ea2)))) (q (q (q (w 0x15742d9889a822f 0x31c07881df022e 0xb6a063c00d00ea 0x305c0ca838d06fa) (w 0x31c46240f185ae 0x76208bc2ad018f 0x18142bc81230c0a 0x22c06184a883bf)) (q (w 0x399c22c8ec50d0e 0x157497780388187 0x20c078403988da 0x11c11880570486) (w 0x23342c38637257e 0x2616b80110012 0x44a437180f50a41 0x22fc2e9838f249e))) (q (q (w 0x4446680090246 0x45c8ba8e6705ae 0x31c2c38605001a 0x1d402388bd00ea) (w 0x52c01c88bc8013 0x3400480c3008e 0x31c2c3860500ea 0xe9c3564009822e)) (q (w 0x464445e8e4515ca 0x11c00481ad038e 0x2600680c700ea 0x4592008c6291239) (w 0x7d445e889b0c72 0x22ec00480c700ea 0xe3483b81208073 0xd7c45f9165118e)))))))) (q (q (q (q (q (q (q (w 0x22f416b807b07c2 0x231c30e8dc7261e 0x22ec97788bf119a 0x381c03a9175001a) (w 0x226a01cc0c70072 0x1cc7f640838012 0x3372061c9631262 0x23343c486ad074e)) (q (w 0x3c645788a3020e 0x24b448e810114c9 0x1e2435683a719ba 0xb5c31c80c28203) (w 0x24740cf89128187 0x3c408080c31242 0x82496c8d848187 0x226c46688c90c0a))) (q (q (w 0xe400480c302aa 0x29fa061c00d018e 0x8242bc8a3f0246 0x3c645788a31166) (w 0x77c4b186391239 0x1b8444e879101e2 0x2430280c30b0a 0x30e00680c70072)) (q (w 0x14ec0918d5b03e1 0x36145b0815b204a 0x1cc46680fd0ba6 0x4bbc53e40f18c0a) (w 0x24c47bf85d31542 0xe4004889b01e2 0x1d40639175001a 0xe606380c31c0e)))) (q (q (q (w 0x226c0d68cbf117d 0x2600680090072 0x3f476b81231709 0x240418585018a) (w 0x4201cc075018e 0x161430280390c72 0x31dc06380830012 0x31c00485850c0a)) (q (w 0x340f387cc8023 0x381c3c885850c0a 0x232c06380090022 0x4615a81d88013) (w 0xe667b91f119e1 0xc1c0a689cb178d 0x61c194832f09b6 0x1a9401c83d50e1a))) (q (q (w 0x82457b82bf0596 0x1d62c281de8073 0x2646080090905 0x20e1c481b9182d) (w 0x5d2061ccef2129 0x76c03b40c5872a 0x31e1e1918680ef 0x15447db85c30845)) (q (w 0x3dc29e822f060a 0x1cd446640f18006 0x459418d88c48203 0xa7474e87a0820f) (w 0x47d498383bb10b6 0x2b0c4ef8ae703aa 0x3dc553854d1432 0xe242e28ad10216))))) (q (q (q (q (w 0x3400486f90eca 0x4c22085c8c5020e 0x30dc818801508ea 0xa742fe823b0482) (w 0x498430f83bb09aa 0x22ec03d86231c26 0x2437c87651942 0x42c2ae85c5001a)) (q (w 0x42e4628483020e 0x45e47f80471141 0x1e3c6478ded0ae1 0x5045e941218012) (w 0x67e7a1810682eb 0x22ec0ecc1211179 0x1714085819f03bf 0x23da085c8c5020e))) (q (q (w 0x11d4238862109be 0xf4c07885511e3a 0xb8440a853d045e 0x1fd43fd8ea313a6) (w 0xd411d81d5112a 0xea47f68f270412 0x3c618085a1075a 0x79e4648f1b1199)) (q (w 0xe9c004800d01e2 0x422a078c55d0216 0x466c10741f181ee 0x340788103037e) (w 0x459408583ad0752 0x3adc47492c681e3 0xe241808ac315ce 0x3adc8fa876083eb)))) (q (q (q (w 0x41ec66d42318b8a 0x34f431d8b9519ea 0x37fa156c2091822 0x3c624180f1071e) (w 0x342c527835f03e1 0x42c2d081912246 0x203c1dc4191801a 0x8ec07b82070f5a)) (q (w 0x98412f81d5137a 0x42c00685a10322 0x3de8b280f10eca 0x274c081807302ad) (w 0x90411785a1006a 0x8bc474908b1582 0x17142d083010662 0x1f8c9448c9882af))) (q (q (w 0x216c43093070f56 0x2a9c8c5872b0e8e 0x1d7475b82310ec2 0x446a0c8c5c52076) (w 0x49420f8c5c525f6 0x1e845d2926100b6 0x21840f880f5032e 0x1f643f087e31072)) (q (w 0x27fc11d824103d6 0x16e0c8835f0b8a 0x646872918b0aa5 0x1d1c3238c991459) (w 0x1d7475b87610e56 0x239488d41eb8b8a 0x35419641f18b8a 0x191c61b42b58612)))))) (q (q (q (q (q (w 0x188c26a8a850bfa 0x8ec0f881971562 0x16c64f81eb13fe 0x16e2e2819102ae) (w 0xee440580f50f49 0x1d8413e823b040e 0x9842e281912076 0x157402d839704be)) (q (w 0x3400486f90eca 0x120c07b80f10216 0xe9c177405b918a 0xe9c3c68b1081e3) (w 0x120c004805b01ef 0x2407b88c280b7 0x2c4446140f7800e 0x42e004878d000e))) (q (q (w 0x55e02d86671189 0x30642da914b14f1 0x3bec0b787350ec6 0x12a435988bb117a) (w 0x3c6c6458c830c12 0x1d946679165119a 0x5be00486f9001a 0x22ea0cbc1571179)) (q (w 0x23142e28f430242 0x4860ab816f032e 0x45d40cbcfeb1191 0x16c00488cd1e36) (w 0x2e3438641eb801a 0xf6c1c781ea83e3 0x79a0f5c12100b6 0x4594004800d1fd6)))) (q (q (q (w 0xcc4117908a83cf 0x1e02160c5c51492 0xb6e004891d0f1e 0x7c416d8cd519f9) (w 0x79c3a8800d0012 0x7c602d812103d6 0xb6e2d082c11189 0x135c32a84731911)) (q (w 0x3fb4104870d030e 0x476c45e42e1800e 0x186c17082ef9192 0x1be43b285c50322) (w 0x17a4006805b0012 0x182430584a90956 0x7ac0f381f1118a 0x22f2090c05b0242))) (q (q (w 0x55c0f5c765187a 0x234c11541f18242 0x65c006422b90a6 0x1be43b28ccf190e) (w 0x45e20cbd1650012 0x1adc39084fb0a56 0x8ac08c89771a6e 0x3418f8feb1192)) (q (w 0x2437c8765199e 0x18243bd84a922ca 0x4660cb85e90c16 0x3d4c2a686471e65) (w 0x2c0c07a872b0342 0x61c194823b25b2 0x3d62e28fed0412 0x1f1a0c3c0471a55))))) (q (q (q (q (w 0x1cc409a832921d6 0x29742a9854d01aa 0x8ac694845d030e 0x1c00480f51192) (w 0x4642e28191063e 0x3d6091800d00b6 0x25dc69b84fb1a19 0x1dec45e861b0952)) (q (w 0x17a43bc860b0c12 0xb6c0c885e301ea 0x16c00481190b8a 0x55c0f8800d0242) (w 0x3d600388c3118a 0x230c090c1eb02dd 0xe4c50c416f800e 0x340ea816f0b8a))) (q (q (w 0x61c2e281de830f 0x3d40ab88c502de 0x6464bb88bc830f 0x1c461811903cd) (w 0x65e18088e88233 0x79e3ae827f0eb1 0x8240c882ef0011 0x17140f3872b0652)) (q (w 0x3d4137805b0232 0x23140c3800d02ae 0x241b983da81eb 0xf6c1c780f500b6) (w 0x3d208cc48300b6 0x46445e410b8216 0x42e0858765187a 0x42c66e8d051191)))) (q (q (q (w 0x1c07a878d1186 0x16e02d8009001a 0x36c207ad1dd1179 0x22b2085c1a11ea6) (w 0x4afc5e74119808e 0x1fe03f916482af 0x188c92884fd2599 0x216c11883d724c2)) (q (w 0x1fe43d587fb1072 0x23140c3c5c51942 0x1be431f82bf0596 0x16c00682d50012) (w 0x3d0c0ef419180fe 0x23140c881210b8a 0xc0c20d90b88323 0x7745e888630e5e))) (q (q (w 0x20e417492508343 0x2b0c64f89f11a3e 0xb542e281871942 0xc620efc2cb057e) (w 0x77c46241eb8a96 0x2437c800d00fe 0x17140ec407f80b6 0x3d0c08bc45d022e)) (q (w 0x4844628007001a 0x1c461819100fe 0x3489688c880ff 0x1fc08091650243) (w 0xa640fa8a2c8203 0x32742d083310582 0xab446441918b8a 0xafc0c38c9f13e2))))))) (q (q (q (q (q (q (w 0x16c2e28c9d05aa 0x1d9400680090df2 0x1cc4183810a83b3 0x3074192410b8e56) (w 0x38f40858329145a 0x42e2e28c9d0412 0xab483d868f14e1 0x18fc64f863b08ba)) (q (w 0x23241048e3d0216 0x1d942e2819103b2 0x3402d80090df2 0x1fc08088c5000e) (w 0xb5415f818680ff 0x4b72080c5c5193a 0x182430d84a909f6 0x477467e410b8bd2))) (q (q (w 0x47ac08587511176 0x1fc36f85c50cea 0x42e004805b057a 0x230c08580f50455) (w 0x3402d810703be 0x2403f80070df2 0x3d40cf811681eb 0x2437c800d03be)) (q (w 0x3d6083800700b6 0x20e44f881b924a1 0x40465087f9193e 0x171464e82d5057e) (w 0x1d940c892ee8203 0x3402d810701ea 0x246a085c0090df2 0xa6463a41178232)))) (q (q (q (w 0x8cc3988f310652 0x26b45388eb716d6 0x244a08cc5c5082a 0x19ec0e6418799b2) (w 0x61c02388a51a7e 0x42c22e81170232 0x64464e81011186 0x343b285c501ea)) (q (w 0x1fc02d80090df2 0x218a03fc107000e 0xe240ee922d03d6 0x1fe03f88c481eb) (w 0x41dc5a1823909a5 0x327c15f8415135a 0x41e5b787f48203 0x42e39a856f1a71))) (q (q (w 0x2408585b50e49 0x55c2ff410b80fe 0x231c03f80090216 0x1fc00481ef22ca) (w 0x682085c0071186 0x459415f86f9070e 0x42c02d800d0012 0x1b7c6dc88cc8217)) (q (w 0x42e085816e822f 0x42c39a812122e9 0x2403f8117119a 0x45e7a1810b9a46) (w 0x1d444428ef90a45 0x48631c887c8233 0x18d444d8e8119e1 0xb5408b811902e6))))) (q (q (q (q (w 0x2402d810b079e 0x22920abc00d00fe 0x55c0b7c10b0c72 0x1dfc3c686b107d6) (w 0x3416a81190c6a 0xaf403f810b079e 0x231c08b800900b6 0x16c2e98100822f)) (q (w 0x349a080c00d0216 0x3ed400780a5010e 0x16146bd809f0242 0x99c080816f0a5a) (w 0x3d408c877f0c6a 0x1d44004878d057a 0x3416a83cf0216 0x45c03f860500b6))) (q (q (w 0x240f7807e810f 0x444494087810e 0x340048ef90b0e 0x272c6d440118c0a) (w 0xe9c1d483d1087e 0x22bc1048cdd22c2 0x27e30282cb057e 0x1e3404f80391191)) (q (w 0x21c008810b0012 0x1fc02d800d05aa 0x22bc03a88a48073 0x42c00880390c72) (w 0x1fc043805b05aa 0x243c68c87001a 0x46241807f0c0a 0x181445d8c8f1179)))) (q (q (q (w 0x1fc00880071186 0x3dc66e40118012 0x1c00488c30f1a 0x44464800d00fe) (w 0x240f788c2801b 0x2304006807f000e 0xea41c487b2801b 0x77426e4011875a)) (q (w 0x16e1c490cc8073 0x59203ac7370f3d 0x1fe2c1927b1c96 0x1fc043c123248d) (w 0x1cdc006409f8af2 0x1d603a800c814b 0x21e3c080870af1 0x17a446581b91bad))) (q (q (w 0x23140068583010e 0x22ec03a88bd117e 0x45203ac00d236a 0x23fc10e890f0712) (w 0x2f146b840f5921a 0x2dc06540f7801a 0x2c7c128818b03a2 0x116c2b98f1501d2)) (q (w 0xc4248849913ce 0x74c2ad84cb0bca 0x2545c48a4101d6 0x4aec2c18427236a) (w 0x12a48da80f501ee 0x2f1439b879f25f2 0xc6006858300ea 0xc046c989d11c41)))))) (q (q (q (q (q (w 0x29b42be4075837e 0x32d205bc43b08e6 0x143d640cb80de 0x3eb468983d10bf6) (w 0x6541d387830d8e 0x375c2f48301050a 0xe2416940e9837e 0x22ec46588cd1192)) (q (w 0x226c462800d0e6e 0x3401891b5117a 0x3d6777889a8063 0xd3420c40f7801a) (w 0xb1c45241018b06 0x1de4080810b9162 0xc400680f70bd2 0x46607b8030822f))) (q (q (w 0x8845bc8ab502fd 0x160c1a681410202 0x42c080c00d1bbe 0x45c97c81190bd2) (w 0x1224080410b8062 0x22aa080c00d0b06 0x40601881010216 0x42e08083ed22e9)) (q (w 0x2c2c21f86951651 0x48c472a85fd01de 0x315c46488cd0712 0x375c530850b0b3a) (w 0x157400685470eca 0x348da88bf037e 0x42e080810b1196 0x232c0df85e92345)))) (q (q (q (w 0x22f446281010216 0x1cdc3cf8d708203 0x279a085c00d178a 0x254262857b1e2a) (w 0x45e2c0834d0282 0x22ac45983e91a95 0x2b3c69c41199146 0x45c08c88bd022e)) (q (w 0x1cdc8da810b0bd2 0x231400680310202 0x278c1d488ba8063 0x15dc45f82992462) (w 0xe24533859507ba 0x134446681b90203 0x160c93d8e4b08ce 0xfa4476410b801a))) (q (q (w 0x228445288af1166 0x46600687370216 0x46d2090c38f1a01 0x22f4462800d0232) (w 0x5c00280ca8233 0x1627e8d8118ae 0x4a9c5c4837900e9 0x2944664075837e)) (q (w 0x55c0df812082af 0x87208cc8c50232 0x15fc48688a1022a 0x26441d38784822b) (w 0x48c1c4811502cb 0x348f284f116aa 0x47942788f25119a 0x45600680f5001a))))) (q (q (q (q (w 0x228c6ef816511fd 0x2d540918fcf022a 0x47942bf8b9109e2 0x3401891b5001a) (w 0x49ec2318466822b 0x312407041658b06 0x59444d40e19712 0x6020b2c115001a)) (q (w 0x2eec09d807d0452 0x49ec231857909e2 0xf3c45089b30b06 0x342c1809e82df) (w 0x340b2816f1136 0x27e00680f5022a 0xbac17189772595 0x45404f866a82cb))) (q (q (w 0x52c1df8e1c813f 0x2d5404f8123117a 0x348da8031001a 0x5be5678906822b) (w 0x844520907d044d 0x142c4648ba7063a 0x5ce560829d0602 0x53c92d80e114c1)) (q (w 0x236423f870902a2 0x303c2be88150876 0x142c00685470246 0x5cc4c840e181ba) (w 0xf3c3b288c901c2 0x22ec4628115013e 0x54645f88cb02ae 0x1e443c080871879)))) (q (q (q (w 0x343b281510afe 0x1f0c4664151822a 0x5cc56788c482e7 0x51c08a8151013e) (w 0xd2421c833d0286 0x52c00681510786 0x3204fc115013e 0x27e04f8115a36a)) (q (w 0x3439d8a5f0479 0x1d945d388c68287 0x2b0414e88cb079e 0x3439d81231322) (w 0x3401380310286 0x27c0068c8102ae 0x25541ca8b2a8287 0x160439b8143120e))) (q (q (w 0x27c00680271196 0x51e70f88b28287 0x7fc456868504b5 0xe542e68da9158e) (w 0x1cdc0a38acf115e 0x15d421d812302ca 0x23446283490786 0x9c01888cb1dde)) (q (w 0x2f1464081431926 0x46d4006809f0b02 0xdd447f4031801a 0x22ec3b38990813f) (w 0xc42c185790246 0x4820a1c0a5001a 0x1d9c85341218372 0x226c48788ff02a3))))))))) (q (q (q (q (q (q (q (q (w 0x59605281430062 0x3740df8abb01d1 0x29246f1828681d3 0x3a445e4187985e) (w 0x278a0c8c79f0317 0x15dc91883a9000a 0x429c1c4829904e2 0x259c35d81bf2472)) (q (w 0x244a0c8c191123e 0x5940c8893102a2 0xc40068d411136 0x29646280a50286) (w 0x243c52f8c790ab1 0xe9c1ff87808287 0x16d401589910792 0x35041e081430c46))) (q (q (w 0x15e409192f70e6e 0x6040e281ad0e76 0x399c08989d70112 0x1c6400685830062) (w 0x4bdc4eb8e670112 0x294018800d0b06 0x226c5678156814b 0x29646280a50287)) (q (w 0x24220a8c73b0019 0x243c47f8a5f06b6 0x13ec38388ca82cb 0x96415e81670c62) (w 0x1e14363866504ae 0x264456083a703fe 0x17642ad840d02ca 0x44c39d92410952)))) (q (q (q (w 0x1cdc733807d0866 0x13bc8f28289257e 0x2d5409180310afe 0x27a089c00d014a) (w 0x2a64456409f8362 0x22c4451838902a2 0x2942bf87371166 0x44e08988bb001a)) (q (w 0x22ec089899b1179 0x5463c887808227 0x22ec4c883a70226 0x340528b550246) (w 0x7b400680f5014b 0x3d645e8031014a 0x94a089c4f708f9 0x2c1407a416580ae))) (q (q (w 0xa42018c0a50062 0xc408a40a581d6 0x3d608c88bc8063 0xe9c3ae88f91191) (w 0x17341ca81b907ba 0x3b2c6278aee8233 0xc045c4810501e6 0x173408c88ff123a)) (q (w 0x46646688c5072a 0x32042ba81230876 0x3439b80f50b02 0x160c567889a81eb) (w 0x1cdc46688bb010e 0x59e018878f001a 0x23120b7c16f1141 0x19b207ac0f502ce))))) (q (q (q (q (w 0x15e40918ac103fe 0x120b3c00d0b06 0xf8c0808595075a 0x22fc0df8389214e) (w 0x22ec0b3889b117a 0x1b7c39b86f9119a 0x350401880ab0cfa 0x2ae07a88c5001a)) (q (w 0x46d207acbf71581 0x22f2055c00d0156 0x418455f41018242 0x17f46ab80708323) (w 0x1d942ae80051192 0xf7414c80310df2 0xe242bb859507c6 0x34777889b2462))) (q (q (w 0x3477783e9117e 0x228a002c0ab02ae 0x55c0028acf191e 0x340558eef0062) (w 0x51c4aa4005918a 0x51e27d8cb280e3 0x22aa0cfc78f0cd1 0x67c0a3891906ea)) (q (w 0x1bc40e792bd00e2 0x23424c85310a36 0x3ed4091800f085e 0x16bc2c08c811c96) (w 0x3bbc0188737000a 0xc411680ab001a 0x1600691b50156 0x9c2bf81ef0f69)))) (q (q (q (w 0x3401880050f1a 0x22ec3cf8086800b 0x55c3a8800d0b06 0x240460a88848063) (w 0x25dc4c882e7121a 0x10ec018807f074e 0x15e409d800f0246 0x13400285831c96)) (q (w 0x128c388800d24f6 0x52c002855d08ce 0x342c18e4b24f6 0x297c4c089588063) (w 0x1b1c04c870304d6 0x14dc0fc89770f0a 0x126446584fb0982 0x10bc045868b0232))) (q (q (w 0x2f1439b873b1faa 0x48c09d800f0062 0x49ec2bc8e4b0876 0xc6002800d0b06) (w 0x25447938d5d1301 0x3574548404d920e 0x258c4b389311e4e 0x13439b88b3121e)) (q (w 0x1360028031001a 0x1fe45880831145 0x20e1c481bf182d 0x2472043c90d11fe) (w 0x1444b0892d01d2 0x21e002807f010e 0x21c483805112a1 0x1d4400280310f3e)))))) (q (q (q (q (q (w 0x410c10e4087809a 0x21d204cc90d1216 0x142c15a8c29063a 0x9941048feb016a) (w 0x65c45888af114a 0x3c9c07088be8157 0x1cec4ac40b5800a 0x24b4285923f1436)) (q (w 0x2d6002800d016a 0x365c42e8b0d1889 0x9040928bf71c7a 0x24bc1048f2700e6) (w 0x2ac35780b512c2 0x157404c8301032e 0xf3c002800d0eca 0xc40268087118a))) (q (q (w 0x5bc15c86ea809b 0x1cdc640812300e2 0x34018804d0b02 0x9ac4844031800a) (w 0x8dc547404d921a 0x232c135892b1f5a 0x13456081670d8e 0x49ec21d8737119a)) (q (w 0x1cec34885790246 0xc46a080050b06 0x9ac4aa404d801a 0x1cec026894f12a6) (w 0x1400685830e6e 0x62c0418912809b 0x55c3a8879f00fe 0x346a0804d1176)))) (q (q (q (w 0x1eb203fc031000a 0x2f9407987f905ca 0x1734642823d189e 0x28442124083872a) (w 0x81c3d08747102a 0x264456080ef145a 0x286c2be812302b6 0x2a44843923f0876)) (q (w 0x374614889b00e6 0x65c2a387650a16 0x22fc1e78005001a 0x13445d815700fe) (w 0xc6018800d1a82 0x232a008c01100b5 0xf82018c8c50062 0x1b1c3c283a707d2))) (q (q (w 0x228c28582d71cee 0x140068eef114a 0x142c620923e809b 0x14018804d117e) (w 0x44da026c03102e6 0x22c43e1891f037e 0x347778967125e 0x136018804d000a)) (q (w 0x1cdc640812300e1 0x1c600680311dde 0x1fe039903f19e1 0x1f0c48c82d707d2) (w 0x254c49489551156 0x3bbc0028071009a 0x3da026c00d0062 0x2314018804d159e))))) (q (q (q (q (w 0x13640a917c8063 0xe9c67e810b1239 0x1cdc45d82b91322 0x160c2bc8123000a) (w 0x1a342424071801a 0x34d41798c8708ce 0x392c39d80710f1e 0x14006858324f6)) (q (w 0x4a0445740718062 0x484451878f00a2 0xc400280711142 0x282463f407182ae) (w 0x3bc27e8a81105a 0x48fc05b92310aee 0x6fc6358cf1233a 0x1400685470712))) (q (q (w 0x444894087917a 0x4600280871202 0x1445d80511191 0x1c5450440518f1e) (w 0x231c4c88c2f1436 0x33541d3822b1176 0x4445f800500a2 0x46018815700e2)) (q (w 0x264448589a11211 0x1df43c086c7074e 0x48c21d81190f1e 0x350439d8c810aea) (w 0xc439b80110b02 0x3bbc0a14011801a 0x4544628011001a 0xc639b890e8023)))) (q (q (q (w 0x48c01880f11321 0xc6006801116aa 0x1cec4848c7907f9 0x132028c7510afe) (w 0x48e444a81db046a 0x15fc45e85470d3a 0x2b040cb91e50876 0x48c01880511322)) (q (w 0x14008800d16aa 0x1444c883a702a2 0x445aa81230062 0x56a018c005001a) (w 0x46d2026c07301f6 0x9c45f800d0062 0xc607b800d0022 0xc403980b302b5))) (q (q (w 0x345aa8123000a 0x4401388bf0022 0x2ee40c04005801a 0x48446240119e2a) (w 0x55c45e80050c0a 0x3db404780108063 0x275c6a58583035a 0x3444d858308c6)) (q (w 0xc40ab80050bd2 0x1430288c48023 0xc456780108063 0x4600691b502ae) (w 0x55c2e68df91195 0x352a018c0050bd2 0x1460ab80050bd2 0x186c55385ab0091))))))) (q (q (q (q (q (q (w 0x8f40c68197047e 0x22ec1ca85cd190a 0x17a47b682fb018e 0x182c30484a90956) (w 0xf3c00886f9000a 0x46cc44d80310f1e 0x348da815700a2 0x55c50488c68063)) (q (w 0x31ac8ce80ef0e76 0x44018800d19e2 0x12439d845c8093 0x342ae80310366) (w 0x1430288c50022 0x16bc04a85928023 0x4600888be8063 0x4022024c45922c5))) (q (q (w 0x15cc0648179014e 0x244292849108b6 0x160c00884271eda 0x182c30484a9001a) (w 0x14444d81ad000a 0x46d40068737197a 0x1430288c5001a 0x466a68dd6800b)) (q (w 0x1465298ec31a21 0x2502038c005119d 0x2502043c92321a6 0x5040bb40918b8e) (w 0x2c543244099869a 0x29e43168a34814f 0x2332055c1091c22 0xc4402840b39d82)))) (q (q (q (w 0x1462f685f30e86 0x184c6f980010155 0x20a46a787e118ce 0x1c42f685f31dfa) (w 0x2ae45f88c11562 0x2d61da8c230ee9 0x3ab405f840f17cd 0xed4852870718e6)) (q (w 0x209494640b78766 0xc4463e89b9081e 0x2da028d29100a2 0x186c2f685490eda) (w 0x22ca05fd2910a16 0xe9c02884070f2a 0x4a440d686170a92 0x2e6c3d240c99162))) (q (q (w 0x4d46c187c70aa6 0x38611783011bc6 0x42b2074cbfb12f9 0x36c14340f1899a) (w 0x1d2c1bc836d1316 0x39c452a803b075e 0x191494640f78602 0x1ccc18b8825107a)) (q (w 0x37c06a87ed0fde 0x43543648287042e 0x3567bc83010e96 0x43541d986c9030d) (w 0x100410d8ba08217 0x226461e82f5059a 0x25ac45a89b31246 0x3d0c0d981b9036e))))) (q (q (q (q (w 0x4560d680051222 0x4663b78f8b0ee9 0x103c7be86fb1af1 0x370c2a98e111196) (w 0x2cc45e81091e86 0x17cc4d981ad1136 0x185430b88bb0bda 0x22fc05581150372)) (q (w 0x153c4f48978826b 0x504047809901d6 0x1a246e188b08133 0x6b47b691b30132) (w 0x22ec2e3861b0a16 0x4540dc89b3026a 0x26444441438156 0x171c0a188a5036e))) (q (q (w 0x6b44d981351176 0x6cc05581b9022a 0x6e405540998156 0xe9c17a8400822b) (w 0x3844eb889906ee 0x21c45a81b715b6 0x6b4002855d0122 0x2ac8d28098810f)) (q (w 0x14ec1c88738826b 0x296c56d85490aa6 0x50e48992910212 0x51e46688e11195) (w 0x51a0a8c40f1bed 0x6b42ae80b700a2 0x17b42f9861713ae 0x38445f876d074e)))) (q (q (q (w 0x45404381350286 0x13cc2ae80ab0132 0x1460558099010e 0x13cc17a83770191) (w 0x30648bf80bf1712 0x4d40a18051114a 0x264055855d010e 0x230405581b3022a)) (q (w 0x21e603824080a3 0x2667a1827512d5 0x1844f18203010d 0x49e4394840f06fe) (w 0x2b6452d8553146a 0x1eea030c5ed0212 0x25e41bf876f054a 0x2b6452d8a350e52))) (q (q (w 0x434c94880610212 0x1402880990b8e 0x24ac39a893080c3 0x1440308b271e86) (w 0x43346f18e2880c3 0x154a043d099075e 0x42456c8a5b02a2 0x15742e380992522)) (q (w 0x2660288061000a 0x23ac59387351255 0x14403083010132 0x2666248a7680c3) (w 0x344440c84252515 0x41a45e8885f03b6 0xc0c84b8381161a 0x16e42e4874304c2)))))) (q (q (q (q (q (w 0x2de0a0889a8157 0x1c1a05fc4170d69 0x111c07640c98592 0x7421240ed887e) (w 0x3c75281f6822b 0x460c94a866d08be 0x4b9209ac223138e 0x19e409a4143882e)) (q (w 0x51e21f85f8826b 0x6040bd813b00f9 0x55e3cc8b3282a3 0xed414f8f79054d) (w 0xe041c987f482cf 0x1cc4357930682df 0x40c2a785530eb2 0x11fa0b9c10314e6))) (q (q (w 0xaec85e4177807e 0xa341478043019a 0x72c5a88409160e 0x3a0a021c7990a66) (w 0x3c046825d19da 0x31ec408408d8b5e 0x16143c9811f1e06 0x43e087807c82f3)) (q (w 0x306a0c0c34b21a1 0x62e18080f3020a 0x67e102829b0481 0x24220d0c3871d2d) (w 0x1eb20dbc903109a 0x21344af41cd9e46 0x44a0e7c9331282 0x38fc9248305022a)))) (q (q (q (w 0x7462ea882d102e 0x19b413386ed1611 0x76633c82230162 0x13470181db2491) (w 0x17042ea84a1009b 0x2e2462483b683bf 0x195c4b88e0501fe 0x1eea0f5c809101a)) (q (w 0x7be2fa89710cae 0x7c61a4808113f9 0x7d611186790cd9 0x2fa0fbd0051b2d) (w 0x2fcc837831904fa 0x290a05fc3890522 0x1c2438388d90d96 0x31e17d80c683f3))) (q (q (w 0xcfa101c34d01a1 0x702108c34d0446 0x4e403e421b8f22 0x3063cc80c08273) (w 0x1072110c73b12b9 0x497a114cc210586 0x4ac0938e0314ea 0x23c5714127a2d2)) (q (w 0x155457641c7838e 0xc040968a690a72 0x257a115c5f11e82 0xc8c43a422d8e76) (w 0x8ce15086608463 0x367211bc613236d 0x226a11cc5eb0bde 0x946180831501f6))))) (q (q (q (q (w 0xcb2130c3b51631 0x2fdc27b8a7502ee 0x142c0c383b50fea 0x9820bbc3010216) (w 0x232c0c380dd0216 0x9960d98cc084c3 0xc0418b827904c1 0x142c134817684c3)) (q (w 0x5de46580ef01fe 0x98646288cf04c2 0x5bc07ad0ad01e9 0x99e3a183810d72) (w 0x3eb20bbc17704c9 0x61c18e8c230532 0x5de0bb89690a16 0x268a07ac0f50fe9))) (q (q (w 0x1694870841d0d2e 0x3d41b380b518a2 0x99c0c3c27906fe 0x264c18b8f2104f2) (w 0x3ec133c3012156 0x9840bb895312ae 0x68e0d1912482ef 0x3532008d16b0021)) (q (w 0x6740cd8df9097a 0x308c0b3419b8022 0x66c85d41678602 0x16e47e088288337) (w 0x47f434a87f90b92 0x226a130c7430702 0x3d20bbc25102ee 0x9c414c83a91576)))) (q (q (q (w 0x4a9c1f18a4107ba 0x9be6f190ac84a3 0xebc52a89f718a2 0x65407a4275837e) (w 0xde413a89691576 0x6fc9538251070a 0x9464688314832b 0x2d47bc85a5142d)) (q (w 0xde4856836718a2 0x2f7c6f184cd04a2 0xebc7388f4914aa 0xc040ca895312ae) (w 0x59c6f180f0832b 0x142c1d780f714aa 0x65445888ab116a 0xcdc63940f182ee))) (q (q (w 0x4bfc285810b0d92 0x3eb207bc8cb0602 0x233a085cc231c7a 0x36dc4b440f781ee) (w 0x2aec3d6897b05a6 0x364c0df80ff01de 0x1d618080f700ea 0x3bc6cb827d2391)) (q (w 0xc0452083150032 0x18ec3a4854281ef 0x1c145ea89e31e42 0x31cc16e84ff0a0e) (w 0x1ff43fa8fbb066e 0x435418092ff0f56 0x1fd48f785190d92 0x43547dd830125fe)))))))) (q (q (q (q (q (w 0x9cc7ab41778d92 0x6544cd8176832b 0x1b2497f90d501ee 0xc0403a895312ae) (w 0x3cc18a407581e2 0x66c0f440f78602 0x1f7406e8301062e 0x429407b81a30fea)) (q (w 0x1fd453a90d50a16 0x42c8528fbb21aa 0x22d428580dd0d92 0x3c403a88b11156) (w 0x11fc312813680eb 0x261c27b85f102b6 0x1f242858315060a 0x6f416e874c81e3))) (q (q (w 0x3bc27b907f17ce 0x30041d0882901e2 0x1fec3d587bb0ffa 0x1c22078c7f50ff2) (w 0x304c3238e5105ba 0x207c3ff850b251a 0xd2406840f78f4a 0x17c4487892112c6)) (q (w 0x3dc113410b9f96 0xc5407783130032 0x1ccc7bb854481ef 0x66e0f487d90c7a) (w 0x1ccc16e8f771005 0x104432386450e12 0x2f9c23f803d1ca2 0x3bc0cd80f700be)))) (q (q (q (w 0x25f418983150032 0x142c078874b0606 0x1b3c2f9876e807b 0x417c2e481ea81ef) (w 0xf42f8904f0216 0x142c078874b01ee 0x89c5ee84a0807b 0x3bc18980190f62)) (q (w 0x191c3a741a3862a 0xc4c0d1805f17ce 0x17b42f9872b0e86 0x1b444cb89e51ac6) (w 0x5a201ec50b007a 0xf6285803d20fa 0x463fc81b30021 0x5a6034801d17cd))) (q (q (w 0x7ae02f862508fd 0xf4134837f0021 0x4a3213ac6d10a16 0x7a425a87d9103a) (w 0x191c6c7427d9842 0xc5c0b4827d17ba 0x27942f685f30e56 0x9a40858011132e)) (q (w 0x42e16c8d630a16 0x1d0c4e689e50f75 0x9a413a82d90216 0xf607d850b007a) (w 0xc5c0e9816502bd 0x1d401e88ca8217 0x7641a48134807b 0x2094259928c826b))))) (q (q (q (q (w 0x375c80783350be6 0x6fc2858bdb1f4a 0xf6467803d1196 0x596223805f08fd) (w 0x2c0483685ed0345 0x366c078874b0606 0x142c0b286c9214a 0x3c416c801081e3)) (q (w 0x142c3648d9b214a 0x12e419a40119196 0x1b245ed8dd71ac6 0x233c00888cb037e) (w 0x226c4628075007a 0xf603088c08023 0x235a008d1390021 0x26f409281290d5e))) (q (q (w 0x2b641808d0b1712 0x674117406181f6 0x265c0a188751826 0x56c0308ad903d6) (w 0x414203ac07301f6 0x2312078c0fb1e8e 0xb0c84440118022 0x474c2e092f50f76)) (q (w 0x146490784f91892 0x2b7c07d909f072a 0x50e03987431422 0x59616190890fed) (w 0x22008c0111135 0x440b4c8cd0e6e 0x68e00288c28023 0x258a008cacf0021)))) (q (q (q (w 0x3bc3d441d9a00e 0x33c49188e490566 0x76c88c41eba33a 0x11fc70284a1088a) (w 0x185430c85c90b72 0x9a60f5807319d6 0x337a008c0111189 0x483a13ac43d09fe)) (q (w 0x3b9c4c241df83be 0x17040e8427d8886 0x4444d41d1a41e 0x37461480828023) (w 0x485a041c50b24e6 0x338c50042858b72 0x1d0440b8ca91106 0x5c416882903f2))) (w 0x1788fe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,2089175),(3,712789),(4,17114726612),(6,2089172),(8,1080987066072375349),(11,1393950399653648281124696345708320880870334517),(13,119989651124386389173518340),(15,1013416031312281672),(16,631419243951199351076136869928),(17,64986515060305552884154408),(18,8117540287059971874949),(19,123709488275657),(20,139103321989303),(21,990910679572848773),(22,574473094970082794893888102536),(24,72845750584600684364242984),(25,900789752046477365),(28,250090185171618751255503347753),(30,968390481539768373),(33,72846082535910472508899473),(34,8523427204579470811176),(35,12953264180),(36,72846304000439192561197252),(37,13825794191),(38,123617277133467563814363161),(39,463910897015136263),(40,7933054824773782511656),(41,574473698805677192465142054952),(42,9372085506265330876488),(45,4611978786491718869033),(48,4685720721841541292055),(53,10773348923201055662101),(56,1761406),(58,172882219648036655498738646762965080219673),(59,1460464725499939339041032682676230),(61,100609676443681),(62,84122438541352),(63,22065294523413735961526297),(64,110510717607976),(65,37783101264007119789006889),(66,869295340913229876),(67,38385793097221177853755396),(68,84121834528808),(70,4888617852787141672361697098121256),(71,84122371432488),(72,1144030862041161821),(73,110510650499112),(74,110511187370024),(75,4686036006804833083445),(76,314474551271816544887805165588),(77,7379346223155702169641),(78,1139534415212847257),(79,7084369415174401466393),(82,671105071203229749),(83,4685959439013628117054),(85,21104030011613884623674507038061666345),(86,76472860093845647872565441),(88,9372026980913873535142),(89,138546988720181),(90,572008833413980207),(91,118209782145048),(92,8523364146484884848772),(95,20771662165435217185023097206019923988),(96,8892344063958034096168),(97,309519165554809374606010613785),(98,4612194978517433622574),(99,77380661380287484403064977),(100,508967236401487889),(101,2271810629665761341916591599796233),(103,309515234996215998633901981700),(104,69822255308792517060386856),(106,95043005402821493411954407837911363123871024156958726),(107,563017027187785773),(108,1751951388109856789),(110,4169401049958079438853),(112,27808467073957205939494936),(113,4685765758937326682129),(114,77380587521269540593410208),(115,70126220505419381507285014),(116,4685896379820402974745),(118,255042851727963566798520131605),(120,382843355278876697),(122,16948833462204113462208488191410880516),(123,572024230469443663),(124,572010483352526873),(128,12885925985),(131,143617668984422439949571260420),(133,3732399172138112905943956439900180),(134,84122639949876),(135,959350843269783592),(136,84122639835188),(137,14647043595785652609042),(138,11953940565911115702309),(139,7933059328928937877544),(140,38387453479834795056046100),(141,9408924972107942797352),(142,55531042119757),(143,9445872500154771898583),(144,8389402689),(147,34155733464294335283650564),(152,423386198628032519),(153,14905541237437054328885),(154,628946084029577253731834454056),(156,824242854582886440),(161,38388006967729797309210649),(162,968374534258720808),(163,866589160881824022731264958535),(164,490925348289355796),(168,65289927187891973176590376),(170,139103321989175),(171,8892344071655957995680),(176,968374536943902772),(177,9445872500154503340192),(178,4686022496002326732808),(179,4685981945464275509295),(180,17114726524),(181,1040435979876753448),(182,563012082607071285),(183,1783494176009527342),(184,62128917159961),(185,20771459311630735788407439703673217049),(186,968378385771470900),(187,21103786600408465471533115287343005721),(188,76473450466227646342176944),(192,7933005281335362977945),(194,572025875709927444),(195,778600532898815193555166843375588462545539960122514653188),(196,572025878663061536),(197,25994192765706785414881286),(199,69827377766487),(200,14942191492716252307462),(202,62129789444141),(203,562980193548214313),(204,572025876515315765),(205,11145087458782325215402816682407229950603907186692),(207,572013780679335944),(208,572010483352526901),(209,2089046),(210,314463066513378650913555816466),(219,564564737697516615993705963545),(224,9445881507353623863456),(225,9298194932881452474438),(227,557138307531822052027327979560),(230,122407539449927765715992580),(231,628942456551011489962826997785),(232,309515236066239759745160749081),(235,8301994206005082398760),(236,126458199507046),(239,37782141947746893837967385),(243,68727664771117),(245,309514329482532984220337569817),(246,8523219956523306647577),(247,314474552268048816757071593516),(248,571997214338024133840788168744),(249,90718635196456),(250,1071983720276615208),(251,1360485669730347099899032106072221965416079364),(253,277331515718223329419927584784),(254,1026924629963341877),(257,69822218280196380820168744),(262,571987392802971655),(263,143617669242685874626925633556),(264,1040432129505411112),(265,38388006963242141405921340),(268,88859811120687052333850660),(269,9408852904619508506784),(270,117110202990646),(271,127005338427432),(272,138552760303716),(273,127005875298344),(274,1071984270166646824),(275,247606143699950350403966803974),(276,21104009731681067634232070220930187305),(277,314467903397401871777993760793),(278,139652271947876),(279,50583239565331),(280,2576175524320841905651567187623942),(281,499956190064197679),(283,2028481149448208108272560605044806),(284,2555860939762476932879918140325961),(286,68726725287989),(287,4132525571261367492649),(290,722987208043732522256977526788),(291,391853303446970375),(292,314474552969038610054706028588),(293,534855084593230286928034693174),(294,69823399006939383589814312),(295,65289927318514506325500039),(296,19647332235247982129389591),(297,6789194543930004275240),(298,8560118009300832780328),(299,8560081975006121230376),(300,8560118003803140194344),(301,8560118009300832550952),(302,8560118009300698333224),(304,2576175538829464572208891725987884),(306,4685909884021946654740),(307,1416251144686248541007202443623572680699224084),(308,20771256480107361341237302683884658713),(309,65289853135177458309832745),(310,373889023844109959390608637956),(311,2068959301668795535373010177687591),(314,4169356017261548478489),(315,4686035998006323879961),(317,1157557610485874752),(318,77380661150554418940813334),(320,1207024624592855044),(321,77077913371533560258298049),(322,4612194978517702336585),(325,454910296508080181),(328,563009331411722260),(329,2072790),(333,69825900978223),(337,139103255052384),(340,6815169433920379027678899676250128),(341,9408979020804251197601),(343,1044962119425335471),(344,69521167556555819269013545),(347,77077913376038250873282585),(364,69826370838587),(373,106114751766568),(374,4686036000755103023157),(378,106114751537192),(379,132504104607784),(380,132503030603816),(382,9335137992515239993397),(383,77379554458557169306640404),(389,69827377356839),(390,2029380561430907093001),(400,2089303612808252278287980057387012),(401,572025876515356719),(408,563003285439995957),(409,10268180532),(411,40135731388433),(417,688320655740154108318809391110),(418,101717106917416),(419,101717107744820),(420,106115288719400),(422,101717107744808),(424,33854018585813373099032620),(425,101715093651496),(426,314474553042879642188718202902),(427,55531847458841),(428,864792845495762997),(432,33539064520726),(433,722987208043732520057752944644),(434,51132458672198),(435,4686031508153813434415),(437,140200484135007),(438,571990141984759834),(440,3726571094802340061209),(442,35737684934681),(449,9482639881464035418294),(461,65289853135174709530763305),(462,1135011022429847605),(463,139101174472756),(464,572019281593229374),(478,2089320948200522316165638569402393),(482,83569393967159),(486,1144019321397625006),(492,414377898519330841),(498,90718098333721),(499,5192853998652575074272923622055969),(506,105784551419031454325784596),(507,123709488177236),(508,1139543211977056444),(510,65289853135170858488602665),(513,14646962521644095184916),(521,314474553005990649944881946668),(526,572019282331172911),(532,8892371100951109099721),(533,2535578529251208416403032958664724),(534,8707908163812835532964),(537,1013427027905290373),(538,139652204838999),(539,66498890031623331374071940),(548,572025879065714767),(549,4685936918815997894663),(552,139652339761278),(558,8412152194057900466201),(560,139102583701558),(564,633901772789227628772362461209),(567,33549831559837081724575750),(581,563012082606768164),(582,16118796218247631296296920847959080966),(583,139103320932406),(586,70125630542932577147363368),(592,224306412503116),(595,222852783929048800919285923860),(607,123708011151415),(610,7859218300090709098629),(611,46730922041352),(612,138847336004556071919163742092154506379268),(614,508942496181952557),(615,572025328839942191),(617,3726625152293264719880),(624,95044101807844200755873942023685154646499299877568556),(625,215419098289421144135301373970),(626,628946084029577262529404018834),(631,1040455223477985487),(634,8892375605649576943782),(635,1787969185918369801),(636,69827377856565),(647,250085952824341857444951171092),(650,8523368657784315240580),(652,68723168157721),(654,633902376256405123707021033512),(655,19647332212725034982252566),(668,238718269719232517),(672,72846340790326953545629736),(682,53332421566486),(687,9372081014205542219836),(688,572025877320769606),(691,508963389251969103),(693,47834259382294),(719,53882311630898),(720,382836208453361669),(724,1148524020133732502),(726,139103321989174),(727,132506789158952),(728,314462765019847561098163421208),(731,67103315980346163873636405),(749,38386088290167302222250009),(755,2555893128923655251886275522117657),(768,309501634506904309066553769988),(769,1040455223410811033),(775,65289853238766847614820412),(786,39034340671495),(787,3726656680787848798228),(789,103909553528885),(791,42540448193913558160839751870822162472),(796,68725181521945),(798,213861857525859),(800,132506654728232),(801,4501496501875354517541),(805,2292162378722356362563332591394822),(811,69827377741871),(812,3800475183379724541977),(820,77380661164109204261437480),(821,12952436760),(823,963875881762865213),(825,116551789518869),(828,128108608659496),(830,132506789404712),(831,128108608430120),(832,38387933104204405648506956),(834,128108474212392),(846,65289853135170858824146985),(852,5192923322693005627122384485400629),(855,238718270792998917),(860,572024226576769071),(864,7932969247590541787283),(865,436899746289295377),(866,14646994047940528488452),(877,53332421566529),(878,38085258954455229361668140),(891,38388006967750691788636218),(893,1040449723704746024),(895,247727118711201811),(905,69521425955105633276846121),(907,4686035973815725793288),(910,5152326320672601464858069680054278),(926,562985691240636436),(927,309511306651407560689439809561),(941,143617669242685874627529613333),(943,105785695184723516353790014),(955,47832446869511),(963,1157564208629399648),(973,8523364150336397279385),(976,213856219611140),(977,53332018651161),(979,1787951593732325385),(981,213858904293420),(982,222652312633348),(983,3318039),(984,224851335888900),(987,255041945181172799619350069264),(988,3350793),(989,2361467000100808409132),(990,3318029),(991,3350797),(992,3186959),(994,3186967),(997,391853304319385607),(999,3350807),(1001,38388006891177951707627582),(1002,3350811),(1005,3219749),(1006,3252517),(1009,3350821),(1010,3186983),(1012,3252519),(1013,3285287),(1016,216057927548972),(1017,9335088452919339302966),(1018,217707194990636),(1019,572024230469156911),(1020,222105241501740),(1021,224854020571180),(1027,216060075294796),(1033,247613700187312731283102154756),(1035,3252549),(1036,3318085),(1038,3187015),(1040,3252551),(1042,3318087),(1044,222657145061452),(1045,14942268070955837972498),(1046,217709342736460),(1047,14757823148216879308818),(1048,15052948535398095282194),(1049,218259904036963),(1051,65289927034751441219412030),(1054,224307217989731),(1055,216060880781411),(1061,3318111),(1064,20771479616322655425964912011175411718),(1066,3187055),(1067,486444288650321940),(1068,4612194980715181809705),(1076,140202833862860),(1079,8892371098750474723463),(1080,959377234770149510),(1082,18135842856281025699545094),(1083,8892362091551219982469),(1084,35737685065760),(1085,29138735996936),(1089,802222928558244474498472001585),(1093,382835107062423557),(1096,8412363884684957745217),(1103,20937612818534210665140840690178269188),(1115,802215372033894032627111985156),(1116,55531041890309),(1133,4612122915423690072104),(1135,328791911534084101),(1137,4686036000206689476648),(1139,1026890542418370613),(1143,88859811125191751070040070),(1145,25995041347460474903633926),(1146,68725987065873),(1147,495452588557656105),(1180,463926289104052231),(1206,463922444504809545),(1208,69827377741886),(1209,572019282331312175),(1213,1819489987679658030),(1214,382838957635182617),(1215,382838957366747161),(1217,314474553042879636692636508204),(1218,463922444504735766),(1220,21103522817663573781386730943262277636),(1221,572024230469492798),(1222,454917993894682649),(1223,1015895),(1224,34088551882774),(1225,328793011045695495),(1226,69827377725500),(1228,32989040255001),(1231,118478530806414892184436742),(1232,60480052568134),(1233,3542202753600629358668),(1234,106113677860960),(1235,534845713204365852970920181800),(1237,1153061708514517182),(1240,46733271146501),(1241,833201119059836952),(1242,1040457422434017446),(1245,69827377872990),(1246,30240126828564),(1248,436896997912944672),(1249,53332018757657),(1250,106115287646248),(1251,1044962120432017448),(1252,237713202851774116047855476780),(1253,37782363340203724858834988),(1254,69827377872958),(1255,8892235975917911023656),(1258,105559827841088),(1259,106115288473640),(1261,77380144799410671112683673),(1265,3320765255823988736044),(1266,572024230469304367),(1267,968384434159108228),(1269,314474553079579449162203340806),(1270,6789149491433337847845),(1271,8560262140434176327816),(1275,571992890495336480),(1277,4685936913317500477465),(1282,4685981958108189401125),(1285,572019281996005438),(1287,8523265061247782141992),(1289,68009936535594184767217704),(1290,572019281996062790),(1295,100615582834820),(1296,138551150108725),(1298,121504424476725),(1299,68727664812085),(1302,4648867771589467684908),(1303,65289410719603500095029393),(1304,571992890495352870),(1307,77379554359467530467352616),(1308,2535578529552997117917126090424328),(1309,9408708772935536533544),(1310,2140029502323630850052),(1312,32989040255012),(1315,572010484829143110),(1316,34088551882790),(1317,7969898772232433369169),(1319,454892702644117542),(1320,38083524775852071021019158),(1321,69827377856604),(1322,571992890495377446),(1323,54431530385428),(1325,53332018872373),(1326,8412616123095850721344),(1327,8855464076159572877366),(1329,16783491353206144923873190786567094278),(1331,562985691106377760),(1333,563017031214440493),(1335,508960090515251217),(1338,218254266122244),(1340,414377898519330836),(1344,328801260268757017),(1345,563000535318700052),(1348,8412616117598292582454),(1349,1745020),(1350,84122639843380),(1353,382836208453320729),(1355,72846082639509208333557920),(1356,534854476883373738474619723829),(1358,508960089106333764),(1359,1139534414206214216),(1360,563009333223923732),(1361,72846340961486832418758792),(1362,88512363921416),(1363,68725651431484),(1366,382835108740366361),(1368,53332622876704),(1369,53332622934041),(1371,70126220757660545743331415),(1372,4362510361),(1373,328793011515498503),(1374,14942277077601376845828),(1376,30240126844950),(1378,8892371098751414640836),(1382,118761685434463),(1383,68725986730009),(1385,2576175538829316989266697464004652),(1386,3726571094801937383449),(1387,8523260544995784310824),(1388,29140078370836),(1389,46733271162933),(1390,123708011634812),(1391,563017031214342189),(1392,348489191426497603892315798599155198771376),(1393,65289853400928323191906440),(1396,125352715100269),(1397,66498890031566697129222185),(1399,255033179546553311831286497284),(1400,65289927228437014676447367),(1402,55615199843208263807606836),(1403,328789163828887577),(1405,495452589698629654),(1406,4381498184319708211448209474748469),(1407,72845750562080487002808360),(1410,1148544911525994536),(1414,110016861775403971802210345),(1415,972895730301067411),(1419,60480052568102),(1420,30225285519868054475153412),(1421,109413756493959),(1422,68726724984883),(1424,1144046262788087982),(1425,38387490413869084560539692),(1426,455617247499303311754627047497),(1427,454916894383054889),(1428,18777373904276899189622926607334391817),(1432,571993588077164205907767263272),(1434,69827377668149),(1435,563017031214735420),(1436,563012082606833700),(1438,7969822190145161576581),(1439,38385424153325907137044505),(1440,572025879736918069),(1442,6788964824609578360884),(1443,534855083523314625403381751911),(1444,463926292795432998),(1445,29139474259987),(1446,628946084029577262529404018841),(1447,121504558719036),(1451,534855081420025466296696496169),(1453,314455812589526081664652034054),(1454,6936804518167793008680),(1455,463918595878494230),(1456,247720521171632135),(1457,572025879736934494),(1458,117661972742198),(1460,117661972824128),(1462,633883637574033531911652163604),(1464,572025879736991852),(1465,139100435546166),(1467,38085295888482371839295534),(1469,1139534415010627648),(1470,70126220946838673564442760),(1472,123153624596567),(1473,33853465129440271045009424),(1476,32989040254996),(1477,572019282331623472),(1479,69827377668161),(1483,4612194980714175127593),(1484,72846304040972138493558920),(1485,37936842579973),(1487,9445746394409080692769),(1489,132506252427473),(1491,311998673001197845845612339246),(1492,72846304040972138493051015),(1496,30226466255621554296102916),(1499,9298185943824139460677),(1501,117108257235078),(1502,4612194980715517452305),(1504,32946549349750620708782124),(1505,250093509938992619872183500836),(1508,309511305987302251089151295506),(1509,633901772789592403298406965268),(1510,495452589698260999),(1512,454896551270432809),(1514,37480722248663321169739820),(1516,4612194980714644938793),(1518,508967237811183693),(1519,4686036000755102965813),(1520,216195324518277127),(1527,508963389318750249),(1528,118210788769887),(1530,680100174420918345),(1531,1787959290313760772),(1532,255041643134230372695291396100),(1536,69825498669118),(1537,1837530776884428881),(1538,572025878663061551),(1539,69827176046639),(1541,572025879736918076),(1545,3173083187703512612868),(1550,4648867771589669011500),(1552,37480722248671019093557292),(1553,61026586763311),(1554,50583642480660),(1555,20771479574223626224264158461368246276),(1556,4169324478868675223593),(1558,47832917008403),(1559,34088551653395),(1560,88859848194340626935234600),(1561,252569994295902161458660843524),(1562,572013783632502857),(1564,69825498669088),(1565,139654956302420),(1566,106115690905654),(1570,68725651234869),(1571,35737148137504),(1572,68723436593172),(1574,463926290647785513),(1575,8389361723),(1576,69822679752751),(1577,3689740663647176556569),(1578,31133455808768451700531209),(1580,3726625152843020312601),(1581,391843407506776071),(1583,436871705521192977),(1584,18438148129687273660932100),(1586,633898146602546530435076145214),(1588,982941922646356913473246666773),(1590,33853465129440271045066768),(1592,963875879145414709),(1593,279807697290302658488111005712),(1594,33852284393686771224117264),(1598,14905541237433698803765),(1602,68725986730004),(1606,1148524020133732499),(1608,549710667369639997507639894057),(1610,62128917282833),(1611,1040457421293019176),(1612,247725470450524196),(1613,572025879065534511),(1615,68726255427661),(1616,68725651284027),(1617,314474552710833739215743172652),(1619,56631425687559),(1622,59380540940324),(1624,463924644064911433),(1627,46731995848721),(1633,227806659780197648862632157204),(1634,55531578957860),(1635,787368252881775604444546121774),(1636,4685968447311387877414),(1637,69825297080375),(1638,77379554359468629978980392),(1640,3431418694817707868166),(1643,1071984270166909129),(1647,360328107062009881),(1648,572024229395554336),(1650,572025876515348512),(1651,77380661380308377942892584),(1656,328785314934104084),(1657,572024229395554366),(1660,255031667983396377978766172164),(1663,1040449725718405270),(1668,972895723387936791),(1669,454893802491289620),(1675,9445818460806795624557),(1678,1148550411634417830),(1680,571992889958408224),(1682,21460573363691889757585447),(1687,65289927183388373549121576),(1688,50583642480708),(1693,572019281391788079),(1696,1040453574143418569),(1698,270246217769164845),(1702,1824027674583752780),(1703,1783495277937418316),(1704,70126220825214540153864254),(1705,906210194089666827543604756526),(1706,563012082606932016),(1707,436900845800923153),(1712,486444291670548557),(1716,574473094970082794893887996036),(1718,72846304000439192561197189),(1719,574473094970082798742581878982),(1726,77078319244940828349309135),(1727,1144046262788169902),(1729,3173222820734921252885),(1730,68725181661209),(1737,463906499438460975),(1738,463924641380319239),(1739,2089231806845254059076751080964100),(1740,56631426162767),(1741,572019281995890735),(1749,563017030878896181),(1751,123709890928846),(1752,33853944789819433645621292),(1754,819738700769837077),(1758,2576138397605417973879515526840364),(1760,572017630178107414),(1767,69521536635570077278847113),(1768,1085494518890586238),(1772,2028468767024947240043588029317145),(1775,69521167687169556727668870),(1777,34088551882759),(1778,508963389319012425),(1784,563017579560869933),(1786,21103969142100037119945102567420575788),(1789,454914145604149273),(1792,572019281391935567),(1796,1139534415145738326),(1797,46196027622608640038666204618059489286),(1802,10810242428942808555524),(1804,52232909922324),(1805,391858252256043033),(1806,29139205824534),(1807,53329870921750),(1813,441397847553171511),(1816,35737685082132),(1817,38386715538020300755558444),(1818,46733606707253),(1819,75321446023236),(1821,2515298598248603998723620597235756),(1823,68723033915417),(1824,534854477731978009061391564837),(1825,118761685901462),(1827,4686035998007800373303),(1833,35737819324436),(1834,25994598616594405698773012),(1836,68723839320089),(1839,572025879736934462),(1843,999917878961709188),(1846,571992890830938160),(1849,571992890495377430),(1851,508967236401635369),(1857,72846340934460285912645768),(1865,139653010940109),(1869,562985691710398496),(1870,328789163828887559),(1873,2089249138005804045390101610545156),(1875,14905230449475850674213),(1877,1837528577726980174),(1884,901253294632539205489865859109),(1885,123709689569481),(1888,69827377766453),(1889,563017029805056045),(1890,1040455223679312073),(1893,563000534513369133),(1900,563012082607030308),(1904,302088200883787143912926838834),(1905,572025875844210733),(1910,572025879535558743),(1911,999917329071923353),(1912,68725852823612),(1919,119687788433222472697184272),(1921,9335137996365679403184),(1924,122609573044256),(1929,1040449724912705683),(1931,1040449724912951449),(1932,1148519072330678295),(1933,1148557009375518910),(1935,463926291520200745),(1936,454892702778163205),(1939,463901001746030614),(1942,463918595274121235),(1946,495452590436966473),(1948,391843405828882440),(1949,139103322218702),(1952,51682885181459),(1953,8389304373),(1957,4649011904371877331020),(1959,328780366661976081),(1960,47832447107091),(1962,328798508603834385),(1966,68009936535594184767340680),(1968,68725986893841),(1970,139652338819167),(1980,62127776063527),(1990,38386900045993434027507756),(1991,123709689569425),(1994,30829305680793252013326340),(1995,70126220505421030774784055),(1996,1144037465621504206),(1997,117662039179350),(1998,1071983720276877513),(2004,21762140573662811898560516),(2005,17531416839961858464342022),(2009,572013781216305199),(2011,454892702778335252),(2016,572024230469533775),(2019,1736791),(2020,1783478785128718412),(2021,2072663),(2025,2072660),(2026,990909029500002437),(2028,391847256133115929),(2030,572025878663061566),(2031,963883583378350217),(2032,6789226060324658446368),(2033,454892702644117512),(2034,3210062261837581459476),(2035,252568181091784311385539313736),(2042,29017540449518823783596048),(2046,28715419661567709145317420),(2047,8892344074404938391697),(2049,3800421132487614603289),(2050,549493036447866899),(2053,117110874079296),(2061,51131653275669),(2063,1842007985816510510),(2064,31131795439656287464644612),(2066,50583239294995),(2067,37782252628212986168188974),(2068,25993934493259411985842180),(2075,328789163828871193),(2076,727939572700690847966047551493),(2078,117107652853776),(2082,69827377856572),(2084,162179173105668),(2085,29017724939481407440912404),(2088,382843355748802585),(2089,34156176249234388490338350),(2091,454910297112125460),(2098,549493033964593171),(2099,172880058922299996417120099891054009958404),(2100,68723436593188),(2102,572024229798355023),(2107,563005484866117705),(2108,144128933514870791),(2109,454917444138770437),(2112,69826370871355),(2114,68010268698601747599925408),(2117,17531453724441157293981700),(2120,68726725271643),(2121,3136275291041106698257),(2123,68726724976693),(2124,571987392802971689),(2132,69827377619015),(2133,30830818381368988665061396),(2134,30829748429675369062522886),(2135,3578961118363446878225),(2136,563017031214809165),(2138,1819524072808636460),(2139,572019281995808830),(2141,222105442885678),(2143,67627347927078),(2146,1787976884513071108),(2147,56630687752199),(2148,56631426015279),(2153,53332018733109),(2154,69826370822199),(2156,391835709247488007),(2157,319781964573900807),(2160,62128782958640),(2162,37936372719621),(2170,69827377242133),(2171,572025877991931983),(2172,32989308690452),(2174,436884902144081945),(2175,508967236468842544),(2178,563017030409134125),(2180,20937612838337926415639070233078210578),(2182,30226134187202777844858884),(2183,9482765964655509372982),(2193,454896551404675113),(2195,9445746396066402181280),(2197,55528894382085),(2198,1026877343580725289),(2203,328791912607907865),(2204,436889299586457625),(2205,454899300049428500),(2206,508958989997170729),(2211,69827377635407),(2212,495452590168531017),(2216,175654130839355399),(2218,56629546967087),(2219,77380587354569826074599492),(2226,1015860),(2227,508966136890007593),(2228,62128917159968),(2229,53331481927712),(2234,2072628),(2238,97926681115942210632744964),(2241,1044962121572868231),(2243,77378373754333265394868369),(2245,26391030702085),(2246,4685981958111276490793),(2250,51130847756321),(2254,238713322386694149),(2255,110621398517234025747955790),(2258,51130982113313),(2260,1837530776884461600),(2261,572019281995980887),(2262,2072676),(2264,34155696606866874814832713),(2266,1744948),(2268,247613700556333164107648778244),(2269,1842001386330562566),(2270,563000536124137532),(2271,3800421132488487018521),(2272,1463717709329129476),(2273,2398351474449956642822),(2275,2089303610390326816050881071562756),(2278,797206957395509303),(2280,8781695141207252517064),(2292,83014805782536),(2297,37782363308677425270931460),(2298,13429734148748914237484),(2299,56630687965263),(2302,572025879736918108),(2305,79169199546393),(2307,3136275284443231625238),(2309,4612194980714175078420),(2311,68725651185689),(2313,69827377897573),(2314,563009333156831302),(2317,138552692973661),(2319,67625804152854),(2320,4685981937217938071569),(2321,572025879736737840),(2325,1769943792292634630),(2326,4612140932571314167849),(2327,77076031272140709898616880),(2328,563003284903239712),(2332,562985691240636452),(2337,53327991832584),(2338,59927746158624),(2340,68723033800729),(2345,980486292923918516938743005188),(2347,1013430327178879126),(2349,29140346839060),(2355,138553499295951),(2356,38387453493360987906490416),(2370,572024230267854903),(2378,968375087236694163),(2381,77077913344508114606137545),(2385,2089338270595290063989420543066116),(2387,247727118711201797),(2390,1753300),(2391,35738289045529),(2402,563005483926495240),(2411,563017030140936269),(2415,508960090381541455),(2420,68723168157716),(2423,1876020),(2424,4685936895723972141081),(2426,21104030036376312445122396702735024172),(2427,1040450275608043655),(2431,572013781216280623),(2433,139104327958615)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2700383 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25fa0fcc4bf1179 0x99e0818c3304ce 0x18440aa8b7b1246 0x25ac133893e850f) (w 0x99e30892a7050e 0x42a144c5ad0021 0x154444b873105ea 0x4d40818bb71e9e)) (q (w 0x243c49f82230692 0x99c45e828912c6 0xdd4545801108da 0xa1c5cd80f08217) (w 0x4d600888cd16f6 0x1cd40148a8901e1 0x22f4466846d16f6 0x42c0d88011026a))) (q (q (w 0x1d248d8410b9516 0x4d61b38167016a 0x481c0aa80611245 0x4439b848f16f6) (w 0x99e704891680c3 0x1fa030c0610215 0x21a03fc2d70362 0x182043ce73024a)) (q (w 0x412a030c10b00fe 0x337c03a807f89b2 0x40c67880f1081e 0x42e11489e280eb) (w 0x3a408585bf1849 0x103c03a84ff2096 0x40c6788ad901e2 0x18603088cc80eb)))) (q (q (q (w 0x3a607d83951ca9 0x26ec60390e11345 0x17043e986f70f76 0x13e49078c490d36) (w 0x2b7c085c74301f6 0x233c30885190e86 0x264c1c980f48453 0x6c411442879712)) (q (w 0x3aac4dd40e981d2 0x220c37e87fb2152 0x339419189951032 0xe240998dab14ce) (w 0x42099c74315be 0x41a030c06101d2 0x81c5ad40e99892 0x534560832b0c02))) (q (q (w 0xc0435780e901de 0x141c3408a0a820f 0x366c267836709fe 0x3eac23986628453) (w 0x42ec1ba819118e6 0x39547a786c906fe 0x39540ca815f00be 0x8a454588c10206)) (q (w 0xc620c8c6c90c22 0x3ec144d25b140a 0x42146c6c9032a 0x24fa0c8c0610322) (w 0x2c6418c428f96f6 0x13fc639429d92fa 0xa740ce82d91bb2 0xa3c0788417082a))))) (q (q (q (q (w 0x1b2419b81b11516 0x51a14ec6110452 0xebc94290b70e92 0x349432f41478d92) (w 0xf4c4c5429f8cba 0xa7c3978727062a 0x3f4c4664147828e 0xa3414e8103054f)) (q (w 0x212c0a38118851b 0x51e36490810ff2 0x1eb42238a1522f9 0x40c07f80ef02a6) (w 0x42043fc8819028e 0xa3400841478d92 0x252a0c8c19100c2 0x654144426784ce))) (q (q (w 0xa260818c3a832b 0xa360aa80291221 0x45520c8c191119d 0x5dc3dd8d9b08e6) (w 0x31240af8e550712 0xa763a18adf1cbe 0x3b48a38b2908fd 0x1d0c8588b631346)) (q (w 0x40c3648b710d2a 0x304c0ae40ed81de 0x366c8aa844708e6 0x3b477883810f76) (w 0x3fc077813302ee 0x2d8c72f829d0206 0x42a076c74315be 0x4ce3a18adf02ee)))) (q (q (q (w 0x1d0c56f8c9b028d 0x1844467813301da 0x3b603080110322 0x4ce223820b0cc5) (w 0x2a2c2878075051d 0x65203ac61115b2 0x4bc403a41478d92 0x2e2c2838eb880eb)) (q (w 0x2d2c03a82d71cee 0x1fec3d78861026e 0x51c43a82d90ff2 0x4cc978807302b6) (w 0x1d630882290d92 0x40da0aec737051d 0x57416b90811d4e 0x3fc07788cd0f5a))) (q (q (w 0x184411480750206 0x4446786c90266 0x233a030c0ed00c2 0x68c07680610286) (w 0x1fa481c8a7480c3 0x114439b896a80eb 0xcc46740ed8aba 0x9d40ef413388da)) (q (w 0x6148aa87ba8287 0x1820bbcc491cbe 0x47048be41338266 0x5a60b481328323) (w 0x224a0cac3371109 0x65458281a3866e 0xbd433488ba83bf 0x18485581df0396)))))) (q (q (q (q (q (w 0x4600881330f22 0x2cdc39d8c531235 0x72e1ca83150e56 0x22f20efcb1d0629) (w 0x1cec46386950522 0x5a409980090022 0x1840b4814301f6 0x4604f88fe8013)) (q (w 0x74204fc14f0321 0x77c39786951bca 0x110c00380fb1c7e 0x240b48061072a) (w 0x18639490568013 0x24f2004c0091195 0x41a099c1030e6e 0xd444e64107a132))) (q (q (w 0x2c320a1c7bb12e2 0x1cfc8dd8c4510c2 0x2fa0a7cfe5048e 0x45544e640bf8206) (w 0x15840c28b2313c6 0x31242218449186a 0x226a0c8c0fb02d3 0x158c23e40098012)) (q (w 0x2e6c00a873311de 0xc0406788330002 0x2e240b787e9137a 0x2e240c683dc83a3) (w 0x4d4856837906da 0x28c41d784cd1bc6 0xd9c14f41358602 0x636364872b0e5e)))) (q (q (q (w 0x82e07d82651189 0x8a649b80511269 0x2332105c20b1175 0xa4c4a5424785fa) (w 0x154c4c6915684eb 0xa461478a5d1236 0x7fc12a82f910fd 0x1cd41488a311eaa)) (q (w 0x19f4180846d0f26 0x74c5c48377048e 0xbe412a429d937a 0x424c518889703fe) (w 0x74c14e893f1242 0x91c33e8301137a 0x232412383590ce6 0xa7610580091516))) (q (q (w 0x177c0ca8fff0021 0x2a242a940118afe 0x40c35485b50e6a 0x243c88780111206) (w 0x82c308829d120a 0x65600486f908da 0x2442105c0711185 0x82a14ec905000a)) (q (w 0x460c0114195832a 0xbdc1a4854104aa 0x22f4011c2230cfa 0x2a2c02888c4853f) (w 0xa42156c8c308da 0x2974081905106ee 0x11a44634291851e 0x3cec39a87931182))))) (q (q (q (q (w 0x2433e822309ea 0xab44648a8b119a 0x251a0cac8c3032a 0x252a159c965000a) (w 0x2ada15ac96b000a 0xcdc44b42b98446 0xaee17b83490086 0x28f20cac98f0329)) (q (w 0x3fc0a6836104e6 0x448c7f182071696 0x2b540ee8d0b06e2 0x44e489b894f120e) (w 0x1322103c19500e6 0x2d2c56a8073233a 0x2b6428742c183ba 0xc7c89c894f01f6))) (q (q (w 0x81e0ca8735040e 0xbf435780870521 0xa42163c7930602 0xb1c0db80291572) (w 0x1e4c23687370e6a 0x23340ca8009040e 0x1cd439b81ce836f 0xad413a846d000a)) (q (w 0x6564c78195036e 0x467c36c85ed0491 0x6de3a1923119c2 0x2194433922b0805) (w 0x1ae477181b71576 0x53413241b78e86 0x35348a3919e839f 0x54c01f856108fe)))) (q (q (q (w 0x1fec14380f510da 0x264456083b318fa 0x3b8c0db81cf11be 0x65446287430d72) (w 0x411201fc0090df2 0x22ea0e7c3930d46 0xa7c461403f807e 0xfc46282771192)) (q (w 0x6da01fc1950012 0x41e0398717020e 0x7741b890690285 0x22ea0dbc0730e2e) (w 0x65400486f9020e 0x902083c8c5007e 0x81e3a18c070616 0x50c62283310155))) (q (q (w 0x1cc103871704ee 0x1be40ca831f118a 0xfe01f81070012 0x2ae45d85190329) (w 0xd2401180430345 0x2446188bd05ee 0x47a2083c0ab007e 0x1fd4182834109ee)) (q (w 0x1fd2132c185062a 0x231c21d91050226 0x156c39d840d138e 0xeac13280eb01de) (w 0x19f411182ed074e 0xc8c3a188c90afe 0x44e1c489950b6a 0x230205fc743017d))))))) (q (q (q (q (q (q (w 0x230c37c80bf0226 0x65400480ab020e 0x364399403f807e 0x3114586885b0c7a) (w 0x6dc0a183031892 0x1cc10387170e86 0xfc0ca80090df2 0xb0205fc0ab063e)) (q (w 0xeac6d88fe307aa 0x36ac17689950972 0x2ac18f80bf0712 0xfc0398717040e) (w 0x6543a180090df2 0x6146248142807f 0x23242f880d0817f 0x19f455b40d1918a))) (q (q (w 0xc7c48e891915ae 0x3641a480d081b3 0x3460558009007e 0x19f411183e504a9) (w 0xbdc1a480430346 0x65405580d1117a 0x3ec05f40ab8012 0x2ac0a78073040e)) (q (w 0x2437c803f032a 0x2ae13b88c4807f 0x245a01fcab9007d 0x82a068c923000a) (w 0xfc46740d9807e 0xadc11288ba820f 0x232433e81070dbe 0x28e2083c0d90012)))) (q (q (q (w 0xa0c463411383ba 0x6f46228113117a 0x231403981eb04d2 0x157423688c9119e) (w 0x1be401f80d9029e 0x44e0048195020e 0x1e3445e8c3d1355 0x53c08988c9119e)) (q (w 0xfc0ca80090df2 0xfe55c80d9020e 0x16d479d84d11985 0x4414781030d52) (w 0x2413d846d0052 0x36615d890e8023 0x230c00482470022 0x2662008c8bd055a))) (q (q (w 0x3b0400841078702 0x2e8c6324113918a 0x17e42cd90910d26 0x27344b8884b0daa) (w 0x18443a187bb0ff2 0x43243978e3e829f 0x1e640a786d7139a 0x146417b81851892)) (q (w 0xfc004811301f6 0x1b541fa40118022 0x1fe44e689711096 0x4445e41138f76) (w 0xde487c40118416 0x4655c8010829f 0x13dc223893922f9 0x6163fa88190f5a))))) (q (q (q (q (w 0x20643d6844722f9 0xeac85a80cb2546 0x32e1ee83e3099e 0xf820c2c1850ff1) (w 0xde40c2829b099e 0x6560028288830b 0x291c3968c552485 0x24820d1c44313f6)) (q (w 0x2e04147873701b2 0x1c0b481a301b3 0x1b5424641a393f6 0x17c42259149130a) (w 0x3620dbcc351e5a 0x1c0d181b70322 0x118448740d993f6 0x1c0b482a68347))) (q (q (w 0x32e0c280ca837b 0x32b4398809f16bd 0x49141f182710626 0x3fc79680cb070a) (w 0x110c00381b70322 0x11fc2fb8b828197 0x5340a9898508fa 0x6f40db80cb0376)) (q (w 0x110c37c8c3501b2 0x206402f917c8197 0x17e3ec87e10f42 0x19845af803b08dd) (w 0xc5c39787311e6a 0x2bba01dc44303d2 0x26f45c488df04f2 0x3666248f2d025a)))) (q (q (q (w 0x1cbc79a846f0cc1 0x7418c83170726 0x110c000806908fa 0x5240ef40699892) (w 0x17c01d81498726 0x312406c85e700d2 0xa9c79680070886 0xee06580070df2)) (q (w 0x455429f8cb12211 0x196470d898515f6 0x3cb4221812d1fb2 0x137c119910880bf) (w 0x2d7c57d872d0a7e 0x1a67968443130a 0x4ac04f922b133d 0xec07f805f00d2))) (q (q (w 0x1c22186f90196 0x4601f80090022 0xee0ea925b206d 0x1d7a02fc7490bf1) (w 0x1eec42582410cb6 0xcdc1bf90bb18ea 0x111c43a843f2272 0x4bc4039819f0076)) (q (w 0x46402f87708197 0xf5c4258af70cb6 0x21d4065897b07a6 0xec6788447087e) (w 0x17e89c8073033e 0x21d418a872f194d 0x439455e81148197 0x31d440c9037009e)))))) (q (q (q (q (q (w 0xcdc1bf90bb033a 0x56c01d80cb19e2 0x2a0466f84ad00e6 0xec978819f0a1e) (w 0x82c55c805f00e6 0x4401f80090df2 0x17e0ca82b4809f 0x31b2027c0fb009d)) (q (w 0x1be461a85f110f6 0x46fc25683bd00e6 0x32e2218cdf23ee 0x3665c08a8b051d) (w 0x48548fa804d10c1 0xec00386f901b2 0x185c2878f4b1572 0xef48018cf10076))) (q (q (w 0x337c8fb91bf095a 0x27a01dc0cb0886 0x1a401d80ff113e 0x337c8fb84ad0196) (w 0x13c22191bf000e 0x2437c803f0022 0x9e44de40099136 0x351473640119712)) (q (w 0x17c44e4403b870a 0x4c46f192c50bee 0x1fd44c1801b0eee 0x31245c481d103ca) (w 0x6e3a186b9137a 0x451c5cd801308f1 0x467c3fa90c52152 0x1d0c35c8ccb01ce)))) (q (q (q (w 0x1d0c7c684e08027 0x11242098248807f 0x13661a84430ac2 0x47cc79a84df12d9) (w 0x7841b287270e52 0x29040978ecb01ae 0xe4c2218301218e 0x29d40da8efe809f)) (q (w 0xc846168e9b07b6 0x1cf491c80191d46 0xe2418090c71b26 0x20a485a901a80d3) (w 0x158461a899502d2 0x27e1c484430892 0x14142e491bd08ed 0x36687a81688197))) (q (q (w 0xc04027921f01ad 0xc2c527404f8886 0x11da06bc743180e 0xfa073d0a9228e) (w 0x265419183ab0972 0x2e2201fc213208a 0x2422035ca4100d6 0x240448589051f3a)) (q (w 0xc042cf8ab2822b 0x1c246018c010f76 0x2f546a68a6f05ba 0x1ffc3fd883d0ff2) (w 0x7d446341198fe2 0x5c408c412b822a 0x154c4158e2a8233 0x1f9c3f68615107e))))) (q (q (q (q (w 0x85c9538b9b01fe 0x30bc5248de31f2a 0x332c1d989990bda 0x54c0a680408263) (w 0x854226859f0c3e 0x18f460180af1a9a 0x14243e087e5103a 0x1f643f087e30a22)) (q (w 0x6407781e90336 0x25f41898315044e 0xdfc3a580f70606 0x1c22020c1190262) (w 0x31ca057cbd50552 0x20c4399876921fe 0x42b452480af093a 0x45cd82dd0aa6))) (q (q (w 0x7a40d791a50006 0xc0407d89bd0806 0x1ffc3fd883d1076 0x2be3fa87dd0fe2) (w 0xc1400080150685 0x3ec18c831503d2 0x253c014895c8233 0x278c3a48cc68263)) (q (w 0x1c0c38282dd0a06 0x1fc440587ff17aa 0xedc2fc877482d3 0x258c0148950830b) (w 0x45608a813103ea 0x5a424d849d0309 0x202c05781150d8e 0x1043fd87f1109e)))) (q (q (q (w 0x17e429d882e815f 0x1fac41f884b0e66 0x378c10b87e70fda 0x435426f8c2f1492) (w 0x1d2c1818ccb0766 0x241c22c8c968263 0x23244948943129e 0xb644be88cd02ba)) (q (w 0x2bc09881150d8e 0x142461040418082 0x59c3a485f30e0a 0x1b4435c80b518a2) (w 0x22ec64b88c6815f 0x2bc464812b1642 0x10414a87650df2 0x438425889a2815f))) (q (q (w 0x1b4462881670e0a 0x4c609b85388257 0x1f3c0f480030002 0x17e4423884f0fb6) (w 0x1bd426880fb062e 0x1d243ba812b022a 0x2bc1b384cf0e56 0x1be402082950da2)) (q (w 0x31845c440418eca 0xc0407d8e1f2256 0x29246f18f94815f 0xc0c1bf8314822b) (w 0x1fe46a691a88257 0x6cc0b8812b0ff6 0x4544560413781f6 0x26f45c481870252)))))))) (q (q (q (q (q (q (q (w 0x61618080fb2256 0x22e4397864b0685 0xc0008f2103ca 0x69c06d8a74830f) (w 0x21ec0d780591c3a 0x12dc256870905ba 0x17e405380fb0966 0x1fec42789e320a6)) (q (w 0x4ac3fa87f10ffe 0x41e470e40a781f6 0x190c18b419181f6 0x1cbc187864c832b) (w 0x28c38481ab032a 0x1c22051c51305ba 0x2ec05e8305032a 0x6bc02c81a714ea))) (q (q (w 0x169c21080a310f6 0x1dcc70c85a30b3a 0x61c053849d0e92 0x1fec41d881b0fea) (w 0x1ffc3fc87af0f7a 0x1eec07d812b0fe2 0x562051c0fb0256 0xa446240a7a0f2)) (q (w 0x61e36780a2817b 0x61a0cac2671285 0x4dc0048041030a 0x175c06d81a6830f) (w 0x2ec70e855114ea 0x21ec0d7864700b2 0x44ac18b82dd0e06 0x1cac39490e109aa)))) (q (q (q (w 0x127c24d87710eea 0x1fd442287ff0f76 0x28c09587fb0fe2 0x28e147893680b3) (w 0x6140c380fb00b1 0x2ee0048041026e 0x83479086c51a9d 0x36e18080b5076a)) (q (w 0x1e2064c5110191 0x128439587b91e42 0x382a03cc3a10fee 0x1c1c60187b90f9e) (w 0x57c0c880790532 0x3240d98e1f1872 0x1e63688bdd01b6 0x350445f40db81f6))) (q (q (w 0x15440c2c0a31192 0x65426a87030c8e 0x358438141878bd2 0x61c4d1419f8d2e) (w 0x6120c3c041062e 0x17a40cf81870206 0x1c9c39487490eea 0xd9c26781950e56)) (q (w 0x10405d86d101b6 0x137c8d440418012 0x6cc09587fb0dba 0x1ffc28882dc8177) (w 0x2f543f887030e0a 0x257a06dc1710256 0x88c4a68933136a 0x2ec06d4171960a))))) (q (q (q (q (w 0xb743558d528177 0x142442a88611002 0x1f8c3ee85110a02 0x1ac520819b0fb2) (w 0x4545168c1d06d2 0x2ec08180ff01de 0xacc0b8829d0602 0x24cc94a81f08177)) (q (w 0xd245828223129a 0x36c057829c81b7 0x2ee15980bb0c7e 0x654002828d12ad) (w 0x4a9c7d44185856a 0x4940d9818782be 0x2e240648a510252 0x32614e83011846))) (q (q (w 0x61405d82b302e2 0x18fc06d80c882e3 0x61405d82b302e2 0x22f4004804101f6) (w 0xebc1378a548083 0x32675d8b7c8177 0x292206dc14f041d 0x2e2406d83d304de)) (q (w 0xc09840db829e 0x10655c80408007 0x64495386ff1311 0xc040d980af0256) (w 0x2840d340af937a 0x1f446a781830b96 0x30bc0d98403030e 0x2d41da820d0e92)))) (q (q (q (w 0x3ec05782630d72 0x8c48040a18012 0x4c667f80af9226 0x5c648b80551209) (w 0x4c40c3c1231c3d 0x2446580a102e2 0x230402088c90eca 0x7488640a1919a)) (q (w 0x64453c8623045e 0x6cc1ab85c71386 0x15445e41318206 0x1e8c3b281719176) (w 0x2484011890e8337 0x2843d1819b1296 0x10400488cb1192 0x244c17e89288143))) (q (q (w 0x2b144e7888e8337 0x11640d780f1081a 0x48c5f880b4833f 0x67c20181590fea) (w 0x3ec09587370146 0x2334464819b08b2 0x247402a890a8337 0x8c483419f92c6)) (q (w 0x9ec57040239232 0x14b445e842905ee 0x11640118585004e 0x66c0cf867d015e) (w 0x232c3b280a1032a 0x28610580410012 0x10342498f090af9 0x48c60980df0aa2)))))) (q (q (q (q (q (w 0x56405380571116 0x1cdc460810302be 0x22fc46684590cfa 0x3e446588c91186) (w 0x480c0af40f9837e 0x3aec5be80570126 0x254c33f81331d8a 0x4ce49789671292)) (q (w 0x2234447879301c9 0x95417c8889112e 0x6ec0a689bd03a6 0x31442f483e1035a) (w 0x7fc1bc80bb016a 0x2954739835904a2 0x2418f8301075e 0x9c46240b5879e))) (q (q (w 0x2a8c587808081cb 0x19f445d88c50b0a 0x230c09988bf08b2 0x2324099867d016a) (w 0x284020800901f2 0x25240028968816b 0xeb48578fa881f3 0x57c06d80a70dfe)) (q (w 0x4a9c39b89410206 0xa7206dc005037e 0x36e15980db03da 0x3c6c1d38c7121f9) (w 0xacc1e780db129a 0x58c02b8aa481b7 0x1402f89331546 0x17e15a8787118a)))) (q (q (q (w 0x253400682ab0381 0x23143c3805f124e 0xad407c867d01b6 0x2405080b50566) (w 0x5543f940418082 0x245402a890280bf 0x222c1178c128143 0x387c0af80350b8e)) (q (w 0x139205ac0fb0366 0x174470a40db961e 0x37c11781e90aa2 0xd44458c131696) (w 0x4ce081815902be 0x16dc0ff85e91aa1 0x1020b1c3af14aa 0x2445f4041931e))) (q (q (w 0x67e07d80108337 0x2cc445d40418082 0x48c2c0815b00ae 0x271c45d405799fe) (w 0x66c46484590cfe 0x10646682930082 0x17c0af81b312a1 0x21c59f891d046a)) (q (w 0xacc07d89bd03b6 0x1abc043405f8aba 0x61c07240878602 0x419c70f418799fe) (w 0x342c18086af0256 0x2cfa0d3c9bd16c2 0x69a0d5c9b503fe 0x253a0d3c1870ce6))))) (q (q (q (q (w 0x342c0d5891b02aa 0x69c05181031526 0x66c020805f030e 0x15741058041010e) (w 0x3edc610405f833e 0x1c1c6098501060a 0x467416186d1083a 0x4dc8b481911872)) (q (w 0x284043ce1f0366 0x142ae80fb016a 0x40c3138b72816b 0x2d600480b482ab) (w 0x5543cb85b51795 0x55608188ff120e 0x28c0aa80bd1179 0x10455c8187016a))) (q (q (w 0x1c402f88c90336 0x2f840339048816b 0x97c16782430432 0x15448d40bd83aa) (w 0xc6413f88571212 0x2f405081030e6a 0x7545a58005030e 0x24464819b1572)) (q (w 0x233405a805f0082 0x3ce2020c8cd0526 0x17e0968ac1061a 0x17c40df8f410349) (w 0x6cc8ce8126816b 0x4a9c51e40bd9c3e 0x4ac0088129024a 0x4bfc07d8e1f0366)))) (q (q (q (w 0x1072092c20b0602 0x366c14d80791c76 0x45a461c8147026e 0x2402080fb0366) (w 0x104092800502e2 0x3f2c461820b0012 0x3ec56c808680f3 0x4bc40988940810f)) (q (w 0x15740434125801a 0x10403c8737024a 0x4c405041278012 0x1cdc092800d024e) (w 0x286004804100f2 0x21e05e8125010d 0x2862ae80a10415 0x68c228808700a9))) (q (q (w 0x3409280a116d2 0x10400480790e6e 0x1c49240799572 0x2a7c4944087924e) (w 0x365a050c0e51226 0x3c40ce8b9b045e 0x1fd44bf83010806 0x4497f81030256)) (q (w 0x28405181030602 0x133c03f8774817b 0x4cc58b89a11f56 0x16fc2e882791646) (w 0xc145a5822f062a 0x29c70e812b1826 0x1fe081815f1116 0x40c40983631559))))))) (q (q (q (q (q (q (w 0x740ce83d881cb 0x12b4639401d9362 0x40c364814702d2 0x36642568c20824b) (w 0x366c20e87270e92 0x51c092829b06ce 0xa5c20e41258206 0x49458b80590c8e)) (q (w 0x1b240a3818d155a 0x1fc07881af02e2 0x4ac05e855d0eca 0x16605080a30206) (w 0x206455e80df116d 0x3943ec87e10f42 0x1c0ae407f8206 0x16405ec2a3032a))) (q (q (w 0x2ec4664866280b3 0x15442df85d11646 0x197a072c0df045e 0x1eb439687f90dae) (w 0x467467c80e52372 0x2b6470e815f014e 0x108a053c1030256 0x1eec40c8dbd0936)) (q (w 0x42fc1b340e58ff2 0x7436480e5040a 0x157405380f102e2 0x4ac56c92f10eca) (w 0x2f405080a30206 0x4a8c527401d80b2 0x3edc5a591952042 0x77431d907b0c4e)))) (q (q (q (w 0x40c56c812b003a 0x16405e80a10146 0x740c280d0803b 0x1e455c80bd0aba) (w 0x1fa00ec0410012 0x5640af888b006a 0x7446640418206 0x2fdc01b8ac0803b)) (q (w 0x5bc62480f501d2 0x15c46140379712 0x1bdc5698a5280af 0x1664e689711802) (w 0x250203ccacf0039 0x1a14216407f801a 0x5bc2dc89948143 0x3fc8dd8a750942))) (q (q (w 0x25c496b822b0132 0x30142f882771e82 0x28e3a1844b20da 0x42a053cdf11d85) (w 0x272c46040bd8a32 0xde35c803681a3 0x244648057117d 0x1d0c953803680af)) (q (w 0xc1483240378292 0x104445898d1826 0xd401b80571182 0x743a1815902be) (w 0x2f201bc0090416 0x1e400e820b0292 0x1f143f181188083 0x15e353885b10c2))))) (q (q (q (q (w 0x2be49380af1259 0x2bc011852d2109 0x1f4c15289bb0bd2 0x2fc25c85b50b82) (w 0xe5428c9045132a 0x230c46588c90416 0x7401b81ad0082 0x230a011c00900f2)) (q (w 0x2445f88c507ee 0x8e011810300f2 0xc9c33190a9089d 0x31f40008539104a) (w 0x618092ff019e 0x1f6c3e7800303d1 0x1cbc40f8827062e 0x42a431290c9089e))) (q (q (w 0x52400081770132 0x1b245b886951cbe 0x328c02b40018416 0x265482285c10baa) (w 0x31240a4839525d2 0x8c07d820b0002 0x2562000c01d0012 0xe10e80a1141e)) (q (w 0xc49d8a0f16c9 0x7a400a815b0246 0x4bd441683a70fba 0xe34981d30e86) (w 0x43dc00181cb16d1 0x411460587310baa 0xe5471f9249132a 0x312485581ef0aba)))) (q (q (q (w 0xe01980070292 0x244c4998b051201 0x2c144af4023925a 0x1a54050821d12b2) (w 0x49240ef81d30d26 0x1fc01188bd072a 0xe8558003000e 0x8e489801f1201)) (q (w 0x22f4019c01f1175 0x42ac020c8c5006f 0x7400480fb0006 0x7da001c00100f2) (w 0x3ecc77183b30a72 0xc047ec812d0cb2 0x14e412240578e86 0x5dc86485650e5e))) (q (q (w 0x27ac3ee91bb0ff6 0x2f3434a882d0942 0x2d8c56f8b712162 0x1d0c72f91ab0d92) (w 0x15c02080570892 0x15ac7a585688083 0x1cc42e085d51e32 0x15e1a48e3f241e)) (q (w 0x2be48989331202 0x257c52f80571235 0x1a4c34a80af0142 0xe5492481df03a6) (w 0x1464003807f0df2 0x8c49440a18082 0x255c02b8906815f 0x146405080371232)))))) (q (q (q (q (q (w 0x400180fb0082 0x2ae403c801d0012 0xe01388c28003 0x1cec94d8d7d1b5d) (w 0xc45f40418b5e 0xb5c91140038012 0xc8c0ee842b1396 0x173c0a4814f0632)) (q (w 0x15e1c481031506 0x116406d40799182 0x2f6634816e8143 0x412a01bc009006d) (w 0x2d8c08990b1227a 0x31240a487430d92 0x231c05088c8819f 0x22ec37c85850eca))) (q (q (w 0x184401b8097019e 0x230408180791186 0xde00e80010006 0x1e60748235167d) (w 0x168435c80979526 0x23040818149006e 0x7400080030e86 0x386436785f8806f)) (q (w 0x1fe44b889cd1096 0x42c482540a18f76 0xb0c36892231376 0x5243a180af0142) (w 0x426404b40a19892 0x28408181490b42 0xdc492810300ae 0x400486110006)))) (q (q (q (w 0x1e9c0b74003803a 0x35c1fe8b4b1472 0x231462f88c703ba 0x2ac39d88c30b02) (w 0x5dc77040379892 0x564227830501be 0x353c30b882114ea 0x1744dd90b10bda)) (q (w 0x81c36889e500ce 0x31240a480590f76 0x15e3a180f72416 0xde0558037118a) (w 0x41a43fc81cd0285 0x25140ee80d7039e 0x3004679882880bb 0x41a43dd87f90d42))) (q (q (w 0x231c0ee80d70736 0x231a04bc5810e86 0x1744628097039e 0x3bc07f80ab0e76) (w 0x2e5c1304037806e 0x1763a18adf17b2 0x3e6a02cc7bb00b1 0x231202ec94300ba)) (q (w 0x2b7c02e873b012e 0xde0558743006e 0x1764cc81070179 0x3b8c84c80791379) (w 0x426402e83010d5e 0xde01b805d9dc6 0x3c7c6568c011781 0x41a40a187bb20da))))) (q (q (q (q (w 0x1d0c0ee80d7039e 0x17140a4817280f3 0x9dc03c88c10206 0x1e4339805680f3) (w 0x401b88c504ee 0x174001801d0012 0x2445f801d0002 0x7bc3508ca28007)) (q (w 0x73c1cd90690286 0xde0ee869d01ae 0x246a02bc3890461 0x2ae439d8909003e) (w 0x1d201bc58b006e 0x20f480287ad00ce 0x1fe43fd87f51cbe 0x436402b8c490132))) (q (q (w 0x3fd2033c74315be 0x27942fb806d2162 0x19c32b81650da2 0x4364624805703de) (w 0x9ac07d874315be 0xde2c58611006e 0x426477183b30eb5 0xde01b8fd900be)) (q (w 0x15e86c814900ad 0x19e2fb8e0121ed 0xc45f80371f8d 0x26004801d0002) (w 0x231460280a3017d 0xde07d805f00ae 0x15b442886fd21b5 0x5340a990970aaa)))) (q (q (q (w 0x3f7404c80591e82 0x3bb42f880b500ba 0x2b7c46280c3180a 0x2401b80670e86) (w 0xe000801d0006 0x77492440098416 0x15e39d88c6806f 0x24003807f006e)) (q (w 0x600e80010006 0xe2001c26b00ad 0x260ee922d198a 0x21c2000c0011135) (w 0x16bc0408e831752 0x294307401d8b16 0x23da01bc3890d2a 0x1668c68f271a12))) (q (q (w 0x287c09e887708c9 0x13c446289490422 0x40fa8c970df6 0x33341e68a3680bb) (w 0x22f202fc2f70f32 0x14320805f17be 0x38d449f40678002 0x17c39a8921121e)) (q (w 0x400286410e76 0x19b436390d480db 0x29546f181ff0e3a 0x247c03ac3af0076) (w 0x3e44868967013a 0x1b6002800100da 0x18ba03cc1c902ad 0x1e645098a3703fa))))))))) (q (q (q (q (q (q (q (q (w 0x25e4eb808185ee 0x26633e80951545 0x437d8bdf1175 0x242414589028143) (w 0x437d80991202 0x52c0c58e308147 0xebc6f183010002 0x3c0c1bb91cc814b)) (q (w 0x29405140ab87f2 0x28e03880a11516 0x1e6402f8a21146d 0x437d800505ee) (w 0x2be3a888bd00bf 0x2d6487809d11fd 0xfe205ec05f1241 0x2f408f84a90c56))) (q (q (w 0x180c05a8a8b051e 0x437d858704f6 0x322051c0a3015e 0x232a057c0950cfe) (w 0x231446488c30146 0xe2460588c68147 0x2f637d8000816b 0x22ea057cec5015d)) (q (w 0x230c46480bd817a 0x2fc09a88be817f 0x28c46480b5015e 0x2332057c8c30002) (w 0x239c45e80b5813a 0x28c4618001015e 0x302a051c8c300e2 0x28c46240af8712)))) (q (q (q (w 0x247c03388fe8147 0x19c02f88ca80cf 0x17403687510142 0x233c46180a30cf2) (w 0x17646180051192 0x2f2010c34d0041 0x17e33c800500ea 0x22f2033cb351181)) (q (w 0x17437c88c300be 0x1cec03380b50146 0x232400088c30146 0x17646288c300e2) (w 0x22ec0008a1f0421 0x5aa00ec01d0016 0xfa02fc001069a 0x17c4848901039e))) (q (q (w 0xe2400e82ed074e 0x1cdc466805d118a 0x17400388c11196 0xac1ca8b4e803b) (w 0x287c490808904b2 0x26cc111821103ae 0x23142c687370296 0x23fa015c67d0002)) (q (w 0x1d94462802b0102 0xae000814b1366 0xac48681d7123d 0x1502015c001118a) (w 0x19f411182110272 0xac49e8b6516d2 0x4003855d003a 0x2f7c466401d80ba))))) (q (q (q (q (w 0x30445e402b8e6e 0x1594477405f8002 0x3e3496285610eee 0x1fc43f388650026) (w 0x6c3a186b90602 0x64c62240139dc6 0x6c009838106da 0x174771891b1226)) (q (w 0x25c0004013803a 0x248402f80128037 0x231433e802b0036 0x232c39b801d0eca) (w 0x4e02e80071182 0x7600081d71179 0x2d04466402b9176 0x23040098737118e))) (q (q (w 0x233a009c05d000e 0x12a202fc0010236 0x2e6401884571ba2 0x1c03f858d012a) (w 0x35f48e840678002 0x19f403388cf0dbe 0x4c03f87370aba 0x232c02e88c5000e)) (q (w 0x231c5de88be80cf 0x394a036c87f119a 0xdc466407581d6 0x163439b8067118e) (w 0x2314003801300fe 0xac033c00100ba 0x2314009800700fe 0x6c491408180ba)))) (q (q (q (w 0x1e3467388bc8037 0x6e003807f0036 0x3b4044c3951531 0x1fc2c6895f12d2) (w 0x25e00088c5000e 0x163448d80891241 0x147451b40898002 0x2863c889d70392)) (q (w 0x3ac463860f1199 0x22405083771712 0x20400d80971196 0x1fc39b858d00ce) (w 0x446280070026 0xabc12d401380ba 0x325c05884f11fbe 0x19e41a6822303ea))) (q (q (w 0x43c0bf401b8042 0x4a010c00102f6 0x17400388c10e76 0xc443480408027) (w 0x4c46440318b1a 0x504126817c8027 0x4bdc5dd88bb069a 0x10600088c30b06)) (q (w 0x22ec000805f0035 0x22ea00dc0410aba 0x4c33c801b0572 0x355200dc0410ca6) (w 0x142c245808f13da 0x231c465806d0712 0x88c00088cd117e 0x445d834d00be)))))) (q (q (q (q (q (w 0x6c39b86530026 0x73c057803e80bb 0x242448081a30712 0x6c02e85f10406) (w 0x194c009855d0002 0xaf443c401b8082 0x88c571825b035a 0x2542c788bb069a)) (q (w 0x6e00d867f0002 0x233401fc8db0025 0x6c32987370083 0x684009405d8416) (w 0x22f402e801b0ca6 0x143403284808037 0x194c01f820a80bb 0x2c14467403f9516))) (q (q (w 0x6e01f801b1176 0x6a01fc8db1199 0x2a2c32980131d82 0x391c00389148037) (w 0x4c461800d086a 0x251202fc01b0ca6 0x2ec39a86b900c2 0x378c11488f3029e)) (q (w 0x11441d7803b1f2e 0x17c466808716d2 0x4c308800d0cfa 0x452030c01b0ca6) (w 0x17c461680dd1a76 0x1961d780132606 0x3542e1816713c5 0x2524070850b0742)))) (q (q (q (w 0x378c60080650452 0xebc01d8e731462 0x17c466808708a2 0x40a5806116d2) (w 0x4c3088301001a 0x49a202fc01b0ca6 0x95c05d82bd0542 0x360c07081d3029e)) (q (w 0x3e5c0ff89350b62 0x11441d7803b1462 0x17c04a867f16d2 0x194c00980010296) (w 0xee180801b001a 0x58c45e405f80e2 0xec028867f08b2 0x17c32980130036))) (q (q (w 0x17e00d92ac8077 0x87c17b8d7f19ad 0x35a4017825904ba 0x11644f78d6f092a) (w 0x162402280950cfe 0xec4eb805f00a2 0x3432980130002 0x3c5c45d400d8036)) (q (w 0x6c006805f00a2 0x3600086530026 0x29041f1827100d5 0x3f2425087dd203e) (w 0x142c30b85050472 0x17ac2f783011b26 0x8dc31d8a628037 0x1edc23b86c30966))))) (q (q (q (q (w 0x40a585ef0036 0x110c1808d93218e 0x142c2828b768037 0x355c29f87b723ee) (w 0x364c00d896d2292 0x236c0ec89211262 0x151c00680010296 0x406a00dc7370602)) (q (w 0x1a47518c270642 0xc046c9804f218e 0x48e439e80190712 0x233400988bd117e) (w 0xfa00dc01b0e6e 0x1cec495402f8e6e 0x64577804f03c6 0x1f4520835d01a6))) (q (q (w 0x3d741758377073a 0xe9c0758ccd080a 0x48c39b899116da 0x275c0e4858d0042) (w 0xe9c13e403b8002 0xec4b589311322 0x163401081230706 0xbc00988c50392)) (q (w 0x439b801b13ae 0x9b200dc8c3063e 0x469457e80a71942 0x3cc18f8001035a) (w 0x471a017c3891712 0xbc1f18e9b04e2 0x2e24520801901e6 0x42c7830100ea)))) (q (q (q (w 0x1cdc02088bd0712 0x6639b88cd0036 0x724060821b012d 0x400d873b118a) (w 0x230c39b803f0032 0x2b8c09c80208033 0x38dc129401b8002 0xc4c07581d31c82)) (q (w 0x344644021862a 0xce43988bf4805f 0xf7415e83a70042 0xd3400d81ad14ce) (w 0xe245a481ff1176 0x15c22180010b1a 0xbc08088c5117e 0x1cdc4668019117a))) (q (q (w 0xee00c88ba8043 0x2242018c031119d 0x1cdc01888cb006e 0x163c1a681c70e76) (w 0x8445e8121118a 0x8654580010076 0xc64968f611125 0x22fa01bc5a90001)) (q (w 0xc401b812304fa 0x341e1878f230e 0x231446782f70002 0x4010803b03ae) (w 0x26141b58afa8063 0xf0c09188bf0886 0xde00085a9005e 0x2a7400b869b0479))))))) (q (q (q (q (q (q (w 0x110c142850b0ace 0xdc4b2893312d2 0x23142a3800d0062 0x4010803b03ae) (w 0x292a00bc737119a 0x16d4933862308d6 0x3234007842f1faa 0x231404a800d1476)) (q (w 0x163c00d81ad03ae 0x2262018c00113ae 0x1cdc0188f6511ea 0x23142c7801b038a) (w 0x5c4eb88bb03ae 0x233400080210032 0x3b0400bc8c30e6e 0x86027804c8033))) (q (q (w 0x664018c8ff1226 0x36492240378026 0xdc4809045013e 0x6400980310712) (w 0x6639b88cd002e 0x30c43f38c35100d 0x26ec22186d50ac2 0x17c446d890b1202)) (q (w 0x8445f4031801a 0xc400988c50056 0x233400c83cf002e 0x66445e40198e6e) (w 0x22ea010c8bb002e 0x239c465402b91b6 0x8401588c50182 0x400c873b002e)))) (q (q (q (w 0x22fa00cc737119a 0x86000834d164a 0x22fc43f82d1013d 0x6b40e3801d07c6) (w 0xd342c6801b072a 0xbc01088c50002 0x622010c019002e 0xd342c7801b035a)) (q (w 0x74462402b8002 0x6401080170056 0x1a842e08df4803b 0x265416282d10756) (w 0x1d0c1f183dd208a 0xe5400e887f118e 0xac00988c5038e 0x163c39d801b035a))) (q (q (w 0x641a680170042 0x230c39b88cd0002 0x5e0388013a55a 0x157400b80a51179) (w 0x29d200bc8bb0026 0x154c3fa8d951736 0x441bf822f0e5a 0x2b6c2e38a5b0212)) (q (w 0x4bfc46687371182 0x3b0400688c90602 0x2312008c01300e2 0x6600088cd013a) (w 0x161c462401b8026 0x4ba40758150803b 0x44d289d70026 0x4c000801b003a))))) (q (q (q (q (w 0x4645d80170022 0x5044608acd1561 0x25469781ad022e 0x4c00880010b12) (w 0x269c1c38fe0802f 0x25469781ad002e 0x440a0834d0b12 0x15ea00bc0130002)) (q (w 0x1442c18ddf1636 0x440a0834d001a 0x373a00dc0130002 0x40088141001a) (w 0x6b47f0400d8026 0x440a0834d1a5e 0x2312010c0130002 0x82015c0170036))) (q (q (w 0xac00689a7070e 0x40088141069a 0x7400b801b0026 0x4c00080170036) (w 0x12442748f98801b 0x11646a0842f1faa 0x4e39b80b28023 0x22f400990d31181)) (q (w 0x15a009c071118a 0x265446085b515d6 0x161c1c388cd1e86 0x4e00680010026) (w 0x2304084913b2359 0x82c009800d0e6e 0xac2009c8bd0aba 0x4045800f1e26)))) (q (q (q (w 0x22c05c4017801a 0x16845fc8a5a8037 0x40a582091182 0x157439d88bb001a) (w 0x86896800c803b 0x3200ec01d1176 0x2322015c6c900b2 0x15ea00ec8c5003a)) (q (w 0xbe22c8589027e 0x48c56081ff0ce1 0x162422c867b0af6 0x2c9c46040318002) (w 0x142c48b4d118e 0xc4462800d0002 0x6c789800f0022 0x40028589005e))) (q (q (w 0x276a008c01d1176 0x440e48799144a 0x232200dc0010026 0x6c46585890056) (w 0x4404e88cd0e86 0x82c45d80130002 0x35b4007401b8aba 0x4789858910de)) (q (w 0x233200ecec51d76 0x1e6c20688c710b2 0x162400e88cb169a 0x404e800d000a) (w 0x6c7628ebb0026 0x5c12540118022 0xc7c2c4824f098a 0x40a080130696)))))) (q (q (q (q (q (w 0x6e05988c4802f 0x6c02a8b471191 0x4c2c4834b08da 0x1400880010282) (w 0x40e481808037 0x15415a401d8026 0x22640848c85192a 0x6c4ab89410122)) (q (w 0x28bc23680050aba 0x50400985890696 0x4400e80170002 0x4600080111e2e) (w 0x5e46487350041 0x233200dc0110079 0x1e44624017802e 0x5c00980011d82))) (q (q (w 0x867a188c0803b 0x1574105801d002e 0x232401588ca802f 0x6c4624017802e) (w 0x400b85830b0e 0x5e45d855d0416 0x2a2c2ae8ec10415 0x7400c8012803b)) (q (w 0x2a5c13588ca8057 0x495c39d84a9118e 0x3472189a5118a 0x7400085830026) (w 0x1e64465402f8056 0x231c254826b224e 0x724277873b0866 0xbc09d88c5001e)))) (q (q (q (w 0x5c97b800d0026 0xac00e80010b06 0x4c00c801b002f 0x5f200bc0170042) (w 0x3e645dd8437004a 0x3bbc1278e431d26 0xf40a0834b0b06 0x4c00280010c22)) (q (w 0x1646280170022 0x12c25480a90199 0x1b0494a845f05e2 0x3c7c78b0f0562) (w 0x2cf40bf8af10136 0x140e4858724ae 0x4c1a58011001a 0x1600080170282))) (q (q (w 0x82c0028199122d 0x290407984e28023 0xe2439e83ad0752 0x4445e800d00b6) (w 0x230a008c8bb1516 0x34744644005800a 0x29240ff88cf117e 0x31348918c99183a)) (q (w 0x65c180805703ba 0x232c1e78ec1001a 0x462c02e8c748027 0x4bc8628bc91736) (w 0xc041c0816f14a2 0x448c64c800d032e 0x5e180800d03ba 0x12c406585650c35))))) (q (q (q (q (w 0x422c4308ac10d4e 0x3cc0828c450f62 0x4ba42e68395047a 0x316c0cb8013002e) (w 0x14760800d0602 0x3d4403b4013879e 0x80464c82410a22 0x40a582c31852)) (q (w 0x5e006830118b6 0x3b645d38c2d19a1 0x15c0ee8d0b1672 0xf3c0098083002e) (w 0x3b04006830118b6 0x8fc02b4013800a 0x3200bc3cf001a 0x4462858d0006))) (q (q (w 0x2a2c0088013002e 0x4653a92528007 0x12001c0031175 0x2f0a001c0031f8e) (w 0x2f4424d872f0606 0x88415f81dd0072 0xe1c0dc812110f2 0x1cdc00680070db6)) (q (w 0x47dc0fd4013800a 0x17a447a861b1126 0xf0c06387811356 0x29c11689d50f1e) (w 0x173411e8ec10012 0x44658a8b072a 0x1400680070006 0xa040d440098026)))) (q (q (q (w 0x1f543df86170306 0x12841e1922f1fce 0x1c9c3a282c317de 0x414079869b045a) (w 0x4b7c6228c95154e 0x3b0451380c513aa 0xe542e68c85047a 0x4c0048a8b02da)) (q (w 0x231400680070006 0x10943e54009800a 0x3cc18187b117a2 0x129c4f18817020a) (w 0x270415f84a1105a 0x6e443c916b188e 0x3400386db070e 0x4e0048005118a))) (q (q (w 0x23142e6922d2015 0x1cdc490800d072a 0x3a7400840138026 0x4b7c34d8f790586) (w 0x40f2008c50b018a 0xe5491680091ec2 0x3454588c50b9a 0x8b43c780c6802f)) (q (w 0x3b040098003002e 0x341ca85cd245a 0xe00088c51516 0x48b4001873b12b5) (w 0x2a2c46285cd072a 0x4140798011001a 0xe542e68c85047a 0x3446280091516)))))))) (q (q (q (q (q (w 0xff402b4003800a 0x2a2c1ca80030b1a 0x1c4608001001a 0x17a46484001800a) (w 0x161d78b568007 0x4bba004c0012369 0x6c42ed400d8002 0x48c41b4011875e)) (q (w 0x4e36483af1b82 0xcca00bc0010cd5 0x175452940198002 0xebc00189708037) (w 0x7609088cc8007 0x442010c0010219 0x48ba40258002 0xbe000839e8057))) (q (q (w 0x2bd2018c00108b9 0x45a240378002 0xee0008a8c8073 0xd1a01ec0010109) (w 0x4023403f8002 0x11600083528083 0x4592023c0011389 0x40f9404b8002)) (q (w 0x13e000807a809b 0x582028c0010689 0x45ae40558002 0x166000814480af) (w 0xd42000c00102e9 0x25c44e6837d071a 0x16743b9405b8426 0x44498405d8e92)))) (q (q (q (w 0x186015892080bf 0x4e2c280131191 0x19616b83af255d 0x57a033c0091181) (w 0x1ff48e182df00c6 0x1fd43d5812917ee 0x3144139837b0a3e 0x18e1d789f707ba)) (q (w 0xb200ec02b0039 0x5f4010802513ce 0x342c485af012a 0x41dc64f87d28043) (w 0x22f400e88c4804b 0x25401d817c803b 0x16402881410b12 0xee00688c6805b))) (q (q (w 0x3a01bc0371199 0xc400b400f809a 0x7402083c4802f 0xf445d403180ce) (w 0x231c8fe88cc807b 0x151c90d803d001a 0x3401b88c6807b 0xc40158047007a)) (q (w 0xc6462801d00ce 0x5e462800d002d 0x1eb43238c990ff1 0x295c83d40378e62) (w 0x5c00e403d883e 0x760c780178062 0x231400e898f002d 0x14c09d800e802f))))) (q (q (q (q (w 0x16bc04a802108b6 0x161c013852d15fe 0x6c4031400f808a 0x3e04c800e803b) (w 0xec4608039117d 0x5c18f800f008a 0x22fc1d38024801f 0x2dc460802d067a)) (q (w 0x5c02286111176 0x12c004803b001e 0x2e3c49e400f9186 0x3e0258009001e) (w 0x28c400a80352051 0xafc10082410476 0xebc001805b06aa 0x1c4a001c03b0096))) (q (q (w 0x25c402d85e90ca6 0x402a833f074e 0x13c0a0803f1a42 0xc45d80170b0e) (w 0x3c02580170b0e 0xe00c889b1186 0x226a007c6a10035 0x5600e80038006)) (q (w 0x19ec22c80ab1add 0x5c2968585004e 0x1446688c9001a 0x1600b80150b0a) (w 0x38a00cc73700bd 0x174698401b8376 0x1054269811d18da 0x6c45f807318b2)))) (q (q (w 0x5400280191182 0xec00180170c22 0x39640014005875e 0x70a002c005075e) (w 0x2c3c94a85150876 0x14402c808d0016 0x16bc2c28179121e 0x561fb80168017)) (w 0x39c71940198c72 0x2404544802520ee 0x1d0c88280170c22 0xdc00d193e))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,118210252169369),(1,69826505261080),(2,72845713303751833982345271),(3,712789),(4,213),(5,4888617852484910181400652462604328),(6,229),(7,69827377799245),(8,571997289212993561),(9,569520428081633494391455227959),(10,118210989908052),(11,1835135),(12,7933005245047586168857),(13,4056932569292640876903264292446262),(15,1013416031312281672),(17,8301935614672255844406),(18,314474552637024242724348960830),(20,139103321989303),(21,253),(23,16980123837),(25,1013416026547224630),(27,148379895164586804992890491511100800024580),(29,100),(30,454910294360227845),(33,72846082535910472508899473),(34,12416393256),(35,12953526312),(36,72846304000439192561197252),(37,124),(39,12281454625),(43,846777895284154408),(48,12885917760),(50,4685981937217938202649),(51,84),(63,14228111444),(73,110510650499112),(86,76472860093845647872565441),(104,64077680544471423838961708),(115,572025877454987332),(142,55531042119757),(243,68727664771117),(252,123703380148279),(261,1032278),(317,1157557610485874752),(379,132504104607784),(383,77379554458557169306640404),(499,5192853998652575074272923622055969),(508,1139543211977056444),(611,46730922041352),(617,3726625152293264719880),(687,9372081014205542219836),(727,132506789158952),(823,963875881762865213),(831,128108608430120),(1137,4686036000206689476648),(1208,69827377741886),(1209,572019282331312175),(1223,1015895),(1226,69827377725500),(1253,37782363340203724858834988),(1265,3320765255823988736044),(1321,69827377856604),(1327,8855464076159572877366),(1333,563017031214440493),(1360,563009333223923732),(1390,123708011634812),(1396,125352715100269),(1456,247720521171632135),(1464,572025879736991852),(1487,9445746394409080692769),(1575,8389361723),(1580,3726625152843020312601),(1590,33853465129440271045066768),(1615,68726255427661),(1617,314474552710833739215743172652),(1627,46731995848721),(1650,572025876515348512),(1675,9445818460806795624557),(1730,68725181661209),(1754,819738700769837077),(1789,454914145604149273),(1843,999917878961709188),(2016,572024230469533775),(2046,28715419661567709145317420),(2066,50583239294995),(2067,37782252628212986168188974),(2082,69827377856572),(2107,563005484866117705),(2178,563017030409134125),(2227,508966136890007593),(2302,572025879736918108),(2313,69827377897573),(2320,4685981937217938071569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2700383 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x41dc1d880e713c5 0x184445f8025082a 0x327c3a19105002e 0x19c00d804f19ca) (w 0x14025803b0032 0x5c0fc80058006 0xbdc68b8a528033 0x22f400b87990ba6)) (q (w 0x6e00b852d0b5e 0x103465180491191 0x361462785530a76 0x16142e981e701fa) (w 0x327c3a180170a5a 0x79c01b4015802a 0xf455090250aa6 0x174c6c28c4f16c2))) (q (q (w 0x5400c401d81fa 0x22fa00ac03b0006 0x19c00e803b11c6 0xc00a80190e86) (w 0xbdc49040158076 0x243a005c00b0056 0x1bc26340198056 0x640148043112e)) (q (w 0x8c45e804705ee 0x16fc636400b8016 0x47400cccb71bf6 0x760398c5909a6) (w 0x36d41fc82ff0159 0x11b400f890f005e 0x18400b827b0296 0xc002801500ce)))) (q (q (q (w 0x8c20a801c803f 0x5c308800b003e 0x19c01d8015000a 0x1445e400b8006) (w 0x2c002801a803b 0x238c011401b80ce 0x5400280170036 0x6e033803b0016)) (q (w 0x7e00b846d0065 0x105462c80e70031 0x7400d801f0046 0x1844033800b193e) (w 0x1401d8003002e 0xe46588c3002a 0xe001800700cd 0x25c44ca8b9f07b9))) (q (q (w 0x2e1c78005802e 0x251434a866f0abd 0x11402b8e66802b 0x661bb80170b0e) (w 0xf841f38ae922cd 0x25c42f4801905ae 0x161c1d78003000a 0x1d443ce800d002e)) (q (w 0x1d941e780030df2 0xc0258751002a 0x160068765079e 0xdf41c689cb1205) (w 0x411400486d10d9e 0x1be452f8a5316e2 0x56006804b0006 0x1b3c1be838d1ff9))))) (q (q (q (w 0x411400789710da2 0x22b434a8a5316e2 0x12c00a83af000a 0x2a002c00d0006) (w 0x5c2c38001074e 0x1b4436790268003 0x2dc482288a70b7a 0x1a54007800914a6)) (q (w 0x23344618001115a 0x1d94002802b0f3a 0x341e780030df2 0x116433f84968003) (w 0x1614009852f0126 0x488443f8003002e 0x4445f40058006 0x1645d8001000a))) (q (q (w 0x400280650005 0x25cc06840019176 0xec34a91fd1f82 0xc0048ce514d6) (w 0x12c3a18001009e 0x5c0fc80019186 0x2b7445e40059176 0x60008017000a)) (q (w 0xe01d92130005 0x6001898f0002 0x2403f40038416 0x8003000e) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h44 h52 h58 h59 h60 h64 h79 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2700383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,(R u1 Z3 1),(R u1 Z3 1)⟩,Z941,Z1653,Z2411⟩,⟨⟨Z177,Z3900,Z177,Z177⟩,(R u21 Z1086 21),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2685⟩,⟨⟨Z474,Z4053,Z474,Z474⟩,(R u57 Z1239 57),Z2019,Z2875⟩,⟨Z617,Z1507,Z2251,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,(R u65 Z63 65),(R u65 Z63 65)⟩,Z970,(R Z1734 u33 33),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u14 Z262 14),Z3924,(R u14 Z262 14),(R u14 Z262 14)⟩,(R u21 Z1142 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2770⟩,⟨⟨(R Z511 u78 78),Z4077,(R Z511 u78 78),(R Z511 u78 78)⟩,Z1352,Z2048,Z2909⟩,⟨(R u14 Z689 14),Z1541,(R u37 Z2284 37),Z3317⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3704,(R Z113 u131 131),(R Z113 u131 131)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),Z1772,Z2547⟩,⟨⟨Z373,(R (R Z3970 u15 15) u79 79),Z373,Z373⟩,Z1188,(R u101 Z1933 101),(R Z2802 u117 117)⟩,⟨⟨Z548,Z4123,Z548,Z548⟩,(R (R Z1393 u89 89) u123 123),(R u57 Z2080 57),(R (R u122 Z2998 122) u124 124)⟩,⟨Z797,Z1584,(R u14 Z2339 14),Z3382⟩⟩,⟨⟨⟨Z151,Z3817,Z151,Z151⟩,(R u21 Z1046 21),Z1809,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z429 u137 137),Z4027,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1206,(R u37 Z1973 37),Z2838⟩,⟨⟨Z592,Z4150,Z592,Z592⟩,(R u21 Z1452 21),Z2183,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z900,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2369,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3561,(R u65 Z19 65),(R u65 Z19 65)⟩,Z945,Z1657,Z2420⟩,⟨⟨Z181,Z3906,Z181,Z181⟩,(R u85 Z1107 85),Z1851,(R Z2694 u124 124)⟩,⟨⟨(R u14 Z478 14),Z4057,(R u14 Z478 14),(R u14 Z478 14)⟩,(R u57 Z1251 57),Z2025,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1513,Z2258,Z3293⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3661,(R u65 Z67 65),(R u65 Z67 65)⟩,Z982,Z1750,Z2470⟩,⟨⟨Z289,Z3930,Z289,Z289⟩,(R u85 Z1156 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2777 u53 53)⟩,⟨⟨Z520,Z4105,Z520,Z520⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2052,(R u57 Z2924 57)⟩,⟨(R (R u14 Z695 14) u142 142),Z1554,(R u37 Z2296 37),Z3322⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3754,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1021,Z1782,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z401,(R (R Z3974 u15 15) u79 79),Z401,Z401⟩,Z1192,(R u101 Z1939 101),Z2811⟩,⟨⟨(R Z560 u79 79),Z4129,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1425,Z2124,(R u57 Z3117 57)⟩,⟨Z822,Z1597,Z2343,Z3425⟩⟩,⟨⟨⟨Z156,Z3823,Z156,Z156⟩,(R u85 Z1062 85),(R Z1815 u97 97),Z2639⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4034,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1217,(R u101 Z1986 101),Z2849⟩,⟨⟨Z598,Z4164,Z598,Z598⟩,(R u21 Z1462 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3226⟩,⟨(R Z906 u17 17),Z1636,Z2382,Z3501⟩⟩⟩,⟨⟨⟨⟨Z35,Z3612,Z35,Z35⟩,Z956,Z1724,Z2435⟩,⟨⟨Z185,Z3910,Z185,Z185⟩,(R u85 Z1112 85),Z1866,(R Z2699 u124 124)⟩,⟨⟨Z499,Z4064,Z499,Z499⟩,Z1305,Z2031,Z2895⟩,⟨(R u14 Z677 14),(R u14 Z1517 14),Z2267,Z3300⟩⟩,⟨⟨⟨Z87,Z3668,Z87,Z87⟩,Z989,Z1754,Z2483⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3936,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1166 85),(R u37 Z1908 37),Z2792⟩,⟨⟨Z532,Z4112,Z532,Z532⟩,Z1372,Z2056,(R u57 Z2928 57)⟩,⟨(R u14 Z789 14),Z1562,(R u101 Z2317 101),Z3327⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1033,(R Z1788 u33 33),(R Z2590 u113 113)⟩,⟨⟨Z405,Z4017,Z405,Z405⟩,Z1196,Z1958,Z2815⟩,⟨⟨Z570,Z4134,Z570,Z570⟩,Z1432,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3158⟩,⟨(R (R Z827 u78 78) u79 79),Z1608,(R u14 Z2347 14),Z3445⟩⟩,⟨⟨⟨Z160,Z3865,Z160,Z160⟩,(R u21 Z1077 21),Z1822,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z463,Z4040,Z463,Z463⟩,Z1222,(R u101 Z1996 101),(R Z2853 u117 117)⟩,⟨Z604,(R u85 Z1481 85),Z2205,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z922,Z1641,Z2388,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3639,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z962 u17 17),Z1728,Z2450⟩,⟨⟨Z189,Z3917,Z189,Z189⟩,(R u21 Z1131 21),Z1870,Z2766⟩,⟨⟨(R Z506 u78 78),Z4070,(R Z506 u78 78),(R Z506 u78 78)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2042,Z2905⟩,⟨(R u14 Z684 14),Z1527,(R Z2275 u124 124),Z3310⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3694,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1001,(R Z1763 u97 97),Z2487⟩,⟨⟨Z353,(R (R Z3964 u15 15) u79 79),Z353,Z353⟩,(R u85 Z1170 85),(R u37 Z1913 37),Z2796⟩,⟨⟨Z541,Z4116,Z541,Z541⟩,(R Z1388 u89 89),(R u57 Z2067 57),(R u122 (R u121 Z2979 121) 122)⟩,⟨(R u14 Z793 14),(R Z1577 u15 15),Z2332,Z3359⟩⟩,⟨⟨⟨Z146,Z3774,Z146,Z146⟩,Z1039,Z1799,Z2610⟩,⟨⟨(R u1 Z415 1),Z4023,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1201,(R u37 Z1969 37),(R Z2829 u53 53)⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z4141,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,(R Z1443 u124 124),(R u122 Z2163 122),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z896,(R (R Z1627 u28 28) u160 160),Z2356,Z3488⟩⟩,⟨⟨⟨Z164,Z3871,Z164,Z164⟩,(R u21 Z1081 21),(R (R Z1840 u44 44) u164 164),Z2677⟩,⟨⟨(R u14 Z470 14),Z4046,(R u14 Z470 14),(R u14 Z470 14)⟩,Z1227,Z2009,Z2859⟩,⟨Z613,Z1501,(R (R Z2219 u105 105) u123 123),Z3247⟩,⟨Z926,Z1648,(R Z2404 u15 15),Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3551,(R u1 Z5 1),(R u1 Z5 1)⟩,Z942,Z1654,Z2413⟩,⟨⟨Z178,Z3901,Z178,Z178⟩,(R u85 Z1103 85),Z1845,Z2686⟩,⟨⟨Z475,Z4054,Z475,Z475⟩,(R u57 Z1242 57),Z2021,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R (R Z644 u5 5) u15 15),(R u14 Z1510 14),Z2253,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3647,(R u65 Z64 65),(R u65 Z64 65)⟩,Z971,(R Z1735 u33 33),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z270 u5 5),Z3925,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1143 21),(R u101 Z1889 101),Z2771⟩,⟨⟨Z512,Z4078,Z512,Z512⟩,Z1353,Z2049,Z2910⟩,⟨(R u14 Z690 14),(R Z1547 u78 78),(R u37 Z2287 37),Z3318⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3706,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z1773,Z2548⟩,⟨⟨(R Z376 u136 136),(R (R Z3971 u15 15) u79 79),(R Z376 u136 136),(R Z376 u136 136)⟩,Z1189,(R u101 Z1934 101),(R Z2803 u117 117)⟩,⟨⟨Z554,Z4124,Z554,Z554⟩,Z1421,(R u57 Z2083 57),(R u57 Z3106 57)⟩,⟨(R Z802 u15 15),Z1586,Z2340,Z3385⟩⟩,⟨⟨⟨Z152,Z3818,Z152,Z152⟩,(R u21 Z1050 21),Z1811,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u65 Z434 65),Z4030,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1213,(R u37 Z1974 37),Z2839⟩,⟨⟨Z593,Z4152,Z593,Z593⟩,(R u21 Z1456 21),Z2185,(R Z3208 u125 125)⟩,⟨Z901,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2377 u78 78),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3608,(R u65 Z21 65),(R u65 Z21 65)⟩,Z946,Z1658,Z2425⟩,⟨⟨Z182,Z3907,Z182,Z182⟩,(R u85 Z1109 85),Z1854,(R Z2695 u124 124)⟩,⟨⟨Z479,Z4058,Z479,Z479⟩,(R Z1256 u17 17),Z2028,Z2886⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R u14 Z1514 14),Z2260,Z3294⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3663,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z983 u81 81),Z1751,Z2474⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z3931,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u85 Z1157 85),Z1905,(R Z2778 u53 53)⟩,⟨⟨Z521,Z4106,Z521,Z521⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2053,(R u57 Z2925 57)⟩,⟨(R (R u14 Z696 14) u142 142),Z1557,(R Z2299 u173 173),Z3323⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3755,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1027,Z1785,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z402,(R (R Z3977 u15 15) u79 79),Z402,Z402⟩,Z1193,(R u101 Z1940 101),Z2812⟩,⟨⟨Z565,Z4131,Z565,Z565⟩,Z1426,Z2135,(R u57 Z3118 57)⟩,⟨Z823,(R Z1600 u79 79),(R u14 Z2344 14),Z3427⟩⟩,⟨⟨⟨Z157,Z3824,Z157,Z157⟩,(R u85 Z1066 85),(R Z1817 u97 97),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z459,Z4035,Z459,Z459⟩,Z1219,(R u101 Z1987 101),Z2850⟩,⟨⟨Z600,Z4167,Z600,Z600⟩,(R u21 Z1467 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3227⟩,⟨(R Z908 u17 17),Z1637,Z2383,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3613,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z957 u17 17),Z1725,Z2437⟩,⟨⟨Z186,Z3911,Z186,Z186⟩,Z1128,Z1867,Z2753⟩,⟨⟨Z500,Z4067,Z500,Z500⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2033,Z2897⟩,⟨(R u14 Z678 14),Z1518,(R Z2270 u124 124),Z3304⟩⟩,⟨⟨⟨Z88,Z3670,Z88,Z88⟩,Z990,Z1756,Z2484⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z3938,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u85 Z1167 85),(R u37 Z1910 37),Z2793⟩,⟨⟨(R Z533 u15 15),Z4113,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1373,Z2057,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u14 Z790 14),Z1566,(R (R Z2325 u105 105) u125 125),Z3328⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1036,(R Z1791 u33 33),Z2594⟩,⟨⟨Z406,Z4018,Z406,Z406⟩,Z1197,(R u37 Z1959 37),Z2816⟩,⟨⟨Z576,Z4137,Z576,Z576⟩,Z1434,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3166⟩,⟨Z883,Z1609,(R u14 Z2348 14),Z3446⟩⟩,⟨⟨⟨Z161,Z3866,Z161,Z161⟩,(R u21 Z1078 21),Z1825,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u14 Z465 14),Z4041,(R u14 Z465 14),(R u14 Z465 14)⟩,Z1223,(R u101 Z1997 101),(R Z2855 u117 117)⟩,⟨Z606,(R u85 Z1487 85),Z2214,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z923,Z1642,Z2390,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3641,(R u1 Z44 1),(R u1 Z44 1)⟩,Z967,Z1729,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z190,(R (R Z3919 u15 15) u79 79),Z190,Z190⟩,(R u21 Z1133 21),(R u37 Z1873 37),Z2767⟩,⟨⟨(R Z507 u78 78),Z4071,(R Z507 u78 78),(R Z507 u78 78)⟩,Z1331,Z2043,Z2906⟩,⟨(R u14 Z685 14),Z1530,Z2276,(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3696,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1765,(R u57 Z2490 57)⟩,⟨⟨Z365,(R (R Z3965 u15 15) u79 79),Z365,Z365⟩,(R u85 Z1171 85),(R u37 Z1915 37),Z2797⟩,⟨⟨Z542,Z4117,Z542,Z542⟩,(R (R Z1389 u89 89) u123 123),(R u57 Z2070 57),(R u122 (R u121 Z2980 121) 122)⟩,⟨Z794,(R Z1579 u15 15),(R u14 Z2333 14),Z3375⟩⟩,⟨⟨⟨Z147,Z3810,Z147,Z147⟩,Z1040,Z1800,Z2613⟩,⟨⟨(R u1 Z417 1),Z4024,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1202,(R u37 Z1970 37),(R Z2830 u53 53)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4144,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,(R Z1446 u124 124),(R Z2165 u105 105),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z897,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2358,Z3489⟩⟩,⟨⟨⟨Z172,Z3872,Z172,Z172⟩,(R u21 Z1082 21),(R (R Z1841 u52 52) u164 164),Z2679⟩,⟨⟨(R u14 Z471 14),Z4048,(R u14 Z471 14),(R u14 Z471 14)⟩,Z1228,Z2011,Z2862⟩,⟨Z614,(R u14 Z1503 14),(R (R Z2220 u105 105) u123 123),Z3257⟩,⟨(R Z931 u81 81),Z1649,(R Z2406 u15 15),Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3559,(R u1 Z9 1),(R u1 Z9 1)⟩,Z943,Z1655,Z2414⟩,⟨⟨Z179,Z3902,Z179,Z179⟩,(R u85 Z1104 85),Z1847,Z2689⟩,⟨⟨(R u14 Z476 14),Z4055,(R u14 Z476 14),(R u14 Z476 14)⟩,(R u57 Z1245 57),Z2022,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z663,Z1511,Z2254,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,(R u65 Z65 65),(R u65 Z65 65)⟩,Z972,(R Z1737 u33 33),Z2465⟩,⟨⟨Z285,Z3928,Z285,Z285⟩,(R u21 Z1144 21),(R u101 Z1891 101),Z2773⟩,⟨⟨Z515,Z4103,Z515,Z515⟩,Z1355,Z2050,Z2911⟩,⟨(R (R u14 Z692 14) u142 142),(R Z1551 u78 78),(R u37 Z2290 37),Z3319⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3749,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1018,Z1774,Z2551⟩,⟨⟨(R Z377 u136 136),(R (R Z3972 u15 15) u79 79),(R Z377 u136 136),(R Z377 u136 136)⟩,Z1190,(R u101 Z1936 101),(R Z2804 u117 117)⟩,⟨⟨Z558,Z4125,Z558,Z558⟩,Z1422,(R Z2086 u33 33),(R u57 Z3111 57)⟩,⟨Z820,Z1588,Z2341,Z3422⟩⟩,⟨⟨⟨Z154,Z3820,Z154,Z154⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1813 u97 97),Z2626⟩,⟨⟨(R u65 Z437 65),Z4032,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1215,(R Z1983 u167 167),Z2840⟩,⟨⟨Z596,Z4153,Z596,Z596⟩,(R u21 Z1458 21),Z2188,Z3211⟩,⟨Z903,Z1634,(R Z2379 u78 78),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3610,(R u65 Z25 65),(R u65 Z25 65)⟩,Z953,Z1712,(R Z2432 u79 79)⟩,⟨⟨Z183,Z3908,Z183,Z183⟩,(R u85 Z1110 85),Z1859,(R Z2697 u124 124)⟩,⟨⟨Z488,Z4061,Z488,Z488⟩,Z1288,Z2029,Z2888⟩,⟨(R u14 Z672 14),Z1515,Z2262,Z3298⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z985 u81 81),Z1752,Z2476⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z3932,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u85 Z1158 85),(R u37 Z1906 37),Z2790⟩,⟨⟨Z522,Z4107,Z522,Z522⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2054,(R u57 Z2926 57)⟩,⟨Z777,Z1558,(R u101 Z2304 101),Z3325⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1029,(R Z1786 u33 33),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z403,(R (R Z3979 u15 15) u79 79),Z403,Z403⟩,Z1194,(R u101 Z1941 101),Z2813⟩,⟨⟨Z566,Z4132,Z566,Z566⟩,Z1428,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3124 57)⟩,⟨(R (R Z824 u78 78) u79 79),(R Z1605 u79 79),(R u14 Z2345 14),Z3428⟩⟩,⟨⟨⟨Z158,Z3825,Z158,Z158⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1818,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u14 Z460 14),Z4038,(R u14 Z460 14),(R u14 Z460 14)⟩,Z1220,(R u101 Z1988 101),Z2851⟩,⟨Z602,(R Z1470 u157 157),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3231⟩,⟨Z920,Z1638,Z2385,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3632,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z958 u17 17),Z1726,Z2439⟩,⟨⟨Z187,Z3914,Z187,Z187⟩,Z1129,Z1868,Z2764⟩,⟨⟨Z501,Z4068,Z501,Z501⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2034,Z2901⟩,⟨(R u14 Z681 14),(R u14 Z1519 14),(R Z2272 u124 124),Z3305⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3690,(R u1 Z90 1),(R u1 Z90 1)⟩,Z992,(R Z1759 u97 97),Z2485⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z3939,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u85 Z1168 85),(R u37 Z1911 37),Z2794⟩,⟨⟨(R Z534 u15 15),Z4114,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1375,Z2060,(R u122 (R u121 Z2977 121) 122)⟩,⟨(R u14 Z791 14),Z1571,Z2329,Z3351⟩⟩,⟨⟨⟨Z139,Z3769,Z139,Z139⟩,Z1037,Z1796,Z2606⟩,⟨⟨(R u1 Z408 1),Z4019,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1199,(R u37 Z1960 37),Z2823⟩,⟨⟨(R (R Z586 u28 28) u140 140),Z4139,(R (R Z586 u28 28) u140 140),(R (R Z586 u28 28) u140 140)⟩,Z1437,(R u122 Z2160 122),Z3168⟩,⟨Z894,Z1614,(R u14 Z2349 14),Z3449⟩⟩,⟨⟨⟨Z162,Z3868,Z162,Z162⟩,(R u21 Z1079 21),Z1831,Z2674⟩,⟨⟨(R u14 Z466 14),Z4042,(R u14 Z466 14),(R u14 Z466 14)⟩,Z1225,(R u101 Z1998 101),(R Z2856 u117 117)⟩,⟨Z609,(R (R Z1496 u89 89) u125 125),(R (R Z2217 u105 105) u123 123),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z924,Z1646,Z2394,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3642,(R u1 Z45 1),(R u1 Z45 1)⟩,Z968,Z1730,(R (R Z2457 u44 44) u176 176)⟩,⟨⟨Z192,Z3922,Z192,Z192⟩,(R u21 Z1140 21),(R u37 Z1875 37),Z2768⟩,⟨⟨(R Z508 u78 78),Z4072,(R Z508 u78 78),(R Z508 u78 78)⟩,(R Z1335 u89 89),Z2045,Z2907⟩,⟨(R u14 Z687 14),Z1537,(R u37 Z2278 37),(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3697,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1012 u52 52) u148 148),Z1770,(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨Z366,(R (R Z3966 u15 15) u79 79),Z366,Z366⟩,Z1182,(R Z1931 u166 166),Z2798⟩,⟨⟨Z546,Z4120,Z546,Z546⟩,(R (R Z1390 u89 89) u123 123),(R u57 Z2074 57),(R u122 (R u121 Z2981 121) 122)⟩,⟨Z795,Z1580,Z2335,Z3378⟩⟩,⟨⟨⟨Z149,Z3813,Z149,Z149⟩,Z1041,Z1801,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z420 1),Z4025,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1203,(R u37 Z1971 37),(R Z2832 u53 53)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4146,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,Z1447,Z2170,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z898,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2366,Z3491⟩⟩,⟨⟨⟨Z175,Z3895,Z175,Z175⟩,(R u21 Z1083 21),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2680⟩,⟨⟨(R u14 Z472 14),Z4049,(R u14 Z472 14),(R u14 Z472 14)⟩,Z1231,Z2016,Z2863⟩,⟨Z615,Z1504,(R (R Z2222 u105 105) u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z934 u81 81),Z1651,(R Z2408 u15 15),Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3560,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z944,Z1656,Z2416⟩,⟨⟨Z180,Z3903,Z180,Z180⟩,(R u85 Z1106 85),Z1848,Z2692⟩,⟨⟨(R u14 Z477 14),Z4056,(R u14 Z477 14),(R u14 Z477 14)⟩,(R u57 Z1248 57),Z2023,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),(R u14 Z1512 14),Z2256,Z3292⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R u65 Z66 65),(R u65 Z66 65)⟩,Z980,Z1749,Z2468⟩,⟨⟨Z286,Z3929,Z286,Z286⟩,(R Z1154 u151 151),(R u101 Z1895 101),(R Z2776 u53 53)⟩,⟨⟨Z516,Z4104,Z516,Z516⟩,Z1358,Z2051,(R u57 Z2923 57)⟩,⟨(R (R u14 Z693 14) u142 142),Z1553,(R u37 Z2291 37),Z3321⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3752,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1019,Z1775,Z2560⟩,⟨⟨Z400,(R (R Z3973 u15 15) u79 79),Z400,Z400⟩,Z1191,(R u101 Z1937 101),Z2806⟩,⟨⟨(R Z559 u79 79),Z4126,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1423,Z2117,(R u57 Z3112 57)⟩,⟨Z821,Z1592,(R u14 Z2342 14),Z3424⟩⟩,⟨⟨⟨Z155,Z3821,Z155,Z155⟩,(R u85 Z1060 85),(R Z1814 u97 97),Z2630⟩,⟨⟨(R u65 Z443 65),Z4033,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1216,(R u101 Z1985 101),Z2841⟩,⟨⟨Z597,Z4163,Z597,Z597⟩,(R u21 Z1461 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3225⟩,⟨(R Z904 u17 17),Z1635,(R Z2380 u78 78),Z3500⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3611,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z954,Z1723,(R Z2434 u79 79)⟩,⟨⟨Z184,Z3909,Z184,Z184⟩,(R u85 Z1111 85),Z1865,(R Z2698 u124 124)⟩,⟨⟨Z489,Z4063,Z489,Z489⟩,Z1293,Z2030,Z2890⟩,⟨(R u14 Z674 14),(R u14 Z1516 14),Z2264,Z3299⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3666,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z988 u81 81),Z1753,Z2482⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z3933,(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,(R u85 Z1159 85),(R u37 Z1907 37),Z2791⟩,⟨⟨Z528,Z4110,Z528,Z528⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2055,(R u57 Z2927 57)⟩,⟨(R u14 Z788 14),Z1560,(R u101 Z2311 101),Z3326⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3757,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1032,(R Z1787 u33 33),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z404,(R (R Z3980 u15 15) u79 79),Z404,Z404⟩,Z1195,Z1957,Z2814⟩,⟨⟨Z567,Z4133,Z567,Z567⟩,Z1431,(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3129 u53 53)⟩,⟨(R (R Z825 u78 78) u79 79),Z1606,Z2346,Z3430⟩⟩,⟨⟨⟨Z159,Z3854,Z159,Z159⟩,Z1076,Z1819,(R Z2643 u113 113)⟩,⟨⟨Z462,Z4039,Z462,Z462⟩,Z1221,(R u101 Z1995 101),Z2852⟩,⟨Z603,(R u85 Z1475 85),Z2203,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z921,Z1640,Z2387,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3635,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z959 u17 17),Z1727,Z2444⟩,⟨⟨Z188,Z3916,Z188,Z188⟩,(R u21 Z1130 21),Z1869,Z2765⟩,⟨⟨Z505,Z4069,Z505,Z505⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2035,Z2903⟩,⟨(R u14 Z683 14),(R u14 Z1520 14),(R Z2273 u124 124),Z3306⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3691,(R u1 Z91 1),(R u1 Z91 1)⟩,Z995,(R Z1761 u97 97),Z2486⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R (R Z3963 u15 15) u79 79),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1169 85),(R u37 Z1912 37),Z2795⟩,⟨⟨(R Z538 u15 15),Z4115,(R Z538 u15 15),(R Z538 u15 15)⟩,Z1384,Z2061,(R u122 (R u121 Z2978 121) 122)⟩,⟨(R u14 Z792 14),(R Z1574 u15 15),Z2330,Z3352⟩⟩,⟨⟨⟨Z141,Z3773,Z141,Z141⟩,Z1038,Z1797,Z2607⟩,⟨⟨(R u1 Z414 1),Z4022,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1200,(R u37 Z1961 37),Z2824⟩,⟨⟨(R (R Z587 u44 44) u140 140),Z4140,(R (R Z587 u44 44) u140 140),(R (R Z587 u44 44) u140 140)⟩,(R Z1442 u124 124),Z2161,Z3178⟩,⟨Z895,Z1620,Z2350,Z3471⟩⟩,⟨⟨⟨Z163,Z3870,Z163,Z163⟩,(R u21 Z1080 21),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2676⟩,⟨⟨Z469,Z4043,Z469,Z469⟩,Z1226,(R u101 Z2000 101),(R Z2858 u117 117)⟩,⟨Z612,Z1500,(R Z2218 u105 105),Z3246⟩,⟨Z925,Z1647,Z2399,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3644,(R u65 Z62 65),(R u65 Z62 65)⟩,Z969,Z1732,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z193,Z3923,Z193,Z193⟩,(R u21 Z1141 21),(R u37 Z1879 37),Z2769⟩,⟨⟨(R Z510 u78 78),Z4075,(R Z510 u78 78),(R Z510 u78 78)⟩,Z1341,Z2046,Z2908⟩,⟨(R u14 Z688 14),Z1539,(R u37 Z2281 37),(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3703,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),Z1771,Z2541⟩,⟨⟨Z370,(R (R Z3969 u15 15) u79 79),Z370,Z370⟩,Z1187,(R u101 Z1932 101),Z2799⟩,⟨⟨Z547,Z4122,Z547,Z547⟩,(R (R Z1391 u89 89) u123 123),(R u57 Z2076 57),(R u122 (R u121 Z2982 121) 122)⟩,⟨Z796,Z1583,(R u14 Z2336 14),Z3380⟩⟩,⟨⟨⟨Z150,Z3816,Z150,Z150⟩,(R u21 Z1044 21),Z1808,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z421 1),Z4026,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1205,(R u37 Z1972 37),Z2837⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4147,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,(R u21 Z1449 21),Z2181,(R (R Z3183 u58 58) u190 190)⟩,⟨Z899,(R (R Z1630 u64 64) u160 160),Z2367,Z3493⟩⟩,⟨⟨⟨Z176,(R (R Z3897 u15 15) u79 79),Z176,Z176⟩,(R u21 Z1085 21),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2683⟩,⟨⟨Z473,Z4050,Z473,Z473⟩,Z1232,Z2017,Z2869⟩,⟨Z616,(R u14 Z1506 14),Z2250,(R (R Z3259 u123 123) u125 125)⟩,⟨Z936,Z1652,Z2409,Z3546⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
