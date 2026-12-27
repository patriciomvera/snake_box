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
private def s2725234 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126456051843126) (lf 57349) (lf 57349)) (lf 15906218149) (lf 6375989319) (lf 1144045712428351662)) (node (lf 110512261177481) (lf 32988905898004) (lf 9003002017000365523092) (lf 16846119099)) (node (lf 47832447000599) (lf 139100905971885) (lf 123709890928845) (lf 3227941)) (node (lf 10773348927599370608644) (lf 56630687899719) (lf 6912794663) (lf 116557896908816))) (node (node (node (lf 11074084997) (lf 125357748158536) (lf 11074084997) (lf 11074084997)) (lf 16040468655) (lf 53331750395977) (lf 1153054011597390000)) (node (lf 7674566190327676371080) (lf 16577388711) (lf 9076770979996205891734) (lf 9445872510601273245884)) (node (lf 18143619768341) (lf 106115691405495) (lf 12913288357382577635406) (lf 3244351)) (node (lf 10847144907794660253702) (lf 963883583378350214) (lf 843817) (lf 123155503644696))) (node (node (node (lf 9597689991) (lf 138552827412566) (lf 9597689991) (lf 9597689991)) (lf 91882494582086001678942224) (lf 123709085524113) (lf 2023603)) (node (lf 14161240211) (lf 105565197238424) (lf 6376104027) (lf 9408965512754617893054)) (node (lf 2214813717) (lf 35738154827808) (lf 53332622934048) (lf 3244363)) (node (lf 2751782949) (lf 7969930299079227113608) (lf 68726792429613) (lf 1966192))) (node (node (node (lf 40133852209157) (lf 139654889193596) (lf 40133852209157) (lf 40133852209157)) (lf 3959857203) (lf 14698569875) (lf 17114783927)) (node (lf 5704425477) (lf 68723570860085) (lf 6510321755) (lf 3187075)) (node (lf 53330676293657) (lf 11953940561512800755716) (lf 55531981545509) (lf 3309933)) (node (lf 1433773) (lf 6241755205) (lf 69826438291535) (lf 105565196386356)))) (node (node (node (node (lf 1106053) (lf 109964048269376) (lf 1106053) (lf 1106053)) (lf 3288719399) (lf 14966989007) (lf 62129856946225)) (node (lf 7379454317793767399556) (lf 103915996881045) (lf 51682885648454) (lf 68727664902204)) (node (lf 10256777027746147745798) (lf 1135012671898681516) (lf 1008927827197329612) (lf 3211559)) (node (lf 125905424130181) (lf 56630687883271) (lf 1108016365720846502) (lf 126453501706256))) (node (node (node (lf 13221601413) (lf 139651399532616) (lf 13221601413) (lf 13221601413)) (lf 16040583343) (lf 101553901283135817486237712) (lf 811091)) (node (lf 1543675923) (lf 12282405017) (lf 119311441764553) (lf 69827176546366)) (node (lf 13745371906056) (lf 140200686117039) (lf 140202833862871) (lf 3350935)) (node (lf 127004935774343) (lf 1646665) (lf 827465) (lf 138548666662936))) (node (node (node (lf 10134610055) (lf 131956428636256) (lf 10134610055) (lf 10134610055)) (lf 106114751783057) (lf 8855446076609906966672) (lf 1859795)) (node (lf 29138736029715) (lf 16845873339) (lf 14967087323) (lf 141304358904033)) (node (lf 6241624097) (lf 12953559201) (lf 141302345474209) (lf 3293521)) (node (lf 216195324652584968) (lf 972891882211803272) (lf 132507057823917) (lf 100066832859176))) (node (node (lf 40134926082057) (lf 12282405043) (lf 50583239802948) (lf 2056315)) (node (lf 117110136283283) (lf 68723839311925) (lf 68725987057749) (lf 3260675)) (node (lf 123708011454617) (lf 125908377215173) (lf 486444291670442020) (lf 3285391)) (node (lf 1417261) (lf 14832771277) (lf 132507192058063) (lf 123157382692916)))) (node (node (node (node (lf 1089541) (lf 125357211287616) (lf 1089541) (lf 1089541)) (lf 3154436111) (lf 16040714439) (lf 141303419347153)) (node (lf 112161729912964) (lf 34088551858214) (lf 122610110881991) (lf 141304224653533)) (node (lf 118207768879239) (lf 35738356211759) (lf 53332690034775) (lf 3244331)) (node (lf 1026919682631073957) (lf 113812943986823) (lf 9076870067985174806694) (lf 1245208))) (node (node (node (lf 7231862348606289805445) (lf 126458065109076) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35737416622097) (lf 123709085573265) (lf 2023669)) (node (lf 10134659219) (lf 12953493673) (lf 119311441666201) (lf 141304358756543)) (node (lf 10805780631) (lf 1144019871287689398) (lf 1008928926708973774) (lf 3293509)) (node (lf 127005875298439) (lf 44535120453641) (lf 7583899689) (lf 1490998))) (node (node (node (lf 13356032135) (lf 131956697071716) (lf 13356032135) (lf 13356032135)) (lf 132503030833321) (lf 5704933395) (lf 16980549861)) (node (lf 46732801122323) (lf 12550824091) (lf 14967070931) (lf 141304224686273)) (node (lf 2214797329) (lf 9445602264933595480224) (lf 9445746397716005126304) (lf 3195235)) (node (lf 11342766217) (lf 1695949) (lf 139104127590605) (lf 117659019165736))) (node (node (lf 110511187370119) (lf 12282388627) (lf 121510599237843) (lf 8523833435)) (node (lf 810731505810817156) (lf 4094074925) (lf 8389402717) (lf 3211529)) (node (lf 123158188531864) (lf 125907840311429) (lf 1099008066820260036) (lf 3187075)) (node (lf 4094009381) (lf 13758931085) (lf 132507191861423) (lf 138550545711156)))) (node (node (node (node (lf 2483200005) (lf 139650862661696) (lf 2483200005) (lf 2483200005)) (lf 4058562945784431820814) (lf 8781650092566125265038) (lf 1153054011731837104)) (node (lf 113261375774854) (lf 12282388647) (lf 135804653068439) (lf 9445872513900345131196)) (node (lf 819738705199775878) (lf 69823216672815) (lf 69825498701903) (lf 3178801)) (node (lf 30239321546759) (lf 127008023109831) (lf 925799) (lf 105563317338136))) (node (node (node (lf 4764803079) (lf 123159664394326) (lf 4764803079) (lf 4764803079)) (lf 62126769446957) (lf 114912724066449) (lf 2007219)) (node (lf 10403111059) (lf 105565331554472) (lf 123709622395033) (lf 9445881521099734106302)) (node (lf 7969714099905612644488) (lf 35738221944865) (lf 1144036915530088654) (lf 3260743)) (node (lf 1035927981531652230) (lf 114912455614661) (lf 68727060930661) (lf 1753174))) (node (node (node (lf 22541666164743) (lf 138553901154406) (lf 22541666164743) (lf 22541666164743)) (lf 132503030800529) (lf 14698586323) (lf 16443547829)) (node (lf 29138736029701) (lf 35738222026805) (lf 9224371956933029675162) (lf 1157564759124213952)) (node (lf 6509830161) (lf 46734143692805) (lf 194620404039779) (lf 3228009)) (node (lf 792726454291169416) (lf 1679437) (lf 1135039063399170220) (lf 131952670539816))) (node (node (lf 92919001325701) (lf 33538661720085) (lf 9003002018649834406084) (lf 16980599003)) (node (lf 30238247673875) (lf 139101174472891) (lf 8389369933) (lf 3277079)) (node (lf 55528894308389) (lf 1026932878649892996) (lf 9003074083391570215076) (lf 1179664)) (node (lf 12685025453) (lf 1695823) (lf 140203773255855) (lf 116560447045686))))) (node (node (node (node (node (lf 155653) (lf 131953610063926) (lf 155653) (lf 155653)) (lf 15906349229) (lf 7449731143) (lf 1974385)) (node (lf 110512261243017) (lf 99517816152213) (lf 9003002018649834291348) (lf 1144052860663316666)) (node (lf 47832446984211) (lf 864795044787683500) (lf 139103322218709) (lf 3309861)) (node (lf 99517413531813) (lf 47833655336967) (lf 61029808136231) (lf 117657408552976))) (node (node (node (lf 13221568645) (lf 126457259802696) (lf 13221568645) (lf 13221568645)) (lf 12819226791) (lf 62128917192781) (lf 1007715)) (node (lf 7674638256168252850316) (lf 9076653868811560468630) (lf 9076798002144061472918) (lf 2089087)) (node (lf 13745439023113) (lf 140200686117051) (lf 123710025195735) (lf 3277119)) (node (lf 100617059377319) (lf 1035941177416278150) (lf 6912811049) (lf 125354526933016))) (node (node (node (lf 10134560903) (lf 139652339056726) (lf 10134560903) (lf 10134560903)) (lf 106114751783081) (lf 132505178546321) (lf 2056419)) (node (lf 7748434236364146507923) (lf 4228358203) (lf 6241869907) (lf 141304359002353)) (node (lf 4093911067) (lf 12953575601) (lf 53332622835744) (lf 3293515)) (node (lf 3288670247) (lf 936859236700815496) (lf 13429734148748914294828) (lf 2064508))) (node (node (lf 22541666230281) (lf 3557187603) (lf 981902380739747986) (lf 16577781975)) (node (lf 5704687637) (lf 8389107771) (lf 68725718605909) (lf 3195139)) (node (lf 53330676293649) (lf 117111747322053) (lf 7315693637) (lf 3342701)) (node (lf 1532077) (lf 7315497029) (lf 69826438291503) (lf 109963242962996)))) (node (node (node (node (lf 1204357) (lf 116561118134336) (lf 1204357) (lf 1204357)) (lf 4228259887) (lf 16040730831) (lf 141303419363565)) (node (lf 95117487743109) (lf 9002857884217955877012) (lf 51682885648406) (lf 68727664771132)) (node (lf 10256777044238822162438) (lf 1564735) (lf 1135030266232520908) (lf 3309863)) (node (lf 125906229502117) (lf 12027736546106405347334) (lf 1071983720075411622) (lf 131951059927056))) (node (node (node (lf 11074183301) (lf 117661971955796) (lf 11074183301) (lf 11074183301)) (lf 8781505959783715618958) (lf 123709085573321) (lf 811059)) (node (lf 5570207763) (lf 12953510057) (lf 119311441764505) (lf 69827176415294)) (node (lf 17593863946248) (lf 140200551866551) (lf 140202833862863) (lf 3178821)) (node (lf 100617059360903) (lf 4899528773) (lf 827433) (lf 139648178307096))) (node (node (node (lf 13355835527) (lf 138553498501216) (lf 13355835527) (lf 13355835527)) (lf 132504104607919) (lf 1728595) (lf 1859763)) (node (lf 46730922074131) (lf 12819325107) (lf 14832853203) (lf 141304358904001)) (node (lf 4093812749) (lf 106115557105825) (lf 9445746397716005191888) (lf 3211615)) (node (lf 97318121824421) (lf 647245) (lf 139104396091597) (lf 105564391079976))) (node (node (lf 79791760605864921497911300) (lf 12550840499) (lf 50583239802900) (lf 8523849851)) (node (lf 117108257235077) (lf 4362575917) (lf 6510321749) (lf 3293443)) (node (lf 123708011454609) (lf 117111478853765) (lf 130307497681093) (lf 3309935)) (node (lf 3288703013) (lf 15906513101) (lf 132507192058031) (lf 125356405981236)))) (node (node (node (node (lf 1409359877) (lf 126456722931776) (lf 1409359877) (lf 1409359877)) (lf 7449468967) (lf 13893165199) (lf 141303419347121)) (node (lf 96216999387271) (lf 34088551858198) (lf 122610110881943) (lf 141304224522429)) (node (lf 118209782161559) (lf 69823350956087) (lf 69825498701915) (lf 3260715)) (node (lf 1026915284316102788) (lf 127008023060679) (lf 7584145509) (lf 92369177608216))) (node (node (node (lf 1105927) (lf 131955623329876) (lf 1105927) (lf 1105927)) (lf 62126769446959) (lf 132505178595473) (lf 2056437)) (node (lf 10403094675) (lf 12953493657) (lf 123709622493385) (lf 140204578824383)) (node (lf 10805780629) (lf 1144019871287656622) (lf 1144037465621479638) (lf 3342661)) (node (lf 819750800968704134) (lf 4899528713) (lf 598057) (lf 1572928))) (node (node (node (lf 7305658333200028598407) (lf 138553766936676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751766673) (lf 6107619411) (lf 16980549845)) (node (lf 1677893637) (lf 16845856923) (lf 16846151899) (lf 141304224555201)) (node (lf 4362346521) (lf 1613893) (lf 9445746397715736690848) (lf 3309923)) (node (lf 11879653541) (lf 1794253) (lf 139104127590573) (lf 123156577386536))) (node (node (lf 110512261111943) (lf 12550824083) (lf 119311307530389) (lf 8523833403)) (node (lf 954862087250813074) (lf 68723570810925) (lf 68725718556749) (lf 3326217)) (node (lf 1351717) (lf 125908377182341) (lf 1099008066820260004) (lf 3219847)) (node (lf 7315234853) (lf 15906611405) (lf 140203773452495) (lf 139650057355316)))) (node (node (node (node (lf 4630683653) (lf 116561655005256) (lf 4630683653) (lf 4630683653)) (lf 11879702695) (lf 1712209) (lf 1085498367919390896)) (node (lf 1771031555610981269512) (lf 12819292327) (lf 9076798002144061571270) (lf 9445872513900345000124)) (node (lf 963853893275631750) (lf 11732417495893935570990) (lf 69825364451415) (lf 3211569)) (node (lf 56628540153895) (lf 118211393151111) (lf 7584145481) (lf 109961363914776))) (node (node (node (lf 2617434119) (lf 125358687682646) (lf 2617434119) (lf 2617434119)) (lf 35737416572945) (lf 132506252353741) (lf 2056439)) (node (lf 12013723795) (lf 105565331554456) (lf 1008925627905638552) (lf 9445881521099733975230)) (node (lf 120409073868947) (lf 35738289143856) (lf 1843297) (lf 3293511)) (node (lf 1384489) (lf 119310502125765) (lf 68727060930637) (lf 1835104))) (node (node (node (lf 40133852209159) (lf 139653412798566) (lf 40133852209159) (lf 40133852209159)) (lf 132504104607889) (lf 14295916691) (lf 16443416757)) (node (lf 46730922074117) (lf 4362575931) (lf 1810525) (lf 1157564758318907584)) (node (lf 6510092321) (lf 55531042086981) (lf 15504023779) (lf 3342697)) (node (lf 385069) (lf 5436448837) (lf 1135037413527748780) (lf 138549740404776))) (node (node (lf 110511187370117) (lf 32988906012708) (lf 8117540287063797563540) (lf 16980598971)) (node (lf 47830433718291) (lf 139100906021045) (lf 123709890978005) (lf 3326231)) (node (lf 55528894341157) (lf 1026937276964839556) (lf 1099008066820014244) (lf 92368640737296)) (node (lf 15906250925) (lf 5436465223) (lf 1144046262788341966) (lf 117659958689846))))) (node (node (node (node (node (lf 155655) (lf 138550679928886) (lf 155655) (lf 155655)) (lf 15906218125) (lf 7449862223) (lf 7584211053)) (node (lf 6198790635083801870468) (lf 12685058213) (lf 1761367) (lf 2072701)) (node (lf 47832446984199) (lf 1135012671898730676) (lf 139103322218701) (lf 3326245)) (node (lf 125905692598437) (lf 56630687948871) (lf 131407143297191) (lf 123154966773776))) (node (node (node (lf 10000375941) (lf 131954818023496) (lf 10000375941) (lf 10000375941)) (lf 16040452263) (lf 53331750395921) (lf 1007699)) (node (lf 7674638256168252833928) (lf 12953510069) (lf 9076798001593970114710) (lf 69826438225983)) (node (lf 144128933447761928) (lf 106115691372719) (lf 140202833862875) (lf 3309887)) (node (lf 127005338443943) (lf 1035945575462789254) (lf 925797) (lf 126454038577176))) (node (node (node (lf 11208302727) (lf 125359358771296) (lf 11208302727) (lf 11208302727)) (lf 97318524493969) (lf 132506252353681) (lf 2056403)) (node (lf 1220629) (lf 12819341499) (lf 6376087635) (lf 141304359002337)) (node (lf 4093911061) (lf 12953575585) (lf 53332488618016) (lf 3342667)) (node (lf 26940786647049) (lf 972888033719779464) (lf 139104396091621) (lf 2080894))) (node (node (lf 40133852274697) (lf 3959873587) (lf 1744981) (lf 16577781943)) (node (lf 46732801122309) (lf 35738221977645) (lf 8389369947) (lf 3227907)) (node (lf 106113677861009) (lf 125907840344261) (lf 6778560549) (lf 3211631)) (node (lf 1532079) (lf 7315628109) (lf 13503521126143398363182) (lf 116560312827956)))) (node (node (node (node (lf 1204359) (lf 117660629778496) (lf 1204359) (lf 1204359)) (lf 7449485359) (lf 14027448463) (lf 132507192107217)) (node (lf 112709673787525) (lf 1499191) (lf 47834259308566) (lf 68726725247036)) (node (lf 118207768879251) (lf 35738356244535) (lf 1135028616763703500) (lf 3162411)) (node (lf 125906229436549) (lf 118211393167559) (lf 1108012517094375590) (lf 138548129792016))) (node (node (node (lf 13221666949) (lf 123159530176596) (lf 13221666949) (lf 13221666949)) (lf 1450033) (lf 132505178595529) (lf 679987)) (node (lf 3422740499) (lf 12953510041) (lf 123709622509769) (lf 69826371108926)) (node (lf 17593863929864) (lf 140200551833775) (lf 140202699612375) (lf 3195205)) (node (lf 127005875364007) (lf 40136939708425) (lf 925769) (lf 1376296))) (node (node (node (lf 11208417415) (lf 139653010145376) (lf 11208417415) (lf 11208417415)) (lf 106114751766697) (lf 5839167571) (lf 1728691)) (node (lf 3556941843) (lf 12819325083) (lf 16846135515) (lf 141304358772929)) (node (lf 6241624085) (lf 12953460897) (lf 8302034753247350751392) (lf 3293535)) (node (lf 11342766245) (lf 745549) (lf 139104396091565) (lf 109962437656616))) (node (node (lf 110510650499207) (lf 12148170899) (lf 46734747664404) (lf 8389615707)) (node (lf 117110136316053) (lf 68723839311917) (lf 68725987057741) (lf 3326211)) (node (lf 105563922038928) (lf 125907571875973) (lf 130307497681061) (lf 3342703)) (node (lf 4094042157) (lf 14832738501) (lf 140203907735759) (lf 126455917625396)))) (node (node (node (node (lf 2483101701) (lf 131954281152576) (lf 2483101701) (lf 2483101701)) (lf 4228243471) (lf 16040845519) (lf 132507057660081)) (node (lf 95667176464518) (lf 30239925518358) (lf 119311441649815) (lf 139104127525053)) (node (lf 118209782145171) (lf 69823350956079) (lf 53332690001999) (lf 3309867)) (node (lf 1368103) (lf 118210990497927) (lf 843877) (lf 98966247473176))) (node (node (node (lf 1543577607) (lf 138552693194836) (lf 1543577607) (lf 1543577607)) (lf 35737416605737) (lf 123709085556937) (lf 2007267)) (node (lf 12013707411) (lf 12148088985) (lf 123709622493337) (lf 140203773386943)) (node (lf 10268876937) (lf 1581121) (lf 1144037465621479630) (lf 3211591)) (node (lf 1035923583082487942) (lf 5436416069) (lf 13282160192310947151912) (lf 1638472))) (node (node (node (lf 1122313) (lf 139653278580836) (lf 1122313) (lf 1122313)) (lf 132504104607917) (lf 5839151123) (lf 16980549813)) (node (lf 3556974613) (lf 9224227824150620029082) (lf 14967070875) (lf 141303419248833)) (node (lf 6509830169) (lf 46734412161093) (lf 9445746396616225063072) (lf 3342691)) (node (lf 97318121808009) (lf 1794255) (lf 130307497500845) (lf 125355600674856))) (node (node (lf 84122371432581) (lf 837769598330101906) (lf 117112149942421) (lf 13946306041455445753914)) (node (lf 954862087250813060) (lf 8389107765) (lf 6241820749) (lf 3162391)) (node (lf 29140078370853) (lf 1026937276964864197) (lf 1062975421309026468) (lf 3342715)) (node (lf 7315365933) (lf 15906480269) (lf 140203773452463) (lf 105565330604086)))) (node (node (node (node (lf 4630814725) (lf 117661166649416) (lf 4630814725) (lf 4630814725)) (lf 12819243183) (lf 53331750412361) (lf 9445818464107209818288)) (node (lf 97317584773257) (lf 12819292311) (lf 8191327264458147414166) (lf 9445872513899808129212)) (node (lf 963870385950048390) (lf 11732696719620923932718) (lf 69825364418639) (lf 3162431)) (node (lf 56628540203047) (lf 127007486173319) (lf 7584145449) (lf 116558433779736))) (node (node (node (lf 4764917767) (lf 126458199326806) (lf 4764917767) (lf 4764917767)) (lf 62126769446953) (lf 123709085556881) (lf 2023651)) (node (lf 14161207443) (lf 100067639099544) (lf 977398781112287384) (lf 9445881521099197104318)) (node (lf 12483518610) (lf 35738289143840) (lf 53332690051105) (lf 3342663)) (node (lf 26940786663461) (lf 114912455614601) (lf 68727060930605) (lf 1867876))) (node (node (node (lf 13745036271621) (lf 138554572243056) (lf 13745036271621) (lf 13745036271621)) (lf 1466419) (lf 14698602707) (lf 17114783975)) (node (lf 46732801155093) (lf 68723839311931) (lf 53332555817045) (lf 1157563658807279808)) (node (lf 35736342700049) (lf 46734412128261) (lf 15436906723) (lf 3178861)) (node (lf 483373) (lf 6241787981) (lf 1957999) (lf 139649252048936))) (node (node (lf 110512261111941) (lf 32988906012692) (lf 9003002018649834406036) (lf 17114816731)) (node (lf 30238247673863) (lf 139101174472885) (lf 139103322218715) (lf 3178789)) (node (lf 55528894275589) (lf 1630279) (lf 1892455) (lf 98965710602256)) (node (lf 12684992677) (lf 6376005711) (lf 1080995317645164718) (lf 123157516910646))))) (node (node (node (node (node (lf 141838207991812) (lf 139650191573046) (lf 141838207991812) (lf 141838207991812)) (lf 1433647) (lf 14027448519) (lf 62129856946257)) (node (lf 7379454317793767399558) (lf 12148056213) (lf 52232641372183) (lf 68727664902236)) (node (lf 10256632912558071889926) (lf 1135011022429913260) (lf 139103053717709) (lf 3162407)) (node (lf 125906229469349) (lf 47834057990151) (lf 1108016365720846534) (lf 125353990062096))) (node (node (node (lf 11074117765) (lf 138551887888456) (lf 11074117765) (lf 11074117765)) (lf 12819226767) (lf 62128917192777) (lf 1007667)) (node (lf 1204243) (lf 12282405033) (lf 123709622509781) (lf 69827176546398)) (node (lf 17593863946260) (lf 140200686117047) (lf 123710025162959) (lf 3326271)) (node (lf 127005875314855) (lf 1035945575865442438) (lf 7584129097) (lf 131951596797976))) (node (node (node (lf 13355786375) (lf 126458870415456) (lf 13355786375) (lf 13355786375)) (lf 132503030849705) (lf 8855378520966094717072) (lf 2056371)) (node (lf 1677893651) (lf 12685107355) (lf 4501428942933745877018) (lf 141304359002305)) (node (lf 6241394709) (lf 12953559217) (lf 123710025212065) (lf 3211601)) (node (lf 2751766537) (lf 972891882211819656) (lf 132507057823949) (lf 98967321215016))) (node (node (lf 40134926016521) (lf 3691405331) (lf 51132995510293) (lf 16577650871)) (node (lf 117108257235091) (lf 4362575925) (lf 53332555767885) (lf 3252619)) (node (lf 123705863905425) (lf 112713432342661) (lf 59930162274341) (lf 3244399)) (node (lf 12483674284) (lf 14027432133) (lf 140203907735783) (lf 117659824472116)))) (node (node (node (node (lf 9798992004) (lf 123158187999296) (lf 9798992004) (lf 9798992004)) (lf 4228243495) (lf 14966972615) (lf 132507192107185)) (node (lf 112161729937549) (lf 34638307680279) (lf 51682885550102) (lf 139105067180221)) (node (lf 100615582834823) (lf 69823350956091) (lf 1826911) (lf 3195179)) (node (lf 810742502202318980) (lf 127007486189767) (lf 1108016365720617126) (lf 139647641436176))) (node (node (node (lf 13221798021) (lf 125358553464916) (lf 13221798021) (lf 13221798021)) (lf 35737416622121) (lf 132506252353743) (lf 67076786634802)) (node (lf 5570224147) (lf 12282306713) (lf 123709622509721) (lf 141304358887647)) (node (lf 10268893333) (lf 864796144299327662) (lf 140202699579599) (lf 3227973)) (node (lf 127005338427527) (lf 5436416071) (lf 925737) (lf 1474612))) (node (node (node (lf 13355901063) (lf 126459138850916) (lf 13355901063) (lf 13355901063)) (lf 97318390276241) (lf 6107603027) (lf 9224480056518695862450)) (node (lf 5704425491) (lf 16845889723) (lf 14832853147) (lf 141304224686305)) (node (lf 1318945) (lf 17248559281) (lf 9445746397716005191840) (lf 3318163)) (node (lf 11879653543) (lf 181425459019852) (lf 132507057627309) (lf 116559507521576))) (node (node (lf 92919001325703) (lf 12550856883) (lf 50583239688212) (lf 8389615675)) (node (lf 117110136283269) (lf 8389140541) (lf 6510321741) (lf 3350935)) (node (lf 123156108083344) (lf 125908377247941) (lf 130307497435301) (lf 3252619)) (node (lf 7315267629) (lf 15906480325) (lf 140203907735727) (lf 131953475846196)))) (node (node (node (node (lf 4630585349) (lf 138551351017536) (lf 4630585349) (lf 4630585349)) (lf 7449600047) (lf 16040714383) (lf 1153054011731837136)) (node (lf 113259362508934) (lf 34088551759894) (lf 122609976533143) (lf 9445872513900345131228)) (node (lf 118209782145159) (lf 69823216705591) (lf 69825498701911) (lf 3326251)) (node (lf 30239724216359) (lf 127007083520135) (lf 6913040425) (lf 100065759117336))) (node (node (node (lf 2617319431) (lf 139652204838996) (lf 2617319431) (lf 2617319431)) (lf 35737416605713) (lf 132505178579145) (lf 2007251)) (node (lf 14161191059) (lf 12953395353) (lf 119311307448473) (lf 9445881521099734106334)) (node (lf 10805780617) (lf 35738356260897) (lf 1144037465621446862) (lf 3227975)) (node (lf 1035927981128999046) (lf 4899512329) (lf 1941613) (lf 1736788))) (node (node (node (lf 13745036271623) (lf 131956831289446) (lf 13745036271623) (lf 13745036271623)) (lf 132504104607913) (lf 14430150867) (lf 16443547861)) (node (lf 5704458261) (lf 1548349) (lf 14698569883) (lf 1157564759124345024)) (node (lf 4362346513) (lf 55531042054213) (lf 1859683) (lf 3211625)) (node (lf 11342749833) (lf 14631420108) (lf 1080994217999302828) (lf 126455112319016))) (node (node (lf 110510650499205) (lf 1482805) (lf 121510330671253) (lf 17114833147)) (node (lf 1237015) (lf 8389107757) (lf 8389369941) (lf 3211543)) (node (lf 29139809902597) (lf 954875284611965060) (lf 1099004218327990436) (lf 83572547584016)) (node (lf 11879686309) (lf 8707854109071898083468) (lf 131407143362735) (lf 109963377180726)))) (node (node (node (node (lf 10000343173) (lf 123158724870216) (lf 10000343173) (lf 10000343173)) (lf 11879702671) (lf 62128917192783) (lf 1153054011731607728)) (node (lf 6493974569610265067656) (lf 12282290327) (lf 9076798002144061571222) (lf 9335178535360133824700)) (node (lf 1253401) (lf 11732696719070832541742) (lf 12913153249393756520526) (lf 3211583)) (node (lf 56628540137479) (lf 127008023044231) (lf 843849) (lf 117657945423896))) (node (node (node (lf 4765048839) (lf 131955757547606) (lf 4765048839) (lf 4765048839)) (lf 62126769446929) (lf 132506252353737) (lf 2023635)) (node (lf 12013756563) (lf 105565331456152) (lf 1794139) (lf 9445881518900173848766)) (node (lf 14631002258) (lf 35738289045536) (lf 53332622934096) (lf 3195211)) (node (lf 22542605918217) (lf 972891882211819716) (lf 68726792429645) (lf 1884262))) (node (node (node (lf 22541666164741) (lf 139654083887216) (lf 22541666164741) (lf 22541666164741)) (lf 3691421747) (lf 14430134419) (lf 17114783959)) (node (lf 3556941829) (lf 4094124085) (lf 68725987057755) (lf 3162371)) (node (lf 53328528744465) (lf 55531042021381) (lf 1876069) (lf 3244397)) (node (lf 163831125229612) (lf 7315529805) (lf 69826572574799) (lf 100067638165556))) (node (node (lf 110511187435657) (lf 29140413874196) (lf 9002984002601856041108) (lf 17114816699)) (node (lf 47830433718279) (lf 139101174472877) (lf 139103053766869) (lf 3195173)) (node (lf 10773348923201055662084) (lf 47834058006599) (lf 7449927751) (lf 109960827043856)) (node (lf 11611185293) (lf 7449747535) (lf 1144046262788145326) (lf 125356540198966))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1222431c3810911 0x200a432c3850a2a 0xf5a433c8010b32 0x37409348698a5a) (w 0x21b633586aa90d7 0x11a2437c44d0915 0x79a438c6870c4a 0x1aaa191c3230652)) (q (w 0x1b342aa48738c4a 0x1a84319869c90eb 0x97c06e827c8d3b 0x197c297849a8d43) (w 0x15d431a857a90ef 0xc640cb82908aeb 0x1bf4388817f03be 0x1b7c37286e10dce))) (q (q (w 0x192c2c4457b800e 0x40409348798c82 0x61c0c185d690f7 0x193423a83ef0516) (w 0x18fc32286b68307 0x1714016837890fb 0x19e434b847908fa 0x4f243fc4590ca6)) (q (w 0x189c14948818166 0x2216316848a9107 0x11ee241863708f5 0x194c34b864508f9) (w 0x221e12f82928907 0x222632986770d2d 0x127a445c44d08d5 0x19ac345488d8cbe)))) (q (q (q (w 0x22460eb828a911f 0x127624e863f0945 0x11fa251c527071a 0x2256077889386d6) (w 0x6e244bc0d504f9 0x1faa44cc2230536 0x226e3f787f10b8a 0x20cc41a85c5105d)) (q (w 0x227e31d8696913b 0x228615a82b30f95 0x228e33b86c70d35 0x2222452c0ed08f9) (w 0x205440888a78b8a 0x22a640588171032 0x1f743ed88a70fa9 0x1cfa453c7cf0fb2))) (q (q (w 0x5a43dd48ab8ee6 0x22be33b869a915b 0x22c617e86551145 0x1a6a459c6cd0a9d) (w 0x22d636286770602 0x22de40f84b71059 0x22dc25c84b51035 0x207c2588838916f)) (q (w 0x12bc25c881c9173 0x5a43d948b99172 0x14e1ca80529177 0x19dc19385e70d71) (w 0x1f0c3e287c10cca 0x15c245ec7b10f7e 0x12dc40548bf8b8a 0xabc3fa48c19012))))) (q (q (q (q (w 0xadc3e448c38f96 0x1e62461c8c3055a 0x230c3cb87930556 0x198c0d3858c9187) (w 0x202440987f50726 0x1282462c80d0f96 0x19ac35348c78726 0x232e12f827e9193)) (q (w 0x11ba466c6250d4d 0xac43cc48cf89d6 0x11e2468c8a10f26 0x19ac35448d386c6) (w 0x235e33b869891ab 0x1272452c65b1149 0xc4c35548d9872a 0x237629488d891b7))) (q (q (w 0x211246fc6c5115d 0x1bdc08448e18b2a 0x93612681e691c7 0x1ecc472c2b70f59) (w 0x854108829091cf 0x23a61b1847a8423 0xcfa475c43f0aa9 0x1a9c18f48ed8616)) (q (w 0x1a72477c62704c2 0xadc3e348f18b8a 0x1f92450c8a10fc2 0x1d0a3f2c6550ca6) (w 0x77c1e787150e9e 0x23d62f781e691e7 0x186247bc395001d 0xbf434d48f98bde)))) (q (q (q (w 0x1c5a47ec65511f7 0x128238bc1df0dde 0x115c23e48ff8c6e 0x240e226846c9203) (w 0x1f7a482c67b03cd 0x1f22483c7c7055e 0x241e48382b50552 0x24261e283e7078d)) (q (w 0x1e8a37dc6ef0df5 0xcfa485c7a70b4a 0x135429a490d8626 0x243e19581e689ab) (w 0x2032488c4e90f51 0x2362489c83902d2 0x19c435548d98a46 0x245e33c84d8922b))) (q (q (w 0x11b248cc5050a95 0x1c540ef491b8c5a 0x247620886008e2b 0x132448fc3ed07ad) (w 0x24862a98555081e 0x248e2e682510c41 0x3a492c8730915 0x24a60888927821a)) (q (w 0x24ae27882f50d15 0x193a496c1790501 0x1541e4492f899a 0xdcc23f49318836) (w 0x24d611d87789267 0x15da49bc3130521 0x1a04327493986d2 0x24f6316827c9277)))))) (q (q (q (q (q (w 0x1d961e788ab0ec9 0x189c46d493f8bca 0x250e33b86b69283 0x1b92033c0670eed) (w 0x1c38889458ede 0x15dc10085d8928f 0xc040f349498ae2 0x25143a0494b85f6)) (q (w 0x9ea4a2c3cf000e 0x1dbc3a0494d84be 0x254628b8488929f 0x15ca4a9c5d10ae1) (w 0x97c14849558ba2 0x1bb637786ec92af 0x193a061c26d0185 0xd4c2b846ef84de))) (q (q (w 0x1134244495988d2 0x2576335868692b7 0x193a4afc31312ad 0x38c23549618cf2) (w 0x200a4b2c4eb12c7 0xf5a4b3c7ff0b72 0x187c30c84070b9e 0x187c0fd861692d3)) (q (w 0x176e30b85db12d7 0x25b610d81cf0365 0xd024b7c67f03cd 0x404247497185d2) (w 0x25d61ab846892e7 0x11aa4bbc41b0a89 0x1b9400349798c4a 0x18b423546e58dce)))) (q (q (q (w 0x86c1a846e784fe 0x117449d497b8446 0x25fe174868a92fb 0x49a4c0c7170ed9) (w 0xd5c3fb498381ee 0xf8c34349858ffe 0x2626062846e930f 0x1aa24c5c1a503cd)) (q (w 0x374465498d8616 0x251e4a381de931f 0xba44c8c62704f9 0x264e06e897f92fe) (w 0x77a4cac2730c9d 0x189434347118e22 0x1d041e7499788d6 0x2666312868a8e83))) (q (q (w 0x17542b9499b88d2 0x267e06e827e933b 0x1dea4d0c0bf04e9 0x15ca3bdc06900ca) (w 0x189c35549a38ba6 0x1b8436f8006934b 0x1b86275846a8dbf 0x1ae24d3c4eb0a81)) (q (w 0x145c4ad49a9864e 0x26b607b848e9357 0x11a24d7c50f0a81 0x3f409549b186a6) (w 0x26d613782d49367 0x26024dbc6770d71 0x1aac10b85e5061e 0x18409649818d4e))))) (q (q (q (q (w 0x26ee12f82949373 0x26f6246862d0529 0x12324dfc3730aed 0x36409649c18c5a) (w 0x2716313868a9387 0x145c3ee49c784fa 0x69c3e549c98fa2 0x13ac44549cb8fea)) (q (w 0x9f24e7c0e3139b 0x115c24f49d181c6 0xb4c168864e93a7 0x16f4179868885a7) (w 0xf3c455874a8b7b 0x22ae31284888e97 0xc224eac5b90f79 0x11fa182c30503c6))) (q (q (w 0x13dc445430988ae 0x187c1f5861893af 0x276e27b846a93b3 0x79a4eec55b0b19) (w 0x46a4efc321064a 0x79a4f0c00b0012 0x149c24d49e38bea 0x1174291849a93cb)) (q (w 0x27a622f84a093cf 0x1aea4f5c667022a 0x27b633383270a52 0x27be03480630efd) (w 0x1a2a396c7730e59 0x17fa4f8c66b09ee 0x178c47949f38822 0x136c2a549f58bc2)))) (q (q (q (w 0x27e62ad858893ef 0x14144fdc4350aa9 0x10bc293855293fb 0x280617a89f093ff) (w 0x161a501c5b90d11 0x1b344f64a058bba 0x281e04283c693db 0x28262d985a11045)) (q (w 0x1632505c5c50d31 0x3b423f4a0d808e 0x284632e858c941f 0x284e32d8457141d) (w 0x187a50ac3eb0aa9 0xfd40484a17887e 0x1bb6376800687eb 0x127250cc5230939))) (q (q (w 0x198c2c64a1b8a52 0x18c44d44a1d8ab6 0x16ac42849a98c66 0xcb44874a1f8b5e) (w 0x28861be8488921f 0x2232511c397078d 0x8ec3c54a258a52 0xb24327478b847a)) (q (w 0x27c617789f0944f 0x64a514c96f0d71 0x10fc1e3419386d2 0x28b6281847c9457) (w 0x28be2e383650ae1 0x28c617f82f903cd 0x276a502c37d1409 0x7941834a3381c6))))))) (q (q (q (q (q (q (w 0x156c2c3430783c2 0x28de1cb8a2a946b 0x25ba51cc2ef1009 0x28ee35f86bb0bde) (w 0x1cba51ec2ef10b1 0x1cbe1b083cf129e 0x253e2d985af1049 0x15e634b86430af1)) (q (w 0x1af635e863b0d7d 0x2682251c4ad0945 0x12ac50946bf85a2 0x22d632a88b49343) (w 0x255246ec4ad11b9 0x195c49c49558ca2 0x268e32889a29273 0x283a4dfc657137d))) (q (q (w 0x19442bc4a0f8cb6 0x23be12f88ee8af3 0x1a375c6eb000d 0x1ba400346e38dc6) (w 0x1ba638681de800f 0x77a386c70f03bd 0x1cfc1e741df8e26 0x1c4e3a183ce8e1f)) (q (w 0x15621e7c745079d 0x1d442ac473f8eaa 0x15663a985588e87 0x1c7233ac7750ce9) (w 0x1dc437a471d8ee2 0x1c1e3b887068deb 0x1bfa374c7710dd1 0x1dcc37146ff8ee6)))) (q (q (q (w 0x1c363b9870c8dc7 0x1d0a387c7730e1d 0x1dbc38047438ee6 0x1cde3b787368e03) (w 0x1ce23a2c76f0eb1 0x1da400347398ed2 0x77e3b481de800f 0x1cea398c74f0e61)) (q (w 0x1d3c3a4473b8e9e 0x1d363a7874c8e93 0x1c4a375c74f0dd5 0x1ca439347138e9e) (w 0x1c1639487048e4f 0x21fa379c7290de5 0x18dc0c1472987a6 0x1d3e29583d68307))) (q (q (w 0x3a3a8c071146d 0x11ec22d875386d6 0x1d56329850308fa 0x1d662d985ab1041) (w 0x1da61318261128d 0x1dbe140827d02ee 0x1dc621f83690791 0x1dce21f836d0791)) (q (w 0x16323bac2e70681 0x284e0d3887f8cca 0x188433d82510605 0x19442e2869d0d2e) (w 0x171c21d8616946f 0x1d3e292874e947f 0x175c520c2030d35 0x291612f827c9487))))) (q (q (q (q (w 0x291e07380eb001d 0x29263f183810fd9 0x250c35d8229065d 0xe0c3724a4b8cee) (w 0x2936245848f08aa 0x293e3f785a50fd5 0x294642a85a510bd 0x294e3ff85a51005)) (q (w 0x295641485a910a9 0x1ef452bc5a90f69 0x16942d6882094b3 0x1ffc2d487f694b7) (w 0x16542d2885694bb 0x290e521869694bf 0x3a530c42f0a95 0xfbc5214a6388b6))) (q (q (w 0x222433b8a6588f2 0x1faa533c5030ca6 0x1622534c7e30b52 0x156c2f38a6b834e) (w 0xb5c1a04a6d8cc2 0x29c6211854494df 0x2412539c91b04f9 0x241634e869b03f6)) (q (w 0x79a53ac6770d75 0x1b9253bc2530492 0x144c48a4a7981f2 0x107c21183ce922b) (w 0x131e33884c694f7 0x128253ec6ed14f5 0x34c0964a7f8c8a 0x1c37c810a9503)))) (q (q (q (w 0x1c3438f831e9507 0x2a1611e8340863f 0x11ba543c0070df1 0x99c1494a8987c6) (w 0x260a546c0f91517 0x13742344a8f829e 0x2a4e28985409523 0x235c3e24a9589ba)) (q (w 0x2a6632f8a74952f 0x2a6e3d883270f89 0xa4a54ec3f30bad 0x5843d94a9f8c5a) (w 0x2a8e33d869a9543 0x2a4a538c4e714e1 0xfc40484a9389c2 0x2a96175834087e3))) (q (q (w 0xf02553c0ef001d 0x1a6a554c3d70722 0xe3443b4aab87e6 0x2abe28388d2955b) (w 0xa42558c0c70dd5 0x66414a4ab38c4e 0x2ade3638a74956b 0x29e255cc4db08d5)) (q (w 0x2aee14a8a7981fa 0x280a55ec4e90a89 0x77c3914abf8cd6 0x2b0616181df863a) (w 0x1a2a561c4a908f9 0x2b1e1718ac58cde 0x2252564c6eb0e05 0x83435448958cb6)))))) (q (q (q (q (q (w 0x1b443e04acb8416 0x82c10686ac959b 0x2b4636388d6959f 0xc8a3a3c70f0e8d) (w 0x1d1c2144ad38b9a 0x8245598aca8e8f 0x1ba438c4ab38416 0x198c1c9849a95ab)) (q (w 0x2b661c683d695af 0x2b6e22b84a9093d 0x1cf256ec6c31285 0x1b0c54c4adf8dda) (w 0x45c08a800e95c3 0x82c104829695c7 0x2b9e0f6868c95cb 0x4b2562c2dd1589))) (q (q (w 0x187a574c05f01b6 0x252c1454aeb8bce 0x2bbe20e874095db 0x20143fa86d11005) (w 0x1d0406386e495e3 0x2b0e22b8ac295e7 0xa2c57ac6470d35 0x2be633986aa95ef)) (q (w 0x1b1c40a4afb861e 0x1b4442f4afd8d86 0x218257fcafd1032 0x2bfc42e88170d96) (w 0x2bde32a8af695ff 0x161a580c5e70d79 0x2c162f38b038726 0xcf2583c2d70679)))) (q (q (q (w 0x17c5404b0985b6 0x150c1ff86a69617 0xc3c19e4b0d8a32 0x2c46017800e961f) (w 0xa8a589c0690259 0x1644d94b15835a 0x2b9e0f78ae6962f 0x1aec36085e70db9)) (q (w 0x115c25488c69633 0x2c760df82949637 0x129258fc24b03cd 0x1aa2590c2a300a2) (w 0xfb42854b238ce6 0x250a593c47f164b 0x173446b4b298bda 0xf5a595c6550602))) (q (q (w 0x1b0c4574b2d87e6 0xf7c43848af8caa 0x1d842e14b2f87b6 0x1db42f24b318e26) (w 0x2cd62d587bc9667 0x1a2a59bc4e90a81 0x179c2c44b398cda 0x2c3e16e8b0e9677)) (q (w 0x2cf611782350e29 0x162259fc315067d 0x2caa5a0c5eb035a 0x190c3604b438d86) (w 0xe5408b84a0968b 0x243c35d4b478cce 0x2cae33b86c31656 0x1a7a5a4c44f08d1))))) (q (q (q (q (w 0x25041494b4b8cf6 0x1b2c1918a3a9283 0x92c1918a28969b 0x2762514c6cb04aa) (w 0x1b2c2f38a290bce 0x12a422b8ad6969f 0x2d461c983c695af 0x163a5a9c67b0d31)) (q (w 0x13c42a04b558bd6 0x11f448f847e96af 0x14642898712923f 0x1464289874096b3) (w 0x2a462278a9096b7 0x15125aec5dd0d59 0x95458f4b5f884a 0x1294324858c963f))) (q (q (w 0x2d8e274880496c3 0x12725b2c4571129 0xdec1e24b678726 0x3a45534b699212) (w 0x25061898940954f 0x16342c382250365 0x1b422183c696d7 0xf1c01183be96db)) (q (w 0x2dc61bd83be96df 0x17f25b9c0e908fd 0x2a644a18b758452 0x2dde02183c09533) (w 0x12725bcc4cd0d05 0x3a5bdc395022e 0x17b42ed4b7d88be 0x2dfe2f786b88bb7)))) (q (q (q (w 0x2e062e585071111 0xcfa5c1c05b0255 0xec40954ae595ca 0x2e1e1f78378970b) (w 0x170c1b087310ec1 0x11ac0fa801b1713 0x2e3602a81d89717 0xa425c7c1b903b1)) (q (w 0xa525c8c311033a 0x1bac53c8b93833e 0xd025cac7150e22 0x14b424d4b97846e) (w 0x2c1632f8b049733 0xe8a5cdc2e90d11 0x13ec1eb4b9d8822 0x125c1d04b9f8a02))) (q (q (w 0x170a5d0c04f081e 0x41a5d1c6e90eba 0x269a003c0070df2 0xc4c19e46f982b6) (w 0x2e9e2158552974b 0xcc619881e50665 0x3a199c40f074d 0x19844db4ba980e2)) (q (w 0x2eb636786969757 0x1a5a5d7c50308f5 0x179c5144bb18b8a 0x1145064a298cba) (w 0x2ece2e38620941b 0x2ed63ea85a50fb1 0x14411285850369 0x2ee636389b6976f)))))))) (q (q (q (q (q (q (q (w 0x1f5a5ddc4270a85 0x64a5dec7cd0b3e 0x1cac1b0419386d6 0x62c2b94bbf8dbe) (w 0x16b43ec4bc18b92 0x2f162ad85729787 0x11ea5e3c4570941 0x177c35341938326)) (q (w 0x3ec07f86ec9793 0x1d041e78a4d1797 0x2f3622b8478949b 0x2f3e259836908f1) (w 0x6d20c9c4b30325 0x140c34e4bd18436 0x2f5621f862097a7 0x2f5e1768ae70681))) (q (q (w 0x12b45ecc43f0aa5 0x1304262846a97b7 0x2f76080848c898b 0x11f25efc55b0c9d) (w 0x15125f0c479005a 0x3540934be382aa 0x49a5f3c15517cb 0x35c4674be982c2)) (q (w 0x2fae12f862e919f 0x22925f6c5170df1 0x12b42a548a5896a 0x11142a84bef887e) (w 0xe3c2c34bf18d9e 0x2fd632e85f317e7 0x2fde32e85e70d6d 0x1af25fcc42f07ad)))) (q (q (q (w 0x2ff62f68bfb8a56 0x38c5ffc2e704f9 0x1282601c25f1803 0x8040c74c058cc6) (w 0x231e33188c6980f 0x1202604c6311145 0xda423f4c0b8ade 0x2dc65b78b70981b)) (q (w 0x2f5421f84ad0b96 0x19dc17f8698981f 0x9f2608c5d30ca2 0x24e2609c0d505ea) (w 0x194c5164c158ab6 0x305e2188552945b 0x11fa60cc1610a81 0x11f260dc47d07da))) (q (q (w 0x19ac46d4b27964e 0x3076280847a91b7 0x307e24d804f093d 0x1a821cdc39b0939) (w 0x17142b94c2185d2 0x30961bb85769847 0x15ca613c04d0941 0x2dd435d4c29850a)) (q (w 0xda42b84b758d6e 0x236e28b88da9857 0x3032616c25f17fd 0x194c5574c0d8cae) (w 0x30be22b84a9155f 0x2422618c195052d 0xe5c1e24c33872a 0x2ec63288bb0986b))))) (q (q (q (q (w 0xe5c2ad81a91421 0x18ec3228c1e9423 0x285650a869c986f 0x30e636981690a9d) (w 0xf0261dc1530679 0x188261ec43506ca 0x18c0964c3f84ae 0x3b41b4847a9883)) (q (w 0x128c46c83d69887 0x31160ab834091b3 0x18725a9c5c516a5 0x4441cd4c47843a) (w 0x312603d87728737 0x4441ca8c3d11b1 0x116c60648d980e2 0x312e2ad8576987b))) (q (q (w 0x23ea626c523122d 0x194450548fb8da6 0x313e189833a9417 0x3146292867d09b1) (w 0x314e204840b0d79 0x1a5a62acc1f001d 0xfac23c8c578c8a 0xf0262cc65307ce)) (q (w 0xe4c2c74c5b80f6 0xc4c1494c5d8cc6 0x307a630c25f18bf 0xba413d4c6388ba) (w 0x319e22f88c698cb 0x225a634c42d0c3d 0x156c2b8489784be 0x1512636c36918d7)))) (q (q (q (w 0xefa498c12d1262 0x31be1c6842d06d2 0x1862638c1730ae9 0xe3c1e34c738be2) (w 0x31de0ad833c98eb 0x127403884090781 0x17b430f4c798222 0x24ce075893298f7)) (q (w 0x187263ec3a30935 0x12dc6214c7f98a6 0x320627484689887 0x240607684ab1201) (w 0x127a5e6c3691799 0x19242b84c8388ba 0x15dc6038570990b 0xf22603c6370c92))) (q (q (w 0x39c61e4c87887e 0x322e36788f09913 0x1a5a646c6670545 0x194433b85c50d86) (w 0x324604183c8991f 0x324e281865308f1 0x325628186c51111 0x274a64bc3d30a69)) (q (w 0x136c34f49d38cce 0x2ca62958b289933 0xcf20ffc1ff031d 0xfbc1bd4c9b85d2) (w 0x176a64ec3bf16de 0x176e36483d1085e 0x2df264fc8850529 0x198c24e849f073e)))))) (q (q (q (q (q (w 0x328611085fe96fb 0x1232121c2430499 0x11c1d3424d889a 0x328e1df83c90822) (w 0xe82652c65d0b0d 0x329e2c4858b0cc6 0x32a61f284c1079d 0x1bba58dc6631635)) (q (w 0xc6447946ef8cca 0xbc0c74cab862e 0x32be2ad8a12995b 0x1e42658c1630ef1) (w 0x3943764cb382c2 0x13a44cd4cb581a2 0x13f422e8c4c996f 0x10ac21a83d6989b))) (q (q (w 0x167c2d688569973 0x2eae4878baa9977 0x32f608088850525 0x1a5c10182c503cd) (w 0x1da413e4cbf8d36 0x2f3632b8bcc8ed3 0x2e6632f845d1731 0x1a2a495c66b1255)) (q (w 0xe4c4ee4cc185e6 0x287c2d0885713bb 0x12bc24e4cc3929e 0x14044694cc58226) (w 0x41455a817e91a7 0x1c5438886eb0e02 0x9ec0f9868c998f 0xfc2464cc985e6)))) (q (q (q (w 0xe2a665c105052a 0x145c4924ccd87f6 0x12a45b249258626 0x333e0ad8b5696cb) (w 0x49a662c5291989 0x35c4eb4cd182a6 0x27e60d689f899a7 0x11a23b3c7370ecd)) (q (w 0x23342454cd59932 0x335e2ad8b04919b 0x336632a85031201 0x303266dc18b1345) (w 0x26da66ec4570952 0x1a7a66fc5e70cba 0x156c5814ce185ae 0x338e1f783769607))) (q (q (w 0x339633585170d4d 0x1aea673c4e91115 0x6945aa4ce98cba 0x33ae07b84a496ab) (w 0x329e2c58407194d 0xe82676c1510259 0x1202677c5890822 0x284a678c65706d2)) (q (w 0x17b46344a1399de 0x6a41cb858c98d3 0x26c626d89b099df 0x28c2475c4b911d5) (w 0x10242aa4cf38bde 0x306628b8c1899eb 0x33de21f84b30aa9 0x2c341fd862512a1))))) (q (q (q (q (w 0x27e633289f899f3 0xd0267dc41b0a85 0x4346334cfd82c2 0x33fe017837698cf) (w 0x34062e5843b0c41 0x154a50ac5051429 0x3042222c167088a 0x1b0c66f4c118d8e)) (q (w 0x2f362548bcc99bf 0x2402644c4b71911 0x12c463349018cb6 0x1dc6259877098cf) (w 0x2f3a3a8c4b90ea1 0xfa462c4bcf8cae 0x2d4e3288b5298b3 0x23ea624c4b91891))) (q (q (w 0x12a463748fb8caa 0x1ca627f872898df 0x23623aac4b30ea9 0x16bc66148d98962) (w 0x22a657f88a89987 0x2caa533c6c514cd 0x19745a74b2b8cc2 0x2a6632f8a98969f)) (q (w 0x303a58cc65d1631 0x240444c0f8d9e 0x2c07a4087810e 0xf5429b408981e6) (w 0x18f42c740f38a66 0x13cc59740f58b16 0x16842d5884e8a67 0x162e05889e88a6f)))) (q (q (q (w 0xf3a2c7c1791195 0x2ac24f4c4dd09ce 0x19146054ab181a6 0x2cbe34d869d15ee) (w 0x1e6a5deca091779 0x18ba033c9ef00ce 0x40c14786ed0e7e 0x122c43683830702)) (q (w 0x11341ab83590912 0x9fa147c44d08d2 0x1b144a1438182fa 0x1d863a4876093df) (w 0x1552605c3ef0d39 0xfb467f4d038882 0x341e08081289a0b 0x342633b86610c9d))) (q (q (w 0xc062e683010d39 0x13f4685c50507ad 0x10fc259854a9a1b 0x14a425784449a1f) (w 0x344e07d848a9a23 0x251268ac5ab0fb9 0xeec23e4d17870a 0xa5268ccaa70902)) (q (w 0x11a268dc10304ce 0x327a4c3c4f3130e 0xde42404d1d8202 0x1ee428b87c49a3f) (w 0x21442d488249a43 0x2eec3e04d2394b6 0x349e0ac87789a4b 0x278e32e89e30b21))))))) (q (q (q (q (q (q (w 0x2f2267accf50a9d 0x129c6494bc98c4a 0x2e5e0ae8b969a53 0xa4c148803b0211) (w 0x134028849c8213 0x10c023849c9a57 0x198c1c989e69a5b 0x19c428d86a69a5f)) (q (w 0x220e44186a89a63 0x1a5a699c73d0715 0x120269aca430ba6 0x150269bc6350c92) (w 0x6821eec54307ba 0x2002385c6eb0e16 0x20f269cc7ff0b2a 0x34ee40e883b182a))) (q (q (w 0xf743a3823711e5 0x156c53542378a86 0x8040fb861a94d7 0x2b26564817e9a7b) (w 0x185a69fc51d0d59 0x2cf26a0c5cb086e 0x350e19e8341061a 0x255a6a2c4c907ad)) (q (w 0x127a6a3c19d0632 0x352622f8667022a 0x352e21f85c50c41 0x2ee2605c3ed1815) (w 0x1f40074cf399e6 0x5a425785549a9b 0x35464c580f49a9f 0x4446958d2d00a5)))) (q (q (q (w 0x274e08989d280a7 0x9ec13e80191591 0x29dc045809e9a57 0x7ec1a84a7780ea) (w 0xdfc2444d538406 0xe7c2c6437f8a3a 0x145428887409aab 0x356610685e49aaf)) (q (w 0x356e27b80e3138d 0x25126aec90f0d81 0x12dc23d4d5f86aa 0xf026b0c36b01d6) (w 0x358e1b5847b003e 0x359612f81010525 0x11aa6b3c66514d5 0x145c4364d6989d2))) (q (q (w 0x35b602383a09ad7 0x35be2c480510b0d 0x1cde3a087370715 0xa3e3358517051d) (w 0xa5a6b8c0dd0251 0xb8452246a58d4a 0x35d632e86b89ae7 0x34ca6bbc37d01e9)) (q (w 0xdf44d64d338dda 0x18b45ee49ad8546 0x35ee0808d79852a 0x35f62b98cad0ae1) (w 0x122a6bfc0c51489 0x19745dc4d818206 0x360e073800e9773 0x361601680b3001d))))) (q (q (q (q (w 0x361e28b81011281 0xa424a2c3fd1289 0x2a7c5ee4d89934a 0x115c6944a9f8202) (w 0x194c22b8be09a53 0x136c2344d8b8a06 0x363e4d8869e9b1b 0x238a6c8cc1f18f9)) (q (w 0x3dc15148e38dc6 0x1b2430b4d938616 0x365e0b0833e9b2b 0x366633684e30d0d) (w 0x309a6cdc0d1000d 0x13a44c94c2780a2 0x367e33586889b3b 0x29ca6d0c1730501))) (q (q (w 0xd5c2364da381ba 0x369e0648b949b4b 0x63a6d4ca790e21 0x145c4b94dab8056) (w 0x36b607c812692e7 0x15ea6d7c0af0c5d 0x98413d457b81f2 0x14642f086a69b63)) (q (w 0x36d628e83ce9b67 0x1532561c6531585 0x6643724db7895a 0x4044374db98e22) (w 0x19bc17086889b77 0x36fe1a989029b7b 0x35e26e0c1611935 0x35e60808039006e)))) (q (q (q (w 0x1c260d0870d0e11 0x370e18a830f0e29 0x2d7a6e2c44d130d 0x4143724b5f89da) (w 0x255c0de827a9b8f 0x4220dec25f0676 0x18b44b24a87950e 0x6544ab4c019802)) (q (w 0x372e07286e49b93 0x373602c80ff0251 0x373e1a082eb1b85 0x374619f81450675) (w 0x1bb256fcadf1999 0x1b1453a4dd3820a 0x375e1c4848c9bab 0x12246ecc4031191))) (q (q (w 0x10fc25d4ddb8a3a 0x4b225dc3c50786 0xdf425d805502a6 0x122225dc11f090a) (w 0x138c59c4ddd999a 0x377e11e87c09673 0x4a22e0c5c10d11 0x1c7c18e4de180b2)) (q (w 0x1bcc0a8806a9bc7 0xd5c1af8d79079e 0x21ec68384c507c2 0x2f74200846b08da) (w 0xd5e080886f089a 0x1bce34f86690d4d 0xf3a6f2c66f0d11 0xeb45df4de78a36)))))) (q (q (q (q (q (w 0xeb43974de9802e 0x12340948401002e 0x37ae00b812c875b 0xf8443784c50759) (w 0xeb6226846b08da 0x131659e8dcf067d 0x1eba59ec2e70501 0x85c18d4dcf81ba)) (q (w 0x24144bd82a29bdb 0x1b4c34d83510c76 0xbb42e0497b8ca2 0x37be4fe83d68b83) (w 0xf5a6f8c43f077d 0x2d7407a4df38a4a 0x379616e8de496bb 0x1cbc37d8003020d))) (q (q (w 0x41e26e83e113d2 0x163237dc4030e6d 0x59c3bc49e98362 0x1e01e80069beb) (w 0xf3a6cdc0e51b35 0x12e46f84df78ce2 0x25ec3288af49bf3 0x2bd618b8af892f7)) (q (w 0x19ce33982c30d55 0x2be62f3855b1949 0xa8a6fdc7130ab1 0x138c3a04dfd8cc2) (w 0x17142ba4dff89e6 0x36c61708db09c03 0x2efa552c2351549 0x380e235846d07c2)))) (q (q (q (w 0x381607281771195 0x1a1a703c2b30f5d 0x382e1488e098c4e 0x1fac3f88c8f0fdd) (w 0x333429f4e0d8fe6 0xb5c6d085789c1f 0x23d2708c5c511e2 0x18f451d8943058a)) (q (w 0x1944700857103fa 0x384e33b8a0b0b8a 0xf5a5ecc4b917b1 0x1b444074e158cf2) (w 0x9c0ff4e178d9e 0x19841938ab6804f 0x1b1c362880e83ff 0x3386670827c956f))) (q (q (w 0x38660ba82f10501 0x35d270dc6510aed 0x146c6da4e1d8bce 0x387e07188ca9b6b) (w 0x388632e855b1675 0x388e33083270d75 0x38961b087310e05 0x1f7c3f086771c45)) (q (w 0x190c2b84e278fe6 0x1f843638e269c53 0x17d44f74e278fe6 0x40c5454e2b8cba) (w 0x38b62e9818e9517 0x11a2717c8b10f5d 0x25743e14e3189ee 0x38d627b87c29c67))))) (q (q (q (q (w 0x1c52456c8ad0f21 0x189c3444e378622 0x38ee27b868c9c73 0x32d471ec25f1995) (w 0x39060418c869c7f 0x1ea2721c0d70f4d 0x35c3c84e4581ae 0x392606b87a09c8f)) (q (w 0x1e42725c0d70f55 0x17242ba4e4d9b9e 0x243c51d4e4f830a 0xac43d74e518cc2) (w 0x19041358a4a9ca7 0x9ac47a86c09497 0x3743cb4e558c8e 0x113471f4e578fbe))) (q (q (w 0x3966174868c9c7f 0xcea72dc62704f5 0x397613d8d2b03d6 0x397e16c82e50e29) (w 0x1fa2730c0e30fe1 0x1a2a731c7a101ba 0x399e2b38e659cb6 0x39a625c80831455)) (q (w 0x17d42f98d0b197d 0x19dc32e89ef14ea 0x17441eb4d0b8d8a 0x39b61c1848c9cd7) (w 0x384a720c4b91c81 0x3743f74e138d86 0x3743d14e6f8f4e 0x39b60828e6c9ce3)))) (q (q (q (w 0x312a739c2dd0679 0x93273ac659030e 0x9440f34e7781ee 0x9dc7264e79848e) (w 0xd5c08083ac9cf7 0x39f637e817e86af 0x14c273fc15b0a81 0x3a0653a89b7082a)) (q (w 0x1884741c2211295 0x172c21b8d410d32 0x17bc30e4d418caa 0xfa417d894b1cf2) (w 0x19dc2e586970d32 0x25ac4874e858caa 0x23b611688ec9d0f 0x2112744c01d1c05))) (q (q (w 0x366a745c847195e 0x3a3601e8d9b81ba 0xcfa21ec43d07ad 0x1dd2747c3110466) (w 0x83c0d04e91847e 0x2f2c1fd83ce8343 0x36c2a18a9507ba 0x285a090c5170242)) (q (w 0x79a54ac2571946 0xd646af4e9385aa 0x32c06d86ec9abf 0x3a5e0f583409d2b) (w 0x199465789f314d5 0x1aa46ac833a94d7 0x1b5436788169ab3 0x3a6e565833a9d33))))))))) (q (q (q (q (q (q (q (q (w 0x32fa74ec2f5111d 0x19447144e9f96aa 0xc6a750cbb10b8a 0x1e8a751c70d0e3e) (w 0x3a963d487a71d42 0x9f4753c1f102fd 0x3aae58f83509d53 0x32fa756c9f30b11)) (q (w 0x484244432d865a 0xf02090c44d10de 0x268a757c43506ce 0x17ac2c449a3830a) (w 0x2f745c285449d63 0x18725c2c10102c2 0x1a541238eb38be2 0x1b3c5d84eb59296))) (q (q (w 0x3ae61f683769d6f 0x15ca147c4e9051d 0x1b946ab4ebb99c6 0xfac29c854a9d7b) (w 0x290c34b83d107a6 0x3b0601f8d329d7f 0x15dc2b9802d19c5 0x3b0e1be8bdc99c7)) (q (w 0x3ad2762c18906ed 0x91c50b4eb5885e 0xd942ba4ec78bde 0x13242844ec98b8e) (w 0xc5474d4ecb87e6 0x3b3602d81289d37 0x29ca767c5dd01e9 0x18f42bb4ed1803a)))) (q (q (q (w 0x383c4ad4ed38c62 0x138c479495b9aae 0x15842364e0f89e6 0x3b561078ac08ac3) (w 0x10fc73489211c81 0x37766ee853e9daf 0x188276cc43b0aa9 0x3744454edb886e)) (q (w 0x3b7664e8bd49117 0x251a68bc3891a2d 0xdf47674edf833e 0x380c00e846c9d9f) (w 0x139c3974ee184fe 0x11b423580031dc7 0xb940bf40039dc2 0x3b8a772c27d04fe))) (q (q (w 0x9140f34ee38002 0xc3471b4245849e 0x3adc3218c22849f 0x10ec1eb4e378ca2) (w 0x19e4774c42f1dcf 0xa0251bceb7146e 0x1a5a744ca731d12 0x19442e883651c52)) (q (w 0x3bb600a82809dd7 0x342c71584fd197d 0x375a685c67714ea 0x30441914dd7820a) (w 0x29d2715c6bb1823 0x3bbe33b86b9082a 0xa02778c15f1881 0x38643b74ef385ae))))) (q (q (q (q (w 0x3bd62b2846c9c33 0x3bde66f85cd121d 0x235a77cc14f10f5 0x187a77dccdf15a6) (w 0x17a430b4efd8bd2 0xddc17f8c0a9dff 0x15c42b9802f195a 0x32b62ad86510b8a)) (q (w 0x15da780c21b01e9 0x38b632885711c5a 0x179c66f8ad30c31 0x6342bb4ad39452) (w 0x302c1bb4f0386da 0xf5a783c18d1e0b 0x282c30c86790bd2 0x377465a873c9e13))) (q (q (w 0x239a6eec44d08d6 0x1882473c7bd0b56 0x2c7c1b283d7085a 0x2d4c785c5710cf2) (w 0x19442ad85c51416 0x32b43ac48e791ce 0x239c3c84f0d8f9a 0x239e23282771e1a)) (q (w 0x3c3e3e985ab1089 0x187c30c843f0b8a 0x3c4e2f58a309e23 0x239c1a389651e22) (w 0x119413b8f0d089a 0x1ef42d587ac91cf 0x3c5e3288c229e2b 0x1f325daca1f1769)))) (q (q (q (w 0x16bc3d64f19929e 0x239e4738f1b8f82 0x36861a98da10aed 0xadc4734f1d9206) (w 0x190c78548e78f22 0x17143288a0b16a6 0x2f544b288469e17 0x171478582f9163e)) (q (w 0x1f5c29b85af10ae 0x239e47387be9e3f 0x3c2c5698d1510a9 0x16bc42f4d159e1a) (w 0x3512791c7dd1e43 0xfcc6088a751dde 0x3c8c32e88a311ae 0x345668a8bb50ca2))) (q (q (w 0x16ac30c85c510a9 0x2b4c51887dd0bd6 0x2ee2792c2f9163e 0x30445188bb98bea) (w 0x34547928bb51e46 0x21242d288449a2b 0x3c9e2fa85889e4b 0xbe45188b1f11f1)) (q (w 0x16bc42b85c51416 0x1e8a47cc6770a6e 0x1e4c7858f298b56 0x16ac3f54f2b8f36) (w 0x1f1a796c2b31142 0x1f8a797c7eb0b56 0x3c2c2b985711e0e 0x3cb4328855b0b8a)))))) (q (q (q (q (q (w 0x3cae47384651e56 0x3cb63c985af0f4d 0x3cc63f785af0f8d 0x1862795cf2b1e35) (w 0x28c42e28b1f0bd6 0xbe417e8f2f1e62 0x1eba795c8e71e56 0x6ec4738f2f91a2)) (q (w 0x16943de48e79e56 0x1efa799c7c11e57 0x23e43eb48e791ce 0x3b2c46b48f990b6) (w 0x15c417e8f069d97 0x156c2e28cad0ae6 0x2ef43ec87d50ca2 0x62478285709e0f))) (q (q (w 0x19442ad8c230b8a 0x1f042328a591847 0x2b4c6118a549e0b 0x3c1415b87a49e6b) (w 0x16cc2d685a91e0e 0x1e8a782c4650752 0x17ac30c85c5056e 0x1efc3e082571462)) (q (w 0x16b42d48f071e0a 0x119447383a90b66 0x38401e8ade91cf 0x2544437853f0152) (w 0x13ac28b844d08d6 0x3c8c369884915bf 0x1f4a782c6d10d8e 0x16bc7824f3795be)))) (q (q (q (w 0x1b1c79186d31e6e 0x16bc42b4f058da2 0x3c144734f378fae 0xdb40c48c4a9e0b) (w 0x3c1415b87909e73 0x3c142d68acc9e0b 0x3c2c3d148e791ce 0x1ef2782c79b0f4e)) (q (w 0x1f0479dc7b51e16 0x16642ca8acd1e7b 0x97c4e84acd91ce 0x3cfe16b88c313a3) (w 0x1f343ea8d4b0fa5 0x168479f8acc9e83 0x22843ca4f3f91ce 0x168456682fd1e7e))) (q (q (w 0x190c4ac48a191ce 0x17144788a0b09b6 0x167c45049598ca2 0x3ab42c648a191ce) (w 0xbfc1918bb891cf 0x18c6764acd9462 0x3ab61318e029773 0xd7426e86fb0d4d)) (q (w 0x380c235862712a2 0xd7622689031dc2 0x380e2d785ab1e79 0x6ec4118f0d129d) (w 0x17ac7884f0d8b42 0x3fc70c4f11963e 0x1fba70cc20710de 0x386479ec7ed1e22))))) (q (q (q (q (w 0x16842d781bb15be 0x23e256fc4651e1a 0x3c443e048f99a2a 0x28c417c844d1e3e) (w 0x23e456f85171e7a 0xbf45188f0d01ae 0x168470182d705f2 0x2b7e23281bb0b5e)) (q (w 0x1ec268ac2ab0f61 0x38664378e038202 0x3fc07d8011177d 0x11ac4378e2d07c2) (w 0x3742ad890306a6 0x11343e387d51e6e 0x47c1558e569e1b 0x3c460a781269caf))) (q (q (w 0x37ae4818deb177d 0x13d42354f1f81f6 0x3fc07d844d1bd6 0xac415287c889eb) (w 0x1fb456987f29bd7 0x201c56988009e7b 0x263c75386a09e7f 0x3bbc1f98d449d4f)) (q (w 0x304445188d70d76 0x294c33b865d0ca2 0x3516155880710ce 0x3d0e46585651205) (w 0x1eb27a2cdcf0f5e 0x2b7c7a28f479a2a 0x3d1415887ac9e8b 0x3d163e08adf1e76)))) (q (q (q (w 0x3d1a27ac4f5024d 0x373e56f8dcf06ae 0x37ac08080d70759 0x2b7c7a285a51b9e) (w 0x3741ab43ad9142 0x5cc6df8c4a9b9f 0x294442d898f0ca2 0x302435d4f458fe6)) (q (w 0x3594445830b09b6 0x3044674488b8cee 0x19dc4458a4f0fda 0x3026450850f1e8a) (w 0xa02674c5eb142d 0x3d163d789030aca 0x29743fe8ce91001 0x3d1606b8f449e93))) (q (q (w 0x36827a0cb1f1e81 0x1f5c6d0c9030ab6 0x25947a087d90b32 0x11343e387d50ca2) (w 0x3d0615587fe92cb 0x240c1a98ab91d41 0x1ff27a5c0d7089a 0x3d027a6c7f71a96)) (q (w 0x3d327a5cdbb1e96 0x145c1ab8f410556 0x219a7a5c0d71e96 0x1ebc32882ab1b42) (w 0x90c7a583571e82 0xbe416b8f4512ca 0x259656f82fd01ae 0x16542af8f3d149d))))))) (q (q (q (q (q (q (w 0x1a8479f8a529b43 0x165447c82ab1b42 0x1fba6d0c4650abe 0x1fb43f485991d8e) (w 0x1f8c3f98acd0dc2 0x28c422686a10f8e 0x3b1e16b82fd01ae 0x16645d585ef0fb1)) (q (w 0x23e63ee88f90f92 0x352c79ec6e11099 0x171430c85ef1052 0x2b344334f3f81ae) (w 0x3d0479f82ab100e 0x368476388f90486 0x2b7c22684651462 0xbf417c82ff05ae))) (q (q (w 0x90e45083ad12ca 0x21bc6e680fb06b9 0x3cc44248e6f0a2e 0x6ec2d585af0b42) (w 0x145c78643ad823e 0x1f643e9855f0b32 0x1f0247cc3ad176a 0x145c73149658b4a)) (q (w 0x2b7e08f83571b76 0x15fc1ae8e8b0ff9 0xdf477086270d4e 0x21bc24480ff01f6) (w 0xaac3fe435d889a 0x1f7a1aec35d0a2e 0x23e472b835d0556 0x22844b283ad15be)))) (q (q (q (w 0xd7612186d30da2 0xd5a1d6c5af0f81 0x36ec28b88f99c92 0x16644274965823e) (w 0x25946f5485190a2 0x1b44450835d075a 0x201a1aec2430da6 0x1fcc06e83570556)) (q (w 0x2bfc79185af0562 0x1b1c36888a10d0a 0x373a121c35d0486 0x3c4c30c435d8b66) (w 0x95c4b2cc23075b 0x29a43f787ed1136 0x17144b24c238d0a 0x259612b87ff1002))) (q (q (w 0x373e2328da18556 0x167c6e782ab1005 0x16b42d485b31e0e 0x308c1ae84650752) (w 0x16b42d4859f1e0e 0xea445084650b66 0xaac578435d8486 0x16cc2d68adf0fb2)) (q (w 0x1a141ae86d10da6 0x2c7a1aec2431142 0xac47834adf96a6 0x16b42d983a908ca) (w 0xac43ec4dcf8b52 0x16cc2d68dcf0da2 0x216a1aec24306ba 0x143c6048f351116))))) (q (q (q (q (w 0x167c61180dd1b76 0x2bfc2d485b31e0e 0xea4342835d0b5a 0x222e45084650486) (w 0x167c4458da11a89 0xd7457f85a91e0e 0xea42d685b30d0a 0x200a445c4650486)) (q (w 0xb5c35082ab12ca 0x167c4508c231116 0xd7457f85a91e0e 0xea42d685b30d0a) (w 0x3c1c15884650486 0x16cc2d685a915fe 0x119412183a906ba 0x302c78442438d0a))) (q (q (w 0x35f42b881fd03ee 0x19442e2855b0ae6 0x168440888151026 0xd760dd85ab0b5e) (w 0x3c9a121c2430f65 0x222e32e81e71316 0x3bf2450c36512a5 0x10b430b4953885a)) (q (w 0x19e40f383d70bd6 0x25962e28a0b16a6 0x185c30c83b91e01 0xd944b2894b0bd6) (w 0x204c2ad8cdb0ae2 0x19542d985a11012 0x39dc15149658b8a 0x308e2e681e69813)))) (q (q (q (w 0x190c33d8b410d3a 0x7e430c4d458d36 0x17a45f94da18b9a 0x373e10d861897e7) (w 0xf5a6f5c5cb07ad 0x17c430b4e57885a 0x373e1128dce9cc7 0x79a737c1951d9d)) (q (w 0x39de321867b1682 0xd02745c5f51755 0x3ec7444ec782b6 0x18c0ae812c9d13) (w 0x3c063758e5e9dfb 0xc2358ee308d9 0x23be477827a8007 0x290a02cc0590255))) (q (q (w 0xb141814ee387d6 0x3b8e77186969e0f 0x9ea784c5f513f1 0x135c2314f0d82ea) (w 0x1bbc16a80c18182 0xe742c64f1384de 0xa601483f09e4f 0x2c0a1f8c4ad1a5d)) (q (w 0x12ac4e94b038cc6 0x34be2538d8a93a7 0x3442594c6c51651 0x1b3c6804d118d92) (w 0x14e25880529a03 0x352a6c5c6591e05 0x19945a04d4b8d9e 0x35763308d5c9683)))))) (q (q (q (q (q (w 0x3a125b0c66316c1 0x12e476b4e858d86 0x2b4e3658ad29daf 0x292a68cc65b1a31) (w 0x190472a4a4b84d2 0x303e6a58c0e9cab 0xd7275ac6cf1d69 0xe46f4496592ca)) (q (w 0x29de0b28a769bd3 0x282a6adc2f51ab5 0x11ba614c5c51852 0x168c42b4f038292) (w 0x19ec61145a38b62 0x187a611c69b0d3a 0x3cd62168f318be2 0x3afa79fc0650259))) (q (q (w 0xa8a75fc67909fa 0x1a7a7a0c63b0c8e 0x38a434f4f458c86 0x336a714c4db06a6) (w 0x2d4c50581e70c86 0x3d2e30b82211296 0x252a3b3c7670bc9 0x10ec60586170bd6)) (q (w 0x2f142b8818d06ee 0x171436786550ab6 0x2aae55588d69e9b 0x237c45a8e8b1295) (w 0x3a2e0bb827e916b 0x352a741ce830c2d 0x1541e14f4b9e96 0x3c240f34f4f8256)))) (q (q (q (w 0x3d46487855b1e26 0x3d4e3728d570a81 0x1af27aac2231c41 0x1864284821d0992) (w 0x17bc5d885c51a82 0x1b0c33b8a0b1296 0x3d5e06b87929a83 0x1fb27acc0e30fe5)) (q (w 0x35e40954f5b81c6 0x2f7476082969ebb 0x2a2c22680db0202 0x3d7e06b87a49d83) (w 0x15c41a98e4b08d9 0x216c42a85c50ab6 0x11343ee85a10b56 0x90c19a82c10caa))) (q (q (w 0x3d8e3ac87cc9ec3 0x14dc3ea85950fad 0x240c714846a9ecb 0x16844234e29889a) (w 0x3c3a7b4c7d31ecf 0x39dc6c74f0f97da 0x2f1466d8571050a 0x171432a86650ab6)) (q (w 0x363c5f68f689b1f 0xafc160844d1e1e 0x3d92787c243066a 0x243c66f8bbd1a82) (w 0x3c3c7b04b439686 0xcd416082bf1686 0x1f625a1c4650486 0x3d42787c5990b42))))) (q (q (q (q (w 0x3c8c33b8f091296 0x3cdc2ad8cdb0caa 0x482791cbb51e1e 0x16bc42441218a2e) (w 0x139c78f4f518fa6 0x5840908127007a 0x3c8c7a889511832 0x2d0c5da8f2d0abe)) (q (w 0xb042268465090a 0x2d0e1218335057e 0x2ef43ea8d8f0fb1 0xea42d685a90b66) (w 0xafc160844d1686 0x30225a1c243066a 0x3d430f837d043a 0x302633281ad0bd6))) (q (q (w 0x35c3d185ab1ead 0x1f526c7c4db08d6 0x1f563ac8f630b52 0x35144a58c09087e) (w 0x11347b286651b1e 0x302636782690caa 0x156c66d8e771851 0x216a614c6550cca)) (q (w 0x3d2a6c7c7dd0b42 0x17146148bbd087e 0xafc16086cf1812 0x2d0e5a18243066a) (w 0x2f0e4a78bc31e31 0x1a625a1cb431e35 0x17346d085890c6a 0x337c2f3890f0536)))) (q (q (q (w 0x302633286770d86 0x1ab46cd83371321 0xfec20185430d4e 0x145c2458951007a) (w 0x137439b4991889a 0x122c01e8ddd09ce 0x145c4a88991089a 0x39bc3564c29889a)) (q (w 0x362628b89511b12 0x15c41a98f591205 0x368632885c50ab6 0x254437984031301) (w 0x19a4121844d0a2e 0x38c3f446f38d3e 0x256426d86cf0de6 0x7f46d0890308d2))) (q (q (w 0xaa46048d7d03d2 0x15f43018b43089a 0x156c2b88353178a 0x1bce78a85c50ca2) (w 0x3352604cbf307ad 0xdda66ac5c50ca2 0x186c6d0c3b907ce 0x3ac42c381af12da)) (q (w 0x18ec33d81e70bd6 0xae466d828519aa 0x15c41a9802f0de6 0x1134232855b178a) (w 0x17143288243066a 0x3d6c235402f9e2a 0x1bce64784db089a 0x1bcc2d08963120d)))))))) (q (q (q (q (q (q (q (w 0x3c542268c8f09b6 0x2d0c154828d005e 0x3d6c6df8ca28de7 0x1b3c21f84b90c2e) (w 0x12143f68c291ed2 0x258e1218bbd0752 0x1a9c3138d9b0005 0x21bc01e857f1a62)) (q (w 0x113428b89511322 0x328c0718dbe8007 0x1b3c21f84b90c2e 0x168448380030fa6) (w 0xaa43798d8f12c6 0x2d0c1218485051a 0xea478a85c50abe 0x185a379c02f177a))) (q (q (w 0x282c21f894b0bde 0x171433b86c31a82 0x2d0e5f6824292c7 0x10fc6a58e8312b1) (w 0x363c5a18f690d9e 0x2ef437982b912c6 0x119478a85c5005e 0xbe1218335089a)) (q (w 0x1bce07182e71e39 0x25662878a211949 0x3622017c02f1e35 0x18ec7584cd58626) (w 0x37762d987c89a83 0x156c5e281fd1af9 0x113466a8c289d07 0x3c661cb800e9853)))) (q (q (q (w 0x222a760c51d1d81 0x2fda78ece7912d2 0x19dc36185e712b2 0x34ca4acc44d0f8a) (w 0x2a41d5801b07f2 0x132423584690a62 0xf45aa8cbf09b6 0x143c245848906fa)) (q (w 0x1f143618cdf17ee 0x256431e86430c6a 0x15f4017844d090a 0x18d46868cbe92b3) (w 0x12241be8ca516aa 0x2fdc32e8b290a1e 0x1f1433b8cdf0bce 0xbc22689590d9e))) (q (q (w 0x21542ca885a92b3 0x1fac2ca87ec96ab 0x3c7e2ca87be8fd7 0x25664ac8f238f7a) (w 0x36d2470c8e1108d 0x12ec12684891796 0x11ac1a983e106be 0x113423280dd1206)) (q (w 0xa8c18586ac8977 0x163407a864b0bba 0x2544245837d01ee 0x1fa46dac5170cca) (w 0x2112796c1a7089a 0x32a42b44f4b9b6a 0xf3c311835b08d2 0x1ab469f86a904f2))))) (q (q (q (q (w 0x2acc1098c4f1a62 0x2a2c0728cb50e16 0xc4c4af8f431c7a 0x15f42268c290ffa) (w 0x33543f445698b52 0x33543ff46238fbe 0x11343118569108a 0x15f461487ba8ad3)) (q (w 0x3cb42b44ca98b52 0x90c01789590376 0x34fc6548f4a9a7f 0x6ec2268569034e) (w 0x15a61218959005e 0x1224234850f13ed 0x39a4720837d06a6 0x10fc25d87910972))) (q (q (w 0x1ebc25dca59089a 0x1b3c1218959005e 0x257a2b4c7bd0ad2 0x167c00189510b02) (w 0x3c7c226884f108a 0x90c4ac85690fd6 0x90c25d802e8007 0x1fac00187bd0d9e)) (q (w 0x122a001c9590ad2 0x145c66a8951000e 0x136c64787c4800f 0x12ee1a9844d08d2) (w 0x19442e2855b0ae2 0x1c3dd45698006 0x240c06880e501ba 0x90c2b487af089a)))) (q (q (q (w 0x17142ad857106a6 0x3bfa003c0030ca2 0x14141bb83d7087e 0x1c3678a3709fa) (w 0x156c5e285710312 0xbc121833508ca 0x1e00185c50ca2 0xb5c01a83b71d11)) (q (w 0x240c714812d024e 0x157c22680dd02c2 0x1eea1dbc2430ca2 0x393427a4569939e) (w 0x25dc31044f58f2a 0x56c4acc341045a 0x1b0c46b84db05ae 0x15a43f98e0d0fd2))) (q (q (w 0x19442af82430d0a 0x15a630180030b8a 0x11ac23683ab020d 0x2644245803d1b36) (w 0x113428b83b712a2 0x3802083c2430abe 0xb5c1a9828102e6 0x19442268e2908da)) (q (w 0x15fc24443b78b8a 0xa3408387ba8fd3 0x1604109870a92ef 0xf4189895f0d5a) (w 0x145c4a881071282 0x90c01781bb089a 0x6747808e5c820f 0xc4c4af825f1c7a)))))) (q (q (q (q (q (w 0x25dc08388470ffa 0x11341db80d101ca 0x17142af802f0376 0x90c2b480070006) (w 0x2ae451b41078f5e 0x1b3c1218335089a 0x38c0178003020e 0x104473484f4876f)) (q (w 0x1df451b8d0d02ae 0x10fc6a5861704b2 0xedc3f6859f0fc6 0x171400381070d9e) (w 0x90c19a80030abe 0x113479e4003805e 0x136c1be8e9e800f 0xbc226846b0912))) (q (q (w 0x197466f80030caa 0x19dc3618bf70a1e 0x35e46994007800e 0x4045ee812b0a2a) (w 0x32c06d81611b76 0xad43d54107889a 0x213440385a9020e 0xbc00182a710aa)) (q (w 0x1e003857d0486 0xad43c8850f1c31 0x1b0c5fb8003005e 0xc15380070cee) (w 0x16545df4007805e 0x151401c810707b6 0x4045ee8b850256 0x11a400d80cb02c2)))) (q (q (q (w 0x1e92083c44d08d6 0xad40abc7a30b2a 0x238469c84eb020e 0xbc12182a7000e) (w 0xa9c01740078006 0x1e821dbc003020f 0x1ff41ab84f5856a 0xc01781bb17da)) (q (w 0x15a61db8243000e 0x113466a81210f2d 0x90c001802f056a 0x13d47608dba8243) (w 0x21143fe85a90626 0x15f41db85690242 0x90c0038003005e 0x1c5a188e08243))) (q (q (w 0x12ec70040078242 0xbc0038003030e 0x240c5f68e488243 0x61c70083530242) (w 0xbc1218007056a 0x2a8c0f340078006 0x208a090c6551296 0x213a25dc5a90b2a)) (q (w 0x13d625d88210b3e 0x4842b4c24719d1 0x35447618f488efb 0x15f40f282470bd6) (w 0xedc29d802f0242 0x113423584db0602 0x250600386cf0006 0x16a409085690f35))))) (q (q (q (q (w 0x136c18089410f46 0xc017844d08d6 0x1d3a2b4c0070d9e 0x392c33b8bf71d0a) (w 0x35c2b449418d9e 0x254c1168dd092ef 0x1b3c27e850507ae 0x1e6c21f89230efa)) (q (w 0x1e5c3d183130b52 0xbc2b4894112ee 0x90c00386cf0006 0x54c43d4569876e) (w 0xbc0dd83568efb 0x15a40ab83b71a72 0xad42b4815701ae 0xf5a1dbc003005e))) (q (q (w 0x14143218a0b1d6a 0x61c71b8f1709fa 0xc00386cf076e 0x297c4284003805e) (w 0xede0018f32800f 0x15a632186350d35 0x1eea428c22914d5 0x1f02491ce4d139a)) (q (w 0x16643df49418006 0x1fb24a0c94112ef 0xba4c8c7ef0b32 0x248e49189f7855e) (w 0x28de42385991091 0x193c1eb8461001d 0x19dc32e8bf51422 0x16b43fb8c29100e)))) (q (q (q (w 0x232c13f880304ba 0x5cc2be80030486 0x17440178c4b0312 0x156c48183530ae2) (w 0x248c3d783b70ca2 0x3c230899494bf 0x222c4caca1107ae 0x201c33b865d17ea)) (q (w 0x1fdc6148f391142 0xc12188030b5a 0x156c4d1857d0ca2 0x34aa508c3b7005e) (w 0x2d22535c1dd05b2 0x19d41e684dd06c2 0x2fac3e085ad14d6 0x38f471f87330e7e))) (q (q (w 0x3945088cd504be 0x6ec226868501a2 0x248c1db855f005e 0x297c2be82430006) (w 0x22845fa899489bb 0x19dc32e888b1e72 0x188c2d687f30fc6 0x248c328844d0fde)) (q (w 0x156c4d182430006 0x1eea311c3b7005e 0x28da26ec62309ba 0xc26e8991139e) (w 0x237c42882a289bb 0xa0413f82d704ba 0xd4c26d8c4b02e6 0xc226890308d6))))))) (q (q (q (q (q (q (w 0x69c3328d670ca2 0x32bc1be824d01ee 0x137473d83b7005e 0x13764a087af13ee) (w 0xedc2ad86510de5 0x1f02311c7af0486 0x300c43346758b32 0x137400186231322)) (q (w 0x36fc73a42438486 0xede01783b70486 0x13763d380831049 0x1e9a083c1070485) (w 0x6ec1ab8623856a 0x1bce1218003005e 0xbc15a8e47076d 0xad43d243b78486))) (q (q (w 0x1bcc2cc83570e67 0x90c0dd810710ce 0x41e00183b7005e 0x3d7a001c0031c86) (w 0xedc08380030b32 0x20942cc88228007 0xbc15a8002820f 0x98c13f40038486)) (q (w 0x90e07d8126805f 0x12221dbc0ff024d 0x1cec3898ccd0986 0x1bce33c8a428987) (w 0x12cc716802b175d 0x1cee2ad83691272 0x1cfe27f850707ad 0x214628781ff1391)))) (q (q (q (w 0x187a491cacd1145 0x265651889418bd6 0xdcc4df802b08f5 0xd441248904939f) (w 0x27de00187b68493 0xb9c1a081c50501 0x19dc5208888838b 0xcd41604a118ca6)) (q (w 0x150428b88bc946f 0x3d4a520c57d0d0a 0x17c07d8a5f8846 0x373409681270a8a) (w 0x22f2520c7b31482 0x351245ec57d0d0a 0x1de4329825b132a 0x199400187c10f6e))) (q (q (w 0x22f428b85430836 0x114c53e425b9de2 0x107c6998489117b 0x22f44a849958a86) (w 0x145c2a1841f1a66 0x2b3432988a2917b 0x3ec45e87b70f8a 0x3734096812700be)) (q (w 0x2c4c2be800304b6 0x28dc52084db0f66 0x2934229895084b7 0x28de030841d0762) (w 0x5543d8825b0f59 0x1ecc0e287ae84b7 0x2bfa0e2c7ad025a 0x15042a2851714be))))) (q (q (q (q (w 0x1b946ab89949483 0x297e67c8542932b 0x13bc3768517079e 0x2652535caff09c2) (w 0x3ec5208a6b09de 0x3734096812700be 0xcd42be86851626 0x26946f686a6932b)) (q (w 0xa0413f86730c4e 0x22f426180150e4a 0xf742a18035083e 0x2eec09681270a82) (w 0x21443ec87dd0486 0x1b4436389950f8e 0x15f424281c5066a 0xa8a0e2c7b104b6))) (q (q (w 0x1b4478d441f84ba 0x71412d8aa110a3 0x277c0d6841e838b 0xb5c17f8a3104fa) (w 0x7143c8425b8cca 0x22f61178b3e838b 0x34ca4cac4b31a05 0x98c442848d0802)) (q (w 0x6b47a04a418c5a 0x24161a8869b120a 0x24120e2c1c50f75 0x174c59a425b84b6) (w 0xc8451881e717a6 0x194c07b825b064a 0x92212dc6d30a06 0x92636985030ca6)))) (q (q (q (w 0x19e033873b0f0d 0x92441085d313bd 0xb5c5e98067132a 0x290413f827d02f2) (w 0x4a4034806300be 0x1b4c281857d04b6 0x17e3d687af1b9a 0x4b43d680630ef1)) (q (w 0x17c0a7816b00cf 0xaf416089f7038a 0x8740f3405f8f22 0x69c3328a12838b) (w 0x33446c9833c843b 0x9f412e824982a6 0x8b45c6425b85ce 0x370a15ec341025a))) (q (q (w 0x69c12d49058472 0x6244df49958cca 0x26543d74a138ab6 0x3d443c89ac932b) (w 0x21cc353830b0bba 0x199428b8db50c4a 0x17c4ca87b2935b 0xb6c1758714932b)) (q (w 0xcf448283409483 0x146c22984c6920b 0xb7c1788714898f 0x29ae1f3837885e3) (w 0x1ec402f82ab1329 0x9bc151405f8f22 0x29f6130827c932b 0x220c2ee8d77153d)))))) (q (q (q (q (q (w 0x2a8e0808c310202 0x1c22589c4550e15 0x83c6bc81f10586 0x359414a8d07148a) (w 0x2d0e080825f1196 0x25cc64f8e6f1199 0x232c58e8b42970b 0x341c3d7810104be)) (q (w 0x2c4a02fc05f0afa 0x32f464f848b0632 0x3a5c1404b138202 0x4045c24b1d85ca) (w 0x17c3c84b858a2e 0x145c4398d8880bf 0x2fb601f848e971b 0xf5a614c105052a))) (q (q (w 0xdbc2c685890822 0x19ec33c84811316 0x156c329863b0c8a 0x17e06a805e9863) (w 0xf5a3c5c78b0f59 0x69c4d64ca986de 0x33360b0833c997b 0x2e0a02cc0ff00b1)) (q (w 0x17c3d74b8381fe 0x33561898b8c80bf 0x331e0bc8175198d 0x40464f8bed1625) (w 0x2fb612f8cc69627 0xa541888d790e15 0xb1c1814cc78256 0x340e229848a99d3)))) (q (q (q (w 0x360269fc05f0f21 0x2a4c5774d4588aa 0x2542577c3dd0a86 0x21cc35681951d9e) (w 0x352e1898517126e 0x354618c819712ad 0x1f046bbc23d0f59 0x6c4151830b0676)) (q (w 0x9f412e800f021e 0xabc6c0c2e70cca 0x34fc06280e701d6 0x59c3c587749b13) (w 0xabc5e1478b829e 0x1ed26c9cd3f0752 0x43e087800f1ac2 0xa8c1858d771ba1))) (q (q (w 0x19940078d810362 0x4e26bbc45b0c9a 0x1f023c5c0230f16 0x43c157878b1aee) (w 0x116c5d785031a7e 0x364c45b8d89145a 0x43e3dd8d3f0006 0xab43e585af1029)) (q (w 0x43c69f82af1a7e 0x143c61c87b2821f 0x43c3d7478b8916 0x26943348ce0821f) (w 0x30b43d848b78d56 0x3a446fa4ce1818a 0x4e46bbc14f0f82 0x1e625a80791b03))))) (q (q (q (q (w 0x1e4007806f1b01 0x34fc25a8a2d08b6 0xcd408782b919c2 0x34fc15b87b280df) (w 0x111c049809e80f3 0x1cec51883470052 0x3afc34d8d351926 0x31641eb867908b2)) (q (w 0xae4369855519ea 0x4d4099800f00f2 0x12d42818653090a 0x43c69f80eb01ce) (w 0x8c007402980de 0x28b422d8baf0272 0x18fc09c8a0d096a 0x22ec25a8a2d0c92))) (q (q (w 0x1ebc69f806f0052 0x116c242811c8053 0x34fc25a8ce1145a 0xf9c20583d680df) (w 0x143c6bb854c8127 0x1342c880930916 0x192422c806f009e 0x28b45d7863f0896)) (q (w 0x12d4281810f19c2 0x1be01480f71a7e 0x4bc516844b0f15 0x34fc25a850300de) (w 0xa63d7802901ee 0x1eea037c1051569 0x1ca477340298052 0x23ac087c55519ea)))) (q (q (q (w 0x47636784b50a06 0x1eb417389350681 0xabc08e8167029e 0x1f2a097c0291a7e) (w 0xab436782af06ba 0x4be0148d3f025e 0x22ec3e282e71749 0x4740a7812f0f62)) (q (w 0x2cca014cd3f0052 0xa43dd412f8e2e 0xde464940298f5e 0xc01487b6826b) (w 0xd763288bc4868f 0x11f21bcccd51005 0x3214606478b81ce 0x22ee32985c506d2))) (q (q (w 0x194c27f845908f1 0x2ad606a887a926b 0x2f9a566cacd1df5 0x2cce3c8828d1c06) (w 0x1ef2451c4ff1145 0x16843d64c858b2e 0x1ecc59987bf056e 0x3a0467988a29667)) (q (w 0x121454d87b10cc2 0x228e351853b0ca6 0x13fc34a8c7f0a61 0x2ccc45145318d7a) (w 0x103c1d048a38f66 0x194c56687b29667 0x17147414c7f9146 0x1e3c219861c99c3)))))))))) (q (q (q (q (q (q (w 0x1e3e0aa887a8867 0x1faa6bbc2fd0f5d 0xc8c2f78531191e 0xbfc17c8b1f03ce) (w 0x14c63298acd05fa 0x1ef415885970f59 0x194c56687af0f7e 0x121429d85311416)) (q (w 0xc8c67945318cee 0x7e430e4cf385fe 0xcba6c0c4090b9a 0x9d26c4c1e103c6) (w 0x9d63278481016a 0x282a6c9c62d12a1 0x3545f44d9b8c86 0x3a8433c8ca89b6b))) (q (q (w 0x13fc1eb4dd19762 0x290c1f7847a9bdb 0x37d633b86531112 0x43a706c1690239) (w 0x43e281834919ee 0x194c24080c51c21 0x28c458f8eb29c23 0x36044a14e1985f2)) (q (w 0x2eae2f686611756 0x308a6c0c52517ed 0x31cc0f34c239462 0x190c33d89a31cf2) (w 0x31cc5184e298b8a 0xca45fd4c7384ae 0x2fee6f58bd28653 0x35fc3948deb0905)))) (q (q (q (w 0x12d43948bfb05ae 0x1f12241c7910a06 0x343c72083630e9e 0x2e046f94bfb8a06) (w 0x120c6878bfb0f56 0xb1c62844838a06 0x28441eb830308b2 0x194c3f98b8111be)) (q (w 0xf5a241c4830a06 0x10ec2a54bfb9702 0x1ca45fd83d70a72 0x29d25fdc503096a) (w 0x198448783d70a4a 0x1eac3cb8b811422 0xabc4034a758a06 0x343c72083630e9e))) (q (q (w 0x12142418a7517f6 0x3a468f44838a06 0x1164628813d0016 0x7943298b8107ae) (w 0x295428183010242 0x285c2f787c494ab 0xc04090824714aa 0x4cc23e4a178a06)) (q (w 0x2956259853908b2 0x28442958f070d79 0x140c32988df0bda 0x91c7984a758f8a) (w 0x29d4180842f0242 0x2f8409a4a758a06 0x374209ac5030ca6 0x12dc5574bfb9c52))))) (q (q (q (q (w 0x12d40b48874955f 0x1eb40bc87bc90eb 0x12d46f98c389a3f 0x37ae64a85d10a06) (w 0xb5c3c888970f61 0x7fc329850311be 0x29240cd8d7a83ff 0x1f1c71389230fda)) (q (w 0x1a8c32981ff0f22 0x11645e78525066a 0x22c464a8deb1cd6 0x2294674419b8a06) (w 0x140c46f845918a2 0x31641eb41ff8ca6 0x12d40b485551d7e 0x33d2524c5030ca6))) (q (q (w 0xca2674c4b502d2 0x140c46f8a310bf2 0x229478343298ca6 0x152c2058c5310fa) (w 0x16422fcc52b096a 0x16462fb81af073a 0x194c43a8deb1dc5 0x1a43ac6770a06)) (q (w 0x314e28186531246 0x248c083ccbb020d 0x314c7358459179e 0x314e2818653192a) (w 0x12d46fa81330aa9 0x140c32986771dc6 0x37ae215854a9af7 0x7fe0ff85f907ad)))) (q (q (q (w 0x29222fcc0b101e1 0x152a524c50319d2 0x4d26fac4b3086a 0x2f4c34d85cb0c8a) (w 0x43e2818653021e 0x3b8c5e9c3490aa9 0x2f4c6054e278d36 0x191409a847918b2)) (q (w 0x140c329810f1c4e 0x4d6300861c821f 0x32a47358c571925 0x208a5e9c5030ca6) (w 0x16762d188250b3a 0x1f643e6859b0fad 0xc04090459b8b3a 0x168e7a68cac8b3b))) (q (q (w 0xf3a62bc1691dad 0x131c29f8421083a 0x1b945778141028e 0x291413d80190dda) (w 0x50612f8c291a8a 0x350a649c1550f49 0x13bc2a24cad9482 0xcfa6a1c42109df)) (q (w 0x32b66568311045e 0x131654987130989 0x114c33888631301 0x150c67c84c48ce3) (w 0x145c57d815b07ba 0x2c22431c829098b 0x1743764981861e 0x90c1db83cf0e8e)))))) (q (q (q (q (w 0xf7454980d5025a 0x1f821dbc5170a86 0x1eca584c7c50a62 0x1f14713c2770a62) (w 0x100c3b3838a9c53 0xa444a885830426 0x41443986ad134a 0x41628b89250626)) (q (w 0x1d1c47982eb172d 0x150c1ee8a9319f2 0x228a3b3c51715f6 0x171432988d719c2) (w 0x24967148b090f8a 0x1872584ce190e7d 0x19a435385dd15be 0x145c2e28b091416))) (q (q (w 0xbf46be4b098f66 0x2ec4478864305fe 0x106c5844b978b8a 0x2e5c26d85170a7e) (w 0x194c3d6892512ca 0x8b430e49259e2a 0x25962a183410836 0x338470883691779)) (q (w 0x2ec4322865304ee 0xa242404b0991e2 0x10ca240c6530af2 0x17c41a0822d0476) (w 0x16740ad84811952 0x180c34288a70fe6 0x191464785c50abe 0x23c416b8bb10cf2)))) (w 0x867 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,16979255381),(3,16108011748),(19,98967322140813),(20,76776124638478873618284631),(23,29139474219027),(41,8191322753158112985223),(44,391835709717291015),(47,9335092931777203462169),(51,756683904383131668),(55,391843407506776071),(60,9335092931778344312896),(67,900812294652559497),(68,116560313385109),(73,131406270963909),(96,117661972979867),(97,7748447747163028619411),(121,139653010940118),(122,130857387475110),(130,38387527280333984679600183),(131,16108011720),(132,84023517582450822507331602),(135,633901773084934052332917293249),(142,9335137992516583030937),(144,9445872497403442348204),(151,33854018585804027250196524),(154,5192925804921273132636621099106478),(160,314466089897991983743042510901),(171,126459139260440),(193,594282855571058041966338416809),(201,557139516457718221803860828308),(205,5172640915810359527676320865910871),(208,10847144917140509089798),(222,2398355985748178935849),(226,105015844151468),(239,4648867771589467684908),(255,348491518001413400020274755862430928437401),(264,30239925592079),(270,69823804974946435258982534),(283,152462619176798679263589277488309508358176),(289,391830761445163027),(290,102266461036689),(292,609121814252442988052010442772),(294,47834460635158),(295,1819489987813892140),(301,74355690162263947768700948),(314,340323245631276408314010312469946798882996),(327,38388006895679902000422967),(350,418473909750797363166662828052),(361,9076897086833086128283),(376,222105442885678),(384,9445872508950931742893),(386,138551351550132),(387,138551150149807),(388,9002984003701568995476),(399,4648863265240792809516),(401,140200686117036),(404,77380661434348274131263681),(406,633902378470293668717298966711),(408,139650863194294),(409,1035950524204638342),(419,9372085527155850346583),(427,3210116305033042796564),(430,1139540463600836772),(444,594281041038252138348533178433),(447,572004986935435337),(448,454892702778163205),(461,8191327264457945718919),(470,633901773564598946090261651632),(475,2576143347552223279466818176286745),(487,224306412503116),(494,53332622811168),(504,1040455223679312073),(506,130303671771268),(527,9076653868810755031091),(537,2854839791214882341419422561891298444262776884),(542,1013429776953229457),(546,77380144799411771630887057),(573,990910679573102740),(577,2854839791214801194447732670716902708787994648),(590,999917878962077846),(593,1013428127551529110),(605,15436677221),(609,67294236325151776657194310137004228614),(610,572010484829003817),(611,572007736318550042),(618,1144037465621381275),(622,8855198339041673674776),(631,53331683287072),(634,15436906696),(664,5192928284428313553112348198887476),(665,68725181653069),(667,15436906537),(684,222108194734179),(688,3726688205987186515988),(692,1153060608063275196),(698,129757741613220),(701,172880058922299996417120099891054009958404),(709,9076770979995400183955),(711,454893802491289620),(712,9076838540037728886919),(717,131956832010408),(718,9445872508950931742894),(721,42540427911503954656797334156552446120),(734,563017031214342189),(736,563017030409134125),(749,9408974517204422500559),(764,810731505945059460),(785,1080963427713548312),(824,2576143346645676529244132495335468),(825,69825297096763),(826,1966183),(846,1153060608667254972),(848,382838957366747161),(850,4685972946511357853718),(862,1153061708313116862),(863,100067639189659),(879,213856219611140),(880,53332018872340),(881,216055242866692),(882,218254266122244),(883,414377898519330836),(884,213858904293420),(885,222652312633348),(886,224851335888900),(887,75566866777478066511241399),(889,633901773675297423283573186764),(890,3186967),(892,53332622876737),(893,33551455035462749084246022),(895,3219749),(896,3252517),(898,3350821),(899,3186983),(900,30829748429675369062522886),(901,30829305680793252013326340),(902,216057927548972),(903,216060075294796),(904,217707194990636),(905,222657145061452),(906,222105241501740),(907,224854020571180),(910,3187007),(915,3350847),(916,77380587593325485431103688),(918,3219781),(919,30226466255621554296102916),(920,3318085),(921,1035927431439761432),(923,30830929165428868883472390),(924,3285319),(925,626467483794107376720407855272),(927,139103053717710),(928,217709342736460),(929,216060880781411),(930,3252585),(931,33853243727977340482420752),(932,3318097),(933,192970331111500),(934,3318111),(935,140202833862860),(936,8892371098750474723463),(937,959377234770149510),(938,9335065928324669931654),(940,15302459433),(944,2990417),(946,201766424133708),(947,2576143347552223252441371651604505),(948,18135842856281024290144260),(951,18135842856281025699545094),(952,8892362091552025682056),(953,72846230253995843654844549),(954,35737685065760),(957,756683907134595081),(958,391848905400328212),(965,73752592536779443454288019),(967,436896996301938708),(1002,15302459560),(1010,139104663273524),(1012,499956189795901522),(1013,126459139489844),(1064,141304224293032),(1073,76774168680055433857605673),(1074,463924093772251215),(1075,131956831862838),(1076,1148540514956067020),(1077,382835107532316694),(1078,69827377741886),(1079,51682885672982),(1080,563009333223923780),(1081,69825297276990),(1082,5192928284428276713678398740242585),(1083,9408812373322977894598),(1084,130857387319462),(1085,391843406298685460),(1086,1153061708313116883),(1087,1040455772025577638),(1088,12483518613),(1089,572017629976780822),(1090,51682885394454),(1091,34088551882774),(1092,9445881522748330311893),(1093,9408879933363091505321),(1094,9408839395470833500310),(1095,69827377725500),(1096,73751411787513494880026761),(1097,73752444949314405024301189),(1098,7969952822025367494789),(1099,32989040255001),(1100,126456656355462),(1101,8744567407048492089396),(1102,8744711522236567945300),(1103,9445872512251077689564),(1104,9335151505515361181897),(1105,42540468506036745254375726943958466613),(1106,8302025742199402438809),(1108,544751650374046837663964233792),(1109,67626274054214),(1110,106113677393944),(1111,9408979020803512697013),(1112,1148557007965921461),(1113,77077323035185857238147232),(1114,5192928284428424314659184190087349),(1115,5132053815797784379497192742101012),(1116,977365238222078024),(1117,76473450452711899523522708),(1118,571992889958408224),(1119,9335151512112632447172),(1120,8006751703236677795904),(1121,35187996295192),(1122,559606929959856526646206447656),(1123,8523368657784919367830),(1124,69827377872990),(1125,30240126828564),(1126,572017632124526614),(1127,53332018757657),(1128,99510097608728),(1129,73752777004220180550230217),(1130,69827377872958),(1131,9445881522748867313852),(1132,8449622213886123122823),(1133,4686035998007800373303),(1134,9408852905719019782279),(1135,9408979022453115945148),(1136,126459139850336),(1137,3172948079714691497988),(1138,12953264168),(1139,76775866424604137023193254),(1140,8117540287063462060180),(1141,77380144799410671112683673),(1142,105015239254048),(1143,787363113913812902760973451300),(1144,9445872508951536042172),(1145,3320765255823988736044),(1146,1148550412171165868),(1147,968384434159108228),(1148,554643080323162441116197126169),(1149,9335178524913699397813),(1150,9445872513898734166197),(1151,9076901584935490994326),(1152,990910129817165977),(1153,47834460618772),(1154,14905541230836763295776),(1155,84116263829544),(1156,972890232944377992),(1157,131956697399320),(1158,571992890495336480),(1159,140200551833772),(1160,9297843613625530097688),(1161,7895931627206777421888),(1162,69825498669118),(1163,9335052421375286984858),(1164,77380587521269540660576461),(1165,46733808001044),(1166,1144045712428294318),(1167,73752518749803148616515732),(1168,77379554463061318557016224),(1169,9408979022453518598337),(1170,633901773564495328657772568640),(1171,968358042658717828),(1172,118207768879236),(1173,69827377766453),(1174,454896551270359060),(1175,74357940935342691024781490),(1176,534850852725280490510132387860),(1177,73752924578172770226217093),(1178,1139531116745236676),(1179,571992890495352870),(1180,1031448573777617060),(1181,74357940935341590908985522),(1182,45633759518740),(1183,33854018585810625662386222),(1184,9445818460257039810735),(1185,9445881522749001547998),(1186,28715308994614063085436932),(1187,2140029502323630850052),(1188,76171329727819428086251716),(1189,139100905971886),(1190,32989040255012),(1191,16107765801),(1192,572010484829143110),(1193,9445818460256972906672),(1194,1139536614974398628),(1195,34088551882790),(1196,633898146602046584692788396064),(1197,65803398109453214013232656589188038662),(1198,69827377856604),(1199,571992890495377446),(1200,76473634987712128990462130),(1201,77078356138427325427032245),(1202,5192893617573556748997069774487584),(1203,8855464076159572877366),(1204,77380144857956366622785709),(1205,1153054011731607725),(1206,100067437764742),(1207,140204578291884),(1208,562985691106377760),(1209,4685909891719534927897),(1210,454914145604223049),(1211,1884273),(1212,67626139820052),(1213,348491185207636623302928506920389236228246),(1214,74357940935341591244529842),(1215,563000535318700052),(1216,69823350923296),(1217,83015275585556),(1218,8412616117598292582454),(1219,563017029335531597),(1220,81919790981188),(1221,1040433780048076967),(1222,105011884277870),(1223,382836208453320729),(1224,131956831846452),(1225,4612100396326712680473),(1226,9076653871010919268502),(1227,563009333223923732),(1228,68725651431484),(1229,563000536661000252),(1230,9003042556543501705380),(1231,382835108740366361),(1232,968391031027835033),(1233,1139536614974136489),(1234,69825297104947),(1235,53332622876704),(1236,9445881518350417797303),(1237,572010484829167686),(1238,8523220012053610373207),(1239,122602056810528),(1240,121509256011858),(1241,247715573369208839),(1242,9224227824150620070042),(1243,9445881522749001547966),(1244,328780366661976069),(1245,30240126844950),(1246,391851654179504150),(1247,1031448573777313925),(1248,47833453846550),(1249,238708374114467845),(1250,68725651243059),(1251,563000534983155732),(1252,9371909852130196578344),(1253,8523260544995784310824),(1254,53332153114644),(1255,8449626720235536687237),(1256,46733271162933),(1257,999917329071923353),(1258,125352715100269),(1259,68725315903508),(1260,1153054011731583152),(1261,68725181661204),(1262,9076838541687533412518),(1263,106115691372716),(1264,117657945956485),(1265,77077544414117043620905126),(1266,74357239914028594649227462),(1267,9076811514592278274246),(1268,9076838540037124972679),(1269,972895730301067411),(1270,9408965501208202059959),(1271,9408979023553500029150),(1272,69827377668161),(1273,1144046262788087982),(1274,38387490413869084560539692),(1275,16980279383),(1276,1071983720276615343),(1277,77379554481080115515695264),(1278,77380587521266241387438240),(1279,77380144799408473029337248),(1280,69827377668149),(1281,563017031214735420),(1282,1108012517093662791),(1283,4381515518200931632743579271610500),(1284,15436677161),(1285,9445872513900143747260),(1286,1108012517093875847),(1287,7969952822025031950489),(1288,9445881522747256512685),(1289,1040457422299537541),(1290,77380587521266241387331744),(1291,42540427911503047814804624099656409214),(1292,8302021240249378193558),(1293,9408852906269715513494),(1294,1040457422433992870),(1295,16107995177),(1296,109407715909714),(1297,8523368653936024158343),(1298,9408852906269715611798),(1299,74357940935336641697374386),(1300,1148550411634352305),(1301,8892344072204908544136),(1302,9335065929974743187604),(1303,9003096601389707141321),(1304,139101174472878),(1305,68725181661237),(1306,1108016365720871110),(1307,2576106208444350366860598569017353),(1308,1135007166018068534),(1309,77380661402831873436532908),(1310,1135033556780195901),(1311,9445818464106740195533),(1312,222105711386670),(1313,633901773896676373164203933900),(1314,32989040254996),(1315,117108257235078),(1316,42540448223626839297517530569990742169),(1317,77380661434346623454322867),(1318,232759931426677612220204130308),(1319,131956697628724),(1320,139654084722814),(1321,131956697645110),(1322,345767430809639267390875536904887716815001),(1323,1638501),(1324,1867976),(1325,15302459505),(1326,125357748830262),(1327,4685909895568966672416),(1328,77380144799411771899838671),(1329,117112149426308),(1330,348491185633614272747359012979740235178194),(1331,631425893449098665299034153170),(1332,125357748813876),(1333,1026935627428962436),(1334,9408924972111030050985),(1335,103908211294240),(1336,508960089911697440),(1337,382843355748802580),(1338,5192923329040788656944705330028670),(1339,58337533764408135539343493),(1340,1787959290313760772),(1341,1837530776884428881),(1342,32989308690452),(1343,9261373529272213880982),(1344,17593863831557),(1345,3173083187703512612868),(1346,508942496047636512),(1347,212944427136656475319624056836),(1348,490942942623146004),(1349,47832917008403),(1350,34088551653395),(1351,88520819679252),(1352,53332421550148),(1353,69825498669088),(1354,348489191385925354324619846342153684394153),(1355,9445872510601272983678),(1356,633902378470248625024578281678),(1357,106115690905654),(1358,1080994217999442092),(1359,391851654649405465),(1360,105559626096665),(1361,8522967767039405907993),(1362,35737148137504),(1363,117110136283270),(1364,539807146797449369332682391687),(1365,77380661434362020106969276),(1366,9408812373322977894601),(1367,9335011883480142913689),(1368,222652782518278),(1369,69822679752751),(1370,391843407708028953),(1371,1157565308946088000),(1372,121501739794452),(1373,14646962519995230396420),(1374,563003285440167968),(1375,572025879736918076),(1376,4648867771589669011500),(1377,9335043411426850447508),(1378,68725651284027),(1379,8389361723),(1380,30224768984008543076139012),(1381,69827176046639),(1382,77380661434358721370972353),(1383,69825296998447),(1384,9408979022453853921468),(1385,1148557009375518913),(1386,167679415926828),(1387,1040453574143418569),(1388,981902929958609095),(1389,9076798001594171465878),(1390,9408979023553701462238),(1391,77380587593330981445533873),(1392,9408979020803647135934),(1393,118209782145156),(1394,2398355982998862823446),(1395,68725651152941),(1396,382828510462550021),(1397,9445881516150924902576),(1398,76473560916982666328572052),(1399,14610393316863263711264),(1400,9482446177196128600118),(1401,27203708975691972105781252),(1402,69825297080375),(1403,77380587498732848476881044),(1404,1148550411634647238),(1405,69825297129531),(1406,1157565308946219072),(1407,1157494381789184064),(1408,9445881516150925017278),(1409,1071983720276877513),(1410,9408924972110828986569),(1411,103908211408928),(1412,633901773564567414846898110517),(1413,22542136057861),(1414,572024229395554336),(1415,572025876515348512),(1416,108312969494662),(1417,314467601055266492132563820548),(1418,74357461157846294518423702),(1419,247720521641435143),(1420,631425591586592153365460287678),(1421,1040449725718405270),(1422,292763115857379348),(1423,132504104681649),(1424,4990022472863264925714901640593543),(1425,69826370846779),(1426,1135030266232520901),(1427,623995532539951399431013286036),(1428,9408979023553701355727),(1429,9408979020803646873781),(1430,130306960736462),(1431,5192923329947630627136762545610900),(1432,33853944789827131569438764),(1433,1004420378071195782),(1434,1867817),(1435,563003286044188704),(1436,68725584339004),(1437,9408947495606859612326),(1438,35737684967444),(1439,571992890025566240),(1440,1085494518957400239),(1441,30830818381368988665061396),(1442,9408947493957323702462),(1443,7969961829224622252167),(1444,50583642480708),(1445,9335151509363249086651),(1446,9408947495606255362220),(1447,1148550411634450625),(1448,8523368657784785150088),(1449,9445872508951535780027),(1450,139653413634174),(1451,68725987065888),(1452,1824027674583752780),(1453,1783495277937418316),(1454,8523287566048020906046),(1455,563003284902903825),(1456,8523395679381877997718),(1457,9297978721614351212598),(1458,968391031363379333),(1459,8523395679932774949014),(1460,68916741666347340694356100),(1461,74357461319984127709347974),(1462,8892303531561723240583),(1463,972891882211819653),(1464,68916741666351189388239046),(1465,73752444949314404689027219),(1466,633902378359595187678180262094),(1467,65289669010057028514799751),(1468,1144052860663341242),(1469,8191327264457543311495),(1470,8523395679932774531204),(1471,77380661420849022000152751),(1472,9445881522748665798861),(1473,391853301903335431),(1474,8522967772538641768473),(1475,1067478469435760772),(1476,277331515718200808123054522372),(1477,18611402971251436539972530031500501053),(1478,8522967772538641825847),(1479,569507430690105025281710424198),(1480,463906499438460975),(1481,463901001544548359),(1482,2089231806845254059076751080964100),(1484,1148538315999994054),(1485,563017030878896181),(1486,1076486768202145926),(1487,123709890928846),(1488,122608969900183),(1489,33853944789819433645621292),(1490,571992890830938144),(1491,77379554490087314904653984),(1492,905307647540011140),(1493,77380661434357069821485239),(1494,76473782561672966145056988),(1495,9335065929974743072916),(1496,9445872513900143747292),(1497,9445818459157528420528),(1498,16107995304),(1499,131404995559591),(1500,22541666254865),(1501,508960090515644448),(1502,15436677288),(1503,30225949719762040749342724),(1504,9003096601389706944685),(1505,16107765928),(1506,1099008066954502308),(1507,9076770979996407218326),(1508,572019281391935567),(1509,1842020078028251140),(1510,1031445275377049801),(1511,8449622216635707965641),(1512,1035925232349929606),(1513,633901773121827541580049457358),(1514,9445818463006959935664),(1515,563000535318634528),(1516,77380144799411770624311449),(1517,77380144799411771564171424),(1518,391858252256043033),(1519,75566940623003906559590578),(1520,9003002018649834406021),(1521,53332488618009),(1522,29139205824534),(1523,53329870921750),(1524,436884899660742676),(1525,549493036112338997),(1526,1764713253186938012756388855562244),(1527,77380144799411771899830473),(1528,76473450434700800018350225),(1529,9076883578784056991945),(1530,1148544913740783817),(1531,9445881521099398504670),(1532,1085491219885859020),(1533,633901773933556344464890044585),(1534,9445881516150522241214),(1535,35737685082132),(1536,53332018733109),(1537,46733606707253),(1538,8523368657784919343254),(1539,8449559153044570308740),(1540,74357830277398995616235721),(1541,1153060606586691772),(1542,8449581680390569533588),(1543,626470505961037424157638836400),(1544,1148557008569901247),(1545,68723033915417),(1546,1040457422299799716),(1547,77379554490087314904318097),(1548,4685909894469454929945),(1549,9002984002601856114836),(1550,8302007727800557535380),(1551,9076798002144061571207),(1552,4612068860133533720601),(1553,77380587606848379209392302),(1554,604183958513321708272353575044),(1555,9076770979996205637767),(1556,423386197420032007),(1557,9003074083391570354377),(1558,35737819324436),(1559,1139528917520589001),(1560,5132071145447509560596275303620756),(1561,7969961826475842797703),(1562,8523368650087397916807),(1563,1130525566757953671),(1564,76472860125378542650794137),(1565,35738289143833),(1566,8449581680389965119635),(1567,9445818463005819019433),(1568,184665178586120209),(1569,8449599694788474871961),(1570,35738154827793),(1571,77380144857966262831538351),(1572,8892362091551219982469),(1573,1099005318040944804),(1574,1139534415481462938),(1575,571992890830938160),(1576,9408852908469007302810),(1577,77078356133921526843556033),(1578,74357129233564152391417988),(1579,77380144799400225215422617),(1580,9445872495206566863053),(1581,65289669010057028514816133),(1582,1071983719337238694),(1583,571992890495352854),(1584,571992890495377430),(1585,9076798003793396162695),(1586,562985691106394148),(1587,1040449724912705683),(1588,9445881516149314232496),(1589,1099008066954502340),(1590,9003074084491283308745),(1591,8892362086054467592393),(1592,129757741613093),(1593,633901773564598932896122118313),(1594,8523368653936427344008),(1595,53330676531260),(1596,534855084371945943980223701127),(1597,9445881516149381390512),(1598,4990042282019735149658621567631494),(1599,5192928284428313553059570969477173),(1600,563003285440184388),(1601,9076798003793396162710),(1602,15301664809),(1603,8892344072204908527752),(1604,1031441426146336915),(1605,9335137994716412084412),(1606,7932955736241568268438),(1607,1148557009375502556),(1608,7969930299079092674713),(1609,1035911484024823841),(1610,1148557009039925461),(1611,1144037465621381325),(1612,9335178535360133562461),(1613,562985691710398496),(1614,71637267500358471861739718),(1615,423386197419933718),(1616,1144046262788145329),(1617,72241804197143180798927044),(1618,1148548762367180998),(1619,71939609680760917881831558),(1620,1031444175731146949),(1621,38386715538020300621275180),(1622,1819489987276906528),(1623,1040457421293019305),(1624,79171347292193),(1625,83569393803297),(1626,1842018980395655174),(1627,563003285440069692),(1628,123709689569481),(1629,16108011593),(1630,8523220013702877814871),(1631,77380587633871626241040558),(1632,563017029805056045),(1633,1108017464158240809),(1634,9408852905718818726041),(1635,1137456434190005660549595778869261667550773252),(1636,563000534513369133),(1637,391858251249369095),(1638,436884902144081945),(1639,68725987065921),(1640,35735805804564),(1641,68725315903513),(1642,8522967772538641850423),(1643,9408924972111030313161),(1644,9335065929424987136153),(1645,1139536614974202029),(1646,1031442526463664276),(1647,1148557009375518910),(1649,73752924623208216073109653),(1650,572025879535558743),(1651,563003285574426644),(1652,77379554481078466382405785),(1653,9076798001593970114583),(1654,13745237663752),(1655,9076838540037326184583),(1656,8449599694789079015572),(1657,9408979023553701093565),(1658,9445746396616225054880),(1659,77380144799410671918325920),(1660,4685909891720273322016),(1661,114905475432480),(1662,436884902009765913),(1663,954875284611965093),(1664,1139543211977056432),(1665,51683154124822),(1666,995412079304810661),(1667,391843405828882440),(1668,77078356151936474907336882),(1669,633902378470275654319527960798),(1670,139103322218702),(1671,77380144799411771899814089),(1672,9408924968811555397777),(1673,423386199231766547),(1674,12953395254),(1675,31133160660864922755940356),(1676,66498779337646440900370566),(1677,47832447107091),(1678,423386197419933721),(1679,125355600289829),(1680,139652338819167),(1681,16107995336),(1682,1080917243191697440),(1683,9664471073),(1684,1139534415213011140),(1685,247606143699950350403966746630),(1686,999917878961578119),(1687,1139534415213011077),(1688,69826371084375),(1689,30830486416546749686530052),(1690,633901773896676373163666931885),(1691,1022438075987951764),(1692,126459139506230),(1693,64685390401004481809137736),(1694,1085498366040055973),(1695,1139537711398584407),(1696,9261351019521152245926),(1697,53331481927712),(1698,51682885427219),(1699,572013781216305199),(1700,999917878961954963),(1701,69820151992636554038665266),(1702,905316443633033350),(1703,77379554481079565961142425),(1704,571987392802971689),(1705,9445800424966601416864),(1706,9076838540038265684103),(1707,1783478785128718412),(1708,7423676388582859890083266424193084),(1709,8389304373),(1710,9408965508355497320620),(1711,27203967239142594794635270),(1712,990909029500002437),(1713,66498890031625530464845957),(1714,391847256133115929),(1715,1071983720276615337),(1716,563003285440184340),(1717,572025878663061566),(1718,963883583378350217),(1719,1108016365720846471),(1720,382835107062530056),(1721,562982392705753108),(1722,9445881521099197178046),(1723,139101174472756),(1724,391843405828792327),(1725,633902378470248623925267964057),(1726,73753182891143742128226472),(1727,81917643251765),(1728,77380661420846272550281435),(1729,959350843269759108),(1730,108312298430598),(1731,4685909891719199383577),(1732,105565935550637),(1733,1031448572972146821),(1734,121501739794500),(1735,139653413142654),(1736,609136020754362200886062203080),(1737,572010484829044787),(1738,9408924975959790854352),(1739,436884902143983641),(1740,68726725238869),(1741,9445872508951536099516),(1742,4612122914324849532953),(1743,69827377856572),(1744,954878033323925636),(1745,382843355748802585),(1746,454910297112125460),(1747,17114986961677228093904426061900455940),(1748,17531453733450004876681220),(1749,810742502202318997),(1750,247715573369307155),(1751,549493033964593171),(1752,68723436593188),(1753,572024229798355023),(1754,436884901539815446),(1755,68010268698601747599925408),(1756,143617668984422448746939432964),(1757,423386199433338905),(1758,68726724976693),(1759,108307734503444),(1760,4612122903329531928601),(1761,1819524072808636460),(1762,563017029469773901),(1763,14647106637931078631428),(1764,91813382119477),(1765,14647097629632178044934),(1766,391835709247488007),(1767,1153054011597119655),(1768,77380587593330983257678030),(1769,15089828495700107870212),(1770,9408979023552627589310),(1771,463918595878346759),(1772,572025878461669447),(1773,572025877991931983),(1774,100066833014838),(1775,131945757810729),(1776,184661330094096391),(1777,14462814842529937571886),(1778,68726725025851),(1779,15053115173532311601228),(1780,3689691127350883926025),(1781,77379554490089514531938505),(1782,1139532216055480524),(1783,633901772974222062692798636192),(1784,8892344072204908544196),(1785,1148541615004565708),(1786,77379554490089514330595529),(1787,1837538475210555468),(1788,8892344063958369992857),(1789,3763586205431351590988),(1790,9408695262138332397718),(1791,1783494178157273166),(1792,1139543212245418148),(1793,100061396803607),(1794,382836208453361669),(1795,12953264180),(1796,68726725247027),(1797,4612172457768839995430),(1798,9335137992516583301273),(1799,37782363340203724858834988),(1801,9408979020804116955332),(1802,139105066926284),(1803,1157564208629153856),(1805,1139536614974324900),(1806,9445881521099398504638),(1807,46732935602212),(1808,1148550411634647206),(1809,9445881521098123124919),(1810,10810242428942808555524),(1811,5192928284428313553105751129120832),(1813,633902378470293669817414828225),(1814,76473007717332334281031812),(1815,1148557007965921332),(1816,68725181661252),(1817,138546988810332),(1818,16912195669),(1819,9335137994716412084388),(1820,68726724984883),(1821,68726725189692),(1822,391858251249393671),(1823,15089828512194930057237),(1824,8892344063958235553945),(1826,1134990677303271445),(1830,98966247743509),(1831,1085493417432424617),(1832,9445881516150320717996),(1833,12953395252),(1834,77077913330979720920457388),(1835,1085487370991141065),(1836,563009333223759925),(1837,67623992074276),(1838,2028401911310838193864330094723078),(1839,1819489987679658030),(1840,1135006070466060309),(1841,9445818463005819134127),(1842,563000534983155748),(1843,37782953708079374922121269),(1844,8892344063958369771673),(1845,1139541013222342862),(1846,391858252457369607),(1848,8412399899736201928725),(1849,562985691710447648),(1850,1040457421158785193),(1851,76473819464168312483012780),(1852,132503634845865),(1854,14315123785353289572356),(1855,53332622934081),(1859,77380661380312225092722871),(1861,238718270792957957),(1862,3136266277794537988117),(1863,508942495712141344),(1865,75564874335436931207626906),(1866,1842018978516606982),(1868,1157557610485874752),(1869,572024227247915055),(1870,69827377725493),(1873,2361467000100808409132),(1874,633891798266001797567702925336),(1875,722987209224346665920328048644),(1876,722987208043732520057752944644),(1877,77380144655278989490208928),(1878,2028451434957481429006789376000004),(1879,68010047270111171421732997),(1880,9076883578784056729766),(1883,9335178533710396661980),(1884,995412079304810628),(1885,604183958513321706073128992900),(1886,29319956398883712532529156),(1890,69218825511269061470003365),(1891,53330676514864),(1892,1085493418036633764),(1893,5192928284428424283132887354212540),(1894,328776518169952263),(1895,127004733988935),(1896,3136216737647807332357),(1897,135805055565988),(1898,4648867771589668995111),(1900,77380144799410672119685280),(1901,9445818463005617758384),(1902,42540184490400455946929042787837460656),(1903,255033179546521786635035754500),(1904,2028451434957481429006239620284422),(1905,633901773896676373164203933905),(1906,722987208486467894123423760388),(1907,1085491219885859022),(1908,132506252427473),(1909,9445872502353862172873),(1910,270245116042616837),(1911,9445881522749001294014),(1913,103907405889556),(1914,454910297111830548),(1915,9408979020804653899959),(1916,725127372453650452),(1918,292756517445337105),(1920,19647295310230786880356356),(1921,382843355815747604),(1922,5192923314532313487735890480005144),(1923,864796144500637868),(1924,1148544913941913775),(1925,77380587593330981982445756),(1926,270245118056177705),(1927,16107503719),(1928,88512363937812),(1929,41543324348218522390642658449754120375),(1930,1867944),(1931,1139543212245663908),(1932,1040442028197036164),(1933,1966248),(1934,42540468476325277654113990845044048041),(1936,139654083887145),(1937,1884388),(1938,131956697989216),(1939,9076838540037728813191),(1940,125354526449688),(1941,1867889),(1943,35187862077464),(1945,1966308),(1946,9445818447062430515375),(1947,131956831748198),(1949,77380587593311189899968584),(1951,328780366661976081),(1954,9335151509363719110844),(1955,12952453160),(1959,62871559102898828831039510),(1962,9408924972111030116527),(1964,1144013269855019029),(1965,1035926877187514389),(1966,3209981184398831304711),(1967,1035911484024725525),(1970,15436906664),(1971,126458870366249),(1972,126458870956128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2725234,get4 s2725234 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2725234 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a9c2ee815b12c9 0xb5c58484330a2e 0xc5d888f10cd2 0x17b43e244338b8a) (w 0x8b420d861d07ae 0x56c16b83410a8a 0x136c28384ff0b8a 0x17143298a970866)) (q (w 0x120428b8e7e8903 0x3c54492843309b6 0xbf43d944338f76 0x15e66a985d68903) (w 0xf020acc1590eed 0x10cc3e045f19442 0x11e2219c7ad0b5e 0xf5a3bbc369096e))) (q (q (w 0x10a2453c00f0b22 0x33e43a487130ce2 0xcf42a183dd1b86 0x145c1a082350476) (w 0x19c63298b2e846b 0x93a352c6a51a39 0x24961a0833d0472 0x259651b8a811499)) (q (w 0x1d9c18a8acf1b2d 0xf742a18cf912ca 0x1b0c3ee89c91526 0x1d9e0ad84850c06) (w 0x1eba211c42309dd 0x35146e9496581da 0x28844428c289443 0x8d2510cd450dda)))) (q (q (q (w 0x297a11ac15b05ce 0x35847164a378a2e 0x252a526c3691886 0x85c2f24a819682) (w 0x189443985e58d4e 0x112c03885f0952f 0xf439b45f1801e 0x293201ec4890916)) (q (w 0xda42ad85710d22 0x1cde3298bc31e6e 0x17144048c6d1025 0x2a5a584c6530da2) (w 0x10ca597c7130ed6 0x2052428c53b10a2 0x16bc2d085b31612 0x14ec21988510f96))) (q (q (w 0x13842a048519e2a 0x2ea41e04b098a22 0x35842f88776972f 0x15042a184db0836) (w 0x17c664484b706d2 0x3d3a3b3c7670f25 0x1fda243c37d090e 0x8d408287e30552)) (q (w 0x17c211ac5b31052 0x214411a8f150ca6 0x14ec21986c30c06 0x8d6428815b0f5a) (w 0x1cda2f8c5b30f69 0x14ec21982351e1e 0x1d9c42842359e2a 0x1cde29d8433046a))))) (q (q (q (q (w 0x15c42ad84c51b1d 0x1cdc2d9886306d2 0x10cc36188510ca6 0x131678a85c50a76) (w 0xa0e327828319e1 0xa0c39bc45907ad 0x22842b88bf50d22 0x156c32e8c151a7e)) (q (w 0x1b6c79b83690cee 0x8d42628f0f1786 0x3c5429d84330ca6 0x20a211ac851066a) (w 0x363c2d9855b1856 0x194c36185c51392 0x3c5411a85171e36 0x8d629d8433090a))) (q (q (w 0xa0e36883351145 0x51c52244c58f8a 0x138453d46db8292 0x1efa3b3c5430a82) (w 0x2062428c7b1197a 0x56c3d9486398fe 0x27262298b2e9147 0x1c4c4928e8f1481)) (q (w 0x2cbe3688c3e94f7 0x37c45b831905e1 0x2cbc45487e10282 0xad438983cf1442) (w 0x157c00186850b8a 0x107420d8bbb07ba 0x150427084db0a86 0x23041b48c908283)))) (q (q (q (w 0xbc62e28b2f1012 0x22a61b484b70791 0x137608f84dd104a 0x22de1b484b71921) (w 0x180c64781051051 0x8d445b800305e2 0x1f8c15387f69443 0x30fe0818dc69857)) (q (w 0xa54188830d0e11 0x29044924c43910e 0x136c16b895898db 0x19dc64786c31416) (w 0x131443149598b8a 0x31fe33b86c317ee 0x2492648c6491141 0x29ea492c7131cbe))) (q (q (w 0x3243764cbd8846 0xec42474ce181b2 0xec66a18d570a86 0x123c1fd84e115e5) (w 0x13862a1854107ba 0x13846ab842509dd 0x1b8c37883b100d6 0x35e400980c70dca)) (q (w 0x4040dd81270256 0x34cc06c8b4280d7 0xfe01f84030b06 0x6ec01f88cd0f89) (w 0x4042478d45046a 0xec61b483c2807f 0x14c2212c0731a99 0xadc3d344e18506)))))) (q (q (q (q (q (w 0x16642be8afd09c2 0x131442f44ef846a 0x13162cc857d0fe6 0x37b2298c2b70469) (w 0x2cbc6398ea5086e 0x1e6c78285c506d2 0x1a14368853102ae 0x167c2ca85990afa)) (q (w 0x33ec26e46f1846a 0x16642be87a7000e 0x24d41eb44dd8b3e 0xda4216843715fb) (w 0x2304408880905e2 0xc26e86f10f32 0xbc62cf8595046a 0x2062262c4ef0989))) (q (q (w 0x13143f0881518fe 0x1664178850f0a2e 0x194c56684e085e3 0x34fc3d244c58d8e) (w 0x13be178853109c3 0x32241b48f190789 0x14c650984b70106 0x218a378c5ad1051)) (q (w 0x2022431c6a30d86 0x16942d688110a62 0x16a40a0881098ff 0x50628b82350ca6) (w 0xf1c54b837d12a1 0x202426180830ed6 0xf7420d81411182 0x297c61485430a82)))) (q (q (q (w 0x205443188190a2e 0x204c3fa825f18fe 0xbc427084ef0fc2 0x219a0a0c2350006) (w 0x17c2628991156a 0x327a178c141023e 0x4042cf803f807e 0x10dc6f68dd08987)) (q (w 0x1f8c7858b2f18e6 0x166434287eb1136 0x1316368859f0b2a 0xede28b8a5f076d) (w 0x17c11a87c5098a 0x13162cf8599023e 0x264443385170985 0x17c2cc84c510be))) (q (q (w 0xbc61788141023e 0x20043f680d51685 0x17c11a81bb05e2 0x5063d98141023e) (w 0x2564178c5950f79 0x16643e084c38282 0x8b467d861e898b 0x2fdc185850f067e)) (q (w 0x1b0c3df85e719be 0x2492277c6770282 0xf5c28a851107b2 0xf1449a84070a86) (w 0x22dc1b48e8f0836 0x41c42b84b70106 0x8d440087ed000e 0x116c3c5476b8282))))) (q (q (q (q (w 0x35841e38397001e 0x200c2d687f68f17 0xfac1f3857090c7 0x23062d687b49137) (w 0x256629889258f82 0x297e11a89919e66 0x1fbc29885ad0fc5 0x297c3b54a97949e)) (q (w 0x131626284e109de 0x15f45aa81051a71 0x1fda277c59f0b32 0x106c26d88b71442) (w 0x288611a85430a82 0x12dc1738d7f1175 0x288428b88071052 0x13be2cf814109de))) (q (q (w 0x13bc3ef81050fe5 0x13be2cf85990282 0x28863cb81050f55 0x13bc42f851709b9) (w 0x8d42cc859f1442 0x41226ec4c50282 0x200442d84f50752 0x97c6a587c489df)) (q (w 0x106c26d878a9443 0x12dc04185430a82 0x28844038a5d0a2e 0x131411a865309de) (w 0x13be0a084dd09c2 0x150c1d788730911 0x216c28b81050626 0xb9c13d41059002)))) (q (q (q (w 0x2724244478b84be 0x28dc2a183dd075e 0x1e2c40387f70a2e 0x4142988bc502e6) (w 0x8d432984ef0b8a 0x137427084c50282 0x33543f641058c06 0x50408287df0fe6)) (q (w 0x217a082c4dd098a 0x14c43fb437986f2 0xde42d68a2114a6 0x1dac2628141046a) (w 0x2a5c26e84e1020a 0x137427081050ed6 0xedc4034105846a 0x167c3018105156a))) (q (q (w 0x361c3f943798986 0x50426183790fbe 0x3246634379820a 0x97c5a1888701b2) (w 0xebe40087ed0202 0x1fbc40181011b69 0x17c1d7859906f2 0x6ec0a08105023e)) (q (w 0x1b0c7134105846a 0xde60dd88d08283 0xebe17e86d11e75 0xebc40444c39022) (w 0x130c0c38e0106d2 0xebe2cf8595046a 0x41411a82b50f21 0x1ec40358234820b))))))) (q (q (q (q (q (q (w 0xac440a406b820a 0x2052261c599020b 0xac440944c598fe 0xac440444c38986) (w 0x61c60a81050b5a 0x16643d341058986 0x160424744c38f4a 0x19d43df44dd993e)) (q (w 0x16b415a879a89c3 0x60c32744ef8c46 0x197444582fb04d6 0x165440841838cee) (w 0x40401f45819026 0xadc5aa81570a2e 0x13d41d485810506 0x1ed201fc2350fd6))) (q (q (w 0x24d472b42838b3e 0xda425b88b7155e 0x2cbc2218d268b03 0x15c432485810f32) (w 0x194c3df828306d2 0x55411a803f0b8a 0xfc1d787be807f 0x5543cb403f80d6)) (q (w 0x8d401f87f5056e 0x16a4404403f80d6 0x1e411a43af9022 0x1e611a8379007e) (w 0x5043e28b850f61 0xfc03c811f00be 0x2aba01fc06b02b6 0xf1420383d71922)))) (q (q (q (w 0x12dc04188b7126a 0x130a02fc3690ca6 0x1c083805f02aa 0x1e601f806b046a) (w 0x217a0a0c03f1e65 0x256469f43798de2 0x8d403c8141020a 0x17c2614079807e)) (q (w 0x2644082c007020e 0xfc035807902c2 0x30542774141846a 0x50469f890b030e) (w 0xfc03c8161020a 0x8d201fc23500d6 0x2022035c03f055e 0x34c203cc8130b3e))) (q (q (w 0x1eca082c4530fd2 0x50601f82350556 0x16062ce82471281 0x1cda311c2af1a7d) (w 0xa640e78d0918d2 0x19d63618b810ca6 0x19d412dc0d504b5 0x13d401f82350cc2)) (q (w 0x1ac0ab87eb0aba 0xedc5aa46758282 0xea430187eb0cea 0x1ac0ab816109ea) (w 0xfc11a82a70282 0x235c5d5873e876f 0x171432986c3191e 0x216c2cf88288ceb))))) (q (q (q (q (w 0x2bec08282368de3 0x30ac1738341159e 0x56c51b88510b3e 0xa3437885170c06) (w 0xfc0a083b70cea 0x167c3f14105846a 0x177447742378fda 0x370c393861b03d6)) (q (w 0x1c4c20d822d159e 0xf741a0833d079e 0xb9c5848a370a86 0x1e6a1eec51702b6) (w 0x2cf2378c7a50b3e 0x1dae3d587f301aa 0x192c31e81cd0545 0x1dac1ee87ae8fd7))) (q (q (w 0x31477943dd82e6 0x190c3298d370d3e 0x380433a83dc8ed7 0xfc082836900be) (w 0x8d41db85c50282 0x188c01f8235054e 0xfc1538235007e 0x2cc0784105846a)) (q (w 0x98c07f8ac88167 0x9f40938b1d0502 0x4b20a0c2e701aa 0x3540a083b79dda) (w 0x5cc3b5414185ce 0x41608284e087bb 0x188e40a85a51021 0x41403582a71a7d)))) (q (q (q (w 0x34fa01fc235007e 0x1ae60a8531030e 0x92c33c8f350a71 0x3da2082c8fd1162) (w 0x2f3c5de4235807e 0x8d42818bad0c8a 0x8d63298f650b8a 0x66a298c03f0f75)) (q (w 0x17440ff419b8652 0x194c64a88df1422 0x1b4c3d946758a06 0x21465588a408fdf) (w 0xefa445ccb90791 0x1e62458c3c9008e 0x3c3a0cdc19b0cea 0x292211ac7bf046a))) (q (q (w 0x140c3698ce910ea 0x1bac61f8b928ceb 0x21d6186824f0e22 0x120e3678a750905) (w 0x120c3678a75142d 0x10b421b83d68907 0x3fc1c4848e91a3 0x115622a8d128713)) (q (w 0x54c6688ab118d9 0x5060a9814091df 0x25062818bfb1d6d 0x7fa194c32918a5) (w 0x140c32988df0d8a 0x7fe64a85d30ba2 0x24e246fc6cf1281 0x20240c38bcf0c92)))))) (q (q (q (q (q (w 0x61c3d749418fc2 0x116c212888a92b3 0x12cc1b48bcf126a 0x14c428188df020e) (w 0x8d63df823505e2 0xbc624186c51af5 0x26d2212cf5d11dd 0x1441d044838642)) (q (w 0x2a8a445c5870b12 0x1a8c17848ef8626 0xd1c178c531023e 0x39a42078a54868f) (w 0x194c367811d1a1e 0x18fc67749918a06 0x1b1445a49c98c92 0xd0245ac7c90fba))) (q (q (w 0x285e16b81531bbe 0x26e655889b90dd5 0x192415f8a8115ed 0xc042598a2d0326) (w 0x1672510c6cf0a06 0x10fc2c04a3783ca 0xa140ec4a498d9e 0x17ac21780f51ada)) (q (w 0x1a6c2ce85811cf2 0xc0451b898b0ca6 0x4822c0c6cf0a06 0x160431d86431d62) (w 0x140c1808a371316 0x54c21241218d9e 0x3ec4dc43018202 0x1c52212ccd11482)))) (q (q (q (w 0x8cc15387f71372 0xcfc07f80fb05d6 0x54c6688981067a 0x28b44e4875481f7) (w 0xa1c0ec42338966 0x10ac5338ca10b03 0x1cc4e483c701ea 0x3c52483970352)) (q (w 0x140c11980e901de 0x38341a349818966 0x14c411a803f1a7e 0x121409087d51a46) (w 0x1f546918531046a 0x1d446c187548243 0xd1e2818d61176a 0x121470682f11321))) (q (q (w 0x14c40908d3f068e 0x30b452942f1846a 0x293c33a84c5055e 0xd1c11980c505e2) (w 0x48411a84851a7e 0xe5c55342338a62 0x288430f821b01ea 0x10fc2ce81050bd6)) (q (w 0x2ed41a386cf1a1e 0x121411989810a06 0x41611a85310242 0x48634f856f0515) (w 0x66a0c1c6530305 0x34fc014811f156e 0x66e0828235007e 0x66c28184810ce1))))) (q (q (q (q (w 0x14c43f781050a62 0x174c45381e68467 0x18ec33d86790ba2 0x156c17e88fb0d3a) (w 0x3a407787ef0f66 0x14c40cd85030466 0xa2077c235020a 0x8d401f8d3f03fe)) (q (w 0x16444a5419b820a 0xdcc6548121001e 0x1914326845b08b2 0x3b44528baf0c7e) (w 0x140c2ad8653096a 0x17146e78d4083ff 0xafa119c55b1d6e 0xcd40cd81ff051a))) (q (q (w 0x8d4082853101de 0xbf65c18ab085e3 0x9a40d689050492 0x1f243ec81530cca) (w 0x1e42124c793116a 0x14c419a819b03fe 0x285c0778235020a 0x140c32982330492)) (q (w 0xbc411a810503fe 0xcd40cd894b05ae 0x1e42119c53101de 0x8cc36787ad142e) (w 0x3bc19a819b03fe 0x3be11a81050a62 0x140c0778c8b1785 0x3be3da81050a62)))) (q (q (q (w 0xa40cd86c70651 0x3bc46f8235007e 0x3c9a014c531020a 0x11640078ca90352) (w 0x28b45d7863f08b6 0x12d40768a130ab6 0x21e411081d8807f 0x3c4c581e7141a)) (q (w 0x66e320826d04d6 0x3bc01482b10f65 0x23bc180885e83ff 0x2412110c2070f22) (w 0x201c0a982bd05fa 0x262c11087971006 0x268c16b82fb1296 0x30c409081870ab6))) (q (q (w 0x7fc01f8503054e 0x237c32985730306 0x61c73a819b0a62 0x3bc50989a30052) (w 0x48611a81050ab6 0x886062877d09dd 0x3ec18a84250579 0x1e5c401880702a6)) (q (w 0xcc0d482a70442 0x48406280e9001e 0x268c50988df0306 0x156c0c385731cea) (w 0x3bc014803f0ca6 0x7fc11a81050a62 0xa9c47787f681f7 0x1e6c4a081831052)))))))) (q (q (q (q (q (q (q (w 0xac42b9803f01f6 0xa413b81871cea 0x140c07788df1346 0x4142ad86530a62) (w 0x1a442194029846a 0x15c469f873b149a 0x1ac2ad865306d2 0xfe0148105046a)) (q (w 0x3c65c8397077d 0x12cc0c9893501d2 0xfc0c685310a06 0xda42b8806b0ba6) (w 0x4142ad8029182a 0x902014c653046a 0x12b424d403f95aa 0x25a40f3406b8a52))) (q (q (w 0x19f433f8b410b0e 0x179c5148d750c86 0x3d2077c3270d96 0x1a2a07dcb610d6a) (w 0x129c24d410589d2 0x17a451a412188ae 0x64e31b849a8307 0x11aa0ffcb6f001d)) (q (w 0x180469e4221927a 0x8ce0f083d1086e 0x2e6a11ac1971b71 0x13943a042498b6e) (w 0x1dc441342bd8dca 0xbc6425883510a6 0x2aea17ec3e30b85 0x97c06480d9046a)))) (q (q (q (w 0x161c02881b28603 0x18f44a443158b12 0x1b1454c43298c62 0x2e4163813c868f) (w 0x8044408030884b 0xef400781e3040a 0x126c60f85d70772 0x1a6c34e86310ca2)) (q (w 0x111a1dec0b9084a 0x10ce1e983d50e52 0x10cc21f8bcf1dc5 0x10ce22c84fd0cf2) (w 0x10ca240ca6f0d35 0x11040b644338ca6 0x13f42a783350a96 0x15dc1428302898b))) (q (q (w 0x1a6c7718d35058e 0x1274318863d0772 0x117462683bd093e 0x152c21f867907a6) (w 0x18c424044ef89fa 0xe9c09b83c48a63 0x3b8c327855b0ad6 0x4de33c83d50d2e)) (q (w 0xc32a87750fcd 0x9b400681368ad7 0x34d41638303027a 0x135c33c83d30d36) (w 0x13f433c85310ad6 0x4de21f8335029e 0x4dc26c86370901 0x1314277883f047e))))) (q (q (q (q (w 0x153c0a78679066a 0x13f42a5843f0006 0x30e42778912826f 0x8fe27e854f0a76) (w 0x1eba181c0030f71 0x15dc0b987b11196 0x18f433383b91dc6 0x127c24e8e4d0c62)) (q (w 0x153c0b683bd11fa 0xee62a58441087e 0x8fc181845d189a 0xc33c83d3026e) (w 0xee43c1413789fa 0x8fe2a584410006 0x313411f8c3909dd 0x110409b878308ba))) (q (q (w 0x13f42a5867907a6 0x341d141378006 0xb1c212813d093a 0x1a6c3188d90847f) (w 0x26ec534423f847e 0x1834653819514ba 0x4f42b4869d146e 0x3dc05c84250226)) (q (w 0x8fc3318c83183e 0x111c75b845d189a 0xf542a5854f02ce 0x4dc1e984fd0cf2) (w 0x38c1738a728773 0xc1dc87b8877b 0x1e6c2d487a28773 0x183414f85888903)))) (q (q (q (w 0x109408c85690d3a 0x198c6418c1f0172 0xf5422e8c4d047e 0x131627e854b0cf2) (w 0x131441d85a91039 0xc27e86791d6e 0x175a1dcc1370772 0x1a6c34e81e30ca2)) (q (w 0x320c05c8425027a 0x1174626823f0cc6 0xf5409b83b90606 0x4de27e867907a6) (w 0x78c32884c50bad 0x109409e869b0d3a 0x8fc3318c830172 0x13f433c83d307aa))) (q (q (w 0x1eda11fcc4d08ba 0x59e0b383b98866 0x13f42a7854b047e 0x59c2a7423f826e) (w 0x59e09b84fd0a96 0x109640580291019 0x1f9c26c82fb1101 0x19e40148459145a)) (q (w 0x1f9434d87b709fa 0x4dc11f84fd0cf2 0x2f8405984d8847f 0x1edc3298459145a) (w 0x19e40b3823f04ee 0xee2059c13709fa 0x152c05981370882 0x129c3dc40b389fa)))))) (q (q (q (q (q (w 0x2cc3db81378052 0x8fe01487b682cf 0x1a6c34e86510af1 0x1ecc0ae87788773) (w 0x10ce02882a282bb 0xc400781171641 0x1a6c32883750322 0xb3416382d1011e)) (q (w 0x19e41e9813d03c6 0x79a018c45d0cce 0x4b2047c9df162a 0x31043e641918ef6) (w 0x1e4a0c8c1910efe 0x6443cd87a70b62 0x1a742e681671c9a 0x12941d1808f05fe))) (q (q (w 0x3405c813b017e 0x22415580870062 0x23f41ea814f02d6 0x19e43338c4d09fa) (w 0x12b425384af08ba 0x59e36985230166 0x23c2e682ff0d39 0x4ec05f84a50746)) (q (w 0x21c018800d0172 0x199c1e983d5088e 0x19e447e808908ba 0xa6c65383a28063) (w 0x4f42b48351001a 0x78c17f82530bfe 0x23c1d1408783c2 0xf54006813b017e)))) (q (q (q (w 0x1a744bd85788113 0x277c044813d058e 0xf4c1ea8495010e 0x2fc433c89ed0cce) (w 0x12b42a882ab0062 0x313405984af094e 0x21e29184fd0da6 0xa7409e82c70771)) (q (w 0x2fc404384a5022a 0x313433c83d30062 0x129c257845d0cce 0x13f42a880b3095a) (w 0x59c36982ab0a46 0x21e001823e8063 0x1ee2044c5251c45 0x20ba018c0870062))) (q (q (w 0x20ea047c7cf0b56 0x126a05fc7d10b56 0x27ac007413b871a 0x43c6178b4715b2) (w 0x1b4c22b84a71a5e 0x21c04780bf0062 0x43e2938dea811f 0x2f4c2938d4918a9)) (q (w 0x199c22b84a71a5e 0x1edc36980310f72 0x23e1558087011e 0xf5a092c0550249) (w 0x23a0b3c40707d6 0x12b409d41918606 0xd2c34e413b8a4e 0x2dec6a481fe847f))))) (q (q (q (q (w 0x149c256842b071a 0xb460bc86e6858f 0x2ef21bac2ab0fa9 0xdd43698bc30b46) (w 0x23e04782ab08ca 0xdd62568527174d 0x2ed42e5823f1a01 0xf5c28289fd1dd6)) (q (w 0xaac01886d3058e 0xc60c8808f095a 0x166a047c65f13dd 0x5a43698d0d13fe) (w 0x4445b54191895e 0xe6424d849d0c92 0x6443318d0d0a4e 0x20ca0c8c4af0062))) (q (q (w 0xf5c3e7843b0b62 0x148c67a8d4f1036 0x1b4c0b484af0a9e 0xee616b89d0847f) (w 0x33d41dc8a1507ad 0x12bc2a785230da6 0xee611f86d302d2 0xc41dc8ddd0fed)) (q (w 0x11940c8c1910f5e 0x64628181908773 0x8fc08e8c59088d 0x153c67a8523087a) (w 0x1b4c1dc81911a9e 0x305a0c8c4af02d2 0xacc0c8423f8a4e 0xace50c83d68323)))) (q (q (q (w 0x2ca1dcc631113d 0x18c40c943eb8a46 0x64615b81908327 0xdd425783eb1bdd) (w 0x64636981690322 0xdd421ec3eb07ad 0x197c035449593fa 0x149c69683c680d7)) (q (w 0x2b640078cb907ae 0x131636984ad07d6 0x10c1e083491815 0x12b436989fd086a) (w 0x18ec53f4349872a 0xee447f869689af 0x174464e43b989ae 0x1b4c28283b9185e))) (q (q (w 0xd241ca8435095a 0x128a1a4c4c5001e 0x10f21dcc375151e 0x46221ec4ad0da6) (w 0xbdc56044c58012 0x134429a44d785de 0x1ab2277c49d0942 0x3292298c5190bbe)) (q (w 0x225a2b5c5f30732 0x2ccc35e456f85ea 0x12222bcc6c915f2 0x49a2c8c8c91d9e) (w 0x37522cdc12b0026 0x7622cec65f0a52 0x168e0c485770046 0x16c657c80511c41))))))) (q (q (q (q (q (q (w 0xf5c654850108f1 0xbcc78645d38cae 0x18e43268c1a8baf 0x19c62db868c8c73) (w 0x4ac1328037128d 0x2b9414982970b36 0x193424d4675951a 0xc3fc46918c82)) (q (w 0x2c408d46b58ff6 0x189c12485748237 0xba4140827d02e6 0xc014882c8493) (w 0x1cee29788688e53 0x319c2588c2703fd 0xd723aac3930cc6 0x12bc2a9435d8b8a))) (q (q (w 0x147e3a5851e8eeb 0x220a047c529011d 0x56c5d2474b8626 0x19dc3618a0a8ef7) (w 0x3440728a868efb 0x3446e547cd84be 0x1f96228846a8fb3 0x11aa3f3c50113f5)) (q (w 0x14a43ba47ef9332 0xc5c59147758d9a 0x2206274899690d3 0x1baa3f7c0d70fdd) (w 0x11e2065c0cb01b6 0x196c23c4883894e 0x14d629a84a4913f 0x16f4179817b1cb5)))) (q (q (q (w 0xbd406a89c68b7b 0x22d62938c1e914f 0x22ca47dc523183d 0x3c7465248b382d2) (w 0x179c321867d0cfe 0x2ca47ec6c917ee 0x3ac23f40b38d8a 0x434499800e81d7)) (q (w 0x18f4255849f183e 0x1b8a47fc6490c6a 0x13a443049058192 0x108427685449227) (w 0x60e1cc81829267 0x15c249ac369180d 0x24d4606493d8b8e 0x25063138a02926b))) (q (q (w 0x232a4b4c25f18c9 0x103c654497b81aa 0x115c5be84a10992 0x148429f49818cc6) (w 0x198c1cc89e48a43 0x264625183d69317 0x3b624d1c65b16e5 0x7bc1a049c98a02)) (q (w 0x16c4d949d183ea 0x26ce185888680b7 0xa024f2c55b10fd 0x268a4f7c0d505ea) (w 0xb8411a49a388b6 0x15041fe842893f7 0xbbc62249ff8a8a 0xd747628c6a9427))))) (q (q (q (q (w 0x148c6414a158ca2 0x9242b28854942f 0x37448183530502 0xe4c6f84a1985d2) (w 0x3ae1b580ea9443 0x196c22d80e908f9 0xac05a800e945b 0x29261778ba4946b)) (q (w 0x1512526c6c915d5 0x3b6a527c4e90a66 0x4342504a558b9e 0xf441ea850a94bf) (w 0x29a61b78c1c94cf 0x3c2537c22903cd 0x14f419f4a738012 0x80c53746ad8d5a))) (q (q (w 0x29be16286210c3e 0x188430b824b0c01 0x1624028896c94eb 0x2814244496d8b0e) (w 0x10dc5d94a059192 0x199c190899494ff 0x92c5188ade932b 0x127c269864e9503)) (q (w 0x193a05ac0b1016a 0x11fc26689810176 0x195c22b80b508fa 0x60a05ac55b0cc6) (w 0x171c63540bb8cc6 0x26061eb8ca90307 0xe8a05ac00b0169 0x2c1a547cb9918c6)))) (q (q (q (w 0x12ac24d4a9782b6 0x62449c4a9988ae 0x2be42d883a0955f 0x2ade1f883d6956b) (w 0xa5255dc6611699 0x2b263168451046a 0x21da567c6cb17ed 0x2b56205840710fa)) (q (w 0x31aa56fc3130d51 0x28c47854af78b92 0x182c34d4afb8da2 0x1b445404b078d3e) (w 0x2c2600d872e9503 0x2c5632f8c111ddd 0x2c86363865f1c55 0x2c262348b0908d5))) (q (q (w 0x163258ac6c71629 0x198c1c9855b044a 0xd1a2fdc5fb0bfe 0x1ec5d443478a52) (w 0x2cce1e88c969647 0x14bc56ec65f15b9 0x17943554b6b8bda 0x2dce32f8b4c8bcb)) (q (w 0x2e925c1c39f1809 0xe441d84b9382c2 0x198c24f4ba580e6 0x2eae28083d6974f) (w 0x19cc47982ed0635 0x19ac35588c9042e 0x29ca339c7130e4a 0x361426c4a73801a)))))) (q (q (q (q (q (w 0x7b419f4baf88f2 0x58418986751726 0x2bbe5ad8aee976b 0x2c025adc67d16e9) (w 0x1b0c5c04b018d96 0x32fc11489429703 0x194c36186770d76 0x23d647a8d5c9787)) (q (w 0x17fa5e9c2cd0389 0x2b8c58d4bf18452 0x3644824bfb86d6 0x1adc33f8e78920b) (w 0x7e40e24c058c3e 0x117c08c41c5858a 0x197c294849b1436 0x18d43188b3a83f3))) (q (q (w 0x36400a88ca9677 0x2e8415149c39386 0x19940d3887901ea 0x2e8606a879e90f3) (w 0x3046332839713d1 0x1f6a497c461125d 0x1724153885d0b5e 0x19642ad818b0ae6)) (q (w 0x24ee230893a982f 0xa6c4878bf10b11 0x30a60ec6651e26 0x8a415140c3853e) (w 0x309e33281ad13f2 0xf5c1d08a2f1839 0x21fc1518411058a 0x1964134855b0cca)))) (q (q (q (w 0x116c32281e3001a 0x307623080bd08be 0xddc614cc090bb1 0xa142bb857307de) (w 0x156c3328f1305f6 0x19140f1800b0cb2 0xa16230845f08b6 0xa1414d8c1d0b11)) (q (w 0xe82142c55b0cca 0x27cc08a83d7145e 0x21fc2c482a30822 0x25bc1678681001a) (w 0x156c13482850c9e 0x78c0f286590cca 0x15cc1f78c288537 0x3a41438ce30aee))) (q (q (w 0x19ec340829b0186 0x78c142864f05a6 0x1964134855b0cca 0xa16177880a8187) (w 0x19a4344868709ee 0x3a405b8c170c9e 0x16dc101828b054a 0x79c0c58cdb0ae6)) (q (w 0x9a42ad8665035a 0x2fc214dc0c30cb2 0xa1c35985730b92 0x309c151864f03ce) (w 0x196413480b1016e 0x162443f84110186 0x2de332855b0536 0x62c2b982030515))))) (q (q (q (q (w 0x228470a42878cb2 0x2324247884285a7 0x2102230c7bb1a42 0x11862308835049a) (w 0x25246d083bb0a96 0x2de41e984d31a32 0x193c16986d70d06 0x3dc08a80bd0742)) (q (w 0x3c247588c27054a 0x177405b828703ce 0x21fc2c4837d0822 0x2c00680c30536) (w 0x1964134855b0cca 0x79c2318a26816f 0x338c2e483d50516 0x6346c585730742))) (q (q (w 0x15c205ec6590012 0x171473b8b071d72 0xe7461385ff1296 0x6c443f8589009e) (w 0x196413486651822 0x2dc007855b19b6 0x338c6138aec8187 0x30c0c68d8b13c2)) (q (w 0xaa432c82690ab6 0x1f742d988288187 0xa8c18587c311aa 0x9a43328c110362) (w 0x20a214dc0f7054e 0x1f72169c80913e2 0xb4c2d987cb13e2 0x3c6c587c30f6e)))) (q (q (q (w 0x1184153829b05a7 0xa6e06180b70ab6 0x163465781b105a5 0x156c332829b06fa) (w 0xa6e15280c3016e 0xa2c2ec82fb03cd 0x15cc6718371050e 0x6346c580bd0aee)) (q (w 0x161c4fc81b1001e 0x9a42ad86650b12 0x3a4a05ec0b70cb2 0x17d448780c11296) (w 0x336c0618d090cee 0x2f432c82690ab6 0x2c4460883768183 0x17644a48573031a))) (q (q (w 0x25bc327846307a6 0x1964134855b0cca 0x2f42f380c1016e 0x338c608800e8187) (w 0x62c1438577005a 0x2dc32c82690ab6 0x182c306854a85a7 0x132c1e983770ae2)) (q (w 0xb3c327846309a2 0xaa415184bd0536 0x6c443f804f13e6 0x9a42ad86651822) (w 0x2f42ee80b70cb2 0x30c0f380b7001e 0x132c2a5439d85a6 0x183432783d709a2))))))))) (q (q (q (q (q (q (q (q (w 0x176416485e90c16 0xdc4145829b097a 0x362c2bb857319c6 0x30c1ce82a9031a) (w 0x9a42ad866503ce 0x30405e85dd0cb2 0x362c1d040c185a6 0x309c43f804f001e)) (q (w 0x156c06081ad0bee 0x2f605e80b704d2 0xf5a060c6591781 0x193c22c8ca9127a) (w 0xe8402782a3059e 0x79c32c82690b0a 0x2f42ad8b410182 0x3a061c5e90cca))) (q (q (w 0xb3e0d8829b831a 0xb3c1cec9bf001d 0x30c2c682cf8362 0x199405e855b016e) (w 0x3c0c6839c8187 0x156c1678588873b 0xb3e33280bd016e 0x62c14384750aed)) (q (w 0x27cc359890f0c9e 0x21fc0278c270546 0x9a42ad839d0362 0x199405e80b70cb2) (w 0x362c00740bd859e 0xb3c05e80c31822 0xe7205ec0b70ab6 0x27a2061c55b016e)))) (q (q (q (w 0x17620d8c665073e 0x15cc1eb82fb0bd2 0xb458883710516 0xb632c855b001e) (w 0x25f4016829b0aed 0x161c0d682d303ce 0x196413486650b1a 0x2f40d880c3016e)) (q (w 0x1a3c2ec402d8ab6 0x79c32781ad1d62 0xa2c1eb897d08ba 0x15dc2b98ce306e2) (w 0x1994169800f031a 0x30c05b865904d2 0xe641c9855b0362 0x2582016c0bd005a))) (q (q (w 0x141c34f40b788ba 0x30e27b87ee817b 0xa1e3ce80030f3d 0xa6e3e780030fa1) (w 0x205a167c3030f6d 0xb4e13d82e705ea 0x15c21d0cd270f75 0xfda1ddc6571952)) (q (w 0x3743db4027804e 0x1164539847e88c3 0x1e940d3859088c7 0x113424488c90afe) (w 0x1014260893e88eb 0x1aac354820d0c12 0x19ac5cd83e50676 0x284a106c2e9111e))))) (q (q (q (q (w 0xda457b44cb8476 0x10dc1e444d18cae 0x23ca2bfc36309a7 0xcf4346820b07be) (w 0x17de5eb8ac50682 0xe601c80371379 0x33b211fc16b047d 0x34141ae460981aa)) (q (w 0x1d92305c5c518d6 0x223c3448d5907ca 0x19ac34584c10cd6 0x1a0646a886d080a) (w 0xa52341c65717bd 0x1a220d0c2930342 0x1ace176833b03de 0x1d9643682171191))) (q (q (w 0x2ca3eecf0f1e6d 0x78c53b40b38a4a 0x21fe32888a08fdf 0x315a450c5011be9) (w 0x195c3bb493d8daa 0x234e25988d28eef 0x2223bac1690ee9 0x12b408740898cfa)) (q (w 0x23ee22e88fa821f 0x28824b0c45f14bd 0x14bc56a49bd895a 0x2f632980bc93c3) (w 0x3c2a4f4c6c71599 0x1b4461149f18da2 0x3be33080ee93e7 0x39da4fcc1c514dd)))) (q (q (q (w 0x171450a4a138c76 0xbe064802e942b 0x2b922bcc5b10af1 0x19942c34a218622) (w 0x297e0ad8cbc944f 0x294050821f0131 0x209c2cf88588143 0x21642ca8852843f)) (q (w 0x29de21f8a4c94df 0x2b363fb859f1001 0x216256ac2b71e35 0x37a41264ae58b32) (w 0x113423583e10252 0x2012576ce031206 0x275c00187a906ae 0x1fc21abc1bb15aa))) (q (q (w 0xd5a4ebc7a901ba 0xaac1588ad51c9a 0x232c0e08b4286af 0x40406e825f052a) (w 0xd5e1ab8f1a95ab 0x2efa57bcdbf0491 0x11a43468b0787c6 0x2de617780e109ee)) (q (w 0x396473285b718e1 0x119e174835308ce 0x21725e0cbf51be5 0xabc4024ae595ca) (w 0x205c17380e3148a 0x2fc615a87ae97bf 0x1fc260bcf1b1ab6 0xd5c60b8bdf056a)))))) (q (q (q (q (q (w 0x1f0a1abcf1b0006 0x305e6698bdf8006 0xd5e60b83570f21 0x205c40288ef10c1) (w 0xe1c57c84691bfe 0x1134001824d06fa 0x36c74a8bcb0562 0x6ec2da87450eb6)) (q (w 0x15f41d4855f0c06 0x39d41a98357005a 0xe1e73a83531206 0x179c526865d12d9) (w 0x367a477c2b50f56 0x240c062828b05ae 0xe1c15a88ef0f52 0x2f141a9819b0b6e))) (q (q (w 0x39d401680c11b16 0x10fc0018659030e 0x240a0cdc55b06ae 0x37fc3e143879c7e) (w 0xd4c23484890a3a 0xc7348e4106fa 0x2faa477c357089a 0x1ea43cb87950cd6)) (q (w 0x25b6226800311de 0x12fc387c51d0e1d 0x19ac1eb84751b8a 0xabc65787a9071e) (w 0x1d0c3a2800312da 0x180c0dd85b50eae 0xea40cd857d0abe 0x23f25e5c3571d92)))) (q (q (q (w 0x2fae3d58bc19782 0x201a60ec52511f9 0xf5c60e87f3070e 0x3904157838f06a6) (w 0x3b245e58beb1cd2 0x6ec2da875b0ab6 0x15f42af83570c06 0x20621c3c3a90336)) (q (w 0x1fcc430880712d2 0xc49e82af11de 0x371438748ef86ae 0x1eac335896d08ea) (w 0x11d249ec0030f52 0x1eac49e896d0a36 0x11d600188ef0f52 0x23be52681cb1c41))) (q (q (w 0x10fc1c3817308ea 0x16d43ab87430e8a 0xea41ab86030376 0xe1e0cd857d0abe) (w 0x11d63f98ad5100d 0x24f606e855f15d9 0x36ec6e2851b0e1d 0xc3f887df0cd6)) (q (w 0x24f4053800e8e1f 0x6a40d384750e1e 0x180c0dd85b50eae 0x66c2be83a90abe) (w 0x10fc4778189070e 0x14742c847f186ae 0x263c40286e71bfe 0x1134001870f01ba))))) (q (q (q (q (w 0xa8c313898c927b 0x93407b80ff1dc2 0x29c3d780dd089a 0xdf400785dd04de) (w 0x19946b38c1103ce 0x156c49e8b41195e 0x6ec2da87450eae 0x15f41d4855f0c06)) (q (w 0x2864155881881ff 0x1fcc43084750e8b 0x62447787f101fe 0x10fc0018173030a) (w 0xe1c0cd857d06ae 0x1fcc3a2886081ff 0x11d23a2c00314da 0x156c2be87451782))) (q (q (w 0x3fc76483870336 0x356c40240ff86ae 0x3fc0cd870f0006 0x6ec2da8757070e) (w 0xea42af83570c06 0x1c3c06e8b430afa 0x16d43ab819b01fe 0x157c1ab86030376)) (q (w 0x66e1c3857d0752 0xc2c07b841f0c5d 0x113433588d5049a 0xdf42ee8bdf070f) (w 0x32bc0d386651ace 0x1d5c3a180ff0336 0x180c1d481bb0b6a 0x3fe2be855f06ae)))) (q (q (q (w 0x19ac1c38dc51bf5 0x1134244851d1a62 0x3b220cdc0030f86 0x2f62013c5c7004e) (w 0x2c2220fc6d502d2 0x146c28e847589ee 0x1d0e2268e308e1f 0x36643a2c5b718d5)) (q (w 0x15f4502803d0c62 0x1d5e2268ddb0ab6 0x1d5c23ac51b08e9 0x157c1d4874306a6) (w 0x11346ed866b1b8a 0x11d622684748e87 0x1d0e00187430f85 0x2d220c1c3650305))) (q (q (w 0x138c59c8d991716 0x1f121e6c44d079a 0x1d0c2ad83d717ea 0x162410d83148eaf) (w 0x28cc3f947f18c36 0x19643f885e710c2 0x1d5c2e381830c62 0xd5c21f844d0006)) (q (w 0x1d5e3a180ff0ab6 0x36523f9cf5908d5 0x9c26d87f30bce 0x2fcc1eb83650b8e) (w 0x11343ab802d0cca 0x3fc2ad8357087e 0x19f46c040278e86 0x1d5e3e280ff8d92))))))) (q (q (q (q (q (q (w 0x9e3a18357004e 0x39041a98e3508d1 0x1d0e1ab844d0006 0x1fce6e28ddb1611) (w 0x1eb4477c5a10f7d 0x9c3c88743127b 0x371428e847492db 0x1ec45ef866b1b76)) (q (w 0x157c1d487c512da 0xad451987e08a3b 0x1e6440985a10f96 0x28cc15887948fc3) (w 0x107c3d285a10f26 0x375c5bc496d8a4a 0x33e22689db019e 0x1f842af87330752))) (q (q (w 0x9c28e8cd312da 0x1f5a399c44d06ae 0x1e224c6c3a9019e 0x1e9425c84450996) (w 0x38fc57b44458b42 0x157c2da87ed0eb6 0x11144c68733019e 0x1134669896d0fc2)) (q (w 0x9c2af86030752 0x147429283570d92 0x39044d8854a819f 0x132e21f844d0972) (w 0x11ac26d8ef90aa1 0x1f6c26587a91c8a 0xc06788590b42 0x1b24013843f089a)))) (q (q (q (w 0x1ec428e852506ae 0x53c6c68550819f 0x16843e544cb867e 0x15d41a984cb1026) (w 0x2f54116825103ee 0x1aec185890f0b92 0x1984044867d0a4a 0x11d401e44cb8d92)) (q (w 0x216c3358dc51bb6 0x9c2af83a9089a 0x37143874475897e 0x11341d4855f0cd6) (w 0x14763f488c8897f 0x1f1423a844d097e 0x33c26580030f86 0x9c1ab843f089a))) (q (q (w 0x11d660b8790819f 0x11a41be83531bf1 0x23ac28784db0912 0x113436a8169083e) (w 0x132e27b8bde897f 0x11a41a98e410f59 0x11d41ab844d0996 0xad47ad470f8b42)) (q (w 0xd5c72083531206 0x1cce3878475004e 0x1b246c7866b0fe5 0x113428784cb088a) (w 0x1ccc3eb8475023e 0x157c1e680270e1e 0x2f7c1d483570c06 0x13cc1fc803c888b))))) (q (q (q (q (w 0xd4c1b2846907ae 0x1114244837d1bf2 0x180c1d4844d079a 0x2f7c067855f06ae) (w 0x204a067c70f08ea 0x11d438780cf097e 0x2d22013c357004e 0x138c6cc83cd0ac6)) (q (w 0xd5e3a18790819f 0x9e1ab80271e29 0x9a1abca291499 0xf3600187c319a6) (w 0x190c4b7821b0b11 0x3ba44b544458cba 0x11d636485e701fe 0x6e444c82a10d75))) (q (q (w 0x8c33e852503b2 0x10ec1bb800907ae 0x393c0c28621085e 0x2ef427a82510b92) (w 0xa8636481e108ea 0x179c43c85790fa9 0x12fe14187be88eb 0x1214728890f08ea)) (q (w 0x11941e682a10d92 0x1efc1e6828288eb 0x132c55a8a588997 0x132e1e684850a56) (w 0x1af43ea8f5512dd 0x1b242f388fd17ee 0x171c0e58c248a4b 0x15da0e5c6170c3e)))) (q (q (q (w 0x72c21d8377039a 0x2435b86310c7a 0x119411181b912de 0xb4a0dcc6c90d7a) (w 0x61c11b825f0006 0x1adc76981cb82e6 0x10ec1eb83770cfa 0x2b3427a8bbd085e)) (q (w 0x1af419184750a4a 0xf3415084cb0d92 0xb4a2bcc00908ca 0x5cc0c3823704be) (w 0x18c431e83770aee 0x15e430b8c050b8e 0x13d45de80030012 0xc8c23a8525159a))) (q (q (w 0xa8426586c90d7a 0x252169c465079a 0x106430f822704b2 0x72c5de4095885e) (w 0x72e1e68acd09ea 0x168c5e98d8d18a1 0x72c2bb835306ee 0x19f435b86310c7a)) (q (w 0xe9451f809507ae 0x21f419181b905a6 0x1b2422684850d7a 0x132c29284f5177a) (w 0xf3423a84650542 0xc51987c2812b 0x2ae462841b9889a 0xa2c0628ce30c92)))))) (q (q (q (q (q (w 0x11340dc82370cb2 0x14942f683d709ea 0xb2c16282cd0996 0xa8404a85ef03ce) (w 0x8da113c3cd08ca 0x72c11341b98372 0x132c29284750646 0x72e1e684650542)) (q (w 0x5cc0c38e1f046d 0x2b3427a8bbd044f 0x1194150852508ea 0x2e3a11bc3cd0996) (w 0xddc011860f0012 0x18f411b8ed30ae6 0x1b240e58a3b0c62 0x149427a8bbd08ea))) (q (q (w 0xf3423282a10996 0x6e204ac0950bde 0x12142a584bd056a 0x2ef404a86c90876) (w 0x119415084cb0a4a 0x89c2ba41b9879a 0x2542e381b907da 0x14945de84f5159a)) (q (w 0x119415084750996 0x16b442e4095879a 0xf343da41b9904e 0x16b404a87c08397) (w 0x16b43e040958396 0x89e6fd862e8397 0x196473a81871d75 0x17741c342378ab6)))) (q (q (q (w 0x32bc6b3866506fa 0x357c65a89028543 0x146c15087f7079e 0x11342c88dc51bb6) (w 0x2f7c131862b0c4e 0x1eaa019c1a90066 0xaac15788191432 0xa860018861100e)) (q (w 0x19941be85dd0335 0x157c2be8caf1ace 0xb2e28d87128337 0x18bc2ac837f0b22) (w 0x1fdc402866b1b8a 0xc15080330336 0x6a42af857d089a 0x16446ed82ca8067))) (q (q (w 0x19ac6e2862f0ab2 0x157c5ef857d089a 0x254019825f0352 0x1ebc04a87c5079a) (w 0x241e68465046e 0x1eb41e685f08067 0xb43f140338066 0xb43e3419b8fee)) (q (w 0x66e0cd85b30f92 0xa863b68de70bc9 0xce1e6803314b1 0x170a165c3cd14b1) (w 0xaf43b1895d1982 0x19ac07280d1196a 0x89c0568d5e857b 0x11ac1d584e3049a))))) (q (q (q (q (w 0x16a46e2844d1206 0x121410e87b0815b 0xb2c2ad8033079a 0x113473685b30f5a) (w 0x2b2113c3cd0f6a 0x2b62268ddb0cd6 0x1eba04ac0950f89 0xad4166c0ad057a)) (q (w 0x376c2af857d0c06 0xb4e3358dc5089a 0x1e543768011046d 0xc4c150820d1516) (w 0x180c23282d30f32 0x37142268ddb0afa 0x462d987ad0cd6 0x8743cb82b50fbd))) (q (q (w 0x4405682bd0336 0x157c2be8603090a 0x37142268ddb0ab6 0xac416640118cd6) (w 0x376c2af857d0c06 0x443358dc5089a 0xcc165822719a6 0x1eb404a83cd124a)) (q (w 0x461e687b50b66 0x1f0a019cdf70541 0x167c3df80030022 0x2532008c3cd0f6a) (w 0x2561798d9f03e6 0x2b669182570fa9 0x2ec1f8836507ad 0x1304345419b937a)))) (q (q (q (w 0xc417421d8cda 0x7942fe8d5c844f 0x4440641e583c6 0xffc09742379016) (w 0x14fc4fa82170c0e 0x2772150c86d1192 0x14a460f42b18cc6 0x36843f842b58cbe)) (q (w 0x198c2c3818d030e 0x19646358bc50ab6 0xc0148830830f 0x3762165c83d057b) (w 0x45c64642cd8802 0xefc1f68b7085a7 0xe1e4908c8686ff 0xe9622c84fb179d))) (q (q (w 0x23321d5c15f0f19 0x12c45b343cd8b06 0x11d65c8887487ff 0x6bc07a804b0455) (w 0xe601a8038835f 0x36aa25ec6cb15d5 0x2dba260ccf11a32 0x146e1f884cb9972)) (q (w 0x1b943768d570ecd 0x116427d88a48a4b 0x113c2288d5e8ab3 0x28922bcc46f08d6) (w 0x161e257810d08be 0x32b43758ab11b59 0x297a2c8c1531616 0x4b402e82410a62)))))))) (q (q (q (q (q (q (w 0x1ba43758ab10e32 0x243448a8ab31482 0xb6c17580fd01f2 0xc4c0b08b93176a) (w 0xbae5da80fd0b22 0x223a298c391078d 0x137c26385410286 0x145c3b241438a2e)) (q (w 0x16463648d0e898f 0x2af22d1c92916f9 0x270414945e582c2 0x301c01089388bfb) (w 0x10742a146078c92 0xf3c2e18d988a87 0x27446cf460f8ec6 0x1cce32b8bc48e1f))) (q (q (w 0x2f8a07dc39301f5 0xf5a3a1c42709e2 0x179c07f86c9147e 0x79c4b786ee8ecb) (w 0xf5c2ea83ba8ddf 0x161436045d58cfa 0x17dc2a24585894a 0x1d9e27882ef0bef)) (q (w 0x1db65e18b6b0e7d 0x13b429f83df0d0d 0x110c04083b08f2b 0x1f1e3688eaa8763) (w 0x1d9a3e4c3110dd1 0x8141fa476782b6 0xfd621d8bb2840b 0x15e43e5c0fd1d99)))) (q (q (q (w 0x1f561ea8b5a8af3 0x21b2352c1010d49 0x59c1e247d79a42 0xbd452241678ae2) (w 0x179c2ad83148fbf 0x19e475b43158cba 0x337c41e47e189fa 0x1fa62d2883a8fc7)) (q (w 0x2a521abc43f06ad 0xa43e147ed887e 0x21d607c8b948fe3 0x21e647d88b507ad) (w 0x1aea060c55b0181 0x20d243ec65d0cfa 0x246244cc4f109d6 0xa411348a58d9e))) (q (q (w 0x21cc5e48caa844f 0x22d632b898090e7 0x2e0a475cbfb0789 0x376c01e48fd8222) (w 0x14b43ea403d8a2e 0x246606e8ce69207 0x29e2490c2fd08dd 0x2acc10c49299386)) (q (w 0xc6410885e3033a 0xa400188328423 0x3646b9831c8433 0x1e543898d170e4a) (w 0x123c3128453070a 0x6746b2848b08aa 0xe1612f8101052a 0x159c247c3e31711))))) (q (q (q (q (w 0x11a46648e650d1a 0x4144e3862501ca 0x2e224b6c25f09d2 0x265c237801d0ace) (w 0xe4c5cb45679196 0x3b7a4c0c4b118ce 0x97c4438295041e 0x197c2968c82931b)) (q (w 0x23a628088e89363 0xefa076c4b901da 0x3f44a249c18722 0x1144227801707b6) (w 0x269c0938545025a 0x13ac06b86e1119e 0xff42a2444f82aa 0x1b8652789fe88a3))) (q (q (w 0x304c17a84f11389 0x251610c885c919f 0x269e02880450781 0x2dba4e2c5291ca1) (w 0x180430f49db8726 0x14324eec43f058e 0x43e293810f0242 0x18041eb83f30c39)) (q (w 0xd142518a170aaa 0x1b5414e83250686 0x10fc25689db0cce 0xa7617a8d9e8243) (w 0x12b44ed86d513b9 0xfcc5ea4343887e 0xbd444787aa93bb 0x265a4fac7af17ca)))) (q (q (q (w 0x39840934a058b6e 0xc44fa87a9106a 0xf5c50b84fb01ee 0x199c36a84db13ba) (w 0x3d924eec14f095a 0x10fc25689db14fe 0x2866031860893eb 0x2fbc29189f507ad)) (q (w 0xd4415682ab13ba 0xa940188343060e 0x43a090c1210daa 0x43e1e883d5071a) (w 0xc1e3d48d711069 0x3a743d58d71106d 0x3abc2808055060e 0x136c07b849707ae))) (q (q (w 0x154c2aa89950a46 0x4841a68b1f17a2 0xab44ed82ab0012 0x12b408782a50f5e) (w 0xc436a8667087e 0xc1e06a87ae8243 0x2952031c0630f01 0xd0e1eb825584aa)) (q (w 0x43c0908089138a 0x43e36a80310cce 0x27ba090c0110f6d 0xbd4496435182e6) (w 0xc1c00887cf105e 0x356c415430784ee 0x26561a88ec88f9f 0x1f0c15587cf060e)))))) (q (q (q (q (q (w 0x1e7a183c031021e 0x321a013c79d004e 0x1f3e1b384b900f6 0xc1c4edc2a50f5d) (w 0x9e08787cf004e 0x358c29c8b4f074d 0x9c25988a10a02 0x10fc36a83d107a6)) (q (w 0xf5a013c10f0012 0x1b54193808917fa 0x11ec00f8c868113 0xdac25983d709f6) (w 0x1f3e1c78df0860f 0x10442a9834d0c3d 0x2421f86d50666 0x12cc1b583070f9e))) (q (q (w 0x223c17a89da860f 0xc43e287c313bb 0xc1c6b189f589b6 0xc1e044843f0966) (w 0x28a62a984c90aa9 0x20da519c0dd0dcd 0x1ee251fc8430022 0x9c1838a558242)) (q (w 0x31c2013c7c1021e 0xc1e2db810f86a6 0x27d636a89f519ed 0xa943d780d500cd) (w 0x19e062806694bf 0xaac0b5814f14bd 0x27d652a808913ea 0x1ea252fc53b1159)))) (q (q (q (w 0x33dc26d89dd055a 0x1b5401887c514be 0x1f0452a808913ea 0x277650b83d68113) (w 0x4544f58a1715b1 0x26424fac667095a 0x199c256811711f6 0x26444fa800e9323)) (q (w 0x1872044c0270112 0xfb41f78555069a 0x32340d589a70c02 0x23741e8843f0daa) (w 0x12b45a3864d022e 0x2c7c2e781348357 0x4d619089df064a 0x1b5408b88dd0356))) (q (q (w 0x4d208bc3d1087e 0x2edc4ec413587a2 0x4d464689eb17a2 0x10fc22f84ad144a) (w 0x3c13881150daa 0x45e155857d022e 0x29d409ac5b70539 0x10fc018885910b6)) (q (w 0x9544e287af07a2 0x32320d5c2a50daa 0x27ac326800f008a 0x6ac1c988c716a2) (w 0x10fc36a825513be 0x45e08b8ae3095a 0x20c20d5c4b311d1 0x17e21a6c83d0022))))) (q (q (q (q (w 0x1f9c0d58169054a 0xfb652a86d50966 0x234c0da82251351 0x116c1558b4f1bfa) (w 0xa940788a7304e2 0x6ac0b48539064e 0x295425988a10fce 0xf441e9811707da)) (q (w 0x1f0436a80270112 0x7cc14040278f6a 0x7ce1798d9f0113 0x170a112c5951075) (w 0xa961ef84290ec2 0x50c4ae87950541 0x19ac44782f705c6 0x136c678414389e2))) (q (q (w 0x17743548a9a8543 0x19a433c88d10c3a 0x2c7c185828d0d32 0x1b444ef85cd0642) (w 0x37468f86e685c7 0x2bec15687b70f22 0x136c3e087b5064a 0x1ed4171865313b6)) (q (w 0x1b444ef85cd0d3a 0xc9451882ab0f82 0xbde00f800e85c7 0x1ed415589f11ec9) (w 0xa43dc43218f82 0xc9e3948838864b 0x1292085c10b0251 0xe4c2c6829f09aa)))) (q (q (q (w 0x15a431b8bf3017e 0x27c436882ab13e6 0xab413b8d3f0cca 0x172c267850887bf) (w 0x2c6c05c813e87db 0x18243c0413f899e 0xa7c29a44298f3a 0x18d431b8bf30b1a)) (q (w 0xe4c09f83ed0d32 0x2fc26786650da2 0xaac4f8848307be 0x4fe13b82ad1a7e) (w 0x1734310844302dd 0x4fc58f87c703ce 0xd0a09fc6d1055a 0x190c33c8a1317e6))) (q (w 0x9c1908665027e 0x1ed436882e313b6 0x110c04b413f8f82 0x8ac30f82a30092) (w 0x17ac0d689530c96 0x3d94024c6651682 0xb8c15587b50496 0x4bc7c10da2))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(3,16108011748),(8,15100207189),(19,1013416031312281672),(20,16980287575),(22,127008962437301),(23,29139474259987),(24,139103321989303),(25,123315119578146137243762764),(28,47832446869511),(30,2576175535504770962805170025103432),(31,33852062992223840661471248),(36,633898146418047572200928968879),(41,8191322753158112985223),(44,391835709717291015),(45,328793011515498503),(47,9335083942723179585689),(49,7822068051781431271433),(51,756686660678451225),(53,9408852905719624179910),(55,391843407506776071),(60,126457260539968),(67,2072663),(68,490925348289355796),(71,1148557009174143191),(73,131406270963909),(74,572025875844210733),(75,76472970675218251997118536),(80,62871743399174749788635270),(86,125357748920497),(89,1148557008301678808),(90,69823915677937673894011027),(91,76473634987712128990503090),(93,1085494519158989007),(94,9335178530960543686844),(95,125358688239702),(96,1085494519158710445),(97,68725181480985),(101,1824004580007124998),(103,4612190471619271630920),(117,73752444949314405024342149),(118,8301994212603360354457),(119,1148550411634352311),(121,139653010940118),(122,130857387475110),(125,77077544364579097322766486),(127,1148550411634614491),(130,563017030140862524),(131,16108011720),(132,84023517582450822507331602),(133,688320655740154108318809391110),(135,129757740572709),(139,596755108945929915525045346436),(141,963853893275656326),(142,9335137992516583030937),(144,15101231191),(146,617010742813704212),(151,33854018585804027250196524),(154,130300651741237),(155,139103322185941),(157,9076811512392852299977),(159,628950011636353794742879649864),(160,3689740663647176556569),(161,572025878663118935),(171,126459139260440),(172,684626314707345432),(174,105562780213273),(179,4949474988141352849144150815703176),(193,9003096602489420095689),(195,4888650045273899197649841059971253),(200,1139534415212847257),(201,1103503968993730758),(205,8892371100951109099721),(208,88859811125191751070040070),(213,1013427027905683604),(215,8781690615065086386311),(216,1040455773166428295),(220,138554572865660),(222,2398355985748178935849),(226,12819341489),(229,1966153),(239,4648867771589467684908),(242,631424986754742959876469121207),(249,572025875709927444),(252,631417430082859085715907739782),(255,7969930299079226704006),(258,15905955972),(262,4686036000755103023157),(264,572013781216280623),(268,139104327958615),(270,68725852823612),(271,138553901777020),(272,414377898989232148),(274,125358687707222),(275,139103522553943),(281,76775681912113108325081253),(282,17531453724441157293981700),(283,1013427578131185728),(287,77379554463065167384551569),(289,391830761445163027),(290,102266461036689),(292,8449491560009778503700),(294,47834460635158),(295,1819489987813892140),(298,9445818445962919026861),(301,9076622334260735811609),(314,340323245631276408314010312469946798882996),(321,1638503),(322,954868682508107837),(323,1139528367697231896),(327,38388006895679902000422967),(333,1139528367697362984),(334,69827377856565),(336,8449568167941815566429),(338,277331515718223329419927584784),(344,1040457422434017446),(345,68010047315149916877668502),(346,9408852906269715611783),(350,139103656788055),(355,1013428127551529143),(357,139103657705574),(358,69827377619015),(359,16980295892),(360,3726656680787848798228),(361,7932955736241568268423),(369,9334921801040757915720),(373,572010483352526873),(376,623994622598536329341751165000),(379,81923415285894),(382,13429734148748914237484),(384,982941922646356913473246666773),(385,16980295765),(386,138551351550132),(387,125901396811813),(388,9002984003701568995476),(394,77077913371533558110601384),(399,4648863265240792809516),(401,140200686117036),(402,16980295893),(403,139103255052384),(404,9298271534214339461316),(406,633902378470293668717298966711),(408,139650863194294),(409,1035950524204638342),(419,77078356133924276428005582),(420,76472860093842898354847876),(422,1035951623716372582),(424,90718098333721),(427,9408924972110761763009),(430,1139543212379906212),(442,9445746393866841956512),(444,139654084493438),(447,68916926151808524284928198),(448,454892702778163205),(450,20937876489857849469331680205572841497),(451,5192893613643810465444968078246024),(452,463922444504342535),(461,8191327264457945718919),(462,8449626716384896630918),(464,15033565217),(466,1031448024424554697),(469,9297807599672186118169),(470,633901773564598946090261651632),(471,125357748912192),(472,72846230199944401588134033),(475,2213847997219260760069),(476,77379554458557169306640404),(477,8707894651365021622478),(478,46733808115765),(486,38387195225429858958237718),(487,224306412503116),(494,626468994877572400713565511733),(501,9445872500154771898583),(504,1040455223679312073),(506,9445818459158669271216),(511,8523395679382079217814),(527,8892344075503443386521),(529,62128917159968),(530,1139528366354497600),(532,7822104113566684979208),(537,74356280566225577106915463),(542,76472860093845647872565441),(546,9408970011955728621740),(551,53332018651161),(552,436901396831920160),(554,51682885181459),(560,116551789518869),(561,604180935829842289425464361095),(563,69215615241799853479993365),(570,2089303610390326816050881071562756),(573,990910679573102740),(576,125357748584472),(579,515043812096705396166329892889),(583,33853944789817235360546820),(586,77380587521266242058526880),(590,999917878962077846),(593,1013428127551529110),(605,15436677221),(606,9408924972109620846768),(607,1884360),(608,38053614036881952986953939160868888710),(609,131956831617048),(610,819738705199775877),(611,572025878663061551),(613,8302016736648811298949),(616,8892371100950303678637),(617,8892303533760948240520),(619,567522276753776686),(622,463922444504588310),(624,1966310),(631,628947897159993720095716720790),(634,15436906696),(653,69823768090473734640025733),(654,4686036001306805198930),(655,3542202753600629358668),(656,866596112242166784197556568142),(658,279803768539697356875224891396),(664,7969930302377962832007),(665,68725181653069),(667,15436906537),(673,436900846203641888),(684,1013430326977274009),(688,3726688205987186515988),(691,20771459291821579207615637477575196692),(693,1148544913740849359),(695,68723168157721),(698,129757741613220),(700,27808430148949908442521620),(701,172880058922299996417120099891054009958404),(703,8892303538159263228040),(704,6678514081137148731528),(706,42374213577181429352227435052864430230),(707,1148541614467260563),(709,9076770979995400183955),(711,454893802491289620),(712,77077913344508114606137545),(717,17593863946245),(718,1148557008301646014),(721,8523395679932774555780),(728,1148550411634647175),(734,563012082606710829),(736,563017030409134125),(745,69219305189674169868632270),(746,77078282297406185860087981),(747,562979093835259945),(749,9408974517204422500559),(754,4612122914325856264217),(760,1638441),(763,309514329667076999896604573728),(764,810731505945059460),(765,76775645059170552631640265),(766,391851654649405462),(771,567040921078029975302104744073),(772,29138735996936),(773,626471413245770012429454573768),(775,1010196855121254340687550840876),(785,131956697727040),(796,972894631259168916),(824,130300517253180),(825,314474552378742799696000426038),(826,19647332212725034982252566),(832,38388006963242141405921340),(833,75566940564456010818404530),(840,999917878962077875),(846,1153060608667254972),(848,382838957366747161),(850,4685972942113311342617),(854,38387453493360987906490416),(857,563017027993190445),(858,1139528367697477686),(862,1153061708313116862),(863,100067639189659),(877,51130982113313),(879,213856219611140),(880,6815199145690284639452817552310288),(881,216055242866692),(882,218254266122244),(883,414377898519330836),(884,213858904293420),(885,222652312633348),(886,224851335888900),(887,631423173033954123608812273836),(888,126457260212248),(889,633901773675297423283573186764),(890,3186967),(892,53332622876737),(893,33551455035462749084246022),(895,3219749),(896,3252517),(898,3350821),(899,3186983),(900,30829748429675369062522886),(901,30829305680793252013326340),(902,216057927548972),(903,4686035980413802225696),(904,217707194990636),(905,222657145061452),(906,222105241501740),(907,224854020571180),(910,3187007),(915,3350847),(918,3219781),(919,30226466255621554296102916),(920,3318085),(921,1062976521022120100),(923,117112150016204),(924,3285319),(925,140202699579596),(927,139103053717710),(928,217709342736460),(929,563012082338439193),(930,1099005318040944749),(931,33853243727977340482420752),(932,3318097),(933,572017630178107414),(934,3318111),(935,140202833862860),(936,8892371098750474723463),(937,959377234770149510),(938,69823399128566814393819289),(939,1085494518890586238),(940,15302459433),(946,9408924972111030395086),(947,563003285775695937),(948,18135842856281024290144260),(949,626468994877572400713564594212),(950,77078356160951921304854741),(951,18135842856281025699545094),(952,8892362091552025682056),(953,72846230253995843654844549),(954,9408852905719489896601),(955,8449599694789079015577),(957,572010483352567863),(958,1148557009375502524),(965,35737819324452),(967,436896996301938708),(970,563017030140936269),(996,14351859657960319279148),(997,328793011045695495),(998,212951378718396210410770571270),(999,72846304040972138896236740),(1002,77380661402831324217852123),(1003,9371909829592087273534),(1004,1787975784867209222),(1006,16108011688),(1007,68723168157716),(1008,1139543212245655771),(1009,77078356138419077612617814),(1010,50583239294995),(1011,77379554463064067738771616),(1012,125358687789142),(1013,8375677594009993519254),(1014,42540184495352216104079567238062416041),(1015,7121222419309793493125),(1016,14295203927),(1017,21104030036373592066880364656596762696),(1064,2398351474449956642822),(1073,131954818596918),(1074,463924093772251215),(1075,131956831862838),(1076,69826370822199),(1077,382835107532316694),(1078,69827377741886),(1079,51682885672982),(1080,563009333223923780),(1081,314470925601283958557255327788),(1082,2089231806845254059076751081005060),(1083,9408812373322977894598),(1084,74357239914028594649202823),(1085,391843406298685460),(1086,9445881510652762874046),(1087,1139536614974398665),(1088,563009333559468052),(1089,73752777022235678772707524),(1090,51682885394454),(1091,34088551882774),(1092,9445881522748330311893),(1093,74357719596934553090506952),(1094,9408839395470833500310),(1095,69827377725500),(1096,73751411787513494880026761),(1097,73752444949314405024301189),(1098,7969952822025367494789),(1099,32989040255001),(1100,138552692973661),(1101,1099004218328096973),(1102,8744711522236567945300),(1103,8117540287063797563573),(1105,12885696545),(1106,76473450434700799750308045),(1107,68725651185689),(1108,8449568166842303979656),(1109,67626274054214),(1110,106113677393944),(1111,9408979020803512697013),(1112,972891882211803271),(1113,77077323035185857238147225),(1114,8892371100950639321294),(1115,8449568166842304110745),(1116,977365238222078024),(1117,76473450452711899523522708),(1118,571992889958408224),(1119,9335151512112632447172),(1120,1638513),(1121,35187996295192),(1122,559606929959856526646206447656),(1123,8523368657784919367830),(1124,69827377872990),(1125,30240126828564),(1126,572017632124526614),(1127,68725986730009),(1128,132505782591689),(1130,69827377872958),(1131,9445881522748867313852),(1132,8449622213886123122823),(1133,4686035998007800373303),(1135,9335137994716412027049),(1136,126459139850336),(1137,3172948079714691497988),(1138,12953264168),(1139,76775866424604137023193254),(1141,571993588077164205908774281352),(1142,105015239254048),(1143,1884201),(1144,9445872508951536042172),(1145,3320765255823988736044),(1146,77078245457959033134047404),(1147,968384434159108228),(1148,554643080323162441116197126169),(1149,9076811514592278274183),(1150,8523368657784918974599),(1151,8449631224934608576665),(1152,990910129817165977),(1153,77380661402831324217827543),(1154,1769943792292634630),(1155,84116263829544),(1156,972890232944377992),(1157,131956697399320),(1158,571992890495336480),(1159,140200551833772),(1160,9297843613625530097688),(1161,9372080965826292457557),(1162,69825498669118),(1163,9335052421375286984858),(1164,4612122915425703338009),(1165,46733808001044),(1166,1144045712428294318),(1167,73752518749803148616515732),(1168,901254202544546668358113001492),(1169,9408979022453518598337),(1170,1966280),(1171,968358042658717828),(1172,14646962521644095184919),(1173,69827377766453),(1174,454896551270359060),(1175,74357940935342691024519315),(1176,534850852725280490510132387860),(1177,563003284903239712),(1178,567041827846181653771925487748),(1179,571992890495352870),(1180,1031448573777617060),(1181,74357940935341589365407891),(1182,1884328),(1183,33854018585810625662386222),(1184,563012082606768179),(1185,9445881522749001547998),(1186,131949717749847),(1187,2140029502323630850052),(1188,76171329727819428086251716),(1189,139100905971886),(1190,32989040255012),(1191,16107765801),(1192,572010484829143110),(1194,1139536614974398628),(1195,34088551882790),(1196,125905424130100),(1197,65803398109453214013232656589188038662),(1198,69827377856604),(1199,571992890495377446),(1200,9076770979995400216723),(1201,77078356138427325427032245),(1202,117108257234996),(1203,8855464076159572877366),(1204,562985691240636452),(1205,1153054011731607725),(1206,309518863323345474196097916981),(1207,140204578291884),(1208,562985691106377760),(1209,4685909891719534927897),(1210,454914145604223049),(1211,1884273),(1212,67626139820052),(1213,30240126828569),(1214,74357940935341591244529842),(1215,563000535318700052),(1216,69823399119555766512722052),(1217,83015275585556),(1218,8412616117598292582454),(1219,563017029335531597),(1220,81919790981188),(1221,8523409190731657134287),(1222,255033179546553311831286497284),(1223,382836208453320729),(1225,4612100396326712680473),(1226,72846230163915599669272601),(1227,563009333223923732),(1228,68725651431484),(1229,563000536661000252),(1230,9003042556543501705380),(1231,382835108740366361),(1232,968391031027835033),(1233,972894630655205523),(1234,69825297104947),(1237,572010484829167686),(1238,8523220012053610373207),(1239,122602056810528),(1240,1148538315999994006),(1241,105007051874326),(1242,9224227824150620070042),(1243,9445881522749001547966),(1244,14942191480071398768646),(1245,30240126844950),(1246,8892371098751414640836),(1247,1031448573777313925),(1248,7969930302377963323527),(1249,247727118711201797),(1250,77380661380305078736838828),(1251,563000534983155732),(1252,77380144799408472895103136),(1253,8523260544995784310824),(1254,53332153114644),(1255,8449626720235536687237),(1256,59927746158624),(1257,999917329071923353),(1258,125352715100269),(1259,9297969744653746610197),(1260,1153054011731583152),(1261,12953509940),(1262,74357239914028594380767382),(1264,9445881502405955821775),(1265,77077544414117043620905126),(1266,1040457421293019302),(1267,9076811514592278274246),(1268,9408979022454189777089),(1269,972895730301067411),(1270,9408965501208202059959),(1271,68723033800729),(1272,9335137994714801250492),(1273,9335151512112028197038),(1274,8302003219252859297939),(1275,16980279383),(1276,1153054009718202557),(1277,2535452245765937192140834678652932),(1278,77380587521266241387438240),(1279,831929559901807477600748306448),(1280,69827377668149),(1281,563017031214735420),(1282,1067421837338255380),(1283,4381515518200931632743579271610500),(1284,15436677161),(1285,9445872513900143747260),(1286,1108012517093875847),(1287,7969952822025031950489),(1288,9445881522747256512685),(1290,626470506182461403437137985705),(1291,9076811514592278274198),(1292,29139809804305),(1293,9408852906269715513494),(1294,1040457422433992870),(1295,16107995177),(1296,292764215503224854),(1297,8523368653936024158343),(1299,1071983720075411639),(1300,9445746396066469249184),(1301,8892344072204908544136),(1302,990910679572979859),(1303,9003096601389707141321),(1304,139101174472878),(1305,414377898519330841),(1306,98417364869254),(1307,9445872508950931792053),(1308,1135007166018068534),(1309,77380661402831873436532908),(1310,1135033556780195901),(1311,1144038014773264510),(1312,222105711386670),(1313,633901773896676373164203933900),(1314,32989040254996),(1315,117108257235078),(1316,572025876515315744),(1317,77380661434346623454322867),(1318,9408924972110761820336),(1319,563003285440143392),(1320,139654084722814),(1321,131956697645110),(1322,15101247700),(1323,1638501),(1324,1867976),(1325,15302459505),(1326,125357748830262),(1328,77380144799411771899838671),(1329,117112149426308),(1330,348491185633614272747359012979740235178194),(1331,138553499295951),(1332,8449622214436684669076),(1333,1026935627428962436),(1335,138553902006396),(1336,508960089911697440),(1337,98966248267911),(1338,633902075796053849198806286529),(1339,9408924972110761762992),(1340,1787959290313760772),(1341,34155475169369098644021280),(1342,32989308690452),(1344,1139543212245393585),(1345,3173083187703512612868),(1346,508942496047636512),(1347,212944427136656475319624056836),(1348,490942942623146004),(1350,34088551653395),(1351,5172623584951930333818784113606856),(1352,53332421550148),(1353,69825498669088),(1355,103910358917182),(1356,9076798001594171441305),(1358,1080994217999442092),(1359,391851654649405465),(1360,105559626096665),(1361,8522967767039405907993),(1362,35737148137504),(1363,117110136283270),(1364,539807146797449369332682391687),(1365,77380661434362020106969276),(1366,9408812373322977894601),(1367,8449626716386238996613),(1368,222652782518278),(1369,69822679752751),(1370,77077913371533560258347208),(1371,8523409190181297291465),(1373,9408924967160811806892),(1375,572025879736918076),(1376,4648867771589669011500),(1377,9335043411426850447508),(1378,68725651284027),(1379,8389361723),(1380,210474894029341685010047090692),(1381,69827176046639),(1382,126457260458038),(1383,9408965510005369061569),(1384,9408979022453853921468),(1385,1148557009375518913),(1387,1040453574143418569),(1388,981902929958609095),(1389,9076798001594171465878),(1390,9408979020804720935127),(1391,572024230267854903),(1392,9408979020803647135934),(1393,118209782145156),(1394,138554573111420),(1395,68725651152941),(1396,382828510462550021),(1399,14610393316862055751712),(1400,9482446177196128600118),(1401,27203708975691972105781252),(1402,69825297080375),(1404,1148550411634647238),(1406,9335025395928359600324),(1407,1157494381789184064),(1408,9408924972110560370878),(1409,1071983720276877513),(1410,9408924972110828986569),(1411,32946918257610494450909188),(1412,247615816471723975772100722760),(1413,22542136057861),(1414,572024229395554336),(1415,572025876515348512),(1416,108312969494662),(1417,314467601055266492132563820548),(1418,9408979014206107541697),(1419,247720521641435143),(1420,631425591586592153365460287678),(1421,1040449725718405270),(1422,292763115857379348),(1424,77078356178959722744570049),(1425,110511187443849),(1426,1135030266232520901),(1427,623995532539951399431013286036),(1428,9408979023553701355727),(1429,9408979020803646873781),(1430,130306960736462),(1431,9335137998563561709737),(1432,33853944789827131569438764),(1433,139653010940109),(1434,1867817),(1435,563003286044188704),(1437,1148552611329007782),(1438,35737684967444),(1439,571992890025566240),(1441,30830818381368988665061396),(1442,9408947493957323702462),(1443,7969961829224622252167),(1445,9335151509363249086651),(1446,9408947495606255362220),(1447,1148550411634450625),(1448,8523368657784785150088),(1449,9445872508951535780027),(1450,139653413634174),(1451,68725987065888),(1452,1824027674583752780),(1454,8523287566048020906046),(1455,563003284902903825),(1456,8523395679381877997718),(1457,9297978721614351212598),(1458,968391031363379333),(1460,68916741666347340694356100),(1461,1148557009375387855),(1462,8892303531561723240583),(1465,9408924967162288283820),(1466,633902378359595187678180262094),(1467,65289669010057028514799751),(1469,8191327264457543311495),(1470,8523395679932774531204),(1471,77380661420849022000152751),(1472,1148557009375371469),(1474,8522967772538641768473),(1475,1067478469435760772),(1478,8522967772538641825847),(1480,463906499438460975),(1482,2089231806845254059076751080964100),(1484,1148538315999994054),(1485,563017030878896181),(1486,1076486768202145926),(1487,123709890928846),(1488,963853888912793621),(1489,33853944789819433645621292),(1490,69218862422775455957721223),(1491,8523395679932775022742),(1492,905307647540011140),(1493,1013431426824708302),(1494,76473782561672966145056988),(1495,41543324325933788479261859339272626310),(1496,9445872513900143747292),(1500,22541666254865),(1501,508960090515644448),(1503,30225949719762040749342724),(1506,1099008066954502308),(1507,9076770979996407218326),(1510,1031445275377049801),(1514,9445818463006959935664),(1515,563000535318634528),(1517,77380144799411771564171424),(1518,391858252256043033),(1519,8322211925),(1520,9003002018649834406021),(1523,53329870921750),(1524,436884899660742676),(1526,1764713253186938012756388855562244),(1527,77380144799411771899830473),(1528,11342651444),(1529,9076883578784056991945),(1530,1148544913740783817),(1531,9445881521099398504670),(1532,1085491219885859020),(1534,9445881516150522241214),(1535,35737685082132),(1536,53332018733109),(1537,46733606707253),(1539,8449559153044570308740),(1540,74357830277398995616235721),(1541,1153060606586691772),(1542,8449581680390569533588),(1543,626470505961037424157638836400),(1544,1040455772226904199),(1545,68723033915417),(1546,1040457422299799716),(1548,4685909894469454929945),(1549,9002984002601856114836),(1551,9076798002144061571207),(1552,4612068860133533720601),(1558,35737819324436),(1559,1139528917520589001),(1561,7969961826475842797703),(1562,8523368650087397916807),(1563,1130525566757953671),(1565,35738289143833),(1566,8449581680389965119635),(1567,1787976884513071108),(1569,2068966728402263082455494190874630),(1571,77380144857966262831538351),(1572,8892362091551219982469),(1573,1099005318040944804),(1574,1139534415481462938),(1575,571992890830938160),(1581,65289669010057028514816133),(1582,1071983719337238694),(1583,571992890495352854),(1584,571992890495377430),(1586,562985691106394148),(1587,1040449724912705683),(1589,1099008066954502340),(1591,8892362086054467592393),(1594,8523368653936427344008),(1595,53330676531260),(1596,534855084371945943980223701127),(1597,9445881516149381390512),(1598,4990042282019735149658621567631494),(1600,563003285440184388),(1601,9076798003793396162710),(1602,15301664809),(1603,8892344072204908527752),(1604,1031441426146336915),(1606,7932955736241568268438),(1607,1148557009375502556),(1609,1035911484024823841),(1612,9335178535360133562461),(1613,562985691710398496),(1614,71637267500358471861739718),(1615,423386197419933718),(1617,72241804197143180798927044),(1620,1031444175731146949),(1621,38386715538020300621275180),(1622,1819489987276906528),(1624,79171347292193),(1625,83569393803297),(1627,563003285440069692),(1628,123709689569481),(1629,16108011593),(1632,563017029805056045),(1633,1108017464158240809),(1634,9408852905718818726041),(1636,563000534513369133),(1637,391858251249369095),(1638,436884902144081945),(1639,68725987065921),(1640,35735805804564),(1643,9408924972111030313161),(1644,9335065929424987136153),(1646,1031442526463664276),(1647,1148557009375518910),(1648,1842001386330562566),(1649,73752924623208216073109653),(1650,572025879535558743),(1652,77379554481078466382405785),(1653,9076798001593970114583),(1656,8449599694789079015572),(1657,9408979023553701093565),(1658,9445746396616225054880),(1661,114905475432480),(1662,436884902009765913),(1663,954875284611965093),(1664,1139543211977056432),(1665,51683154124822),(1667,391843405828882440),(1669,633902378470275654319527960798),(1670,139103322218702),(1671,77380144799411771899814089),(1672,9408924968811555397777),(1674,12953395254),(1675,31133160660864922755940356),(1676,66498779337646440900370566),(1677,47832447107091),(1678,423386197419933721),(1680,139652338819167),(1681,16107995336),(1682,1080917243191697440),(1683,9664471073),(1684,1139534415213011140),(1685,247606143699950350403966746630),(1686,999917878961578119),(1687,1139534415213011077),(1689,30830486416546749686530052),(1691,1022438075987951764),(1692,126459139506230),(1693,64685390401004481809137736),(1694,1085498366040055973),(1695,1139537711398584407),(1697,53331481927712),(1698,51682885427219),(1699,572013781216305199),(1700,999917878961954963),(1704,571987392802971689),(1706,9076838540038265684103),(1709,8389304373),(1710,9408965508355497320620),(1712,990909029500002437),(1713,66498890031625530464845957),(1714,391847256133115929),(1716,563003285440184340),(1717,572025878663061566),(1719,1108016365720846471),(1720,382835107062530056),(1723,139101174472756),(1724,391843405828792327),(1726,73753182891143742128226472),(1729,959350843269759108),(1732,105565935550637),(1733,1031448572972146821),(1737,572010484829044787),(1739,436884902143983641),(1740,68726725238869),(1741,9445872508951536099516),(1742,4612122914324849532953),(1743,69827377856572),(1745,382843355748802585),(1746,454910297112125460),(1747,17114986961677228093904426061900455940),(1748,17531453733450004876681220),(1751,549493033964593171),(1752,68723436593188),(1753,572024229798355023),(1755,68010268698601747599925408),(1758,68726724976693),(1760,4612122903329531928601),(1761,1819524072808636460),(1762,563017029469773901),(1764,91813382119477),(1766,391835709247488007),(1767,1153054011597119655),(1776,184661330094096391),(1777,14462814842529937571886),(1778,68726725025851),(1782,1139532216055480524),(1792,1139543212245418148),(1793,100061396803607),(1794,382836208453361669),(1795,12953264180),(1796,68726725247027),(1797,4612172457768839995430),(1799,37782363340203724858834988),(1801,9408979020804116955332),(1803,1157564208629153856),(1805,1139536614974324900),(1806,9445881521099398504638),(1807,46732935602212),(1808,1148550411634647206),(1810,10810242428942808555524),(1815,1148557007965921332),(1817,138546988810332),(1819,9335137994716412084388),(1820,68726724984883),(1821,68726725189692),(1822,391858251249393671),(1823,15089828512194930057237),(1831,1085493417432424617),(1833,12953395252),(1834,77077913330979720920457388),(1836,563009333223759925),(1837,67623992074276),(1838,2028401911310838193864330094723078),(1839,1819489987679658030),(1841,9445818463005819134127),(1842,563000534983155748),(1843,37782953708079374922121269),(1845,1139541013222342862),(1848,8412399899736201928725),(1849,562985691710447648),(1854,14315123785353289572356),(1859,77380661380312225092722871),(1861,238718270792957957),(1862,3136266277794537988117),(1863,508942495712141344),(1868,1157557610485874752),(1869,572024227247915055),(1873,2361467000100808409132),(1875,722987209224346665920328048644),(1876,722987208043732520057752944644),(1878,2028451434957481429006789376000004),(1880,9076883578784056729766),(1886,29319956398883712532529156),(1891,53330676514864),(1892,1085493418036633764),(1893,5192928284428424283132887354212540),(1896,3136216737647807332357),(1897,135805055565988),(1898,4648867771589668995111),(1902,42540184490400455946929042787837460656),(1906,722987208486467894123423760388),(1907,1085491219885859022),(1914,454910297111830548),(1915,9408979020804653899959),(1918,292756517445337105),(1920,19647295310230786880356356),(1921,382843355815747604),(1923,864796144500637868),(1924,1148544913941913775),(1928,88512363937812),(1930,1867944),(1931,1139543212245663908),(1936,139654083887145),(1937,1884388),(1938,131956697989216),(1940,125354526449688),(1941,1867889),(1943,35187862077464),(1945,1966308),(1951,328780366661976081),(1954,9335151509363719110844),(1955,12952453160),(1967,1035911484024725525),(1970,15436906664),(1971,126458870366249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2725234 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e4c3d185970f49 0x27c404b813e82df 0xa0204bc7c10f6a 0xe4c05f413f81aa) (w 0x17ac0d68d3f01ea 0x28c413b811f1eca 0x92c3688048817f 0x124156816e8093)) (q (w 0x33ec30e40499462 0x6b6113883a82df 0xb8c3da80bf0091 0x1264ed87c1012e) (w 0x10a414d8063050d 0x1e0a031c0290006 0x18c3cf87d11432 0x5cc09f879080c7))) (q (q (w 0x454007836d1c02 0xa8c156806305a6 0x188431e864b0886 0x19442e28d7d1b9e) (w 0x276c13b87b50092 0xbfc16b82e30da2 0x1f0404b8a310496 0x36743cb40498556)) (q (w 0x25e49d83d680c7 0x25ba05fcf090ddd 0xdc41eb41158baa 0x89e3138b9a827f) (w 0x9f2125c2ed0e2d 0x10fc1c34227844e 0x17a41cc80f48537 0xab657188c6853f)))) (q (q (q (w 0xb4e13680e90515 0x1a32171c5111a05 0x24c1e342ff89e2 0x1f32049c3c501ea) (w 0x257c13f80f58076 0xc8612f831318c2 0x97c14980f50521 0x3dc0ca8b6081eb)) (q (w 0x27ea1a1cc6112be 0xdc606880e505e6 0xcfa1c3ca0d1445 0x4043dc43df82b6) (w 0xe5c50683c487db 0x10c0268092872f 0x24e177880c809b 0x10a640580031019))) (q (q (w 0x2a3458b8ae9128d 0x120e1898b0f117a 0x12962f9852f1285 0x135622c86790d05) (w 0x239a284c73f1245 0x15f40ca8709040e 0x25e13980968a23 0x1c42139c2e91489)) (q (w 0x51c13e43018602 0xbbc12f8a49111e 0xf5c65c8530828f 0x14d62268c808a63) (w 0x1f5229cc30d0f91 0x2ebc23e45698cbe 0x173633c84ff0ca6 0x1bca2e7cca908f1))))) (q (q (q (q (w 0x250a1e9c4ff07a6 0x197c29788770822 0x17a61f48d608bab 0x1d022f9c9b30d75) (w 0x332c3728d2b0b7e 0x189433680cd01be 0x33243458a450d1a 0x22aa2dfc25f05ea)) (q (w 0xbd42df868b07f6 0x18766648ed487f7 0x371434385631611 0x191423f4563889a) (w 0x32ac339447f8c66 0xe3463c463790da 0x18a42b0899e8ce7 0x370a2b0c0dd0c56))) (q (q (w 0x10ec45246298e1e 0x17bc62386b88c57 0x1bce28a85428ddf 0xf561ea852d151d) (w 0x1502136c26d0f5d 0x35458e470f89be 0x7ac72d472982a6 0xb944e883411736)) (q (w 0x1dd436689e08e83 0x1e060888b1a8ec3 0x3c2145c28b0f5d 0x3a43d740f184ee) (w 0x195632a87ae81d3 0x1eba32dc65b0f5d 0x22443d746598cb2 0xa9e15387ae8f27)))) (q (q (q (w 0x1eba154c2a90f5d 0x9ac3d7426984d2 0xbee17d87ae84d7 0x1eba0c5c18b0f5d) (w 0x9dc160418d831a 0xaee13b82ba8583 0x63a15cc2770571 0x9dc182418f84ee)) (q (w 0xa2614487ae860b 0x1eba35fc2770d7d 0x26843d747c7941e 0x21de4a587ae8f93) (w 0x1eba448cb2b0f5d 0x22543d748a1915e 0x229655387ae912b 0x301a455ccd90f5d))) (q (q (w 0x2d943d748af84ee 0x237648087ae91a7 0x1eba473cd190f5d 0x39543d748e99496) (w 0x248e6c587ae9203 0x9d249dc9630f5d 0x9dc783427584ee 0x252e51b87ae9287)) (q (w 0x17e24a9c2771a7d 0x28b43d745f984ee 0x227e44f87ae92c7 0x275a4b7c9a30f5d) (w 0xe743d7499184ee 0x118e13b8462873b 0x1eba4d0c27714e5 0x15643d7402d805a)))))) (q (q (q (q (q (w 0x61e0c387ae8ab3 0x1eba303c2770c0d 0x9dc49a42d385a6 0x3b607687ae84ef) (w 0x1eba060c0c10f5d 0x290461d45818b02 0x54c189890d1566 0xd7c48d83808f5f)) (q (w 0x11b4316899e86bf 0x246e00b80150703 0x37822bcc0d70af1 0x101428f493581fa) (w 0x268e33586a910da 0xa024d3ca790251 0x36a24d4c0e51da2 0x274612f82951aa2))) (q (q (w 0x171c31083e70ae9 0x275e06c8e8a87cf 0x5d44ab831713a1 0x27641eb49d182ee) (w 0x16fe27885be93bf 0x16fc28a83fb0a7d 0x34b429843fb89e2 0xf441f5852903f2)) (q (w 0x1b1425683470822 0x9ac32741f9811e 0x12b45a845318cfe 0x32e41f885688b7f) (w 0x15a6294855317b6 0x129c22b86570b9d 0xe743248c0c8b9f 0xefc1e48047114a)))) (q (q (q (w 0xb7412549fb92de 0xe4c62d89808497 0x126c3248bf49303 0x2ab2506c3930cc6) (w 0x3bf2507c4570952 0x2a946e1414d829a 0x284e0ad871318ee 0x1643728ab10485)) (q (w 0x2c2c1878dc30e22 0x56c63b8aa5117a 0x2f3408b800680b3 0x12b42c583930016) (w 0x304a08bc1ab0cce 0x27b442a87ab1282 0x2f84469863305ea 0xea4013800f1ac2))) (q (q (w 0x12b422b8b47179a 0x27b43198be08487 0x2d1c121800f10c2 0x90e01884ad08ae) (w 0x12b46b189e71971 0xe4c2c98858861f 0x3c4298027061e 0x2d1c3338bcd0752)) (q (w 0xc3e01884ad08ae 0x234c2c5c9d50539 0x2f341d48027001e 0x90c2568457168e) (w 0x45c4fa4243861e 0xe4c79141178486 0x90e5e684ad13d6 0x89a187cc2f0f85))))) (q (q (q (q (w 0x3c01283f70b6e 0xd8c44f82e9018a 0x45c3d9830f08ae 0x2d1c12184350356) (w 0x153a1fbc4ad08ae 0x11040f2816d0dae 0x7c09e83c9087e 0x18cc23d852309b2)) (q (w 0x2f841b58d2f07ae 0x199c09d84ad1ac2 0xfdc121811708ae 0x12b422b8b47001e) (w 0x4ec1fb8ab70486 0x2f1a08bc4570cce 0x1f7c3e1413d96ee 0x227c61781170f62))) (q (q (w 0x12b41b18457018a 0x2ebc1eb41ab8356 0x18ec5f085f90946 0x6ac22b84ad0c62) (w 0x12b41ca8b6c83cb 0xdae05881188487 0x46450b8ad90941 0xaca1fbc4ad10f2)) (q (w 0xace1ca84ad0946 0x153436a824302d9 0x3ccc256843f1a1e 0x2f8400782b30932) (w 0x115c25683f70c62 0x45e0d58117179a 0xf5c29181e51905 0x344b180b10946)))) (q (q (q (w 0x45e08b81ab095a 0x39c00781110565 0x39e08b81ab1ac2 0x18c443c875308f5) (w 0x6ac22b80e708fa 0x2e426c4117895a 0x45c1eb85231906 0x11f431886330276)) (q (w 0x115c25681ab01ce 0x2914170898c8173 0x97c13f817b02fa 0x1ef43e1879101aa) (w 0x45e17a89c681cf 0x39c3cb88a71009 0x1f1444787c281cf 0x1a44515879305ae))) (q (q (w 0x149c07b819301ce 0x136c0538ad9141e 0x4340588cdd095a 0x27d427d83d70946) (w 0x29e05c85030a02 0x33740538c850f59 0x13ec1eb84a30162 0x262c3df80b90a02)) (q (w 0x140427d83d7095a 0x337400384570172 0xf5c251898b0162 0x140427d8457095a) (w 0x34b417b40a78172 0xda460680e78782 0x11dc073417b88ae 0x149c0bd8f3281cf))))))) (q (q (q (q (q (q (w 0x12b41eb8cb915b2 0x29c05c850109f6 0x4640218a2a82f7 0xe34251817b014e) (w 0x115c09d8667095a 0x39c449800e8233 0xe6c1c6819308ae 0x2e425685270232)) (q (w 0xf5c0bd843f014e 0x29e05c84fb0a02 0x2e627e850515b1 0x1ada073c9f71055) (w 0x46632f867d0a5a 0x1904326826d07ed 0x5f60168b3482f7 0x16b440888b51029))) (q (q (w 0x17ec58141ab8b52 0x90e0d8800e83cb 0xace4cb8a890acd 0x22ca17bc25707e9) (w 0xe6e294877507d2 0x1a2c5cd83e50b85 0x2c3447943f585d2 0x11064ac857487ef)) (q (w 0x253424cc5391cf9 0x1862250c0e501ea 0x32da0e2c9b7038a 0x13a44bf82e908ce) (w 0x84c10b895688cf 0x13f633e83d689b3 0x22a22a6c2e71019 0x142a2b3cc891646)))) (q (q (q (w 0x13c44e3459387d2 0x195c0b3463185ea 0x116432484b706d2 0x59e2b38c891646) (w 0xe942808cb91551 0x3c038877706d2 0x12dc0b380eb1912 0x61404845678cae)) (q (w 0xb5412281d9013e 0xc143ea81330662 0x133432582b70dba 0xca44a484c9099e) (w 0x164c028804b0892 0x22dc1e28a6707d2 0x1f1c3ee82af00be 0x159c0388c35181a))) (q (q (w 0x12dc0758c89001e 0xda40b387770cae 0x2465d483c880bf 0xbc204fcd270a89) (w 0xf5c27f809f022e 0x11941d4855f00e2 0x106c26d8c0d018a 0x10b4221877707d2)) (q (w 0x322432b80eb0122 0x12dc0b387c700be 0x59c075800f06d2 0x17e32b8c89096e) (w 0x24642088cf0f3d 0x3ae3c686090f51 0x45e3c286090f41 0x233c099c1590a89))))) (q (q (q (q (w 0x15402f80eb00be 0x10b41eb84ff022e 0x106c1f4843f0886 0xda41e283bf00aa) (w 0x2012075c4db00be 0x1a0c33288cb0c62 0x133460680c5146a 0x60c0b9850b08b2)) (q (w 0xa453383a7182a 0x14ec0758657090a 0x59e0628630822f 0x31bc1b48c2f15f9) (w 0xade0aa8930848b 0x3140b382450f52 0x136c02f836919ba 0x2e8415b879e85ab))) (q (q (w 0x17c1b4811705aa 0x140c193411789b6 0xe9c1a88c14856f 0x17c42587a114ce) (w 0xb5608b82b701d6 0x1b54178c15d0259 0x2040ea84110c3e 0x804062818f07ae)) (q (w 0x3b4c2b88c0d0042 0xda432b863d0c7e 0x15428083a5087e 0x1b543f642018ee2) (w 0x303400f80848653 0xca42a9860702d6 0x10fc02f83690666 0x3022194c6d50ee2)))) (q (q (q (w 0x75c0c743318ab6 0x20417841d79a7a 0x27430f42f180aa 0x1524051409d8aa6) (w 0xbc4042809d0c26 0x3140eb8575040a 0xccc02f800f187a 0xca41b4843f1946)) (q (w 0x80419883a70826 0xb543b883a50a02 0x181c606408581d6 0x1f61b4807d003e) (w 0x1f3c19482490f31 0x30f41eb87a9018a 0x140403e800f010a 0xadc16a8771074a))) (q (q (w 0x45c075805f06d2 0x213409a8570810b 0x195c56d888d0c7a 0x276053845706d2) (w 0x27426489950a15 0x212c66e807d0bf2 0x29c02f87a1048a 0x27203ec117010a)) (q (w 0x213204eccdd0162 0x18343088119053a 0x3c01585750b6e 0xf242c984c9013a) (w 0x29c122884b00fa 0xda408b808519ba 0xf440c183a680fb 0x28bc3b8850a810b)))))) (q (q (q (q (q (w 0x22ec13b864900e6 0x244d08463181a 0x17c1b4865700fa 0x116c4e780f080fb) (w 0x1f423c847b0c92 0x1f602f83690cae 0x22bc007842d1749 0x2761b4845b07ae)) (q (w 0x28e1eb842d1381 0xda403e896f001d 0x28c21b88b08163 0x248c32488948147) (w 0xda405180b081d7 0x1e82051c07d01d6 0x2ee43e940b18266 0x106c058809f0f0a))) (q (q (w 0x303406283a500be 0x3c458844309b6 0x1f444f896f01d6 0x27e051845906d2) (w 0x45e70183ed0ff5 0x27c22086150b01 0x3c458804700a2 0x1164606896f01d6)) (q (w 0x1461b4807d0146 0x4b40a88d270f09 0x3141d2805f0162 0x227c221841b09b6) (w 0x15422c8c0d1162 0x28c0078051078a 0xda403e896f01d6 0x1e440af877880a3)))) (q (q (q (w 0x27e02f815880fb 0x1f602f807d0a89 0x110c04fc155013d 0x11640338cf08147) (w 0x1f4051879109b6 0xf5c02f841b0886 0xa82033c42d086e 0x1f61408e65018a)) (q (w 0x27e04f84f10a89 0x27a051c95d0f89 0x1ea204fc4430836 0x57c3c140b18756) (w 0x2c605880290f3e 0x380422083dd0ae1 0x1f0c1b486570b8a 0x19c20d854509b6))) (q (q (w 0x12a4221809f0162 0x12cc3dd805f00a2 0x12cc3dd406780a2 0x357415d409f80a2) (w 0x17b41e1840f169a 0x1f6174807c8163 0xa8a075c50f1699 0x10e1e180450086)) (q (w 0x190c33e8a2f07ad 0x13e02784328267 0x15d209ac26d0c9d 0x24fa0acc5c90316) (w 0x25cc46682cd0b06 0xc6427684df1a3a 0x40428b8d6b12ba 0x75e278895c82bf))))) (q (q (q (q (w 0x27c02884a91082 0x1e42100c5c50b6e 0x16dc301805f02be 0x21620afc09f0402) (w 0x34744b988cd0b06 0x57c3d48101170a 0x17c2e282010a2e 0xf34589415f813e)) (q (w 0x145c0808d1d12e6 0x2104597854c8403 0x1ea406c8200840b 0x9160dd82050052) (w 0x80441e8d471729 0x18da100c25f01b2 0x145c2298db30f2a 0x2ac100879f0f4a))) (q (q (w 0x19ac04a8db10c5e 0x97c465827b048a 0x12a402f81bb0882 0x31ac04f806700a2) (w 0x5cc32b85710aae 0x2ae1b4815f0aea 0x20f2100c1430f51 0x1bea122c7d10b42)) (q (w 0x25cc17188cd0332 0x21643358c9f0f2a 0x1eb408085170b42 0x145c10080290752) (w 0x31ac05582450052 0x17c1b4865702be 0x2ae04f80510952 0x38245ee853d090d)))) (q (q (q (w 0x40468e82950c5a 0x1324480864e82bf 0x1e641eb8c650cd2 0x12f40af8e090d0e) (w 0x65410d822309b6 0x197471087370982 0x2fd42d88af9062a 0x1f0c0b987c50b6e)) (q (w 0x30540c18c6b09a2 0xda432b893d0ab6 0xa34055809f00ce 0x37b20c1c02900be) (w 0x1b0c6478617082a 0xda42e28b811c26 0x80631e8b448333 0x14425481830f71))) (q (q (w 0x5cc4b489588307 0x14425487b88437 0xa861f6879084ef 0x1ecc02a825703b1) (w 0xade062812917d2 0x382434684d70525 0x67415b8d3709b6 0x1f0c3df815f032a)) (q (w 0x15d42db82a10f22 0x156c01480ab00ce 0x12a404f818304ee 0x57e1b4805f00a2) (w 0x86c3d980eb0709 0x156c31e87c30f7e 0x86c30e40eb92b2 0x256412f817304f6)))))))) (q (q (q (q (q (q (q (w 0x57c0758790833b 0x393c055809f00be 0x9dc014818306d2 0x3ac05587c481d7) (w 0x27622c809c81d7 0x67c17289051bc5 0x136c0ce8859172a 0xb0c0ca8e2119e2)) (q (w 0x35944dd827b041e 0x232c06280c901b2 0x2ac3e281730052 0x24e44ac809d04be) (w 0x3ac5178183155e 0x2ae13b81010cae 0x256405583fb0f51 0x9dc01480eb1272))) (q (q (w 0x27c02f81830376 0x23d418289b48157 0x19f426484cf1576 0x19c42ba40eb921e) (w 0xda403e82e902e6 0xa43d4847109b6 0x17c02884a90f3e 0x57e0dd80ab1186)) (q (w 0xa020c1c0ab1a29 0xa40b982051742 0xda434285c51c02 0x19c02884a900be) (w 0x91c48e83c2833b 0x1b64310861703aa 0x201403e87f4833f 0x1d1c02b8ebc80fb)))) (q (q (q (w 0x4ac2cd854107fa 0x554171802f0a8a 0x17b41eb83d90122 0x74c3f5861b01ee) (w 0x67c03e890f01d6 0x15c4635857502e6 0x180c02f86570752 0x2ac03384b30952)) (q (w 0xda4727847109b6 0x60c04f819d02be 0x1a1c3e1405780a2 0x9fa0cfc4db0cd2) (w 0x195c327825d01aa 0x11c40b9819f0ada 0x57c0ce80570b6e 0x306440b419f80a2))) (q (q (w 0x19843e2895d1082 0x2ac254807d033e 0x57c028847109b6 0x16dc0c1809f033a) (w 0x150203ec17300ae 0x2046ae850f02ba 0x3ac1eb80b10bda 0x1502058c64309b6)) (q (w 0x12a40588d211542 0x39643fa40b189b6 0x3b4c49c80b1100a 0x15c2db85c700fa) (w 0x393c0af8183033a 0x19c028805f06d2 0x15e26d80ab013e 0x17b435c86cb0f65))))) (q (q (q (q (w 0x190c48780eb07ae 0x136c4ae8e590f8a 0x16dc2e487b10f86 0x3b2470089390aea) (w 0x1f605583691da6 0x186c30b834f0db1 0x2c42db8e328163 0x63c01083c30822)) (q (w 0x136c02b806706d2 0x144259807d0f8a 0x199414c86828163 0xe9c2668091135a) (w 0x27c3e280b107ae 0xf0c042805f08e2 0x12a403383690042 0x1f40c7800900a2))) (q (q (w 0xb02058c65700ae 0x3ac1eb840f1576 0x841e180850162 0xda432b818f0012) (w 0x14402f80670952 0xb02042c05700fa 0x299c30040b18d96 0x7dc69e86210162)) (q (w 0x2140f084d10b92 0x14402f80670966 0x2cf202bc05700fa 0x66402484251742) (w 0x11941d480570052 0x144254860300be 0x1ec403e817300ce 0xb449e40578156)))) (q (q (q (w 0x2ac3d88057054e 0x1f605587b080af 0x21619985ed0401 0x15d40fb80b10c41) (w 0x17c1b48e4f0b92 0x13c02140ab80ce 0x8ac02583c28087 0x17bc12381a300e6)) (q (w 0x9bc49c81e7031e 0x19c1b480430c96 0x1f4055890f0cc2 0x73451a82a28097) (w 0x2ac4878661031e 0x12a4025811b00fa 0xe9a027c05f00a2 0x1b2c5bf4085810a))) (q (q (w 0xf0c0e882c1036a 0x190c32582a3010a 0x12c08d804f1272 0x144254805f06d2) (w 0x2ac487866100ce 0x2141e1404b80fa 0x24015801f1272 0x14425483690096)) (q (w 0x1f4055890f00ce 0x12c2ad80be8097 0x11cc03e86570156 0x2d5c3d4404b80a2) (w 0xdf46c9827e809f 0x4b402740858122 0xf0c1d880551a4e 0x17c0488517010a)))))) (q (q (q (q (q (w 0x14425480c500ce 0x12c3e285c502e6 0x15c42e4818f013e 0x195c49c802b06d2) (w 0x1dac02f8090809f 0x5cc02884a9013e 0x13c2b6805706d2 0x34f43f5818e810b)) (q (w 0x22142ee830b01ee 0x21428b86a70d56 0x1f4033827f0c4e 0xac0b9804f018a) (w 0xae04f804b0f8a 0xac70081670f51 0x12e02f809f06d2 0x12c027c8cf0f85))) (q (q (w 0x27c1b4802b1c02 0x1f144a882448057 0xdf419984111aba 0x2fcc00480210786) (w 0x1cdc04e81890b92 0x28bc31f86450896 0x34dc67889390ae2 0x12a41b486570056)) (q (w 0x15c04f806700a2 0x53402c402180fa 0x21043ed88170f1a 0x349c46a85410f52) (w 0x1b402084190bba 0xf0c3e28d2101e6 0x10c1c8830b121e 0x116c39b85c5001e)))) (q (q (q (w 0x15c451789230c7e 0x195c69b8cf1054e 0x27c03384b300be 0x276c1b4815900ae) (w 0x12a403e802104d2 0xa247a2402b80a2 0x195c2e28e010ae2 0xac010805706d2)) (q (w 0x243c3eb87c48083 0x16dc0eb404b8616 0x19842b887c500af 0x10c45240598c7a) (w 0x19c32b804b00b2 0x12a4134836902b2 0x1f4010809f0056 0x8602087c300a2))) (q (q (w 0xae3498e6310ed 0x337446980e9001d 0x19dc358832c8083 0x12e28b81428087) (w 0x2ff2028c6290679 0x40418d40598d92 0xcc22987270916 0x2c3c1fb4033927e)) (q (w 0xd0427684df03de 0x223c5cd81611d36 0x1c3a033c66b05d2 0x1364354406d8a26) (w 0x1d9c1fe8cce80fb 0x216345866d0a8a 0x32e42a5409189e2 0x27e0f5894c813b))))) (q (q (q (q (w 0xe02055c3fd0c1d 0x15c42b9835302e6 0x26e43d740b181ba 0x37407a40bf82a6) (w 0x3ae071822081d3 0xee4ab803b110d 0x25fc12f8cc90941 0x189c66440f385d2)) (q (w 0xf6c06d872e81eb 0xa2a08dc46908d6 0xdb462d41439312 0x399c65b414d801e) (w 0x56627482e91cb2 0x2720aec0e506bd 0x12b429486c50166 0x2ce2568494813b))) (q (q (w 0xf5a0afc0870f71 0x17c674811d07a6 0x12e40b489fd0a06 0x39a08ec2cf0da6) (w 0x39e181811d0ca6 0x39c3cf8029050d 0x19142a3849a81cf 0x47634c869d0c76)) (q (w 0x172c5ea834b1815 0x2ca0b3c6d3137a 0x1b4c29d80e7115a 0x10d41c983be8167) (w 0x1a073c4ad07de 0x39e07385cb0ba2 0xf1a005c00b0989 0x281c72980d5024a)))) (q (q (q (w 0x53c0058349001a 0x128c1ba823f01ee 0x39c21e838d0856 0x2cc08f86d3051a) (w 0x225c6bb400d895a 0x64c08e80e785ae 0x1b4c1c6852706ea 0x47600684ad0166)) (q (w 0x10f428280e70d39 0x2cc369800d023a 0xc92059c2cf001b 0x3c42006c0b3001a) (w 0x49a059c28d022e 0x53c1468527022e 0x39e369850319ea 0x34bc08ec5f90939))) (q (q (w 0x39c2a584070166 0x1b4c2818cf519d2 0xa45d040b3818a 0x11f422b81171e22) (w 0x194c1468cf50166 0x4dc369850319d2 0x11f4203811c8167 0x34bc22b84a70a96)) (q (w 0x2cc014879f0a4e 0x1b4c281865319d2 0x2cc0c882ce8167 0x2cc3db40e78f22) (w 0x18ec3228cea8167 0xb5c032869b1ae2 0x10c4203827d0ef2 0x19629380dd0aa2))))))) (q (q (q (q (q (q (w 0x97c03284db0af1 0x1b4c32880e707f2 0x1de2032c0b30606 0x1940a7816b1e7e) (w 0x296407380b301ba 0x19600687b5001a 0x3402059c00d0f69 0x174c1eb8d23015a)) (q (w 0x2b622b84a707d6 0x39e62686bf016d 0xf5c4aa817312f5 0x19442ad866301ce) (w 0x341468d23020e 0x285452c40e780ca 0x1eb412b8d01001a 0x45e05980e70b66))) (q (q (w 0x45c27a87e107ad 0x3407382571a02 0x2cc2d987ad00ca 0x1e9c17b8a1481cf) (w 0x39c36987a50f46 0x16a42cf800d0322 0x2cc2d987ad0b5a 0x237c41f40e7859e)) (q (w 0x39c0568029035a 0x16cc2d485ad0f5a 0x2cc032800d0da6 0x16cc3d640659ca6) (w 0x3600687b500ca 0x19602d8a8d017d 0x97c00280a91885 0x1a6454e869a800b)))) (q (q (q (w 0x1f618c807c815b 0x2a12059c28f17bd 0x1e643d387a905d2 0x7e00f8308817f) (w 0x832073c2a70f59 0x3f436f41178626 0xdc0d0411d81f2 0x1c1c08e89bb1ae2)) (q (w 0x1fe2092cea70dfa 0xc421413796c6 0x443fd416b906e 0x1aa0c1c7fd0ff2) (w 0x97c092406b8726 0x18453c8aee824b 0x18609681271a86 0x66600680310ff5))) (q (q (w 0x1441258acb167d 0x2d7c0368713079e 0x1f52028c66b02c6 0x1b632f8b7310fa) (w 0x35dc71783f315a1 0x25643d641638caa 0x1d6450e8a08833b 0x3c63387be833f)) (q (w 0x68e633800e8343 0x1a341a985b70ae9 0x2e7436041ad9336 0x73600c81c8836b) (w 0x1ffa0e8c53517bd 0x211442a88210166 0x294206809883a7 0x5940f082530fde))))) (q (q (q (q (w 0x299434b407580ea 0x29617a82fe8133 0x14bc2b58643159d 0x7561f4861682cb) (w 0x75e35c88ed13b1 0x2b620f7c90907ad 0xe5422b8c2f0b9a 0x816257876083ef)) (q (w 0x2b7c097c405025d 0x1da2106c627134a 0xd419e87290416 0xb9c09681270682) (w 0x13cc4d1421b81aa 0x54c3c8422b89c6 0x91665987ba847f 0x8fa125ccb10f75))) (q (q (w 0xb43df423f8552 0x94e3d685a11e2a 0x1ed2134c0a70f6d 0xa9c12942778042) (w 0xa1e33b8aaa84a7 0xa263fd80290d69 0x1c3a147c651117d 0xb5c0a14299843a)) (q (w 0xb4a150c4e9196e 0x197c48142a78cb6 0xade48c8bde8553 0x1292160c4b30fcd) (w 0x12c433942cd8cba 0xb5632f83d485a7 0x15a2178c52f1419 0x12bc1cd42f7895a)))) (q (q (q (w 0xc0e6e28bde85ff 0x182a182c0211275 0x19dc59043098ca2 0x6be2f581ae862b) (w 0x260218dc6c91389 0x194462543298962 0x1d60048074865b 0x2f7a198c0a7181d)) (q (w 0xba411340cf819e 0x1b6191806c844f 0x3a6a191c65d0b09 0x1b0c0e243338cd6) (w 0xae34a802a838b 0x2fb204cc6530131 0x36c48d434982ee 0xd2e06e87cc81b7))) (q (q (w 0x1eb2128c2510f59 0xaac3d6425784ae 0xd3e72987ac8557 0x1eb212cc2590f59) (w 0x73c3d64247848e 0x20604087ac839f 0x1eb2041c0830f59 0xabc3d6407380e6)) (q (w 0x6960d287ac855f 0x1eb20d4c1a90f59 0x6143d641a7834e 0x6260c487ac830b) (w 0x1eb21a8cbf10f59 0x6ec0db41d983b2 0x6ce0dd81b2836f 0xafa0c7c1bb031d)))))) (q (q (q (q (q (w 0x6ec15c42bf8376 0xae62b18bde8377 0xd7e2568cb9077d 0x15da1c0c5b71c11) (w 0x16321c2c659033a 0x20c1e2438d834e 0x88c0d943918962 0xe36332838c8447)) (q (w 0xfa1cdc1f31d45 0x84c106403f9596 0x836149829704ca 0x15141fe821d0bed) (w 0x2bd42018032843b 0x131c67289730f2a 0x19ac28b88db1ad6 0x2b7c2e0820c8067))) (q (q (w 0x9fa106c66b0626 0xa4e06c8129002a 0xd821d3c62d1d59 0x16fa1d5c46d07c2) (w 0x5243f243b1887e 0x1f2c08e86df024e 0xefe32d828a823b 0x35417383b70435)) (q (w 0x1f94375421b82a6 0x91c0f340cb8196 0x13a472c424784a2 0x4e40dd8082876f) (w 0xf2604183c68787 0x20721e6c4571105 0x171c458883f0b5a 0x15c44e7889b001e)))) (q (q (q (w 0xdbc23c864908b6 0x2ad441f43d38cae 0x20742cf85ad107a 0xf341e883d30966) (w 0xf36280836f0cae 0xf463d480290f39 0xf4e24289530595 0x36c413e801902fd)) (q (w 0x1bfc38682e104c2 0x102c1c381fe87ab 0x198c581855b0bf6 0x2e640f741ff8726) (w 0x6244df41ef85e2 0xe4c47541898ab6 0xa762dc829c85e3 0x92a119c233031d))) (q (q (w 0xd94269424b84b2 0xe1e63381fe86cb 0x1c221b9c3730f91 0x8c00f43db8426) (w 0x1d60458074803f 0x22e00e801b1195 0x16e42de8dbd03bd 0x2914170834887bb)) (q (w 0xb8453e43499196 0x1234200848a87c3 0xfce0d389e487db 0x207a1c4c5170711) (w 0x16642cf88490042 0xa3a1fbc84711c2 0x197c679428f8ab6 0x21dc1f486ee8803))))) (q (q (q (q (w 0x19dc2e582870d2e 0x17bc08c42878caa 0x197c143887707ae 0x3ac40543e996d6) (w 0xb5c26d84ff01d7 0x1df41f48401191e 0xf5c5c080ea8807 0x323c16b84db0806)) (q (w 0x1df41f4840116d6 0x38c27586e681d7 0x91c4ef43e982f2 0x337c2f3832b07d2) (w 0xcae5c0880b050e 0x172c4a181d50d39 0x2dac408832b1b12 0xa1c2f3811919be))) (q (q (w 0x4641eb41d58cbe 0x17b44f0861e8657 0x29bc010821e87d3 0x23c44f883088803) (w 0xeb654085c5075a 0x2222201c1a51d61 0xc5439f852d1cd6 0xbe413a4315962a)) (q (w 0x290c444869b07de 0x9d632986771c5e 0xb3632982cd0a11 0xcbc6c482c50159) (w 0x117c029814c815b 0x3c5c6808cfe80a7 0xb2432182470ae2 0x19442e288f11762)))) (q (q (q (w 0xb162938a60829b 0x1fda164c0311001 0x1fe217cc00d0062 0x1016405800d0062) (w 0x81466280530159 0x17544f082290cee 0x64c0478d0d082e 0x27405c84ad0a52)) (q (w 0x366c78b40538b3a 0x2b60ce802b013b 0x64e2e2802d030d 0x8a62e482510c41) (w 0x31f2128c19d0ae9 0x101e32f8529056a 0x102e62488d9001d 0xd9c28681311905))) (q (q (w 0xf2404188f7190e 0x10fc256865f0a52 0x25ac22241318b0e 0xf262f38a4d06cf) (w 0x17d40f381851339 0x1af4319867f07ae 0x10362ad86bb10fa 0xf5c223807500d9)) (q (w 0x12bc3ba82ff0b46 0x1aea036c529040a 0x197c294805909fa 0x12f44ec8bf880eb) (w 0x8162f380ff04ae 0x3c613880f10c71 0x88616b84db0441 0xbfe0c285c90e65))))))))) (q (q (q (q (q (q (q (q (w 0x154c2a784fb1971 0xb06160874f0966 0xdd45148b2d0aa9 0xd1403a4375895a) (w 0x1d62948b7304aa 0x3ce0ac84e901e5 0x476753811d0df9 0x191461b8b9d0935)) (q (w 0xd1632f86bb0d7a 0x13a42a082ef0439 0x5fc380875e843b 0x104e14383d68823) (w 0xa9220bcb1d10e9 0x97470482a1076a 0xcfc11882090522 0xff430787170622))) (q (q (w 0x15045278bd70a8a 0x11ba104c4e9158a 0x3745198881060e 0x165424c423189d2) (w 0x25a41748741067a 0xa9615788048543 0x1ee2183c15f0f85 0x86c3d443b58022)) (q (w 0xfd620883f48833 0xf9c1eb842f18f5 0x1eea1f3c6c9033a 0x4743504411889e) (w 0x109636d846e823b 0x1ffa215c00d0f85 0x3a216c15908ce 0x3324159443192c2)))) (q (q (q (w 0x3dc4c642b384be 0x10d67128ee48867 0x10de3dd8c010f65 0x11b4273801d0869) (w 0x13a4159443588d6 0x110e49481268883 0xa92029c6c500a5 0xef2152c0531ab6)) (q (w 0x12b41528c8706a6 0x12fc21b8c030106 0xef65b58d0c854b 0xd1c1b6824915c9) (w 0x2dec6a482c7001e 0x92600384ad0a52 0x7e44338c2115c9 0x12fc26180dd0492))) (q (q (w 0x2fbc1de84188493 0xc6a163c5290d92 0x264c3cb81570452 0x2fbc26d843f058e) (w 0x92460185290d92 0x1ecc25f8437054a 0x10fc09885528493 0x1b245f783bd095a)) (q (w 0x9243db41318a52 0xc3411c8da68493 0x97c6668cfd148a 0x8e60b089c31d1e) (w 0x89e1f08ba3044d 0xc7c33783f51b61 0x9045af822701b2 0xcf410583d50e36))))) (q (q (q (q (w 0xba40b0874119fa 0x20fc2338bde854b 0x119c42c42c79092 0xb1c2cc88470596) (w 0xf8c39742c7800e 0x33c0e883b710ca 0x180c3dc8bdf089a 0x1df441d431b9352)) (q (w 0xb5c1748bdf0f86 0xc7c1d4831a863f 0x119c427431b8b2a 0xc6c165885902b2) (w 0x92425f82c70f76 0x1edc3d98249076a 0x30e17780c28493 0xf5c29688e9016d))) (q (q (w 0x1b0c18282870aba 0x2de32f865516d6 0x7e2163c44f0f21 0x14e25f805301ce) (w 0x50a0fcca391c75 0x15d42b983530c96 0xc6e2db81438cb2 0x92425f80b700a5)) (q (w 0x24e0498e3a80a7 0xd1e261824906a1 0xd443d082450439 0x12fc1a380b70f86) (w 0x8761248f2f0492 0x67432c82090f75 0xd1e08f82451e46 0xf56425844f1009)))) (q (q (q (w 0xd1c2af844f11c1 0x2dc07383d50f62 0x9244bb821d09c2 0x26646b440b7897e) (w 0x2dc3d9421d89d2 0x26c41b5828a816f 0x5ec28689f911f6 0x19641148ec91476)) (q (w 0x10fc256865f033a 0x3c8c29486c917de 0x924270813101ce 0x14e05b8053097e) (w 0xc1658599107d 0x13dc17781ac816f 0x1c0ce80b70f86 0x46a05bc0530492))) (q (q (w 0x11340678b3707fa 0x1fec27481610bca 0x584104411b8ffa 0xb2c18282248263) (w 0x8243cb417b8006 0x23e441c42098f42 0x914104811b0262 0x157c0ce865906a2)) (q (w 0x46e3e186030752 0x2264177815b0109 0x39c3e1811b11c2 0x92425f80b702f6) (w 0x14c1da87b300a6 0xb5c18d40538f6e 0x2de0aa8422810b 0x14c08dc8e50f21)))))) (q (q (q (q (q (w 0x5ee20887b08263 0x4c602982ab0262 0x4c41da807505ed 0x14c27086cb097e) (w 0xa6c51540538f6e 0x1d604184b902d2 0x119c098cbdf0f71 0x20242d688148413)) (q (w 0x126401d8d2a844b 0xe441b681a28453 0x92615881a90726 0xe4c04184b103dd) (w 0xa8a14dc2bb03df 0x10d207dc65d01f6 0x260c07d42a39dea 0x192c122879101ba))) (q (q (w 0xe4c14d81a7071a 0x14c49287b303de 0x3ec10487ba81f7 0x3440728b068413) (w 0x27340e883b71c7a 0xa6e41d8bdf089a 0x16940ac8945107d 0x1eec1048a530536)) (q (w 0xa6e07d89250752 0xa6c15782091215 0x2f7c3f4883e8537 0xa6c1048f251b3a) (w 0xfec3fa420981f6 0x205c1188799055e 0x203c214880d0c46 0x3a07dc0fb0412)))) (q (q (q (w 0x286c265845f009a 0x12b41f8839300d6 0x14c49287b9009b 0x323a035c0fb0022) (w 0x119c3dd40fb8612 0x14c03580fb0f86 0x276412581d68413 0x2dac361811907ae)) (q (w 0x179c32e87c30cee 0x266a125c0530463 0x1a143fe8985026e 0x207c2d488448537) (w 0xabc3c840f381e6 0x92c17480f30536 0x826242806b0412 0x1b0c77b81c511ad))) (q (q (w 0x1eea0e2c5e70cba 0x1ac10482311b3a 0x754195420980a6 0x1a8c40b8aff16d6) (w 0x1eca0eac5e70c06 0x8c403542098412 0x2e64468423180a6 0x179c62e84b10eaa)) (q (w 0x92e58286490726 0x1e82031c0630ff9 0xba4031896d0d42 0x69c1d486030462) (w 0x82412585e718ba 0x752031c05300d6 0x203c4e580dd0882 0x335c12580630f32))))) (q (q (q (q (w 0x180c10483a918ba 0x18e029806b0bce 0x207407d85a91075 0x7560298bdf0f86) (w 0xabc3cd85a91ce1 0x13a44bf84670536 0x8260ea82e91b3a 0x16a472e8cc90931)) (q (w 0x344072844d1996 0x3cc12f896912da 0x13a4233820912fe 0x75417487bb1b3a) (w 0x3ce031806b0c06 0x7560d38b3b0389 0x1f0c0ea8c030ff5 0x39c20eac05317be))) (q (q (w 0x25fc21682af02b2 0x1eec4b684e908ce 0x3cc1d481d505d2 0x3ce031806b0c06) (w 0x40c66486ed0c1d 0x11a4126835906aa 0x272c1fc825f1c7a 0x2be47108ab506fa)) (q (w 0x180c40485a91022 0x1e62081c80d089a 0x20343fa82af056e 0x75603180f3101e) (w 0x1d6c2da835b12b5 0xacc71f87d90e7a 0xea40ea8e3d08d2 0x205c22684e90206)))) (q (q (q (w 0x3cc4078429101a 0x180c029857d00c6 0x15ac773406380d6 0x14a45fb86430792) (w 0xed4079c0ff0d92 0x18e029806b00c6 0x7bc163806b9e8e 0x4c43dd8053124a)) (q (w 0x5941eb41039ab6 0x4c62f386cb0232 0x14fc334850f159d 0x16dc3e184e90d0e) (w 0x12f430c8ad30836 0x95c36585e70f76 0x40e03180530206 0x1b3410281ef00d9))) (q (q (w 0x209c2d3885280db 0x7421289c282cb 0x209c0b2855f023a 0x1ea44c888cb10ba) (w 0x814035800d1ab6 0xed4036804d0d9a 0x18e02980630206 0x1ae03180e70f61)) (q (w 0x15dc2db835310e1 0xcaa036c6590ae6 0x40e5b586c3050e 0x29ea08ec06306a1) (w 0x29c427586f908a2 0x474163806a82cb 0xb3c3e1406b8f76 0x179c4ec8130823b))))))) (q (q (q (q (q (q (w 0x342a0eac2570d96 0x14a432e86c50caa 0x18c03587c30413 0x2c191423180a6) (w 0x11740ec8907065e 0x7840f181fb0cfa 0x17641bb8023027e 0x15cc2bb856b07de)) (q (w 0x156c016819d0cb2 0x1ac104804d0a52 0x7e2005c05300c6 0x1eca09fc7f512ce) (w 0x4fc15787910186 0x1ac031800b0412 0xc8a005c23100a6 0xa4414a830b01ee))) (q (q (w 0x974323864d032a 0xddc011828b03b2 0xfbc2ec81fb0406 0x19642b9857719c6) (w 0x8e029855b033a 0x2c011804d1a45 0x14c294804d0412 0x443dc806b00c6)) (q (w 0x2ca4209400b80d6 0x73c1f340238d92 0x24a026c0ff1c42 0x10ec30b85b70022) (w 0x1342ed83d70d92 0x3fc07980230f86 0x14c32e800b0bce 0x18c1a7806b00c6)))) (q (q (q (w 0x119c3de400b8f6e 0x9fc087846e8047 0x1f042d7800a809b 0x1ae06887e480c7) (w 0x24e3df85a10015 0x412061c1bf1195 0x21fa068c2e10cde 0x14c40f3410f8ab6)) (q (w 0x73e70387b2827f 0xcfa0f0c26b12f9 0x1f8c3e141e3847e 0x282466f882683f3) (w 0x7ee00585b300c6 0x18c29b8cdf10a5 0xa22101c00b0b56 0x826031889115c2))) (q (q (w 0x8c61738ec70f75 0x228211fccd70f7d 0x8241a082d71d96 0x1f0c0ad86c30caa) (w 0xc2c11880630f76 0x335c07588588413 0x2c2d081fb0406 0x18c30186a315fe)) (q (w 0x2cd407587c28463 0x180c3dc86a315fe 0x824005806317be 0x207c66b884481d7) (w 0x5d42d9848e8413 0x11a47328159076e 0x13a44e380e51332 0x335c3ff417585d2))))) (q (q (q (q (w 0x332424783b68497 0x18c3018174849b 0x5d63dd80eb0016 0x92e3fb824b1001) (w 0x1ec42d0817d0f7d 0x20220bac1750016 0x976077881119ae 0x1efa075cd5b01d5)) (q (w 0x276c3d9425d84ba 0x3ae0ba80eb0f62 0x16840fd823f0405 0x5d618580630016) (w 0x13a465b82fd0d19 0x15040558544847f 0x1d7411f8337149e 0xc4418685390e2e))) (q (q (w 0xbbc76340ab89d2 0x56c5eb417582ea 0x7e2055c5ab0156 0xc2c0318bdf0b42) (w 0x2aa0bac1750016 0x18c301817509d2 0x1ee2055c0eb0016 0xc2c0558bdf0462)) (q (w 0x37403482b282eb 0x1ac702803511c6 0x25b413c82b280d3 0x26ec03481c90b66) (w 0x34403585d7046a 0x1a62748e0504be 0x34627489211101 0x2a613380a90529)))) (q (q (q (w 0xd841e585330a41 0x1a3400d848e8463 0x8d6274821d196e 0x52c0a2809b0dc1) (w 0x1c143a4876301a2 0x13a40e381810e06 0x11ba04dc5ab0b66 0x5162748881091e)) (q (w 0x48e01a812311c5 0xa54234848f1c11 0x51405481231592 0x77c10a809b0392) (w 0xb0c03484e91daa 0x1a62d985ab046a 0x1ba43ae80e101a1 0x7400b81c88137))) (q (q (w 0x11bc00981cc802f 0x1a404d8197002e 0x16cc27482350586 0x1c7418e40138b56) (w 0x1a341f183610e56 0x16cc27486a3196e 0x8c200bc00b0b56 0x1c7c392872d0e9a)) (q (w 0x7d46cc8871063a 0x121427486a3002e 0x77400585ab0b66 0x6c65b401783b6) (w 0x6c438401d843a 0x5c00e81f51102 0x180c35184850026 0x2ac075800b00c6)))))) (q (q (q (q (q (w 0x2c62009c17509d2 0x14fc28787bf159e 0x19a40378bbf0a66 0x123c68d86871c12) (w 0x180c35182351daa 0x1a14274830b00c6 0x6c2d585b30b42 0x5e00589cd03a2)) (q (w 0xc0c1c5862700dd 0x30fc1b083ed091a 0x1c8c390872d0e72 0x7740ed831d0e3e) (w 0x16cc2d5801b002e 0x11344e681d10b42 0x2ac0ba80130f72 0x1eec075800b0d46))) (q (q (w 0x38741b38a768027 0x7621f86c90bce 0x14dc50486330265 0x197c29480f30d76) (w 0x18c02c86c90016 0xd3400e881c80b3 0x2c2d085b300b2 0x4c008801d80c6)) (q (w 0xf7c3dd40138616 0x16c411140598026 0x7d434340699c42 0x335c101409b8d16) (w 0x8a054c06303f6 0x3ec41340238b56 0x18d40e240ab99ae 0x2ac3ac8853160a)))) (q (q (q (w 0x2c2d585b300c6 0x344011817c81a3 0x18c12580930412 0x2c2d585b30b42) (w 0x18c18f833a8047 0x38600585ab0026 0x8c07081e30f61 0x97412540238026)) (q (w 0x16ac2d985a100c6 0x356c4ed40e18016 0x2c2d088011026 0x3ae07087b917be) (w 0x2be470e840f09f9 0x1ffc3658b01169e 0x19a415c40fb8fea 0x122428785151632))) (q (q (w 0x13a40e88af906fa 0x3ec077880f1022 0xe001844d17be 0x1eca07dc0690ffd) (w 0x33c00180fb01de 0x1ee400585ab0b66 0x3ac031860301c2 0x1f0a011c0230007)) (q (w 0x204431a837113d2 0x38842c4894d1196 0x4c4ab81950382 0x164011800b0b56) (w 0x18c04985e70cba 0x20242e3813081c3 0x2cd42f38cd7030e 0x3ae00585b300c6))))) (q (q (q (q (w 0x65463583810521 0xd4c3de8e210cb2 0x1ee45ef81d109d2 0x16404980e101d6) (w 0x18c011828d0f76 0x4e00585ab0026 0x3c0b680770ee5 0x9c5bd8d490816)) (q (w 0x200429484ad05ee 0x180c1a685371412 0x1b2400585b30b42 0x3a1a011c01300c6) (w 0x3fc07d881d1972 0x16cc01185e701e6 0x18c364800b0b56 0x8e0098011003a))) (q (q (w 0x3cc02cc0691075 0x74011828d0126 0x2c2d580130022 0x1074307401380c6) (w 0xce4527854513fe 0x1c5c3a4875d047e 0x13a456287150dd2 0x8e29b800a803b)) (q (w 0x2b9c11d822f0039 0x123c705401d89d2 0x27340e880170036 0x19440e240178f72) (w 0x172c19c816e8037 0xc2c28783d7037a 0x337c0818add0232 0x197411686c316d6)))) (q (q (q (w 0x269c38840698bce 0x18c068824a80ef 0x2c2d585b30afa 0x1f0c00d883a81a3) (w 0x16ac03180d10ff6 0x1a4429401b8016 0x1640fc40698156 0x255c07540598afa)) (q (w 0x16405480690616 0x18c5ef801b051a 0x70c2d585b30126 0x7200dc00b0026) (w 0x4c2d580630c06 0xe001801b0016 0x1664ab820b1581 0x8d402c80eb002d))) (q (q (w 0xc1468ae7003a 0x180c351801b09d2 0x16ac2d9809300c6 0x1eec00580130386) (w 0x179c04787c28007 0xef46478022802f 0x5c3e1800300c6 0x5e18380630006)) (q (w 0x281200dc5c917a9 0x2fbc5ea8f5f09b6 0x3cc3c488231a22 0x8b429485a10b66) (w 0x5c00180630d92 0xed4009800b0476 0x3cc3dc40178006 0x76001801100c6)))))))) (q (q (q (q (q (q (w 0x2824409801b16e5 0x14a400e85a10a6e 0x4436480170f72 0x2c009822d0006) (w 0x249a001c7b700c6 0x136c24f8c1f17c2 0x109c5dd85450a1e 0x1ff43fa87f702b6)) (q (w 0x194c25584571006 0x307c0da400b8dba 0x12ac22b865f1532 0x291416b80bc8027) (w 0x306c23c80c507de 0x26ca00bc6530a0e 0x127c009801b81ee 0x115c32f80170e76))) (q (q (w 0xd4433b80030956 0xc32f86dd0016 0xd1400d849e8017 0x4e00184570cbe) (w 0x143c3e0815b1775 0x1eec00184ab0026 0x1ec400587b30f6a 0x17c003400b86a2)) (q (w 0x2e001800b0027 0x97c5c8841717d1 0x7dc24d401b82c2 0x115c32f8c2f0e76) (w 0xba411c401d8952 0xf02011c7c30f7e 0x164c47b800f00e6 0x115c469889f12de)))) (q (q (q (w 0x1661eb83630952 0x743d880230f81 0x1ecc3c887bb0006 0x7436e82a900b2) (w 0xc0058107141e 0x8e4e987908017 0x18c43d440638006 0x2841d081270f42)) (q (w 0x9406281710b26 0x18cc23f8be1003e 0x274c5ba80f715c6 0x12a45a3865f15b6) (w 0xaa41eb836308ae 0xc507801d0dba 0x1ea41228b56803f 0x1062012c7990f42))) (q (q (w 0x2b92034c2af119e 0x1a43d9408f919e 0x7c28782af004a 0x283c36e82a900b2) (w 0xc0058107003a 0x197c3b6400b8f76 0x23cc18687b0803f 0xa643da820b1266)) (q (w 0xba44b88741067a 0xe8c1fc87c302b6 0x197c2558a99183e 0x7c378800308ae) (w 0x2c92012c0030016 0x12ac3e488dd05aa 0x246177809080d3 0x7c01280690f21))))) (q (q (q (q (w 0x1ecc3dd80030016 0x291416c801a804b 0x93a00dc1611386 0x33341a0894d03d6) (w 0x6c06486eb1cbe 0x16c12f89c31722 0x58442c8805104e 0x1bac02d88228037)) (q (w 0x270c12780c90542 0x37043a08acd04e6 0x7c3dd81610036 0x6e012800b0006) (w 0x1ff2012c1610121 0x233c3dd4093919e 0x41c00e87c28153 0x259c05240ab8006))) (q (q (w 0x296001879700be 0x1ef205ec5990f49 0x1f0419a86a307ba 0x3dc44389bb041e) (w 0x29405e800300be 0xc053800b0f82 0x2b6c07b80ab17ce 0xfdc08380030cbe)) (q (w 0x2960838003014e 0x1ea2047c08f0985 0x23c3dd40ab97ce 0x29c00e80a513a6) (w 0x4d2047c1070006 0x10447b867d0aba 0x23c32d88d300b2 0x283c00e8c1f0936)))) (q (q (q (w 0x197c08380a70952 0x24202cc00308ae 0x17441dd408f82b6 0x1a0c35f891707ae) (w 0x2462ad86770e7e 0x3dc44684ab0575 0xc2c0018457110e 0x24436e840d014b)) (q (w 0x218c691855b0ad6 0x16456b84570cbe 0x1b1c16640918006 0x3264728090817b) (w 0x16400180bd0f85 0x3240488791119e 0x12ac2d140918f76 0xf5c05a800e8193))) (q (q (w 0x262c69183cd0312 0x121404884a7056a 0xc02c8ad708ae 0x8e00180230123) (w 0x8c0d3865f04b5 0xaac3d980590122 0x6a46aa40238122 0x1a0c136800f0123)) (q (w 0x15ac2bb8ca90cfa 0x348c0c4819d0ab6 0x16456b80230cb6 0x8e00184570cbe) (w 0x26ea02cc08f0f31 0x7c3e140b594f2 0x2c9a068c0030046 0x239c13680e1925e)))))) (q (q (q (q (q (w 0x126c2ae88f7114a 0x12a401088d3183e 0x196c00f84570cbe 0x6e00d807881d7) (w 0x8c00d80211e45 0x233c378401b8006 0x17240c2857311fe 0x7c20084f50cae)) (q (w 0x197c5a6800307ee 0x19f42f940ef8046 0x126c69c80f715b2 0x12a40108adb04aa) (w 0x6c3658b4d01de 0x8c00184570cbe 0x941a780788037 0x6c07580690de2))) (q (q (w 0xfdc011801f0802 0x233c0ab401b8006 0xc00f84010042 0x3c0c48a58804b) (w 0x12ac47e849f021a 0xc56b84570cbe 0x1fdc2d482a480d3 0x2b5c01186030d46)) (q (w 0x1262075c0030036 0x37044e187b50b52 0x3ac4b4897103d6 0x754034824500b2) (w 0x3440018ad70046 0x45458c40598036 0x156c05d80a5034a 0x20242d488111c42)))) (q (q (q (w 0x75400f80590fea 0xc00d8ad70046 0x69409f40598f76 0x1a6710855b0182) (w 0xc22b865b14b2 0x6c56b80590cbe 0x212a00dc0030046 0xa9403c40598156)) (q (w 0x9425d80ef0de2 0x180c351840107ee 0xc4e98023003e 0x1eea012c01b051a) (w 0x1204100830b1b82 0x38842c487c3075e 0x179c0ea8ad7034e 0x8c00f865f004a))) (q (q (w 0x39c001801b13a6 0x91c1f4401b8036 0x101c2f686b70cfe 0x1b2405384a701e6) (w 0x115c32f80230036 0x6dc661401b8006 0x282400d401f983e 0x8c254801e8047)) (q (w 0x6c00184570cbe 0x2b5c4a7801a803f 0x16200fc003003e 0x197c00e8adb01ee) (w 0x253c001801f13a6 0x233c031401d8036 0x763dd801f003a 0x7e3da85b30035))))) (q (q (q (q (w 0x7c56b80210a6d 0x6e001801d0036 0x12a424d81f70f85 0xc22b865f003e) (w 0x9b42ae80e0803b 0x23dc02088a511ce 0x2b5c4698c1f0936 0x196c22b865f0952)) (q (w 0xc00e8685003e 0x29c00f401b8036 0x26200dc0030036 0x12ac3c8401d862a) (w 0x19dc00b401f8006 0x115c3d887c30006 0x14bc29683d70006 0x1b1c00e40178036))) (q (q (w 0x115c33b8b810a0e 0x5e00f8016803b 0x7e3dd82451a49 0x14a428787b3023e) (w 0x2e043e140238036 0x14bc29683d70046 0x5e001801b002e 0x2f418a855d04e9)) (q (w 0x197c5c085070d8e 0xc00b87c308ae 0x6c297852d07ae 0x278c3578a10802f) (w 0x3234325826f144e 0x141c02184910926 0x194c297852d07ae 0x2b8c0788c8c8047)))) (q (w 0x2c0d3802317c2 0x141c1558043055e 0xc22b86531702 0x14bc29683d70a52) (w 0x2e00b87c30036 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2089172),(2,252559415088166876883751968787),(3,16108011748),(5,9408807819686376284200),(6,139103321989175),(8,15100207189),(9,1080990368701948057),(13,17114579159),(14,77078356025829638228517057),(15,8855446045266308309057),(16,132506520821961),(19,1013416031312281672),(20,16980287575),(21,76473450416678704055296052),(22,127008962437172),(23,29139474259987),(24,139103321989303),(25,314474553042879639991171342361),(28,47832446869511),(29,34088551882759),(30,2576175535504770962805170025103432),(31,314473646348316744244521140240),(32,8449577176790337634356),(36,9372085506265330876488),(37,69827377766487),(38,71335072380426778801750036),(39,138544975093785),(40,4686035998007196393489),(41,140203169316904),(43,130300651741281),(45,328793011515498503),(47,125908377215129),(48,38386973769907787465433108),(50,38386088290167302222250009),(51,4686035998006323879961),(52,5172623589183871732795129205260328),(53,50583239565331),(54,69219341839917901509468212),(55,391843407506776071),(57,110510113611816),(58,77380144799400225215291432),(59,143617668984422439949571260420),(60,126457260539968),(62,572024226576769071),(64,110510650499112),(65,110511187370024),(66,69217054195936639607873588),(67,2072663),(68,490925348289355796),(69,37936842579973),(71,8389402689),(72,9076838540038265430056),(73,8264961068877161603097),(74,572025875844210733),(75,74357940935334443680751763),(77,68727664771117),(78,9445872508951535780004),(79,270246217769164845),(80,62871743399174749788635270),(81,139646366220380),(83,123709488275657),(84,123153691353113),(86,5192923329040936266926642786893864),(88,73753182891143735751909401),(89,4685909891720541708343),(90,14646962521644497838084),(91,62128917159961),(92,9335065932723656401095),(93,1085494519158989007),(95,623994322433242836887278977048),(96,1085494519158644788),(97,2029380561430907093001),(100,8523395679382884524164),(101,14942277077601376845828),(103,504453191883726920),(109,382835107062423557),(115,12281348136),(116,3173222820734921252885),(118,8301994212603360124980),(122,563017579560869933),(127,1148550411634614491),(130,563017030140862524),(131,16108011720),(132,84023517582450822507331602),(133,688320655740154108318809391110),(135,1139537714687353033),(139,4686036000755102965813),(141,12952338456),(142,14363033724),(144,15101231191),(146,252569994295902161458660843524),(151,33854018585813373099032620),(155,9298113876332685008950),(157,9076811512392852299977),(158,4990007617582904262690735348285575),(160,3689740663647176556569),(161,71335072812815776356147252),(163,572025876515315765),(166,5192923329040936284947638702899240),(172,4612140935321771057205),(174,55531041890309),(175,2072790),(177,1148557006959288372),(178,34155733477834273908514848),(179,5132046386646576256515793407713441),(181,1144053407936053374),(189,123157516820505),(193,963886880704430134),(195,4888650045273899197649841059971124),(196,1040457422299242536),(197,125905692565556),(198,125905155432500),(199,774709854475821097),(200,1139534415212847257),(201,626470506440724837014913581108),(204,1139534415145738326),(205,8892371100951109099721),(206,125905154768936),(207,968383884336349225),(208,7933005259341841858662),(209,8523364146484884848772),(211,127005875298344),(213,69823509822540955416862784),(214,8449347444823514849340),(215,8892371079507343696007),(216,1040455773166428295),(217,819750800901324841),(220,138554572865660),(221,105565330513961),(222,2398355985748178935849),(229,1966153),(231,10268180532),(232,53332153114692),(233,628942456993733378521336307797),(235,5192928283521803781967649238949920),(236,792724804889280552),(240,74357940935341591244529716),(242,76775645023141755612676297),(247,9408879927316784029736),(249,572025875709927444),(255,628946084029577262529404018834),(258,77380661380308377942892584),(262,314474553042879642188718202902),(264,572013781216280623),(268,139104327958615),(269,4362510361),(271,138553901777020),(272,995399427202392084),(274,131954818678848),(275,2535578529251208416403032958664724),(276,136123747962921903470350786153729883258884),(277,38388006891179600975142974),(281,5152328795947258539200745335857193),(283,1013427578131185728),(289,8523413693779380682884),(290,123155503390753),(291,132503634845736),(292,8523427204579470811176),(294,1393949038025862095627276166012075340712001540),(296,1062975419294580776),(297,1499188),(299,132504104607784),(300,132503030603816),(301,9076622334260735811609),(308,123709488177236),(309,12550823988),(310,12013690932),(313,562985691240636436),(315,132506520821832),(321,1638503),(322,954868682508107837),(324,139102583701558),(327,1139543212379906244),(329,238718269719232517),(334,572025879736918069),(335,1085494518219399334),(337,16118613656752344856815572383827271700),(339,959370085729984564),(341,12953509928),(342,69823436044574059461533828),(343,12282175528),(344,1040457422434017446),(350,139103656788055),(351,105565331324969),(352,9445881507353623863456),(354,77380144799410672119767247),(356,9335088452919339302966),(357,139103657705574),(359,16980295892),(360,3726656680787848798228),(361,7933032307332046069895),(369,53332421566486),(373,572010483352526873),(376,69823436044575708728975496),(380,1139534414206214216),(381,139100906020916),(383,8892371100950303449128),(384,143617669242685874627529613333),(385,67076048461901),(388,76473450461726246140805320),(391,968391031631978620),(400,314462765019847561098163421208),(402,16980295893),(403,139103255052384),(404,8523364150336397279385),(406,1139537714687279268),(408,76473450434696950452895920),(409,572025876515356719),(417,571995401465826033167269027893),(420,309511305987302251089151295506),(421,25995041347460474903633926),(423,12952436776),(424,10268082216),(427,9408924972110761763009),(430,1139543212379906212),(431,8302016736099055485124),(434,8892362086603686486152),(441,8449577176787116400692),(442,77379997225455333127299232),(444,139654084493438),(447,68916926151808524284928198),(450,1031448572635545640),(451,628946084029577262529404018841),(452,4685936918815997894663),(459,74357461319994024589295751),(461,2576175524018721153735848651767828),(462,8449626716382547722292),(466,1031448024424554697),(467,247613700187312731283102154756),(469,802215372033894032627111985156),(470,77380587593332083373277377),(471,125357748912192),(472,8892371098751414640776),(476,77379554458557169306640404),(477,8707894651365021622478),(479,7859159749997756579892),(481,4381498184319708211448209474748469),(484,77380661425349872177651920),(487,224306412503116),(488,684615318920396824),(489,1139494275454263349),(493,33551454891329966674599942),(495,53330676531248),(496,68723436593172),(501,9445872500154771898583),(502,47834259382294),(504,1040455223679312073),(505,1040457421293019176),(507,126458871324768),(509,4612122915423690072104),(511,8523395679382079217814),(513,9076883578784056729640),(514,1139534415010627648),(527,8892344075503443386521),(532,1139528367697559616),(533,123708011151415),(536,74356907868122318575288452),(537,373889023844109959390608637956),(542,76472860093845647872565441),(545,14646962521644095184916),(551,53332018651161),(554,51682885181459),(560,116551789518869),(563,8449171789044414685237),(570,2089303610390326816050881071562756),(577,2576175530365655480172649411510297),(583,33853944789817235360546820),(590,999917878962077846),(593,1013428127551529110),(611,572025878663061551),(613,8302016736648811298949),(618,76473634929166983102111922),(622,463922444504588310),(631,628947897159993720095716720790),(634,15436906696),(648,42207978933214619936874996261181513734),(653,69823768090473734640025733),(654,4686036001306805198930),(655,3542202753600629358668),(658,279803768539697356875224891396),(667,15436906537),(673,436900846203641888),(684,1013430326977044532),(688,454917993894682649),(695,68723168157721),(701,172880058922299996417120099891054009958404),(703,8892303538159263228040),(709,1026890542418370613),(711,454893802491289620),(712,77077913344508114606137545),(713,1135030266232520913),(717,17593863946245),(728,1148550411634647175),(735,8523409190181431484552),(743,69219305198682468769243342),(749,9408974517204422500559),(756,7859254340435821404293),(760,1638441),(765,76775645059170552631640265),(766,391851654649405462),(785,131956697727040),(789,9335137992517187469517),(812,16443547700),(813,16443416628),(826,19647332212725034982252566),(832,38388006963242141405921340),(833,75566940564456010818404530),(848,382838957366747161),(850,4685972942113311342617),(854,38387453493360987906490416),(857,563017027993190445),(877,51130982113313),(879,213856219611140),(881,216055242866692),(882,218254266122244),(884,213858904293420),(889,436896997912944672),(890,3186967),(898,3350821),(900,30829748429675369062522886),(901,30829305680793252013326340),(904,217707194990636),(905,222657145061452),(920,3318085),(921,1062976521022120100),(927,139103053717710),(929,563012082338439193),(930,1099005318040944749),(933,572017630178107414),(935,140202833862860),(936,8892371098750474723463),(939,1085494518890586238),(940,15302459433),(946,9408924972111030395086),(951,18135842856281025699545094),(957,572010483352567863),(960,8523364153085175996551),(965,35737819324452),(967,436896996301938708),(970,563017030140936269),(1004,1787975784867209222),(1007,68723168157716),(1016,14295203927),(1017,21104030036373592066880364656596762696),(1064,2398351474449956642822),(1073,131954818596918),(1076,69826370822199),(1077,382835107532316694),(1078,69827377741886),(1079,51682885672982),(1081,314470925601283958557255327788),(1083,139100905914420),(1085,391843406298685460),(1093,74357719596934553090506952),(1095,69827377725500),(1099,32989040255001),(1102,8744711522236567945300),(1103,8117540287063797563444),(1105,12885696545),(1106,117107988676660),(1109,9335065929424986906676),(1116,977365238222078024),(1118,571992889958408224),(1120,1638513),(1122,559606929959856526646206447656),(1123,8523368657784919367830),(1124,69827377872990),(1125,30240126828564),(1127,68725986730009),(1129,968391031362986036),(1130,69827377872958),(1133,4686035998007800373303),(1134,990910129816936500),(1138,12953264168),(1143,1884201),(1147,968384434159108228),(1150,8523368657784918974599),(1157,131956697399320),(1158,571992890495336480),(1160,9297843613625530097688),(1161,9372080965826292457557),(1162,69825498669118),(1167,73752518749803148616515732),(1169,1031448572971753524),(1170,1966280),(1173,69827377766453),(1174,454896551270359060),(1175,74357940935342691024519315),(1177,563003284903239712),(1178,247720521171632135),(1179,571992890495352870),(1187,2140029502323630850052),(1189,9445872508950931791924),(1190,32989040255012),(1191,16107765801),(1193,1139537709519003701),(1198,69827377856604),(1199,571992890495377446),(1202,117108257234996),(1207,972894630654926900),(1209,4685909891719534927897),(1210,454914145604223049),(1211,1884273),(1212,67626139820052),(1215,563000535318700052),(1219,563017029335531597),(1223,382836208453320729),(1229,563000536661000252),(1231,382835108740366361),(1233,38388006891177951707627582),(1237,572010484829167686),(1239,122602056810528),(1245,30240126844950),(1249,247727118711201797),(1252,77380144799408472895103136),(1254,53332153114644),(1256,38385424153325907137044505),(1259,238718270792998917),(1262,74357239914028594380767382),(1269,972895730301067411),(1271,68723033800729),(1273,9335151512112028197038),(1277,69218973125758446107918388),(1280,69827377668149),(1281,563017031214735420),(1284,15436677161),(1285,9445872513900143747260),(1289,314466089750377500406322790441),(1295,16107995177),(1296,292764215503224854),(1301,8892344072204908544136),(1305,414377898519330841),(1310,1135033556780195901),(1311,1144038014773264510),(1312,222105711386670),(1314,32989040254996),(1315,117108257235078),(1320,139654084722814),(1321,131956697645110),(1322,15101247700),(1323,1638501),(1324,1867976),(1325,15302459505),(1326,125357748830262),(1329,117112149426308),(1332,8449622214436684669076),(1333,1026935627428962436),(1335,138553902006396),(1338,633902075796053849198806286529),(1339,9408924972110761762992),(1340,1787959290313760772),(1342,32989308690452),(1345,3173083187703512612868),(1347,212944427136656475319624056836),(1352,53332421550148),(1353,69825498669088),(1355,103910358917182),(1356,9076798001594171441305),(1359,391851654649405465),(1361,8522967767039405907993),(1369,69822679752751),(1370,77077913371533560258347208),(1375,572025879736918076),(1377,9335043411426850447508),(1378,68725651284027),(1379,8389361723),(1382,126457260458038),(1387,1040453574143418569),(1388,981902929958609095),(1391,572024230267854903),(1400,9482446177196128600118),(1401,27203708975691972105781252),(1402,69825297080375),(1404,1148550411634647238),(1409,1071983720276877513),(1414,572024229395554336),(1416,108312969494662),(1421,1040449725718405270),(1427,623995532539951399431013286036),(1432,33853944789827131569438764),(1433,139653010940109),(1434,1867817),(1441,30830818381368988665061396),(1445,9335151509363249086651),(1447,1148550411634450625),(1449,9445872508951535780027),(1450,139653413634174),(1451,68725987065888),(1452,1824027674583752780),(1454,8523287566048020906046),(1460,68916741666347340694356100),(1470,8523395679932774531204),(1472,1148557009375371469),(1475,1067478469435760772),(1478,8522967772538641825847),(1482,2089231806845254059076751080964100),(1487,123709890928846),(1489,33853944789819433645621292),(1491,8523395679932775022742),(1493,1013431426824708302),(1494,76473782561672966145056988),(1496,9445872513900143747292),(1506,1099008066954502308),(1514,9445818463006959935664),(1518,391858252256043033),(1519,8322211925),(1523,53329870921750),(1527,77380144799411771899830473),(1529,9076883578784056991945),(1531,9445881521099398504670),(1535,35737685082132),(1536,53332018733109),(1537,46733606707253),(1544,1040455772226904199),(1549,9002984002601856114836),(1558,35737819324436),(1559,1139528917520589001),(1561,7969961826475842797703),(1565,35738289143833),(1575,571992890830938160),(1583,571992890495352854),(1584,571992890495377430),(1587,1040449724912705683),(1589,1099008066954502340),(1594,8523368653936427344008),(1609,1035911484024823841),(1612,9335178535360133562461),(1613,562985691710398496),(1614,71637267500358471861739718),(1620,1031444175731146949),(1622,1819489987276906528),(1628,123709689569481),(1629,16108011593),(1632,563017029805056045),(1640,35735805804564),(1648,1842001386330562566),(1664,1139543211977056432),(1667,391843405828882440),(1670,139103322218702),(1675,31133160660864922755940356),(1681,16107995336),(1683,9664471073),(1684,1139534415213011140),(1687,1139534415213011077),(1689,30830486416546749686530052),(1693,64685390401004481809137736),(1697,53331481927712),(1698,51682885427219),(1704,571987392802971689),(1709,8389304373),(1714,391847256133115929),(1719,1108016365720846471),(1720,382835107062530056),(1723,139101174472756),(1724,391843405828792327),(1729,959350843269759108),(1739,436884902143983641),(1743,69827377856572),(1745,382843355748802585),(1746,454910297112125460),(1751,549493033964593171),(1753,572024229798355023),(1755,68010268698601747599925408),(1764,91813382119477),(1766,391835709247488007),(1778,68726725025851),(1793,100061396803607),(1794,382836208453361669),(1795,12953264180),(1799,37782363340203724858834988),(1803,1157564208629153856),(1805,1139536614974324900),(1807,46732935602212),(1819,9335137994716412084388),(1820,68726724984883),(1822,391858251249393671),(1849,562985691710447648),(1862,3136266277794537988117),(1868,1157557610485874752),(1873,2361467000100808409132),(1876,722987208043732520057752944644),(1892,1085493418036633764),(1902,42540184490400455946929042787837460656),(1920,19647295310230786880356356),(1921,382843355815747604),(1931,1139543212245663908),(1936,139654083887145),(1937,1884388),(1938,131956697989216),(1940,125354526449688),(1941,1867889),(1943,35187862077464),(1971,126458870366249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2725234 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2e04294850f003d 0x6c297852d07ae 0x141c46e87b30006 0x14bc29683d702c6) (w 0x2c3e180030036 0x5e04787ba8017 0x2c3d9801b0a52 0x1eea011c11b003f)) (q (w 0x8a012c01b0a52 0x2e0058025119e 0x115c25589651835 0xd3c00f40238cb6) (w 0x143c5ab400b8016 0x16cc005401f8036 0xc0f78012804b 0x4e01287b50f22))) (q (q (w 0x1ed2021c0830afd 0x12ac0218059804a 0x6c297852d07ae 0x4e00987910006) (w 0x314496836f1041 0x141c1738c1b08f2 0xc3c40488270ca6 0x14bc29683d708ae)) (q (w 0xc25580250036 0x17a40074063803e 0x115c47e8c670652 0x2fa04cc3630956) (w 0x4c031879b185e 0x14bc29683d7004a 0x3ca2052c0030036 0xc012879b0042)))) (q (q (q (w 0x18e0098063014a 0x4c04c859710b1 0x94413805f10a6 0xf5c03184ab003a) (w 0xc00d852f0a5a 0x2d3c3e0401d803e 0x742d085af0f4a 0x14b41eb801300c6)) (q (w 0x360a009c01b0a5e 0x125c0508139011a 0x1fc21c83c1072a 0x12ac02c83631a4e) (w 0x14bc29683d70006 0x4c3c8814f0036 0x23dc2c9813c8027 0x306c4b7889f114a))) (q (q (w 0x12a44698c2f06c6 0x196c011879b003b 0xc22b865f0026 0x14bc29683d70a52) (w 0x30bc02780250036 0x14bc29683d700b2 0x162009c0030036 0x197c009865b003a)) (q (w 0xf5c294800308ae 0x1eec00d852f0a5a 0x1f14009c01b0a52 0x11bc04586e28037) (w 0xec08480e90dee 0x1ec200ec06b04be 0x8e3c8801f855e 0xeb2012c2ab0f65))))) (q (q (q (q (w 0x16b43fa880515e2 0x29744318acd0126 0x300401180250fee 0x5cc70d40238a76) (w 0x11bc46581b906a6 0x156c27580e31ab6 0x87a027c1071a46 0x38c6ad804d0b8a)) (q (w 0x387a026c4f509d6 0x29643e1835d02e6 0x24ac12f804f009a 0x8e3db80230036) (w 0xc4c0de803b1e01 0xf841cd404d9aa2 0x156c2e280b0809f 0xfac16283d680b3))) (q (q (w 0x205a031c6cf0c56 0x202c03fc80f09d2 0x24e488879c811b 0x173a04cc913106d) (w 0x1eda050c5230a4e 0x13dc3ce40a589ee 0xb8417987108157 0x18b44eb848e817b)) (q (w 0x374235846f0d0e 0x277205fc0dd12f2 0x18a068c4ad0946 0x38625385030142) (w 0xfac6808ad90661 0xdfa071c4ad0d9e 0xe4c28d40b98172 0x33406f8a8681d7)))) (q (q (q (w 0x1ec11940df84be 0x282077c3651d92 0x1dea050c5271756 0x16dc39940f185ce) (w 0x156c0d3858881e7 0x266c0ac824c81f7 0x13a44bf80e505d2 0x41e36682c08207)) (q (w 0x345a03ac6d500e9 0x4044b9829305c6 0x42628b845504be 0x1dba086c51709b9) (w 0x3cc6cf41158666 0x1860aa806081e7 0x2d638887090169 0x2acc08cc03b0e11))) (q (q (w 0x584189895f121a 0x177c28c86a68237 0x3ee33280fa8247 0x4c606a8f031b45) (w 0x2032099c2cb10b1 0x3e402641358332 0xf8403b404d98c2 0x4e6202883480ef)) (q (w 0x201a09ac1351081 0x1f0a09ec00d0062 0x1ccc3ff413f87a6 0x50440941459002) (w 0x1ccc0a088108297 0x280c34485b70296 0x9f4140862702e6 0x38e413e414185ea)))))) (q (q (q (q (q (w 0x55e3128da48297 0x3a8c436812f11a9 0x35403087ba82b3 0x20b4011882a80c3) (w 0x18603087b082c7 0x20f20b7c01b0f71 0x31aa0b8c85b0026 0xd7413881b11622)) (q (w 0xebc26a855b0b8a 0x194c33183a90356 0xaac3e1829f04b6 0x1efc3318061034e) (w 0x162030c7b90396 0x212c42280598ca2 0x210402c883a82eb 0x1840b181750046))) (q (q (w 0x72c3df85a90752 0x188433d824680c3 0x3845c38a6b175a 0x1b3c69485031a5e) (w 0x1f0c1d487b90ca6 0x1b3c184814c82fb 0x16a41d487bd029b 0x1efc030817d0f86)) (q (w 0x103c57c40618396 0x1b0c41d8bf7156a 0x5f63e280130cee 0x5f4430800b1081) (w 0x2102005c5a90752 0x5c20bec8610026 0x4fc0e580610016 0x943d8856f0b66)))) (q (q (q (w 0x7cc1f081588017 0x86c2d9800a80c3 0x2064009880c8017 0x129c281806282b3) (w 0x60616c8a7c80c7 0x52a0c2c2891009 0x2a044c2f30112 0x150c389400b8b3e)) (q (w 0x65e6a18a9316b2 0x232a005c00b0f21 0x65a0ccca4503e2 0x13fc4f9419782b6) (w 0x156c2e284030776 0xeb432986630176 0x27c62741a58da2 0x2c0c3ff409f85ca))) (q (q (w 0x69e3fb88010ff6 0x1e0c3c48b030f0d 0x5408541a98efe 0x9f40bf82630002) (w 0x214a000c0d50502 0x9f200ac8450062 0x1eea085c26105be 0x4d441c40318062)) (q (w 0x5fe09c882c826b 0x4d4009813d1099 0x4644af413d82fa 0x32e42df41198626) (w 0x208442281ab87e2 0x6c60d380fb1076 0x6a407d80811041 0x1fda040c1a70362))))) (q (q (q (q (w 0x2f9a07dc8090556 0x1243d941a781ee 0xaac3fe41a98f62 0x136c56141b1901e) (w 0x143c0938541018a 0x6d658d8ad701ee 0x217a0dbc0a70f75 0x21ca0dec83f0026)) (q (w 0x11b423784e70a7a 0x49404589c31522 0x3416441c181ba 0x76418c8dc88387) (w 0xbc05782a2838b 0xd406d8a8304c6 0x71e0d38b1a805f 0x71c2d281c10f6d))) (q (q (w 0xe4c1f987b08383 0x188c1558a528393 0x180c3da81c10392 0x209c0d28a588383) (w 0x95c0e241c99012 0x202c0b98055016a 0x232c4e1812d01fa 0x5540858be7089e)) (q (w 0x16440541c581aa 0x1243fc4059834a 0x1ac54141cb9016 0x4b401a84eb01b6) (w 0x73606a815517ce 0x4c0e381c50396 0x1f040e487c30f82 0x7063df800b0382)))) (q (q (q (w 0x46e08d82d9112d 0x4b20dac1b50f85 0x58406e886b005e 0x46c3da81b50f6e) (w 0x1efc00581c102c2 0x22c78189c2805f 0x5fc06e86a1024a 0x27ac0ff411b836e)) (q (w 0x29c25487fd1e4a 0x294a092c3930026 0xee200ac623002a 0xfcc46287fd0da6) (w 0x542ad8b030bf6 0x46c092817f01ba 0xe4c00986030b4a 0x3440840158f6a))) (q (q (w 0x3f405a411b82ea 0x1f40858149024e 0x1594236846f0c4a 0x1a844c7811b02ba) (w 0x6dc0bf805901ba 0xcc412b87b280b3 0x543e080590362 0x231a00ac7b50726)) (q (w 0x1542258d7101ee 0x3741a985bf08da 0xfc40bf835f1972 0x5442584ad014e) (w 0x2d7200ac7b50726 0x257c1a181950a1e 0x86c00a40598626 0x5bc00587bf005e))))))) (q (q (q (q (q (q (w 0x1ed200ac13f0f72 0x3540cc402f8016 0x1ec200ac0150237 0x12a4094805505e2) (w 0x1ec202acb1b01ee 0x5600a821b004a 0x9609989530f71 0x70c0968155108d)) (q (w 0x1344e88813037e 0x5c406a88cb02ee 0x275c0264125890a 0x69c0db404d84be) (w 0x15ec5f341299636 0x163c12f89d70216 0x274209fc8cb126a 0x4fa0aec2b1032a))) (q (q (w 0x211209fc12908c2 0x163c0ae8811001a 0x4fc0bf80dd131e 0xbc00a81250252) (w 0x12140b78015009a 0x16bc0e5400d8236 0x1360098485039a 0x1ffc0b983530659)) (q (w 0x3741688a3308de 0x136005804c8237 0x15540878167143d 0x136c1dc8cb9087a) (w 0x46c25686d307e2 0x46e06e87f50ffa 0x5fc08d80310f65 0x5410d8129009a)))) (q (q (q (w 0x3600687bf005e 0x563ff80491021 0x1f0c012800d0f85 0x26ec0618d06801b) (w 0x270c4a340258202 0x42c0cc80fd01f2 0x84406a8be702aa 0x32017c16f04be)) (q (w 0xbc00981a90b32 0x21c3dc800b001a 0x2f7c40d402f8436 0xc0b54031903a) (w 0x202417c881e8093 0x2e52061c1b7009b 0x4c40a4808b00d6 0x1c44350825f0886))) (q (q (w 0x66410880dd0216 0x30c0bf80dd04be 0xe9c754899e8117 0x8845d840f981ba) (w 0x171405886431416 0x1f0400a8e170ca2 0x5606e85950b32 0x1cc406580af0755)) (q (w 0x3e437e87030dbe 0x22c00a40af81ba 0x56061817f0d46 0x4d400880290271) (w 0x5600a808b864e 0x121400a813d02b1 0x2c017821b0116 0xd4057400d801a))))) (q (q (q (q (w 0x374093812d01b6 0x3600687c2802b 0x1dc53c80371375 0x291405e83e1016a) (w 0xde02a87b8805f 0x20da02ac8cf0019 0x137c447408b8006 0x338437283cf017a)) (q (w 0x1e54084804f01b2 0x145c033845510da 0x19ac1c48db3098e 0x2be07a8cc080cf) (w 0x1ed2017c07d005d 0xde00587bf006e 0x22433589c3005d 0x2a0c1318dae805f))) (q (q (w 0x1edc00a80db0ac2 0x4b401a802f006e 0x5bc006866b024e 0x2043df40158016) (w 0x147c10383f90bfe 0x139446a88c9009e 0x367c44786050b76 0xbd42d2856f02a2)) (q (w 0x34301816f0d46 0xbe00a800b00aa 0x1d8c37a87050001 0x36da000c5c30eba) (w 0x143c07d81b1087e 0x13944d182171192 0x223c03083e509b6 0x5bc17a856f1b3e)))) (q (q (q (w 0x53c01787b90f82 0x2c02a800d002a 0x1eec13487b8802b 0x37402a800b0f6a) (w 0x16540004015802a 0x1f7c4478d9f09f2 0x5bc2cc808905ea 0x6006801501aa)) (q (w 0x60a00ac2ab0289 0x16dc0b980150556 0xbc0a08236805f 0xbd44f78d9f157e) (w 0xbe3dd8b43090a 0x5cc2db85b90029 0x1ecc17a89ef0296 0xbc0d880110116))) (q (q (w 0x9c3d840159686 0x2d0c3dd802f8f66 0x3400580d5002a 0x6c2000c00100aa) (w 0x42b78599005e 0x602a800d0016 0x200ac3931db9 0x29c3dc40018436)) (q (w 0x16442ed8b9e806b 0xc3e240378042 0x2c01a87b4809f 0x5e42d78226806b) (w 0x13cc04482810666 0x1edc17480dd12fe 0x16bc005802e80ab 0x34000803500aa)))))) (q (q (q (q (q (w 0x1dc0df89d0805f 0xbc702807d131e 0x19ac3db80dd0112 0xbe0068001006a) (w 0x16bc3e080211669 0x13a404480be806b 0x16bc2d587b701ba 0x2c00080350f76)) (q (w 0x2c3da802f001a 0xd61748114805f 0x843ff80271021 0x16bc2d5821b0f82) (w 0x25418b8300804f 0x9c6b280251aa2 0x37340448034804f 0x1ed40138120806b))) (q (q (w 0x2c0068001005e 0x131c0338060804f 0x35401280350f76 0x3401780270b5e) (w 0x9e0b780258002 0x1f02017c17913dd 0x22c01787bd0042 0x9401387b50022)) (q (w 0x2e005800d0002 0x2a400585af0001 0x5b2000c791001a 0xd5c53b82c104b2) (w 0x113428e400b8d92 0x965ef83d0801b 0x7940ff845f0275 0x2013c4ad0cc6)))) (q (q (q (w 0xec43dd402f855e 0xd600080830f72 0xfc405384cb16d1 0xd441f88490726) (w 0x41d480831172 0x1ee201ac7bf14b2 0x3ca02ac0010492 0x97c174827b02e6)) (q (w 0x19e472800080c3 0x25a03bc3c917ed 0x23f4523800f14d2 0x62417f845703ce) (w 0x100c05d84af0cae 0x2040c6630ab6 0x45c3d94089803e 0x2243e2800111ca))) (q (q (w 0x148c05040978026 0x1ee2050c1890192 0x300c41a4097812e 0x23940a68817100a) (w 0x21a2040c0010102 0x65428885890bba 0xc4c04f895f0076 0x200c42e8191102a)) (q (w 0x156c0008081037a 0x1e2a040c6630026 0x6941ae880f02e6 0x20442487fd1096) (w 0xbc02a87b9012e 0x6aa01ac7bf006a 0x296c792883b0106 0x1562d286030002))))) (q (q (q (q (w 0x28440d8c0310c5 0x41248603103e 0x28040dc40818b5a 0x28440d8081009a) (w 0x4c1248379103e 0x180c01780550f72 0x1efc00080350b5a 0x47c06f8bfe806b)) (q (w 0xc4c01d825f0002 0x10bc295807680ab 0x7a4002822880ef 0x5cc00c87330bb2) (w 0x29140628a69129a 0x12d42af868505d2 0x1f0a002c25f0002 0x20601a8029022e))) (q (q (w 0x296400080750f65 0x1f0404487bb0102 0xd43dd80110f6e 0x1ef414e87c28103) (w 0x1edc04080350052 0x20601a87bb0022 0x27241e4814f03ad 0x179c2ed83d70876)) (q (w 0x201c07f86c90cba 0x404584b5005e 0x1d5c1eb40978f82 0x20c5158043071e) (w 0x4008808b096a 0x18d4324891e8143 0x176c139888b018a 0x1f0c07f865d0bce)))) (q (q (q (w 0x12d424280a10f8a 0x2040458029012e 0xd400087bb0022 0x31461640978f82) (w 0x25e79580968143 0x1eca053c0671031 0x2a605386c9040a 0x348c3118169020d)) (q (w 0x22c058c00114a2 0x2c205ac7bb0022 0x20404580970152 0x20601a87bb0022) (w 0xbc3d880610f85 0xbe04080350052 0xbe01780670f65 0x18636480770ec9))) (q (q (w 0xbc04480050f8a 0xa43e187bb0102 0x1840534005806a 0x2394000805f044a) (w 0x43dd802f000a 0x1eec00887b70102 0x1d3c01b4005806a 0x1efa017c4b50086)) (q (w 0xd61fd8005800a 0x15f401480378f86 0x2e9a021c16f0112 0x1203bc4ab08ae) (w 0x10c044857d01e2 0x10e00088e50f66 0x2022040c3fb0f85 0x22646d880b0166)))))))) (q (q (q (q (q (q (q (w 0x1134233897503a5 0x20dc04c88191052 0xa34001853b0112 0x15f400287b90d0a) (w 0x55c41d40898086 0x5cc08c835d00fa 0x58c1a583210302 0xc4c04f8b8d0076)) (q (w 0x1f0c018842902d6 0xc000811f0112 0x10c2be80050a76 0x1f62d682188077) (w 0xc403e85ad107d 0x10c01d80890f86 0x20dc08188188077 0xf203ec25f0006))) (q (q (w 0x203422680cf0606 0x1f433581171016 0x20642338a5080fb 0x34ca044c003106e) (w 0x27340358e3d01ca 0x234406844d1356 0x19ac08b81231016 0x1a1403e86030112)) (q (w 0x84c356406b8a76 0x6040ec8119045a 0xc84074801d02e6 0x24dc5c681951056) (w 0x10a40b58313013e 0xea4041806b0f86 0x14000811f0076 0x97c02180030afa)))) (q (q (q (w 0x1eca01dc01b003b 0x74011839300b2 0xec2be80050086 0x21ba00ec00111ca) (w 0x26ac28b89cd1d1a 0x7a01dc7f90047 0x87a00ec001003a 0x7e014801d07f6)) (q (w 0x7c002c2830009 0x2b14219401f8f72 0x53c36d83c3015e 0x2914066828d0002) (w 0x7ac23a404385d2 0x33402183411936 0x284522894d0032 0xba400084b704be))) (q (q (w 0x7c01480370f66 0x2d200cc0290f86 0x7c02f87bb00ea 0x20400c83350002) (w 0x2b3200cc7b90052 0x6400e8001055e 0x2d5401780068033 0xa400e808f0f76)) (q (w 0x1ecc000801900be 0x1ee400088e50fe2 0x741fd8acc800f 0x1601487c3000a) (w 0x1ec400381470f65 0x7e1fd87b08033 0x1eec03a858b0f81 0x17c0038019003e))))) (q (q (q (q (w 0xa43e18001000a 0x163dc8001055e 0x1f12003c0870f85 0x6600e800500a6) (w 0x7600e80351001 0x741fd800d0ff1 0x3600c80050a2e 0x1400681210f75)) (q (w 0x41578005023a 0x3600d80058f72 0x121400680550f65 0xabc03387b1000a) (w 0x1140cf40058002 0x14000804700e2 0x13bc33187be801b 0xe5424e83c70812))) (q (q (w 0x44400285a10026 0x13ba00cc00d0002 0x1d64331839f0176 0x1400c894f1412) (w 0x6600081110026 0x761e2836d0f79 0x1684000807b0341 0x1ec0d1401f800a)) (q (w 0xd60dd8004805f 0x1201bc0eb0345 0x1024277404391de 0x10c1c983ff078e) (w 0x4c0008019003e 0x360068c328033 0xdc29b80ef10ad 0x16bc00980d1001a)))) (q (q (q (w 0x44c33380050b42 0x44c33380190002 0xd400285f10002 0x3425887b4801b) (w 0x3600285b30002 0x10541698b0306f5 0x1e045be84ef1666 0x198c25880090222)) (q (w 0xbc00e40098726 0x319c1c98009001e 0x425880130086 0xda00cc0050b56) (w 0x149c1ba8a750ea2 0x5a420f86d5087e 0x16bc3e080190962 0x3400980050002))) (q (q (w 0x3600285b30f6a 0x1ee200cc7f10f71 0x17c3de401d801a 0x3408e401f8f6a) (w 0xd62d9801e805f 0x600280010b56 0x1f643db402f805e 0x351457a83490e22)) (q (w 0x354428b825f00de 0x4002803b012a 0xc3e2802f003a 0x29543dd402f8002) (w 0xbe000800d005e 0x19ac4c3803d0f75 0x20a42268011019e 0x16cc018881d1036)))))) (q (q (q (q (q (w 0xc00285a10b5e 0x1a7a018c00d0002 0x7f41388679125e 0xdb40c78b1107ae) (w 0x2274147835d17e6 0x16ac2d78bdf0432 0x43e1810f0ca2 0xbc2ad8c110cca)) (q (w 0x168400681330062 0x1eda018c01d000a 0x123c05140378002 0x27340e880af01ca) (w 0x16cc00e803709d2 0xc00285ab0b5e 0x72018c0310002 0x401887bb0242))) (q (q (w 0x4401187ba803b 0x74417883b10aa 0x4001802f051a 0x6002800d0b56) (w 0x2904509400586a2 0x108445e8a93032e 0x136c0ad801f0a8a 0x1f0c46e873f07f2)) (q (w 0x1ecc00987c50002 0x4703855f000a 0xe64218400d9ece 0x32009c66311fa) (w 0x1cfc00980051156 0x115c1b987c311ba 0x3600c80010956 0x32a40f3800103c1)))) (q (q (q (w 0x30405d8403070a 0x432c86630ab6 0x62453180688027 0x42d8865d0cb2) (w 0xc4c0a98064803b 0x8e000834e803f 0x12a41ca80730789 0xbe00083690082)) (q (w 0x1a0a018c477077d 0xde13682a70d1e 0x1a7a01dc02f0f69 0xcf2018c0010062) (w 0x3843d98313048a 0x192c0188d7705ae 0x17141288f170c86 0x5bc0008659033a))) (q (q (w 0x401b40318052 0xdc048839c806f 0x32ec331855b0e66 0xc40008457033a) (w 0x363e1800d0076 0x1ec4018c00101cd 0x363e18325001a 0x12a4331855b072d)) (q (w 0x253c42b83690082 0x9dc00085af0b42 0x6400685b3001a 0x40ce8e36801b) (w 0x417d8b528033 0x12cc65c89fa806f 0xee0008369074a 0xd6002855f0069))))) (q (q (q (q (w 0x1e4201ec001039d 0x39cc01f4035806a 0x365c0b086b300a2 0x209201fc66b0626) (w 0x10613b883f005e 0x166469d802f1249 0x104301819d0abe 0xfc3d9402f8002)) (q (w 0x41a78035001a 0x343358db3007f 0x324c58640418f76 0xd408f8013007e) (w 0xfe020800d0cd6 0xfc17580231029 0x4c424403f806a 0x4e020803f108e))) (q (q (w 0x20e441e80570e65 0x340ce80410026 0x32009c16f0002 0x4c01787bb0e86) (w 0x4340194013806a 0xbe00687bb0202 0x2bca019c2770f81 0x34c49986f300b6)) (q (w 0xb8c01981550f1e 0xd40098101001a 0x212400e83f6807f 0xd4017803f109a) (w 0x35e4292401d8026 0x1e3c069812b018e 0x4c0808155016e 0x4e3dd801d006a)))) (q (q (q (w 0xbbc61d831302dd 0x8c01a87b3001a 0x9dc01d8824803b 0x9941c183da805f) (w 0x317c2fe86b3052e 0x19ac2cf831315be 0x1843df403f8202 0xbc01f859f0f8a)) (q (w 0x6bc0f3403f801a 0x52443d4041848e 0x10413583bf018a 0x367c16b82a7001e) (w 0x2a8c2db830b12ba 0x204c399818905fe 0x40ce800d0b3e 0x20640308078801b))) (q (q (w 0xea4011803f001a 0xd400e87c1005e 0xec3da400d8026 0x36009800d0b5a) (w 0x342d785b30065 0x8442b400d8f62 0xc42d785a11412 0x36000800d005a)) (q (w 0x432c8c990285 0x171478b8643152e 0x76042895c8027 0x1f0c0498021835a) (w 0xc3d583130026 0x341a887970f3a 0x1e42009c001033a 0x592017c00106a2))))))) (q (q (q (q (q (q (w 0x82019c82502b6 0x2400740218002 0x42ad8c671246 0x3e04787c28013) (w 0x2629d800911dd 0xd60ad81971959 0x2201dcb4b03cd 0x2822004c00d0006)) (q (w 0x42e28659178a 0x17ac43b803a807f 0x62c50483090326 0x196400785c5007e) (w 0xbc0008009001a 0x23ba004c7910f72 0x3400184b1070e 0x1ee4004802f0f22))) (q (q (w 0xfe00687b68077 0x245401f80350065 0x24017803b0626 0x412004c7b102de) (w 0x34405808d003a 0x76000866b0a76 0x263c880090079 0xc4c2d08b8d0579)) (q (w 0x1fca019c8db0f86 0x113433585b3019e 0x1fe40c28289026e 0x1214006855f0066) (w 0x12400740338c06 0x3424280130066 0x8f41ef400f8012 0x236c18987c30432)))) (q (q (q (w 0xce2d788028027 0x1401980131e41 0x340018009001e 0x1eac46d8024801f) (w 0x34001800f0f2e 0x67400e400f8012 0xc40c84850852 0x34703880b17be)) (q (w 0xd4c3a240138002 0x1684234895d1026 0xc40c86590026 0x202c03f8bdf089a) (w 0x121470384290a76 0x243c88001001a 0x340274009801e 0x24227803e801f))) (q (q (w 0x403640098f62 0x341a8879c8027 0x57a00ec5a10002 0xdc0f385eb0326) (w 0x30400687c30d9e 0xa1434040258002 0x741898831004a 0x20b4703880b0116)) (q (w 0x24006879d1066 0x10bc056401d8002 0x1e8436780191a1a 0xce0008009000a) (w 0x196201ac0010cb5 0x40c640378002 0xf60008f2e8077 0x252a020c00111b9))))) (q (q (q (q (w 0x401640438002 0x1160008186805b 0x1562023c00101d9 0x44b240498002) (w 0xae000802a809f 0x381a028c0010339 0x412940538002 0x600080ac80ab)) (q (w 0x1f0c01980050f4d 0x2cc46f240338b42 0x8427984e31c1e 0x23542f185e10d66) (w 0xc3d5866b0abe 0x1eac0288313001a 0xcc002800d0006 0x1eea019c03d003a))) (q (q (w 0x1684019403d8012 0x9601287be8067 0x235416e82ed025d 0x1a0202bc68110da) (w 0x1661898685147a 0x35bc02b82070365 0x198c46a85dd0b12 0x1418980590ab6)) (q (w 0x5bc019803d004a 0x1ecc01e801d0022 0x7400887b900a6 0xc645d14053807a) (w 0xddc2ee83d911aa 0x16dc01d8c6b008a 0x2b1c4ae80130136 0x1e7c335819b0156)))) (q (q (q (w 0x156c03080110f56 0x157c01280530f4a 0xcc00e800d006e 0x2009c7c1007a) (w 0x1b3c00c8d0d085e 0x2740158d0c8003 0x10fc3e186cf0032 0xb5c61d401980a2)) (q (w 0x14441386cf013a 0x5f41898019003e 0xf40008013090a 0x1edc11580208033) (w 0x261898009001a 0x6c00c8051090a 0x47c19a82be8033 0xb3a00cc0130032))) (q (q (w 0x54c241401b801a 0x1edc008800900a2 0x6c3e1866b0d66 0x340018a3f0626) (w 0x2600c8013007a 0x144010800d0149 0xf400087c3007e 0x401181588003)) (q (w 0xafa000c4850012 0x29d2008c11f0856 0x257406b85b70772 0x6621f86d509ee) (w 0x3400187b70f66 0xf4008816f0336 0x4c00084850012 0x2952000c0010be2)))))) (q (q (q (q (q (w 0xf40008009801a 0x25dc000c7b10f82 0x1a8c01388c0801b 0x340008603007a) (w 0x3602688268003 0x3c00080090079 0x1efc2d080310003 0x12000c001005a)) (q (w 0x26bc54c40098b42 0x136c3df86630732 0x24020873f1146 0x1ef410687b08013) (w 0x1dc07b87b30002 0x2c9c47784c90afa 0x12ac00280090f86 0x115c01a804f0082))) (q (q (w 0x1edc3dd87b90f22 0x3e17587b08013 0x263dd80090f66 0x2144120805d0259) (w 0x1ba407e8a790e32 0x7b416d86750e22 0xc4c486833d1566 0x2602a80088023)) (q (w 0x243c885af0009 0x1543d987bb001e 0x1ef42d580048013 0x5ec002c0010f22) (w 0x43de40098012 0x8c02a8008801f 0x2cd2004c001166a 0x12c00440138002)))) (q (q (q (w 0x1edc3f880088037 0x1eec00d800917be 0x10fc05c8bee8013 0x403186cf095a) (w 0x149c68680428037 0x6e071801b048e 0x3a008c1530021 0x44002401d94ae)) (q (w 0x6a008c00f0b56 0x1924121401b8d9e 0x3ac1c982ad13d6 0x243d88f23095a) (w 0x452c80010022 0x241348a588023 0x95c00a401f8002 0x10fc00d87b314de))) (q (q (w 0x14ec74c800d095a 0xe4c00c400d8002 0x1b5412b8bd5193a 0x1a8c256843f0f66) (w 0x1ed400084650012 0x16ac00f8465001a 0x1400780090b52 0x163e087b90022)) (q (w 0x1a941068583153d 0x3c3d8874b0626 0x1ecc00380051c06 0xbc0188023000a) (w 0x160008f2b0026 0x143e2400782de 0x262ca800e800b 0x23c3dd800b1215))))) (q (q (w 0xa43e180090f4a 0x1efa005c0010006 0x1241eb8cb918ea 0x5c25b8083008e) (w 0xa43e180090016 0x7400280070006 0xfb41d9838a8007 0x1cd414a862d17ba)) (q (w 0x31c01c86e30e16 0x33440958a210b36 0x1c004810102a6 0x1ecc01887b10006) (w 0x8b350046 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  intro h14 h15 h28 h44 h52 h58 h59 h60 h64 h79 h92 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2725234 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4058,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1109 85),(R u37 Z1969 37),(R Z2858 u117 117)⟩,⟨Z186,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2168,(R u121 Z3150 121)⟩,⟨Z522,Z1544,Z2366,Z3491⟩,⟨(R Z908 u17 17),Z1773,(R u52 Z2604 52),Z3907⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4106,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1159 85),Z2022,(R Z2911 u116 116)⟩,⟨Z401,(R u92 Z1376 92),Z2220,Z3210⟩,⟨Z566,Z1580,(R Z2408 u15 15),Z3609⟩,⟨(R Z959 u17 17),(R Z1813 u97 97),(R u60 (R u52 Z2656 52) 60),Z3931⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4131,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1205,Z2055,(R u121 Z2938 121)⟩,⟨(R u65 Z450 65),(R (R u92 Z1446 92) u124 124),(R u37 Z2278 37),Z3263⟩,⟨(R u14 Z672 14),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3665⟩,⟨(R u52 Z993 52),Z1866,Z2771,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨⟨Z156,Z4167,Z156,Z156⟩,(R u57 Z1242 57),(R u121 Z2109 121),(R u121 Z3038 121)⟩,⟨(R u14 Z477 14),Z1507,(R u14 Z2333 14),Z3318⟩,⟨Z796,(R Z1735 u33 33),Z2551,Z3816⟩,⟨(R u85 Z1060 85),(R u37 Z1910 37),Z2823,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4067,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1130 21),(R u101 Z1986 101),Z2863⟩,⟨Z193,Z1331,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z534 u15 15),(R Z1552 u78 78),(R Z2377 u78 78),Z3500⟩,⟨Z925,Z1785,(R Z2642 u116 116),Z3911⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4113,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1170 85),Z2034,(R u57 Z2926 57)⟩,⟨(R u1 Z408 1),(R u92 Z1423 92),Z2251,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1588,Z2414,Z3613⟩,⟨Z972,Z1818,(R u60 (R u52 Z2661 52) 60),Z3938⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4137,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1216,Z2061,(R u121 Z2942 121)⟩,⟨Z462,(R u85 Z1482 85),(R u101 Z2304 101),Z3298⟩,⟨(R u14 Z687 14),(R u92 Z1644 92),Z2477,Z3694⟩,⟨(R (R Z1010 u28 28) u148 148),(R Z1870 u116 116),Z2792,Z4018⟩⟩,⟨⟨Z161,(R u121 Z1265 121),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3105⟩,⟨Z495,Z1513,Z2341,Z3323⟩,⟨Z822,Z1752,(R (R Z2566 u58 58) u178 178),Z3823⟩,⟨Z1076,(R u101 Z1933 101),Z2838,Z4041⟩⟩⟩,⟨⟨⟨⟨Z35,Z4071,Z35,Z35⟩,(R u21 Z1141 21),(R u101 Z1996 101),Z2899⟩,⟨(R (R Z298 u69 69) u78 78),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2201,Z3198⟩,⟨Z547,Z1558,Z2383,Z3521⟩,⟨(R Z931 u81 81),Z1798,Z2646,(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨Z87,Z4117,Z87,Z87⟩,Z1190,Z2046,(R u121 Z2930 121)⟩,⟨(R u65 Z434 65),(R u92 Z1431 92),Z2258,Z3247⟩,⟨(R u92 Z597 92),(R Z1602 u79 79),(R Z2430 u79 79),Z3639⟩,⟨Z982,Z1825,(R u52 Z2666 52),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4144,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1221,(R u57 Z2074 57),(R u121 Z2977 121)⟩,⟨Z469,(R u85 Z1490 85),(R u101 Z2313 101),Z3305⟩,⟨(R u14 Z788 14),Z1656,Z2485,Z3767⟩,⟨(R u92 Z1023 92),(R u101 Z1889 101),Z2796,Z4024⟩⟩,⟨⟨Z176,(R u121 Z1277 121),Z2144,(R u57 Z3117 57)⟩,⟨(R Z506 u78 78),(R u14 Z1517 14),(R u14 Z2345 14),Z3352⟩,⟨(R (R Z826 u78 78) u79 79),Z1757,(R Z2588 u116 116),Z3866⟩,⟨(R u21 Z1081 21),(R u101 Z1938 101),Z2842,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4078,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1154 u151 151),Z2009,(R Z2907 u116 116)⟩,⟨(R (R Z352 u69 69) u79 79),(R u92 Z1369 92),Z2215,Z3206⟩,⟨(R Z559 u79 79),Z1571,Z2390,Z3545⟩,⟨Z944,Z1808,(R u60 (R u52 Z2652 52) 60),Z3925⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4124,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1197,Z2050,(R u121 Z2934 121)⟩,⟨(R u65 Z443 65),(R (R u92 Z1442 92) u124 124),Z2267,Z3259⟩,⟨Z613,Z1620,(R Z2434 u79 79),Z3647⟩,⟨(R Z988 u81 81),Z1845,Z2764,(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨⟨Z149,Z4152,Z149,Z149⟩,Z1227,(R u121 Z2096 121),(R u121 Z2981 121)⟩,⟨Z473,Z1501,Z2325,(R Z3313 u124 124)⟩,⟨(R u14 Z792 14),Z1727,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3795⟩,⟨(R Z1038 u116 116),Z1905,(R Z2803 u117 117),Z4030⟩⟩,⟨⟨Z181,Z1305,Z2164,(R u121 Z3137 121)⟩,⟨Z515,Z1530,(R u14 Z2349 14),Z3427⟩,⟨Z898,(R Z1761 u97 97),Z2592,(R (R Z3897 u15 15) u79 79)⟩,⟨(R u85 Z1104 85),Z1958,Z2852,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4061,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1111 85),(R u37 Z1970 37),Z2859⟩,⟨Z187,Z1322,Z2169,(R Z3155 u117 117)⟩,⟨Z528,(R Z1547 u78 78),Z2367,Z3495⟩,⟨Z920,Z1774,Z2613,Z3908⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4107,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1166 85),Z2025,(R u57 Z2923 57)⟩,⟨Z403,Z1393,Z2221,Z3211⟩,⟨Z567,Z1583,Z2409,Z3610⟩,⟨Z967,(R Z1814 u97 97),(R u52 Z2657 52),Z3932⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4132,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1213,Z2056,(R u121 Z2939 121)⟩,⟨Z455,(R u21 Z1449 21),(R u37 Z2281 37),Z3292⟩,⟨(R u14 Z674 14),(R u92 Z1637 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3668⟩,⟨(R u52 Z996 52),(R Z1867 u116 116),(R Z2776 u53 53),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z158,(R u57 Z1245 57),(R Z2112 u97 97),(R u121 Z3039 121)⟩,⟨(R u14 Z478 14),(R u14 Z1510 14),Z2335,Z3319⟩,⟨Z797,Z1749,(R u52 Z2553 52),Z3817⟩,⟨(R u85 Z1062 85),(R u37 Z1911 37),Z2824,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4068,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1131 21),(R u101 Z1987 101),Z2887⟩,⟨Z285,Z1339,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z538 u15 15),Z1553,(R Z2379 u78 78),Z3505⟩,⟨Z927,(R Z1788 u33 33),(R Z2643 u116 116),Z3914⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4114,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1180,Z2042,(R u57 Z2927 57)⟩,⟨(R u1 Z415 1),(R u92 Z1425 92),Z2253,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1592,Z2416,Z3632⟩,⟨Z979,(R u52 Z1821 52),(R u60 (R u52 Z2662 52) 60),Z3939⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4139,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1217,Z2064,(R u121 Z2943 121)⟩,⟨Z463,(R u85 Z1484 85),(R u101 Z2307 101),Z3299⟩,⟨(R u14 Z688 14),Z1646,Z2482,Z3752⟩,⟨Z1016,(R u37 Z1873 37),Z2793,Z4019⟩⟩,⟨⟨Z164,(R u121 Z1268 121),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3106 57)⟩,⟨Z500,(R u14 Z1514 14),(R u14 Z2342 14),Z3325⟩,⟨Z823,Z1753,Z2573,Z3824⟩,⟨(R u21 Z1077 21),(R u101 Z1934 101),Z2839,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4072,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1142 21),(R u101 Z1997 101),Z2900⟩,⟨Z332,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2203,Z3200⟩,⟨Z548,Z1560,Z2385,Z3522⟩,⟨(R Z932 u81 81),Z1799,(R u52 Z2648 52),Z3922⟩⟩,⟨⟨⟨Z88,Z4120,Z88,Z88⟩,Z1191,Z2047,(R u121 Z2931 121)⟩,⟨(R u65 Z437 65),(R u92 Z1432 92),Z2260,Z3252⟩,⟨(R u92 Z603 92),(R Z1604 u79 79),(R Z2431 u79 79),Z3641⟩,⟨(R Z983 u81 81),(R u52 Z1828 52),(R u60 (R u52 Z2667 52) 60),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨⟨Z139,Z4146,Z139,Z139⟩,Z1222,(R u57 Z2076 57),(R u121 Z2978 121)⟩,⟨(R u14 Z470 14),(R u85 Z1493 85),(R u101 Z2316 101),Z3306⟩,⟨(R u14 Z789 14),Z1712,Z2486,Z3773⟩,⟨(R u92 Z1026 92),(R u101 Z1891 101),Z2797,Z4025⟩⟩,⟨⟨Z177,(R u121 Z1280 121),Z2147,(R u57 Z3118 57)⟩,⟨(R Z508 u78 78),Z1518,Z2346,Z3359⟩,⟨Z883,Z1758,(R Z2589 u116 116),Z3868⟩,⟨(R u21 Z1083 21),(R u101 Z1939 101),Z2849,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4103,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1156 85),Z2011,(R Z2908 u116 116)⟩,⟨(R Z374 u136 136),(R u92 Z1372 92),Z2217,Z3207⟩,⟨(R Z560 u79 79),(R Z1574 u15 15),Z2394,Z3546⟩,⟨Z945,Z1809,(R u52 Z2653 52),Z3928⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4125,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1199,Z2051,(R u121 Z2935 121)⟩,⟨(R u65 Z446 65),(R (R u92 Z1443 92) u124 124),(R Z2272 u124 124),Z3260⟩,⟨Z663,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2435,Z3649⟩,⟨Z989,Z1846,Z2767,(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨⟨Z150,Z4153,Z150,Z150⟩,Z1228,(R u121 Z2100 121),(R u121 Z2982 121)⟩,⟨Z474,(R u14 Z1503 14),Z2329,(R Z3315 u124 124)⟩,⟨(R u14 Z793 14),Z1729,(R u121 Z2516 121),Z3800⟩,⟨(R u21 Z1044 21),(R u37 Z1906 37),(R Z2804 u117 117),Z4032⟩⟩,⟨⟨Z182,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2165,(R u121 Z3138 121)⟩,⟨Z516,Z1533,Z2356,Z3430⟩,⟨Z901,(R Z1763 u97 97),(R Z2593 u116 116),Z3900⟩,⟨(R u85 Z1106 85),(R u37 Z1959 37),(R Z2853 u117 117),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4063,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1112 85),(R u37 Z1972 37),(R u52 Z2860 52)⟩,⟨Z188,(R u92 Z1325 92),Z2170,Z3158⟩,⟨Z532,(R Z1549 u78 78),Z2369,Z3496⟩,⟨Z922,Z1782,Z2639,Z3909⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4110,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1168 85),Z2026,(R u57 Z2924 57)⟩,⟨Z405,(R u92 Z1421 92),Z2222,Z3231⟩,⟨(R (R Z587 u44 44) u140 140),Z1584,Z2411,Z3611⟩,⟨Z969,(R Z1815 u97 97),(R u60 (R u52 Z2658 52) 60),Z3933⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4133,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1214,Z2057,(R u121 Z2940 121)⟩,⟨Z459,(R u85 Z1475 85),(R u37 Z2287 37),Z3293⟩,⟨(R u14 Z683 14),(R u92 Z1638 92),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3670⟩,⟨Z1001,(R Z1868 u116 116),Z2790,(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨Z159,(R u57 Z1248 57),Z2117,(R u121 Z3040 121)⟩,⟨Z479,Z1511,(R u14 Z2339 14),Z3321⟩,⟨Z820,Z1750,(R u52 Z2557 52),Z3820⟩,⟨(R u85 Z1066 85),(R u37 Z1913 37),(R Z2829 u53 53),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4069,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1133 21),(R u101 Z1988 101),Z2888⟩,⟨Z286,Z1341,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z542,Z1554,(R Z2380 u78 78),Z3517⟩,⟨Z929,Z1796,(R Z2644 u116 116),Z3916⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4115,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1182,Z2043,(R u57 Z2928 57)⟩,⟨(R u1 Z420 1),(R u92 Z1426 92),Z2254,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1597,Z2420,Z3633⟩,⟨Z980,Z1822,(R u60 (R u52 Z2664 52) 60),(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4140,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1219,(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨(R u14 Z465 14),(R u85 Z1487 85),(R u101 Z2310 101),Z3300⟩,⟨(R u14 Z690 14),(R u92 Z1649 92),Z2483,Z3755⟩,⟨(R u92 Z1017 92),(R u37 Z1875 37),Z2794,Z4022⟩⟩,⟨⟨Z174,(R u121 Z1271 121),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨Z501,Z1515,Z2343,Z3327⟩,⟨(R (R Z824 u78 78) u79 79),Z1754,Z2574,Z3825⟩,⟨(R u21 Z1078 21),(R u101 Z1936 101),Z2840,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4075,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1143 21),(R u101 Z1998 101),Z2901⟩,⟨(R (R Z347 u69 69) u79 79),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2205,Z3204⟩,⟨Z554,Z1562,Z2387,Z3524⟩,⟨Z936,Z1800,(R u60 (R u52 Z2649 52) 60),Z3923⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4122,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1193,Z2048,(R u121 Z2932 121)⟩,⟨(R u65 Z440 65),(R u92 Z1434 92),Z2262,Z3257⟩,⟨(R u92 Z605 92),Z1606,(R Z2432 u79 79),Z3644⟩,⟨(R Z985 u81 81),(R u52 Z1830 52),(R u52 Z2670 52),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨⟨Z141,Z4147,Z141,Z141⟩,Z1223,(R u57 Z2080 57),(R u121 Z2979 121)⟩,⟨(R u14 Z471 14),Z1496,(R u101 Z2317 101),Z3310⟩,⟨(R u14 Z790 14),Z1723,Z2487,Z3774⟩,⟨Z1027,(R u101 Z1895 101),Z2798,Z4026⟩⟩,⟨⟨Z178,(R Z1282 u81 81),Z2152,(R Z3129 u53 53)⟩,⟨(R Z511 u78 78),(R u14 Z1519 14),(R u14 Z2347 14),Z3422⟩,⟨Z894,(R Z1759 u97 97),(R Z2590 u116 116),Z3872⟩,⟨(R u21 Z1085 21),(R u101 Z1941 101),Z2850,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4104,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1157 85),Z2016,Z2909⟩,⟨Z396,(R u92 Z1373 92),Z2218,Z3208⟩,⟨(R Z564 u79 79),(R Z1577 u15 15),Z2399,Z3606⟩,⟨Z954,Z1810,(R u52 Z2654 52),Z3929⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4126,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1200,Z2052,(R u121 Z2936 121)⟩,⟨(R u65 Z447 65),(R (R u92 Z1444 92) u124 124),(R Z2273 u124 124),Z3261⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2439,Z3651⟩,⟨Z990,Z1851,Z2768,(R (R Z3973 u15 15) u79 79)⟩⟩,⟨⟨⟨Z152,Z4163,Z152,Z152⟩,Z1235,(R u121 Z2102 121),(R u121 Z3036 121)⟩,⟨Z475,Z1504,Z2330,(R Z3316 u124 124)⟩,⟨Z794,Z1730,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3810⟩,⟨(R u21 Z1046 21),(R u37 Z1907 37),Z2806,Z4033⟩⟩,⟨⟨Z183,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2166,(R u121 Z3143 121)⟩,⟨Z520,Z1539,Z2358,Z3488⟩,⟨Z903,Z1765,Z2594,Z3901⟩,⟨(R u85 Z1107 85),(R u37 Z1960 37),(R Z2855 u117 117),Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4064,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1129,(R u101 Z1985 101),Z2862⟩,⟨Z192,(R u92 Z1328 92),Z2188,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z533 u15 15),(R Z1551 u78 78),Z2372,Z3498⟩,⟨Z924,Z1783,(R Z2641 u116 116),Z3910⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4112,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1169 85),Z2028,(R u57 Z2925 57)⟩,⟨Z406,(R u92 Z1422 92),Z2250,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1586,Z2413,Z3612⟩,⟨Z971,(R Z1817 u97 97),(R u52 Z2659 52),Z3936⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4134,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1215,Z2060,(R u121 Z2941 121)⟩,⟨(R u14 Z460 14),(R u85 Z1481 85),(R Z2299 u173 173),Z3294⟩,⟨(R u14 Z684 14),(R u92 Z1643 92),Z2465,Z3690⟩,⟨(R u52 Z1005 52),(R Z1869 u116 116),Z2791,Z4017⟩⟩,⟨⟨Z160,(R u57 Z1251 57),Z2135,(R u121 Z3041 121)⟩,⟨Z489,(R u14 Z1512 14),Z2340,Z3322⟩,⟨Z821,Z1751,Z2560,Z3821⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1932 101),Z2837,Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4070,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1140 21),(R u101 Z1995 101),Z2889⟩,⟨(R (R Z297 u69 69) u78 78),Z1353,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3193⟩,⟨Z546,Z1557,Z2382,Z3519⟩,⟨(R Z930 u81 81),Z1797,(R Z2645 u116 116),Z3917⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4116,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1187,Z2045,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u1 Z421 1),(R u92 Z1428 92),Z2256,Z3245⟩,⟨(R u92 Z594 92),(R Z1600 u79 79),Z2425,Z3635⟩,⟨Z981,(R u52 Z1824 52),(R u60 (R u52 Z2665 52) 60),(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4141,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1220,(R u57 Z2070 57),(R u121 Z2945 121)⟩,⟨(R u14 Z466 14),(R u85 Z1488 85),(R u101 Z2311 101),Z3304⟩,⟨Z777,(R u92 Z1650 92),Z2484,Z3756⟩,⟨(R u92 Z1020 92),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2795,Z4023⟩⟩,⟨⟨Z175,(R u121 Z1274 121),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨Z505,(R u14 Z1516 14),(R u14 Z2344 14),Z3328⟩,⟨(R (R Z825 u78 78) u79 79),Z1755,Z2586,Z3854⟩,⟨(R u21 Z1080 21),(R u101 Z1937 101),Z2841,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4077,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1144 21),(R u101 Z2000 101),(R Z2906 u116 116)⟩,⟨(R (R Z348 u69 69) u79 79),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2214,Z3205⟩,⟨Z558,Z1566,Z2388,Z3525⟩,⟨Z941,Z1801,(R u52 Z2651 52),Z3924⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4123,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1196,Z2049,(R u121 Z2933 121)⟩,⟨(R u65 Z441 65),(R u92 Z1437 92),Z2264,Z3258⟩,⟨(R u92 Z608 92),Z1609,(R Z2433 u79 79),Z3645⟩,⟨(R Z986 u81 81),(R u52 Z1834 52),Z2753,(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨⟨Z146,Z4150,Z146,Z146⟩,Z1226,(R u121 Z2093 121),(R u121 Z2980 121)⟩,⟨(R u14 Z472 14),Z1500,(R u101 Z2320 101),(R Z3312 u124 124)⟩,⟨(R u14 Z791 14),Z1726,Z2488,Z3794⟩,⟨(R u92 Z1029 92),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2802 u117 117),Z4027⟩⟩,⟨⟨Z180,Z1288,Z2161,(R u121 Z3132 121)⟩,⟨Z512,(R u14 Z1520 14),(R u14 Z2348 14),Z3424⟩,⟨Z897,(R Z1760 u97 97),(R Z2591 u116 116),Z3895⟩,⟨(R u85 Z1103 85),Z1957,Z2851,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4105,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1158 85),Z2019,(R Z2910 u116 116)⟩,⟨Z400,(R u92 Z1375 92),Z2219,Z3209⟩,⟨Z565,(R Z1579 u15 15),(R Z2404 u15 15),Z3608⟩,⟨Z956,Z1811,(R u60 (R u52 Z2655 52) 60),Z3930⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4129,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1202,Z2054,(R u121 Z2937 121)⟩,⟨(R u65 Z449 65),(R (R u92 Z1445 92) u124 124),Z2276,Z3262⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3663⟩,⟨Z992,(R Z1865 u116 116),Z2770,(R (R Z3974 u15 15) u79 79)⟩⟩,⟨⟨⟨Z155,Z4164,Z155,Z155⟩,(R u57 Z1239 57),(R u121 Z2106 121),(R u121 Z3037 121)⟩,⟨(R u14 Z476 14),(R u14 Z1506 14),Z2332,Z3317⟩,⟨Z795,Z1732,Z2541,Z3813⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1908 37),Z2814,Z4034⟩⟩,⟨⟨Z185,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2167,(R u121 Z3144 121)⟩,⟨Z521,Z1541,Z2361,Z3489⟩,⟨(R Z906 u17 17),Z1770,(R u52 Z2600 52),Z3906⟩,⟨(R u85 Z1108 85),(R u37 Z1961 37),(R Z2856 u117 117),Z4057⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
