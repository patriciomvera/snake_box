import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2111713 : Store4 := (node (node (node (node (node (lf 155653) (lf 4362592303) (lf 16175194287) (lf 155653)) (node (lf 99516339626117) (lf 8560262142083443769480) (lf 3162371) (lf 99516339626117)) (node (lf 163831125229612) (lf 5704810516) (lf 138553766936676) (lf 163831125229612)) (node (lf 1482805) (lf 15101321423) (lf 1482805) (lf 1482805))) (node (node (lf 9597689991) (lf 35738154827808) (lf 9445818464106941382832) (lf 9597689991)) (node (lf 8117288054694580748428) (lf 15906480325) (lf 3162443) (lf 8117288054694580748428)) (node (lf 4228259887) (lf 122059885166742) (lf 4228259887) (lf 4228259887)) (node (lf 104465954128038) (lf 7248584772) (lf 104465954128038) (lf 104465954128038))) (node (node (lf 110512261111941) (lf 125907840344261) (lf 8389492828) (lf 110512261111941)) (node (lf 123156108116112) (lf 62128917192783) (lf 3252619) (lf 123156108116112)) (node (lf 26941189333009) (lf 68725718605909) (lf 26941189333009) (lf 26941189333009)) (node (lf 16845856923) (lf 16175145189) (lf 16845856923) (lf 16845856923))) (node (node (lf 7674638256168252850312) (lf 1646791) (lf 16846282943) (lf 7674638256168252850312)) (node (lf 1368103) (lf 114912724066449) (lf 2064508) (lf 1368103)) (node (lf 106114751766697) (lf 123709890928845) (lf 106114751766697) (lf 106114751766697)) (node (lf 103916399665309) (lf 139104396091621) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 9798992004) (lf 12953575599) (lf 1958063) (lf 9798992004)) (node (lf 810733704834072708) (lf 14631420108) (lf 3350935) (lf 810733704834072708)) (node (lf 1417261) (lf 972894631594852500) (lf 1417261) (lf 1417261)) (node (lf 3557064724) (lf 1827023) (lf 3557064724) (lf 3557064724))) (node (node (lf 11208417415) (lf 9445602264933595545760) (lf 1859795) (lf 11208417415)) (node (lf 423372451980984334) (lf 15906480269) (lf 3293515) (lf 423372451980984334)) (node (lf 11879702695) (lf 123709622493385) (lf 11879702695) (lf 11879702695)) (node (lf 104465551376534) (lf 1062977070778040484) (lf 104465551376534) (lf 104465551376534))) (node (node (lf 95117487743109) (lf 125908377247941) (lf 68726725247036) (lf 95117487743109)) (node (lf 55528088969221) (lf 62128917192781) (lf 85771570872336) (lf 55528088969221)) (node (lf 35737416605737) (lf 68725987057741) (lf 35737416605737) (lf 35737416605737)) (node (lf 68723839311931) (lf 16175145129) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 10403094675) (lf 1630343) (lf 140754267521214) (lf 10403094675)) (node (lf 11342766215) (lf 132505178546321) (lf 123155772080156) (lf 11342766215)) (node (lf 132504104607917) (lf 139103322218653) (lf 132504104607917) (lf 132504104607917)) (node (lf 106115557138589) (lf 139104396091565) (lf 106115557138589) (lf 106115557138589)))) (node (node (node (lf 11074117765) (lf 1564847) (lf 62129789829168) (lf 11074117765)) (node (lf 10404369013426366930962) (lf 7315529805) (lf 3244331) (lf 10404369013426366930962)) (node (lf 12685025453) (lf 14967054487) (lf 12685025453) (lf 12685025453)) (node (lf 846777897163571364) (lf 53332622835744) (lf 846777897163571364) (lf 846777897163571364))) (node (node (lf 40134925950983) (lf 1613893) (lf 2072827) (lf 40134925950983)) (node (lf 4362346513) (lf 5436465167) (lf 3277149) (lf 4362346513)) (node (lf 12819226791) (lf 14967087323) (lf 12819226791) (lf 12819226791)) (node (lf 106115288703145) (lf 16040927399) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 112711552835717) (lf 954875284611965060) (lf 1153060609606910140) (lf 112711552835717)) (node (lf 99517145063557) (lf 62128917192721) (lf 1376296) (lf 99517145063557)) (node (lf 62125695639569) (lf 105181121531399715726917660) (lf 62125695639569) (lf 62125695639569)) (node (lf 68723839311925) (lf 132506789159081) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 1220629) (lf 43985364631560) (lf 17249050865) (lf 1220629)) (node (lf 26391030841380) (lf 14698586323) (lf 138549740404776) (lf 26391030841380)) (node (lf 132503030800529) (lf 139103053652125) (lf 132503030800529) (lf 132503030800529)) (node (lf 139101174472861) (lf 130307497500845) (lf 139101174472861) (lf 139101174472861)))) (node (node (node (lf 13221798021) (lf 35738221944865) (lf 9445818464107210014928) (lf 13221798021)) (node (lf 119859250954395) (lf 14832771277) (lf 3178801) (lf 119859250954395)) (node (lf 15906218149) (lf 122060287918278) (lf 15906218149) (lf 15906218149)) (node (lf 846777897163456660) (lf 8302034753247350751392) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 110510650499207) (lf 46734143692805) (lf 2056379) (lf 110510650499207)) (node (lf 53330676293649) (lf 16040714383) (lf 3211631) (lf 53330676293649)) (node (lf 16040452239) (lf 9224371956933029675162) (lf 16040452239) (lf 16040452239)) (node (lf 12685107355) (lf 130857454813350) (lf 12685107355) (lf 12685107355))) (node (node (lf 97317584773257) (lf 179225630400518) (lf 17249034431) (lf 97317584773257)) (node (lf 125905692565637) (lf 132505178595529) (lf 1736788) (lf 125905692565637)) (node (lf 132503030849705) (lf 123709890977949) (lf 132503030849705) (lf 132503030849705)) (node (lf 68723570810909) (lf 68727060930637) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 10182836931262867980292) (lf 8560262142083443769540) (lf 17248952513) (lf 10182836931262867980292)) (node (lf 6789194545579406164104) (lf 14698569875) (lf 125357211287616) (lf 6789194545579406164104)) (node (lf 1482931) (lf 6510338139) (lf 1482931) (lf 1482931)) (node (lf 139100905906333) (lf 1957999) (lf 139100905906333) (lf 139100905906333))))) (node (node (node (node (lf 141838207991812) (lf 1432179870104240174) (lf 16175194319) (lf 141838207991812)) (node (lf 117108525670533) (lf 8560262142083443753096) (lf 3187075) (lf 117108525670533)) (node (lf 1532077) (lf 50583239688212) (lf 138554572243056) (lf 1532077)) (node (lf 33538661720085) (lf 1843423) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 10134560903) (lf 106115691421873) (lf 2056419) (lf 10134560903)) (node (lf 8117414157133615890572) (lf 13758931085) (lf 3195211) (lf 8117414157133615890572)) (node (lf 4228243495) (lf 15101272277) (lf 4228243495) (lf 4228243495)) (node (lf 104465954128022) (lf 7248584740) (lf 104465954128022) (lf 104465954128022))) (node (node (lf 110512261177481) (lf 125908377215173) (lf 8389492796) (lf 110512261177481)) (node (lf 123158188531868) (lf 53331750412305) (lf 3187075) (lf 123158188531868)) (node (lf 62125695688745) (lf 53332555767885) (lf 62125695688745) (lf 62125695688745)) (node (lf 9224227824150620029082) (lf 15638241481) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 7674638256168252833928) (lf 13490512007) (lf 16846151871) (lf 7674638256168252833928)) (node (lf 11745435815) (lf 132506252353741) (lf 92369446043676) (lf 11745435815)) (node (lf 97318390276241) (lf 123709890928797) (lf 97318390276241) (lf 97318390276241)) (node (lf 139100906021045) (lf 132507057823949) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 10000343173) (lf 1581247) (lf 16040714415) (lf 10000343173)) (node (lf 954848892909928580) (lf 1679437) (lf 3178773) (lf 954848892909928580)) (node (lf 7315267629) (lf 990909030104334484) (lf 7315267629) (lf 7315267629)) (node (lf 32988905898004) (lf 1843297) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 13355901063) (lf 9445602264933595480224) (lf 1859763) (lf 13355901063)) (node (lf 1318945) (lf 1695823) (lf 3342667) (lf 1318945)) (node (lf 12819243183) (lf 123159866671304) (lf 12819243183) (lf 12819243183)) (node (lf 12953526453) (lf 1044961022799544484) (lf 12953526453) (lf 12953526453))) (node (node (lf 95118293082253) (lf 117111747289221) (lf 139105067180253) (lf 95118293082253)) (node (lf 99517413531813) (lf 62128917192777) (lf 123154966773776) (lf 99517413531813)) (node (lf 62126769446957) (lf 68725987057693) (lf 62126769446957) (lf 62126769446957)) (node (lf 68723570860085) (lf 15638012073) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 14161191059) (lf 1646665) (lf 140754267390142) (lf 14161191059)) (node (lf 1433767) (lf 132506252353681) (lf 138548935098396) (lf 1433767)) (node (lf 132503030833297) (lf 139103053717709) (lf 132503030833297) (lf 132503030833297)) (node (lf 139101174472885) (lf 132507057627309) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 13221601413) (lf 1581121) (lf 62129789599792) (lf 13221601413)) (node (lf 120407060603027) (lf 7315497029) (lf 3260715) (lf 120407060603027)) (node (lf 15906250925) (lf 14564253847) (lf 15906250925) (lf 15906250925)) (node (lf 846777897163571348) (lf 53332488618016) (lf 846777897163571348) (lf 846777897163571348))) (node (node (lf 40134925950981) (lf 46734412161093) (lf 16980599003) (lf 40134925950981)) (node (lf 6509830161) (lf 14027448519) (lf 3318163) (lf 6509830161)) (node (lf 11745419407) (lf 16846135515) (lf 11745419407) (lf 11745419407)) (node (lf 4228358203) (lf 15637995687) (lf 4228358203) (lf 4228358203))) (node (node (lf 112711552966797) (lf 1026932878649892996) (lf 1153060609606779068) (lf 112711552966797)) (node (lf 125906229469349) (lf 101553310987325458780586000) (lf 1474612) (lf 125906229469349)) (node (lf 62126769446929) (lf 105181121517887267174711324) (lf 62126769446929) (lf 62126769446929)) (node (lf 68723839311917) (lf 1080992018976014504) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 46732801122323) (lf 43985364615176) (lf 17249050849) (lf 46732801122323)) (node (lf 26391030841352) (lf 14295916691) (lf 109964048269376) (lf 26391030841352)) (node (lf 132504104607889) (lf 8265136760400524181660) (lf 132504104607889) (lf 132504104607889)) (node (lf 103915996946589) (lf 139104127393965) (lf 103915996946589) (lf 103915996946589)))) (node (node (node (lf 7231862348606289805445) (lf 35738289143856) (lf 9445818464107210014896) (lf 7231862348606289805445)) (node (lf 119859250946194) (lf 15906513101) (lf 3277119) (lf 119859250946194)) (node (lf 15906349229) (lf 122060287918230) (lf 15906349229) (lf 15906349229)) (node (lf 12819308695) (lf 9445746397716005126304) (lf 12819308695) (lf 12819308695))) (node (node (lf 110512261111943) (lf 55531042086981) (lf 16846119099) (lf 110512261111943)) (node (lf 106113677893777) (lf 1712209) (lf 3285391) (lf 106113677893777)) (node (lf 8781505959783715618958) (lf 1810525) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16845873339) (lf 127558517047462) (lf 16845873339) (lf 16845873339))) (node (node (lf 6493974569610265067656) (lf 13893181639) (lf 17248936159) (lf 6493974569610265067656)) (node (lf 125906229436549) (lf 132506252353743) (lf 1835104) (lf 125906229436549)) (node (lf 106114751783057) (lf 139103053766869) (lf 106114751783057) (lf 106114751783057)) (node (lf 106115557187765) (lf 68727060930605) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 99516339626131) (lf 7969930299079227113608) (lf 17248821441) (lf 99516339626131)) (node (lf 8560118009301034123428) (lf 1744981) (lf 131954281152576) (lf 8560118009301034123428)) (node (lf 12148170899) (lf 6510338127) (lf 12148170899) (lf 12148170899)) (node (lf 9298023808194401632412) (lf 201218077605934) (lf 9298023808194401632412) (lf 9298023808194401632412))))) (node (node (node (node (lf 1106053) (lf 12953575611) (lf 16175194287) (lf 1106053)) (node (lf 117110136348821) (lf 181425459019852) (lf 3227907) (lf 117110136348821)) (node (lf 1532079) (lf 990910679573217476) (lf 1532079) (lf 1532079)) (node (lf 4026966052) (lf 15101321423) (lf 4026966052) (lf 4026966052))) (node (node (lf 13355786375) (lf 7121298999747529801888) (lf 2056403) (lf 13355786375)) (node (lf 6375612443) (lf 15906611405) (lf 3244363) (lf 6375612443)) (node (lf 7449468967) (lf 14564368585) (lf 7449468967) (lf 7449468967)) (node (lf 101167016493206) (lf 59380406452260) (lf 101167016493206) (lf 101167016493206))) (node (node (lf 900812293645844612) (lf 117111478853765) (lf 8389361724) (lf 900812293645844612)) (node (lf 1351717) (lf 53331750395977) (lf 3219847) (lf 1351717)) (node (lf 35737416622097) (lf 68725987057749) (lf 35737416622097) (lf 35737416622097)) (node (lf 1548349) (lf 15638241449) (lf 1548349) (lf 1548349))) (node (node (lf 1204243) (lf 13490512007) (lf 16040845503) (lf 1204243)) (node (lf 11342766215) (lf 132505178579089) (lf 105563585773596) (lf 11342766215)) (node (lf 132503030833321) (lf 139103322218701) (lf 132503030833321) (lf 132503030833321)) (node (lf 139100906021021) (lf 132507057823917) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 11074084997) (lf 12953575599) (lf 1974385) (lf 11074084997)) (node (lf 1237139) (lf 5436448837) (lf 3293467) (lf 1237139)) (node (lf 7315365933) (lf 990910679573102740) (lf 7315365933) (lf 7315365933)) (node (lf 103916265447589) (lf 53332622934096) (lf 103916265447589) (lf 103916265447589))) (node (node (lf 13356032135) (lf 9445602264933327044768) (lf 1728691) (lf 13356032135)) (node (lf 4362346525) (lf 6376005711) (lf 3211601) (lf 4362346525)) (node (lf 11879702671) (lf 1794139) (lf 11879702671) (lf 11879702671)) (node (lf 12416622761) (lf 1062975421309026468) (lf 12416622761) (lf 12416622761))) (node (node (lf 112710479126669) (lf 125907840311429) (lf 139105067180221) (lf 112710479126669)) (node (lf 95119098552453) (lf 53331750363153) (lf 125353990062096) (lf 95119098552453)) (node (lf 35737416572945) (lf 68725718556749) (lf 35737416572945) (lf 35737416572945)) (node (lf 35738221977645) (lf 132506789388489) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 10403111059) (lf 44535120437257) (lf 140753462083774) (lf 10403111059)) (node (lf 1368199) (lf 8855446076609906966728) (lf 105564391079976) (lf 1368199)) (node (lf 106114751733905) (lf 121510330736797) (lf 106114751733905) (lf 106114751733905)) (node (lf 106115557073053) (lf 139104127590605) (lf 106115557073053) (lf 106115557073053)))) (node (node (node (lf 11074183301) (lf 35738356260913) (lf 62129655382064) (lf 11074183301)) (node (lf 120409073885339) (lf 7315628109) (lf 3309867) (lf 120409073885339)) (node (lf 12684992677) (lf 14161600663) (lf 12684992677) (lf 12684992677)) (node (lf 828761849185206420) (lf 141302345474257) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 40134926016521) (lf 55530505183301) (lf 16980598971) (lf 40134926016521)) (node (lf 6510092321) (lf 16040730831) (lf 3178861) (lf 6510092321)) (node (lf 16040452263) (lf 14832853147) (lf 16040452263) (lf 16040452263)) (node (lf 34088887476250) (lf 16040648871) (lf 34088887476250) (lf 34088887476250))) (node (node (lf 113261375774854) (lf 1630279) (lf 1139548160517701820) (lf 113261375774854)) (node (lf 125905424130181) (lf 101553901283135817486237712) (lf 1572928) (lf 125905424130181)) (node (lf 91882494582086001678942224) (lf 123709890978005) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 68723839311901) (lf 1941613) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 46732801187861) (lf 114912455614661) (lf 17249050817) (lf 46732801187861)) (node (lf 26391030824968) (lf 1794259) (lf 116561118134336) (lf 26391030824968)) (node (lf 8855301943827497320616) (lf 9298167940976811278492) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 139100905971885) (lf 1080994217999302828) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 4764803079) (lf 35738289143840) (lf 8892402629997261095088) (lf 4764803079)) (node (lf 1286173) (lf 14027432077) (lf 3293509) (lf 1286173)) (node (lf 15906218125) (lf 118761350283414) (lf 15906218125) (lf 15906218125)) (node (lf 12416508055) (lf 1876195) (lf 12416508055) (lf 12416508055))) (node (node (lf 92918464454789) (lf 11953940561512800755716) (lf 2072701) (lf 92918464454789)) (node (lf 123705863938193) (lf 53331750412361) (lf 3309935) (lf 123705863938193)) (node (lf 1450033) (lf 53332555817045) (lf 1450033) (lf 1450033)) (node (lf 16845889723) (lf 130857454583974) (lf 16845889723) (lf 16845889723))) (node (node (lf 7674566190327676371080) (lf 13893181639) (lf 17248805055) (lf 7674566190327676371080)) (node (lf 810742502202318980) (lf 123709085556937) (lf 1867876) (lf 810742502202318980)) (node (lf 132504104607919) (lf 121510733455517) (lf 132504104607919) (lf 132504104607919)) (node (lf 106115557187741) (lf 68726792429645) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 117108525670547) (lf 8560226109437932765320) (lf 141304224686273) (lf 117108525670547)) (node (lf 8560081976655523119240) (lf 6174711876) (lf 138551351017536) (lf 8560081976655523119240)) (node (lf 1532083) (lf 15101321435) (lf 1532083) (lf 1532083)) (node (lf 1564735) (lf 1974511) (lf 1564735) (lf 1564735))))) (node (node (node (node (lf 1204357) (lf 12953575611) (lf 1958095) (lf 1204357)) (node (lf 117110136283269) (lf 1794253) (lf 3252619) (lf 117110136283269)) (node (lf 12483674284) (lf 990910679573217428) (lf 12483674284) (lf 12483674284)) (node (lf 4026966036) (lf 1827035) (lf 4026966036) (lf 4026966036))) (node (node (lf 11208351879) (lf 9445602264933595545776) (lf 2056371) (lf 11208351879)) (node (lf 6375858209) (lf 14832738445) (lf 3260747) (lf 6375858209)) (node (lf 7449600047) (lf 15101272265) (lf 7449600047) (lf 7449600047)) (node (lf 104465954029718) (lf 1062977070778040516) (lf 104465954029718) (lf 104465954029718))) (node (node (lf 86321394720901) (lf 125907571875973) (lf 68726725247036) (lf 86321394720901)) (node (lf 55528894308389) (lf 62127843418185) (lf 1179664) (lf 55528894308389)) (node (lf 62126769446959) (lf 53332555767837) (lf 62126769446959) (lf 62126769446959)) (node (lf 35738222026805) (lf 16175145161) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 10134659219) (lf 1695943) (lf 140754267521246) (lf 10134659219)) (node (lf 1384615) (lf 123709085524113) (lf 109961632350236) (lf 1384615)) (node (lf 106114751766673) (lf 123709890863261) (lf 106114751766673) (lf 106114751766673)) (node (lf 106115557138605) (lf 139104396091597) (lf 106115557138605) (lf 106115557138605)))) (node (node (node (lf 13221568645) (lf 1564859) (lf 62129789829200) (lf 13221568645)) (node (lf 1237127) (lf 6241787981) (lf 3162411) (lf 1237127)) (node (lf 11879686309) (lf 14967054535) (lf 11879686309) (lf 11879686309)) (node (lf 103916265447573) (lf 53332622934048) (lf 103916265447573) (lf 103916265447573))) (node (node (lf 1122313) (lf 9445602263833815416992) (lf 137454121795762) (lf 1122313)) (node (lf 6509830173) (lf 7449747535) (lf 3293521) (lf 6509830173)) (node (lf 16040468655) (lf 6376104027) (lf 16040468655) (lf 16040468655)) (node (lf 12953526441) (lf 16040927431) (lf 12953526441) (lf 12953526441))) (node (node (lf 112710479093893) (lf 125908377182341) (lf 1153060609606910172) (lf 112710479093893)) (node (lf 125905692598437) (lf 62127843385361) (lf 1277980) (lf 125905692598437)) (node (lf 62126769446953) (lf 68725718556701) (lf 62126769446953) (lf 62126769446953)) (node (lf 35738221977629) (lf 128108474212521) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 7748434236364146507923) (lf 43985364631620) (lf 137454927200446) (lf 7748434236364146507923)) (node (lf 1384489) (lf 1745107) (lf 116559507521576) (lf 1384489)) (node (lf 132504104607913) (lf 139103053717661) (lf 132504104607913) (lf 132504104607913)) (node (lf 139101174472877) (lf 139104127590573) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 13221666949) (lf 35738356162593) (lf 132507192107241) (lf 13221666949)) (node (lf 119857237680274) (lf 14027432133) (lf 3326251) (lf 119857237680274)) (node (lf 11611185293) (lf 14966907031) (lf 11611185293) (lf 11611185293)) (node (lf 846776247694688404) (lf 141302345441489) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 92918464454791) (lf 55531042054213) (lf 2056411) (lf 92918464454791)) (node (lf 53330676293661) (lf 16040845519) (lf 3342701) (lf 53330676293661)) (node (lf 16040583343) (lf 16846119067) (lf 16040583343) (lf 16040583343)) (node (lf 12819341499) (lf 130857454813382) (lf 12819341499) (lf 12819341499))) (node (node (lf 88520417992841) (lf 43435608825863) (lf 1153060608667254972) (lf 88520417992841)) (node (lf 125906229502117) (lf 123709085573321) (lf 1638472) (lf 125906229502117)) (node (lf 106114751783081) (lf 139103322218715) (lf 106114751783081) (lf 106114751783081)) (node (lf 68723570810925) (lf 68727060930661) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 46732801122309) (lf 119310502125705) (lf 17248952545) (lf 46732801122309)) (node (lf 128105521160329) (lf 1728659) (lf 123158187999296) (lf 128105521160329)) (node (lf 8855234388183685070992) (lf 1826911) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 139100905971869) (lf 1135039063399170220) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 4765048839) (lf 35738289045536) (lf 9445818464107209818288) (lf 4765048839)) (node (lf 6936696433977169445004) (lf 14832738501) (lf 3227975) (lf 6936696433977169445004)) (node (lf 8707709976289488437388) (lf 122060287819926) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12819161239) (lf 1876069) (lf 12819161239) (lf 12819161239))) (node (node (lf 110510650499205) (lf 117111747322053) (lf 68726792364093) (lf 110510650499205)) (node (lf 123708011454621) (lf 62127843434569) (lf 3342703) (lf 123708011454621)) (node (lf 35737416622121) (lf 68725987057755) (lf 35737416622121) (lf 35737416622121)) (node (lf 12550824091) (lf 130857051930790) (lf 12550824091) (lf 12550824091))) (node (node (lf 7674638256168252850316) (lf 113812943986823) (lf 16846282975) (lf 7674638256168252850316)) (node (lf 1026915284316102788) (lf 132505178579145) (lf 1966192) (lf 1026915284316102788)) (node (lf 132503030849681) (lf 139103053766813) (lf 132503030849681) (lf 132503030849681)) (node (lf 139101174472891) (lf 13429734148748914294828) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 117110136283283) (lf 8560262138234951729288) (lf 1157563658807279808) (lf 117110136283283)) (node (lf 483373) (lf 6174711828) (lf 138551887888456) (lf 483373)) (node (lf 1466515) (lf 15101321435) (lf 1466515) (lf 1466515)) (node (lf 4362592315) (lf 16175194319) (lf 4362592315) (lf 4362592315))))))
set_option maxRecDepth 65536 in
private def p2111713 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41a282c1790345 0xc62103c207041a 0x10ac1dc45078712 0x28c0dc809a8a13) (w 0x10c422740a18142 0x21c12283088373 0x10c423a84528a17 0x143e26284a28a1b)) (q (w 0x1352288c1eb0a19 0xeea289c4d1035e 0x145e130851581ce 0x134228cc2610775) (w 0x13441e584d70a2e 0x8fc182451789ae 0x147621884508a37 0x41a28fc4350385))) (q (q (w 0x8fc186452182c2 0x14960fe821e8a47 0x149e19d83d508a9 0xa1424a84b30951) (w 0x3940d245298202 0x14b613180088a57 0x125a297c0cb0331 0x68a244c1010912)) (q (w 0x7dc229449782fe 0x14c6087810683ef 0x14ce1b883e708ad 0x8fc1b6807d0619) (w 0x14de0bf80088a6b 0x137229cc20f020d 0xf5422b453b87ae 0x125624a81008a7b)))) (q (q (q (w 0xce20fbc36903ed 0x1112049c2f90126 0x112217cc34b03b2 0xdb4291453f87ae) (w 0x150e12183aa8a83 0x12e22a2c43b085d 0x119a287c2850a1e 0xd426345478862)) (q (w 0x152e26084848a93 0xc2a2a6c1f5020d 0x78c2a6454f8676 0xc2a584a48a9b) (w 0x7e4083454b850a 0x5ec03741e583ca 0x15460be842e82f7 0x8aa2a9c433085d))) (q (q (w 0xa222aac0ab038a 0x108420d82b307d6 0x108408984188567 0x155e21c81068833) (w 0xbf22acc3db0885 0xf54220455b846e 0x121c24280028abb 0x121e0e28444890b)) (q (w 0x12fa2a2c2f50a89 0x5e40c844bf8912 0x158616582708abf 0x4022b1c2cb04dd) (w 0x129414244918922 0x15960ed8106894b 0x7860f981e1020d 0x64a2b3c3f10751))))) (q (q (q (q (w 0x8c41804115822a 0x120c24080028ad3 0x12061bb838e8007 0x11a20e1c17d0385) (w 0x93c1d544838862 0x46c0dd81fa8ad7 0x7ee1eb84408377 0xc322b6c04b00bd)) (q (w 0x39c276456f849e 0x16c14e82ec89db 0x2bc1c7406180c2 0xbb6177831a853b) (w 0x6fe0e081bf085d 0x70621c820f08dd 0xc222b2c1e70ac9 0xa6c20d457185de))) (q (q (w 0x4cc02a429b8842 0x5a420b811e8267 0x15ce2048106882f 0x8a4097811102ed) (w 0xe0418c4575845a 0xbd41be83188703 0x15de17b831c86fb 0xe0c2354579811a)) (q (w 0x7b4083457b8416 0x8c41d6457d83ba 0xac01681a48aff 0x160e06281988b03) (w 0x15f22c2c39d0771 0x161e116822f0412 0xe922c4c3d70885 0x4a4116458b87ae)))) (q (q (q (w 0x8240b481068b1b 0x163e114822f040a 0x41a2c8c0eb0341 0x82c0d04593840a) (w 0xbb619182ec8b2b 0x165e005800d0331 0x14c22bdc47b0af5 0x4bc23445318256)) (q (w 0x166e1c1831e8b33 0x15922cec03504e5 0xb3c20a459f82ba 0x8242c681a08b43) (w 0x8b410485648b1b 0x84429c45a3845e 0x169606d81948a73 0x69209ac1350341))) (q (q (w 0x4c60bc85050262 0x160a08ac1150329 0x54426f4583838a 0x155c23445a7898e) (w 0x16ae16784c68b53 0x77e0f781df020d 0x155a2d6c39d076d 0x16be236846b080a)) (q (w 0x163e2d1859f0b1d 0x37a2cfc4230759 0x4ca008c011022e 0x11340dd4027804e) (w 0x45e1a5829c81bf 0x402099c48f0201 0x128414241018926 0x123e25182848377)))))) (q (q (q (q (q (w 0xa12249c4a70509 0x12ac14244a18952 0x4ce2618132850b 0x123a0ddc4c30375) (w 0x130424f448f898a 0x40625d8100893f 0x1232249c4bb0925 0x12cc24e448d8966)) (q (w 0x128e25984ae893b 0x622250c4b30941 0x31c1d244a7818e 0x12ae06381848953) (w 0x68a257c11b08a5 0x59c2c944b38a72 0x12ee117822902b6 0x28a260c0150321))) (q (q (w 0xe4a261c1990022 0x10c423544c58592 0x31407080f08b27 0x59c0ad81068b47) (w 0xb04164828482cf 0x16ce03d80088b63 0x149e1c985270829 0x8822dac379071d)) (q (w 0xcf42da45b7829e 0x16ee19d853c8b73 0x13122dec1ab0abd 0xa9422945bf8686) (w 0x141e12d85068b83 0x164a28dc36b0a35 0x6ac0d145c388ea 0x153e038854e8347)))) (q (q (q (w 0xe8a2e2c20b0449 0xdec1c845c787ae 0x94a2e5c5b10b93 0x28c18582a30026) (w 0x80410f4253810a 0x173e23a851c8b9b 0xc622e8c179032d 0x6ac0c945d384c2)) (q (w 0xc9418d45d582f2 0x11c42a345d785de 0x176e23885928bb3 0x82c11381e70b5d) (w 0x222eec4790356 0xbf22efc08f011a 0x724222423b8476 0xf761ee84408bc3))) (q (q (w 0x13ea2f1c3fd0841 0x13f227dc47108ea 0x13ee27d850308f2 0x11b2281c2950741) (w 0x9841db45e587fa 0x17a61fe83c70bcf 0x68a2f5c2ef0615 0xac41c841a382f2)) (q (w 0x17b600c80088563 0x17be0e481ff0439 0x11ac23783fd08fd 0x17ce04380088be3) (w 0x151a146c28d05f9 0xa4422045f58806 0x11bc0cf83208523 0x4fc0a484948bef))))) (q (q (q (q (w 0x100407583b88bf3 0x17740b485ae8bf7 0x11ba2eec4790416 0x23c18e45fd8846) (w 0x81c2d745ff84c6 0x81c2d4460188f2 0x57623c816902ba 0x16a60f480850ba9)) (q (w 0x180e1e383fd0535 0x181623c83fd02ba 0x174e19282ef0ba5 0xbf2303c34b071d) (w 0x96c1444609868a 0x1836177850a8c17 0x9e22f9c07f0be5 0xc22307c281001e))) (q (q (w 0x13040c9461180fe 0x184e011827a8983 0x28a30ac2f70011 0x10142344617809a) (w 0xf9c1b581b88c33 0x4421681968c37 0x5160a285cc8c3b 0x10722e6c2bd0b91)) (q (w 0xe1c18c461f87fa 0x188e0e884428c43 0xd861b083550511 0x120a0aec3fd02b9) (w 0xb2c1c8462588ea 0x18a605584808c4f 0x4d2315c39d0751 0xbbc18e4135826e)))) (q (q (q (w 0x7c41b7850c863b 0x44e089822686df 0x155a316c2ef0609 0x14e4236846b026a) (w 0xca412183048c5f 0x157c10285308c63 0x18ce04085a48a63 0xc0a31ac08f0639)) (q (w 0x2042d94303846e 0xc1400b83068b67 0x20c122830c8c6f 0x101c12e83b68c73) (w 0x18ee1fe846684bb 0x11b2027c04f0141 0x18fe201863d870a 0x190603a81cf030d))) (q (q (w 0xc2206ec11901b9 0x7bc22846438486 0x7da228c3ef0862 0xa7c18446458862) (w 0x2d41c74647860e 0x192e0a6821e8c93 0xae18c802b0635 0x146a326c0b5043d)) (q (w 0xa0a327c2ef064a 0xbcc183465185b2 0x4ae095841e8ca7 0x156232ac2610779) (w 0xb3c209455983a6 0x46c1fb465782a6 0x196e0a784128cb3 0x9e232ec04d00c5))))))) (q (q (q (q (q (q (w 0x96c16c83cd0486 0x2de05b821c84b7 0x18b232fc0b50439 0x3741d3462d8486) (w 0x113a06ec4290756 0x198621883e108e2 0x1472331c0e70349 0xe142fa41138226)) (q (w 0x64e0d681928beb 0xc7c18d82690c29 0x55e0ab85208c2b 0x1452290c3fd0779) (w 0x1fc0bd4515873a 0xb74144417b85e6 0x14e424142d785ae 0x46c0db810685bb))) (q (q (w 0x18820dbc453089e 0x2cc1c8462185ea 0xfc41d64665859a 0x14561e285148ccf) (w 0x10722c6c4270b19 0x23c2954669852e 0x754056821c8a57 0x1836192860c8cd7)) (q (w 0xa722c2c0eb0b09 0xe742f4429d868e 0xbbc1928642868f 0x19be1fe84828cdb) (w 0xcec1ea81c508a9 0x2e41c984150442 0x179a05cc15305a2 0xa841284153873a)))) (q (q (q (w 0x19c623b85e48bcf 0x14f2339c3f9081d 0x4741fa453d838a 0x1094185411d8552) (w 0xfd610586248553 0x9422ddc1c50b75 0x7c429940198032 0x114623a84508ceb)) (q (w 0x18b2337c4710cdd 0x11f433a462d864a 0x96e192825a88fb 0x51211dc34d0475) (w 0x6ac2c741458162 0x163e23c858e8ceb 0xf72146c28f0519 0xd3414843dd851e))) (q (q (w 0x15de03385768523 0x19de19e83430509 0x12a22a4c54909ad 0x12a6255855b0b76) (w 0x47622b811d0145 0x622ddc4730a8d 0x10c42174019853e 0xd961b282888cf3)) (q (w 0xbd4190467b86ae 0xc24580788cfb 0x1e620483bc8007 0x122e05780b30991) (w 0xe32264c573077d 0x10fc17f4573868a 0x1a061c183208cff 0x1a0e17183670735))))) (q (q (q (q (w 0xc7a0c9c1790325 0xdf2016c029005a 0xa3c1c7437d84c2 0xaf4294428f8722) (w 0x1a1e24984b08d0b 0xee20a9c3c302a5 0x1a261ce80e7078a 0x43e08c810f0839)) (q (w 0x4661b8835f0511 0x164c19882b70511 0x144415284750c4a 0x8aa198c1eb0b9e) (w 0xdbc267435f8176 0xcc6105833086df 0x1a2e17b808d0635 0x2c346c29904f5))) (q (q (w 0x1a3e11f86470c6e 0x16ae26f85ab09ad 0x8dc18081830749 0x3a413483ba874b) (w 0x1a4603a818681d3 0x152a349c53908dd 0xd1432442338466 0x19261a282fe8a97)) (q (w 0xe4a34ac3c10771 0xf6c29446978166 0x5c034800887b7 0x1a6605a862680d3) (w 0x122234dc1790341 0x110234ec1c7039a 0x2c4110469f8682 0x1a8e2fc82208d43)))) (q (q (q (w 0xb1411a85030725 0xb9e1738398846b 0x110a281c14f0435 0xd0c1c946a58396) (w 0x15be041856e8d4f 0x5160a282c30a51 0x3d203bc0770909 0x11cc2c940c98192)) (q (w 0x124c25883508587 0xd061a0844486a3 0xa3633b828d0725 0x133c27084730c89) (w 0x110a242c4d309b6 0xcc427044938392 0x12c626a833189a6 0x12a2322c0ed0775))) (q (q (w 0xff42d644a9846e 0x72c0c246778782 0x7fc1008490830b 0x170e10585c28923) (w 0x1a52354c02f01e5 0x11aa34ac39d07fa 0x10242dd46ab8416 0x1abe1e083a68d5b)) (q (w 0x1aba358c14f0829 0x50c20a46af873a 0x1122359c40f07f6 0x11261eb83a30b06) (w 0xa222c1c5dd09a5 0x58410345dd886e 0x16ba117c229045e 0x55c11645af8a72)))))) (q (q (q (q (q (w 0x73424a4157840e 0xd940db46b5838e 0x16ec2c98409080e 0x14ba1b2c4730862) (w 0x14be108853903c2 0x8bc0ee81ed02ad 0x16cc267415788f6 0x8be09e852483bb)) (q (w 0x198a1d2c3a50885 0x15342af452582f2 0x8ce11c82328cc7 0x6da11cc2db0735) (w 0x10041dc42db8422 0x1ade1f781068803 0x179a112c0bb0449 0x179e1d583a9002e))) (q (q (w 0xa221edc3d907b5 0x10421acc35906ce 0x65a157c415055e 0x4dc0f246b983e6) (w 0x1af620385ba8d77 0x104a2c0c5810011 0x55a35fc2bb027a 0xb442094157817e)) (q (w 0xb8e17182888827 0x6da163c2c706a1 0x164c1b286ad06ae 0x114410343518862) (w 0xadc2c9435788d6 0xeaa15bc43108d2 0x1892123c24701b6 0x7ac26943658812)))) (q (q (q (w 0x7bc103836483d7 0x101416e41df83be 0x18aa0fcc1e503f2 0x4b40ba42dd8782) (w 0x1ada096c06300ba 0x7942298457086a 0x41c1f9845682eb 0x51c35a41e583ca)) (q (w 0xfce204858486cb 0xdf221ac03101e5 0xe1c33e437d864e 0x114e0d6852488a3) (w 0x14c2292c4730be9 0x11c40fc42238446 0x14be0d6852e83f3 0x1a42111c1ab0445))) (q (q (w 0x11cc1a8453183b2 0x161611b830086a3 0x10422c9c4270351 0x170428e45f5821a) (w 0x12fe25f83fa8a3b 0x51e0a581470911 0x52e13a829704a1 0x9d61ad836b0511)) (q (w 0x6e2286c1df0a19 0x17e20dcc431095e 0x3ac08344af838e 0x8741b2821e8b83) (w 0x11c04180a286cb 0xe7406a856a8c4b 0x19f605684ce8c57 0xa22348c07d0011))))) (q (q (q (q (w 0x7e429946b78492 0x4c007805c8a67 0xa5c15a828880bb 0xad61ea857e852f) (w 0x15fe1ad82f10609 0x129a360c42d0341 0xd6c14446c380e2 0x1b1e1bf863a8d8b)) (q (w 0x1af2354c13d0d51 0x12842fc46bd870a 0x13a605684e88d93 0x6820afc15f020d) (w 0x40424d46cb81da 0x94c30e80a28203 0xd4e34383528937 0x137a03cc0eb00f1))) (q (q (w 0xeb230ec3910596 0x8c41ea80c5073a 0xd42ce841501ea 0x90c13e403582a2) (w 0x9413c459d879e 0xb7c14440258506 0x2f4173468785b2 0x70e10281c285cf)) (q (w 0x81607381ad0d35 0x1a6e06d824f0759 0x10942c983b50641 0x18221dac46b08da) (w 0xc9c18c4237846e 0xacc08345938706 0x10dc21c85fb076e 0xff40ae84690846)))) (q (q (q (w 0x16b2159c20b08f2 0xa4c1ef45ad87fe 0xe742e083be8527 0x137c2d580348b83) (w 0x16ae26884d7098e 0x17ee2038267076d 0x1152161c3830585 0x10b432346cd8862)) (q (w 0x5fc046806e8d9f 0xb3c01a406f85ee 0xe241c38288806b 0x1b4e0e8821a8da3) (w 0x16ea16ec3e105b9 0xfb41d645bb8706 0x1de039807687db 0x29e1c680a70725))) (q (q (w 0x110236ac37b0719 0xe0c17643d987b2 0xd361a683d88daf 0xefc1db80e707a5) (w 0x10bc19b828887b3 0xeb236cc39d04ce 0x6fa06fc18d01be 0x9f20c6c17b05e6)) (q (w 0x53435041bf85c2 0xb141a4839284fb 0x16b613385ac8d43 0x1b4a0adc15b0af9) (w 0xd7414446db829e 0x99c1c046dd86da 0x1b7e05783928703 0x42e086810b0441)))))))) (q (q (q (q (q (q (q (w 0x27a086c39d0775 0x26a036c06700da 0xcd6051809b866a 0xb52308c2f30c21) (w 0xb561c9838f055a 0xc1a163c2bf058d 0x2c432546e186ba 0x178e23b85e28c97)) (q (w 0x1b8e1a282910725 0x13e1438367009d 0x11a209cc13900a9 0x9a431a43678aea) (w 0x161c0ad84ba8aeb 0x12ee1f186ae82b7 0x18ea09cc2b90271 0x59c02d42b988f2))) (q (q (w 0x59e2d183a880b7 0x12021abc47506ad 0x5cc1af44818676 0x100c1c485d886bf) (w 0x168e1e085ac8b0f 0x9bc139801d04b1 0xe741e280e8803b 0x5fc04681a481d3)) (q (w 0xec12f859c84b3 0x16761bc852884e7 0xce22d6c0830d21 0x17aa034c30500d2) (w 0x11e42f24339849e 0x186e238861a8bb3 0x11ac0db81370a8d 0x18d623881b78862)))) (q (q (q (w 0x4e00982a304a1 0x682128c0230011 0x4ca151c46f084e 0x1912372c20103fe) (w 0x4dc0d4426584ca 0xbdc2ab842e826f 0x40c082839d02f2 0x10bc12e85dc8dcf)) (q (w 0x65c03f806b0bce 0xeac1d482a10236 0xe74075810701ae 0x10ba12ec6e702f2) (w 0x19c03581a908c2 0xe7412e83b902f2 0xea408d819680d7 0xfcc083411b81ae))) (q (q (w 0xe74373806b0236 0x994004406b82f2 0x46c1d580170bce 0x1ac0bc839d01ae) (w 0x97606d80088237 0x2406d856b0011 0x1912132c39d00d6 0xffc1fb446184d2)) (q (w 0x65c1d4828903c6 0x2400b85ed049a 0x9741d541e3873a 0x46c083854503c6) (w 0x5e41dd83b701d6 0xe74230826500d6 0x100422683f683c7 0xbd4083842f01d6))))) (q (q (q (q (w 0x9340cb82890a8a 0x36c1d583a90bce 0x1ac0bc811b0012 0x9841ce846104ca) (w 0x14e2035c1e304ce 0xf0426f411b87e2 0xbd42a941e380d6 0xa2412683ec84bb)) (q (w 0xbdc33c426581b6 0xe7412e82650012 0xeae133826902f2 0x1344167854904e1) (w 0x20400d42cf89ae 0xf0c16784c68037 0xb3e0358255078a 0x6a429c80d70d71))) (q (q (w 0x1ee0bc808d00f6 0x28402b80590275 0x7cc0f082a50a72 0x20400d8197075a) (w 0x1ec00480db049a 0x5e41ce82cf009a 0x9a403583b3075e 0x110c270401b850e)) (q (w 0x7540ee405787aa 0x65c02b84e109aa 0x36c12683ad01be 0x23418a8009085e) (w 0xe740d081a90356 0x9a403583b302f2 0x15e0f183ab0036 0x9341d640598236)))) (q (q (q (w 0x87c26a407b81b6 0x47c1cd813d0156 0x1854037832b031e 0x14e40fe819b0132) (w 0x4c0a5829f04b2 0x14e423180d7075a 0xbdc21781bd08b2 0xe7402c807b0012)) (q (w 0x1ac1d983c302f2 0x78c00d828704d2 0x14408f401380ae 0x16042b280d707e2) (w 0x824103822304b2 0x15c00981790356 0x10ba009c06b0766 0xe7414482f5086e))) (q (q (w 0x4e009826702f2 0x1a6c19982a50511 0xdb404c401b8672 0xcdc028c2490616) (w 0x2340bd818d0db2 0x17cc217801b0012 0x4c134826705de 0x142009c179073a)) (q (w 0xa2200dc33705de 0xc8419b801b0712 0x4c046817b031a 0xe740bc82ef085e) (w 0x112c15286588037 0xce406d869b032e 0xc8422f83be80a3 0x14202bc08f01da)))))) (q (q (q (q (q (w 0x1fc00d4051810e 0x10bc02b80510012 0xf040bc839d05de 0x65a00dc01300d6) (w 0x4da028c0d703ea 0x5e408385c101d6 0x4d42e040578026 0x4540ed856500b3)) (q (w 0x4c0bc81ab0baa 0x1ee21c84c880df 0x104203fc0d70ccd 0x26626884df029e) (w 0x81c2b280d70b79 0x6ac365813501bf 0xe7407683bf02f2 0x4c406f41158026))) (q (q (w 0x16206fc1ab0a0a 0x13040ed856503ce 0x45406f80670012 0x4c0bc81ab00de) (w 0x15e4340832a80b3 0x1ac1e1808d05ee 0x22033c01b0026 0x1be0bc85a5011e)) (q (w 0x2ac09c805d0b55 0x65c1d681c50b6e 0xf54047800901b6 0xfe432d84110576) (w 0xe74037819d077e 0x53c00983c302f2 0x1ac1e281e30782 0xad4223405d80ce)))) (q (q (q (w 0x1384267834f05fa 0x7f40d480eb03c2 0xe740cb81c50436 0x6a2037c14f02f2) (w 0x35c07880e10a72 0x1740378179018a 0x16da02ec1e3029e 0xe0c23f406f838a)) (q (w 0x6a41d881c108d2 0x5e402b85390872 0x15e02c806b0782 0x1ac1e2805d09a1) (w 0xbfa02ec01b09b2 0x19fc10d40d7869e 0x6a41fc81fd0822 0x35c0ee80ed077e))) (q (q (w 0x53c038817909c2 0x15a403f40df89b2 0x114402b84070512 0x138c2d980ed077e) (w 0x37c27784f101ae 0x78c00d8013073a 0x174038806b078a 0x23c06b81dc80af)) (q (w 0x15c26c807109c2 0x16426a801b00ba 0x3ac0ce866280af 0xfbc28f810680b3) (w 0x5c0cd8097075a 0x15340cb81910b66 0x99402c83bf0816 0x974047800901b6))))) (q (q (q (q (w 0x15c0098179073a 0x11940d44017811a 0x99400480ed077e 0x4c00b825d0712) (w 0x19c1ce817900ae 0x994045805080b3 0x1af423981f70a72 0x16418f832b0586)) (q (w 0x5c12e80670862 0xf0c009801b00ae 0x4e1ce817900d6 0xa0a00bc0b10995) (w 0xb7200dc23f05be 0x661f086af0032 0xe3c1c8833f0d09 0xf143154051851e))) (q (q (w 0x1661b881e480af 0x1ea003c007009d 0x21424d404f8846 0x19e03e852280bb) (w 0x10ec2be80950385 0x11dc21b86c680d7 0x155c09483b880f7 0xb14353407f8846)) (q (w 0xe741e185188117 0x25e1c1802a812b 0x18c203ec07d0ca5 0x6fa06bc2f106aa) (w 0x16340bb40db8482 0x8b4114811106ce 0xb5c30740df8416 0x4561bd84a08223)))) (q (q (q (w 0x44a08dc1790349 0xb4434b411383de 0x4c6118858a8253 0x57a09ac24b0619) (w 0x342a1413782d6 0x1a7a006c42901ba 0x4ee25b828507be 0x52e08385570aa1)) (q (w 0x37a0afc43108fd 0x37e23d815702b6 0x8e20abc3e30839 0x10dc235415b870a) (w 0x5de165857282d7 0x5ee269801309f1 0x10dc1c380930a59 0x63612f82788127))) (q (q (w 0x13620c7c3830b5d 0x64627084cf0a62 0x27a0d2c67509a5 0x6fe0f681bd866a) (w 0x5aa0e0c5a909a5 0x31c1d141c386fe 0x78e0e9848883b7 0x164206fc0bf01bd)) (q (w 0x82c08941e58422 0x79e04d809e8227 0x14a20f7c1e10145 0x1b7409a41f78522) (w 0xa5c14041358512 0xe92104c27f077a 0x101c31e422387ae 0x8e617886e08453))))))) (q (q (q (q (q (q (w 0xa601180290411 0x82620383890a8d 0x1f2124c2750a19 0x1a4183425d86c6) (w 0x134a034c43306b6 0xddc14e41e983d2 0x9962ae841e84bf 0x9d605d81730cb9)) (q (w 0x19e1b6832500cd 0xc2213fc4c109a5 0xf1c32a4281884a 0x1a3c2bb8008850f) (w 0x1a32147c2ef0c8e 0x8fc14783050046 0xc942838289063a 0x8e192862105de))) (q (q (w 0x11a2147c08509a5 0x7ba095c4050256 0x42c3114085810a 0x7be0f984d28217) (w 0x134a065c0cb09a5 0x65c2694195832a 0x6660cc84d2832f 0x134a044c1810111)) (q (w 0x21c26940818102 0x6c60d884d2810f 0x134a068c0d109a5 0x5e426941ad835a) (w 0x34e06984d282f3 0x134a0f9c1f509a5 0x78426941f58abe 0xa462cb84d283c3)))) (q (q (q (w 0x134a14bc54d09a5 0x174426941a38346 0x94e12984d2853f 0x134a15ac50b09a5) (w 0x17cc26942cf8a22 0xb7626184d285a3 0x134a17ac58f09a5 0x60406e42fd8c66)) (q (w 0xc2630684d281bb 0x134a0c9c19309a5 0x6ac269430b8892 0x7760ee84d28357) (w 0x134a195c45309a5 0x91c26943338a5e 0x81610284d2848f 0x134a02ec05d09a5))) (q (q (w 0x16cc26943358c22 0x4e00984d2866f 0x3208dc11b09a5 0x214269400d8302) (w 0x11bc0af846c810b 0x10a42fb83bc82bf 0xe242fd84070846 0xa6c144418184ce)) (q (w 0x13742c484de86ab 0x816199820486b7 0x183a0f1c1c903c5 0x67c004846f0762) (w 0xbdc212831f005a 0x141a016c2610632 0x9ea0cfc2ef064a 0x184c18e425184a2))))) (q (q (q (q (w 0x10dc1c3846684f7 0x6fe08181be863f 0x322089c4750225 0xf341d340338066) (w 0xf7a064c24107c6 0xde42504241852a 0xa561c9838f058a 0xb161e686870505)) (q (w 0x61435280c70481 0xa641ba40ff81fe 0xd9e0ec81868483 0xdc626d848b0725) (w 0xa221bac07106cd 0x96c121864f0afe 0x19b4267837509c2 0x2c006864284b7))) (q (q (w 0xa22006c2430082 0x24064803b0ca2 0x1f421482f101ba 0xf3412183050ade) (w 0xb64139403b84b6 0xbcc14480dd0012 0x63203ec3cd0486 0x190a064c28905b2)) (q (w 0xd74064807d0d22 0xf3412d803b06da 0x34162407d8486 0x96c01d835d00fa) (w 0x22006c3cd0486 0x8e421480c9048e 0xf3414785410c86 0xee121800d066a)))) (q (q (q (w 0x90c00683350011 0x32416f802480fb 0x91c21482b48193 0x90c064807c81bb) (w 0x1f61e6800d01ba 0x35c01d82bb06e1 0x2401282e90676 0xc1419a83cd01ba)) (q (w 0x1f41788243001a 0x11e430c400d864a 0xee1b384ce804b 0xb6a03ec5df0345) (w 0x18fa064c43108ba 0xdb430b40d788ee 0x6361a5844481bb 0x98c305838700d1))) (q (q (w 0x28a011c51b0046 0xb2040c0470102 0xdf41c1832705ae 0xbdc0468320805b) (w 0x8e603b82fe8347 0x115a121c2cb058d 0x11cc2dd82c30d76 0x7442db424786d2)) (q (w 0x96e26a84df09c2 0x136a139c00b0ae1 0x2ac05a808506c6 0x1344008814f043e) (w 0xa3c0f08193053e 0x7441ad401189aa 0x84426c8011010b 0x135433584cf081a)))))) (q (q (q (q (q (w 0x1622008c1fd0416 0x23c19b419383a2 0xe8214fc3330656 0x12b407982d304da) (w 0x2d425f848f024a 0x1ac410f82af07ba 0x134404c814f0c96 0x124c34f8193053e)) (q (w 0x133c20685390212 0x135426e83d70cd6 0x4600881fd0416 0xaec298856d099d) (w 0x4e412a802f04e2 0x145406780e901fa 0x145c07383c50d12 0x1b4c36d813d09a2))) (q (q (w 0x87405580b1098e 0xbe00981d1073a 0x136c23285df05d9 0x134405a868900ae) (w 0x7440fe86db043a 0x136410584d50026 0x82c26a8539005e 0xb9a008c01103fa)) (q (w 0xcec132402f864e 0x15409c815b00af 0x12c2b680630042 0x136c26382eb08ee) (w 0x2ac05a80b1027a 0x19ac267821d0436 0x4e402b80a28133 0x15b4031802103ba)))) (q (q (q (w 0x136c175805788ee 0x133c02580ab016a 0xbac05e80568147 0xa5202bc4cf0096) (w 0x17342ce40e98b9a 0x14ac0ee405180a2 0x5e426781ad0666 0xd1418182d4824b)) (q (w 0x1c414784d90dc6 0xf1c174810e82b7 0x3a41a48050821f 0x56c0cb810f09ae) (w 0x136c2fc813f0946 0x4dc0518057043e 0x724268864b098e 0x2642678125038a))) (q (q (w 0x82c26a81fd0cd6 0x14e4084820f0422 0x5e400884df07fa 0x26202bc01309ba) (w 0x4426f805703a2 0x13540fe82110a72 0x169c20940118416 0x136a02bc4df098e)) (q (w 0xc540d440998706 0x3a613085928147 0x173a087c1e90331 0x4960f582cf054a) (w 0x89a069c0d309a1 0x4de10381070b32 0x56e0ec834b088d 0xe242fd84230571))))) (q (q (q (q (w 0x8bc14d41938512 0x1a4305419788d2 0x1a613182ef0c9e 0x6f208fc169023d) (w 0x40c0f7804b00da 0x1b6194825c8097 0xb7414883950259 0x79431781e108ee)) (q (w 0x11c102801302f2 0x101c21c846e8207 0x20404f83590136 0x99c144409b808e) (w 0x10242378437009e 0x40c0ce809b03c2 0x131c00380110096 0x2c4004848503ba))) (q (q (w 0xe0c1c580ab0426 0x19f4056808f011a 0x12e05a84da800f 0x2d42744007800e) (w 0x20410781e6809f 0xcdc004809b008e 0x189403680088103 0xa02ec36300ba)) (q (w 0x16140328033086a 0x137426f8081029e 0xb426b838301c2 0x3ac0f0805d09b2) (w 0x5e400881a901da 0x27424284d10026 0xe0c338832b0716 0x12140588011098e)))) (q (q (q (w 0x27400380ab0716 0x5a001c04b0cfa 0x10c428e4007816a 0x14a41fc85f4802f) (w 0xe3c1bb837908de 0xb61c982c10592 0x73434e85cb0a51 0xf442684033816a)) (q (w 0x196041813480bb 0x92036c2e504e9 0x10c41ab4025841a 0x20e23b818e8103) (w 0x134204dc16109a1 0x594268409f82c6 0x2c606684d0815b 0x1342065c0cb09a1))) (q (q (w 0x5bc26840cd82da 0x40e1e284d081d7 0x1342096c3cf09a1 0xf2c26841358792) (w 0x58e0d784d082c3 0x13420b2c1b109a1 0x564268416d82e2 0x10e02184d082b3)) (q (w 0x134201ec03d09a1 0x3442684037806e 0x5be0d684d081a3 0x134207bc0f709a1) (w 0x39c26840e381c6 0x33e06784d081cf 0x134206ac0d509a1 0x39426840418082))))))))) (q (q (q (q (q (q (q (q (w 0x3ee07d84d081cb 0x134207cc0f909a1 0x3bc1e940fd81fa 0x116077804482e3) (w 0xeea077c33f0b69 0x153c0c5418f81ce 0xf54221418b888a 0x62e0c580c5075a)) (q (w 0x18a0ccc1630459 0x126024809f007a 0x2b60568159020d 0x16520acc4710a65) (w 0x17a0cec0e702c6 0x43a010c0630042 0x2c0224063851e 0x6b605880f8821f))) (q (q (w 0x13740d7c3d703b5 0x39404781a68363 0x17fc348830c834f 0x6620dec2ef064a) (w 0x1b7431c41998416 0x18841ae80928393 0x12aa049c19f0392 0x5d408e41cd83a2)) (q (w 0xadc1158119025e 0x15aa08ec1f10906 0x4be081839d01aa 0x15c203ec20b00f9) (w 0x5b40034175849e 0x76e0078272800f 0x113c14b82990255 0x4ae21883e7002e)))) (q (q (q (w 0x1d606380750311 0x1d409a80ad06a9 0xff4107815909ca 0x186c27a812b0cde) (w 0xff418f858709f2 0x82c0b181a680eb 0x69e18f8288815b 0x1fa0eec2090491)) (q (w 0x1fe1fe85e30832 0x102408380cf0acd 0x5ac23684390512 0x167a083c39d08d6) (w 0x3661f880d9049a 0x5ae11481c30511 0x1b3a05fc0bf0d05 0xa22044c17f0112))) (q (q (w 0x11ac20b8437054e 0x33c1d441c388da 0x32c0fa40cf87de 0x34606881948197) (w 0x5bc072808f0235 0x5bc0f980ca81cb 0x51e0a382848197 0x1420cac15909cd)) (q (w 0x14610e81210bde 0x133a090c2bd0da9 0x78633e821d039e 0x782080c1010405) (w 0xb0c1f481fd048e 0x19ea041c08309c2 0x6da0f0c1b70a4a 0x11dc0f041b78cf6))))) (q (q (q (q (w 0xd1409441e18706 0x79616085c88253 0x7fc01981470441 0x79425083650402) (w 0x137c019c5b90b7e 0x7ae26d84d50096 0x115c1c383e90b5d 0x11c42c381190512)) (q (w 0x566270815903f2 0xa5a019c0b50065 0x177c0d0827f01c6 0x5bc06584b30a72) (w 0x1c432440cb82f2 0xabc0fb841483df 0x4a426341f18d3e 0x60c324412989c2))) (q (q (w 0x13742c485c70307 0x33411241f389c2 0x56e1eb815a819b 0x13f20fac3490989) (w 0x7de27984f9046e 0x14e40a5842d0145 0x4341f9839d019e 0x122051c0e70206)) (q (w 0x52c18d8009072e 0x39c0d4842d02fe 0x40c23083f30706 0x1afc07e4049873a) (w 0xc4c06a803d0732 0x131c05e80490bbe 0x133c08383590cae 0x135c26f85310022)))) (q (q (q (w 0x434051838309c2 0x40c1dc83f90302 0x1260f5839d01ce 0xcb42ad8243081d) (w 0x164123828907aa 0x190410783f9099e 0xb0c2dd86bd0d5a 0xe0c26e84e108e6)) (q (w 0x7442c484dc80b3 0x12426b84df00b2 0x22024c4d503d6 0x166c08882f70052) (w 0xc9c1be826101d2 0xa60f5804902c2 0x65a00cc0190cc1 0xc7c144829b000e))) (q (q (w 0x1384218858708e2 0x6a2003c13507fa 0xee428485fd062e 0x1c07380110a42) (w 0x1e014813507fa 0x12601484ed0d29 0x13ec2c38075034d 0x8dc1fe840d09fa)) (q (w 0x13cc27b804909f2 0xa1a003c029000e 0xa400383fd01ce 0x1fc2fd82e2800f) (w 0x11dc1c1863b0846 0xa409a800700f6 0x77c0898136800f 0x109c0be84e108ea)))))) (q (q (q (q (q (w 0xa60038163033a 0x40c26b823709b9 0x26c05880fa8093 0x12428484090296) (w 0x964360842b0012 0x58c073819d015a 0x136c01480070416 0xe1c08c83728053)) (q (w 0x77c040850d002e 0x63a00bc4750412 0x584130819d0856 0x64a014c0070052) (w 0x1261fe8479063e 0x1660ce84270af5 0x1372003c0070052 0xa626f84d70446))) (q (q (w 0x1d600380cb09c1 0x5bc07380110341 0x1e03a800702f2 0x161c238812b034d) (w 0x1ee28783fa80eb 0xc2a03ac07509c1 0x137403fc34503de 0x4d414d80488103)) (q (w 0x126075847907fa 0x2f61c18473036d 0x1362065c38306a1 0xd240a34007800e) (w 0x8840ff832f06f6 0xb2c32f86270726 0x12bc10e40cf816a 0x9dc34540d5843e)))) (q (q (q (w 0xfc01c80090346 0xfe03982fe8073 0x50c1ed81cb0369 0xc42b0801f01e6) (w 0x129425e82390d66 0x29c1bc80a50942 0xe4c0bb834d0242 0x61a00fc3450596)) (q (w 0x95c138407780ee 0x472052c2bf0062 0x15c26780bb0d86 0xddc1fc829d09ba) (w 0x11d42e183f50416 0xcc27084d5002e 0x1ac02d4017800e 0x36c0048289008e))) (q (q (w 0xe605d80390346 0xa2411586a901b5 0x15f401c838708b6 0x102407080ed004e) (w 0x54c04a83c3080e 0x440f980bb04c2 0x4a426a84cf09ae 0x14c421e8033003e)) (q (w 0x137c26d8017000e 0x140c29e8410802f 0x15ec26a401f829e 0x19ec1fc81fd003e) (w 0x10c435e85bb0586 0x1384003801708e6 0xbc05284d6803f 0x1dc1ed82ab06b2))))) (q (q (q (q (w 0x124433e84c703e2 0x9f41a0820103fe 0x53c2ac86d30b6e 0x1c00b838303a2) (w 0x3640144027803e 0x3a42ef84090aae 0x10941da846d02d6 0x135423d857b0416)) (q (w 0x9c00f80170706 0x804016401789be 0xcec10f81fd0366 0xfe420883d508aa) (w 0x87c0e281fd02be 0x1c0a782130b6e 0x5c258804b0862 0x1044093807a803f))) (q (q (w 0xcec19e86cd07aa 0x149c10f838f0582 0x53c02585b7038a 0xddc36884b10516) (w 0x10c400b8007003e 0xf6a00fc4e109b6 0xab422085b90402 0x53c10f838f0726)) (q (w 0x133a013c3450bc2 0x1fc26e80af05fa 0xa60d5817900fa 0x202013c02709a9) (w 0x7c01381ab0026 0x1352013c007002e 0x7c01380030052 0x7c200fc4db002e)))) (q (q (q (w 0x17bc1eb81d30402 0xc26e85b7043e 0x37a013c14f0026 0x138401384d50356) (w 0x5c00f80cb000e 0xd3c0fd84dc804f 0x9c27084cf0026 0x5e00b801f0196)) (q (w 0x5442d080350a75 0x136400b84de803f 0x9e001821e802f 0x16e404585cd0941) (w 0x129c1a1823c8053 0x4039803f0602 0x176c12f84ce8003 0x5c0ac84db09c2))) (q (q (w 0x11f4267402d83fa 0xe1c14e828909aa 0x5c2ed858706ee 0x452017c4db09c2) (w 0x1254371854b01de 0x80405a822103a6 0xce26d802d03fe 0xd60ae84870455)) (q (w 0x3c201cc3450889 0x72c08081230306 0x13ca02bc03903ae 0x16e15984f9068e) (w 0x69202bc057000d 0x5c23c85830c52 0x15c035c34509aa 0xb626d802d0066))))))) (q (q (q (q (q (q (w 0xd143048293088d 0x11dc1c185e48067 0xb60fe8017005a 0x13542c180bf0321) (w 0x10dc144801708ee 0x11dc1c180d708d6 0x193426d40578586 0x1de0e8800280e7)) (q (w 0x59a03dc02d00e5 0x11041e0869507aa 0x10f400b800703ee 0xff42fe85e9068a) (w 0x1ec017801709ee 0x1f42ec801680fb 0x1fe03d84d480fb 0xddc1c780ab0069))) (q (q (w 0x136c1a2801708f2 0x1ec017807d00fe 0x1f610584d4806b 0x86a01ac03500f6) (w 0x8ca03bc21f00ee 0x1f401740318062 0xd40418016805f 0xb403b802d004e)) (q (w 0x9c02b8016804f 0x9e013807d006a 0x661a3801909fd 0x1982016c2b302f5) (w 0x13aa01ac5db0902 0x190410b803502b2 0xa601480d4806b 0x2d40144057800e)))) (q (q (q (w 0xdec15880a88053 0xb5415e813a80ef 0xcc10c86e30726 0x4cc24484a3096a) (w 0xce1a285e1092a 0x24403b828d0941 0x15c000848d0b72 0x128c05a82d48003)) (q (w 0x178411d82370bf2 0x4fc0a683450066 0x7f401a40338292 0x5c00c80130052) (w 0x1332009c007004e 0x107c0ca82e50952 0xc7c14483e70c06 0x4f400384710b0e))) (q (q (w 0x6600b83fd004e 0x71c10c82150001 0x12ac35a849d0d3a 0x53432080190a02) (w 0x9c003813f0026 0x136c00b83fd00ea 0x12ec1444001805e 0xaec0ab4013886e)) (q (w 0xddc1c3838d0512 0xa241f286688033 0x17c421b85570026 0x6421e82b307e6) (w 0xff41a283c10b46 0x4e00b8027027a 0x9c413783790061 0x107409082bb071a))))) (q (q (q (q (w 0x4c29c805b07ca 0xd141fe813d007e 0x1c01380010066 0x9541e0839f081a) (w 0xf0401680170cee 0x9c0008033073e 0x4e00b840d000e 0xddc1c785550071)) (q (w 0x13e423c820b0bb2 0xf1c26b4019868a 0xf5426a84790836 0x6411b80c70746) (w 0x401983fd027a 0x5c2068007004e 0x1c019806b0026 0x40138017081a))) (q (q (w 0x78400b400189b6 0x11b400884e10002 0x423b838307fa 0x22000c4d9002e) (w 0x8a003c037007a 0x18d2009c32505de 0x5e30d85870d8a 0x34200cc1d50319)) (q (w 0x8e2ef817902de 0x1372009c01309c1 0x744067402782b6 0xb623a81dc8053) (w 0xd4a017c24b0551 0x189c1c9832f046a 0xbec04e80b503ca 0x138405184dd0596)))) (q (q (q (w 0x42e984d709be 0x6a413485368063 0xce07385df0642 0xf4061813900c1) (w 0x4f40af8033000a 0x73c05b822103fa 0x131c018804f099e 0xbbc27084310172)) (q (w 0x135426d85d309be 0xa426f40058002 0x177a014c4db09aa 0x66c04f8007035a) (w 0x1a4c0d18321098e 0x101c13380b902be 0xa427080050862 0x136c26b84df09aa))) (q (q (w 0x407385d305de 0x138429f84dc800b 0x3042e281c509be 0x3c2f5833b0dba) (w 0x2c407c80070016 0x101c204814b0136 0x964151842b025e 0x58c016819d0066)) (q (w 0x39c17780050416 0x21427040058002 0x135405e8001025e 0xe0436b85df00b2) (w 0x417780050646 0x17ac09884dc800b 0xa3c36e80c501a6 0x1e26f816500c6)))))) (q (q (q (q (q (w 0xb2c267834b0dbd 0x21c011400b89be 0x39412c811b0012 0x400280e702de) (w 0x14b429a860a800b 0x67c19281c90126 0x8e00b84e0801f 0x74408580510441)) (q (w 0xc623c8198805b 0xee42fe801109c1 0x5c1fe813501ce 0x1ca002c001000a) (w 0x196c1fc846f03fa 0x135421882cb029e 0x4600284e109ae 0x137c00885c309c1))) (q (q (w 0x4e00980008023 0x46009801109b5 0x44009c02909ad 0x13741ce818a8053) (w 0x1acc11883d7087e 0x123c24f84b9003a 0xe4c07781e5094a 0x17aa00ec2cb03ea)) (q (w 0x158c36e82310b5a 0xc8412a826904ce 0x5d40d8403385de 0x71408281e6806b) (w 0xce4127818b0296 0x189201bc2ef073a 0x1e40c0857d0dba 0xd4189803702e2)))) (q (q (q (w 0x2342d68047037e 0x131c019808f0bbe 0x2ac05780b3099e 0x135c00282ef003a) (w 0x137c00880290002 0x61c0388034803b 0x3c26f84cf03b2 0xc942eb83190bbe)) (q (w 0x400282ef003a 0x8c008c4db0022 0x1a84364401d8002 0x173407785ef0442) (w 0x7426a81d10096 0x14a2014c4d7000a 0x3bc07a81850282 0x152426380c50b9a))) (q (q (w 0x8ac1af811f0156 0xbe426781ed00a6 0xa2c0b4810908f2 0x100c14484d707d6) (w 0x82c355846d086e 0x7401484790c02 0x137200ec011000a 0xce26a8029839a)) (q (w 0x6c0e181c5030d 0x76c3058071002a 0x1aac21b82810c6e 0xcc23c86010416) (w 0x1a2c004824509c2 0x67c006802b0632 0x14177801d064a 0x136c0008011002e))))) (q (q (q (q (w 0xc03785268023 0x12c421882cb029e 0x8c00284e109be 0x5600884d70002) (w 0xc9418c806909c1 0x5600082ef002a 0x88410f820103c5 0x173414284a10bf2)) (q (w 0x5e35080ef0bde 0x4400284d50006 0x7040054003802a 0x4400a80030b06) (w 0x42e984d70002 0xd8431b400389b6 0x1b5c04680090702 0xc19182ef012e))) (q (q (w 0x2bc1b740038002 0x135434c84de800b 0x116c0dc400b89b6 0x10ac0be83d90992) (w 0x186c18783110352 0xe1c144836b0192 0x2240d440118712 0x18dc2ba85ad0bbe)) (q (w 0x39c0518011060e 0x4177836b0192 0xc1c483870512 0x1adc2f5401184d6) (w 0x4600884e0802b 0xddc30d81250015 0xe241c382890706 0x4427080010006)))) (q (q (q (w 0x83407b822c8023 0x17c09c80550842 0x13403680bb0042 0x3ac33284c705ca) (w 0x264001401d88f2 0xc1c180128047 0x15f407182588027 0x131c02680cd0142)) (q (w 0x189c0b180ab0166 0xa241bb86dd0b5a 0x2b40018389070e 0x44009820b09be) (w 0x133a009c26b0002 0xc1bb8013022e 0xc1c184db0022 0x177c24b80088027))) (q (q (w 0x1354025802c8013 0xe1c144828b0706 0x8c00880030712 0x2a009c0130092) (w 0x2e001838306ee 0x5b415081350c3d 0xdb426382bb0bd6 0x133c3328391051e)) (q (w 0xddc26a80b50032 0xa24009800b0022 0x40018389070e 0x66001838309b6) (w 0x189c0578007099d 0xe24008837709be 0x6400080130006 0xd2c00e84ce800f)))))))) (q (q (q (q (q (w 0x1c17a80ab071e 0xe1c144801106ee 0x640b280030712 0xc1c184db0026) (w 0xc1bb861c800f 0x4400284e08023 0x19ca002c00b0002 0x3b40c583bf087e)) (q (w 0xc142d6830f073a 0xe1c17786b7002a 0x4405784cf0dba 0xe341c48001000a) (w 0xc1bb84df0596 0x71403880dc8027 0x137406385890312 0x133c33284c70026))) (q (q (w 0x4405580af09be 0xa241bb8001000a 0x1c0018389070e 0xa3c0f480dc800b) (w 0x2bc008c4c7099e 0x137c313801f0156 0x2c00383770662 0xe241c38289000a)) (q (w 0x1382002c0010006 0xe1c14480050c36 0x2e00080030712 0x3fc26a81d10d45) (w 0xa2c0dd84a1096a 0xe1c1448005081a 0xcfc1c882bd0712 0xc1bb8007071e)))) (q (q (q (w 0xbc01240138016 0x8402a8045021e 0x2ec026801980be 0x133c263817300da) (w 0xaec166833b0026 0x41c8838f0c0e 0xe241c3828906ee 0x1c002826b0006)) (q (w 0x12c26a400b8016 0x1341b680188027 0x133c172817300da 0x4c33280af098e) (w 0xe0c1bb800b0156 0xa24002800704d6 0x40018389070e 0x4e00b84d48017))) (q (q (w 0x5426380bb04a5 0x133c14781e90cca 0x4c1c7833b0696 0x1c135837705de) (w 0x1430d800b09c2 0xc1c483870512 0x4426a40058002 0x2ac02580b3015e)) (q (w 0xe0c000800b000a 0xc1c483870512 0x16001838309b6 0x1e270864f09ad) (w 0x122424c85b102a9 0x88410e82010dca 0x7442f7810b028a 0xe4400384d501de))))) (q (q (q (q (w 0xa2414583770002 0x140018389070e 0xa2400380008017 0x140018389070e) (w 0x4b412082828023 0x10401383250c5a 0xdb403281bc8027 0x1426b823f064a)) (q (w 0xc1c483870512 0x4c00440158002 0x133c28980ad0416 0x10f41098383002a) (w 0x4426b823f09be 0xe1c14480050016 0x2600080030712 0x10c00780c10061))) (q (q (w 0x8fc16f801b04f2 0x3ac26b805d064a 0xe0c000800b0012 0xc1c483870512) (w 0x193c12d4009800a 0xa24002800909ae 0x40018389070e 0x1c00680288017)) (q (w 0xe1c144800509ae 0x2c00080030712 0xea005c00909aa 0x18b4336836d00e2) (w 0x1c00481af09ba 0xc1c483870512 0x137c000800509ae 0x1426b800b0c0a)))) (q (q (w 0xc1c483870512 0x194128831c800f 0x133c170800f00ce 0x2bc192823f098e) (w 0x400384d70166 0xc1c483870512 0x90413d4007800a 0xc1414782d10a5a)) (q (w 0x193c11f8647066a 0x1c26b83250612 0xa241c1800105de 0x140018389070e) (w 0x1838309b6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2111713 : (runProg 5 (evenMask 217) (s2111713,get4 s2111713 0) p2111713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h15 h28 h44 h52 h59 h60 h64 h76 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u91 := (R (R (R Z3924 u12 12) u27 27) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u107 := (R (R (R Z3930 u12 12) u43 43) u76 76)
  have u115 := (R (R (R Z3933 u12 12) u51 51) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u127 := (R (R (R Z3939 u12 12) u63 63) u76 76)
  have u211 := (R u212 Z3335 212)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2111713 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u15 Z1561 15),(R u115 Z2839 115),(R u1 Z5 1)⟩,⟨Z502,Z1869,Z3317,Z502⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z4146,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1288,(R u107 Z2413 107),Z1288,Z1288⟩⟩,⟨⟨(R u65 Z115 65),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2910,(R u65 Z115 65)⟩,⟨Z719,(R u101 Z1937 101),Z3661,Z719⟩,⟨(R u21 Z1131 21),(R (R u107 Z2222 107) u123 123),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩⟩,⟨⟨Z183,Z1750,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z183⟩,⟨(R (R Z825 u76 76) u79 79),Z2019,Z3854,(R (R Z825 u76 76) u79 79)⟩,⟨Z1188,Z2335,Z1188,Z1188⟩,⟨(R u85 Z1493 85),(R u115 Z2674 115),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨Z404,(R u115 (R u107 Z1799 107) 115),(R u127 Z3252 127),Z404⟩,⟨Z936,Z2050,(R (R Z3938 u12 12) u76 76),Z936⟩,⟨Z1219,Z2366,Z1219,Z1219⟩,⟨Z1532,Z2790,Z1532,Z1532⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u91 Z1584 91),(R u127 (R u115 Z2850 115) 127),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R Z506 u76 76),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3328,(R Z506 u76 76)⟩,⟨Z1076,(R Z2167 u122 122),Z1076,Z1076⟩,⟨(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R u127 (R u107 Z2425 107) 127),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z128 65),Z1655,(R u121 Z2942 121),(R u65 Z128 65)⟩,⟨(R (R u15 Z748 15) u143 143),(R u101 Z1941 101),Z3668,(R (R u15 Z748 15) u143 143)⟩,⟨(R u85 Z1156 85),Z2260,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z2589 u122 122),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩⟩,⟨⟨Z285,Z1755,(R (R (R Z3184 u58 58) u64 64) u190 190),Z285⟩,⟨Z899,Z2025,Z3896,Z899⟩,⟨Z1193,Z2343,Z1193,Z1193⟩,⟨Z1504,(R u115 Z2680 115),Z1504,Z1504⟩⟩,⟨⟨(R u65 Z437 65),(R u115 (R u107 Z1811 107) 115),(R u127 (R Z3259 u123 123) 127),(R u65 Z437 65)⟩,⟨(R u115 Z972 115),Z2056,Z3952,(R u115 Z972 115)⟩,⟨Z1223,Z2371,Z1223,Z1223⟩,⟨Z1538,Z2794,Z1538,Z1538⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 (R u91 Z1597 91) 127),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u65 Z67 65)⟩,⟨(R Z643 u5 5),(R u37 Z1908 37),Z3521,(R Z643 u5 5)⟩,⟨(R u85 Z1104 85),(R u107 Z2203 107),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R Z1336 u122 122),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩,⟨⟨Z151,Z1712,(R u127 (R u121 Z3132 121) 127),Z151⟩,⟨(R u15 Z785 15),(R u37 Z1962 37),Z3746,(R u15 Z785 15)⟩,⟨(R u85 Z1166 85),(R u101 Z2304 101),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1431,(R u115 Z2627 115),Z1431,Z1431⟩⟩,⟨⟨Z292,(R Z1760 u97 97),(R Z3206 u122 122),Z292⟩,⟨Z923,Z2031,(R (R Z3922 u12 12) u76 76),Z923⟩,⟨Z1201,Z2353,Z1201,Z1201⟩,⟨Z1513,Z2692,Z1513,Z1513⟩⟩,⟨⟨Z459,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u127 Z3292 127),Z459⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u121 Z2096 121),Z4032,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1227,Z2375,Z1227,Z1227⟩,⟨Z1542,Z2798,Z1542,Z1542⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1620,Z2906,(R u65 Z71 65)⟩,⟨(R (R Z668 u69 69) u79 79),(R u101 Z1933 101),Z3545,(R (R Z668 u69 69) u79 79)⟩,⟨(R u85 Z1109 85),(R (R u107 Z2217 107) u123 123),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R Z1340 u122 122),Z2483,(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩,⟨⟨Z174,Z1727,(R u127 (R u121 Z3144 121) 127),Z174⟩,⟨Z797,(R u101 Z2000 101),Z3820,Z797⟩,⟨(R u85 Z1171 85),Z2325,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u85 Z1481 85),(R (R u115 Z2642 115) u123 123),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z396,(R (R (R Z1791 u33 33) u43 43) u51 51),(R u127 Z3241 127),Z396⟩,⟨Z928,Z2043,(R (R Z3929 u12 12) u76 76),Z928⟩,⟨Z1215,Z2359,Z1215,Z1215⟩,⟨Z1519,Z2767,Z1519,Z1519⟩⟩,⟨⟨(R Z480 u12 12),Z1865,(R u127 Z3299 127),(R Z480 u12 12)⟩,⟨Z1036,(R u121 Z2109 121),Z4071,Z1036⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u15 Z2386 15),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z1546,Z2806,Z1546,Z1546⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1575 u27 27) u63 63),(R u127 Z2840 127),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z503,Z1870,Z3318,Z503⟩,⟨(R u85 Z1062 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z4163,(R u85 Z1062 85)⟩,⟨Z1305,(R u127 (R u107 Z2414 107) 127),Z1305,Z1305⟩⟩,⟨⟨(R u65 Z116 65),Z1634,(R u121 Z2939 121),(R u65 Z116 65)⟩,⟨Z723,(R u101 Z1938 101),Z3663,Z723⟩,⟨(R u21 Z1140 21),(R u107 Z2250 107),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩⟩,⟨⟨Z186,Z1752,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z186⟩,⟨(R (R Z826 u76 76) u79 79),Z2020,Z3866,(R (R Z826 u76 76) u79 79)⟩,⟨Z1189,Z2340,Z1189,Z1189⟩,⟨Z1496,(R u115 Z2676 115),Z1496,Z1496⟩⟩,⟨⟨Z405,(R u107 Z1800 107),(R u127 Z3253 127),Z405⟩,⟨(R u91 Z967 91),Z2051,Z3943,(R u91 Z967 91)⟩,⟨Z1220,Z2368,Z1220,Z1220⟩,⟨Z1533,Z2791,Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 (R u91 Z1586 91) 127),(R u115 Z2851 115),(R u65 Z63 65)⟩,⟨(R Z507 u76 76),Z1905,Z3412,(R Z507 u76 76)⟩,⟨(R u21 Z1080 21),(R Z2168 u122 122),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2435,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z129 65),Z1656,(R u121 Z2943 121),(R u65 Z129 65)⟩,⟨Z777,Z1958,Z3670,Z777⟩,⟨(R u85 Z1157 85),(R (R Z2275 u76 76) u124 124),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u91 Z1421 91),(R Z2591 u122 122),(R u91 Z1421 91),(R u91 Z1421 91)⟩⟩,⟨⟨Z287,Z1756,Z3192,Z287⟩,⟨Z920,Z2028,Z3909,Z920⟩,⟨Z1197,Z2345,Z1197,Z1197⟩,⟨Z1507,(R u115 Z2683 115),Z1507,Z1507⟩⟩,⟨⟨(R u65 Z441 65),Z1818,(R u127 (R Z3260 u123 123) 127),(R u65 Z441 65)⟩,⟨(R u115 (R u91 Z980 91) 115),Z2057,Z3959,(R u115 (R u91 Z980 91) 115)⟩,⟨Z1224,Z2372,Z1224,Z1224⟩,⟨Z1539,Z2795,Z1539,Z1539⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1606,(R (R (R Z2884 u52 52) u64 64) u184 184),(R u65 Z68 65)⟩,⟨Z651,(R u37 Z1911 37),Z3522,Z651⟩,⟨(R u85 Z1106 85),(R u107 Z2205 107),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R Z1337 u122 122),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩,⟨⟨Z157,Z1723,(R u121 Z3137 121),Z157⟩,⟨(R u15 Z786 15),(R u101 Z1985 101),Z3756,(R u15 Z786 15)⟩,⟨(R u85 Z1167 85),(R u101 Z2310 101),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u21 Z1449 21),(R u115 Z2630 115),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨Z293,(R Z1761 u97 97),(R Z3207 u122 122),Z293⟩,⟨Z924,Z2033,(R (R Z3923 u12 12) u76 76),Z924⟩,⟨Z1202,Z2354,Z1202,Z1202⟩,⟨Z1515,(R Z2699 u124 124),Z1515,Z1515⟩⟩,⟨⟨Z469,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u127 Z3293 127),Z469⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u121 Z2100 121),Z4067,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1228,Z2377,Z1228,Z1228⟩,⟨Z1543,Z2799,Z1543,Z1543⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2907,Z87⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1934 101),Z3610,(R (R Z670 u69 69) u79 79)⟩,⟨(R u85 Z1111 85),(R (R u107 Z2219 107) u123 123),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u91 Z1373 91),Z2485,(R u91 Z1373 91),(R u91 Z1373 91)⟩⟩,⟨⟨Z177,Z1729,(R u121 Z3150 121),Z177⟩,⟨Z817,Z2011,Z3823,Z817⟩,⟨Z1180,Z2329,Z1180,Z1180⟩,⟨(R u85 Z1482 85),(R (R u115 Z2644 115) u123 123),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨Z400,(R u107 Z1796 107),(R u127 Z3245 127),Z400⟩,⟨Z929,Z2045,(R (R Z3931 u12 12) u76 76),Z929⟩,⟨Z1216,Z2361,Z1216,Z1216⟩,⟨Z1527,Z2768,Z1527,Z1527⟩⟩,⟨⟨Z491,Z1866,(R u127 Z3300 127),Z491⟩,⟨Z1037,Z2117,Z4075,Z1037⟩,⟨(R u121 Z1271 121),(R u15 Z2391 15),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1550,(R (R (R Z2832 u51 51) u53 53) u63 63),Z1550,Z1550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u91 Z1580 91),(R u127 Z2841 127),(R u65 Z19 65)⟩,⟨Z504,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3321,Z504⟩,⟨(R u85 Z1066 85),(R Z2164 u122 122),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R u127 Z2416 127),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z118 65),Z1653,(R u121 Z2940 121),(R u65 Z118 65)⟩,⟨(R u15 Z728 15),(R u101 Z1939 101),Z3665,(R u15 Z728 15)⟩,⟨(R u21 Z1142 21),(R u107 Z2251 107),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R (R Z2567 u52 52) u58 58) u178 178),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩⟩,⟨⟨(R Z191 u76 76),Z1753,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R Z191 u76 76)⟩,⟨Z883,Z2022,Z3868,Z883⟩,⟨Z1190,Z2341,Z1190,Z1190⟩,⟨Z1500,(R u115 Z2677 115),Z1500,Z1500⟩⟩,⟨⟨Z406,(R u115 Z1801 115),(R u127 Z3257 127),Z406⟩,⟨(R u91 Z970 91),Z2053,Z3946,(R u91 Z970 91)⟩,⟨Z1221,Z2369,Z1221,Z1221⟩,⟨Z1536,Z2792,Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z1588 127),Z2859,(R u65 Z64 65)⟩,⟨(R u107 (R u91 Z554 91) 107),(R u37 Z1906 37),Z3447,(R u107 (R u91 Z554 91) 107)⟩,⟨(R u21 Z1085 21),(R Z2169 u122 122),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1325,(R (R (R Z2456 u44 44) u64 64) u176 176),Z1325,Z1325⟩⟩,⟨⟨(R u65 Z130 65),Z1657,(R u121 Z2944 121),(R u65 Z130 65)⟩,⟨(R u15 Z780 15),(R u37 Z1960 37),Z3690,(R u15 Z780 15)⟩,⟨(R u85 Z1158 85),Z2276,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨(R u91 Z1422 91),(R Z2592 u122 122),(R u91 Z1422 91),(R u91 Z1422 91)⟩⟩,⟨⟨Z288,Z1757,Z3193,Z288⟩,⟨Z921,Z2029,Z3910,Z921⟩,⟨Z1199,Z2346,Z1199,Z1199⟩,⟨Z1511,Z2685,Z1511,Z1511⟩⟩,⟨⟨(R u65 Z443 65),Z1831,(R u127 (R Z3262 u123 123) 127),(R u65 Z443 65)⟩,⟨(R u115 (R u91 Z982 91) 115),Z2058,Z4019,(R u115 (R u91 Z982 91) 115)⟩,⟨Z1225,Z2373,Z1225,Z1225⟩,⟨Z1540,Z2796,Z1540,Z1540⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1608,(R (R (R Z2885 u52 52) u64 64) u184 184),(R u65 Z69 65)⟩,⟨Z654,(R u37 Z1913 37),Z3524,Z654⟩,⟨(R u85 Z1107 85),(R u107 Z2211 107),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R Z1338 u122 122),Z2475,(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩,⟨⟨Z160,Z1724,(R u121 Z3138 121),Z160⟩,⟨(R u15 Z787 15),(R u101 Z1987 101),Z3810,(R u15 Z787 15)⟩,⟨(R u85 Z1168 85),(R u101 Z2311 101),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R (R (R Z1470 u25 25) u61 61) u157 157),(R u115 Z2639 115),(R (R (R Z1470 u25 25) u61 61) u157 157),(R (R (R Z1470 u25 25) u61 61) u157 157)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1765,(R Z3209 u122 122),(R (R Z352 u69 69) u79 79)⟩,⟨Z925,Z2034,(R (R Z3925 u12 12) u76 76),Z925⟩,⟨Z1205,Z2356,Z1205,Z1205⟩,⟨Z1516,Z2753,Z1516,Z1516⟩⟩,⟨⟨Z478,Z1845,(R u127 Z3294 127),Z478⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u121 (R u107 Z2102 107) 121),Z4068,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1230,Z2379,Z1230,Z1230⟩,⟨Z1544,(R Z2802 u117 117),Z1544,Z1544⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2908,(R u1 Z92 1)⟩,⟨Z671,(R u101 Z1935 101),Z3639,Z671⟩,⟨(R u85 Z1112 85),(R (R u107 Z2220 107) u123 123),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u91 Z1375 91),(R u121 (R u115 Z2516 115) 121),(R u91 Z1375 91),(R u91 Z1375 91)⟩⟩,⟨⟨Z179,(R Z1735 u33 33),Z3158,Z179⟩,⟨Z818,Z2016,Z3824,Z818⟩,⟨Z1182,Z2330,Z1182,Z1182⟩,⟨(R u85 Z1488 85),(R (R u115 Z2645 115) u123 123),(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨Z401,(R u115 Z1797 115),(R u127 Z3247 127),Z401⟩,⟨(R Z930 u81 81),Z2048,(R (R Z3932 u12 12) u76 76),(R Z930 u81 81)⟩,⟨Z1217,Z2362,Z1217,Z1217⟩,⟨Z1529,Z2770,Z1529,Z1529⟩⟩,⟨⟨Z492,Z1867,Z3305,Z492⟩,⟨Z1038,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z4077,Z1038⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u107 Z2409 107),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z1553,(R u127 (R u115 Z2837 115) 127),Z1553,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z1583 127),(R u127 (R u115 Z2849 115) 127),(R u65 Z21 65)⟩,⟨Z505,(R u101 Z1891 101),Z3322,Z505⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2166 u122 122),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R u127 (R u107 Z2420 107) 127),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z126 65),Z1654,(R u121 Z2941 121),(R u65 Z126 65)⟩,⟨(R u15 Z734 15),(R u101 Z1940 101),Z3666,(R u15 Z734 15)⟩,⟨(R u21 Z1144 21),(R u107 Z2254 107),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z2588 u122 122),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩⟩,⟨⟨Z284,Z1754,(R (R (R Z3182 u61 61) u64 64) u190 190),Z284⟩,⟨Z898,Z2023,(R (R Z3895 u12 12) u76 76),Z898⟩,⟨Z1191,Z2342,Z1191,Z1191⟩,⟨Z1501,(R u115 Z2679 115),Z1501,Z1501⟩⟩,⟨⟨(R u65 Z434 65),(R u115 (R u107 Z1808 107) 115),(R u127 (R Z3258 u123 123) 127),(R u65 Z434 65)⟩,⟨(R u115 (R u91 Z971 91) 115),Z2055,Z3949,(R u115 (R u91 Z971 91) 115)⟩,⟨Z1222,Z2370,Z1222,Z1222⟩,⟨Z1537,Z2793,Z1537,Z1537⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 (R u91 Z1592 91) 127),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u65 Z65 65)⟩,⟨(R u107 (R u91 Z558 91) 107),(R u37 Z1907 37),Z3517,(R u107 (R u91 Z558 91) 107)⟩,⟨(R u85 Z1103 85),(R u107 Z2201 107),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1326,(R (R (R Z2458 u44 44) u64 64) u176 176),Z1326,Z1326⟩⟩,⟨⟨Z141,Z1658,(R (R (R u121 Z2945 121) u122 122) u123 123),Z141⟩,⟨(R u15 Z781 15),(R u37 Z1961 37),Z3694,(R u15 Z781 15)⟩,⟨(R u85 Z1159 85),(R u37 Z2278 37),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u91 Z1425 91),(R u115 Z2626 115),(R u91 Z1425 91),(R u91 Z1425 91)⟩⟩,⟨⟨Z291,Z1758,(R Z3205 u122 122),Z291⟩,⟨Z922,Z2030,(R (R Z3918 u12 12) u76 76),Z922⟩,⟨Z1200,Z2348,Z1200,Z1200⟩,⟨Z1512,Z2689,Z1512,Z1512⟩⟩,⟨⟨Z455,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u127 (R Z3263 u123 123) 127),Z455⟩,⟨Z989,(R u121 (R u107 Z2093 107) 121),Z4023,Z989⟩,⟨Z1226,Z2374,Z1226,Z1226⟩,⟨Z1541,Z2797,Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1614,Z2886,(R u65 Z70 65)⟩,⟨(R (R Z666 u69 69) u79 79),(R u101 Z1932 101),Z3525,(R (R Z666 u69 69) u79 79)⟩,⟨(R u85 Z1108 85),(R u107 Z2214 107),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R Z1339 u122 122),Z2478,(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨Z173,Z1726,(R u127 (R u121 Z3143 121) 127),Z173⟩,⟨Z793,(R u101 Z1998 101),Z3817,Z793⟩,⟨(R u85 Z1170 85),(R u101 Z2322 101),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u85 Z1475 85),(R (R u115 Z2641 115) u123 123),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z384,Z1772,(R Z3210 u122 122),Z384⟩,⟨Z927,Z2042,(R (R Z3928 u12 12) u76 76),Z927⟩,⟨Z1213,Z2358,Z1213,Z1213⟩,⟨Z1518,Z2764,Z1518,Z1518⟩⟩,⟨⟨Z479,Z1853,(R u127 Z3298 127),Z479⟩,⟨Z1035,(R u121 (R u107 Z2106 107) 121),Z4070,Z1035⟩,⟨Z1231,Z2382,Z1231,Z1231⟩,⟨Z1545,(R Z2803 u117 117),Z1545,Z1545⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2909,(R u1 Z104 1)⟩,⟨Z718,(R u101 Z1936 101),Z3645,Z718⟩,⟨Z1128,(R (R u107 Z2221 107) u123 123),Z1128,Z1128⟩,⟨(R u91 Z1384 91),Z2541,(R u91 Z1384 91),(R u91 Z1384 91)⟩⟩,⟨⟨Z180,Z1749,Z3178,Z180⟩,⟨Z819,Z2017,Z3825,Z819⟩,⟨Z1187,Z2332,Z1187,Z1187⟩,⟨(R u85 Z1490 85),(R (R u115 Z2646 115) u123 123),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨Z403,Z1798,(R u127 Z3251 127),Z403⟩,⟨(R Z932 u81 81),Z2049,(R (R Z3936 u12 12) u76 76),(R Z932 u81 81)⟩,⟨Z1218,Z2365,Z1218,Z1218⟩,⟨Z1530,(R Z2776 u53 53),Z1530,Z1530⟩⟩,⟨⟨Z495,Z1868,(R Z3316 u124 124),Z495⟩,⟨(R u21 Z1046 21),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z4112,(R u21 Z1046 21)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u127 Z2411 127),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u15 Z1556 15),(R u115 Z2838 115),(R u15 Z1556 15),(R u15 Z1556 15)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2111713 ok2111713)
