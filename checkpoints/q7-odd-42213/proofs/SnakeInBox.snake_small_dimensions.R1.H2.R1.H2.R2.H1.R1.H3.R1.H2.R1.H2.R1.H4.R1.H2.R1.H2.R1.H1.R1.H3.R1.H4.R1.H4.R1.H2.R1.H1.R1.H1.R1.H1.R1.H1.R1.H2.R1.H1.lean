import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1968701 : Store4 := (node (node (node (node (node (lf 286725) (lf 132504104607889) (lf 123709890928797) (lf 126454038577176)) (node (lf 792713258540826760) (lf 16979959965) (lf 827433) (lf 125356405981236)) (node (lf 1261025489527685140) (lf 40136939708425) (lf 1135041811574325428) (lf 125358687682646)) (node (lf 88859811084653856798556166) (lf 1744981) (lf 3506487) (lf 88859811084653856798556166))) (node (node (lf 11074117765) (lf 169328347742228) (lf 69825364418591) (lf 138548935098396)) (node (lf 29138736029701) (lf 864796144299262110) (lf 139104396091565) (lf 13087801408)) (node (lf 102815008776339) (lf 1695949) (lf 8523604031) (lf 131956697071716)) (node (lf 92919941079177) (lf 1540282755446358038) (lf 3473749) (lf 92919941079177))) (node (node (lf 13355901063) (lf 106115288719541) (lf 123709958095056) (lf 13422362659)) (node (lf 1237015) (lf 1613893) (lf 132507192107185) (lf 14362894422)) (node (lf 18144022470681) (lf 6375989319) (lf 3187075) (lf 18144022470681)) (node (lf 1450157) (lf 119311441666201) (lf 3187075) (lf 1450157))) (node (node (lf 92919001391241) (lf 1532059) (lf 1099008066820014244) (lf 116559507521576)) (node (lf 100615985504407) (lf 1630279) (lf 2056439) (lf 125357748158536)) (node (lf 1351717) (lf 132506252353741) (lf 3522841) (lf 1351717)) (node (lf 16040583343) (lf 14967070931) (lf 131951059927056) (lf 16040583343)))) (node (node (node (lf 1597573) (lf 3691405331) (lf 139103053717709) (lf 86871887822876)) (node (lf 82814444134824463330082835) (lf 35738356211743) (lf 598057) (lf 12080627764)) (node (lf 84122774184073) (lf 114912455614661) (lf 2056315) (lf 138552827412566)) (node (lf 100616656707719) (lf 1531274456545656852) (lf 3178821) (lf 100616656707719))) (node (node (lf 13221798021) (lf 9002839869819446395028) (lf 123710025162911) (lf 109961766567966)) (node (lf 117108257235091) (lf 12953575601) (lf 8855504637150434525356) (lf 123158187999296)) (node (lf 837756402579759250) (lf 1794255) (lf 1040497) (lf 138553901154406)) (node (lf 828759099802173604) (lf 122609976533143) (lf 3408215) (lf 828759099802173604))) (node (node (lf 22541666164741) (lf 106115288719513) (lf 1053968771944571074) (lf 15301640227)) (node (lf 47830836387863) (lf 117111747322053) (lf 1085498367919390896) (lf 15302418532)) (node (lf 35736342749209) (lf 14966972615) (lf 3326211) (lf 35736342749209)) (node (lf 15906218149) (lf 123709622395033) (lf 3441021) (lf 15906218149))) (node (node (lf 7379454313395251101828) (lf 12953542837) (lf 131407143297191) (lf 126455112319016)) (node (lf 118209782161559) (lf 118211393167559) (lf 2056419) (lf 131954818023496)) (node (lf 99517413531813) (lf 132505178546321) (lf 3227943) (lf 99517413531813)) (node (lf 97318524493969) (lf 68725987057749) (lf 10200834072) (lf 97318524493969)))) (node (node (node (lf 106662426886276) (lf 12550856883) (lf 8265136760400524181660) (lf 105563585773596)) (node (lf 10403111059) (lf 69823216672799) (lf 1958123) (lf 109963377180726)) (node (lf 972878684850667656) (lf 119310502109321) (lf 16846119099) (lf 15033262176)) (node (lf 127005338427527) (lf 9003002018649834406084) (lf 3457353) (lf 127005338427527))) (node (node (lf 4765048839) (lf 1396146124410372118) (lf 1008928926708973726) (lf 131951999451166)) (node (lf 99516071190661) (lf 565315) (lf 132507192058063) (lf 131954281152576)) (node (lf 10478164982626875768844) (lf 14027432133) (lf 1024113) (lf 16912449643)) (node (lf 483363) (lf 9076798002144061571222) (lf 3318163) (lf 483363))) (node (node (lf 79791760605864921497911300) (lf 101716973658265) (lf 125909316706469) (lf 16912449571)) (node (lf 47832446984211) (lf 117111478853765) (lf 1007699) (lf 16107724912)) (node (lf 18143888220177) (lf 8781650092566125265038) (lf 3547567) (lf 18143888220177)) (node (lf 4228243495) (lf 1794139) (lf 3211649) (lf 4228243495))) (node (node (lf 918828892453707908) (lf 16980074653) (lf 1108012517094375590) (lf 138549740404776)) (node (lf 100615985488007) (lf 118210990497927) (lf 1728691) (lf 123159530176596)) (node (lf 125905424130181) (lf 5839151123) (lf 3309867) (lf 125905424130181)) (node (lf 132503030849681) (lf 123709890978005) (lf 105563317338136) (lf 132503030849681)))) (node (node (node (lf 9463472261) (lf 1482805) (lf 53332690001999) (lf 116558702215196)) (node (lf 1220629) (lf 106115691372703) (lf 139104396091621) (lf 131953610063926)) (node (lf 50029859676187) (lf 972888033719779464) (lf 16980599021) (lf 15033417824)) (node (lf 1384489) (lf 9003002017000365523092) (lf 3342667) (lf 1384489))) (node (node (lf 13355786375) (lf 9076653869361651925142) (lf 123709890961617) (lf 12080021539)) (node (lf 117110136348821) (lf 1614019) (lf 1080995317913600174) (lf 13423370312)) (node (lf 999903581552459926) (lf 15906480325) (lf 925761) (lf 16107159664)) (node (lf 1532079) (lf 123709622509781) (lf 3359091) (lf 1532079))) (node (node (lf 110512261111943) (lf 864792845361676440) (lf 1099008066820260004) (lf 105564391079976)) (node (lf 87421443301523) (lf 125908377182341) (lf 2023669) (lf 1597566)) (node (lf 303139) (lf 132506252353743) (lf 3490067) (lf 303139)) (node (lf 12819226791) (lf 14967087323) (lf 9664225296) (lf 12819226791))) (node (node (lf 113811198713999) (lf 12953428125) (lf 843849) (lf 13087703092)) (node (lf 6715326495144419672198) (lf 7896134315035445444742) (lf 16980549813) (lf 131955623329876)) (node (lf 1026919682631073957) (lf 14698602707) (lf 3506485) (lf 1026919682631073957)) (node (lf 132504104607917) (lf 121510733455517) (lf 116558433779736) (lf 132504104607917))))) (node (node (node (node (lf 9518817198302440767492) (lf 3691421747) (lf 139103322218701) (lf 131951596797976)) (node (lf 936845489248256140) (lf 864793395117523100) (lf 925769) (lf 126455917625396)) (node (lf 1261021641035644936) (lf 4899528713) (lf 16577781975) (lf 126458199326806)) (node (lf 100617059377319) (lf 1531274456545771588) (lf 3522871) (lf 100617059377319))) (node (node (lf 13221601413) (lf 12416622757) (lf 123710025195735) (lf 10470015004)) (node (lf 46732801155093) (lf 860289795624386718) (lf 132507057627309) (lf 109964048269376)) (node (lf 120407194820755) (lf 1679555) (lf 14093884496544365527102) (lf 138553766936676)) (node (lf 97318121808009) (lf 1540278906820018198) (lf 3490133) (lf 97318121808009))) (node (node (lf 13356032135) (lf 101717107974313) (lf 123709958062288) (lf 14227767331)) (node (lf 30238247673875) (lf 55531042054213) (lf 132507191877809) (lf 15033172035)) (node (lf 18144022470673) (lf 14027448519) (lf 3227907) (lf 18144022470673)) (node (lf 15906250925) (lf 123709622493385) (lf 3219847) (lf 15906250925))) (node (node (lf 110512261177481) (lf 2056379) (lf 1892455) (lf 117659019165736)) (node (lf 118208171548823) (lf 56630687948871) (lf 2023651) (lf 126457259802696)) (node (lf 29140078370853) (lf 123709085556881) (lf 3326235) (lf 29140078370853)) (node (lf 16040452239) (lf 9224371956933029675162) (lf 138548129792016) (lf 16040452239)))) (node (node (node (lf 1204359) (lf 12282405043) (lf 121510330736797) (lf 10469269532)) (node (lf 10134659219) (lf 34638576148511) (lf 876643) (lf 105565330604086)) (node (lf 972861642219094152) (lf 119311039013063) (lf 114248139091603012690067514) (lf 14362329174)) (node (lf 127005875314855) (lf 121510599237829) (lf 3227973) (lf 127005875314855))) (node (node (lf 1105927) (lf 1499191) (lf 123710025097375) (lf 117658348077086)) (node (lf 117108525670547) (lf 12953526449) (lf 9298240007368015970476) (lf 125357211287616)) (node (lf 981886983818403986) (lf 1794243) (lf 1040481) (lf 15436071014)) (node (lf 792726454291169416) (lf 135804653068439) (lf 3473751) (lf 792726454291169416))) (node (node (lf 40133852209157) (lf 101717107875993) (lf 1876069) (lf 15435874339)) (node (lf 30238247673863) (lf 125907840344261) (lf 1085498367919390896) (lf 15436636262)) (node (lf 53328528793625) (lf 16040714439) (lf 3350935) (lf 53328528793625)) (node (lf 1417357) (lf 1008925627905638552) (lf 3383707) (lf 1417357))) (node (node (lf 24740957921293) (lf 12953542813) (lf 1108016365720846534) (lf 11275165736)) (node (lf 100615985488019) (lf 127007486189767) (lf 2056403) (lf 138551887888456)) (node (lf 95119098552453) (lf 132506252353681) (lf 3309863) (lf 95119098552453)) (node (lf 132503030849705) (lf 53332555767837) (lf 92369177608216) (lf 132503030849705)))) (node (node (node (lf 1089541) (lf 12282388627) (lf 9298167940976811278492) (lf 10469531676)) (node (lf 12013723795) (lf 106115691405495) (lf 1925347) (lf 123157516910646)) (node (lf 972878684850651272) (lf 972891882211819716) (lf 1135045110511911098) (lf 15772418144)) (node (lf 127005875298439) (lf 8117540287063797563540) (lf 3195211) (lf 127005875298439))) (node (node (lf 79187223900077411688054791) (lf 1396149973036613654) (lf 1008928926440472734) (lf 138549069316126)) (node (lf 117108257235077) (lf 581699) (lf 132507192058031) (lf 138551351017536)) (node (lf 14832345237) (lf 14832771277) (lf 1024097) (lf 1032299)) (node (lf 10994736881380318609442) (lf 9076770979996205891734) (lf 3514795) (lf 10994736881380318609442))) (node (node (lf 84122371432583) (lf 106115288604825) (lf 134706081079493) (lf 1032227)) (node (lf 47830836371463) (lf 125907571875973) (lf 1007667) (lf 16912449603)) (node (lf 35736342732825) (lf 1712209) (lf 3383707) (lf 35736342732825)) (node (lf 11879702695) (lf 6376104027) (lf 85771570872336) (lf 11879702695))) (node (node (lf 43433863536647) (lf 12953493677) (lf 1108016365720617126) (lf 11275321384)) (node (lf 118208171532423) (lf 127007083520135) (lf 9224480056518695862450) (lf 125358553464916)) (node (lf 125906229502117) (lf 14430150867) (lf 3375413) (lf 125906229502117)) (node (lf 106114751766697) (lf 139103322218715) (lf 10201096216) (lf 106114751766697)))) (node (node (node (lf 10000343173) (lf 169328347856932) (lf 69825498701911) (lf 123155772080156)) (node (lf 29138736029715) (lf 106115691307167) (lf 132507057823949) (lf 138550679928886)) (node (lf 10404369013426501156891) (lf 972891882211819656) (lf 16980484317) (lf 126459138850916)) (node (lf 2751782949) (lf 9003002018649834291348) (lf 3375445) (lf 2751782949))) (node (node (lf 11208351879) (lf 9076626847213796245654) (lf 1013431976714764496) (lf 12214255651)) (node (lf 117110136283269) (lf 1630403) (lf 1076488969238724782) (lf 14227767363)) (node (lf 999903581552459918) (lf 13758931085) (lf 794689) (lf 16912466044)) (node (lf 128655344124076) (lf 119311441764553) (lf 3391859) (lf 128655344124076))) (node (node (lf 92919001325701) (lf 1531963) (lf 1062975421309026468) (lf 11274838056)) (node (lf 100615582834835) (lf 7822338331541218279556) (lf 2056437) (lf 116561655005256)) (node (lf 319523) (lf 123709085573265) (lf 3375385) (lf 319523)) (node (lf 11745419407) (lf 14832853203) (lf 109960827043856) (lf 11745419407))) (node (node (lf 113811198828687) (lf 16980123821) (lf 843817) (lf 109963242962996)) (node (lf 7895918115861830975622) (lf 8486430125394151096454) (lf 16443547861) (lf 138552693194836)) (node (lf 1026915284316102788) (lf 14430134419) (lf 3522869) (lf 1026915284316102788)) (node (lf 106114751733905) (lf 139103053766813) (lf 117657945423896) (lf 106114751733905))))) (node (node (node (node (lf 1106053) (lf 3959857203) (lf 123709890863261) (lf 138548666662936)) (node (lf 936845489248256136) (lf 1135009372759752860) (lf 925737) (lf 131953475846196)) (node (lf 1261025489527685128) (lf 4899512329) (lf 16577781943) (lf 15772336214)) (node (lf 96218610196615) (lf 1531274456545771540) (lf 3350935) (lf 96218610196615))) (node (node (lf 11074183301) (lf 101716973625493) (lf 123710025195679) (lf 10603487262)) (node (lf 46732801187861) (lf 1581121) (lf 139104127590605) (lf 116561118134336)) (node (lf 120409073901723) (lf 1794253) (lf 1040509) (lf 15301853284)) (node (lf 101716168319113) (lf 1540282755446259734) (lf 3539285) (lf 101716168319113))) (node (node (lf 1122313) (lf 101717107974297) (lf 123709823844560) (lf 14362001443)) (node (lf 47830433718291) (lf 55531042021381) (lf 132507124990160) (lf 15033983072)) (node (lf 53328528793629) (lf 14966989007) (lf 3252619) (lf 53328528793629)) (node (lf 1417381) (lf 123709622493337) (lf 3277179) (lf 1417381))) (node (node (lf 110512261243017) (lf 16845889723) (lf 6912794663) (lf 123156577386536)) (node (lf 100615582834823) (lf 47834057990151) (lf 2023635) (lf 13422649416)) (node (lf 29139809902597) (lf 132506252353737) (lf 3490077) (lf 29139809902597)) (node (lf 8781505959783715618958) (lf 1810525) (lf 9664708624) (lf 8781505959783715618958)))) (node (node (node (lf 1597575) (lf 12550840499) (lf 139103053717661) (lf 92369446043676)) (node (lf 10403094675) (lf 69823216705591) (lf 1007723) (lf 12214362166)) (node (lf 972878684850667668) (lf 119311039013061) (lf 16980599003) (lf 125359358771296)) (node (lf 127004935774343) (lf 121510599237781) (lf 3260741) (lf 127004935774343))) (node (node (lf 2617319431) (lf 1396149973036711974) (lf 122610245099679) (lf 123155906297886)) (node (lf 117110136283283) (lf 106115624272048) (lf 9298226494919463764140) (lf 126456722931776)) (node (lf 10477894764999764770828) (lf 1053962173398220994) (lf 1040449) (lf 16107044971)) (node (lf 828759099802173576) (lf 9076798002144061571270) (lf 3490135) (lf 828759099802173576))) (node (node (lf 22541666230281) (lf 106115288703145) (lf 6778806309) (lf 1925155)) (node (lf 47830433718279) (lf 112713432342661) (lf 132507124760752) (lf 1925187)) (node (lf 35736342749201) (lf 16040845519) (lf 3416479) (lf 35736342749201)) (node (lf 1941677) (lf 977398781112287384) (lf 3506559) (lf 1941677))) (node (node (lf 42333143965709) (lf 16980123835) (lf 1108016365720846502) (lf 15771959336)) (node (lf 118208171532435) (lf 113812943986823) (lf 1859795) (lf 13422805064)) (node (lf 125905692598437) (lf 8855378520966094717072) (lf 3162411) (lf 125905692598437)) (node (lf 106114751783057) (lf 51132995575837) (lf 98966247473176) (lf 106114751783057)))) (node (node (node (lf 4630585349) (lf 12550824083) (lf 9298154428528259072156) (lf 13087506460)) (node (lf 14161207443) (lf 106115691405471) (lf 2056427) (lf 125356540198966)) (node (lf 1269787) (lf 7969930299079227113608) (lf 2072701) (lf 131956428636256)) (node (lf 819750800968704134) (lf 9003002018649834406036) (lf 3244363) (lf 819750800968704134))) (node (node (lf 10134560903) (lf 7010591510958326464662) (lf 1004422578034032798) (lf 10604232734)) (node (lf 117110136316053) (lf 680003) (lf 132507191861423) (lf 12885934144)) (node (lf 990878240020267148) (lf 15906513101) (lf 1024065) (lf 1925246)) (node (lf 1433773) (lf 9076798002144061472918) (lf 3285391) (lf 1433773))) (node (node (lf 92919001325703) (lf 864792845495992488) (lf 130307497435301) (lf 98967321215016)) (node (lf 47832447049751) (lf 125908377247941) (lf 679987) (lf 16913031292)) (node (lf 53328528777241) (lf 123709085573321) (lf 3457287) (lf 53328528777241)) (node (lf 12819243183) (lf 8255152219) (lf 86871082516496) (lf 12819243183))) (node (node (lf 96216999387271) (lf 12953493661) (lf 843877) (lf 105565196386356)) (node (lf 118209782210711) (lf 127008023109831) (lf 16980549861) (lf 126458065109076)) (node (lf 125906229436549) (lf 14698586323) (lf 3391797) (lf 125906229436549)) (node (lf 132503030833321) (lf 123709890977949) (lf 13087473688) (lf 132503030833321)))) (node (node (node (lf 11074084997) (lf 169328347856916) (lf 53332690001951) (lf 125354795368476)) (node (lf 29139004497941) (lf 105015911309471) (lf 132507057823917) (lf 12214845494)) (node (lf 102815008792731) (lf 972891882211803272) (lf 1139548161054703836) (lf 15301697636)) (node (lf 2751782921) (lf 1761367) (lf 3391829) (lf 2751782921))) (node (node (lf 13355835527) (lf 9076653869361651826838) (lf 1013431976714764496) (lf 12885426211)) (node (lf 6641530511650192507012) (lf 1728707) (lf 1974385) (lf 14228676692)) (node (lf 999903581552427150) (lf 15906611405) (lf 14167666970339222224960) (lf 999903581552427150)) (node (lf 1417261) (lf 123709622509769) (lf 3252619) (lf 1417261))) (node (node (lf 110511187370117) (lf 4228341787) (lf 1099004218327990436) (lf 13087604776)) (node (lf 118207768879251) (lf 8412634141899923931268) (lf 2007267) (lf 117661166649416)) (node (lf 417827) (lf 123709085556937) (lf 3408153) (lf 417827)) (node (lf 16040452263) (lf 16846135515) (lf 123154966773776) (lf 16040452263))) (node (node (lf 927837190414786694) (lf 16980123805) (lf 925797) (lf 117659824472116)) (node (lf 7896026205551422750854) (lf 8486466157489704943750) (lf 16443547829) (lf 14228111444)) (node (lf 1026919682631049348) (lf 14698569875) (lf 3359031) (lf 1026919682631049348)) (node (lf 132504104607913) (lf 123709890928845) (lf 123155503644696) (lf 132504104607913))))) (node (node (node (node (lf 1204357) (lf 3557187603) (lf 139103322218653) (lf 10201579544)) (node (lf 936845489248239752) (lf 1564735) (lf 7583899689) (lf 138550545711156)) (node (lf 1261025489527668744) (lf 12101424440460528091144) (lf 16577650871) (lf 131955757547606)) (node (lf 127005338443943) (lf 1531270608053633044) (lf 3547567) (lf 127005338443943))) (node (node (lf 13221666949) (lf 12148056213) (lf 123710025162959) (lf 105563719991326)) (node (lf 99516071190675) (lf 12953575609) (lf 139104127590573) (lf 117660629778496)) (node (lf 120409073868947) (lf 1695939) (lf 8523849825) (lf 131956831289446)) (node (lf 6789194545579406164104) (lf 122610110881991) (lf 3359063) (lf 6789194545579406164104))) (node (node (lf 22541666164743) (lf 106115288719529) (lf 15504023779) (lf 15033172003)) (node (lf 30238650343447) (lf 97926681079912863791333380) (lf 132507124990128) (lf 15301640259)) (node (lf 18144022437905) (lf 16040730831) (lf 3293443) (lf 18144022437905)) (node (lf 11611185293) (lf 119311307448473) (lf 3416479) (lf 11611185293))) (node (node (lf 6198790635083801870468) (lf 12550824091) (lf 135805726941383) (lf 125355600674856)) (node (lf 118207768879239) (lf 98531217785703672605851654) (lf 2023603) (lf 15772221512)) (node (lf 55528894308389) (lf 123709085524113) (lf 3522845) (lf 55528894308389)) (node (lf 106114751783081) (lf 51133398294557) (lf 85772107743256) (lf 106114751783081)))) (node (node (node (lf 1597587) (lf 12148170899) (lf 139103053652125) (lf 98966515908636)) (node (lf 12013707411) (lf 34638307647519) (lf 1941739) (lf 13087719478)) (node (lf 7969822186296669536392) (lf 114912455598217) (lf 16980598971) (lf 126458870415456)) (node (lf 127005875364007) (lf 119311307415701) (lf 3293511) (lf 127005875364007))) (node (node (lf 4764803079) (lf 1396149973036711958) (lf 122609976598687) (lf 126454441230366)) (node (lf 117108525703317) (lf 1597507) (lf 1957999) (lf 15772155968)) (node (lf 10478164982626875818004) (lf 6241755205) (lf 8523620417) (lf 16108052592)) (node (lf 828759099802157192) (lf 8191327264458147414166) (lf 3539287) (lf 828759099802157192))) (node (node (lf 40133852274697) (lf 106115288703129) (lf 6778560549) (lf 16107044899)) (node (lf 47832447000599) (lf 125908377215173) (lf 132506990543024) (lf 16107044931)) (node (lf 53328528793617) (lf 16040714383) (lf 3514795) (lf 53328528793617)) (node (lf 1433647) (lf 1008925627905540248) (lf 3539327) (lf 1433647))) (node (node (lf 918828891648401540) (lf 16980074677) (lf 1071983720075411622) (lf 131952670539816)) (node (lf 118209782145171) (lf 127008023060679) (lf 1859763) (lf 117661971955796)) (node (lf 125906229469349) (lf 5839167571) (lf 3244331) (lf 125906229469349)) (node (lf 132504104607919) (lf 68725718556701) (lf 100065759117336) (lf 132504104607919)))) (node (node (node (lf 4630814725) (lf 837769598330101906) (lf 1826911) (lf 109961632350236)) (node (lf 12013756563) (lf 106115691372719) (lf 1941613) (lf 126456051843126)) (node (lf 32437673631771) (lf 936859236700815496) (lf 1711436586065690716) (lf 138553498501216)) (node (lf 1035923583082487942) (lf 9002984002601856041108) (lf 3293515) (lf 1035923583082487942))) (node (node (lf 11208302727) (lf 9076653869361651925158) (lf 1843297) (lf 11274616867)) (node (lf 117108525670533) (lf 811075) (lf 131407143362735) (lf 13422362691)) (node (lf 855771350710796430) (lf 14832738501) (lf 925793) (lf 138554572243056)) (node (lf 1532077) (lf 9076798001593970114710) (lf 3482023) (lf 1532077))) (node (node (lf 110511187370119) (lf 833265998702641304) (lf 1099008066820260036) (lf 100066832859176)) (node (lf 47832446984199) (lf 125907840311429) (lf 1666398938913718322) (lf 1032259)) (node (lf 53328528777233) (lf 132505178595529) (lf 3326217) (lf 53328528777233)) (node (lf 16040468655) (lf 6376087635) (lf 105562780467216) (lf 16040468655))) (node (node (lf 96217938927759) (lf 16980123829) (lf 925799) (lf 12080144436)) (node (lf 118209782145159) (lf 127008023044231) (lf 16980549845) (lf 15772319828)) (node (lf 810742502202318980) (lf 14295916691) (lf 3424565) (lf 810742502202318980)) (node (lf 106114751766673) (lf 139103053766869) (lf 109961363914776) (lf 106114751766673)))) (node (node (node (lf 13221568645) (lf 1387137825643986964) (lf 69825498701855) (lf 131951865233436)) (node (lf 46731190542357) (lf 105015642808479) (lf 139104396091597) (lf 12885450816)) (node (lf 120407194837147) (lf 12175328519692063703106) (lf 8523833439) (lf 15772450916)) (node (lf 2751766537) (lf 1540282755446358086) (lf 3424597) (lf 2751766537))) (node (node (lf 11208417415) (lf 9076653868811560468630) (lf 123709958095064) (lf 1597475)) (node (lf 7822230220957683957892) (lf 1859779) (lf 132507192107217) (lf 14362001475)) (node (lf 8191210140077751713934) (lf 8707854109071898083468) (lf 3162371) (lf 8191210140077751713934)) (node (lf 11879686309) (lf 123709622509721) (lf 3449251) (lf 11879686309))) (node (node (lf 110512261111941) (lf 1564859) (lf 9003074083391570215076) (lf 109962437656616)) (node (lf 87421443301511) (lf 8412670172895966150788) (lf 2007251) (lf 123158724870216)) (node (lf 811043) (lf 132505178579145) (lf 3490073) (lf 811043)) (node (lf 12819226767) (lf 14832853147) (lf 125353990062096) (lf 12819226767))) (node (node (lf 927837191354310790) (lf 16980025517) (lf 827465) (lf 123157382692916)) (node (lf 1253401) (lf 1646665) (lf 16443416757) (lf 123159664394326)) (node (lf 1368103) (lf 8043744303020015894674) (lf 3408183) (lf 1368103)) (node (lf 132503030800529) (lf 139103322218709) (lf 125354526933016) (lf 132503030800529))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe7a285c48d0a15 0x1a6220cc2e30832 0x8f239ec69708ee 0x8e211ac23509ce) (w 0xdbc1d0423d8416 0x80c051821c8e7f 0x1d0e2e585a68e83 0x156c2bec5cb0af9)) (q (w 0x28c1018101045e 0x116c26e84608e8b 0x11860f1807c88b7 0x139e27384ef08d9) (w 0xb723a3c0cf0201 0xe441ca8499004e 0xdd427b850d0a3a 0x1d2e04681288e93))) (q (q (w 0xe843a6c7430ab5 0x1d4626a83a08e9f 0xe4e1cd84df0725 0x13dc28e84eb0729) (w 0x354101822e8737 0xebc27283b48ea7 0xed621382e9075f 0x1d5605d82d1072d)) (q (w 0x1a023abc09d0439 0x1d6634286870932 0x1be437d84990de5 0x1d76270851c8eb7) (w 0x946128824f0cb1 0xa5614a829b0375 0x166a14dc0b50729 0xe1c2d3c5a70b96)))) (q (q (q (w 0xdbc3afc39f0b97 0x154c2dc84d68ec3 0x1b7c1e386f08aa7 0xf241e286da8b73) (w 0x16fc2bb45b98b72 0x16762e3859c8aef 0x1a2a3b1c49908ad 0x195a3b2c6590496)) (q (w 0x195e3b2824904a6 0x17bc2f582470be1 0xbbc23845ef8cae 0x1d9617783b28caf) (w 0xe422cfc5bf0b3d 0xf2435445bf8592 0x13fc14d47678d46 0x1da623a870c8537))) (q (q (w 0x18320f9c1f30375 0xe4a3b5c61104a6 0xd94222476d8592 0x1dc6101821e8edf) (w 0x19522a7c54f0ac9 0x946128867504a6 0x159634480b50df9 0xc7c2b885b10b2d)) (q (w 0x62411a45718366 0x13dc1ca45978532 0x171c2ba440d881a 0x1dd62d985788ee7) (w 0x60c11a47778b46 0x168e2d985a28ef3 0xf8a3bdc429075d 0x13541c3477d8a1a))))) (q (q (q (q (w 0x97c0ec82a28eff 0x1e0e1a584ba8f03 0xcb23c2c3390989 0x11141a483d9066e) (w 0x7d426747878886 0x15342bf47898942 0x15361018575045e 0x36c008478b8ee2)) (q (w 0x7f40d6478d81ca 0x1b643c6869c8f1f 0x15de2bb85c88f1b 0x11723c8c40b0ed9) (w 0x14442794793859e 0x1e5e26a821c8f2b 0xc2b785bd0a85 0x11740e484aa8f33))) (q (q (w 0x9fc0dd479b88ae 0x80c10d427f84de 0x16562de85948f3b 0xfee08f83fb07c5) (w 0x13ca3cfc4a508ad 0x8b210ac2150a1e 0xa040dd422d8406 0x152c2a4428184e2)) (q (w 0x152e10884f28a93 0x16042d6c5b30b59 0x1e8e10881ba8f43 0xe123d2c50d09e5) (w 0xe7a3d3c3eb014a 0x70c26247a986de 0x1e841d241c3899a 0x13140e184ac8f57)))) (q (q (q (w 0x15862a885608387 0x1722307c09f0c1d 0x150c001459f8b3e 0xcd425645438a8a) (w 0x1e522a2c4c7099a 0x1e8c11c45c986f2 0x15442c147a3831e 0x1eb60c381ba8b07)) (q (w 0x15ea3d7c0a30ee1 0x1e640d945518aa2 0x15be2b781b28af7 0x8523ccc2690375) (w 0x171c2ae421586f6 0x28c10f45758aea 0x31c1488744843f 0x16462db85908e8b))) (q (q (w 0x85a307c0a30c1d 0x129c22c4217812e 0x1ece2ce855c8f63 0x14fe2a0853f0005) (w 0x15061c287b30201 0xe0a3dac37d09e5 0xa2411947b78582 0x1ee610182308513)) (q (w 0x8723ddc2d908b9 0xe4a3bac55f0eea 0x84c27947bd85b2 0x62c32c47bf86ee) (w 0x76c03e47c18d16 0x1e6613987988f87 0xa740758121027d 0x1fe0ed807e8243)))))) (q (q (q (q (q (w 0xe123e2c0770109 0x4642b847c787de 0xef418c4117822e 0x1c00280fa8233) (w 0x15c621383ac81f7 0x1f261bc84230759 0x141c077837b0765 0x1cfc2d383848f97)) (q (w 0x9ac13c81ba8b4f 0x104021823a84d7 0x1f3e1a584b88f9b 0x4423e8c44708d9) (w 0xa5c13547d3806e 0x7bc13547d5855a 0xd7422247d78faa 0x145a3edc4030fb3))) (q (q (w 0xd64221459f8b3e 0x1f7e21484428fbb 0x1f861ac84270885 0x108c3f1c3f5087d) (w 0x1cec21086328fcb 0x6c08647e78e12 0x74c15647e98222 0x1fb60c782368fd7)) (q (w 0x18123f7c5250c0d 0x14a430147f18a4a 0x1fd63f886068fe7 0x1fde244847b0dc5) (w 0x1c8a3fcc5250df5 0x149439447fb8a4a 0x1ffe292869c8ffb 0xab2400c0b5072d)))) (q (q (q (w 0xcd4222480383ae 0x201e1b284cc900b 0x45a2a4c5490005 0x50c097813100d6) (w 0x4be21183ae822f 0x1c820a1c1ef0f31 0x1bf2404c4850902 0x64c11d480b8a4a)) (q (w 0x203e294873a901b 0x204615682970f31 0x204e27e81750451 0x133240ac1dd046d) (w 0x1494359481786b2 0x8f6282823c9033 0x3f240dc5290d61 0x13ca40ec007000a))) (q (q (w 0x74c11a481f84c6 0x208e1b2831a9043 0x1f1a412c2950559 0xffc1ca482786de) (w 0x20ae29486889053 0x1a22416c417087d 0x9b40dd482f8a4a 0x1494343483184f6)) (q (w 0x20ae41586849067 0xa123e3c0a50f8d 0x11aa41ac1b50372 0x20841564837888e) (w 0xdbc2d34821852e 0x20b61f2882c8b4f 0x162a41cc2f31045 0x162e163831f0b2a))))) (q (q (q (q (w 0x165629685390e71 0x20ee24484850dd1 0x117a0a1c1431021 0x203a408c51d09d2) (w 0xd3c230480f8a62 0x1fe01d807e88c3 0x144a3e1c03b0f85 0x124425d4495892a)) (q (w 0xbf615d82fc8977 0x112217dc2bb05f5 0xaec17c4449857e 0xdfe15e837e85f3) (w 0xb6a16fc2b905bd 0xae416e42db8572 0xed61de83b485bb 0x12a225cc4910971))) (q (q (w 0x123c25544a9891e 0x12b624784ac8957 0x85a289c4910f05 0x12443e7421784ce) (w 0x6060ad818084cf 0xb9a163c2b1058d 0x3c42cb42e78566 0x1e0e27d87928b2f)) (q (w 0x1eea3c9c4f50f61 0x13fc40047b189f6 0xa2606a82888f77 0x1e1a3e7c4f51021) (w 0x14143d147878572 0x1d2619587488f47 0xca001c5470005 0x156404440338aaa)))) (q (q (q (w 0x6ce2b681b28113 0xc7a2a3c593063d 0x16ec26b431f8b32 0x142e2e2850a89af) (w 0xca26bc5c709ad 0x16cc2af40338b6e 0x2262d980888aab 0x6ca2acc5870acd)) (q (w 0x170c2a341b38b82 0x157e2de85688a8f 0x163a2b3c5b50b19 0x16c400145698b62) (w 0x158e2c285628007 0x422abc5850aad 0xaf40084327864e 0xae615c8010857b))) (q (q (w 0x422b6c63f0021 0xaec00842af855e 0xafe15f80108577 0x42191c3230021) (w 0x1974008432b8656 0x161e36480108b0b 0x422c6c6b90021 0x1a84008458f8d7a)) (q (w 0x166636a80108b27 0x422d8c6d90021 0x1b0400845b38da2 0x16de34780108b6b) (w 0x422ddc6cb0021 0x1b1400845bd8bea 0x170e33c80108b83 0xcb2008c6150021))))))) (q (q (q (q (q (q (w 0x24196400f801e 0x36006832c8013 0x8d2196c2470b2d 0xc943a442358f46) (w 0x171602b88388b2f 0x171e24484810dc1 0x59410382050af5 0xc72102c221043a)) (q (w 0xc722bdc365059e 0xae22fac36505a6 0x11c230ac0e501b6 0x19760c5863f8a0a) (w 0xa0a33cc583045d 0x1474267850f03ea 0x12a2141c4f50932 0xe4c19c84a9839a))) (q (q (w 0x8a2347c3ff0736 0x1a02107c16f041e 0x1ce2114c68508fa 0x1a62350c72508fa) (w 0x1c9235cc69508fa 0x1b8235ec6ed08fe 0x1a42360c47d0906 0x1b6a362c69508fe)) (q (w 0x1cea364c6f308fe 0x1b4629a86cb8a5a 0x1b56391847d0e6d 0x10ea254c4a90a39) (w 0xddc15c46d986b2 0xa6e1c9829b0e93 0x1e8e33d847f0d01 0x2006391847f0dd5)))) (q (q (q (w 0x7b4408c2970559 0x77c04048399062 0x1ecc1c4483d83aa 0x1dfc10e483f820e) (w 0x6ea3bfc7730b3a 0x21a0fbc1f703da 0x30c2a14841808a 0x10b41bc83fa8a87)) (q (w 0x82411743fb8a1a 0xcec03848438186 0x211617683148677 0x164a423c4090b7d) (w 0x2126004800d001e 0x1cd4004800d0b61 0x21361f283849097 0x150a427c2410471))) (q (q (w 0x31c11745438196 0x1d5627f875490a3 0x214e28182ef0759 0x215624881dd04fd) (w 0x215e07b80ef0b31 0x14ac42cc5330e75 0x2176177846a90b7 0xae2427c20b109d)) (q (w 0x63c11f485f8052 0x218e295872490c3 0x24007800d0b0d 0xdcc1dd87648b0f) (w 0x213e283884e90cb 0x1bb2433c52b0d69 0x9dc36948698a56 0x21b629586fc90d7))))) (q (q (q (q (w 0x8fa437c1ef0375 0x1abc424487181ea 0x219e29d88669093 0x21ce29d85330d65) (w 0x21d62f282010e71 0xaea43bc0c70461 0x63c2364879801e 0x342da487b8966)) (q (w 0x1c16382800f0012 0x141c17880f70765 0xeec1b9885290fb 0x2206177831a90ff) (w 0xe541cb833705b9 0x221600380ad1107 0x217a443c4b308e5 0x2416e4889801a))) (q (q (w 0x1cd4007884a9117 0x21be0fc886e9097 0x21e617482f110f1 0x1cbc007800d0b65) (w 0x223e05682ba911b 0x1122448c2cd0639 0x7c18944498926 0xb7c18944938636)) (q (w 0x225605683969127 0x225e17880f7075d 0x1fb244cc37b0579 0xce416e47ed853e) (w 0x21400c80709137 0xd5422140198106 0xbf244fc42b113b 0x14a433748a18692)))) (q (q (q (w 0x229624c851c9147 0x44405f800b00d1 0x3844108830914f 0x20c443788109153) (w 0x141440648ab84da 0x109c01c82fa901b 0x133a456c3b10766 0x14ac33948af8936)) (q (w 0x22ce07483b09163 0x22d6333847d0cdd 0x10c0ee8469032d 0x22e602b82bc916f) (w 0x19a245dc0d50e7d 0x44a45ec65f08f2 0xb1a45fc10d006a 0xe6229fc53f0b12))) (q (q (w 0x5cc22c48c186ea 0x120c33748c3893a 0x231e2238458918b 0xeca40ac1e11029) (w 0xfc0cb48c986e6 0x23361b983909197 0x233e1e182cf0721 0x133a468c1d3032d)) (q (w 0xd5421d48d386ca 0xd9422148d5884e 0xf4c1eb838491af 0xf5e06783a287a7) (w 0xdac183804f0bb1 0xc1e15882b306a6 0xd4e1c880270729 0xf5a2ecc09d0201)))))) (q (q (q (q (q (w 0x87246cc2b50566 0x2943d388db8eee 0x237e29586d691bb 0x1b4c470c5250dad) (w 0x21ae470886a91c7 0x238605b82d10725 0x1b1a361c8df0d85 0x1b5a46fc49908fe)) (q (w 0xdac22048e58a5a 0x23a6472869e91cf 0x11aa475c3650d6d 0x1ec09e48ed85d6) (w 0x3c00482ae91df 0x2272478c359055f 0x29410e489d884e 0x83e27e820e91e7))) (q (q (w 0x1d9247ac1c902ed 0xd8447847658a06 0x23de167839691e3 0x224a477c42b11dd) (w 0xd941de849f0926 0x14a436b489391a6 0x23aa47dc6cf11f3 0x19e42d74307860e)) (q (w 0x23ae27b88288cf3 0xadc15a85090aa5 0x21461018850856f 0xab2478c6cd11e1) (w 0xa4442848fd850e 0xeb402083b090a3 0x240624c845891ff 0xac415a80a3070d)))) (q (q (q (w 0x241611184589207 0x6b2483c04f0209 0x242e02a890984a6 0x211a47bc4fb11ed) (w 0xdcc1dd884789ee 0x243e1ab831c921b 0xad404f85cb11b1 0x13d445245cb8562)) (q (w 0x239413e869e914b 0x4a6130812891b3 0x1b3a488c20309ad 0x1adc18389138906) (w 0x2456101821c860f 0x240c33b827511d1 0x172c2d486130b3a 0xf0c35f86bb07ae))) (q (q (w 0x1a3415a82b3077a 0x19dc13a86128b97 0xad41c38903013e 0x133a48bc6bb0562) (w 0x196c46f891983fa 0xc1c24184890d9e 0x1adc2d083078b22 0xf5c18385aa8b23)) (q (w 0x164448b83b90d7e 0x1adc34682b50566 0x238c472869f0b96 0xab40f08830860f) (w 0x126412981fd098e 0x11fc24486c70cb6 0xf2435b86cd1226 0xc1c2f988e911c6))))) (q (q (q (q (w 0x164600688f0860f 0xaba2d0c3770729 0x76415642af801a 0xd6436685908b97) (w 0x2394435869e8b23 0xabe36682ae8cb7 0x23da2fac05d0be9 0x111c22e46b786ee)) (q (w 0x1b1e215843c8d7f 0xe1a3bec4230ef9 0xac415a886b91b6 0x29446c8612856b) (w 0x19dc3468203056a 0xad647186bb0cb6 0x1494369876f0b2d 0x184e15a83070dae))) (q (q (w 0x7bc35dc4b50999 0xce44188591055e 0x872157c6cd0a3a 0x26415782b70ae6) (w 0x13dc10188290722 0x127c2c88444855f 0x13dc15784eb0a3a 0x149429686d30d3e)) (q (w 0x19dc18386130dae 0xabe15a868d0cb6 0xad415783ff11c5 0x23fc15d42af91f6) (w 0xade275851c856b 0x13dc19883350722 0x140c1778472860f 0xabe15786c28b23)))) (q (q (q (w 0xba41ab82cf0625 0x196e25a84c68c27 0xebc02b83450629 0xb3c466467781ce) (w 0x1a7e12488e88d1b 0x115a361c3790761 0x23d422b482989da 0x233626f84ed08ba)) (q (w 0xc7234fc69f055d 0x22ac47148d986ca 0x1b3c47482af0d9a 0x1ada34fc69f11f2) (w 0x15c08846b78152 0x141c11f46cd81ca 0x238e032831c91bf 0x23961ff84f70721))) (q (q (w 0x43a474c18b0475 0x442087c01f004e 0x234a478c3c900ca 0x5da47cc49d03ea) (w 0x28c3a341c7838e 0x131c0f7883091f7 0x1d4411849138932 0x24007858e922f)) (q (w 0x226237bc6f7001a 0x140c1d783b105ee 0x7ce0f381f29133 0xa0425981eb098d) (w 0x61c0f581ac9237 0x247e2828236923b 0x11b4237850305f1 0x219628188649243)))))))) (q (q (q (q (q (q (q (w 0x5da2a5c5050a95 0x111c32e49238052 0xfcc1bc877c924b 0xd541ae800c8efb) (w 0x11e42418726924f 0x33c3a8822e9253 0x2232495c7430afa 0x1762446c72f0012)) (q (w 0x6c0d345d98282 0x13ec346492d804a 0x1941e381128d1b 0x16fe1fe85be925f) (w 0x194a498c0e90765 0x14ac32949338a4a 0x24de2968652926b 0x14ac32349398c7a))) (q (q (w 0x24f649986509277 0x15b23e8c18f0fa1 0x15b6004800d001e 0x24de49b82770c79) (w 0x23da49fc0cf0461 0x191a4a0c3730776 0x111c42e4943926a 0x251619c82da90bb)) (q (w 0x221a49bc9371279 0xd0c4904887830e 0x544083492188de 0x11b41a582f8927b) (w 0x100422249478cba 0x6ba4a4c3650786 0x56c49f416b82d6 0x22ac31e493f82ba)))) (q (q (q (w 0x11f432786530a5a 0x18ec49986510c9a 0x142a4a5c57d127e 0x120c29482c70ace) (w 0x13d428e84990c9e 0x19440d880010c92 0x91c49c40018a12 0x15f449f863b1296)) (q (w 0x6c424086368363 0xf9419783d50002 0x24cc0518385070e 0x18e40af815d0aa6) (w 0x1eda0d8c36f126e 0x111c28e845707ca 0x193c32584f50932 0x1204242847b0c92))) (q (q (w 0x159e2a8821a8a17 0x1424499850b0ca1 0xdbc0af815d0aa6 0x1e9c13e860a8a13) (w 0x1dba285c9370c72 0x190432787b78792 0xf54000847f08fa 0xe141c383e5065e)) (q (w 0x191c13e860b014a 0x194449b86390a16 0x1941e488d88a17 0x423f86411297) (w 0xf9419783d50582 0x246a000c385070e 0x11fc32586490932 0x101c3db864108f2))))) (q (q (q (q (w 0x191c00080a50c16 0x18f429c853b0c9e 0x193428486370a16 0x5742a989330ca2) (w 0xdbc49b863902be 0x86a000c1b10bd2 0x5640ae80010ae6 0x86a000c9370c72)) (q (w 0x24dc31c815902ba 0x600085a50aa2 0x15b20afc4eb0731 0x10fc183842b084a) (w 0x19341e283ff088a 0x8c406a86251286 0x4321815d02b6 0x1f120adc9330ca2))) (q (q (w 0x56c2f441b183d2 0x15fc3b9821a82b7 0x18e40ac815d02b6 0xd14222415b926e) (w 0x233c25441e9887e 0xdb421a83750a1a 0x11144558307068a 0x92441c843f1152)) (q (w 0xffc1e284f70c9a 0xe7449a86471272 0x432189330ca2 0x56e0ad863b0bd2) (w 0xf561b283c30889 0x122445582470c6d 0x15cc2be893f0c76 0x56c49986510c9a)))) (q (q (q (w 0x193c1ea86410436 0x18e40ac815d0a52 0x432183ff126e 0x18f449d89330ca2) (w 0x14143e840018a5a 0x6000865282b3 0x56e129805b0225 0xb6a0aec64d0ad9)) (q (w 0xd8426745098052 0x12d40dd450b893e 0xd6426784cd0942 0x18f4437850b02ba) (w 0x1934294852d0c9e 0x1dba250c50d0a1e 0x192423f8641077a 0x12840008645114a))) (q (q (w 0x14a4327852b0c8e 0x43f086448943 0x192425889128a73 0x190423c847f0c96) (w 0xfcc0ae8539077a 0x193c31e84a10806 0x14ac32385290a5a 0x194c00086450c9a)) (q (w 0x5761b084448003 0x432844a18806 0x17ca000c6530a4a 0x15b648185398d3e) (w 0x1ada2f4c3bb0d19 0xf0c2bd45f3878e 0x17161e485c48af7 0x233a305c5050fd9)))))) (q (q (q (q (q (w 0xccc183462589f6 0x17d61e485f4860f 0x165a309c3bb0c25 0x13fc442459787ee) (w 0x18e61de88d48c6f 0xa6a0a1c2410285 0xca421940b5816a 0x138c239429b8862)) (q (w 0xddc31b443188de 0x11ec240871a8867 0x11ce007888888df 0x159a31bc7f71179) (w 0x429f45678406 0x18ee3bb82208a7f 0x18f62be8743122d 0x14221b3c3670889))) (q (q (w 0xd941e64641866e 0x1cfa321c43f0882 0x40a322c1010e9a 0x149439c4647819e) (w 0x1c32324c80f0e6e 0x1c7c2c3464b90c6 0xd941e1843a8b0f 0x39c06e85b08c9b)) (q (w 0x194624086728c9f 0x2fa329c5370e71 0x223a346c00b000a 0x172c0d340bb8176) (w 0x1a7e1e281128b97 0x192235bc5251095 0x1494329471f83fa 0x107c20e870a8e9b)))) (q (q (q (w 0x18ac20d8634883b 0x14dc39b441d883a 0x11fc374441f8e9a 0x1cea315c6c10e42) (w 0x149438c46c18a56 0x1c5a3b7c7170e9b 0x55c30447778a4a 0x53c2e941578baa)) (q (w 0x23920a7c157028a 0x83c21941578772 0x3b444c420f815a 0x1f22219c0070852) (w 0x8ca2e9c50305de 0x22119c29101aa 0x14722eac36306b6 0xe62304c4a9094e))) (q (q (w 0x45a3e2c4dd09da 0x410241178002 0x15260008548840b 0x15ba001c0010005) (w 0x40d9456f8002 0x600085428367 0xe001856b0301 0x150e302824b0d35)) (q (w 0x1f46223818b08d9 0x3c004800d0b81 0x3bc1d847ed8e26 0x133a1d8c37b0a0e) (w 0x17f4407c3650932 0x14a429586050c06 0x740d448638a4a 0x5043a24885835a))))) (q (q (q (q (w 0x18a430b86ed0db6 0x1862444c6910cf6 0xefc2224619813a 0x22a63d68430911f) (w 0x22f644c82fb075d 0x233e0a480c90c89 0x140c0c682f708e1 0x2c412288129207)) (q (w 0x23a628288e88163 0xb4405983c70725 0xe4c00d83149227 0x33c117491785a2) (w 0x3241d049338406 0x7f433649358842 0xd94262466d8e5e 0x19b249bc48f0922))) (q (q (w 0x1f42336c4890906 0xe417c47d18a0a 0x24ee29487349273 0x24fe088808b0225) (w 0x40a4a1c1470209 0x1584081494d8146 0x8dc4658238929f 0x2546059869e9197)) (q (w 0x15e44a9c5550bb1 0x255e067863c92ab 0x256611884d507ad 0x14ac39789370e25) (w 0x19b439a86e70a52 0x116449184568cdb 0x1c4e05482ba8dcf 0x1cd23e9c03f0fa5)))) (q (q (q (w 0x23415d47358a5a 0xdcc0ab408d804e 0x13dc1b9835282af 0x384088493787fe) (w 0x1aba4adc0650792 0x882336c66d0e6a 0x59c10d46af82c2 0x1cd6012817682cf)) (q (w 0x19b42478491098d 0xee421e448f8e5e 0x123a248c4010852 0x10417c448f9276) (w 0x1cbe12382ac8cdb 0x33c017802d12b1 0xbe12e811a805b 0x1ef208dc2990e5d))) (q (q (w 0x5f40d540b7816e 0xc5c1b283ca84bb 0x149435a43cb8632 0xbc044472f8d66) (w 0x210c1048151028e 0x158c2ab854900a2 0xb0c162802d063e 0x1d1c32383d3065e)) (q (w 0xf5c1a08385070e 0xbe067873f06de 0x1a62028c5250ce5 0x14d435a40898a52) (w 0x54180858a8413 0xf4c1d181030682 0xe141c3832f0e7e 0x14b4344401586de))))))) (q (q (q (q (q (q (w 0x1a1a162c6750587 0x14ac3444301905e 0xf4e122823c863f 0x11c22a4c3650625) (w 0x122c2a945578326 0x14b440c448d891a 0x58e0b182208aa7 0x59a2b1c3c90a91)) (q (w 0x92408641678406 0x206624c845a8f7b 0xe141c3832f0a7d 0x20be13e861a8a7f) (w 0x1a22421c27d0c45 0x9f430b493b84ee 0x25761e488d692b3 0x1c624afc53b0e2d))) (q (q (w 0x101c3db49618a76 0x71e01081c692c7 0x25962fe86430c05 0x5da4b3c4e908ad) (w 0xfcc42544a7894e 0x25ae223845692d3 0x1e1a0ddc48f0375 0x123c14a4787891e)) (q (w 0x8d62478234852b 0xa022a2c48f0a89 0x123c3cd4281891e 0x1e6624787988f37) (w 0x70a135c48f04d5 0x123c3ea41c3891e 0x50e24781428fab 0x20c2412c48f1049)))) (q (q (q (w 0x123c13f4831891e 0x26247800884ff 0x320fbc48f03ed 0x123c007400d891e) (w 0x222e247888a801f 0x22aa437c48f10dd 0x123c3eb48ab891e 0x21e624788788faf)) (q (w 0x7ca41cc48f1071 0x123c48d41f3891e 0x249e24789269237 0x11ca2eac48f0ba9) (w 0x123c4544473891e 0x123e24787ac9153 0x16623d6c0090b85 0xd54425496d801e))) (q (q (w 0x342dd496f86ba 0x1ce24b8c009001e 0x46a4b9c6ed12ba 0x50c324497583fa) (w 0x25de29887168287 0x20924bcc1e704d5 0x1eb24bdc1fd04e6 0x116a3d6c00f001a)) (q (w 0x6ba4bec16d093a 0x7ca4bfc2db00b6 0x3c2c2498184da 0x7cc40845858012) (w 0x25b2408c26d1062 0x208a4b6c009001a 0x17b2411c3c900ca 0x260e30785e7014a))))) (q (q (q (q (w 0x261627e816f0d7d 0x261e0f581f50375 0x33c00a49898356 0x3242ec402f805e) (w 0xa7c14e81ba8bb3 0x46e4c0811a853b 0x24007800d0021 0x5e00b853e853f)) (q (w 0x6ea2c2c00d0b09 0x27c41349818526 0x23a4277865c904f 0x26360e881809317) (w 0x20924c7c18b123d 0x264613d826d03e6 0x69a4c0c2971301 0x1aa20c2c18500aa))) (q (q (w 0x14ac33f41a78a56 0x1b361e486cc9327 0x259a4cac3590881 0x259e452849909ea) (w 0x265e39b89750c65 0x2666442817d0351 0x256635189590dd5 0x12ea4cdc2471155)) (q (w 0x94c4c8499d86ae 0x19bc3db8664933f 0x25e43ea49a18cbe 0x1f1c1f7859e8fab) (w 0x188c04f86068b3f 0x268e49c81ac92f3 0x4ea4d2c16d0f25 0x11b24d3c1db03b2)))) (q (q (q (w 0x1ecc3a349a98966 0x132a3a3c36f070e 0x146c0f589ab896a 0x16b400a49ad84fe) (w 0x15fc2c0859d0aaa 0xd241928434935f 0x208c1b2843b05be 0x100c16f49b19296)) (q (w 0x16c216fc94b1362 0x251422c49b180aa 0x12a4402851c9367 0x253e4a785ae900b) (w 0x1d1e04f81530e8d 0x117422c80271289 0x25160e28824804f 0x26d61fa8405001d))) (q (q (w 0x26b24dbc17105b5 0x207408749ad86b2 0x126c165845a821f 0x10461ec84109373) (w 0x26ee1f984030f59 0x139c1a589871345 0x62c474898b0422 0x5c4169845a9317)) (q (w 0x1d463a8821c9347 0x1d0c2aa85a30029 0x33c3a085730af2 0x1364271845c802b) (w 0x37c06c85b0937b 0x8842ba810081bf 0x27063e682ba937f 0xd9441187871295)))))) (q (q (q (q (q (w 0x27160a085409387 0xd7c26749c787de 0x1f5612387d49393 0xc5a0a4c1490201) (w 0x4d24e5c04505c2 0x28c00a4135823e 0x273624e84ce802b 0x1d7e17082c10ebd)) (q (w 0x240233cc6790e7d 0x273e27a88a509d2 0x13bc10889a90375 0x2746282829d047e) (w 0x14341ac836108e5 0x22944e7828312ce 0x1dfc00b822093a7 0x23ea00bc7730b3a))) (q (q (w 0x80c0a988f30aea 0x526064814891e7 0xe1247dc0a50c45 0x1d0c2d183a1105a) (w 0x20b61b785730af2 0x1cfa4eac20311b5 0x504322494f929e 0x19e2322c0c90842)) (q (w 0x81233cc4210522 0x12c4218420582c6 0x1ebc227838693af 0x16bc2d485510b3a) (w 0x28c1b780cf0e7e 0x18e03181b093b3 0x5da0d8c5750205 0x11941eb49db838a)))) (q (q (q (w 0x24442bf85a90462 0x2446067836f0406 0x13124eec4b10999 0x35433c49df8962) (w 0x116413d89228cf3 0x111c27a849908ae 0x278610186789247 0x20c44c0880302b1)) (q (w 0x74c218480384f6 0x115c253845c93c7 0x58435f44a789ea 0xb4c0ba845c93cb) (w 0x17fc491860293cf 0x27a62f58481090a 0x201c4f5c4b31061 0x1fcc0fe852b0bfa))) (q (q (w 0x86430085f713d2 0x248c2e349e98c0e 0x120438649ed8cbe 0xd9424c89ef8cca) (w 0x24024f8c4cd098e 0x14ac4f849f389ea 0x20c44fac86f0966 0x27de10c89ed04da)) (q (w 0x197a404c8091169 0x121430f48b59076 0x4c29f49f98c1a 0x168c06b80d1094e) (w 0x21ac2bc882d0582 0x1a641e48203043a 0x112c10c836f0e2a 0x2024124852901a3))))) (q (q (q (q (w 0x27e429580a5116a 0x200c06840d784fa 0x14ac06b8529088e 0x22d413e89f9014a) (w 0x14e44fb8809088e 0x12640be40d193d2 0x12cc0d48885098e 0x9ec1368831091e)) (q (w 0x35e129821903fa 0x1a42416c1f30359 0x264431489e11006 0x123c41680650c56) (w 0x94c06b827b04da 0x1c3a068c9e901a2 0x9b443788d30a56 0x11bc24287270932))) (q (q (w 0x204434b40d78cd2 0x94c4c8862f13c2 0x27a406886e301ae 0x18be328872481a3) (w 0x194633984850e71 0x120426384990e49 0x21bc41886730966 0x21ae328880384da)) (q (w 0x123c0d680650dd9 0x94c13d826d03e6 0x27a4068872b10d6 0x1a04240865481a3) (w 0x1a14242865493d3 0x21bc25984c693ef 0x27a44fb88310932 0x27e6068826d04ee)))) (q (q (q (w 0x26940f9848f0351 0x27ee223826902de 0x19ec12980651059 0x9b413b848f0bda) (w 0x27e606889f904f6 0x3444fc82770d05 0x21ae435872a81a3 0x19bc33382771245)) (q (w 0x242c17c49f98c6e 0x22a424c83430bfe 0x20c425984cd098e 0x9b413d848f03fa) (w 0x260406d823493fb 0x1a644f0873893ff 0x18c448585b313fe 0x94c4c881f3110a))) (q (q (w 0x123c4fe86030d0a 0x9dc136827b073a 0x131c0f082ac93fb 0x7f412988310932) (w 0x27f449486010e36 0x1224241847f13f2 0x1afa068c0d105fe 0x201a4fec2d302e2)) (q (w 0x1c444378a018966 0x19ac242852b0e5a 0x1c4607088208cd7 0x17fa2f3c76b0bcd) (w 0x26823b5c5f710c6 0xe141f2876b04a6 0x14ac10e85790b46 0x17bc10185e7014a))))))))) (q (q (q (q (q (q (q (q (w 0x7cc431476b8556 0x17ae2fb85eb0bfe 0x218e41681dd098d 0x7cc03288310932) (w 0x183430f89590c3a 0x183613e826d0a2a 0x197c333880f0cc9 0x131c24c870c92b3)) (q (w 0x19441681dd100e 0x278440886909343 0x25644c889a10c52 0x1cf2501c86f0a56) (w 0x20b4318818313c2 0x1ba433780651322 0x17ac13688311406 0x9b4231836f0ed6))) (q (q (w 0x11d423b847b04fa 0x256433745eb81a2 0x1ea420b896504a6 0x14f42e8854705c6) (w 0xe141f283ed07ce 0x15e43a1848d0b46 0x29446e821d0ae6 0xaac2f785e70406)) (q (w 0x14541b7839d0702 0x11dc23d827d0a72 0xaae2f580d108ea 0x131c3b884990d29) (w 0x6bc0ee818302c2 0x1b408b42e3905a 0x176c37286290262 0xb8c0308065029e)))) (q (q (q (w 0x15442ac87430832 0xfac3d385a50b36 0x73c052847506de 0x1b44d086ec80db) (w 0x11ec43786731322 0x9b4418873908ea 0x181c306847704fa 0x11ec29c85eb0556)) (q (w 0x1b6068847508ee 0x19441881f310c5 0x195412886850eb2 0x1454036867b0bda) (w 0x11dc23d827704da 0x34423c80d108ea 0x15b4103853e80db 0x67c2a8859d043e))) (q (q (w 0x16bc2d48049008e 0x12041b7873f129e 0x27b441d40478146 0x12623d81990dc6) (w 0x34615982b10ec1 0x45e43784b313e1 0x45c39084f50d7d 0x14fc160801302ee)) (q (w 0x8142bc85a3070e 0x35c33580cd018a 0x12040cc836f008e 0x14ac0e78049090a) (w 0x1a12023c47b01a2 0x11c062c683022e 0x11ec24281990a56 0xc2c23840478092))))) (q (q (q (q (w 0x14140c78441087e 0x5437386990a36 0x1b3c38a84f5088e 0x35c33581170e42) (w 0x9dc418826d04f6 0x11c20b841b018a 0x20c4024860f10d6 0x9ec136827d04ee)) (q (w 0x664240848508f6 0x24006858c808f 0x11d43954049801e 0x3361238810818b) (w 0x27ec39540d18d3a 0x135a06bc24d0d42 0x24cc3c5857f089a 0x80c06785210a3e))) (q (q (w 0x11dc06b411786de 0x27d433440d78e72 0x11d4225865f1012 0x1a0c500867e8263) (w 0x276429582058cf6 0x280434b421f88ea 0x2662128c6c50d26 0x942155c2470306)) (q (w 0xaac23a821f0a56 0x276435c421f8896 0xaac23e821f0d0a 0x45c102421f8896) (w 0x106c23a844b04a2 0x1a1408b86b8840b 0x7cc155821f040a 0x183c225847d0262)))) (q (q (q (w 0x228c4378958822f 0x203c33f41318a56 0x1d0433d8681040b 0x1cfc29585af0aa2) (w 0xaac34a421f819e 0x1a44407869284a3 0x94429582b39336 0x54340421f843e)) (q (w 0xb8e11582af0e3a 0xc2e387880f0dc5 0xabc00a848b1221 0x81433d43e78456) (w 0x131c259830b07ce 0x106c28f82e30932 0x8141598250840b 0x52102c21f0836))) (q (q (w 0x5629486850e5a 0x5210fc0cd0111 0x88200ac22b055e 0x5410f42518aea) (w 0x45c09881f3040a 0x9f4136827b1062 0xba00ac04704ee 0x1d0c24685550b46)) (q (w 0x1d042b985790afa 0x1a24017c36f0406 0x9f4307822b055e 0x344339411784ee) (w 0x1b400a8047022e 0x11e4f584c6802b 0x1a14341875903fa 0x126402341178a2a)))))) (q (q (q (q (q (w 0x7f434a8697008f 0x8ac157802e8263 0x4c434c402f8146 0x1b408b802f019a) (w 0x122423f89f908f2 0x9dc00a82ff0906 0x11640e286e6802b 0x13d4036c499088e)) (q (w 0x1aac35886ad022f 0x664240848508f6 0x1aa43b389c28263 0x4c432c852b0d46) (w 0x206c00a85f103e7 0xbac4eb4205802a 0xfcc2018848843f 0x11f40f986b08567))) (q (q (w 0x8820f9c0150be2 0x15443bf82e3889e 0x189a185c5af0b52 0xf9e06080c913a2) (w 0x98424f83e31091 0x137427681bb0a3a 0x105c32e888709d2 0xf9c1d1873f05c2)) (q (w 0xd9415987890616 0x141410f852b0d52 0x28c017868b0f82 0x11d435886ad03e6) (w 0x196433a836f08fa 0x7ce00a86a30262 0x15041f3c0c1027d 0x5441a6834f0c4e)))) (q (q (q (w 0x18441f282b30c8a 0x9c412f8261114a 0x261c26285d70a1e 0x1aa4407836503fe) (w 0x541b784990a56 0x1aac10280a31036 0x196433a86a303e6 0xa0a0f9c0150262)) (q (w 0xb6c19883371236 0x111c480845702e2 0x1aac356849909ea 0x120c23f84790d62) (w 0x816098865905fe 0x1ad2138c2cb0f3d 0x541c0820503e6 0x8161ab89dc83e7))) (q (q (w 0x12cc0f58807034d 0x120432c81f304fe 0x11d4356847f0d46 0x69e00a86b5002a) (w 0x1314263830913c5 0x111c22b827f0966 0x122423d86a30d5a 0x2622141c49909f2)) (q (w 0x131c2678855061e 0x9bc23c81eb0d46 0x116422386ad04fe 0xa0c32c816f1032) (w 0x540d386ab0932 0x1ad20d3c1f309f2 0x69c0f9c6b10a52 0x12c44254015802a))))) (q (q (q (q (w 0xace25888ec834f 0xc3e0ee81d3098d 0x6fe37381bf08b1 0x13a4287887b0375) (w 0xfb61aa86c687d7 0x103e252840f0a39 0x1e4a20cc7a10741 0x8c19d444d838a)) (q (w 0x113e1de85d28677 0x2c2245c50310b9 0xee449b40b18416 0x135e125895a891b) (w 0x21ea28fc4fd13cd 0x13d420745398a0a 0x14f61e489c2881f 0x25ea158c2b10b15))) (q (q (w 0x203c449453f849a 0xa0e14181308a8f 0x27fa16fc3c905bd 0x27c32245598492) (w 0x35e06b86508adb 0x1aea2bac4991209 0xfcc402458b86ae 0xd6c2ed458d8a1a)) (q (w 0x208c3af894a8ba3 0xd2c33645d386de 0x175e3e889251316 0x179e26281d704fd) (w 0xd8426284b304fd 0x231c22b817505b6 0x17ae24c84f9088e 0x87c10281d30329)))) (q (q (q (w 0x179e2f3880e8bdb 0x8ca2f7c2491155 0x8ce21080d50832 0x18a20cc8fb0d11) (w 0x258400a406386d2 0x18362e3865e8be3 0x11bc33384750cd1 0x199423d870e88df)) (q (w 0x5429685f08c23 0x191629686508c4f 0x171c306847f0ccd 0x54296862e8c1b) (w 0x13e422385748cbb 0x15d623d872a89f3 0xd942f346698ce6 0x197424c84f90c6e))) (q (q (w 0x189c00a82a504b2 0x20ec46288b484b3 0x5412c864489f3 0x11fc244866684b3) (w 0x1bb440789608bcf 0x6fc00a86730912 0x6fe27a8499088e 0x96400a82450a5a)) (q (w 0xacc42542598cba 0xb6a322c4e10a1a 0x952335c3090662 0xa9446382590446) (w 0x197424c84f5002a 0x54296866884ab 0x165400a425584aa 0x197212ac25504b3))))))) (q (q (q (q (q (q (w 0x122436f41bf837e 0xfcc0d3466d8cca 0xd9432284c50a3a 0x6fc22b85eb0596) (w 0x13d41c08669088e 0x14b4313865d0932 0x181a0dfc259002a 0x1a2420c80a312c6)) (q (w 0xfcc09283e28c8b 0x6ec27682cd1096 0xb8444384710796 0xc2c1d083a3082e) (w 0x3ac07885b100be 0x135c1f5821f0182 0xe74282818b13a2 0xd943c4836f0702))) (q (q (w 0x2764303430b837e 0xbc30343a18ba6 0xe8420b89730797 0x6fc0cc830b0d3a) (w 0x181a185c47f097a 0xe1a1d0c5d3119e 0x15743b9859d05c6 0x25a20a4c36f0292)) (q (w 0xb7c21d82eb059a 0x181c1e488231296 0x18d41d084170292 0x1a241b286450616) (w 0xe041ce87250d7a 0x5262f88015037e 0x1a0a062c0c50e49 0x1c3a166c68108ea)))) (q (q (q (w 0x52406242df8ed2 0x246a0a4c0150a5a 0xd944ef42e38932 0xfcc20182db08e6) (w 0x5c431382e313a6 0xe0422388c708ae 0x13d40df8015054a 0x16c2171c1490932)) (q (w 0xd34090813f01e2 0xa7425d834f04c2 0x1e2426281eb130e 0x1bb41b289a3101e) (w 0x3242a040f18932 0x5344e9860707ca 0x144c2f282811046 0x203c26281ff03d6))) (q (q (w 0xdbc31a86ed06ca 0x3c424c8015054a 0xb8c313872b08f2 0x1bb2078c1bf0292) (w 0x1cac23c80f10c8a 0x181a078c62705c6 0xa04411862311e6 0x203c26281eb0a26)) (q (w 0x1264376869d06ca 0x54078872b08f2 0x6fc0a482e30c4e 0x5416180150a5a) (w 0x11fc23a86e281e3 0x1b8423c871a8243 0x7ac50041218242 0x3c40df86bd04fe))))) (q (q (q (q (w 0x31400a852d0c4e 0x22a20a4c0150a5a 0x6e4259891d1272 0x3c00482be829b) (w 0x100c4d681ff801a 0x5bc4e789f307e6 0x6fc07886270292 0x11dc34140f184b2)) (q (w 0x11dc37141498d0a 0x1d3c08041bf8dd2 0xa76286851c84b3 0xb8e05583770819) (w 0x1ec4185c0250725 0x1dc418434f85b2 0xd9e1e183668743 0xfae1f984030ded))) (q (q (w 0x5f2206c4470f05 0x135e0d488850392 0x251a0eac1d50375 0x1ec22e9c18b0a0a) (w 0x190a2f8c44702e2 0xadc4234627884a 0x84411f4645893e 0xddc13e80bc8cbb)) (q (w 0xf0c1ff86250726 0x3c15c4681859e 0xb5616c82d5001a 0x222c00782bd0731) (w 0x209216cc00d0012 0x1a2e13d826d10de 0x1a5605480b30b81 0x239203ac0750101)))) (q (q (q (w 0x2400782bd0572 0x7a42cb8361001a 0xf141ff87b7088a 0x1ac64c082348103) (w 0x231a35cc2dd11c9 0x76441846bb89ea 0x20a447b46bf855a 0x1b1e27b8499059e)) (q (w 0x13dc1fb83750721 0x194e29586528d9f 0x1574371c7731229 0x33c38ec1010e37) (w 0x11941d24721813a 0x18f62b987430c7a 0x1cb612980650f1d 0xdd41f1874b0729))) (q (q (w 0x1d4239ec4f70a1a 0x15742ad87730e86 0x1d2e064809d0202 0x102428d865b1095) (w 0x43c15e451b87ee 0x146c1ca839306ee 0x86c04c8161030a 0x80c06a863d043a)) (q (w 0xe7420e84f70456 0x181c12980d10c6a 0x20c431181450e96 0x18d41ce841d04fa) (w 0x14ac395866903fa 0x131c24c84d681a3 0x200c087c48f04a6 0x12cc0a2874b0c0e)))))) (q (q (q (q (q (w 0x9b4418862310de 0x107410c827d04f6 0x3442958635073a 0x3ac44285b081a3) (w 0x91c19681830ef2 0xa540aa87210d3a 0x9f413d88310c46 0x3ae4cf81fd0c0e)) (q (w 0x14ac06881838cd2 0x14ac06880eb1006 0x1602068c8670ca6 0x86e06a893312a6) (w 0xf1c196c4790dd9 0x9f43a5862289af 0x18d426b86070296 0x60c395839d083a))) (q (q (w 0x346295865301a2 0x194a0c1c4890dd9 0x135e29580d11006 0x514087874b0c0d) (w 0x9b441886230966 0x135c0fe827d04f6 0x8641ce841d0c6a 0x516068852b0ca6)) (q (w 0x3440a280eb1005 0x1d4a068c6530a56 0x3ae14880d50f56 0x1332068c0d110cd) (w 0x34449d4145861a 0xf3a068c8670a56 0x5161cc8395028a 0xa8e0da81b70545)))) (q (q (q (w 0x3415e80bd0731 0x129416a800f0012 0xa4410d441d89ee 0x94612881068437) (w 0x22944b3850d05a9 0x146e28688a489af 0x212a31ec50d1119 0x3c05e47218812)) (q (w 0x1d4606889ee8e9f 0x1d661e1847f0cbd 0x7a42cb83610b09 0x1d641ff83d5088a) (w 0xf0c2e346678cce 0x1d3a2e3c7510cce 0x165c1b082d90012 0x9f41ea844503d2))) (q (q (w 0xb6604083ff09ee 0x1d2a2e3c7510b8e 0x1842333c4210282 0xe623a5c4f700da) (w 0x26aa22fc45f0e6a 0xd64136883110de 0x143422f82d50e6b 0x147413d84e909d6)) (q (w 0x171c24c874b07fe 0x1c622e3c0d109ee 0x1d3e354874b8a5a 0x19623a8c5c701a2) (w 0x171c317852d0262 0x13dc03686368263 0xffc45284eb0c4a 0x1aa2036c7510262))))) (q (q (q (q (w 0x34438c852d04ee 0x50412c413180da 0x9dc03642598842 0x196424086aa8b8f) (w 0x171e2e3862f0a5a 0x18943a8c1830ce5 0x1d661ff88a509d6 0x1d6429682830cb1)) (q (w 0x4c403685c704ee 0x3c423f85b880db 0x12d408782de8263 0xe6c39e849f0fda) (w 0x9f40fe870d0262 0xe7414d81b9036a 0x5f40c24131933e 0x94c09886950166))) (q (q (w 0x4c641881b503fa 0xc440ee82d104b9 0xe541cc8145079e 0x61c16f4145836a) (w 0x18b414a807b03ca 0x127c3f684b50cce 0xdd413e851d0c36 0xe7438c814509d6)) (q (w 0x13dc41881b503fa 0x51609885fd0cfe 0x54436f80630bb9 0x86c316871d08fe) (w 0x1a4a031c831019e 0x7f438680630556 0x19fc38c8831036a 0x17f40a28099105e)))) (q (q (q (w 0x1b7a031c2770262 0x1c3423f82df040a 0x7f420483f70fda 0x344036806301a2) (w 0x1fb2031c0d10e9e 0x4c626b83f70812 0x26944c3865b0375 0x51624c84e90a1e)) (q (w 0x6160fe865b1061 0x18c24c81310e9e 0x241a031c06d01a2 0x27448a413182a2) (w 0xf415381e48437 0x61c218814d05f2 0x6d40fe81210966 0x20c41ff839d07aa))) (q (q (w 0x205a12ec06d00c6 0x9740fe8831096a 0x3aa12ec06300da 0x14f430340eb8842) (w 0xffc1ea86bc8507 0x1aac23f86a28537 0x14b41ff83d50557 0xd4c35c429b8536)) (q (w 0xa6a1ccc3ff09ee 0x135a12ec06304ba 0x9740a2c8a5028a 0x18e036806307fe) (w 0x1b638a85290e31 0xe42068c06301a2 0x2a4183800d0572 0x11142c684eb0166)))))))) (q (q (q (q (q (q (q (w 0x13dc1e288050d1e 0x18f4254425d87fe 0xe6e03188088537 0x7ca1e7c7f30c0d) (w 0x14c03a41f38b2a 0xdb405481f70656 0xe5419d826d1062 0x9f4304862506a6)) (q (w 0x14e28683750d9e 0x111418384f7111a 0x212a03ac3c507fe 0xc1c03a852900a6) (w 0xffc27b83c5088a 0x189427c405383e6 0x117a03ac3ff06ea 0x9ec13b84e909d6))) (q (q (w 0x223416a84a50a3a 0x1d61ff84f700ea 0x1d40fbc5290ca1 0x34403181f30736) (w 0xcee1e281e880eb 0x4f409d80910255 0x18c4215829500f6 0x20c430f86850cce)) (q (w 0x9ec13e827704da 0x180c39c839b8652 0x7cc0fb83ff0676 0x1d6068806300ea) (w 0x7de30f821b0d09 0x6fa08dc11b0c61 0x14c12e41bf9252 0xf0c3ed829a80a7)))) (q (q (q (w 0x13dc350862b0a52 0x97603180d107fe 0x1bb439585f10d01 0xa6e39c848308ee) (w 0xd9c1d283030dd1 0x24cc32385e10a42 0x15f43a1855502a2 0x2742b985790e3a)) (q (w 0x1a1413e861f03ee 0x97413b829b0a52 0x14c1e780cf07fe 0x7de03180d100ea) (w 0x187c34c86670235 0x14a4342827d03ee 0xf3c12e82770536 0x1d4068806300a6))) (q (q (w 0x46e294839a80a7 0x46c35080d70535 0x18c029833b079e 0x7cc03a80d107fe) (w 0x22c05e405380c6 0xe64183844480c7 0x13dc16c880509d6 0x12ec265407587fe)) (q (w 0x107415b88e481a3 0x35e1ff84f705aa 0x13ac207800d0579 0x35c47282e3016e) (w 0x21b206bc3ff05aa 0x14c37880f100a6 0x3c4364411b81e2 0x14b437e41f780a6))))) (q (q (q (q (w 0x14a437e425d8d4a 0x122436d429b8df2 0x14c0788661056f 0xb8e2f5892285b3) (w 0xd641f5829d0ded 0x12640fe850b099e 0x3c414d829d89ea 0x14c16c811b03ee)) (q (w 0x7de02980f104ba 0xb6633084810de5 0x20c219dc05301e2 0xe6e407836783de) (w 0xa6c08d81f70676 0x14c12e805301e2 0x11d4379433b81e2 0x1bd21d2c0f100a6))) (q (q (w 0x7f440383a513d6 0x14b429486a50df2 0x7dc07880530dfa 0x9720fbc33b0236) (w 0xcec0fb829b053a 0x14e02980f10236 0x46e0da81f10031 0x20e04181cb0031)) (q (w 0x13a413d82770dcd 0x620e5c499114a 0x924388401980f2 0xb3c1e3839080f3) (w 0x7de0c9891e83e3 0x46a12ec3c711ed 0x77c418411b80ee 0x7ec0308085055a)))) (q (q (q (w 0x15a42b541df84a6 0xcee1678316853b 0x115a1d2c4830dd9 0x1ce21e7c3350662) (w 0x120c30f43a5874a 0xafc22b440f8c2e 0x3c16a8009001a 0x131c2cb8307068e)) (q (w 0x126427b81fd1232 0x117e00482bc883b 0x19ea196c32d0e55 0x1912254c68308f2) (w 0x13ae1e183ff09ee 0xc4a010c02102ed 0x181a27bc31d0072 0x2a44d8450f8aca))) (q (q (w 0x15a63f481110acb 0x15ae1ab835f0011 0xeb20a2c3ff0289 0x20da2c6c3730772) (w 0x1e5c1c245978962 0x171e05181008b73 0x1bec391857b0dd5 0x10c0ca45eb8e2e)) (q (w 0x145a2f8c46d08d6 0x2941f7821d0aee 0x29446d87c68a2f 0x7660ec87ea8aef) (w 0x1c2a304c3f3087d 0x3c431ec7070a52 0x194602986ee8c8b 0x196e38388a50e01)))))) (q (q (q (q (q (w 0x5a340c5290df1 0x8fa00bc4d5040e 0x21840dd42078086 0xedc17d827b1302) (w 0x2c0488127012e 0xde428383290252 0x108c3be8609077a 0x118427388de812f)) (q (w 0xf417d83a10f86 0xa6407a813d076e 0x3d61bc85070652 0xef407a827d012d) (w 0x96204bc4230c12 0x120432d40f58192 0x198c28683f3090a 0x25e0298097019a))) (q (q (w 0xeb209ec4990e69 0x1f2c15c425985d2 0x1d4486887d10f2 0xdcc1dc8157091a) (w 0x12043804075812e 0xb6403a83a18cc6 0x8203ac05304ee 0x129419f87cf04f6)) (q (w 0x1bda010c35d0596 0x861de802111aa 0x841f5813d0d01 0x198415b86fd012e) (w 0x1d402982770dde 0x16341d882b48043 0xee424680d7084e 0x1c1a15ac50706e6)))) (q (q (q (w 0x198c27a84850396 0x841ff8097056a 0x334029827700ea 0x1c0c08b87008043) (w 0x121423d84810e0e 0x9dc06680f10cc6 0xef412c40758042 0x124c15e4259884e)) (q (w 0xba412c88970762 0x109c28383bd06aa 0xade066860c856b 0xb6637685290dd1) (w 0xb8e27c82e30c6d 0xb8a1d8c59d0b71 0x8406682b70702 0xade1de889c8043))) (q (q (w 0x15221f5c04d1285 0x2444682b910f2 0x11861de800d001e 0x12361de84850fb6) (w 0xad424687db0b09 0x841de80cd012e 0xef43ed402180ea 0x1bdc15b865080eb)) (q (w 0x841e487db012e 0x3a431e448d87fe 0x9242f788311042 0x123624680f10042) (w 0xa6a273c00f017d 0x141c498429b8c8a 0x239437b80f10e0a 0x2415c82bb057a))))) (q (q (q (q (w 0x1f6c24681e9001e 0x92404b83c90d9a 0x3a421a448d8042 0x7a441880791042) (w 0x841248097087e 0x1e41df829a80f3 0x1e204bc0210bde 0x1e60108097078a)) (q (w 0x1bbc01085ef0c89 0x25e03c83ff00a6 0x3a43de87e9114d 0x20e413b8097077e) (w 0x1e41ff8407019a 0x860108249091a 0x1be203cc0890d39 0x1bdc3308361090e))) (q (q (w 0x108c0f4888f0db6 0x1832044c3bf087e 0x14a4425409785c6 0x25a14dc88d01d3) (w 0xffc04b42e38702 0x121e15c8156812f 0x175437b800d001e 0xc1c1b6448d86c6)) (q (w 0x108c24680890102 0x25c447843f03d2 0x1c2044c3bf05c6 0x1afc41e8363125a) (w 0x44c13d883103be 0x7ec03082ad04fa 0x4bc007406184a6 0x1a3405f810905f6)))) (q (q (q (w 0xefc04081ad021e 0x7640dc81b504ee 0x79c15681e104fa 0x139a040c08904a6) (w 0xdb444783ff07e6 0xefc03082770102 0x1d72030c08904fa 0x13a4236408189b2)) (q (w 0x79c15681e103b2 0x1374236409784a6 0x20445680970a3a 0x2fc06e893f06f6) (w 0x100c4478307066a 0x7641df827700c2 0x79c15681e104fa 0x1b8a030c08904a6))) (q (q (w 0x8bc2c7857f014a 0x442e188eb0406 0x30406e85b7057a 0x84030810d117e) (w 0xa1c13e8277077e 0x22412981e7055a 0x44496815a8023 0x94c1df81e703b2)) (q (w 0x108c30440118112 0x46008883080c3 0x56c01281e70b95 0x374193883100b6) (w 0x110c1a183af01ce 0x2241298011084e 0x1f6c14d4011877e 0x4415b83bf00c2))))))) (q (q (q (q (q (q (w 0x20425e84608103 0x18400887db056e 0x10a407c4011877e 0xef42818765075a) (w 0xc4c1b2888c8103 0x16ec1de806108ee 0xc9c01080110102 0xef403088790572)) (q (w 0x22615b800c8103 0x2061de80610102 0x18404080890579 0x3c0048075077a) (w 0xae203ac3bd00c2 0xe42040c0f701de 0x25e16a808987fa 0x1f5a05fc4fb0092))) (q (q (w 0x14b42d8410f8492 0x38607083d283b3 0x232c156821110dd 0xb8e029867c83bf) (w 0x1f6217dc4990d75 0x10041c9430787fa 0xeb61f8843e86db 0x38c3bd43d38846)) (q (w 0x14942cc448d877e 0x11ac0ee84b889bb 0x9d414f44b988e2 0x13fc1c8429f813e) (w 0x15fe29485b089cf 0x23fa1b6c3c506d9 0x108c47f45b9884e 0x172e27f88c08b77)))) (q (q (q (w 0x212a2eac0b3072d 0x165a1b1c35b06c6 0xa4185459785ea 0x17be16788cc8617) (w 0x23da304c49b08ad 0x159408645ef8bde 0x44a06fc0df0222 0x2ce06f80b3003a)) (q (w 0x37e07680f30b61 0x2743b880c712a9 0x141c01a80f881e7 0x96418a80df0116) (w 0x21e4425896f076a 0xeec1b985bf07e2 0x111c48186728acb 0x1916376832d0912))) (q (q (w 0x108c16a80891095 0x22627d8373084e 0x191433981710b61 0x1c82322c6ed0912) (w 0x194c39d86130d9e 0x17a416783bb0a66 0x212c32783b48ca3 0xdcc2df856507e2)) (q (w 0x194438c45658776 0xb3c2f480250aca 0x159637e84fb1282 0x100403188990659) (w 0x10fa328c38d0112 0x135a044c3b90112 0x1cec24c865b830a 0x1c6443385330ca6))))) (q (q (q (q (w 0x107439d40898112 0x1c6443385330ca6 0x5dc044838d0ca2 0x1bf41138025038a) (w 0x2a432240898aca 0x2262b286fd0112 0xecc1ec834905a9 0x89e28183731132)) (q (w 0x13cc1ee859705a9 0x191428182270126 0x13ec1b9832d074a 0x1c62049c4510052) (w 0x24c1ca42278a66 0x1bf427d8373072e 0x72a044c5650112 0x13ec43386530cb6))) (q (q (w 0x11541c585330e76 0x1bf404483b90e32 0x25ac24c88588127 0x24c27d832d074a) (w 0x1bf404483b90e32 0xbd42b840898aca 0xfc400440938a06 0x18ba185c30b07fa)) (q (w 0x7140be438b8112 0xe96014838d89fe 0xe36014838d1105 0xfdc1eec8590e31) (w 0x684218441d87e2 0x21fc1a2834d0636 0x107443c8473018a 0xe3416483a5072a)))) (q (q (q (w 0xa821a2c02906e6 0xa8647488df048e 0xd161a283bb0d79 0x3cc34e818b0541) (w 0x181c31181b5036e 0x2ac047868902fa 0xbdc2d880bb0152 0xdcc0b085030766)) (q (w 0x18d41a2838f0052 0x1bf4044838b018a 0xcc448c8652811f 0x219421982dd0e32) (w 0x1c642d88867018a 0xecc44d842905ee 0x31428188651132 0xe3c0148373011e))) (q (q (w 0x1bf4044838b068a 0x21dc23a8180811f 0x6f42b7857d0abe 0x5f4145828f0ae6) (w 0x8643c587710406 0x130c218418182c2 0x1a8406281ad0636 0x60434482250d7a)) (q (w 0xac020803f006a 0x1a7430386350b62 0x20432780df0116 0x2641c7808f0182) (w 0x1bf43998029068a 0xe2c0cc80890e4a 0xf6404587c48103 0x68442585b10cae)))))) (q (q (q (q (q (w 0xd5c1af801d006a 0xbbc43f83130632 0x3141dd850310ca 0x2252047c6bd0d42) (w 0xff40ae40df89fe 0x68636886b48303 0x2241c58081011d 0x15a43de40818dfa)) (q (w 0x1c2c02981428113 0x50e223863e811f 0x6f6244857b0dd9 0x89612381fd0559) (w 0x5e40bb801d0379 0x7144c082250ce6 0x1cec29986490e32 0x1bf4047870b00a6))) (q (q (w 0x1514350408f8102 0x934156417983c2 0x5a43cc81e702f2 0x204385805302de) (w 0x37e1bb80de82d3 0x14cc38c83c30615 0x7f4029873b040a 0x14cc469871882f3)) (q (w 0x7f40bc817d0392 0x1cec35e86a1018a 0x2484266417980a6 0x9ac01584b302fb) (w 0x26c05086230006 0xae0bf86d7013a 0xc0c001837107ad 0xac081802d0096)))) (q (q (q (w 0x1554499823103a2 0x1e742b985790afa 0x1bb41968479088e 0xae10180cf0dae) (w 0x188c41280f30c69 0xac2bd8949034a 0x159c2d785330e32 0x14c39d816103fa)) (q (w 0x5e4324816d0332 0x1bf40b4868900a6 0x23c34e80810e16 0x25ac00e88f48057) (w 0x1c64167857b09f6 0x14cc37686490c5e 0x1cec23d872b0912 0x172a016c67300a6))) (q (q (w 0xbcc42580bb07e2 0x115c2a4849b05d6 0x1bb422383c3059e 0x19a4244862f0e32) (w 0x14c39d85330c92 0xb601684ff0ce6 0x12e385805307b9 0x1bf4015802d0e15)) (q (w 0xb3c4b5402b8102 0x13ec33484890dda 0xb6339862f0332 0x1c2c029802b0341) (w 0x14c368402b8102 0x56a047c0810e16 0x1e34044409b804a 0x1d4a044c2530d3a))))) (q (q (q (q (w 0x1e742b9857d11fa 0x68c07e820f0d12 0x58434f892f117e 0x94c05986350e16) (w 0xf1404d80890456 0x28638f89088113 0xf1412980890219 0x1543e980a08113)) (q (w 0x26c04480a90b62 0x1c2c37e8053078a 0x23c35a82530102 0x1cec113802b0c0e) (w 0x226040870b00a6 0x62025c0810095 0x1a4425836303da 0x5ec2f983fd07e2))) (q (q (w 0x9d400e85b1016a 0x1a7c45f81c50f32 0x224344850f049e 0x1ad402586fd078a) (w 0x660158607011e 0x1922034c21913b5 0x92440e842b0fba 0x74185810b0d3e)) (q (w 0xf14385805300d2 0x5dc0e4802c80d3 0x6410c8069004a 0x23c35a80890096) (w 0x1bf4040802b0c0e 0xbec4db896a8033 0x108c361402589ea 0x9340fe81a88057)))) (q (q (q (w 0x12e1778548805b 0x18d2034c2d10ba9 0xfe41ca4081885a 0x23e057836c8113) (w 0x13fc1bb80ad0729 0x134c26a859e8137 0x15dc26885168143 0x10a445e40ad8142)) (q (w 0xe5400f87488167 0x100404788bf0226 0x2d64c1883e811f 0x104a05dc4a31391) (w 0x22079c3210652 0x123a07ec87905d2 0x269432b85c3042a 0x111c4fe89030a06))) (q (q (w 0x8a44fb814909ea 0x52443f867a8217 0x1eb2089c4bd0906 0x7840dd415b87e2) (w 0x5e607e83b282d3 0x1eb20bdc0050179 0x1843f089bb02ba 0xd641b087ac82bb)) (q (w 0xf9420380b4837b 0x111421181bc816b 0x7340b441bd887e 0x5a612f84cf099a) (w 0xe740e8c2e31065 0x1f840c0815a83cf 0x12ea0adc3b9037a 0x6f626784c503de)))))))))) (w 0x9ac13c84b30a89 0x41f 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012062339038109700),(1,252559716987521837668862312452),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,1139534415212847257),(10,139094060081216),(11,8458012418422933938065183636357126),(12,11073994836),(16,139103321989303),(18,5132046388157954955017207665983657),(19,73752924623208216073109653),(21,9076811514592278274198),(22,8892199937773231456420),(23,3210116305033915334681),(25,128450951049373550557331463),(35,9335137995816191926448),(36,981897982156275784),(37,72846304040972139433107652),(40,11275313192),(41,2072663),(48,1139534415481471191),(49,6641530511650326749316),(52,73752444949314405024342149),(54,16107962464),(58,76472860093845647872565441),(60,16107618358),(63,113260906135695),(64,1004423127856300062),(65,7674764365754650468494),(68,73752555643291296035217556),(70,896324638145159302),(71,604182749218571704770613158036),(73,8523409190731657134287),(75,4949474987839121394242693149343949),(77,990910679572979859),(80,4612172453919945285661),(86,563009332753899549),(88,1031424932129742981),(89,4564077015905960893318921152675972),(90,42041399456082690740642067992753152008),(91,8449599696438547423365),(93,1085480223628460205),(95,4645228938148338070026940875079752),(98,15436906622),(102,139101174423721),(104,72846488530926476014780590),(107,5132016674271986428058218142269592),(111,972894630655205523),(112,8523251546600475189401),(116,119860593524849),(117,4685864846376405737503),(120,16979255381),(121,1135030266232430748),(122,38386604875545515579875348),(125,963857191877664901),(126,981902929958609095),(133,9335133483418592378932),(135,1085473625350578329),(137,8191322759756994453556),(139,9335137995816191819944),(140,8302003217603390636168),(141,72845455396146612872118417),(144,15436906696),(148,86871888846994),(151,8302021240249378193558),(152,10330505459994743455761),(154,8117553768172308562060),(158,9335137994716411977921),(161,1040457421293019302),(162,9335137994716412027049),(164,131956831846452),(166,4888632707463334726620412426682537),(167,711654512695975969),(171,1139534415213011140),(172,1071983720276615343),(173,8892344071655957889076),(174,76473450434697501148086324),(175,9261364524271848161428),(177,1387137825308483604),(179,1387164214258737193),(180,132505111355568),(181,6789194547778630516869),(188,609132393755537921765214331030),(189,6641530511650192507015),(190,596759038545234048469846769798),(192,1085491219751674061),(193,13422805033),(194,9335137998563494600873),(208,16913006718),(211,8892407130847169839230),(216,1391626030229389320),(217,1751958533056086060),(221,12483674284),(222,8892393619497860841665),(223,16108011720),(225,9298244511516996534476),(227,98967322140813),(229,76473561187226684604555432),(232,117659824807988),(234,105015844151468),(236,80273342496833),(239,4990069519117602404422251179262120),(243,98964570038324),(244,123709823844559),(248,73752924596187168736092313),(249,1966272),(251,8523251547150365376647),(255,124809201172684),(258,1085494517682479280),(259,74356280566225577106915463),(260,12885934205),(263,76171219006822037211971741),(267,100067639189659),(269,1387138925356883993),(271,1085494517682479270),(276,131956697628724),(278,1396149973036736550),(281,4685864852973475381279),(282,8523251547150365327510),(286,8523251547150365401238),(296,1955517018993661739016),(298,1139512421825306709),(300,9076811512392852299977),(302,8449568167941815607444),(307,131957435981998),(309,12953436317),(312,9335151505515361181897),(319,16980025518),(320,16979968157),(321,8892344063956423262232),(324,11437373174605322436639),(330,106115691282591),(333,131956026753228),(334,2679079),(335,539804124335276829571601866773),(337,105015575683230),(341,125357748912192),(343,1491011),(344,262473514794756239832910438404),(345,9076883578784056991945),(346,1013428127551529143),(347,123709488226505),(348,108311694327940),(349,109411205955716),(350,116008275722372),(351,124804368744580),(353,12080128052),(354,12886376500),(355,11953940561512800755716),(358,126459139489844),(362,1031444175731146949),(364,16107765832),(365,954875284611965060),(367,126459139850336),(369,139102583685172),(371,12027736546106405347334),(380,963883583378350214),(381,1139543212379906212),(382,1035945575865442438),(384,16912908340),(387,1013428677710029001),(391,132506990272679),(399,12080390196),(401,112709740839044),(403,113809252466820),(405,120406322233476),(406,15436677246),(413,8449568166842304348296),(423,8449626720235536687237),(425,9003002018649834406021),(435,139104395731121),(447,981902380739747986),(457,990910679573102740),(460,626466576952128180762808254664),(461,9335137994716411928769),(464,125358688239702),(470,1013431976647655637),(471,999917878962077846),(472,15385971716742235725844),(474,1013428127551529110),(485,45943830116722383962677288),(487,1099004218328096973),(489,1013430327178879189),(490,1085491220020109513),(491,12617964804669589348377),(494,16913268862),(499,8191210140077751648279),(501,10330361345906179227665),(502,8302025743848468717727),(509,1139531116677685405),(518,1040457422299799716),(519,131954818383900),(520,8265145769249046364316),(524,810733703290069013),(527,16913399905),(536,130857387475110),(548,15436906723),(550,139103590695085),(551,1040455223679312073),(557,129757741613220),(559,8043730788922128744582),(560,68010121102126211715899504),(567,15436906664),(579,76472860093849492270399620),(581,1071983720276877513),(582,1013428126947205273),(583,1040433780048076967),(584,8302003224201131188381),(585,972891882211819653),(586,138555311210682),(592,1139543211977146573),(595,76473007717332334281031812),(596,126457260441652),(597,1135039063399170220),(598,1135037413527748780),(604,9076879075184429613254),(605,131407076245678),(619,9335137994716076482766),(622,1134987379439861887),(627,8117540287063797563573),(629,9335137992516583399625),(635,972891882211803271),(636,16107765928),(644,954875284611965093),(645,1139543211977056432),(649,131407076188334),(653,1139543212245614811),(655,1031448572972146821),(668,1085494518957400239),(670,1085491218744680601),(671,1085473625216458911),(672,27808430166941764950343700),(673,9297992271997732044824),(674,9298244511516996272300),(675,626470505961037424157638836400),(676,8892344072204908544196),(677,75566866777478066511241399),(678,1391646373409366038),(679,3514653),(680,3547445),(681,16913006719),(682,3514649),(683,9076838540037124972679),(684,8523265057398753271955),(688,3547417),(689,8892344063958369992857),(693,1085487370991116421),(694,4685864854621132136473),(695,1783483730447679532),(698,15436070953),(699,4612068869479248314397),(701,8892362091552025682056),(702,3383607),(703,80273342496881),(705,3547447),(706,981897982156013608),(707,1026940575633997924),(709,1085481323140087983),(710,9076811516241478590662),(711,954843394345042004),(712,1071983719337238694),(713,864771401797632064),(714,1966145),(715,9076883578784258384079),(716,1134987379439861884),(718,3416405),(720,9003002018649833898131),(721,3514709),(723,3468402264857574031380),(726,3514711),(728,80273342496894),(729,1080944183911415920),(730,963850593599782998),(731,819735405523927094),(732,74357239914028594649227399),(733,74357239927539943622721671),(734,684627416702812184),(735,73752777004220180550230217),(736,1008886589873487968),(738,8892371098750474723463),(739,10330559516384881221654),(740,74357940935341591244529842),(744,8301976199304294498320),(745,69823804974946435258982534),(747,596756922851208703378961391785),(748,10330568523584068886553),(755,15302197321),(756,1031445275377049801),(757,623994622598536329341751165000),(758,72846303959899097588367494),(759,567041827846181653771925487748),(760,74357719596934550942761128),(761,1031441426146336915),(762,8892362091551219982469),(772,9003096601389707141316),(773,8523224525002509770911),(774,15302459560),(775,810733700538114069),(776,126458870956128),(777,8892362086054467592393),(778,887309742174822532),(780,7822122094977765023765),(786,8449622216635707965641),(787,596755109130460413805024501912),(789,16107995336),(791,15302197374),(795,15436677288),(796,1013430876867518665),(797,187470289600532),(798,16107880534),(799,1040455772025577638),(800,995412079304810661),(801,72846082666534654992613528),(803,10330568524683177787400),(804,2064624),(805,15302656100),(806,8892344075504718618825),(811,9076838540038265970854),(814,9076653871010919268502),(819,4685864837028946092057),(820,15436415102),(821,954878033323925636),(822,123158725460064),(827,534855084371945943980223701127),(828,4685864854622742921247),(837,1139543209829400735),(855,169335864074260),(856,8523265057949247438998),(859,119860593524861),(862,15302459518),(864,16912449633),(865,9076798003793396162710),(866,125357748830262),(867,76473450452711899523522708),(868,125358554284116),(869,16912449601),(871,1139531116745236676),(872,2064449),(874,138554573095036),(876,8892344075504718643407),(883,73753182891143742128226472),(898,981902380337037398),(905,7859209275848755560580),(909,154485075124244),(910,2029380556482165260308),(918,8892235973167320187033),(919,16913006656),(922,9335137998564702675137),(927,1540282755446382614),(928,1387155418165714969),(929,3383639),(930,38386530966984125631946777),(931,26297272829391227653955609),(933,15033172033),(934,15033409632),(936,13423149182),(938,7969952822025367494789),(939,1387137825643929625),(941,8744711522236567945300),(945,9335151512112632447172),(946,8523368657784919367830),(950,8117540287063462060180),(951,16913268832),(953,3416373),(954,154484940881940),(955,138553498525792),(958,1139534415481462938),(960,105015575634078),(961,1031448573777617060),(962,1085498366040318149),(963,1013428677374435525),(965,2287643992258964013076),(968,7969952819276588228756),(970,74357940935341590908985522),(972,12953493678),(973,76171329727819428086251716),(977,125357748813876),(978,76473634987712128990462130),(982,981897982156111924),(983,11363577185613537116185),(984,1031448573777313925),(985,2793753),(986,75566940623001157109170323),(987,1085491220020011161),(988,1396146124611698710),(989,7969952822025031950489),(990,7969862735186191630484),(991,75566940623001156706558099),(993,113260906021007),(995,12544348966810663952413),(996,9076811514592278274246),(997,972895730301067411),(998,9076694401758298259591),(1002,106115154387101),(1003,1085473625417900189),(1005,1139534415280054473),(1007,1013428677844271263),(1008,1085491219751690447),(1009,1013431976647655581),(1010,1013430327178879133),(1011,1135024764445753439),(1012,972878684850667653),(1014,1008926177124515936),(1015,10201571352),(1016,138548666687512),(1018,16912678936),(1019,15436677161),(1020,138552693219412),(1021,138553766961252),(1022,138553901178982),(1023,12214837302),(1024,138553767559292),(1027,1085498367181136048),(1029,14228103252),(1030,8523224525002509566087),(1033,8449437547608159715461),(1034,9076874545743393079471),(1035,1085498367181185200),(1036,1139543212245418148),(1039,9076897086833086128306),(1042,869295894964830367),(1043,12544348967910376710169),(1045,16107601972),(1048,16980123822),(1049,138550545735732),(1050,138550546129052),(1051,1108016365720871110),(1056,936845489248239625),(1057,139101173956636),(1058,65289669037080275546341511),(1061,119860593524862),(1062,1531345375045763092),(1063,7932969250889076744342),(1064,11437553313092724842521),(1065,8523395679932775022793),(1067,9298127387684947132540),(1069,2064481),(1071,108312969494662),(1074,1040449725718405270),(1076,13422567496),(1079,132504104681649),(1080,74356870862035935812698271),(1081,16913006689),(1082,869292043318198288),(1086,7969961829224622252167),(1088,8523368657784785150088),(1091,9076883578782177681577),(1092,524947029663407545651055624217),(1093,8412697195593711812805),(1094,1080983771162443888),(1096,7969930301278451204229),(1103,1013428677307343007),(1104,1035950524204638342),(1106,1139548160853319900),(1111,1085493418237993136),(1112,11275083816),(1113,74357129233564152391721113),(1115,131404995559591),(1116,7785431306752970793092),(1117,12617996332616766644255),(1121,9003096601389706944685),(1123,1099008066954502308),(1124,9076770979996407218326),(1125,609136019573626447386241253544),(1126,8449559153044570308740),(1128,1035925232349929606),(1129,1085497267669508272),(1131,1085491220154351817),(1132,8892344072204908527752),(1135,7932955736241568268438),(1136,8117540287063193264261),(1137,7969930299079092674713),(1139,1085491220154384529),(1143,8301967182757513912470),(1144,8301940157860812103830),(1147,8449581680390569533588),(1148,8892362091551220146345),(1157,7121235938906178003079),(1158,1139528917520589001),(1159,8892303534860459868296),(1161,990909029500002437),(1162,169328482099220),(1163,66498890031625530464845957),(1164,1085497266528592041),(1168,71939609680760917881831558),(1171,1013429776953188487),(1173,15237433991081979469849),(1177,11437373172956055117849),(1178,12618144951404268347417),(1182,10330307299411780313096),(1183,972878684850643080),(1186,869295894964773023),(1188,1085491219550249117),(1189,8892344063958235553945),(1190,10330559516384411435016),(1192,8301994201055266668677),(1195,15237433991081509568537),(1198,1085491220154228889),(1199,138553498501185),(1203,1139543212245614788),(1205,1099008066954502340),(1206,1135026966690889852),(1208,1035947774888738918),(1210,1085473625350676639),(1211,138553498411104),(1212,702645113209921557),(1214,1085493417432424617),(1215,4300375975963742391684576216121497),(1216,106115691372716),(1217,810733705034899477),(1218,1040457421158785193),(1222,10847144917140509089798),(1223,8523251547150365376681),(1225,123157382946868),(1226,1085491220154384591),(1227,76169447903185738757177374),(1230,8892407130296810021038),(1234,1139536614974136489),(1235,999895335752163482),(1236,9076883578784056729766),(1239,6308091860250353609142682482032660),(1241,604183958513321706073128992900),(1242,1013431426018943123),(1244,1085493418036633764),(1246,135805055565988),(1247,1955517018993661755412),(1248,74356280539203979342659716),(1250,227806659927582437072812818452),(1251,309510702520417535216155017236),(1252,1085497266327330992),(1253,936859236565573641),(1254,1085493418237755565),(1256,72846303851796762539057302),(1258,187470423957524),(1264,4685864854622742945823),(1266,1099005318040944677),(1268,125356406538292),(1269,1139543212916793537),(1273,1139543212245663908),(1276,76471937657541873697062952),(1280,8892371098750474911919)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1968701,get4 s1968701 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1968701 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ba10ac0f11065 0xa4c32e422586be 0x25c3d642278a0e 0x140c2cb409789f6) (w 0xa3e24d896a8517 0x44c0498423012d 0x56c34281490452 0xdcc18f867f0772)) (q (w 0x44e2818836812f 0x19fc21c815d1055 0x19fa0a4c2e3063e 0x141c459415b863e) (w 0x5260a483008453 0x19d40fe85471325 0x27a404b810b0586 0xb3434482e305de))) (q (q (w 0x52428d87ac8543 0x20c411284cf0b16 0x42c150849906ce 0xef40ae414985c6) (w 0x14ec171810b0cfe 0x20a085c1490cea 0x22e203bc1ed00ee 0x3bc11d405d80ba)) (q (w 0xcea041c5070426 0x20ca0a4c05905da 0x804043410b8216 0x576005817a810f) (w 0x2361c8808d07c5 0x269209ac3f90269 0x7040ea417b888e 0x1f0c09b41c184be)))) (q (q (q (w 0x476108811d047e 0xfb409bc42512d9 0x1414179855683ab 0x5cc0e6845883db) (w 0xa8627e844702e7 0x25b40dd837d0f29 0x141425582b30a72 0x88c12f82348587)) (q (w 0x82c28284f3012a 0x8fa166c1bb04c6 0x12540f084f3012a 0xb340dc818f02b2) (w 0xb0c19282cb08ba 0x166427e820b0a0a 0xa8422381ed0a3e 0x5640f0823e8587))) (q (q (w 0x3a166c505031e 0xce416d84ab0566 0x9bc111845d08b2 0x13f42238505047a) (w 0x2541bb81b7000e 0x141440f825f06fa 0x1e27e820b088e 0x111c0c781730375)) (q (w 0x5ca0dbc00709fa 0x1434007417389fa 0xbe4279864904e2 0x26a416680ef012a) (w 0x11b41a581730376 0x2c00381b70c7e 0x13f410584470a0a 0x147c0138812800f))))) (q (q (q (q (w 0xc9a013c4fd02ea 0x270423884b90326 0x82c2238505004e 0x14bc2e04095800e) (w 0x19b20dbc5930b62 0x154c39d42238a66 0x6dc28f822304e3 0x1c28284710326)) (q (w 0x207a16ec243088e 0x127419481bb06fe 0x5d428f845905f2 0x88a171c4fd000a) (w 0xb7417181b703da 0x14e4003820b0a0a 0x90c13884470c92 0x11c401f880c8447))) (q (q (w 0x141401389c1036e 0xfe003820b088e 0xb3413f41b78446 0x64c31f80410447) (w 0x16d216ec4470416 0x1c16e858f04aa 0x3ec11142558486 0x3ee122820b04aa)) (q (w 0xb7424c82b908ad 0x111c07d8027012a 0x3ee00384fd0416 0x14942d841b7836e) (w 0x1aca16ec5990447 0x14e43cc430b8a5a 0x6dc2238241012a 0xfa414f85a6812b)))) (q (q (q (w 0x16f400a896d0836 0xcac2d885c10182 0xc9c2c783230b6a 0x7dc11e80e1004e) (w 0x111c15282990482 0x154a00ac0070416 0x9e04a80150a2a 0x1bb40f6851f0b61)) (q (w 0x90c01386730912 0x5401f8007088e 0x182c13f4027812a 0xbe431f403f8416) (w 0x9fc0c78159096e 0xfc12a80050a3e 0x9c138803f888e 0x6ea00ac095002a))) (q (q (w 0xb5c0b984ab04de 0x5d4171845d08b2 0x11ac0ac81930576 0x82c223850508da) (w 0x3ea013c00709fa 0x12fc21d403f807e 0xf6c19282db08ae 0x994279837f07c2)) (q (w 0x91411f83cd002a 0x18fc3e6804104ce 0x111c28281ed0326 0x9c00384fd0416) (w 0x6ec01f800705ba 0xf6c21d40958542 0x12fc279800907c2 0xf3425582630962)))))) (q (q (q (q (q (w 0x117422c82d7002a 0x25405881750a3e 0x82c22385050376 0xa8401f802709fa) (w 0xaec28f82f8802b 0x12dc166863f0082 0x82c2238015031e 0x230a00ac027000e)) (q (w 0x1824006402789fa 0x994279837505aa 0x11a417c8041047e 0x9c0dd84fd0416) (w 0x141400a84470a72 0x137400c403f8962 0xae204ac19302ea 0x252058c45d0f62))) (q (q (w 0x64c05883810932 0x13f4003803f08e2 0x115c2828015088e 0x11c40c980b110be) (w 0x1c27e8447007e 0x2c201fc505002a 0x11ac0c982bb02ea 0x1c27e844708da)) (q (w 0x16ca04ac505002a 0x2c40ba80e18afe 0xb3413340b189fa 0x2c40c9863f0082) (w 0x54003820b088e 0x149c2e040b1812a 0x12fc16183130786 0x6415d84570932)))) (q (q (q (w 0x7b428f82cf081a 0xe0404a80b1007e 0x1c27e8447002a 0x141417b8556802b) (w 0x9bc25884aa807f 0x217c16b84590012 0x25627e84470572 0x16cc0d3849909b9)) (q (w 0x115c0ba857f0646 0x6ec2e4809508ba 0x11c4235818f0542 0x1c27e820b0a0a) (w 0x2562238015007e 0x63c4d485190955 0x17241bc81bb09e6 0x117422c82d70012))) (q (q (w 0x141415082bb02ea 0xfc00384fd0416 0x5404a82f5088e 0x561bc87a4800f) (w 0xfe2fc80f10bf5 0x25620f89770e29 0x2c627d82d508ad 0x57207dc1c7067d)) (q (w 0xdd41cb839107f2 0x99c0dc849482b3 0xb9c14e898c82e7 0x71e04e893c836f) (w 0x12644b5864105f5 0xec0ed819483ef 0x11ac21883510a0a 0x76e1e4889e8077))))) (q (q (q (q (w 0x16fa0f8c4fb03e1 0xde42dd420b8786 0x12e1de804a847b 0x265a121c50710e1) (w 0x7040b442458042 0xc601881b682d3 0x532012c4990049 0x3fc05a414d836a)) (q (w 0x1bac23c8728816b 0x1ca423a8722836b 0x5b44bf897c836f 0x1a4423c86968383) (w 0x996078864884ab 0xc2133c4770e51 0x28c34340318682 0x674018426f8c0a))) (q (q (w 0x16a432383d70e7e 0xc6067836f0aba 0x8bc01887730e81 0x28c10189af0462) (w 0x272c1d1419d819e 0x16a42ae836f129a 0x99e13387368533 0xb214ec5530341)) (q (w 0x9c0b78269091e 0x3c414e429f888e 0x992150c265053e 0x3c43f882c38a7a) (w 0x1a72166c2650506 0xabc3448733033a 0x14840188956833b 0x1ebc3c585730ee6)))) (q (q (q (w 0x1a6a018c0a3019e 0x85401882d78a4a 0x263a171c46301e2 0x154c173c981048e) (w 0xb8c29c81bb0422 0xb8e17f844701e2 0x1ad40dd821105cd 0x1cec0ce85350a72)) (q (w 0x3c40b0816d05c6 0x118c225826505fe 0xb8e16682a1088e 0xb9e0fe82470351) (w 0x62c39d85350d6a 0x112c17f819d01e2 0xb8c16682a108c6 0x3c416b431b84ca))) (q (q (w 0x85401782d6863f 0xb34150819901e2 0xb9c2a942158636 0xb8c18d82150316) (w 0x213210ac26501e2 0x105c4ae864304de 0xdbc0788381073a 0x29408786208543)) (q (w 0x26e2087c68704de 0x116a07dc49b01f6 0x67c11042cd8d5e 0x30412486050206) (w 0x2604108823f046e 0xb04166849d0376 0xe7c2d78561070e 0xdbc3b9859d0542))))))) (q (q (q (q (q (q (w 0x3c408786870ce2 0x27440fc89cc846f 0xe8c1cf80c10fce 0x154c29282370b52) (w 0x3c41ce814305c2 0x1c10a836506de 0x99422385050a72 0x32408e8632846f)) (q (w 0x1340e3894d0c42 0x141411a82490c0a 0x4ea08ec0f10bc6 0x1cfc20b87e704c2) (w 0x15742d4811d0182 0x4764c080f1073a 0xc5c22d801d00cd 0x16741c382c10ac6))) (q (q (w 0x804437807d023a 0x133c08788b703f2 0xd941b78553098a 0x141415981ed0a72) (w 0x19c411b8265088e 0x3c40038687042a 0x476078855280cf 0xca11ac6270c65)) (q (w 0x1094039863301a6 0xe7c1f181b30b56 0xb1c17284df0b12 0x67c00b845d0562) (w 0x88410e816102ca 0x3c436987310896 0x1dcc12d851107a2 0xe1419783e50582)))) (q (q (q (w 0x5e2ce836f070e 0x16642b685f50c09 0x5c09281270c66 0xa84135862102c6) (w 0x1dcc2ce811d021e 0x19c40bf81ed05fe 0x25b40038687042a 0x141415980f10936)) (q (w 0x14e4033849d0376 0x5e11b844704ca 0xce2fa85590655 0x152c06084530531) (w 0x109409283db0272 0x18142ec8633046a 0x260413586210066 0x144400b855d0aa6))) (q (q (w 0x126c24e896d0376 0xe041ce868700ce 0x14e4003836501e2 0x111c28282b303da) (w 0x10f200bc52504ca 0xf943db406783aa 0x1ce1c3838304de 0x9bc0ed813712b9)) (q (w 0xb04165807313aa 0x2784319826506de 0x1662039c0f10d0e 0x188444f8445136a) (w 0x2941e485f50b8a 0x9941b289d504de 0x5c34d89e10c66 0x34e29280f10d0e))))) (q (q (q (q (w 0xbac4da80fb00cd 0x17142b186210b32 0x9bc05283c90bea 0x43e319868706ca) (w 0xc44d7819b0461 0x19a018c203019e 0x3ec01886050792 0x34c087838507ca)) (q (w 0x1a1c4f0863300e6 0x149433887310d36 0xd9417f836f01e2 0x854231844b04ca) (w 0x154a018c017055e 0xf2406c810d049e 0xf6421a4067814e 0x5fc10f895d0f6e))) (q (q (w 0x166403386330466 0xdbc078839d0b8a 0x804403406784ca 0xfac29185e3095e) (w 0x24ac2d6855b0b9a 0xa44359873f09a6 0x3c429684210cf2 0x46a039c0cf04ca)) (q (w 0x804112879904ea 0x10ac175803a814f 0xa3a069c3650962 0x48c4d340d98596) (w 0xc5c01b8599032a 0x1f2086c4250862 0x4ec40380a703de 0xaec1388123052a)))) (q (q (q (w 0x10941b2810d05e6 0x34c27e80d912da 0x19c30280730c66 0x99422380270a3e) (w 0x19c400b869b0062 0x1ed203ec0f1042a 0x29e17982bb08ce 0x27c1c287b30c8d)) (q (w 0x3c41f283f50c42 0x11411a810d86de 0x83428880a7062e 0xe7403e84b30376) (w 0x3644b683650702 0x1cc31980d309fa 0x9c28f80670c0a 0x1a6c0188265088e))) (q (q (w 0x3c410a8671002e 0xc44086843a80fb 0x29e1328365008a 0x18cc087c4250881) (w 0x21c359411b81e2 0x1c402687470bc6 0x46c1fa810d0c42 0x18141328365014e)) (q (w 0xb040788633084a 0x18cc069896d00fa 0x1a6c033860500e6 0x5c10a80f10ce2) (w 0x364223851f004e 0x1494132803109fa 0x17141f58606802f 0x1ad440385ed10ea)))))) (q (q (q (q (q (w 0x16bc2c185610512 0x105c31a88bb01aa 0x34c339869d02fe 0x212c175821f0076) (w 0x9941b284bd034e 0xc600b8215088e 0x132423681d30be1 0x188c10185768077)) (q (w 0x101439d869d0d12 0xb2c06c84fd01f6 0xd941b780f10062 0xc600b821504ca) (w 0x1a2420c863b0709 0x5841f28405009b 0x212c16589b901f6 0xc400385050566))) (q (q (w 0x111c132836506de 0x15da018c017042a 0x9ac35a40678142 0x14e4078873b0a6a) (w 0x1f600b8265088e 0x21d401981c70c0d 0x15840cf88d303f2 0x1ad42d2804d092e)) (q (w 0x14d43e383ef00ce 0x7b4344807d0c46 0x111c25e836f000e 0xc439d82150ce6) (w 0xce078801704ca 0x1ad42f288751081 0x54c0a880710c8e 0x1504013851f0ac2)))) (q (q (q (w 0x209c067819d0b4a 0xbfc1b7860712f2 0x111c231844b097a 0x1cec31183ef0d3a) (w 0xf643db402781e2 0xc941b2802712ba 0x5c01982650062 0xfd43db8264804f)) (q (w 0x1c61fa810e809b 0x3c436882750d69 0x9c0268607033a 0x118c00b80310066) (w 0x1a2200bc44b05fe 0x66413a8027805e 0x188c4bc89c68063 0x3fc36886b50062))) (q (q (w 0x354078873b06de 0xc613282830d3a 0x1ad410d853f0d11 0x15042d281530aa2) (w 0x25e406783ef104e 0x14f403886070c46 0x1cec132836506de 0x1a74018863501e2)) (q (w 0x3c43f840318cd2 0x13623d87288067 0xcc16185250ce2 0xc2019c01701e2) (w 0xb203ec017063e 0x1a1c2a9867102de 0x8cc4f0807302fe 0x9941b780f10a4a))))) (q (q (q (q (w 0x8bc29085a6805b 0x260c10183e5135e 0x1c429f81e7046a 0xd941c0839d0aa6) (w 0x33c07f844b04ca 0x19c401686330e62 0x3c400b872908f6 0xc4019807d0a4a)) (q (w 0x1102018c2af002e 0x1854478403387ea 0x19c4471854300e3 0x181423d83c90bea) (w 0x1ce11583650e52 0xb4c3f7824b00e1 0x99400b803100e6 0x252c3f7407181e2))) (q (q (w 0x5c018807300e2 0x19a2038c0f104ca 0x1cc038807d8a4a 0x3c413280170062) (w 0x1ce292872a80e3 0x18d41f780c91389 0x1f544ba862312f2 0x149433486d10d6a)) (q (w 0x5c132836f01e2 0x21e03880ff0062 0x1f54122856d0c41 0x28607884bd0d66) (w 0x11ec33880a78da2 0x3c4043873b0e52 0x1c4018801704ca 0x14f405386048063)))) (q (q (q (w 0x11ec33882650e76 0x1c607880170e52 0x1104112842b12d9 0xb4319855303fa) (w 0xf94160894b0c0a 0xd941b78385070e 0x11ec338803104ca 0x1c434d80170e52)) (q (w 0x9d42a9402d81e2 0x99429e80f104de 0x21e078847b0ce2 0xf5c10184650461) (w 0x9d43028687019e 0x160c3a185530a7a 0x21c01685a50b36 0x11ec338826506de))) (q (q (w 0x1c434d80170e52 0xd34220402d81e2 0x894403896d082a 0xd941c0855303fa) (w 0x11ec338803104ca 0xb407880170e52 0x9a016c0f10e76 0x1ad42c581bb04d2)) (q (w 0x181c29a869d1096 0xd942678225093a 0x1c6016803104ca 0x99401681fd0411) (w 0x149400b866900e2 0x66403e4071805a 0x1c6016801700e2 0x68203ec0170e55)))))))) (q (q (q (q (q (q (q (w 0x994078880703fa 0x29e07886d0810f 0x1a24311849700cd 0x7f413487d5099e) (w 0xdbc0dd80a70d6a 0x19e016826506ca 0x7ac25a82251095 0x19cc47c8067010e)) (q (w 0x11ec038803104ca 0xc6016852500fa 0x994292853d0cd1 0x5e018802d002e) (w 0x3c40db85250189 0x1204338402d802e 0x1e140e140318e46 0x1c629e862e80cf))) (q (q (w 0x1c4292853d0061 0x5c13280f10fea 0x133c0e684ac80e3 0x9a4344407d83fa) (w 0x21e078873b015a 0x6ec043820f0c45 0x125c259807d0946 0x3c40fe84cf100e)) (q (w 0xb400b826506ca 0x5c078862f0342 0x14fc017868680fb 0x188404f80f50c66) (w 0x1c8c240836f041e 0x1a6c016855303fa 0xc4038852d0142 0x1f42928265002e)))) (q (q (q (w 0x11e4024401781e2 0x120c39b402d92e2 0x5bc4d940318dd6 0x1c622384fd130a) (w 0x1a742eb82470411 0x1f6078839d0e76 0xe742eb82470aa5 0x3c403e82d701e2)) (q (w 0xbc302407d84ca 0x14942a981fd1216 0x6340cc826501e2 0xf2a043c01700fa) (w 0x3c40d081fd1216 0x1f4043819904ca 0x1c4180818d002e 0x1400b80f10702))) (q (q (w 0x1bac244867080e3 0x5c038852500fb 0x5c038875101e2 0x200429286bc80e3) (w 0x5c0788071010f 0x5c078808680e3 0xa7c013869c810f 0x1bb424486730ba6)) (q (w 0xe7436885250d6a 0x1c400b826501e2 0x6ea013c087088e 0xd641b0814d0382) (w 0x7f4156816904be 0x181c244867304a6 0x1b4429286b50dda 0x3c41c0839d004e))))) (q (q (q (q (w 0x9e043801704ca 0x20940b483610381 0xbc3028253055a 0x7f434389e10c66) (w 0x174c34d8553053e 0x1bac39d807d0912 0x1c40438447004e 0x9940788381073a)) (q (w 0x14940da4027802e 0x5c013802f865a 0x7f4306401781e2 0x39c2e040278c56) (w 0x111c32b407181ba 0x2ac2d0407d8a06 0x5bc335803a810f 0x111c281846b02ea))) (q (q (w 0xee27e896b118e 0x1fa408880390165 0x27e071848d077e 0x237a050c5290e4d) (w 0xfdc01640a781ee 0x131c1a384d70812 0x7f409084991232 0x1c22016c1bf0c6e)) (q (w 0xf141df86fb002e 0x32621283ac8167 0x34e21f83330885 0xf8a06ac1530c41) (w 0x189206cc11f07ea 0x1c5a06ec37507e2 0x17c0b540e38d82 0x38e00b80e281eb)))) (q (q (q (w 0x6ba07dc8730e2d 0xf40f2410d82e2 0x232a01ec1910862 0x17c448410f902a) (w 0x233400e87828237 0x13ec463411d89da 0x43602f810c823f 0x22ba085c10b0d11)) (q (w 0x744344412786c2 0x25c0128832829b 0x19540fe8127029a 0x19ec25487a30912) (w 0x42c344815b058a 0x29448a40979056 0x42e3cc8096814b 0x1c140a6c3f30a35))) (q (q (w 0x21bc24c8127030a 0x280436e415384da 0x1c0423a847f0e06 0x9b4437883102a6) (w 0x45c1cd87f682a7 0x8640a983a10cc6 0x56e13b809682a7 0x1a9c37f870902a6)) (q (w 0x1c2c296852b0a4a 0x16e400641538c7a 0xee41e94163847a 0x1c2407186fa82cb) (w 0x133c4ce84c682d7 0x36621280d882df 0x1843ed82b71119 0x1c540298707077a)))))) (q (q (q (q (q (w 0x1ba439c86490a56 0x616200843e82eb 0xc4a0c6c3fd0ed9 0xdc18a419185da) (w 0x3d425640438086 0x7f4469810d0236 0x3d61b28021048e 0x1332086c2ef0925)) (q (w 0x46e1b282b50976 0x109c31c858d0829 0x12ec28983210652 0xa5c15481cd0996) (w 0x141c1b280211302 0xab40f781de832b 0x4343eb8507032a 0x6561de80f506ca))) (q (q (w 0xd941de810d0235 0x111420280088237 0xef441a87e50fc2 0x904010811b06ca) (w 0xea4249411b832a 0x21bc4688443044e 0x43407a80050236 0x186207ac365077a)) (q (w 0x2ea086c0970c1e 0x5c40540bb83f2 0x46e0b5801782a6 0x66e07a81958042) (w 0x66c0cec3fd07a9 0xe4c00d88d88337 0xb441e1800907e2 0x69e17585488343)))) (q (q (q (w 0x6ce1b288a10885 0xb440d081a7000a 0xd941e184930786 0x110c1ec84448343) (w 0x66c0d08194834f 0x25b207ac17501ea 0x686010819b8d6e 0x19a0e0c3c30a91)) (q (w 0xd341a481c1059e 0xf0c1b280210886 0xd940d381950342 0x19e0ba81950786) (w 0x3bc3e5802b01f9 0x3207ec507077a 0xef407b823d076a 0x3f416e41a18a0e))) (q (q (w 0x3d403381a10042 0x6861de830680cf 0x237c02183370889 0x21f427880f706ca) (w 0x128c0684043877a 0xa4c4c0829710de 0xc841b2804301a3 0x34619080d08087)) (q (w 0x112427981a10a01 0x23440dc8225092a 0x237c1928021032e 0xd941bd80d1109e) (w 0x10c191821301de 0x8e4123850708c6 0xc8c10980ef01a2 0x141c1b284630086))))) (q (q (q (q (w 0x8403987288087 0xae401b88de80e7 0x12c44087cb09e2 0x260403982ef0eca) (w 0xde1de83650176 0xdc07b80ef0645 0xf0c0c640378086 0x1ce10080848087)) (q (w 0x19c01b819d0329 0x1bb201bc17501ea 0x84033c6eb0a4a 0x7144c04037806e) (w 0xdc43486de810b 0x12641b384ce8177 0xdc295877681a3 0x3d401b83dc81eb))) (q (q (w 0x3de04b827701eb 0x20c20c6c05302a5 0x14c37f4195852e 0x6764588664832f) (w 0x6862fe852b0c0d 0x63c21882ef0319 0x63e418846f0966 0x2ea0dcc0530e01)) (q (w 0x26fa0c7c175031e 0x1842086c219021a 0x5840d0810d029e 0xb4c004881907ee) (w 0x90c05380ef057e 0x8fc12480c1031a 0x138c2778369021e 0x1b9c18784cf098e)))) (q (q (q (w 0x45c112858b0396 0xdc0c784f50932 0x65407b82190176 0x20c40f7827d04f6) (w 0x222053c0cd02ea 0x3422f408986ea 0xfdc204829a8177 0x3be1ae829a819b)) (q (w 0x3de04e81b10ead 0x1ba086c4db02bd 0x1be192813504f2 0x1832087c2e90ced) (w 0x25a08bc6370516 0x12842c240b98172 0x19c433780610fc2 0x53e33985250a52))) (q (q (w 0x57e136886f0a15 0x14341f988a50bcd 0x19bc0af81170b0a 0x197c29685290cb2) (w 0x198c339814f077a 0x674028867100a6 0x45e139809680a3 0x25a05ec2190179)) (q (w 0x864142414f849a 0x5d610c825682bf 0x85a0bbc21902ed 0x1eec04b418f8432) (w 0x67613f8096832b 0x23320d0c755012d 0x86444441b18432 0x71610c84a68383))))))) (q (q (q (q (q (q (w 0x35a0e5c51f012d 0x86403140d78432 0x26e04d809680c7 0x25a0e6c4e7012d) (w 0x86405a40df81be 0x74610c826e816b 0x5720acc21902b1 0x1c04b415d8432)) (q (w 0xee01d8096800f 0x17ba04bc2190239 0x13c0e3411d8432 0x3be1aa80ee83a7) (w 0x1fea047c3c5011d 0x109c211858709d6 0x7562f487250c9a 0xda0edc90d0e5d))) (q (q (w 0xda0efc2ff0a52 0x8439d82ff0a62 0x245c3e480ee806f 0x77c01b41e5877a) (w 0x243436881da806f 0x1b2a0efc03701fa 0x14d401b81db121a 0x10fa01bc03703b6)) (q (w 0x9641de80090846 0xde01b83730a0e 0x16c429284870b31 0xef41b9887d006e) (w 0x3a4230403783be 0x1cac32680a081d3 0x1ff2050c44f0846 0x3a20edc72b121a)))) (q (q (q (w 0x76c050c6390142 0xc5401a80e081d3 0x219417781e50116 0x82c26c80e90096) (w 0x2841ae82c90086 0x192201ac373077a 0x1ffc34d4043921a 0x3a648987128143)) (q (w 0xd4021847503a9 0xebc046800e806b 0xd4c03180bd076a 0xdcc1de84d909c2) (w 0xac0bc4043806a 0xae1de816301f2 0xef41da812f0019 0x18e414d406385e2))) (q (q (w 0xeac326812907c6 0xd4c1c882b900c6 0xef401584d909c2 0x23601a803706e6) (w 0x3c21180430d85 0x2c04d808b076a 0x10fa005c035077a 0xef4005808d0852)) (q (w 0x232408481188017 0xef40b180e90572 0x2a4489803506e6 0xae407380628087) (w 0x2a402184d90722 0xd41b983bd1226 0x18c1d581848087 0xef4021800b006a))))) (q (q (q (q (w 0x18c4a480e080c7 0x2c05583bd11c2 0xd9424840638086 0x18c0b1802b01c2) (w 0x10c00588e10156 0xd401b8373077a 0xe4c16882b88017 0x2c1ca84d902c6)) (q (w 0xae1de803506e6 0x108c361809107c5 0x136c12c802b001e 0xd4005839509b2) (w 0x1922005c373077a 0x109c46b800b07fe 0xfc41fe819b077a 0x38a005c00b07fe))) (q (q (w 0x3044a6402b81e2 0xde3ba8100806b 0x1f7a021c7730761 0x18e04f848d0686) (w 0x1822045c1fd024d 0x15ac18e408d8596 0x26e057825c8123 0x17cc02e83c70639)) (q (w 0xccc209409f859e 0xcd41a180ba8157 0xb3c27d84570632 0x1741ba84ed078e) (w 0xa6a02ec09f0be6 0x3741fe8927108a 0x38402b81f1059e 0xf1c02e80690be6)))) (q (q (q (w 0xf64055409f89f6 0x43c1d78315019a 0x15c1e380e705e2 0x54c02980948157) (w 0x17cc070809f0156 0x7c427d83c700d2 0x256167805d0136 0xc7418980570575)) (q (w 0x216c3a685ea813f 0x112c02b800d07ee 0x7c4199838105fe 0x1a404f835706ca) (w 0x17404a85f309f6 0x71202bc2cf078e 0xafc18c841300ca 0xd9402b82bb0656))) (q (q (w 0x1a404a809f0666 0x1740ca809b03e2 0xb3c27d85f3078e 0x7fc24c80b080af) (w 0x14ac00c405d8826 0x25642d876e80d3 0xd941ab805d07ee 0x26e16783130666)) (q (w 0x3cc17e80690819 0x26c1c0839d00a6 0x1b3c02e4069886e 0x27e30982cf121a) (w 0x54c21b85330d82 0xffc0cb406980d2 0x1332055c0690ede 0x5dc00781a30696)))))) (q (q (q (q (q (w 0x23dc00e81c9017a 0x138c27289bd08ae 0xd9402b82cf09f6 0x2c62bd83fd01ba) (w 0xacc00e800f0575 0x2c40d98447081a 0x2ac2bd80dd07fa 0x25c47b409b8136)) (q (w 0x6e167805f0036 0x27c38b800b0e99 0x1a6034809b0016 0x164046857b0825) (w 0x23dc363811d09da 0x1a4002815d02b2 0x1602b82cf09f6 0x13b41bb834f0179))) (q (q (w 0x13ec00283910726 0x32002c057059e 0xaf40468059121e 0x21c27683750362) (w 0xb3c27d8391016e 0xd5c0a44057800a 0xddc05d81b1057a 0xd5c0c84069859e)) (q (w 0x4cc47b4087801a 0x15c20583f900d2 0x6c0484069800a 0x1402b83f900d2) (w 0x72c1934005859e 0x22427680bb010e 0x13ec05c879111ee 0x6e167800501be)))) (q (q (q (w 0xc4c0e6836500b9 0xaec1918327057a 0x6c167800501be 0x21c1af84f68037) (w 0x72c27681a080af 0xb3c02b801a80bb 0x252002c00500ba 0xb3c00286cf01ba)) (q (w 0x141e18094800b 0x6e00283bb031a 0x15e1bb83750175 0x1761dd81970129) (w 0x172020c041040d 0x1629580050786 0x25202ec4991231 0xefc11440698932))) (q (q (w 0xadc3ed884a810f 0x54a044c3bd00c2 0x1f6c03a408d81e2 0x1d60c683bd056e) (w 0x632048c3ff03d1 0x142048c0910772 0x440c6409784a6 0x180414586028137)) (q (w 0x11fc23c84830bfe 0x1d404d85f7007e 0x1dc418403f8122 0x4ec076812a80ef) (w 0x9b4418807b11de 0x1ee213832904fa 0x145437c875b0e69 0x26e048847f0906))))) (q (q (q (q (w 0xd1c1a18113037d 0x27e21389950882 0x6fc16089e50f5d 0x5442ae80b50ee6) (w 0x187c2f0804f038e 0x13d401f809b00ea 0x2ac1ad80768157 0x9f4241809f027a)) (q (w 0x26c046832100ea 0x14a409e863080ef 0x17203bc0770c6a 0x12c440b405d86b2) (w 0x27e090862b004e 0xa0203bc07500ee 0x504238840f030e 0x1d1428182f5088e))) (q (q (w 0x27c02e8739037e 0x122423f848313f2 0x26c046803f00ea 0xa5403d405d80ee) (w 0x4f40df84f902f6 0x17442204077813e 0x7043a28407028e 0x109c37680770c52)) (q (w 0xfc02e86db011a 0xfe03a822b0122 0x6ac1b5807f00e5 0x14a402886e903f6) (w 0x5844a68045033e 0x16043c585db0aaa 0x1d144288291028e 0x1bb431480c70146)))) (q (q (q (w 0xb6202ec075007e 0x1ac2b7407380ea 0x153c116812d051a 0x15cc2bc80030afa) (w 0x4c06580c30002 0xbdc15d871d122a 0x54423a8503110e 0x176c3708121039e)) (q (w 0x45445281bb0c2e 0x4941fd88e704f6 0xfcc3be850d0246 0x6640fe850b0092) (w 0x1bb4039868b02ea 0x28c36e805d0852 0xfc11582af01e2 0x607f80750dca))) (q (q (w 0xe31580270a15 0xee403080bf0092 0x4e02986dd06e6 0x1b7400880010bed) (w 0x1d400986db01e2 0xe9c2204001807e 0x129422b84b90f0e 0x111c27a8403079e)) (q (w 0x63c00a40138a06 0x4c14d40158efa 0x13d42238503002a 0x1d4115862b037e) (w 0x15540e94013807e 0x187447385790bbe 0x161c1f9827d122a 0x1440fe850b08fe))))))))) (q (q (q (q (q (q (q (w 0x108c01f80010912 0xfc03a80250b0e 0x7f428580a308fe 0x4009848900a2) (w 0x4840a68970802b 0x4c0fe850b002a 0x14423c803f00ea 0x9200ac0010912)) (q (w 0x18042ff86030116 0x1bd42858024804f 0x4c00a81fd0d92 0x11e403a8011004e) (w 0x1224028848308fe 0x1c1a009c18d0002 0x5602981b9028a 0x18406b80031115))) (q (q (w 0x5400881570772 0x11fc24180510026 0x401f80750912 0x28c01b400182b6) (w 0x460d780508007 0x1b7a009c52b0b61 0x1638c86f1000a 0x23a00ac05500a1)) (q (w 0x4ec3164025815e 0x15f41ec83df10a2 0x17f4184857312ce 0x1cb448c80a50fda) (w 0x1b7c24c8005044a 0x1a4c23c861105be 0x9b4437815b0e32 0x78c0ee827d0c36)))) (q (q (q (w 0x12cc38784b503c2 0x11e405340059062 0x1c54259870f000a 0xf9c38e40059062) (w 0x177428e815107be 0x1fb41b4850d085a 0x126427a82251232 0x11e430882df0dbe)) (q (w 0x65c25984b50e1e 0x18b40eb81e103c6 0x24542b9857d10a2 0x1c6413e861b013a) (w 0x9e2fe869302b6 0xde217842d0fd9 0xa8a01fc36b0999 0x164a024c3c50192))) (q (q (w 0x13d43b1405583b2 0x8400085b680bb 0x166400985c100aa 0x1561b280ee8027) (w 0xc1a01bc429006d 0x13d40fb406b8786 0xf6259803c80e7 0x14203ac1f500a1)) (q (w 0x91c028407783fa 0x1fe0a7805080f7 0x142045c1eb00a1 0x16c028406580ca) (w 0x16602c805080b7 0x142046c18700a1 0x5b4028408f8316 0x26e0b880508123))))) (q (q (q (q (w 0x14202fc05f00a1 0x62402840a3834a 0x2ae0d48050814b 0x142057c1ad00a1) (w 0x6640bb40518356 0x4e11180128163 0xc6205ac077015d 0x4da05bc3c100ca)) (q (w 0x8042f140b98856 0xd642588131099a 0xfc4200896d0c42 0x100406a86b307fa) (w 0x8c08640bb8882 0x26406c806f026a 0x13c09881030c42 0x15c4b685e307e2))) (q (q (w 0x2ec1ac836106d6 0x1ca431986b30e2e 0xac38b80b90ff2 0x6d2011c6330e12) (w 0x50a015c8010286 0x1b54242808f05e6 0x13e39b803104ce 0x15e359836512bd)) (q (w 0x15c18b8455099d 0x15e02880af00f6 0x16402b807704e1 0x13c0a1872908f6) (w 0x1be03d829c80af 0x2bc04cc0770615 0x16439d806f011e 0x13c39181b70902)))) (q (q (q (w 0x2940c9804c80b3 0x15c178816a809b 0x13402780590036 0x1d4048805080af) (w 0x1044c0830a80b3 0x26a402c81bb0422 0x141422380390e76 0x20040da802b0912)) (q (w 0x13c02680570dd6 0x844037823a8083 0x111c4d480590376 0x264028404d8a0a) (w 0x1cec02688570136 0x130403780aa809b 0x215c00e801f08b6 0x1ac404880aa809f))) (q (q (w 0x4a02bc07b00ee 0x7600e80a30106 0x13402780570539 0x111c236834b05f2) (w 0x6d401584890a0a 0xae37580311002 0x20c07e807b01f5 0x17c00e80131372)) (q (w 0x2d200ec01b02d6 0x7414e803180f6 0x5ac03e872908f6 0x1efa00ec02b0036) (w 0x1e6c009832502e6 0x13ec20682cf0136 0x111c03e846d02d6 0x99c24285050286)))))) (q (q (q (q (q (w 0x76015801d0e6e 0xac17f80f50539 0x10400e872308fa 0x1d404581ba803b) (w 0x10603b84ce8057 0x1ef2026c3610936 0x16c4a8404f8152 0x444072801280af)) (q (w 0x36c0274059927e 0x16400a8012809f 0x20c40b3808c802b 0x14b435489eb0b22) (w 0x12cc418809480b3 0x25202dc06905be 0x1aa4240870d01a2 0x16c266405f8e96))) (q (q (w 0x1aa402f8077099e 0x2dc013405b8e96 0x1264263816f000a 0x29c0cb807705be) (w 0x172002c4bd05fe 0x234418405d888e 0x1417789eb0862 0x1d2c3548095032e)) (q (w 0x1c3402e8094800b 0x1423d84810e1e 0x65c4f5848a800b 0x1204387870d012a) (w 0x1763a586a908f6 0xa44386854d00b1 0xf6431688a502b6 0x1d9442980c1006e)))) (q (q (q (w 0x65c1bc850d0e32 0x1a4c1ab835f0fda 0x12f417f8095014e 0x9c03883ae806f) (w 0x2294263816f07b2 0xdc16f82d30932 0x2540cb80a70a1a 0xd7c3f682ff097a)) (q (w 0x14186830906ae 0x1aa402e807700b6 0x11c04a40058e96 0x11fc03b870f0e1a) (w 0x1436f848908f2 0x16036874b0d52 0x12cc04685910d79 0x9e03b80471062))) (q (q (w 0x31424c830f02dd 0x1dc1968065015e 0x11a013c027012e 0x1cac392803786ce) (w 0x9c023c47b0902 0x14ec35a8095031a 0x210a013c0050a56 0x1204325405982aa)) (q (w 0x1224376801b00b7 0x176002852b0dfa 0xc3c04684990189 0x1a7438d810680bf) (w 0x2ac028807b008a 0x188c04e883100be 0x56c03b805904fa 0x1ad404a801900ba))))) (q (q (q (q (w 0x14ac01386070a76 0x2344d44059800a 0x1af401b832c80bb 0x25424f80771392) (w 0x14295853b0d6a 0x25429d86b5008e 0x15d2023c0050a56 0x1ad402d80370a56)) (q (w 0x254002852b0a76 0x31c09f863480b7 0x29c2e3869d0182 0x55402184790aba) (w 0x25e420883e507be 0x7840ad851d0c46 0x12ec286827d03c6 0x131c26783471096))) (q (q (w 0xe04303849909ea 0x14dc062872b00ee 0x11c02c8027012a 0x14ac29d86b500b6) (w 0x2041db4043800a 0x17e1bc80c1018e 0x18d2001c2030005 0x5540a5862307f6)) (q (w 0x1a74425805f0006 0x1bb4053820505de 0xdc325815b08fe 0x16c03b80430a06) (w 0x9c3038059008e 0x14ac35a8095031a 0x1ce400285370a76 0xe002852b0a6e)))) (q (q (q (w 0x24006800f0025 0x2620183f3000b 0x115c4f9850b0a11 0x229413184e90056) (w 0xcb2006c4f50932 0x14b4001800d00e6 0x54c00180890b2a 0x60a007c52d00a6)) (q (w 0xc044800f0a5a 0x3e296805302a6 0x1af2009c4270db1 0x14b400780890a5a) (w 0x3e02981530006 0x7cc000802100f1 0x11e435640278006 0x952015c00f0d46))) (q (q (w 0xc01580010042 0x113401480b08057 0x3422382fb12d6 0x1aaa006c49909ea) (w 0x9c006802988fe 0x3c00186a30056 0x1264003803a801b 0x340ce84b30052)) (q (w 0xac013800f0d46 0x1b12003c05302a6 0x1c0008021006e 0x1e01580270006) (w 0x24039809f0555 0xc007802b000e 0xef42224007804e 0x1c1b2805302a6))))))) (q (q (q (q (q (q (w 0x22006c0270006 0xc003800d056e 0xe62003c05302a6 0x7cc00982d50302) (w 0x55c00583ff06e6 0x54c00383b900c2 0xb2004c00300a6 0x54c00480070016)) (q (w 0x1b12006c00300a6 0x84006809305aa 0x55c03080090002 0x1c1b983b90016) (w 0x6001805302a6 0x43244007853a 0x2e04b82ac8013 0xba006c3c50885))) (q (q (w 0x5c059400f8002 0x4e0008003077e 0x5e000811b0005 0x8600087f90df9) (w 0x57a013c00100cd 0x97c00282a30fc6 0x4c3f080d300c6 0x5c0008003012e)) (q (w 0x1fd2014c0070012 0x604002402b8002 0xd641f88004805b 0xf140068181087e) (w 0xbe00080a0801b 0x13c12480570029 0x5940164015878a 0xa2016c3b90fc2)))) (q (q (q (w 0x142118379010e 0x1dc005816906c2 0x5c00480070006 0x5c014c7e10912) (w 0xac00180090166 0x57a01bc001004e 0x1427d8049004a 0x97c0b483591002)) (q (w 0x1dc04b80150016 0x1c00080b30302 0x12012c0030012 0x9201dc0c90856) (w 0xac01380370912 0x5c0098028804b 0xc01580270012 0x2ac3c0800a8027))) (q (q (w 0xec03b8097002a 0x12241e2800d0302 0x149400983810032 0x1c001802b004a) (w 0xd2005c0270012 0xf7c1c48139060a 0x18cc2f188e707ca 0x15542d1885103a6)) (q (w 0x1d042b985790afa 0x1c001826b0c42 0x74439d80270012 0x3600580ff0002) (w 0x178c310836b0065 0x4e3a281470282 0xb6c00f82a70021 0xa54048849d08b6))))) (q (q (q (q (w 0x108c00680130c66 0x111c145800500ba 0x2c0018801009a 0x140c01080010e76) (w 0x2403b800f002e 0x214055400d800e 0x1a6c03d808f055a 0x1dc0078001001a)) (q (w 0x9c24480070012 0x12cc0468430801b 0x3ac31082e104d6 0x439d800b0cce) (w 0x460038009001e 0x12cc046803d02f9 0x15540114013888e 0x27448a871d0af2))) (q (q (w 0x44009826b0c42 0x3c23182a5086e 0x33c03b873b004e 0x2004026800b02a6) (w 0x24000800d005a 0x178a008c0070006 0x148c0a384af007e 0x24d418184d1020a)) (q (w 0x155406780eb0842 0x160c2e785810b5a 0x127408f40139266 0x4c31982950122) (w 0x54c4008011050e 0x2c0138003005a 0x3c00680010e76 0x36003800900ee)))) (q (q (q (w 0x3434d808f0039 0x9c2448001001e 0x74c1b585e4801b 0x15e424b85550082) (w 0x9ac3118741015a 0x149400580270006 0x1740038009001a 0x8428186bd088e)) (q (w 0x3c0068525002e 0x1ee2008c02f0012 0x1142be805102fe 0x80c10d80f70ae6) (w 0x10c401c80508027 0x12cc04684cd1242 0x1c0048077001e 0x111c009862304d6))) (q (q (w 0x640a980cf0d7a 0xc0088381005a 0x3c00685250016 0xbc003800900ee) (w 0x18d40a082508023 0x188c0b08945013a 0xc43eb80ab008a 0x1dc008807b011e)) (q (w 0x2c0078009000e 0x9c244800d0a4a 0x17422385448017 0x1dc08b810b0966) (w 0x10c401c80ae801b 0x138c259808d1242 0xab4006810b02d2 0x24000807f00ee)))))) (q (q (w 0x1224003800b001e 0xfc402a4009804e 0x2e1e18443087e 0x69c222833d0009) (w 0x6f2006c3bd056e 0x111400283370096 0xef415b800d034e 0x43248365002e)) (q (w 0x1e00380090006 0x69c002834d0385 0xf0c035800b0036 0xc3248365000e) (w 0x90002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h59 h60 h64 h80 h81 h94 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u52 := (R (R u60 (R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59) 60) u188 188)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u116 := (R u52 Z2647 52)
  have good : Claims4 f s1968701 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1228,Z2368,Z3933⟩,⟨(R Z400 u80 80),(R u94 Z1546 94),(R u60 (R u52 Z2662 52) 60),Z4042⟩,⟨(R (R Z588 u28 28) u44 44),Z1822,(R Z2998 u124 124),Z4125⟩,⟨Z959,Z2117,Z3578,Z959⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2401,Z3959⟩,⟨Z473,(R Z1603 u127 127),Z2794,Z4066⟩,⟨Z656,(R u101 Z1889 101),(R u64 Z3221 64),Z4144⟩,⟨Z1018,(R (R Z2193 u44 44) u59 59),Z3712,Z1018⟩⟩,⟨⟨(R u65 Z129 65),Z1421,(R (R Z2485 u80 80) u128 128),Z3993⟩,⟨Z512,Z1712,Z2889,Z4084⟩,⟨Z778,(R u37 Z1969 37),Z3318,Z778⟩,⟨(R u94 (R u85 Z1104 85) 94),Z2258,Z3866,(R u94 (R u85 Z1104 85) 94)⟩⟩,⟨⟨Z184,(R u94 (R u85 Z1481 85) 94),(R Z2593 u116 116),Z4023⟩,⟨Z544,Z1765,(R u121 Z2935 121),Z4106⟩,⟨Z883,Z2051,Z3439,Z883⟩,⟨(R u85 Z1170 85),(R u101 Z2313 101),Z3914,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z1251 57),Z2372,Z3940⟩,⟨Z429,Z1559,(R u60 (R u52 Z2667 52) 60),(R Z4049 u127 127)⟩,⟨Z593,Z1845,Z3105,Z4131⟩,⟨Z970,(R (R Z2143 u44 44) u58 58),Z3632,Z970⟩⟩,⟨⟨(R u65 Z71 65),Z1338,Z2415,Z3969⟩,⟨Z489,(R u94 Z1634 94),Z2802,Z4070⟩,⟨(R Z665 u69 69),(R u101 Z1895 101),(R u64 (R u60 Z3269 60) 64),Z4152⟩,⟨(R Z1037 u116 116),Z2214,Z3718,(R Z1037 u116 116)⟩⟩,⟨⟨Z155,Z1426,(R Z2537 u81 81),Z4001⟩,⟨Z519,Z1749,(R Z2908 u116 116),Z4088⟩,⟨Z783,(R u101 Z1995 101),Z3327,Z783⟩,⟨(R u85 Z1109 85),Z2267,Z3876,(R u85 Z1109 85)⟩⟩,⟨⟨Z190,(R u94 Z1527 94),Z2639,Z4027⟩,⟨Z548,Z1796,(R u121 Z2939 121),Z4110⟩,⟨Z920,Z2056,Z3501,Z920⟩,⟨Z1214,Z2341,Z3920,Z1214⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u121 Z1274 121),Z2377,Z3946⟩,⟨(R u65 Z443 65),Z1572,(R u101 (R u85 Z2742 85) 101),Z4053⟩,⟨(R Z616 u80 80),Z1859,(R u121 Z3150 121),Z4135⟩,⟨Z981,Z2164,Z3656,Z981⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1365 u28 28) u59 59),(R Z2431 u127 127),Z3977⟩,⟨Z499,(R u37 (R u1 Z1666 1) 37),Z2838,Z4075⟩,⟨(R Z697 u30 30),(R u101 Z1932 101),(R u64 (R u60 Z3275 60) 64),Z4158⟩,⟨(R u21 Z1053 21),Z2219,Z3756,(R u21 Z1053 21)⟩⟩,⟨⟨Z164,Z1434,Z2577,Z4013⟩,⟨Z528,Z1753,(R u57 Z2924 57),Z4096⟩,⟨Z788,Z2009,Z3339,Z788⟩,⟨(R u21 Z1140 21),Z2276,Z3888,(R u21 Z1140 21)⟩⟩,⟨⟨(R Z298 u69 69),(R u94 Z1536 94),(R Z2644 u116 116),Z4032⟩,⟨Z555,Z1800,(R u121 Z2944 121),Z4115⟩,⟨Z925,(R u57 Z2080 57),Z3524,Z925⟩,⟨Z1218,Z2356,Z3925,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1288,Z2387,Z3950⟩,⟨Z459,Z1585,Z2790,Z4061⟩,⟨Z622,(R Z1868 u116 116),(R u94 Z3193 94),(R Z4140 u127 127)⟩,⟨Z989,Z2168,Z3670,Z989⟩⟩,⟨⟨(R u65 Z118 65),Z1390,Z2472,Z3983⟩,⟨Z504,(R u101 (R u65 Z1692 65) 101),(R Z2856 u127 127),Z4080⟩,⟨(R Z773 u80 80),(R u101 Z1937 101),(R u64 (R u60 Z3282 60) 64),(R Z4164 u127 127)⟩,⟨(R u85 Z1066 85),Z2250,Z3833,(R u85 Z1066 85)⟩⟩,⟨⟨Z177,(R Z1446 u124 124),(R Z2589 u116 116),Z4019⟩,⟨Z539,Z1758,(R u121 Z2930 121),(R Z4102 u127 127)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2045,Z3408,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1166 85),(R u101 Z2304 101),Z3904,(R u85 Z1166 85)⟩⟩,⟨⟨Z336,(R u94 Z1540 94),(R u60 (R u52 Z2655 52) 60),Z4037⟩,⟨Z559,Z1813,(R u121 Z2979 121),Z4120⟩,⟨(R Z931 u81 81),(R u121 Z2102 121),Z3569,(R Z931 u81 81)⟩,⟨Z1223,Z2362,Z3929,Z1223⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1239 57),Z2369,Z3936⟩,⟨(R Z403 u80 80),(R u94 Z1547 94),(R u60 (R u52 Z2664 52) 60),Z4043⟩,⟨(R (R Z589 u28 28) u44 44),(R u52 Z1828 52),(R u121 Z3039 121),Z4126⟩,⟨Z967,(R (R Z2138 u44 44) u58 58),Z3579,Z967⟩⟩,⟨⟨(R u65 Z68 65),(R u94 Z1325 94),Z2409,(R Z3960 u127 127)⟩,⟨Z475,(R Z1605 u127 127),Z2795,Z4067⟩,⟨Z657,(R u101 Z1890 101),(R Z3237 u59 59),Z4146⟩,⟨Z1027,(R (R Z2194 u44 44) u59 59),Z3713,Z1027⟩⟩,⟨⟨(R u65 Z130 65),Z1422,(R (R Z2486 u80 80) u128 128),Z3995⟩,⟨Z515,Z1726,Z2895,Z4085⟩,⟨Z779,(R u101 Z1985 101),Z3321,Z779⟩,⟨(R u85 Z1106 85),Z2260,Z3868,(R u85 Z1106 85)⟩⟩,⟨⟨Z186,(R u94 (R u85 Z1482 85) 94),Z2594,Z4024⟩,⟨Z545,Z1782,(R u121 Z2936 121),Z4107⟩,⟨Z894,Z2052,Z3449,Z894⟩,⟨(R u85 Z1171 85),Z2325,Z3916,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1265 121),Z2373,Z3941⟩,⟨(R u65 Z434 65),Z1565,(R u37 (R u21 Z2719 21) 37),Z4050⟩,⟨(R Z613 u80 80),Z1849,Z3129,(R Z4132 u127 127)⟩,⟨Z971,Z2154,Z3635,Z971⟩⟩,⟨⟨Z88,Z1341,Z2417,Z3971⟩,⟨Z492,(R u94 Z1643 94),Z2803,Z4071⟩,⟨(R Z669 u69 69),(R u101 Z1898 101),(R u64 (R u60 Z3270 60) 64),(R Z4153 u127 127)⟩,⟨(R Z1038 u116 116),Z2215,Z3721,(R Z1038 u116 116)⟩⟩,⟨⟨Z156,Z1428,Z2541,Z4003⟩,⟨Z520,Z1750,(R Z2909 u128 128),Z4090⟩,⟨Z784,(R u101 Z1996 101),Z3328,Z784⟩,⟨(R u94 (R u85 Z1110 85) 94),(R Z2272 u124 124),Z3881,(R u94 (R u85 Z1110 85) 94)⟩⟩,⟨⟨Z261,(R u94 Z1529 94),(R Z2641 u116 116),Z4028⟩,⟨Z550,Z1797,(R u121 Z2940 121),Z4112⟩,⟨Z921,Z2057,Z3505,Z921⟩,⟨Z1215,Z2342,Z3922,Z1215⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1277 121),Z2379,Z3947⟩,⟨(R u65 Z446 65),Z1580,(R u101 (R u85 Z2745 85) 101),Z4056⟩,⟨(R Z617 u80 80),(R Z1865 u116 116),(R Z3155 u127 127),Z4136⟩,⟨Z982,Z2165,Z3663,Z982⟩⟩,⟨⟨Z113,(R (R Z1366 u28 28) u59 59),(R Z2433 u127 127),Z3979⟩,⟨Z500,(R u37 (R u1 Z1672 1) 37),Z2839,Z4077⟩,⟨(R u94 Z716 94),(R u101 Z1933 101),(R u64 (R u60 Z3276 60) 64),(R Z4160 u127 127)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2220,Z3763,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z172,Z1437,Z2584,(R Z4015 u127 127)⟩,⟨Z530,Z1754,(R u57 Z2925 57),Z4099⟩,⟨Z789,Z2011,Z3341,Z789⟩,⟨(R u85 Z1156 85),(R u37 Z2278 37),Z3896,(R u85 Z1156 85)⟩⟩,⟨⟨Z319,(R u94 Z1537 94),(R Z2645 u116 116),(R Z4033 u127 127)⟩,⟨Z556,Z1801,(R u121 Z2945 121),Z4116⟩,⟨Z927,(R u121 Z2093 121),Z3563,Z927⟩,⟨Z1219,Z2358,Z3926,Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2388,Z3952⟩,⟨Z462,Z1587,Z2791,Z4063⟩,⟨(R Z642 u5 5),(R Z1869 u116 116),(R u94 Z3204 94),Z4141⟩,⟨(R u52 Z993 52),Z2169,Z3707,(R u52 Z993 52)⟩⟩,⟨⟨(R u65 Z126 65),Z1391,(R Z2482 u128 128),Z3985⟩,⟨Z505,(R u101 (R u65 Z1698 65) 101),(R Z2858 u127 127),Z4081⟩,⟨(R Z774 u80 80),(R u101 Z1938 101),(R u64 (R u60 Z3283 60) 64),(R Z4167 u127 127)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2251,Z3835,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z181,Z1447,(R Z2590 u116 116),Z4020⟩,⟨Z541,Z1760,(R u121 Z2931 121),Z4103⟩,⟨(R u21 (R u1 Z842 1) 21),Z2046,Z3432,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1167 85),(R u101 Z2307 101),Z3906,(R u85 Z1167 85)⟩⟩,⟨⟨Z346,(R u94 Z1541 94),(R u60 (R u52 Z2656 52) 60),Z4038⟩,⟨Z560,Z1814,(R u121 Z2980 121),Z4122⟩,⟨(R Z932 u81 81),(R u121 Z2106 121),Z3570,(R Z932 u81 81)⟩,⟨Z1225,Z2365,Z3930,Z1225⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z1242 57),Z2370,Z3938⟩,⟨(R Z404 u80 80),(R u94 Z1551 94),(R u60 (R u52 Z2665 52) 60),Z4046⟩,⟨(R (R Z590 u28 28) u44 44),(R u52 Z1834 52),(R u121 Z3040 121),Z4128⟩,⟨Z968,(R (R Z2140 u44 44) u58 58),Z3613,Z968⟩⟩,⟨⟨(R u65 Z69 65),Z1328,Z2412,Z3961⟩,⟨Z478,Z1606,Z2796,Z4068⟩,⟨Z660,(R u101 Z1891 101),(R u64 (R u60 Z3265 60) 64),(R Z4147 u127 127)⟩,⟨Z1029,(R (R Z2195 u44 44) u59 59),Z3715,Z1029⟩⟩,⟨⟨Z141,Z1423,(R (R Z2487 u80 80) u128 128),Z3997⟩,⟨Z516,Z1732,(R (R Z2906 u116 116) u128 128),Z4086⟩,⟨Z781,(R u101 Z1986 101),Z3322,Z781⟩,⟨(R u94 (R u85 Z1107 85) 94),Z2262,Z3870,(R u94 (R u85 Z1107 85) 94)⟩⟩,⟨⟨Z187,(R u85 Z1488 85),(R u52 Z2604 52),Z4025⟩,⟨Z546,Z1783,(R u121 Z2937 121),Z4108⟩,⟨Z897,Z2054,Z3456,Z897⟩,⟨Z1180,Z2329,(R Z3917 u127 127),Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z1268 121),Z2374,Z3943⟩,⟨(R u65 Z437 65),Z1566,(R u37 (R u21 Z2720 21) 37),Z4051⟩,⟨(R Z614 u80 80),Z1855,(R u121 Z3137 121),Z4133⟩,⟨Z972,Z2156,Z3637,Z972⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1363 u28 28) u59 59),Z2421,Z3972⟩,⟨Z495,(R (R Z1657 u80 80) u128 128),Z2804,Z4072⟩,⟨(R Z692 u30 30),(R u101 (R Z1904 u69 69) 101),(R u64 (R u60 Z3271 60) 64),Z4154⟩,⟨(R Z1040 u116 116),Z2217,Z3722,(R Z1040 u116 116)⟩⟩,⟨⟨Z158,Z1431,(R u52 Z2545 52),Z4006⟩,⟨Z521,Z1751,(R (R Z2910 u116 116) u128 128),Z4092⟩,⟨Z785,(R u101 Z1998 101),Z3331,Z785⟩,⟨(R u94 (R u85 Z1111 85) 94),(R Z2273 u124 124),Z3885,(R u94 (R u85 Z1111 85) 94)⟩⟩,⟨⟨Z262,(R u94 Z1530 94),(R Z2642 u116 116),Z4029⟩,⟨Z551,Z1798,(R u121 Z2942 121),(R Z4113 u127 127)⟩,⟨Z922,Z2060,Z3517,Z922⟩,⟨Z1216,Z2347,Z3923,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1280 121),Z2380,Z3948⟩,⟨(R u65 Z447 65),Z1582,(R u101 (R u85 Z2746 85) 101),Z4057⟩,⟨Z618,Z1866,Z3158,Z4137⟩,⟨(R Z983 u81 81),Z2166,Z3665,(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z116 65),Z1388,(R Z2434 u127 127),(R Z3980 u127 127)⟩,⟨Z501,(R u37 (R u1 Z1677 1) 37),Z2842,(R Z4078 u127 127)⟩,⟨(R Z719 u80 80),(R u101 Z1934 101),(R u64 (R u60 Z3277 60) 64),(R Z4161 u127 127)⟩,⟨(R u85 Z1060 85),Z2221,Z3823,(R u85 Z1060 85)⟩⟩,⟨⟨Z175,(R Z1442 u124 124),Z2586,Z4017⟩,⟨Z531,Z1755,(R u57 Z2928 57),Z4100⟩,⟨Z790,Z2042,Z3345,Z790⟩,⟨(R u85 Z1157 85),(R u37 Z2284 37),Z3897,(R u85 Z1157 85)⟩⟩,⟨⟨Z332,(R u94 Z1538 94),(R u60 (R u52 Z2649 52) 60),Z4035⟩,⟨Z557,Z1808,(R u121 Z2977 121),Z4117⟩,⟨Z929,(R u121 Z2096 121),Z3564,Z929⟩,⟨Z1221,Z2359,Z3927,Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2389,Z3953⟩,⟨Z471,Z1591,Z2792,(R Z4064 u127 127)⟩,⟨Z647,(R Z1870 u116 116),(R Z3205 u128 128),Z4142⟩,⟨(R u52 Z999 52),Z2170,Z3708,(R u52 Z999 52)⟩⟩,⟨⟨(R u65 Z127 65),Z1392,(R Z2483 u80 80),Z3987⟩,⟨Z506,(R u101 (R u65 Z1703 65) 101),Z2859,Z4082⟩,⟨(R Z775 u80 80),(R u101 Z1939 101),(R u64 Z3288 64),(R Z775 u80 80)⟩,⟨Z1076,Z2254,Z3854,Z1076⟩⟩,⟨⟨Z182,(R u21 Z1461 21),(R Z2591 u116 116),Z4021⟩,⟨Z542,Z1761,(R u121 Z2932 121),Z4104⟩,⟨(R u21 (R u1 Z847 1) 21),Z2048,Z3433,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1168 85),(R u101 Z2310 101),Z3909,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z349 u69 69),(R u94 Z1542 94),(R u60 (R u52 Z2658 52) 60),Z4040⟩,⟨Z564,Z1817,(R u121 Z2981 121),(R Z4123 u127 127)⟩,⟨(R Z934 u81 81),(R u121 Z2109 121),Z3572,(R Z934 u81 81)⟩,⟨Z1226,Z2366,Z3931,Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z1245 57),Z2371,(R Z3939 u127 127)⟩,⟨(R Z405 u80 80),Z1553,(R u52 Z2666 52),Z4048⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1840 u44 44),(R u121 Z3041 121),Z4129⟩,⟨Z969,(R (R Z2141 u44 44) u58 58),Z3620,Z969⟩⟩,⟨⟨(R u65 Z70 65),(R u94 Z1331 94),Z2413,Z3966⟩,⟨Z488,(R u94 Z1633 94),Z2797,Z4069⟩,⟨Z663,(R u101 Z1894 101),(R u64 Z3267 64),Z4150⟩,⟨Z1036,Z2201,Z3716,Z1036⟩⟩,⟨⟨Z149,Z1425,(R u121 Z2516 121),Z3999⟩,⟨Z518,Z1735,(R (R Z2907 u116 116) u128 128),Z4087⟩,⟨Z782,(R u101 Z1987 101),Z3325,Z782⟩,⟨(R u85 Z1108 85),Z2264,Z3875,(R u85 Z1108 85)⟩⟩,⟨⟨Z188,(R u85 Z1490 85),Z2637,Z4026⟩,⟨Z547,Z1788,(R u121 Z2938 121),Z4109⟩,⟨Z898,Z2055,Z3458,Z898⟩,⟨Z1213,Z2336,Z3918,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1271 121),Z2375,Z3944⟩,⟨(R u65 Z440 65),Z1570,(R u101 (R u85 Z2736 85) 101),Z4052⟩,⟨Z615,Z1857,(R u121 Z3138 121),Z4134⟩,⟨Z980,Z2158,Z3649,Z980⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1364 u28 28) u59 59),Z2426,Z3974⟩,⟨Z498,Z1659,Z2806,Z4074⟩,⟨(R Z694 u30 30),(R u37 Z1910 37),(R u64 Z3274 64),Z4155⟩,⟨(R Z1041 u116 116),Z2218,Z3724,(R Z1041 u116 116)⟩⟩,⟨⟨Z159,Z1432,(R u52 Z2557 52),Z4009⟩,⟨Z522,Z1752,(R (R Z2911 u116 116) u128 128),Z4095⟩,⟨Z786,(R u101 Z2000 101),Z3337,Z786⟩,⟨Z1129,(R Z2274 u124 124),Z3886,Z1129⟩⟩,⟨⟨(R Z296 u69 69),(R u94 Z1533 94),(R Z2643 u116 116),Z4030⟩,⟨Z554,Z1799,(R u121 Z2943 121),Z4114⟩,⟨Z924,(R u57 Z2067 57),Z3521,Z924⟩,⟨Z1217,Z2348,Z3924,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1282 u81 81),Z2382,Z3949⟩,⟨(R u65 Z449 65),Z1584,Z2753,Z4058⟩,⟨Z621,(R Z1867 u116 116),(R (R Z3183 u30 30) u58 58),Z4139⟩,⟨(R Z985 u81 81),Z2167,Z3668,(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z117 65),Z1389,Z2435,Z3981⟩,⟨Z503,(R u37 (R u1 Z1678 1) 37),Z2851,Z4079⟩,⟨(R Z771 u80 80),(R u101 Z1936 101),(R u64 (R u60 Z3281 60) 64),Z4163⟩,⟨(R u85 Z1062 85),Z2222,Z3830,(R u85 Z1062 85)⟩⟩,⟨⟨Z176,(R Z1444 u124 124),(R Z2588 u116 116),Z4018⟩,⟨Z532,Z1757,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4101 u127 127)⟩,⟨Z792,Z2043,Z3359,Z792⟩,⟨(R u85 Z1159 85),(R u37 Z2287 37),Z3903,(R u85 Z1159 85)⟩⟩,⟨⟨Z334,(R u94 Z1539 94),(R u60 (R u52 Z2652 52) 60),Z4036⟩,⟨Z558,Z1811,(R u121 Z2978 121),Z4119⟩,⟨(R Z930 u81 81),(R u121 Z2100 121),Z3566,(R Z930 u81 81)⟩,⟨Z1222,Z2361,Z3928,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1312 u28 28) u58 58),Z2392,Z3957⟩,⟨Z472,Z1596,Z2793,Z4065⟩,⟨Z648,(R u37 (R Z1888 u5 5) 37),(R u64 Z3214 64),Z4143⟩,⟨(R u52 Z1005 52),(R (R Z2191 u44 44) u59 59),Z3710,(R u52 Z1005 52)⟩⟩,⟨⟨(R u65 Z128 65),Z1393,(R (R Z2484 u80 80) u128 128),Z3990⟩,⟨Z510,(R u101 (R u65 Z1704 65) 101),Z2888,Z4083⟩,⟨Z776,Z1957,Z3317,Z776⟩,⟨(R u85 Z1103 85),Z2256,Z3861,(R u85 Z1103 85)⟩⟩,⟨⟨Z183,(R u94 (R u85 Z1475 85) 94),Z2592,Z4022⟩,⟨Z543,Z1763,(R u121 Z2933 121),Z4105⟩,⟨(R u21 (R u1 Z849 1) 21),Z2049,Z3437,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1169 85),(R u101 Z2311 101),Z3910,(R u85 Z1169 85)⟩⟩,⟨⟨(R Z352 u69 69),(R u94 Z1544 94),(R u60 (R u52 Z2661 52) 60),Z4041⟩,⟨Z565,Z1818,(R u121 Z2982 121),Z4124⟩,⟨Z936,Z2112,Z3574,Z936⟩,⟨Z1227,Z2367,Z3932,Z1227⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
