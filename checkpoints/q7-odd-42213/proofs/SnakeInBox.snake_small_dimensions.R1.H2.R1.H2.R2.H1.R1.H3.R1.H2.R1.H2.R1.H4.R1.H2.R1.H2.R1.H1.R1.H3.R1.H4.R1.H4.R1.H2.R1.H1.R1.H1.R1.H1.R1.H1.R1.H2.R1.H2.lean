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
private def s1970206 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98966247473176) (lf 57349) (lf 57349)) (lf 87046201075363972919820304) (lf 1026932878649892996) (lf 495453140528414758)) (node (node (lf 92919001325701) (lf 117660629778496) (lf 92919001325701) (lf 92919001325701)) (lf 8560118005452542083208) (lf 5436465223) (lf 132507192058063)) (node (lf 46730922074117) (lf 132504104607917) (lf 9003002018649834291348) (lf 1024113)) (node (lf 13745371906056) (lf 16980123835) (lf 123709890928845) (lf 3350935))) (node (node (node (lf 9463472261) (lf 105563585773596) (lf 9463472261) (lf 9463472261)) (lf 99517145063557) (lf 127007083520135) (lf 7047274569)) (node (node (lf 918828892453732493) (lf 125358553464916) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879686309) (lf 16040714383) (lf 1007667)) (node (lf 99516339626117) (lf 29140480991253) (lf 9076798001593970114710) (lf 3350935)) (node (lf 10404369013426501148690) (lf 35738356244535) (lf 52232641437727) (lf 3178833))) (node (node (node (lf 4765048839) (lf 98967321215016) (lf 4765048839) (lf 4765048839)) (lf 56627600613383) (lf 8560262142083443769540) (lf 128108608430249)) (node (node (lf 2951695233922430500872) (lf 138553901154406) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 7449468967) (lf 132506252353737) (lf 2056371)) (node (lf 47830433718279) (lf 7010591510958326464662) (lf 6376104027) (lf 3277083)) (node (lf 990878240020267148) (lf 105015642808479) (lf 1013431976714764496) (lf 3342691))) (node (node (node (lf 22541666164741) (lf 117659824472116) (lf 22541666164741) (lf 22541666164741)) (lf 1035923583082487942) (lf 6241787981) (lf 139104396091621)) (node (lf 12013723795) (lf 62125695688745) (lf 14698569875) (lf 8389615707)) (node (lf 118208171548823) (lf 864792845495992488) (lf 68725718605909) (lf 3326247)) (node (lf 53328528793629) (lf 55531042086981) (lf 486445941139456036) (lf 83572547584016)))) (node (node (node (node (lf 1106053) (lf 116558433779736) (lf 1106053) (lf 1106053)) (lf 55528357437477) (lf 56630151028807) (lf 131407143297191)) (node (node (lf 110511187435657) (lf 131954281152576) (lf 110511187435657) (lf 110511187435657)) (lf 483373) (lf 7449731143) (lf 131407076245678)) (node (lf 46732801122309) (lf 1466419) (lf 51682885648406) (lf 925761)) (node (lf 828746454143238280) (lf 12953493661) (lf 123709890863261) (lf 3342661))) (node (node (node (lf 11074117765) (lf 123155772080156) (lf 11074117765) (lf 11074117765)) (lf 125906229502117) (lf 963883583378350214) (lf 7047258185)) (node (node (lf 96216999387271) (lf 125358687682646) (lf 96216999387271) (lf 96216999387271)) (lf 11611185293) (lf 53331750363153) (lf 67076786634802)) (node (lf 6641530511650192507012) (lf 3557064724) (lf 123709622509769) (lf 3178765)) (node (lf 120409073868947) (lf 35738356146207) (lf 123710025162959) (lf 3244381))) (node (node (node (lf 13355786375) (lf 116559507521576) (lf 13355786375) (lf 13355786375)) (lf 10847144907794660253702) (lf 8560262142083443769480) (lf 132506789159081)) (node (node (lf 936845489248256136) (lf 2064508) (lf 936845489248256136) (lf 936845489248256136)) (lf 11879702695) (lf 8855378520966094717072) (lf 9224480056518695862450)) (node (lf 47832446984211) (lf 9076653869361651826838) (lf 8255168603) (lf 3244321)) (node (lf 52231030448159) (lf 4362592305) (lf 123709958062288) (lf 3342701))) (node (node (node (lf 40134926016521) (lf 131953475846196) (lf 40134926016521) (lf 40134926016521)) (lf 26940786647049) (lf 5167947789) (lf 139104396091565)) (node (lf 7748434236364146507923) (lf 35737416572945) (lf 50583239802948) (lf 16980599003)) (node (lf 100615985488019) (lf 8254906427) (lf 53332555767837) (lf 3260715)) (node (lf 35736342749201) (lf 11953940561512800755716) (lf 128108474179749) (lf 100065222246416)))) (node (node (node (node (lf 1089541) (lf 126454038577176) (lf 1089541) (lf 1089541)) (lf 55528894341157) (lf 56630687948871) (lf 9076843046387410583718)) (node (node (lf 7379454317793297612932) (lf 123158724870216) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1532077) (lf 14027448519) (lf 132507057856721)) (node (lf 117108525670547) (lf 3959873587) (lf 135804250415255) (lf 3187075)) (node (lf 972878684850667656) (lf 16980123805) (lf 139103053717661) (lf 3260743))) (node (node (node (lf 13221798021) (lf 138548935098396) (lf 13221798021) (lf 13221798021)) (lf 1026915284316102788) (lf 44535120453701) (lf 7584161833)) (node (node (lf 96217938911367) (lf 131956428636256) (lf 96217938911367) (lf 96217938911367)) (lf 15906218125) (lf 132506252353743) (lf 2007251)) (node (lf 1237015) (lf 1499191) (lf 123709622493337) (lf 3326223)) (node (lf 1286173) (lf 11732417495893935505438) (lf 1843297) (lf 3244383))) (node (node (node (lf 11208417415) (lf 126455112319016) (lf 11208417415) (lf 11208417415)) (lf 127005338443943) (lf 745551) (lf 1941613)) (node (lf 3422724115) (lf 16040452263) (lf 5704933395) (lf 16443547861)) (node (lf 47832446984199) (lf 101717107974297) (lf 16846135515) (lf 3260709)) (node (lf 3468267126628559306766) (lf 12953526449) (lf 194620404039779) (lf 3342703))) (node (node (node (lf 79791760605864921497911300) (lf 109963377180726) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 468400752277356552) (lf 15906513101) (lf 1080994217999302828)) (node (lf 46730922074131) (lf 106114751783081) (lf 121510599237829) (lf 2072701)) (node (lf 118208171532423) (lf 1564859) (lf 68725718491165) (lf 3211569)) (node (lf 53328528777241) (lf 112713432342661) (lf 8707908163813707907236) (lf 123154966773776)))) (node (node (node (node (lf 4630618117) (lf 86871887822876) (lf 4630618117) (lf 4630618117)) (lf 10773348927599370608644) (lf 127007486189767) (lf 7047274597)) (node (node (lf 9887797121270329483268) (lf 138551887888456) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7315267629) (lf 14966972615) (lf 1085498367919390896)) (node (lf 117108525703317) (lf 12148170899) (lf 8191327264458147414166) (lf 3260675)) (node (lf 50029859676187) (lf 864793395117523100) (lf 53332690034775) (lf 3244363))) (node (node (node (lf 2617319431) (lf 109961766567966) (lf 2617319431) (lf 2617319431)) (lf 30239724216359) (lf 468414498119122952) (lf 128108608659657)) (node (node (lf 927837190414786694) (lf 131956697071716) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288719375) (lf 132505178579145) (lf 2023635)) (node (lf 17044108140551) (lf 34088551858214) (lf 1008925627905638552) (lf 3227927)) (node (lf 144131132739452940) (lf 106115691372719) (lf 6510338081) (lf 3162467))) (node (node (node (lf 1122313) (lf 100067638165556) (lf 1122313) (lf 1122313)) (lf 127005875364007) (lf 1794255) (lf 68726792429613)) (node (lf 10134659219) (lf 8781505959783715618958) (lf 14698586323) (lf 16577781975)) (node (lf 100615582834835) (lf 106115288703145) (lf 16846119067) (lf 3211559)) (node (lf 999903581552427150) (lf 55530505183301) (lf 59930162520133) (lf 3219847))) (node (node (node (lf 110511187370119) (lf 138550679928886) (lf 110511187370119) (lf 110511187370119)) (lf 128104447385737) (lf 15906611405) (lf 62129856897071)) (node (lf 15944596496389) (lf 132503030849681) (lf 8117540287063797563540) (lf 68727664902236)) (node (lf 7895918115861830975622) (lf 12550824091) (lf 139103322218715) (lf 3162431)) (node (lf 53328528744465) (lf 125908377247941) (lf 1892455) (lf 1179664))))) (node (node (node (node (node (lf 155653) (lf 100065759117336) (lf 155653) (lf 155653)) (lf 87046201075363972919787536) (lf 1026937276964839556) (lf 468430992672604198)) (node (node (lf 110511187370117) (lf 123158187999296) (lf 110511187370117) (lf 110511187370117)) (lf 8560118009301034123400) (lf 6376005711) (lf 132507192058031)) (node (lf 46732801155093) (lf 132504104607913) (lf 1761367) (lf 1024097)) (node (lf 17593863946248) (lf 16980074677) (lf 139103322218709) (lf 3178821))) (node (node (node (lf 10000343173) (lf 109961632350236) (lf 10000343173) (lf 10000343173)) (lf 125906229469349) (lf 127008023109831) (lf 7047274537)) (node (node (lf 918828892453707908) (lf 131955623329876) (lf 918828892453707908) (lf 918828892453707908)) (lf 1450157) (lf 8781650092566125265038) (lf 811091)) (node (lf 117108525670533) (lf 3557179428) (lf 123709622509781) (lf 3178761)) (node (lf 87421711769747) (lf 35738356244511) (lf 12913153249393756454942) (lf 3211601))) (node (node (node (lf 9597689991) (lf 100066832859176) (lf 9597689991) (lf 9597689991)) (lf 56628540203047) (lf 7969930299079227113608) (lf 132506789388489)) (node (node (lf 2951695242168969052172) (lf 1884262) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 4228243471) (lf 123709085524113) (lf 1859795)) (node (lf 47832447000599) (lf 9076653869361651925158) (lf 8255152219) (lf 3326235)) (node (lf 1302559) (lf 864796144299262110) (lf 1013431976714764496) (lf 3178861))) (node (node (node (lf 40133852209157) (lf 123157382692916) (lf 40133852209157) (lf 40133852209157)) (lf 1384489) (lf 7315529805) (lf 132507057823949)) (node (lf 14161207443) (lf 35737416605737) (lf 981902380739747986) (lf 8389615675)) (node (lf 100615582834823) (lf 833265998702641304) (lf 51133398294557) (lf 3162411)) (node (lf 18144022437905) (lf 46734412128261) (lf 468429893160960036) (lf 85771570872336)))) (node (node (node (node (lf 1204357) (lf 117657945423896) (lf 1204357) (lf 1204357)) (lf 29139809902597) (lf 56630687899719) (lf 9076870068535266394310)) (node (node (lf 110512261177481) (lf 138551351017536) (lf 110512261177481) (lf 110512261177481)) (lf 483375) (lf 5302181903) (lf 1974385)) (node (lf 83417800140907063963435012) (lf 3691421747) (lf 47834259308566) (lf 794689)) (node (lf 972861642219094152) (lf 16980123829) (lf 139103322218653) (lf 3162439))) (node (node (node (lf 13221601413) (lf 125354795368476) (lf 13221601413) (lf 13221601413)) (lf 125906229436549) (lf 1035941177416278150) (lf 7047258153)) (node (node (lf 96217938927759) (lf 131955757547606) (lf 96217938927759) (lf 96217938927759)) (lf 15906218149) (lf 101553901350691461298487312) (lf 2023669)) (node (lf 7822230220957885309074) (lf 12416622757) (lf 123709622509721) (lf 3244301)) (node (lf 837756402579759250) (lf 34638576148511) (lf 123710025162911) (lf 3277149))) (node (node (node (lf 10134610055) (lf 117659019165736) (lf 10134610055) (lf 10134610055)) (lf 10847144912193109417990) (lf 8560262142083443753096) (lf 1080992019110461608)) (node (lf 936845489248239752) (lf 12819243183) (lf 1728595) (lf 16980549861)) (node (lf 30238650327047) (lf 9076653868811560468630) (lf 8255135771) (lf 3178789)) (node (lf 34636696870935) (lf 4362477601) (lf 123709823844560) (lf 3211631))) (node (node (node (lf 40134926082057) (lf 138550545711156) (lf 40134926082057) (lf 40134926082057)) (lf 468400752277372964) (lf 7315628109) (lf 132507057627309)) (node (lf 1220629) (lf 62126769446953) (lf 50583239802900) (lf 16980598971)) (node (lf 118208171532435) (lf 3959840795) (lf 68725718556749) (lf 3309867)) (node (lf 53328528793617) (lf 11953940565911115702276) (lf 130307497435301) (lf 105562780467216)))) (node (node (node (node (lf 1409359877) (lf 131951596797976) (lf 1409359877) (lf 1409359877)) (lf 55528894275589) (lf 56630687883271) (lf 9076870068535266164902)) (node (node (lf 7379454317793767399558) (lf 125357748158536) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1532079) (lf 14966989007) (lf 1085498367919587536)) (node (lf 117110136283283) (lf 3691405331) (lf 122609976533143) (lf 3195139)) (node (lf 972878684850651272) (lf 16980025517) (lf 9298167940976811278492) (lf 3342663))) (node (node (node (lf 7231862348606289805445) (lf 1277980) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1026919682362613892) (lf 40136939708425) (lf 62129453998121)) (node (node (lf 113811198828687) (lf 138553498501216) (lf 113811198828687) (lf 113811198828687)) (lf 1433647) (lf 123709085573265) (lf 2007219)) (node (lf 17044108140563) (lf 34638307680279) (lf 119311307448473) (lf 3178773)) (node (lf 51129237069845) (lf 11732412989545260630046) (lf 6510338141) (lf 3277151))) (node (node (node (lf 13355901063) (lf 131952670539816) (lf 13355901063) (lf 13355901063)) (lf 100616656707719) (lf 181425459019852) (lf 68727060930661)) (node (lf 1812127763) (lf 12819226767) (lf 6107619411) (lf 16443547829)) (node (lf 84022336846697872777953286) (lf 106115288719529) (lf 14832853147) (lf 3309861)) (node (lf 122606218076311) (lf 106115624272048) (lf 15504023779) (lf 3252619))) (node (node (node (lf 84122371432583) (lf 116560447045686) (lf 84122371432583) (lf 84122371432583)) (lf 92919941079177) (lf 14832738501) (lf 1135039063399170220)) (node (lf 29139004465171) (lf 132503030849705) (lf 121510599237781) (lf 8389615725)) (node (lf 118209782210711) (lf 1532059) (lf 105181121531399715726917660) (lf 3244337)) (node (lf 35736342732817) (lf 125908377215173) (lf 9003056068993060733092) (lf 125353990062096)))) (node (node (node (node (lf 2483200005) (lf 92369446043676) (lf 2483200005) (lf 2483200005)) (lf 99517413531813) (lf 113812943986823) (lf 57731273498697)) (node (node (lf 9887797121271134789636) (lf 1638472) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3020201997) (lf 16040714439) (lf 1085498367650955440)) (node (lf 99516071190661) (lf 12550856883) (lf 9076798002144061571222) (lf 3293443)) (node (lf 10404368998033204142098) (lf 1135012671697289372) (lf 53332690001999) (lf 3260747))) (node (node (node (lf 4764803079) (lf 125354929586206) (lf 4764803079) (lf 4764803079)) (lf 56628003282983) (lf 468418346611163144) (lf 128108608659625)) (node (node (lf 927837191354318991) (lf 138553766936676) (lf 927837191354318991) (lf 927837191354318991)) (lf 7449485359) (lf 132506252353741) (lf 2023603)) (node (lf 30238650343447) (lf 34088551858198) (lf 977398781112287384) (lf 3277079)) (node (lf 414348759850500108) (lf 106115691372703) (lf 6510321697) (lf 3195235))) (node (node (node (lf 22541666164743) (lf 105565196386356) (lf 22541666164743) (lf 22541666164743)) (lf 127005338427527) (lf 14631420108) (lf 13429734148748914294828)) (node (lf 10403094675) (lf 1450033) (lf 14295916691) (lf 16577781943)) (node (lf 118207768879251) (lf 106115288703129) (lf 9224371956933029675162) (lf 3227943)) (node (lf 8191210140077751713934) (lf 55531042054213) (lf 55531981545509) (lf 3309947))) (node (node (node (lf 110512261111943) (lf 1490998) (lf 110512261111943) (lf 110512261111943)) (lf 128104984289417) (lf 15906480269) (lf 1648379043718676558)) (node (lf 29139004497941) (lf 106114751766697) (lf 9003002018649834406036) (lf 16980599021)) (node (lf 7896026205551422750854) (lf 16845856923) (lf 123709890977949) (lf 3211583)) (node (lf 53330676293657) (lf 125907840311429) (lf 61029808365639) (lf 85772107743256))))) (node (node (node (node (node (lf 155655) (lf 105563317338136) (lf 155655) (lf 155655)) (lf 1351717) (lf 1630279) (lf 495453140528185382)) (node (node (lf 110512261111941) (lf 125357211287616) (lf 110512261111941) (lf 110512261111941)) (lf 8560118009301034107016) (lf 7449747535) (lf 132507191861423)) (node (lf 46731190509573) (lf 132503030800529) (lf 52232641372183) (lf 1024065)) (node (lf 17593863929864) (lf 16980074653) (lf 123709890928797) (lf 3227973))) (node (node (node (lf 11074084997) (lf 116558702215196) (lf 11074084997) (lf 11074084997)) (lf 125905424130181) (lf 118211393151111) (lf 57731273269289)) (node (node (lf 9961593105863934074886) (lf 138552693194836) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 15906250925) (lf 1712209) (lf 811059)) (node (lf 117110136348821) (lf 3557179412) (lf 119311441764553) (lf 3227913)) (node (lf 120407194837147) (lf 35738356211759) (lf 123710025195735) (lf 3178845))) (node (node (node (lf 10134560903) (lf 105564391079976) (lf 10134560903) (lf 10134560903)) (lf 56628540137479) (lf 8560226109437932765320) (lf 132506789388457)) (node (node (lf 792713258540826760) (lf 138554572243056) (lf 792713258540826760) (lf 792713258540826760)) (lf 7449600047) (lf 132505178546321) (lf 1859763)) (node (lf 30238650327059) (lf 9076653869361651925142) (lf 6241869851) (lf 3178785)) (node (lf 18144022454295) (lf 860289795624386718) (lf 123709958095064) (lf 3244397))) (node (node (node (lf 22541666230281) (lf 125356405981236) (lf 22541666230281) (lf 22541666230281)) (lf 26940786663461) (lf 6241755205) (lf 132507057823917)) (node (lf 12013756563) (lf 26941055115281) (lf 1744981) (lf 8255135803)) (node (lf 118207768879239) (lf 864792845361676440) (lf 53332555767885) (lf 3195179)) (node (lf 35736342749209) (lf 55531042021381) (lf 486445941139210276) (lf 86871082516496)))) (node (node (node (node (lf 1204359) (lf 123155503644696) (lf 1204359) (lf 1204359)) (lf 55528894308389) (lf 47833655336967) (lf 9076870068535266394278)) (node (node (lf 110512261243017) (lf 1572928) (lf 110512261243017) (lf 110512261243017)) (lf 163831125229612) (lf 7449862223) (lf 62129722499121)) (node (lf 99516071190675) (lf 3959857203) (lf 51682885550102) (lf 1729450434148171840)) (node (lf 972878684850667668) (lf 12953428125) (lf 139103053717709) (lf 3211591))) (node (node (node (lf 11074183301) (lf 126454307012636) (lf 11074183301) (lf 11074183301)) (lf 810742502202318980) (lf 1035945575865442438) (lf 57731139051561)) (node (node (lf 113810124972175) (lf 1753174) (lf 113810124972175) (lf 113810124972175)) (lf 1417357) (lf 123709085573321) (lf 2056437)) (node (lf 7822230220957683957892) (lf 12148056213) (lf 119311441666201) (lf 3211535)) (node (lf 981886983952629915) (lf 34638307647519) (lf 123710025097375) (lf 3342685))) (node (node (node (lf 11208351879) (lf 123156577386536) (lf 11208351879) (lf 11208351879)) (lf 100617059377319) (lf 647245) (lf 1049465172316979368)) (node (lf 1204243) (lf 12819226791) (lf 5839167571) (lf 16980549845)) (node (lf 47830836371463) (lf 106115288719541) (lf 4501428942933745877018) (lf 3195173)) (node (lf 34636696838159) (lf 35738289045536) (lf 1859683) (lf 3244399))) (node (node (node (lf 79790579942186610048679940) (lf 1474612) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 468396903785332744) (lf 14027432133) (lf 139104127590605)) (node (lf 15944596496403) (lf 62125695639569) (lf 46734747664404) (lf 16846119099)) (node (lf 118209782145171) (lf 8254873627) (lf 51132995575837) (lf 3326251)) (node (lf 18143888220177) (lf 117111747322053) (lf 9003074085041039229124) (lf 109960827043856)))) (node (node (node (node (lf 2483101701) (lf 138548666662936) (lf 2483101701) (lf 2483101701)) (lf 10773132750418941878276) (lf 12027736546106405347334) (lf 9076870067985174806694)) (node (node (lf 7379454317793767399556) (lf 126457259802696) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 12483674284) (lf 16040730831) (lf 1085498367919587504)) (node (lf 86321931657349) (lf 11289668611578937106450) (lf 135804653068439) (lf 3227907)) (node (lf 17044376608787) (lf 16980025501) (lf 9298154428528259072156) (lf 3162443))) (node (node (node (lf 1105927) (lf 98966650126366) (lf 1105927) (lf 1105927)) (lf 1026919682631049348) (lf 44535120453641) (lf 7047028777)) (node (node (lf 783713206245908614) (lf 1835104) (lf 783713206245908614) (lf 783713206245908614)) (lf 3288719399) (lf 132505178595473) (lf 2056439)) (node (lf 30238247673875) (lf 30239992635415) (lf 123709622395033) (lf 3227925)) (node (lf 51129505521685) (lf 106115691405495) (lf 53332690051105) (lf 3318163))) (node (node (node (lf 13356032135) (lf 138549740404776) (lf 13356032135) (lf 13356032135)) (lf 127005875314855) (lf 1695949) (lf 62129722662957)) (node (lf 3422740499) (lf 16040583343) (lf 5839151123) (lf 16443416757)) (node (lf 84023517438318590189256710) (lf 106115288719513) (lf 14967070875) (lf 3326245)) (node (lf 855771350710796430) (lf 1613893) (lf 15436906723) (lf 3162491))) (node (node (node (lf 110510650499207) (lf 125356540198966) (lf 110510650499207) (lf 110510650499207)) (lf 97318121808009) (lf 15906480325) (lf 1135037413527748780)) (node (lf 46731190509587) (lf 106114751783057) (lf 119311307415701) (lf 8389615709)) (node (lf 118209782145159) (lf 2056379) (lf 105181121517887267174711324) (lf 3277107)) (node (lf 53328528777233) (lf 117111478853765) (lf 9003074083391570215076) (lf 131951059927056)))) (node (node (node (node (lf 4630683653) (lf 98966515908636) (lf 4630683653) (lf 4630683653)) (lf 95119098552453) (lf 127008023060679) (lf 57731273498665)) (node (node (lf 95118293082253) (lf 117661971955796) (lf 95118293082253) (lf 95118293082253)) (lf 7315234853) (lf 13893165199) (lf 1085497268139327664)) (node (lf 117108257235077) (lf 12282388627) (lf 9076770979996205891734) (lf 3318163)) (node (lf 10404369013426501156891) (lf 1135009372759752860) (lf 53332690001951) (lf 3293515))) (node (node (node (lf 2617434119) (lf 138549069316126) (lf 2617434119) (lf 2617434119)) (lf 30239321546759) (lf 468418346611146760) (lf 132506789404873)) (node (node (lf 26939175837705) (lf 1867876) (lf 26939175837705) (lf 26939175837705)) (lf 4228243495) (lf 123709085556881) (lf 2056419)) (node (lf 47830836387863) (lf 30239925518358) (lf 1008925627905540248) (lf 3293463)) (node (lf 14832345243) (lf 106115691307167) (lf 436900847076114464) (lf 3228003))) (node (node (node (lf 40133852209159) (lf 109963242962996) (lf 40133852209159) (lf 40133852209159)) (lf 127005875298439) (lf 1679437) (lf 13429788193594314162220)) (node (lf 12013707411) (lf 35737416622121) (lf 14698602707) (lf 16577650871)) (node (lf 87421443301511) (lf 101716973658265) (lf 1810525) (lf 3260711)) (node (lf 18144022470681) (lf 46734143692805) (lf 59930162274341) (lf 3342715))) (node (node (node (lf 84122371432581) (lf 109964048269376) (lf 84122371432581) (lf 84122371432581)) (lf 6789194545579406164104) (lf 8707854109071898083468) (lf 1648379043718479918)) (node (lf 46731190542357) (lf 132503030833321) (lf 9002984002601856041108) (lf 16980484317)) (node (lf 1253401) (lf 12953542837) (lf 139103053766869) (lf 3244351)) (node (lf 87045020344130017658339344) (lf 125908377182341) (lf 56631493189671) (lf 86871619387416))))) (node (node (node (node (node (lf 141838207991812) (lf 109961363914776) (lf 141838207991812) (lf 141838207991812)) (lf 29140078370853) (lf 47834058006599) (lf 128108608413863)) (node (node (lf 92919001391241) (lf 126456722931776) (lf 92919001391241) (lf 92919001391241)) (lf 385069) (lf 6375989319) (lf 131957436039342)) (node (lf 46732801187861) (lf 132504104607889) (lf 51682885648454) (lf 925793)) (node (lf 119309428007049) (lf 12953493677) (lf 139103322218701) (lf 3293509))) (node (node (node (lf 13221568645) (lf 117658213859356) (lf 13221568645) (lf 13221568645)) (lf 99517413499013) (lf 127008023044231) (lf 7584161893)) (node (node (lf 9961593105864873598982) (lf 1736788) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1417381) (lf 62128917192777) (lf 679987)) (node (lf 117110136283269) (lf 29140413874196) (lf 119311441764505) (lf 3326217)) (node (lf 120409073901723) (lf 35738356211743) (lf 123710025195679) (lf 3195229))) (node (node (node (lf 11208302727) (lf 109962437656616) (lf 11208302727) (lf 11208302727)) (lf 10846928735012546469894) (lf 8560262138234951729288) (lf 128108474212521)) (node (node (lf 936845489248256140) (lf 1966192) (lf 936845489248256140) (lf 936845489248256140)) (lf 4058562945784431820814) (lf 132506252353681) (lf 1728691)) (node (lf 47830836371475) (lf 9076626847213796245654) (lf 6376087635) (lf 3211553)) (node (lf 52229017165847) (lf 1581121) (lf 123709958095056) (lf 3309933))) (node (node (node (lf 40133852274697) (lf 126455917625396) (lf 40133852274697) (lf 40133852274697)) (lf 22542605918217) (lf 7315497029) (lf 139104396091597)) (node (lf 14161240211) (lf 62125695672361) (lf 51132995510293) (lf 1702428837122097210)) (node (lf 118209782161559) (lf 4228341787) (lf 68725987057749) (lf 3244331)) (node (lf 53328528793625) (lf 11953868503918762827780) (lf 125909316706469) (lf 98965710602256)))) (node (node (node (node (lf 9798992004) (lf 125354526933016) (lf 9798992004) (lf 9798992004)) (lf 55528088969221) (lf 56629748359175) (lf 8781695141208057757862)) (node (node (lf 7379454313395251101828) (lf 116561655005256) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1433773) (lf 6375989263) (lf 4169459615997977296944)) (node (lf 117108257235091) (lf 3557187603) (lf 119311441649815) (lf 3162371)) (node (lf 7969822186296669536392) (lf 16980123821) (lf 121510330736797) (lf 3227975))) (node (node (node (lf 13221666949) (lf 131951865233436) (lf 13221666949) (lf 13221666949)) (lf 1026919682631073957) (lf 1646665) (lf 7584161865)) (node (node (lf 113811198713999) (lf 125359358771296) (lf 113811198713999) (lf 113811198713999)) (lf 1941677) (lf 132505178595529) (lf 2007267)) (node (lf 7822230220957885309060) (lf 9002839869819446395028) (lf 123709622493385) (lf 3244303)) (node (lf 981886983818403986) (lf 11732417495893935570990) (lf 1004422578034032798) (lf 3211615))) (node (node (node (lf 13355835527) (lf 125355600674856) (lf 13355835527) (lf 13355835527)) (lf 96218610196615) (lf 745549) (lf 1080992019110232232)) (node (lf 1543675923) (lf 11745419407) (lf 6107603027) (lf 16980549813)) (node (lf 47832447049751) (lf 101717107974313) (lf 14967087323) (lf 3227941)) (node (lf 52228882882575) (lf 12953575601) (lf 6913040483) (lf 3285391))) (node (node (node (lf 79791760533807327459983364) (lf 105565330604086) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 468400752277372936) (lf 14832771277) (lf 139104127590573)) (node (lf 29138736029715) (lf 91882494649641645491191824) (lf 50583239688212) (lf 138555311210682)) (node (lf 100615985488007) (lf 549473243359494170) (lf 68725718556701) (lf 3178801)) (node (lf 35736342732825) (lf 125907840344261) (lf 9003074085041039229092) (lf 116557896908816)))) (node (node (node (node (lf 4630585349) (lf 1245208) (lf 4630585349) (lf 4630585349)) (lf 10773348923201055662084) (lf 118211393167559) (lf 1908841)) (node (node (lf 24740957921293) (lf 131954818023496) (lf 24740957921293) (lf 24740957921293)) (lf 3288703013) (lf 14027448463) (lf 8892402629997261095088)) (node (lf 99516339658901) (lf 12282405043) (lf 9076798002144061571270) (lf 3252619)) (node (lf 32437673631771) (lf 16979959965) (lf 1826911) (lf 3195211))) (node (node (node (lf 1543577607) (lf 105563719991326) (lf 1543577607) (lf 1543577607)) (lf 1368103) (lf 468418346611163204) (lf 132506789404901)) (node (node (lf 927828394321764486) (lf 126459138850916) (lf 927828394321764486) (lf 927828394321764486)) (lf 4228259887) (lf 123709085556937) (lf 2023651)) (node (lf 47830433718291) (lf 34638307581975) (lf 1008925627905638600) (lf 3277077)) (node (lf 51129237020685) (lf 106115691405471) (lf 6510338129) (lf 3342687))) (node (node (node (lf 7305658333200028598407) (lf 1376296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127004935774343) (lf 1794253) (lf 68726792429645)) (node (lf 3025491222364862709779) (lf 16040452239) (lf 14430150867) (lf 1135041811574325428)) (node (lf 87421443301523) (lf 101717107875993) (lf 14698569883) (lf 3162407)) (node (lf 999903581552459926) (lf 46734412161093) (lf 1876069) (lf 3187075))) (node (node (node (lf 92919001325703) (lf 131953610063926) (lf 92919001325703) (lf 92919001325703)) (lf 128104984289445) (lf 13758931085) (lf 1957999)) (node (lf 46732801122323) (lf 132504104607919) (lf 9003002018649834406084) (lf 8389501021)) (node (lf 6715326495144419672198) (lf 16845889723) (lf 123709890978005) (lf 3309875)) (node (lf 35736342700049) (lf 125907571875973) (lf 9003074085041038983332) (lf 138548129792016)))) (node (node (node (node (lf 4630814725) (lf 100066027552796) (lf 4630814725) (lf 4630814725)) (lf 125905692598437) (lf 118210990497927) (lf 7584161895)) (node (node (lf 112710479093893) (lf 123159530176596) (lf 112710479093893) (lf 112710479093893)) (lf 486415151055273996) (lf 16040845519) (lf 1007715)) (node (lf 117110136316053) (lf 1482805) (lf 9076798002144061472918) (lf 3326211)) (node (lf 10404369013426366930962) (lf 1564735) (lf 52232909938719) (lf 3342667))) (node (node (node (lf 4764917767) (lf 1294366) (lf 4764917767) (lf 4764917767)) (lf 56628540153895) (lf 114912455614661) (lf 132506789404841)) (node (node (lf 26940249612297) (lf 131956831289446) (lf 26940249612297) (lf 26940249612297)) (lf 3154436111) (lf 132505178579089) (lf 2056403)) (node (lf 30238247673863) (lf 34088551759894) (lf 1794139) (lf 3244315)) (node (lf 14832345237) (lf 105015911309471) (lf 123710025212113) (lf 3309923))) (node (node (node (lf 40134925950983) (lf 116560312827956) (lf 40134925950983) (lf 40134925950983)) (lf 819750800968704134) (lf 5436448837) (lf 13429788191944442740780)) (node (lf 10403111059) (lf 26941189333009) (lf 14430134419) (lf 2056315)) (node (lf 100615985504407) (lf 106115288604825) (lf 53332555817045) (lf 3309863)) (node (lf 35736342749213) (lf 55530236715013) (lf 486445941139456068) (lf 3342721))) (node (node (node (lf 110510650499205) (lf 116561118134336) (lf 110510650499205) (lf 110510650499205)) (lf 8560118009301034123428) (lf 1695823) (lf 1648378493358686254)) (node (lf 29138736029701) (lf 106114751766673) (lf 9003002017000365523092) (lf 1139548161054703836)) (node (lf 17593863946260) (lf 12953542813) (lf 121510733455517) (lf 3326271)) (node (lf 87046201075363972919820312) (lf 954875284611965060) (lf 495453140528414790) (lf 92369177608216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x141a465c40b0a0d 0xd22466c4110b36 0xd121a0c3410d76 0x13342844349862e) (w 0xc2c0818324919f 0x17c435785f691a3 0x17de16b80b88be3 0x234e35d86c50c19)) (q (w 0x100246ac14302fd 0x13dc27d8661005e 0x136436686e90dfe 0x2366353850891af) (w 0x13e628086b109f1 0x1b3437f86bf09f5 0x53c185833a8a03 0x146435c851e91b7))) (q (q (w 0x147e2d484170a33 0x237609383f509f9 0x6ba46fc0fb0649 0x1d72470c31d0636) (w 0x1984432475d8f9e 0x1bfa471c86910d6 0xd6c42248e58d6a 0xef414a48e786ba)) (q (w 0x173c2ff43b7876e 0x23a608f84fa877b 0x141a475c4c10b81 0x191c2f648ed899a) (w 0x21141ab886e91df 0xd541af884291e3 0xd4c40248f191e2 0x23c647888030ffe)))) (q (q (q (w 0x152e2a5836d0341 0x1472479c28b0341 0xfb427b48f5883a 0x21f429a888291ef) (w 0x226c29a88b491f3 0x23a636a88e891f7 0x206a17dc2fb0529 0xce247ec82106be)) (q (w 0x13e247fc2c3057e 0x13042e5490187da 0x208c29a88289207 0x241e1858326920b) (w 0x210238ec71d0e79 0x1cf6473885b06be 0x239e436811f114d 0x114c3b587b50f39))) (q (q (w 0x1c843b64909851a 0x135c27d476d851a 0x243612983409217 0x1ce2487c6a50bc5) (w 0x9341a047398fa6 0x244e2d585189223 0x245635c86c7068d 0x13b248bc6e90ab5)) (q (w 0x1dac14649198d4e 0xdc416683c48ed7 0x247624d86889237 0x116a48fc4750d25) (w 0x172c24c854f08e6 0x1acc37f49218b92 0x19a417e869c8d67 0x24960ad800e9247))))) (q (q (q (q (w 0x564007492782ca 0x24ae43d892982c6 0x64a496c0890315 0xfcc2f94115822a) (w 0x1bb637686c8925f 0x1c52498c6a70649 0x1c3b389338fa6 0x17cc1558672926b)) (q (w 0xe4c14a49378bda 0x24cc3cc49398706 0xc8a499c453000e 0x1f4c3cc493b8616) (w 0x24fe33685ec927b 0xa524a0c30b0671 0x1c7a1c2c385072e 0xc6407443978e42))) (q (q (w 0x13a435185de8e3f 0x250e37486c88e43 0x25162b4810709d5 0x251e44283db10f9) (w 0x19d434d82a50d25 0xe341db42a58d26 0xf6c274494987a6 0x253607e881c9297)) (q (w 0x1c5638b8715000d 0x1c5e19386a709d5 0x1a5434d84710ce9 0x25463168438929f) (w 0x1bb24a9c0650305 0x1ac4a846ed89ba 0x21741ed886492a3 0x255e128829492ab)))) (q (q (q (w 0xa3249ac9350519 0x1a9419c47678ece 0x256e035843892b3 0xa523ccc79908a5) (w 0x94048495d86fa 0x2536081894c8123 0x1a4afc66f0bdd 0xcfa387c7110e1e)) (q (w 0xc2c19e4711874e 0x258e1fe85f292c3 0xe6e15783750735 0x9b24b2c0ff0309) (w 0x31a4b3c20d0c5a 0xff427c409d813a 0x259e035896692d3 0x68e08881a301d1))) (q (q (w 0x6324b5c59109f5 0x135c28d496d81d6 0xdec1bc86c892df 0xdee02c818886f3) (w 0x64a05cc2cf0171 0xe1c4ae4971811a 0x25ce1ea84f892bb 0x17824bac4d709f9)) (q (w 0x9ba4bbc3270d4a 0x3f440f497980d6 0x25f62b784ea92f7 0x6660cb81991211) (w 0x5e24bfc4c10c95 0x145a4c0c00b0012 0x169428b49838b52 0x137c28e498589ba)))))) (q (q (q (q (q (w 0x262636e816d130f 0x1fb603580650fd9 0xdfe1bf838d0529 0xd1a4c5c94709d9) (w 0x1a1a4c6c05300aa 0x1a8c301498f8936 0x264e2e9860c9323 0xcba4cac0470321)) (q (w 0x265e08d8193004a 0x26661e983b906fd 0x26644cdc2f706fd 0x267e25b85ca933b) (w 0x12c42e449a18b0e 0x26962d585c89347 0x269e25885a90b91 0x16944d4c57b0b89))) (q (q (w 0x26b637b85e49357 0x26be0c880230319 0x142a4d8c2c907a5 0x148c4b749b39322) (w 0x18d43118894936b 0x26de205850a912b 0x10f24dcc11f09f9 0x1b1419749bb87aa)) (q (w 0x135c4dc46af8d5e 0x11c42e549b98daa 0xe5e1cb8006937b 0x1a624dfc5a50a31) (w 0x198c17b83d305aa 0x18dc36c86109383 0x1a421e49c38ba6 0x271e17b895c938b)))) (q (q (q (w 0x27260c88047068d 0xf4c4e5c3b912b9 0x1b4c115832e939b 0x27461688342939f) (w 0xc5c1a482cd068d 0x1ad4375829513a7 0x275e2e7860093ab 0xcba1a4c6db0691)) (q (w 0x240bd49d9854e 0xdd436449db8016 0x277e16781d893bb 0x180a4f0c2c90681) (w 0x102c21c49e38b9e 0x279e1f9823093cb 0x23124f4c32f09fa 0x228a4f5c7f705da))) (q (q (w 0xf4a4f6c7ef05da 0x13344be49ef876e 0x27ce2c184fa93e3 0x27d61c783810529) (w 0xe724fbc10712f9 0x182a4fcc28f0526 0x27841e949fb8ba6 0x9c27e49e18772)) (q (w 0x27fe1dd834093fb 0xfa4229893d0f09 0x24f638488c68f0b 0x280638287091189) (w 0x280e41e814f10f1 0x17d24e6c9c71399 0x2322502c6ff0d7a 0xf6c45d4a078e02))))) (q (q (q (q (w 0xc640bd4a099132 0xaa41184a0b862e 0x12842fb4a0d8052 0x2e602680b88bef) (w 0xe6a28fc5290a3d 0x149c4dc439b8df6 0x24be368892e9373 0x258a4afc6cb12bd)) (q (w 0x53c38849638da2 0x28163658a04941f 0x1a38dc71b000d 0x1c6400347138e26) (w 0x1c663b1828c800f 0xa323b1c7650519 0x1dd418a428d8ed2 0xc563bb83148ecb))) (q (q (w 0x114a3b4c79508a5 0x1e6c22947758f2e 0x1e563ce84528eef 0x1742229c79f08a5) (w 0x1f042e847978f7a 0x1e763dd85d08f37 0x17423cfc7bf0ba1 0x1f7437345d18f72)) (q (w 0x1eee3ed86e68f73 0x1de2373c7d50dcd 0x1f5c3ab47798fae 0x1e2e3eb878a8eaf) (w 0x1da238cc7d70e31 0x1f5c2e847698fae 0x1b9e3eb86e68ba3 0x1e9a3a6c7d90e99)))) (q (q (q (w 0x1f6438947a78fb2 0x1d8e3ec87628e27 0x1e723bac7d90ee9 0x1f4c392479d8fb2) (w 0x1cd63e987348e4b 0x1d6a3a7c7d30e9d 0x1f4c3c7475b8fa6 0x1e5e3e987968f1f)) (q (w 0x1e423a8c7cf0ea1 0x1f3c00347918f9e 0xa363e7828c800f 0x1e1a3bbc7cf0eed) (w 0x1ed438d47878f6a 0x1e563da87948e37 0x1cc23bfc7810efd 0x1e043aa47318f02))) (q (q (w 0x1d0e3c087428eab 0x1c9a3b0c7810ec1 0x115c46b47278f02 0x1ed610689768f03) (w 0x1ef6106890f0645 0x1efe187830d1269 0x1f0619483250416 0x130432183f30895)) (q (w 0x276401282308f9f 0xfdc22547d3865e 0xcea3eac6430982 0x18423ebc3a7029e) (w 0x1f6e12a87d98db6 0x1a7437582fd0731 0x191436586610dfe 0x19c615786708fbb))))))) (q (q (q (q (q (q (w 0x235e1118319065d 0x11224bbc10709d9 0x219a508c4c10c92 0x1c52509c85d0816) (w 0x142428684d5081a 0x16842cf8794942b 0x22f41ed889a942f 0x886110832e9433)) (q (w 0x231a50dc6cf062e 0x22f2313c8bd0c4e 0x232250ec89b0c52 0x19c437f4a1f8e0a) (w 0x288625885c08ce3 0x288e47484db001d 0xbd4512c3b907a5 0xf5427f4a2793ea))) (q (q (w 0x134426789329453 0x28b607e84ee9457 0xc92517c4a70879 0x90449a49199232) (w 0xbd414a4a318476 0x34c0cd42ff85fe 0x66e11f89d681a7 0x4d4519c3130675)) (q (w 0x28de125826a946b 0x28e643d83bb107d 0x4ce078813302fd 0x1aa251dc6a70675) (w 0x1641384a3d8bb2 0x11dc0514a3f840a 0x290e01884009483 0x110a522c23f0c05)))) (q (q (q (w 0x163447b4a478836 0x1ac1ed843c9493 0x293611e833c9497 0xd12527c55d09d5) (w 0x1ac0c14a51869a 0x295609d833a94a7 0x237252bc0eb09f5 0x1f0c32e48dd8daa)) (q (w 0xa6423187c38ed2 0x296e50c84e894b3 0x1dbe17787190edd 0x1e8252ec01d0bc9) (w 0x107428b47a18ed2 0xa6432e4a5f8db2 0xf9c1cb878894c3 0x1a9430143e7803a))) (q (q (w 0x5d40b6800e94c7 0xadc15a833e94cb 0x195c1f0872094cf 0x29ae01f860294d3) (w 0x29b615d82b513ad 0x2324537c3951065 0x184080818494e3 0x29d62e785e094e7)) (q (w 0x20c253bc48d0bfd 0x232253cc38b0712 0x1c0c4468a7b8716 0xf45354a7d8e16) (w 0x29fe38188c894d7 0x177a540c3690761 0x83c52e4a838b9e 0x119423585e494bb))))) (q (q (q (q (w 0x3c40768574950b 0x1e643bb87150f56 0x29843b687c88aeb 0x2a2623585de950f) (w 0x13fa545c5cf14d5 0x1ac21d4a8d89ae 0x2a4632c85e4951f 0x3a528c31714a1)) (q (w 0x12a421e4a938062 0x2a5e12c834a952b 0x20aa54cc01b04d9 0x149447a4a9b81fa) (w 0x1b745284a9d89ae 0x2a861ca8820953f 0x2a9653c8aa39116 0x6ea553c2f70529))) (q (q (w 0x1c2c4464aa98132 0x117c23187209557 0x1c2c381888a955b 0x1fe418388c6955f) (w 0x2ace09d833c9563 0x2ad616e82e30ed5 0x2ade34182590c19 0xc6408989d913d1)) (q (w 0x14724f4c8dd0daa 0x2ae636e841f02ea 0x1be255dc4cf09d1 0xa5c55ec5e10d3e) (w 0x173c2f14abf8532 0x2b0e11f826c9583 0x18740cd84890c05 0x297a562c23f0b9e)))) (q (q (q (w 0x112252fc52509ae 0x1002563c63d083a 0x2b2627d84fd08e6 0x184a565c00b0226) (w 0xc045534acd8d06 0x2b3e20b845a954f 0x112a568c113001d 0xb4412f4ad387e2)) (q (w 0x110256ac6110c16 0x110256bc449004e 0x44c27e4ad98806 0x2b76022844295b7) (w 0x2b7e20f81750a31 0x31a570c4df001d 0x2a5217cc2f90156 0x3f44be4a9580ce))) (q (q (w 0x2b962048a7695c7 0x2b9e1ec86570bbd 0x1f1a574c4750801 0x90c19c47c78f0e) (w 0x91419e4aeb874a 0x121424085fe95db 0x2bbe102832e890b 0x1c4210ac29d0429)) (q (w 0x38c27147118276 0x1c39d815289c7 0x32401080a295e3 0x12b42e44021818e) (w 0x10b2064c5ad0147 0x46c0c94af38932 0x160c27c4af58106 0x2be633086fe95ef)))))) (q (q (q (q (q (w 0x644096800d011d 0x27d45538a2495f7 0x59c0c64afd8702 0x2c061c4881a95ff) (w 0x10e2581c6570df1 0x2c1e2058b0587b6 0x1a72584c4bb08b5 0x19442ef4b0b8cc6)) (q (w 0x1f603e8192961b 0x24560b389150a39 0x10aa587c079001d 0x147428d8b118932) (w 0x1cc0ae81909627 0x2c5e0a788ce962b 0x2c66423862110a1 0x2c6e0c680450325))) (q (q (w 0x17ca4f3c3f513cd 0x1e0c1f44b1d8d5e 0x27641184b1f8e1e 0x2c8e26c84fe9643) (w 0x17ba4c8c9911195 0xdea592c6650452 0xdee276843d01d6 0x2742593c5d30bdd)) (q (w 0x135c28e49d185aa 0x2cae25286989653 0x1432516c3db1459 0x1441304b2d8816) (w 0x1f0e14e87c2965f 0x2cc609b8141072d 0x2cce3cc8453142a 0x13da59ac4d709ed)))) (q (q (q (w 0x242a59bc52f07e6 0xb241304b398a46 0x2cf6260869c9677 0x17020e0c1d30381) (w 0x17220e9c5a9095a 0x151c2754b3f8982 0x50c2854b418a82 0x13dc01784fa9687)) (q (w 0x4560408114968b 0x23a25a3c0fb02fd 0xfd427c48e98a62 0x131c2e34b498246) (w 0x2d3620c860a9697 0xc92051c5a90145 0x1b4c46b4b4f820e 0x2d46155822c91af))) (q (q (w 0x23d25a9c4a50b8d 0xfcc27e48f58db2 0x2b6656b8ad896ab 0x17225abc6cd13e5) (w 0xc2c52a4b598966 0x13ec23984fc96b7 0x2d7e1cf83d296bb 0x2d8628b80530a35)) (q (w 0x17ba212c4250a31 0x14428e4b638cc2 0x2d9e033818296cb 0x2da603b835f0505) (w 0x29225aac6d116a9 0x292626b85250d9a 0x149c366811912d5 0x12bc225496b89ae))))) (q (q (q (q (w 0x2be63658af896d7 0x1aa20d5c3730355 0xc2c1924b6d8616 0x2dc6181869c96df) (w 0x2dce08f83f309f1 0x43418c84df01d1 0x136c27d40e982b6 0x9fc16683d28633)) (q (w 0x2dde0b2842496eb 0x62a3eac0830fa9 0x136c5aa4b7981d6 0x2df62e985f296f7) (w 0x3a48bc5a5122d 0x1afc37f4b7f96c2 0x11b423884f71703 0x45c0c64b838d9a))) (q (q (w 0x2e1e04687d2970b 0x12bc32183f30881 0x1a1434a4b89882e 0x2e36131864c9717) (w 0x146403c84930885 0x14cc5b94b8f82ca 0x2e46098833c96e7 0x242e08f85271215)) (q (w 0x9ba59ac3f31669 0x137428d4b93846e 0x2e5e36185ec972b 0x1b0c2f98b510bd9) (w 0x13042254b518d62 0x2dee0878b7a9733 0x58c5cdc0790321 0x2e7e36e834a973b)))) (q (q (q (w 0x13da5d0c35515f9 0xd1a5d1c5830d9a 0x1b541974ba584aa 0xbc0c74ba7823e) (w 0x12448a4ba9804e 0x25ba48ac6dd008e 0x1b4c197496f8dba 0x2340c84bab862e)) (q (w 0x63a5d7c535175b 0xaa41164b87970e 0xd3c1118baa8553 0x1fe03f84429763) (w 0x2b825d9c8d90679 0x1b6428c851b084e 0xe84067893495c3 0x24d619c8aeb067a))) (q (q (w 0x1a5217dc2f105f5 0x2bae1c2868305e6 0x2ed612882f30505 0x10a25dbc6db0685) (w 0x2ee6306860f0db2 0x2eee235854108a5 0x8b254ec6d91539 0xb041234bbd8062)) (q (w 0x1f6a5dfc5ff0c06 0x4241cb4bc18ba6 0x44c38f4bc381ee 0x137448b471f89b6) (w 0x12dc22d49178af2 0x18bc45f4bc5895a 0x236419d48bf8c42 0x2f260ee8b46978f)))))))) (q (q (q (q (q (q (q (w 0xd04025815f016d 0x9f2025c0b906aa 0xc9205bc02d0046 0x1b4459a47bf8f7e) (w 0x2342998192966b 0x63404485369797 0x7c57840898312 0xc94194830b061e)) (q (w 0x18ec5e04bcd89ce 0x23de2c088f69783 0x1d3c0a88a4d042d 0x85e3b587670e36) (w 0x54419e80410a15 0x2f462408414979f 0x88636a81270441 0x286a5e9c3db0bc5))) (q (q (w 0x237250dc34f0236 0x13142254bd58a66 0x264e12c899297af 0x2d5248ac9150321) (w 0xffa5ecc4d70a4a 0x9445664bdb88ea 0x2f7608f8bca959b 0x2ee24f4c4db13d1)) (q (w 0x6125dcc60f0922 0x126c2144bdf83da 0x1dc0c44be18c1a 0x2f843ed4be382c6) (w 0x14bc2c285ca97c3 0x8741424be58982 0x240e29a8902843b 0x14da4b8c53512e1)))) (q (q (q (w 0x2f9e0c68189011a 0x62a4b9c0eb12e5 0x124c2e54be9811a 0x14bc2e54beb8b8a) (w 0x1b6c4c94bed8982 0xd7c04081929327 0x1a7424a868897df 0xc41ff4bf18d2a)) (q (w 0x199c25d869c97e7 0x2fde26385c897eb 0x135c366852313e5 0x2fe625d85ca93e7) (w 0x2cd25fdc3551339 0x14cc5bd4b358a4a 0x242e36a890a96f7 0x278a3e7c52f0f9d))) (q (q (w 0x186454549e38c32 0x2cde3688b369517 0x1f525c1c46f1705 0x18fc5da47d58a6a) (w 0x2e262928b88976b 0x2f8a566c63f1599 0x15f43c04be386ae 0x2ff630c8a748f03)) (q (w 0x2962565c6d51595 0x14a40e94a598d1a 0x27361a689cc83a7 0x2c22525c62d1495) (w 0xbc45ba4bff8962 0x300630e8ac096eb 0x252575c63f15d5 0x4ba049c0930012))))) (q (q (q (q (w 0x184a04ac12b0016 0x66a095c60f0d6e 0x136c565412f8c3a 0x183e2b58a688337) (w 0x22da309c4611559 0x261a534c6230c56 0x1594229498781b2 0x8342f14aad8abe)) (q (w 0x225458c4acb8b9e 0x2b2e30c8aca912b 0x9b258cc213064d 0x2082601c24100b6) (w 0x130c2e548218b16 0x301e2398bf2980b 0x102c26a81370a15 0x171c260853a9813))) (q (q (w 0x25643004c0b8b8a 0xaee15d82b712b3 0x2d7401885e90801 0x173c20585fe981b) (w 0x30460a18180981f 0x1702609ca07118d 0x22ea60ac4c10a5e 0x1c2438088850722)) (q (w 0x1c1c57c88c6982f 0x306e31588569833 0x24ca60ec707118d 0x233c28381370822) (w 0x1dd43d785a2983f 0x49e0938ad09843 0x2b46229856109d1 0xcf2611c397163e)))) (q (q (q (w 0x19fa612c1490626 0x1ccc0854c278582 0x120c21d4c298e1e 0x862476c40711da) (w 0xb942554c2b852e 0x46c03e4c2d85ce 0x56c086818c80fb 0x30c60a18bb2985f)) (q (w 0x47c36a8b21174d 0x30ce29881929643 0xf4c61ac3031825 0x20fc2ce88ac986f) (w 0x5240a88c289873 0x16242e34c3b8286 0xd4c1a04c3d8976 0x148c5d14c3f8776))) (q (q (w 0x44c46b819a9883 0x11402485188337 0x16ac0b58ae091af 0x10744c24c438016) (w 0xfd403f49858db2 0x4f42cf850880ff 0xe5c3c98414988b 0x5fc01d8101188f)) (q (w 0x13b2624c1330306 0x1dd4389810107c6 0x28d402084150f1a 0x2d0c62481c9067e) (w 0x4f426688cf0b3e 0x12f4259845a87c7 0x19c433786fe9893 0x4f40f281828cdf)))))) (q (q (q (q (q (w 0x1c6c3af82489897 0x313e38a87cc989b 0x174c12a863b0c19 0xaac150869698a3) (w 0x3156387872298a7 0x315e19e86a50c01 0x5b428d4c59847e 0x1a7262dc4df0dba)) (q (w 0x8341934c5d8cc2 0xa0c012827e98bf 0x1ace36086b298c3 0x1b060f181ed1031) (w 0x40c40cc0fb1049 0x14ac2e54825864a 0x31964ab812a98c7 0x6ba4e9c35113a5))) (q (q (w 0xd12073c0e70aae 0x1b1c35c816706aa 0x25be0b3896e8aaf 0x1e6a633c35b15e9) (w 0x31a6205840d1786 0x31ae0f2813d02fd 0x1b6412b84270c21 0x31be0678c2898db)) (q (w 0x31c62cd85990f31 0x31ce08d8351139d 0x31d638487011115 0x3d463bc3d71265) (w 0x13344f884e9020a 0x2e9263cc40d080e 0x14cc27c4ba58db6 0x110a63dc3f5023a)))) (q (q (q (w 0x31f61fa84f90046 0xcea63fc34f0441 0x1c5a640c30b0286 0x1b6c6284717841a) (w 0x320e024842898a3 0x1052642c20d04e1 0xd1a3c7c7990f1e 0x3640c94c8782ce)) (q (w 0x8fc4a04c898322 0x3236075817e9917 0x602647c1e30305 0x8fc6184c918206) (w 0x324e11f826e9863 0xd1264ac20d120d 0x2c821a1c343165e 0x4746194b2197aa))) (q (q (w 0x2f5607d8328965f 0x325e19e86a71685 0x32662f78bbd0bd9 0x3a64dc1490a11) (w 0x1444ca4c9d821e 0x2bfe1aa8afe932b 0x56e0ad810f031d 0x36e01780db001d)) (q (w 0x2d0a64fc5850b8d 0x310251dc1431476 0x135c5a24c4189ae 0x642650c5830d9a) (w 0x328e046853502be 0x32961ab815f0681 0xcfa653c13102fd 0x28c2654c9e30a0a))))) (q (q (q (q (w 0xd2a655c30d061e 0x82c1384cad8786 0x26462058990995f 0x26ca62acc5500dd) (w 0x26424d9c41302a2 0x298c19c4cb1847e 0x32a46184a63847e 0x4c45bc4c31847e)) (q (w 0x2de626688cf09d6 0x2d92654c06b04e1 0x1db43e84b6580aa 0x8141944cb38cfa) (w 0x32de0818918996b 0x10aa65cc20d0645 0xf6c2764cbb809e 0x32fe1878324997b))) (q (q (w 0x177a09ac13502fd 0x246210ac5e3042a 0x2aea660c10307b6 0x180a661c3db0ac2) (w 0x1e842554cc59462 0xc740b481a28957 0x3c40c041a389b6 0xf942f147a1826e)) (q (w 0x104c4f14cc7841e 0x1ac21e42418482 0x170e26185c29993 0x332e3b3823d0e29) (w 0xf4a666c0530851 0xe464b4ccf86a6 0xe5a668c1430076 0xd9c0ce4cd38082)))) (q (q (q (w 0x333e1dd8cce833b 0x1a624b4c12312d1 0x1a7c3004cd5898e 0x3366034843a99af) (w 0x63a66dc2451365 0x9941914cdd823a 0x5040c04cdf9282 0x1041374ce180b6)) (q (w 0x31ba671c4150076 0x13344678507007e 0x339e243850a99cb 0x142a674cb1f09d1) (w 0x33ae59883970826 0x114c1f485411575 0xdac2a64ced8f12 0xf8454484e899df))) (q (q (w 0x278c244867c9513 0x29845fe826513ae 0x275e53687c90fa2 0x278e3c483e915a1) (w 0x2b464198395143d 0x29da678c5430d51 0x114c53bcc1f0822 0x7bc2b1817f1662)) (q (w 0x11942e7824115a2 0x133427683e509d6 0x1e62679c8571186 0x29de266871514ee) (w 0x33d63bb87ab0ae5 0x2cc45a087ad0ae5 0x13b4232850b0a0e 0x14e267bc4cd09d6))))))) (q (q (q (q (q (q (w 0x33e622384450982 0x33ee28184e51815 0x33ec29c8bd70fe1 0x165c0f7818500ca) (w 0x33e4202850719ee 0x15740be850309ca 0x133427683d509d6 0x11442b945398c7a)) (q (w 0x1eb467b8ce30fe3 0x61459881ef0f26 0x119429c80590302 0x17e426684eb09da) (w 0x13b41f283db0e0a 0x22d229cc93d099a 0x101428385971816 0xf2c0c2805919f2))) (q (q (w 0x2f5e31e817d0a06 0x1eb42b984510829 0x50459881ef0f26 0x33e402c8181030a) (w 0x33ee0be8503080a 0xf542ae84e517ad 0x24f426684ed09d6 0x208a29cccf30a72)) (q (w 0x2f5e0c281ef072a 0x2f5c3f684c70b95 0x15742eb87051412 0x5f4281853b09d6) (w 0x13b41ed889109ca 0x1c2c29c893d099a 0x1ac583453990ae 0x1c1407e8a708fdb)))) (q (q (q (w 0x184c2a08574960f 0x1334525894b081a 0x14e22bac4870202 0x330c20a4539960e) (w 0xe5c583c79308a6 0x114c1f084e897af 0x24ca679c397155a 0x1e3c67ec23f184a)) (q (w 0x11941ed83e519a2 0x13ac2768c111682 0x233c2668b43090e 0x184c5eb4cff8286) (w 0x121c6238a4b0aea 0x222a2bac0f10202 0x192c222461394f2 0x158c2b08aa48c97))) (q (q (w 0x2a96266853909d6 0xc525ebc38b1541 0x1b8435486a119de 0x3f45eb86130ac2) (w 0x2a2438d8a77154a 0xc7c26685cf198e 0x233c0a081370a72 0x21ec36d8a508c27)) (q (w 0x223451c8a519186 0x233c09e81310a72 0x130c2e346138c26 0x33be36d88c2954b) (w 0x9b413882b50495 0x2d2c261864a9a03 0xe2c4c587eb1106 0x2a94441464b8aba))))) (q (q (q (q (w 0x13ac2ae898b0fd6 0xe24419498b899a 0x1fdc55288b29a07 0x262c681897d1132) (w 0x19420285b50c96 0x1e84285817f00b2 0x15741ea8a77026e 0x175c27584ed1682)) (q (w 0x17e430985970a72 0x2a2466387ed0482 0x2232325c4cd0b9e 0x192c3d0c0fd1a06) (w 0x121c3b4464b8a72 0x15cc67b87a50fdb 0x13ac27684651682 0x2cc4556498b899a))) (q (q (w 0x13ac2da859b02fe 0x16c0c04a77899a 0x33de5988397154b 0x1e3428580050829) (w 0x114c3ba8b3119ee 0x341e1c5888c9a0b 0x142c51c813114a1 0x341426684870b42)) (q (w 0x11941ed83e5111a 0x133427584ed1682 0x3416020826c94a3 0x34260a0805b0a16) (w 0x340a685c5391119 0x342c5288d0d81fa 0x184e29c86130c96 0xc443bd8c450761)))) (q (q (q (w 0xcf438982c508a6 0x30c40978ceb1512 0x121c2e7823f0482 0x50c46784cd1686) (w 0x192e67f80f10202 0xadc3b1877b0761 0xc44137820907c6 0x16c684840d067e)) (q (w 0x192c2ba823d179e 0x13345a1848719fe 0x14e43098143119e 0xf8e07e8b0080b7) (w 0xe2c42a89f11601 0xf8c29c805b108a 0x16e02d8539108a 0x7b40f1819d01ad))) (q (q (w 0xe5c0388a350626 0x334422987430e4e 0x2d0423283db07ca 0x13ac27688d51822) (w 0x233c2668b43090e 0xa2418a43e38286 0x340435485398432 0x2ccc3ac87530a86)) (q (w 0x1c6c3cd806b080e 0x50c5988b1f0e26 0x11942838141026e 0x184e3218c5c8aeb) (w 0x7c53983cb04e1 0x102c58f864b802e 0x192c2ba477b88ca 0x13ac276888d0ef6)))))) (q (q (q (q (q (w 0x4dc2668507063e 0x92a325c8cf0282 0x30ac10c826f050e 0xecc1e6477b9a02) (w 0x30ac10c8289050e 0x3f4568888c8767 0x192e02d864b108b 0x4dc2ba840b163d)) (q (w 0x15d623285070282 0x21e441e834d13fd 0x27fc4f88d0293ff 0x5c00f826d046e) (w 0x13ac276838b0aea 0x4f40a18131063e 0x192c68684cd119e 0x120c229464b80b6))) (q (q (w 0x4dc5988b1f151e 0xf2c4464a358a0a 0x34e069836e94a3 0x5c00f8a5104e1) (w 0x33842328a3514e6 0x13ac02d84ed1682 0x27fa528c64b099a 0x2944681897d0716)) (q (w 0x5c00f826d046e 0x4c40a1813d146a 0x33843258b4100b6 0x133427584ed08ca) (w 0x1ac030878493ff 0x27fc2858181090e 0x13ac2768b4108ca 0x16e325805b099a)))) (q (q (q (w 0x168a325c7051119 0x1aa24ffc44f089a 0x1d4c3bd4a518f76 0x2b46389871b0eb2) (w 0x8fc6498c2b04d9 0x2c0638d8c470ea6 0x9ba422c84500b5 0x2112618c26d1856)) (q (w 0x16e42b805b1a1a 0x211600b8433163d 0x121c00b84330f09 0x612622c50b0302) (w 0x13ac53b85b5002e 0x31122dac4cd09da 0x13b423288cf1682 0xca253bc4cd09d6))) (q (q (w 0x33fe4368c5d841a 0x342615983851115 0x2812677ccef068d 0x33bc43a88790cc2) (w 0x2ad44bc8237127a 0xc24186876b1a12 0x4c42b985430d52 0x33dc3d683d50aba)) (q (w 0x81438d879f0362 0x2c7c2058d01040e 0x4dc42287130eb2 0x50c23285070282) (w 0x233c27684eb0aea 0x15845994979899a 0x33fc58f840712f2 0x141c4678141026e))))) (q (q (q (q (w 0x133427584ed08ca 0x33de2b18b3292f3 0x20cc2668507080e 0x4dc4bc8cff163e) (w 0x13b423288cf0282 0x216a4bcc4cd09d6 0x21b2684c3cb0652 0x34241384d0b8652)) (q (w 0x25e400b801f14e6 0x21b24bcc4cd09da 0xd944bc8a738206 0x20721b2c17d00b6) (w 0xafc06049798722 0xc343b582df04de 0x26c10085430d52 0x34041038cf70ae6))) (q (q (w 0x102c21884070f3e 0x15d44228b1f030a 0xf1c09e814319fe 0x1d1c59887ad0e36) (w 0x1c3c39487130eb2 0x233c0a08507026e 0x133427584ed08ca 0x2c7c2038b328183)) (q (w 0x1194060856119fe 0x50409b84eb09da 0x29cc2668507119e 0x8062d3845a8183) (w 0x404276801f1a15 0x16c26683650182 0x338451a8c448183 0x13ac27684651682)))) (q (q (q (w 0x30402d8cff099a 0x30402d8a728183 0xd9602d886c8183 0x404276801f0652) (w 0x3172060c4cd0182 0x16ec0c245758206 0x13b42b28575108a 0x504436810309d6)) (q (w 0x13344678507026e 0xd9408185b48aeb 0x16e02d80c10aea 0x215a060c2110651) (w 0x18f467c436580b6 0x28d600f83288aeb 0xd4457a8b9d001d 0x336066814910de))) (q (q (w 0x24f2539c365102d 0x311644d8af59206 0x13ac2ae888d116a 0x33de26684ed07b6) (w 0x230c36d89d31271 0x130422049d390f6 0x342629a8cff8c7a 0x21ec41983511709)) (q (w 0x4c444d85351a17 0x2bd657a8a189a1f 0x1aa267bccf714e5 0x33fc4634d118dea) (w 0x23ec50c88c31a27 0x34561ed85d707aa 0x345e400838b1029 0x6340c8810d161d))))))))) (q (q (q (q (q (q (q (q (w 0xe2c504853518ce 0xe2c4594d1986b6 0x175c46781311a32 0x345e1b28d1710da) (w 0x27c468ccd0310d9 0x13b467b8d171a37 0x17ec3544cf7899a 0x1d2c3ad877a8bf7)) (q (w 0x1dea68ec7690f32 0x1d543b083970292 0x23e40664d1f88a6 0x30c2066cb1f10fa) (w 0x2a82690c6a9066a 0x102c68f885b0ac6 0x222c06684070866 0x33601f846510b6))) (q (q (w 0x1e6c3a587610ef5 0x158c6854aa18ba2 0x14d423284110f0a 0xa2c51b4d0b9136) (w 0xba40f986e70766 0x114403786a91a1e 0x342c20a877b0f3e 0x1e1c06a8131099a)) (q (w 0x2c7c0a4814710da 0x1e2c3ab8779007e 0x1e2439387550f06 0x1be45a846507d2) (w 0x2a8435485431a39 0x34821d9cad101aa 0x114c3cd87530a86 0xecc0a483970e36)))) (q (q (q (w 0x1bc20384330816 0xfc23284cd019a 0x3362b18a7080df 0x77c0cc83a303a1) (w 0x1cc42b98153014a 0x114c48487a50e72 0x742052c7690f32 0x54c0ef83a3032e)) (q (w 0x1e9c3b1871d0ae6 0x104468087590ebe 0xfc06680a50916 0xb8c174826d056a) (w 0x23ec68940a584e2 0x22d417588c31136 0x223443680a5047e 0x5c00f827104da))) (q (q (w 0x233c037800307ba 0x141c202846507aa 0x7c136406f899a 0x2114205823f163e) (w 0xf742038932814b 0xece29a892c819b 0x13ac276864b00dd 0xd9467b8817099a)) (q (w 0x2174481886880df 0x29ec43646e790c6 0x23ec5c288328e4f 0x1ce6436873186b6) (w 0x1be0378d1b0e4d 0x1d5e208823b1211 0x159c3b1ca7910d9 0x13ac0378aab0ad2))))) (q (q (q (q (w 0x974308406f899a 0xed41dc82948ef3 0x24ca3d3c3450f4b 0x28de08285630ada) (w 0x9c253cc0131531 0x10f253dc0130036 0x226a255c4070956 0x158425588fb125a)) (q (w 0x205c46487f90ad6 0x29ec17482eb14de 0x139c0758ce50026 0x133428388cf0262) (w 0x12ae481889a85d7 0x22d451b84071889 0x10443cd4a998aba 0x1aa451b87670412))) (q (q (w 0xccc19b87bb04d6 0x13341e683a1074a 0xe5c2b78563036a 0x33c082871b0e2a) (w 0x2a6440b47bb807e 0x1334283803f019e 0xd9444682eb119e 0x1d646804a9980de)) (q (w 0x10cc47c8b78970b 0x133428384e900b2 0x33de1eb8452988b 0xca216fc2df0ecd) (w 0xa641384d0b840e 0x344e10583289a1f 0x347600e83db15a1 0x34742748a3712f1)))) (q (q (q (w 0x16442e84070816 0xd540c681890a6a 0x141c01f813110b2 0x33c0758801099a) (w 0x15e422d4859919e 0x345e3788d1692f3 0x14d426086430881 0x34861aa87a69a3f)) (q (w 0x348e43a8ba11171 0x10cc692c40b1a01 0x34a60618c549a4f 0xc8a695c30b1971) (w 0x349444c4d2d840e 0x6340c4853500b2 0x22cc40a887906aa 0x2a8e551885a9a4b))) (q (q (w 0x1d9c3ab875b1a01 0x1984463475784da 0x34be1ea88bd140a 0xb8413782c10d1d) (w 0x34c469788c89a63 0x1aa432f830d0ed6 0x10c43cf85430ac2 0x211458f840b019a)) (q (w 0x1334102820d040e 0x1f2438d84650aba 0x13ac2768329072e 0x233c2668507007e) (w 0x34d65ff85c69a67 0x344e65f8d131a65 0x101c20587950f3d 0x34cc3ca8a509a67)))))) (q (q (q (q (q (w 0x344c0374a51880e 0x31540f483cc9a27 0x2ad43b3826f0752 0xdba69bc71b0e2a) (w 0x1e7c2fe8d370746 0x150c2a286a918d2 0x42407b871b099a 0x17f61908207041a)) (q (w 0x232445e8af91279 0x31a435486df1a73 0x34da69dc705099a 0x240c45c4d379462) (w 0x34f6457880f1126 0x22c426185350b95 0x130e3fa88971026 0x22623facaf91a79))) (q (q (w 0x225e45988151206 0xf340f484c30fea 0x1aa430086df04ca 0x116c47d8bea8feb) (w 0x2be43748817116a 0x130e17484c29a7f 0x225c69fcd3f1a79 0xdbc0e283cd0986)) (q (w 0xe8c33e87f50d3e 0x34ec6238d370516 0x17f42b9844d08ba 0x133410682070642) (w 0x3dc0848af1020e 0xfc5e187d10f5a 0x17f638487050aba 0x1ad43758cad10f5)))) (q (q (q (w 0xf1c45e893d15f2 0x8dc12582b31192 0xc241868ab504d6 0x1c6c20583230e0a) (w 0x3dc08487130eb2 0xd2c43d48978aba 0x232469e8af90d6a 0x7a41e6839f127a)) (q (w 0x9c41358c55046e 0x1c6c184830d156a 0x225c19187090e0a 0x15740e180f70212) (w 0x2bc409885fd0f7a 0x139c01f80f70212 0x19fc134868e8bfb 0x11ac230828b087a))) (q (q (w 0x150c38685730f72 0x102c63486a90dea 0x1eb408384cd080e 0xc8427387df0fa2) (w 0x1aa4208879e84d3 0x13342b586f513c6 0x278e60b882a912f 0x305e40f839110dd)) (q (w 0x23ec656c3550319 0x34ee40b888d10f6 0x22641aa85350319 0x22cc43c881518ea) (w 0x3ac1348d3a9a7b 0xb843b34d419786 0x11ac32f4d4385ce 0x92c61382870d1e))))) (q (q (q (q (w 0x11ae3868d4304d6 0x309e2b585610f31 0x309c235830d0645 0x101c2058d01086a) (w 0x1f7c3e887c90e2a 0x42438987591786 0xb9416f443581ee 0x350421a8d3a85bf)) (q (w 0x139c2fe87bd01d6 0x20aa172c03f0262 0x20b221ac8af0b16 0x19842fa85d3070a) (w 0xe14417446b8d96 0xf54697843508d6 0x1d9c15988c90e12 0xf5c3cc86a90dca))) (q (q (w 0x1334203840b18d2 0x81c1028705020e 0x7141e645fd8642 0x34fc34f84c306de) (w 0x208a0e2c3a30fea 0x17c2261c8910b16 0x20ba3fac6610c86 0x130c3fa88b10b16)) (q (w 0x71610281c5086a 0x22ec5008d1f1131 0x19f40e288b3102a 0x11746238d370516) (w 0xc842fe8b1f089a 0x2bc42028107040e 0x1f4408480f70e2a 0x13a41ea803f1786)))) (q (q (q (w 0x1c2438284cd05ca 0x2ad414f8d36838b 0x311c191871b061a 0x2c7c226846708d2) (w 0x1d6457881c51a4e 0x3dc084803f0e26 0x71626682e509d2 0xf3422981cb0a99)) (q (w 0x315412581e90822 0x1974138826b050e 0x1a9418685e1156a 0x1f2438d8af10d42) (w 0x83401f87130eb2 0x8341ed83e10646 0x2f0c3828709038a 0x13a408480f7007e))) (q (q (w 0x1334467850705ca 0x197c6988766838b 0x1aa437086e50e1a 0x10c463483d70f32) (w 0x81c26684070866 0x19e4347429f8642 0x220a21acd430ece 0xa7c69d44c39042)) (q (w 0x3dc38a813101d6 0x2f0c3ef87c90212 0x141c17284e9007e 0x15360e284cd119e) (w 0x3ac2a68d271a75 0xfc38987590262 0xb9427480f70212 0x71426688cf0a0e))))))) (q (q (q (q (q (q (w 0x17f662288048a9b 0x1534410c3db1a75 0x3ac09882e509d2 0x233c2668507038a) (w 0x9b20e2cd1306ca 0x1d9c16f82b518aa 0x208427442e58e2a 0x208662a8d008a9b)) (q (w 0x6ea448ca9910d9 0xa6c0e5c3cd0396 0x2a660ef82191856 0x315406181cd0799) (w 0x6ea0e6c1df04e2 0x11a40e68ab5032e 0x2a646938b1f08be 0x1c6c0ef87590ea6))) (q (q (w 0x746378af10e26 0x7141b2889109d2 0xfc68980cf078e 0x73646784cd0a0e) (w 0xe8e1d183a90ecd 0x1c541d181df0799 0xba40cb8aa88753 0x13a41f083a9156a)) (q (w 0x1c6c0ef872b1122 0x8246378af10e2a 0xf1c0e283650036 0x141c01f8d13019e) (w 0x65e0e688cf099a 0x2a661e381c51121 0xea462a80970395 0x25e0ef80cf04e2)))) (q (q (q (w 0x25c17489d71041 0x2bc41cb87130eb2 0x252c00e83e118de 0x7340cb8a9909d2) (w 0x233c0678507007e 0xd9426687050e12 0x74204bc1c51a26 0x6d40d98a370916)) (q (w 0x21d44e688b8832f 0x31e469d41b390ca 0x1f7c38686f90dc2 0x10cc68e41cb872e) (w 0x17ec34741cd8816 0x113c22f8c470f72 0x1c040e68b1f089a 0xebc0cb84e90396))) (q (q (w 0xa24143829d062a 0x1df43a982191856 0x2bc41cb87150e36 0x4c4075801b18de) (w 0x1334283803f019e 0x1c9c5514197919e 0xea668c888c8397 0xebe1c5885910c5)) (q (w 0x15bc38987591a4a 0x3ac44683a9020a 0x141c01f80cf0262 0x65e0cb88cf099a) (w 0x73407581311a75 0x141c01f819709d2 0x65e46780cf099a 0x34f22fdc6e30df1))))) (q (q (q (q (w 0x1f7c3868407075e 0x31bc1cb856f146e 0xfc067813101d6 0x223446784cd0a0e) (w 0x297437b81ca875f 0xebe0cb83af020a 0x21f444388f919fd 0x1bde44188051112)) (q (w 0x21a44aa8d0910cd 0x15323bec3d510c6 0x233c0988197075e 0x344c0758365099a) (w 0x1fc204bc097038a 0xafc0e84197889a 0xadc0e841c5857a 0x7160e2826b0572))) (q (q (w 0x9aa15ccd2904dd 0x1aa215eca3105ca 0x1d8412542bf8dca 0xebe203840b08a6) (w 0x1194066879f19e1 0x241c27584ed041a 0x153620584cd0616 0x1fc64a082670879)) (q (w 0x1ee42b983a108c2 0x83463486a90a86 0x139c3d6830b099a 0x8e447f82c690b3) (w 0x1b9410b8ab5074a 0x13a435483d7019a 0x19ec2a6885918d2 0x1c6c26684070816)))) (q (q (q (w 0xc2c5a783970fa2 0x2c7a163c207041a 0x19ee27584ed08ca 0x33a242cc23f1269) (w 0x311c433c44d032e 0x81c163867b10b2 0x1c245a7893b041a 0x1eb4266830b0e0a)) (q (w 0x83413442c7872e 0xc8a134c30b0646 0x9a4274894b053e 0x1c54266830b0a9a) (w 0xe5c3ef87c90e36 0x83433d4269858e 0xe4444c429f920e 0x15360c58535120a))) (q (q (w 0x1fec1b189490ff9 0x22cc1c888288ffb 0x23e61c888329173 0x225c47fc88d1192) (w 0xb1c1cb871b0616 0x1334134829f020e 0x80441f4897841a 0x15340c385c517d6)) (q (w 0x17d2100c8b907a6 0x27aa482c6cb0dfa 0x8044828899125a 0x22e42a683d3030e) (w 0x173416d888d0ffa 0xda405386a90572 0x1a2c4f184350516 0xe5c3ef81310e1a)))))) (q (q (q (q (q (w 0x1c543a481ff0e5e 0xb1410b4187873e 0x1be434f86e30c02 0x311c11f8c8b030e) (w 0x117422f846708d2 0x13a41ea8b1f089a 0x8141068207112e 0xc2c18f814f0662)) (q (w 0xa7c08380eb058e 0xd940a4815104d2 0x61e1858323099a 0x806084820b120d) (w 0x1ee423083690fe1 0x1eb427385430ae6 0xadc1374269820e 0x85c11c8941053f))) (q (q (w 0x10cc1eb84530dca 0x1334103826909d2 0xc2c19184070616 0x1b8467b84e884d3) (w 0x31a43548269184e 0x9a620384cd0616 0xb1e1cb87ad10cd 0x1d9a053c2c3014d)) (q (w 0x8040c342c3856e 0x230c2e98904830f 0x1b7c69c88bd1192 0x1a3c19a870d0d52) (w 0xf54219843104de 0xa7433f8a3709d2 0x81410c8c2b050e 0xe5c3ef87d1099a)))) (q (q (q (w 0x1c6c3cf84070ea6 0x10d620581510292 0x9c42198a3709d1 0x6ec2a586a88a87) (w 0xf5c1368099066a 0xf2c44884e90866 0x1cac0a783c705d2 0x1c6c3cf87150e7e)) (q (w 0x101c21a85430816 0x141c0c3806f19ca 0x25c467814902a2 0x114a2a6c4cd06ca) (w 0xc441eb86a90dca 0xb8451b876709d2 0x1f7c38a854d0e1a 0x102c38d879f072e))) (q (q (w 0x339420384350a86 0x544283818700de 0xd9404b88cf0292 0xb9c38642e1899a) (w 0x10d42a182e105c6 0x1f7c0c3806f19ca 0x5241b28151072e 0x25c2838407119e)) (q (w 0x1b8463c42e1899a 0x10cc61883350d52 0x1e7c170856f09d2 0x1d4c0c3806f19ca) (w 0x5441b281490e36 0x25c283840b119e 0x28dc4a542e1899a 0x5440a4840705c2))))) (q (q (q (q (w 0x61c037836519ca 0x25c46784cd0a0e 0x1a3c3dd870c85c3 0x122458f865f09d2) (w 0x8fc6238bd1089a 0x1e4c266821904d6 0x1d4c1cb87df0f92 0xb9e0a881490e36)) (q (w 0x68462a81f30375 0x2c7c226844f1602 0x53c26687bb09d2 0x5440a487150e7e) (w 0x218c29a8a12886b 0x205c0c48b7906b6 0x28dc2fc80590bfa 0x141c0988c471602))) (q (q (w 0x52467280eb099a 0x1a3a2a1c8cf02a2 0x1c342a184810912 0x1f7c14e829b086a) (w 0xa240a48151072e 0x13342838ce505ce 0x1ee43544435919e 0xcd4623879f08a2)) (q (w 0xa2421a826b047e 0x3394266850705ce 0x5440a4871b072e 0xbb438642e7919e) (w 0xf1c448443585d2 0x133428381870a87 0x22322a6c097119e 0x13a42a686018e4e)))) (q (q (q (w 0x3154580844d163e 0x61c03782e7086a 0xe5c3ef84cd0a0e 0x233c0a883650292) (w 0x335a173c2e1012e 0x86414386f90cfa 0x8fc62a82df04d6 0x119c6238b010bf6)) (q (w 0x15bc2748b1f089a 0x1bc67282e70e02 0x1c542668507030e 0x1c6c3a983970fa2) (w 0x233c0a883650292 0xf32143c2e1012e 0x7ce42c81f30666 0x19e43b38311057d))) (q (q (w 0x82422981f30e1a 0x324c1358a8918aa 0x311c11f812f0b9e 0x7ce1cb87df0e2a) (w 0x226440a83b30fed 0x345440b42bf8262 0x13342838411080a 0xa1c0f982e7916a)) (q (w 0x1c240a4815105c2 0x1bc67287bb09d2 0xd944678507030e 0x21b2199c4cd012e) (w 0x22d415f83b38716 0x3ac46782bf911a 0x6dc0da80c28a9b 0xd6c68b886a836b)))))))) (q (q (q (q (q (q (q (w 0xd942fe88170312 0x61c03780eb0262 0x25c27488cf0a0e 0x17741388059099a) (w 0x1a3c2a681b509d2 0x122424583330e1a 0x1bc67281f30902 0x1f7c2668507030e)) (q (w 0x5241b28151072e 0xa1c1708097119e 0x311c33e812e836b 0x1792097c3970fa2) (w 0xc4419c826505ce 0x4bc2268a61156a 0x141c38483c905ba 0xb843e4871b099a))) (q (q (w 0x5441cb81b5050e 0x25c467814906ca 0x7ce1b486a8836f 0xecc44642dd8672) (w 0x10d40db82be85cf 0x61c03780eb036a 0xe5c3ef84cd0a0e 0x233c0a4836502a2)) (q (w 0x1be20dac2e1012e 0x33f413586e10bba 0x6de2838c47047e 0x177411c85fb0ecd) (w 0xafe138826f0412 0x1df4199c35b0311 0x20442ba88128793 0xafc02c83c9100e)))) (q (q (q (w 0x13940db84110dee 0x141c20281310a06 0x5440a4871501d6 0xf5430785d7119e) (w 0x1334672856f09d2 0x311c536812e836f 0xbbc47981ba825f 0x28f2101c2030132)) (q (w 0xb7c18885fb0dc6 0x2afc09784510406 0x15bc30784e9036e 0xa1c0da87050e02) (w 0x1bc672814f05c2 0x1cac2668507030e 0x1c543b987490e7e 0x25c46781510292))) (q (q (w 0xd9c0dd412f86ca 0x2fc16f83110672 0x311c580823f18aa 0x139c58f844d08d2) (w 0x150c27441b58e2a 0x61c037812f003a 0x133404b88cf0a0e 0x233c28381870c02)) (q (w 0x1db20dbc4cd012e 0x1aa43d186e3185a 0x15843cb84530eea 0x10f423081b7184e) (w 0x742748a7b080e 0x9b419a823f0472 0x1bc097801b0026 0x25c4678507030e))))) (q (q (q (q (w 0xbac43641b7899a 0x223439c88168407 0xd940db8203050f 0x7427481050262) (w 0x141c0c3806f025e 0x6de2668097119e 0x2a1c52c854506dd 0x34a170c68d0532)) (q (w 0x330c58389090e86 0x13a4203843d05c2 0x1802069c299099a 0x1cc437342e18406) (w 0x194c101888d102e 0x2a1434f80d305c2 0x15740db8cc714ba 0x8e419b823f066a))) (q (q (w 0x29ec082826d09d2 0x4bc009801d0036 0x544283818700de 0x25c4678131029e) (w 0x294204bc365099a 0x3341d7830f0516 0x332069c3d7099a 0xf5c01f80d30292)) (q (w 0x2214235888881a7 0x11ac43b412f9116 0x204a0c3c87510f2 0x32b440a880f08d6) (w 0x8e4097c12f030e 0x1aa437287670566 0x31a419087070e2a 0x157c27580eb019e)))) (q (q (q (w 0x9c4102820701a6 0xf541ee843304de 0x141c01f89450262 0x14dc26688cb119e) (w 0x139428185b1085e 0x2f0c55640d38e16 0xfc06984e909da 0x13342838407119e)) (q (w 0x61e65f80cc81a7 0x15945568bc309da 0x6de20384cd0abe 0x7ac17782b3025d) (w 0x34045788205040e 0x1dc43ac80eb0262 0xb7a097c0cf0e26 0x53c35481fd0dca))) (q (q (w 0x1d1c383812f0616 0x33438987150b7a 0xf54219843107ae 0x13a4067810918d2) (w 0x34c38581b709d6 0x233c283803f128a 0x10bc29b84cd1196 0x1c0c27285030b62)) (q (w 0x2c7c4228cae81a7 0xc3415a8756825f 0x804685832704da 0x2c7c422812f0416) (w 0x141c01f84e7197e 0x157c06988cf099a 0x714125412f8aca 0xc34190819f04d6)))))) (q (q (q (q (q (w 0xdb41b481d0833f 0x16ec0cf86a90f72 0x1d6438a873f15e2 0x22f20cfc0cf0e26) (w 0x1aa436f88c91832 0x122c3cf819f0616 0x33c38d855d119a 0x20820cfc507007e)) (q (w 0x1c54186832105be 0x7420dbc7130eb2 0x1ee41b683690b76 0x1e7c57881b70d52) (w 0x337a0dbc0cf0e36 0xc2c35487b906d2 0x122c0cf879f036e 0x2f0c38d8aad119a))) (q (q (w 0x4bc27680cf0212 0x141c01f89450abe 0x4be06988cf099a 0x67e4428d23101d) (w 0x6de43e87f51111 0x1fd40e2c3911045 0x1fdc1aa808883a3 0x140c5578a03102a)) (q (w 0x231a044c1310b62 0x67c0db81d183a2 0x315413882050112 0x139457881c303d6) (w 0x3ac01f84cd128a 0x1c1c3858109019e 0x226c3fa88c68113 0x67e10288c9117a)))) (q (q (q (w 0xf54044823f04d6 0x16f4383844d188e 0xfc0848b1f08be 0x13ac06780d30a0e) (w 0x4bc26684e9119e 0x2662044c365012e 0x2234419887b06aa 0x1c2c2668945102e)) (q (w 0x67c13641eb85b6 0x53c11f81fd017e 0x1c2c383808903d6 0x113422f8c470b7a) (w 0xf5438a8b1f0e92 0x13ac27480cf0212 0x141c01f8945025e 0x25c06988cf099a))) (q (q (w 0x22604b870306ca 0x72a05fc70b012d 0x15a42b380bf0112 0x117c2de40bf812e) (w 0x7345788b1f03c2 0x34e01f801d019e 0x21ac40a835b0319 0x10bc29b82e7155e)) (q (w 0x3ac2d8850309ca 0x1bc46781310e16 0x4be1b280970112 0x2c042de81f518a9) (w 0x67e58f844d08be 0x34c0cf8703025d 0x141c00e803f19ca 0x133446780cf09d2))))) (q (q (q (q (w 0x224037809706ca 0x2fec463406f817e 0x22640b883310f6 0x251449d80bf911a) (w 0xd9404b820d0e16 0x25c383806f099a 0x34e385860080df 0x25c381809700de)) (q (w 0x25e206818680df 0x4be3308cb51409 0xf5446488bd118e 0x133427584ed0aba) (w 0xf5c20680cc830f 0x142c0a68bc2833f 0x13341eb819f08a6 0x14d459f41cb81ee))) (q (q (w 0x16842cf81ca83d7 0x7f6374845a8397 0x30f42e386ff0962 0x1c2c45a42038b16) (w 0x1b2c33082030497 0x232445e88c71066 0x1bc2cb8187020e 0xb862c58902856b)) (q (w 0x142c175c03b1a09 0x167c2298bc3029a 0x9b2190c4cd0b42 0xb8450c4337806e) (w 0xcda1b3c5d70f7a 0xbae175850b007a 0x22d42cd859919e6 0x2324463883306ce)))) (q (q (q (w 0x41c08480f7102e 0x133415a820d18ba 0x2fa15ac06f06ca 0x61e0c38337820e) (w 0x3172025c04b03b1 0xd9415a8187066e 0xa601482a8830f 0x142a154c709030d)) (q (w 0x1e141cb8097029a 0xca4192820b061e 0x11942d08453099a 0x11fc513804a812f) (w 0x20fc610835502be 0x223451c881710f6 0x119404b88c90b2e 0x133427584ed1682))) (q (q (w 0x12c08388fe8097 0x61c03783650e0e 0x17c21d404b8552 0xaa61878396812f) (w 0x1ed419383e51776 0xad610684eb09da 0x121c2d08af10a15 0xc9c15a83e5061e)) (q (w 0xad610684cd09da 0x1aa432a830d0579 0x114c2e78bfd0a92 0x2bc42858487188e) (w 0x4241ed83e10642 0xbac15a8bc301ee 0x15ca15ec4cd041a 0x13a4542854118e2))))))) (q (q (q (q (q (q (w 0x2f0c38a87ad057a 0xad4083810901ee 0x61c025820d05d6 0x12e0378365099a) (w 0x311a0c3c14901ad 0xaf619e82b5847e 0x53c2d081cb0a16 0x72e07b830b099a)) (q (w 0x322c30282c50cf9 0x1aa4634879f047e 0x1144227854919da 0xc863e884cd0616) (w 0xcde40283610311 0x1e6c35483690f71 0xd8618589410c0a 0x10ec1b082670645))) (q (q (w 0x121c241848d058e 0xb1e3db830b0b46 0x22f41b0c6cb0be5 0x193c19182051192) (w 0x10bc2e6879f0bf2 0xc8467686a90d16 0xb1c228844f0a92 0x3dc38d8bc3020e)) (q (w 0x133418581cb07aa 0xcf413482b486cf 0x1334163814f0a16 0x1c545e181070616) (w 0x13a42a0819701ee 0x2f0c3d6810706ce 0x2f3c100806f16de 0x9a602584cd0616)))) (q (q (q (w 0x221215ac5050579 0x74445e41b7836e 0x99434788c9036e 0x19fc1918941040a) (w 0x1aa43dc828b06d2 0x7463e8830b0f36 0x181416287070cf9 0xad40e8823f1916)) (q (w 0xf5c22f84670e16 0x31c455684e907aa 0x1f44134859b0b32 0x41c07b8bc30e2a) (w 0x2f3c100806f16de 0x32e402584cd0616 0x21f2025c04b0616 0x746402888303d6))) (q (q (w 0x1c14132c701017d 0xd9402584cd13ee 0xa2e0a9850a84d3 0x114c39d84870b42) (w 0x4242668bc3000e 0x17c21c42b581ee 0x8fc30242bd881a 0x250415b82b8858f)) (q (w 0x81c04d82170472 0xc8c38787290616 0xb1c3cd86a90dc6 0x168421b870503fe) (w 0x121c241848f091a 0x159c273856b184e 0x1d1438a8bc313ee 0x2f3c5b780f70e1e))))) (q (q (q (q (w 0x26e10084cd0616 0x3dc38d87010641 0x2f3c5b78bc30402 0x168a0ffc4cd0616) (w 0x20ca190c7b70e06 0x85c159836786fe 0x1b8c1858323040e 0x1643cd83370d52)) (q (w 0x142c21d82c70262 0x121c241848d07d2 0x72c0ff8321089a 0x1e2404d84e90e0a) (w 0x2dbc07580f71786 0x27dc18f806f06ca 0x2f3c10083310096 0x32e413484cd0616))) (q (q (w 0x1dea025c2690616 0x26e28589b70866 0x72e1f4839701aa 0x7fe4068c0b1025) (w 0x15cc0dc83cb0c01 0x16cc13887770f56 0x5c00c831506d6 0x1e0c0e58003003e)) (q (w 0x1da422987530ebe 0x13b42328b410f2a 0x34020e5c4cd09d6 0x1cec00f80170eba) (w 0x17fc06a815315e2 0x121c24685a10a16 0x133427686a50396 0x54e3a9853881ab)))) (q (q (q (w 0xfa42438483012d 0xbac0a987870f2a 0x119406a80050002 0x133427584ed1682) (w 0x25e025806f06ca 0x3560ca814701ad 0x8ec17181990371 0x64680826d04e2)) (q (w 0x3541cb801f002e 0x1d7c3d785a303be 0x1e543ba845319ea 0xd444ea401988ca) (w 0xe4c57c881710f6 0x231a0cac93d01af 0x65445e40d781ae 0x142c43688c90262))) (q (q (w 0xd942ae8019090e 0x1bc5a080970096 0x6626684eb09da 0x30c41f487870ea5) (w 0x142c01b803d0876 0x25e00084870906 0x17c618803d0a15 0x1e543c28753081a)) (q (w 0x18020cac001012e 0x13ac23281950032 0x1bc02584ed1682 0x16cc2754019899a) (w 0x1bc00c84cd0333 0x142c2098ce28033 0xbac15e814d1856 0x1e3407a8105146e)))))) (q (q (w 0x1e543ba8cf50ea6 0x29c42b684e7099a 0x72e43685a10a82 0x21ec41f815f01ad) (w 0x72c38488bd102e 0x3a06bc55d10da 0x65449941cb82c6 0x23aa0efc59f0b42)) (w 0x22d4463889b11f6 0x3d40ef83d7102e 0x165c00e84cd14e2 0x403))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(12,3407751853978984456186314101170196),(16,62871669684270893469147278),(20,98967322140813),(37,6198574430962116370473),(45,6198574430962116272153),(55,6198574434810541547561),(62,7969822201690033627269),(63,65289853509024612403519621),(68,869256304357769240),(72,7379454324941129851014),(73,900812294652559497),(74,954862087519273109),(75,141574081916102050948813710697742912004103),(77,220023592028802321177000059001117675908672066603237380),(78,7674638263315883761806),(81,1013428677844263113),(82,141574580478012516496840492885108947304454),(83,9961593115210722435078),(91,6789194545579406041221),(92,113260906021007),(95,504438346261692440),(96,55528894341140),(100,1013428677307343007),(102,1825632291587963895034968969199622),(105,8322293812),(106,26297162067843298661400595),(107,1550978284673106199618128973069636828207562274322730123285),(109,108312298430598),(115,116010960257179),(116,968373436022988947),(138,7969822195093232361605),(147,117110136283270),(149,1071984270166769830),(151,76473450452714097404715028),(153,382823562593116179),(154,247715573369307155),(169,1000285776880560203029144551428),(173,65289927318509556509859976),(195,26297162090371741957390355),(202,141574081916109480100317377962121032441863),(203,12839492374438441771036),(204,436901396362182676),(205,65289853472986468395065491),(206,10404369016175280226331),(207,27204041057644087159070738),(209,959367336615452819),(213,86871888846994),(217,8412584553919000526900),(218,5223161705669193556833985822880497275067280298415485551165444),(219,626456904327851912151236673600),(224,67405731727066671241920652),(226,1139520669840113692),(229,824242854582960260),(230,1159757182711809136869281867479920290063073286),(232,72845971850894044662595608),(233,1013430876867518665),(239,1159774879056708001371774965340214689672609796),(245,1085491220154228889),(249,441397847687389234),(254,139105066926284),(255,549711876258948956898911322136),(256,11048808673850192669985000842459890673348614646952413339254805),(257,76473561187230533231034525),(266,722988418740655753939327975428),(267,16617114660564635238629881849370001412),(270,70124486732196270763475077),(272,7859141737249454235781),(288,463926292795170823),(293,1835073),(306,562985141417508888),(323,45338260334705107318046744),(325,5638725296167562123506259887013894),(326,220455974060076),(335,3837206519949386104840),(338,76171219038349435975893196),(340,1842001388075270148),(346,15786408082237463954542165518253727750),(348,9500652770468108066127486679072313332726499426308),(349,3837386668333064380454),(351,65799321350075849110357497632604364808),(353,1783460090947706924),(355,4058752127206894788649),(366,3615931166055800913958),(367,1783457341564592145),(368,9335137992515777699993),(370,141569428867573553478963633728785825710084),(371,16979066932),(373,3837314625581896466439),(380,8892267488468435869836),(381,106115355779241),(383,106115355779217),(396,9003002018649833898131),(409,7121258448107148050568),(416,855785096552431766),(417,609136019573626447386241253544),(420,8523251547150365401238),(432,9335097462319832662180),(434,756661917842055193),(435,12953436188),(444,9076897086833086128283),(445,3732342222062484225537392679395396),(447,12953436317),(450,16979968157),(459,224851335888900),(461,138004615659676),(465,1783461190794838047),(468,4295393308),(473,16980123700),(475,106115691282591),(478,495453140528439366),(497,30528587061574419704127508),(499,25390246441303524251942918),(530,8191327264457945694343),(553,224306412503116),(578,468430992672694351),(597,1085491220019617864),(609,9335047902374241239068),(625,981902380739747991),(636,990910679573102740),(640,9335115471769868869780),(652,999917878962077846),(655,1013428127551529110),(677,1270082716897075218),(683,7933050317332106633369),(730,3579096240098713477140),(737,8302034753247350694033),(744,213861857525859),(760,1062977070777794724),(763,131401304367238),(765,68726725247035),(768,8322023476),(775,563007134804648013),(777,9335137994715271078064),(787,16107995241),(805,1572989),(823,76473782561672415315329197),(824,76473782561672415852331212),(829,247613700556333164107648778244),(855,1022418282630906004),(857,139104060407987),(864,711654505246302225),(886,74357940935341591244529842),(891,4016402432051002484603970919071768),(903,213856219611140),(904,292764214899236889),(905,216055242866692),(906,218254266122244),(907,3726656680787848798228),(908,213858904293420),(909,222652312633348),(910,3318039),(911,959366236768223379),(912,3984965149814021595204),(914,3252489),(915,12953026612),(922,3252501),(926,833250047998459944),(929,3350811),(934,3219749),(935,3252517),(936,3285285),(938,3350821),(941,3252519),(944,3350823),(945,106111194005532),(946,14757656497436332810258),(947,217707194990636),(948,213861052039244),(949,222105241501740),(951,33852284393686771224117264),(954,216060075294796),(956,74357498236005667501957255),(959,3350847),(960,9335137989218249908424),(962,30226466255621554296102916),(963,3318085),(965,3187015),(967,30830929165428868883472390),(968,3285319),(970,222657145061452),(971,218259904036963),(972,217709342736460),(973,224307217989731),(974,216060880781411),(975,222108194734179),(976,815198266093412373),(978,106115691372716),(979,74356059178275094828253334),(988,1837536825943212090),(990,468429891147571241),(991,1955562061586669551620),(992,1955562061588078952454),(993,37480832969667857997201445),(995,2990405),(999,8892362091552025682056),(1001,604183654732200676539210301577),(1002,8892362091551219982469),(1003,391848905400533023),(1004,8560329705973257527462),(1005,8560329705973257527465),(1006,5132046386041928847735396098187420),(1014,1751952487889862727),(1018,9335137994714801275044),(1036,7822122094977765023765),(1042,954848886466691097),(1058,30225949715258441121996806),(1098,126457260343401),(1119,131956831232073),(1125,463922444504809545),(1127,51682885672982),(1128,46732935602201),(1129,1071984270166614182),(1130,391843406298685460),(1131,999917878961578119),(1132,51682885394454),(1133,391847256133115935),(1134,7969952822025367494789),(1135,29140413816857),(1136,981885336094474395),(1137,8744567407048492089396),(1138,1139546511787262172),(1139,84122639433780),(1140,8302025742199402438809),(1142,3837314627233714348040),(1143,73753182891143743537709225),(1144,833201119059836952),(1146,8523368657784919367830),(1147,73752777004220180550230217),(1148,16980123676),(1149,119307280056392),(1150,6825997952931338715164),(1152,8117540287063462060180),(1153,1085491220020011161),(1155,30240126828564),(1156,3320765255823988736044),(1157,990910129817165977),(1158,7010591510957722353799),(1159,468429891147554852),(1160,7010591510958125162646),(1161,8302007728899599098006),(1162,65289927187904617560326279),(1163,1139534415481462938),(1164,46733808017428),(1165,105015575634078),(1166,131407076188334),(1167,8892402627796627202245),(1168,1013428677374435525),(1169,9335137996364538290345),(1170,968358042658717828),(1171,118207768879236),(1172,100615582834820),(1173,84122774044726),(1175,8560320698775009566884),(1176,5570469908),(1179,623995533130310267332200071364),(1180,16980025518),(1181,3691421732),(1182,1966145),(1183,76473561146694288360972484),(1184,34088551882790),(1185,76473634987712128990462130),(1186,436895898602479645),(1187,8412616123095850721344),(1188,869295894964723869),(1189,454914145604223049),(1190,810733700538114069),(1191,76171219038349435975631020),(1192,3726571104149598183449),(1193,184665178586136593),(1194,8412616116498780954676),(1195,1040433780048076967),(1196,4058752127206357917734),(1197,3837251568591855493145),(1198,12953493678),(1199,9335097462319832473764),(1200,30240126844950),(1201,8560320698775009263749),(1202,238708374114467845),(1203,3726571094801937383449),(1204,8449599696438547423365),(1205,1139528917520195737),(1206,972878684850667541),(1207,8191327264458348617881),(1208,8301940157860812103828),(1209,990910679572062229),(1210,9002984003701568995476),(1211,382851052867067933),(1212,1139534415615606988),(1213,6715317451105014849557),(1214,562996688168656916),(1215,70428415521770479946375336),(1216,963857191877664901),(1217,74357239914028594649227462),(1218,8523409192380991725769),(1219,9076770979995400183955),(1220,972895730301067411),(1221,2515256504055548257719871319736324),(1222,9076694401758298259591),(1223,131957435981998),(1224,3837386689776091471910),(1225,8781695141208258961583),(1226,972878685790216327),(1227,73752444818694071368491141),(1228,869295895434625181),(1229,132504104607901),(1230,1085473625417900189),(1231,1013430876934611145),(1232,1139534415280054473),(1233,1085491220154351823),(1234,1013428677844271263),(1235,1085491219751690447),(1236,1013431976647655581),(1237,1013430327178879133),(1238,4612154448320213319716),(1239,972878684850667653),(1240,869299194036609191),(1241,3837386685925653004295),(1242,9076811516241478590614),(1243,463918595878494230),(1244,968391031027835033),(1245,887266306565939208),(1246,1067476821510652109),(1247,8302021240249378193558),(1248,72846230177428602139115695),(1249,8892371100950437871782),(1250,3837283095438514528273),(1251,132504104640689),(1252,609131788111892360949530804359),(1253,106115691372725),(1254,132504104657077),(1255,8449437547608159715461),(1256,9076874545743393079471),(1257,9334867736952293867574),(1260,9002839869819446468756),(1261,963870386419851397),(1262,9076897086833086128306),(1263,8191210148874717225110),(1264,869295895434616982),(1266,3837386685926861209608),(1267,7859218307238809895077),(1268,65289853477490068022427795),(1270,8855391997672062066729),(1271,869295894964830367),(1272,562997787881611284),(1273,1139534415213011092),(1274,16980123822),(1275,562996688168853533),(1276,138550546129052),(1277,9076870068535266418886),(1278,73752444949314401467441285),(1279,1576312652513779742),(1280,16913399873),(1282,9335115476717939490980),(1283,2064497),(1284,9298185943824139460677),(1285,7896021713497137275014),(1286,125355601207437),(1287,391848905400434719),(1288,72846082639502610793832584),(1290,14647138180724011745284),(1291,1824010081726464031),(1292,125357748035653),(1293,9334876759545986883717),(1294,15302459497),(1295,2064449),(1296,8892344075504718643407),(1297,66498890031610683836121220),(1298,869295895434625199),(1299,1139516820946346129),(1300,9003002017000365129797),(1301,3136320334185749331972),(1302,3726656680789190877209),(1303,4169432588350818648072),(1305,34088551628819),(1306,37936708091909),(1307,28110661603829374198628358),(1308,106115690315806),(1309,391851654649405465),(1311,743169262042349609),(1312,887303695062114436),(1313,1026932878649893029),(1314,3837386691973973729321),(1315,65289669037080275546341511),(1316,1139528917520589001),(1317,3726625152843020312601),(1318,247725470047715335),(1319,121501739794452),(1320,20605062398482065430604813622852403250),(1321,328785314934104086),(1322,279253416822431769),(1323,9003002018649834405909),(1325,1026930672377962578),(1327,1040453574143418569),(1329,3837386676580274069545),(1330,118209782145156),(1331,30239858483222),(1332,126459138875433),(1333,468430992672219143),(1335,16980025372),(1336,12147720220),(1337,756688307261988949),(1338,486445941273698340),(1339,3689740674640413638676),(1340,468396903785209861),(1342,1482849),(1343,2064481),(1344,11732683208822041722910),(1345,486445941273698372),(1346,468429892825489444),(1348,3837377684775725842509),(1349,56631627014151),(1350,9003002018100078477460),(1351,3837283095438648746009),(1352,4612154448318535409700),(1353,108312969494662),(1354,3837359656632179695633),(1355,74357461157846294518423702),(1357,8412417914134711181333),(1358,1040449725718405270),(1359,7932969250889076744342),(1360,17282032998601409581726821136954605572),(1362,184661330094096391),(1363,132504104681649),(1365,1572961),(1366,1837521980522930254),(1367,16913006689),(1368,106114751266832),(1369,247725469846462489),(1371,74357830281905344559374511),(1372,7969961829224622252167),(1373,50583642480708),(1374,4612172464368527310884),(1376,468430992873914404),(1377,3837386668332527419400),(1378,463926292258414633),(1379,72846304000439192561197192),(1380,604183655912936430039030988932),(1381,463926291520200745),(1382,9076883578782177681577),(1383,981902929958609095),(1384,17282032998587809092419628023616159748),(1385,70125667467949770584162437),(1386,609136625549358428175966994566),(1387,8560262142083443769477),(1388,574473094970082798742581878982),(1389,73752444949314404689027219),(1390,65289669010057028514799751),(1391,8191327264457543311495),(1392,8523395679932774531204),(1393,562996688168656921),(1394,3837386691975651647561),(1395,4612154448320548937801),(1396,1067478469435760772),(1397,9335137998565105016989),(1398,463901001544548359),(1399,9002839869819446263845),(1400,16321605477540953080250372),(1401,1035950524204638342),(1402,68917073743743068622331969),(1403,9335065929974743072916),(1404,1139548160853319900),(1405,2408769074122888558802038028300305586097094788),(1406,1139543209829400759),(1407,7969961819877565210772),(1409,563017030409355341),(1410,3837377677628094857224),(1411,8275532634131037903363990971015174),(1412,1085491219885859022),(1413,8892375604549595537584),(1414,1067410293070250052),(1415,905307647540011140),(1416,1035950523265114246),(1417,609136020532996765652469596294),(1418,7969822189595405721735),(1419,423386199433338911),(1420,454892702778163205),(1421,972878684850651271),(1422,604184865318294815096062640276),(1423,30225949719762040749342724),(1424,4624916815565338378304592417194137),(1425,9003002020299101733012),(1426,73753367372096930460377261),(1427,9003074085041173471396),(1428,9076770979996407218326),(1429,1085498367919128657),(1430,463922444504735766),(1431,8301994201055266668677),(1432,1842020078028251140),(1433,232759931426677612220204130308),(1434,1031445275377049801),(1435,8449622216635707965641),(1436,9003024538847128756372),(1437,1035925232349929606),(1438,8892393620598513279152),(1439,1085491220154351817),(1440,52232909922324),(1441,391858252256043033),(1442,9003002018649834406021),(1443,238708374383042582),(1444,8117540287063193264261),(1445,1085491220154384529),(1446,74357719601440902302261449),(1447,46732801359901),(1448,70126147096801536703266948),(1449,123709958094929),(1450,8449581680390569533588),(1451,9335065929974743187604),(1452,1013431976446255249),(1453,279253417023758361),(1454,9002984002601856114836),(1455,106115221553215),(1456,9076798002144061571207),(1457,76473561187228334476247204),(1458,9076770979996205637767),(1459,328780366661992465),(1460,70124818773587398310961287),(1461,72846340893922941463986312),(1462,549493036112338997),(1463,3691421716),(1464,8892393620597372362921),(1465,8449599694788474871961),(1466,8560158546096129646756),(1467,8191327264457945718919),(1469,1031441426146336915),(1470,9003056070092773687460),(1471,74357129233564152391417988),(1472,1139544861982818515),(1473,1139529467276435661),(1474,970576426634427123838486642694),(1475,40546078795680418987359757708767182996),(1476,8892362086054467592393),(1477,8892393620597305114799),(1478,1049465172316979241),(1479,534855084371945943980223701127),(1480,83016819294246),(1481,752158315597078536),(1482,9076798003793396162710),(1483,9003074085041039106244),(1484,72846340934460285912645768),(1485,7969898764532966408327),(1486,7969898764534979698823),(1487,7932955736241568268438),(1488,1139543209829392537),(1489,9335065929974743187652),(1490,8523224525002509721750),(1491,7859141737249454194841),(1492,7969880750134456926341),(1493,8449437548707872800916),(1494,7969898764534040174742),(1495,8301940157860812103830),(1496,1031424932129874068),(1497,423386197419933718),(1498,8892371076208741654664),(1499,8523251547150365376678),(1500,589329584920792349826102902918),(1502,887308094182588581),(1503,727940178971584252433408524294),(1504,1040457421293019305),(1505,1842018980395655174),(1506,123709689569481),(1507,423386197889835030),(1508,238707824627228694),(1509,7859218300091782865044),(1510,230282539526636931447653588998),(1511,391858251249369095),(1513,3837377684775725768740),(1514,29139474292761),(1515,139100368142364),(1516,1031442526463664276),(1517,1067469673342738564),(1518,7859218300092588302489),(1519,130618134431408136),(1520,40878466961410820634091620507504132230),(1521,824251650810216583),(1522,1085491219550249117),(1523,554661822953447988318941921428),(1524,7969898756286629200020),(1525,123709823844559),(1526,1085491220020109513),(1527,7969862727489610219653),(1528,8892393620598848618670),(1529,954875284611965093),(1530,9335137996365679403184),(1531,1085491220154351761),(1532,1085491220020134093),(1535,132506252427473),(1536,463926291520102436),(1537,3837386660635610390535),(1538,1013430876934578321),(1539,995412079304810661),(1540,463918595274121235),(1542,4949484888639168088682494141178004),(1543,4058752127208975425609),(1544,391843405828882440),(1545,2064624),(1546,8892344075504718618825),(1547,1139510765578272796),(1549,11275149413),(1550,1966177),(1551,17115717215089039464917264092310323204),(1552,3542202753600092471326),(1553,20771215885574268217015515326938398724),(1554,47832447107091),(1555,1783494178157273166),(1556,15717068780756244143063044),(1557,10773348927599706152964),(1559,7969961814929628668051),(1560,722988418703555085364703068164),(1561,8301994201055266766984),(1562,138551418560681),(1563,1135013221721637033),(1564,117658348167263),(1565,26296165952668867930267652),(1566,1085491220154261661),(1567,7121267464103569645718),(1568,1139534415213011140),(1569,8523409190731656716435),(1571,30830486416546749686530052),(1572,123709689569425),(1573,391848903789715464),(1574,30829305680793252013326340),(1575,201761591705604),(1576,1071983720276615337),(1577,8892402627796626940069),(1578,21761550277852453192908804),(1579,4058752127205888016406),(1580,4058752127205888040982),(1581,999917878961954963),(1582,55528894308372),(1583,454892702778335252),(1584,8560118009301034123397),(1585,1013430876867526809),(1586,71939646596761015184359593),(1587,7969898769482647806085),(1588,247617931981227831982626873365),(1589,391848903789715476),(1590,8560329705974398263431),(1592,1783478785128718412),(1593,8449433044008532385925),(1594,16913006705),(1595,222854899623056136557652131844),(1597,990909029500002437),(1598,66498890031625530464845957),(1599,7859137233649826865285),(1600,391847256133115929),(1601,963883583378350217),(1602,3837377660034230853640),(1603,74356870835014338048475289),(1604,972878684850643080),(1605,463904850171043881),(1606,81915763957782),(1607,139625333820366856),(1608,382835107062530056),(1609,3837386668332997222408),(1610,454893802491289620),(1611,3210048751038498021398),(1612,604186074354943536044875022504),(1613,423386199232012307),(1614,959350843269759108),(1615,1013431976244936861),(1616,9335065929974877429893),(1617,68009493773203470409785497),(1618,7010586999661312336025),(1619,83015275585556),(1620,3837251556495415607321),(1621,31131795439656287464644612),(1622,7969862735186191630484),(1624,31435871762645741338026025),(1625,4132570614954423861292),(1627,46733808017433),(1628,55528894382121),(1629,1035941177416278159),(1630,454910297112125460),(1632,454910296507981849),(1633,563005484866117705),(1634,2109625644049131898388847865774084),(1635,3837377684775725506565),(1636,3837283095438514528281),(1637,143617668984422448746939432964),(1638,963883583378350231),(1639,869295345208991903),(1640,391843405828792327),(1641,1842011282874712068),(1642,8892402629996791070865),(1644,3837283095438648746001),(1645,468430991934283783),(1646,65289853400911829846261893),(1648,391835709247488007),(1649,807168341448865030987638505513),(1651,427889798859579414),(1653,123616465476733266517180420),(1654,1010189298707624892906248667140),(1655,6789226075724599967846),(1658,37480242601799905253621788),(1660,4888635183343634662821144357437576),(1661,99153301179130184334887164600274270792788985230223635844367024132),(1663,72846304040972138493558980),(1664,727940178934492589958258294790),(1665,12953493532),(1667,16980025408),(1669,29140078370836),(1670,869294239589277717),(1671,4021858607171692167176),(1672,563003835732869170),(1676,12952436764),(1677,7121006210239768723476),(1679,72846230253987597116801177),(1680,74356059173768746019004566),(1685,55529028624425),(1686,29140413947945),(1689,30226798351064124178899015),(1690,1085491220154384602),(1693,45340178904179563020337176),(1697,1783487578738401321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1970206,get4 s1970206 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1970206 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33c3a9875f0135 0x285c0ca87850137 0x167c2d0801d03be 0x116c24d86928477) (w 0x198432184c11a3e 0x22d4463889b0af2 0x11741eb8817117a 0x232426682010476)) (q (w 0x13a4436870907aa 0x80626688c901ae 0x133457881cd0a15 0x226c17581cd803a) (w 0xd445d581eb040a 0x205c43d88b5118e 0x29c407a80eb099a 0x622134c8bd10da))) (q (q (w 0xd440af8bab147e 0xaf640b887b107e 0x13a4100870904d1 0x23242cb84cd01ae) (w 0x73206bc8c905ce 0xf5c0ca87950136 0x743c284cd003a 0x80610282ea8137)) (q (w 0x9a641781eb1045 0x28da171c6bd0bd9 0x2bbc175431581ea 0x1bc1b280d68643) (w 0x12c06980190096 0xc4c066878e8033 0x283c3eb850b047e 0x336266814f0b42)))) (q (q (q (w 0x34e0ef831301a9 0xc1ee80a50829 0x33d43ba80d30f1a 0x53c2d0850b032a) (w 0x13ac27684651682 0x18dc2f640a5899a 0x174c06ac66101a7 0x1b3c45e88c3118e)) (q (w 0x123416380d78e12 0xcde6108313890e 0xcda1b4c1491465 0x5c136433787aa) (w 0xdae6128397003e 0x2d0443683371a0d 0x133427584ed08ca 0x311a052c8c9014a))) (q (q (w 0x29c219bc01d033e 0x21b419b84e9062a 0x283c1b4823d047e 0x13340a7850b074e) (w 0x167c2d080a505ce 0xec618436d9192 0x142a1d7c23d06df 0x1c4c0a8823d06de)) (q (w 0x12c436436f8e9a 0x1e2c11f84148793 0x1d543c183af06d6 0xf2e2278ced07d2) (w 0x174c38480d5118d 0xf2c4db88c3117a 0xf5436784cd0a0a 0x2ac49c40d5803a))))) (q (q (q (q (w 0xce43fc839f03b2 0x180c61886a500d2 0x1d2c41f80d7047e 0x33c0a8870f163e) (w 0x113c06a850b0262 0x12c0378597099a 0x105206ac01d07aa 0x142c11f8c2107ae)) (q (w 0x1e440028149184a 0x168c3d787b306de 0x12c03784cd01aa 0x14dc0c540d5803a) (w 0xc4c06a40d7901a 0x641b680a507aa 0x3561e4806f0096 0x121c610856d14e1))) (q (q (w 0x41453743138a82 0x15042d187af06de 0x13a4189850b019e 0x104e05284cd06da) (w 0x205c45a84ab118d 0x104c24184370e12 0x354274855d0626 0x12c00c836d099a)) (q (w 0x23241e4836500de 0x34e2e980d281ab 0x299c16f82970edd 0xebc67183110e9e) (w 0xcdc0cf8bcf05d6 0x74266836f0f1a 0xc443a78d428627 0x1e345e783af19c6)))) (q (q (q (w 0x13341b78337033e 0x3541734365803a 0xebe131804b0de2 0x6da1e4c3110d51) (w 0xcd413582050716 0x104e0f58868836f 0x1aa216ec31105b9 0xb743dc82df036e)) (q (w 0xe5c3788c3118aa 0x6de387874b0e2a 0x7d462a82ef04e1 0x152c14482190376) (w 0x8e419a86a90f72 0x1d041cb86f1036e 0x1c1c387874b000e 0x114c28583d708d2))) (q (q (w 0x30a41cb83370f36 0xebc2cc859b0b3a 0x1dc427383d500de 0x1bc400c801d06de) (w 0x1334131805b0096 0x142c1b28312836f 0x12c26681b702a2 0x16642cd86f10032)) (q (w 0x6de131806f075e 0x1dfc0ddca810d51 0x8663c687930f3a 0xf5c69981f314a1) (w 0x142c11c8219082a 0x5240688c2506d2 0x133443681b7000a 0x167437880190096)))))) (q (q (q (q (q (w 0x1bc1d785990b36 0xb1419c41b784c6 0xb1c301867d0d4a 0x29c15c41f3847e) (w 0x7cc28281b5067e 0x11a462a81f50e0e 0x1674229845f07ae 0x1bc1d785990b36)) (q (w 0x1cb41b587d11852 0x1d2c61884cd06de 0x16c61289b30e1e 0x6400e823f0096) (w 0x29e0db82630de2 0x133405385b309d1 0x664131806f075e 0x98c03783af099a))) (q (q (w 0xda2053c3af0e16 0xe5c11c80d10376 0x6d63bf801d06d6 0x1d920dbc0a714fd) (w 0x1f24354865b0bf6 0x1d543a882970ba2 0xf4618826f0e96 0x14206805f0a16)) (q (w 0x54c354405f85d6 0xfa43c187870ba2 0xbac002801d00be 0x17c2a4809a80bf) (w 0x16c26680970e02 0x98c00c804b00de 0x10cc550405f89ce 0x33c068850b0d52)))) (q (q (q (w 0x12c02d84cd039a 0x1aa20a9c01d04c6 0xfa406887830ba2 0x26c2a481531846) (w 0x16c025806f099a 0x17c00e82630032 0x54e0678af08137 0x1bc02f809b19ce)) (q (w 0x1334131805b003a 0xf401b8c3080bf 0x30ac67180378a16 0x1054285409b85d6) (w 0x1d343c8809b02a6 0xf5c2d187af0f66 0x133402f844d089e 0x98c025806f00b6))) (q (q (w 0xd6c401405f803a 0x104c42e41bb869a 0x25740e6c8631002 0x1c646a182b30dee) (w 0x1d2c3a782970bf6 0xec0208c3104de 0xbac0a6850b080a 0x315416f80c283e7)) (q (w 0x73c56887150bf6 0x992061c0cf038e 0x30c285833701ea 0xf5c233846903e6) (w 0x16842cf823b08be 0xf54273801d00be 0x640378597099a 0x98c02d804b036e))))) (q (q (q (q (w 0x1d44243803680bf 0x42c39987370ed2 0x3082000c0050002 0xde0a9850b090e) (w 0x1dd438e84870515 0x6c68087590ebe 0x401b80030026 0x30a40688d108007)) (q (w 0x4c00d8d00806f 0x309c3ad8797006e 0x15ac00080030b42 0x17c274856f0a82) (w 0x16c02584cd0032 0x60db826300de 0x654285840d0795 0x12c03784cd02a2))) (q (q (w 0x14ec5fb400384c6 0xccc009c8130fc2 0x139428180d7111a 0x164034870110da) (w 0x16c09883351862 0x1bc21785970096 0xa74687403784c6 0x30c411c876b0df2)) (q (w 0xc4401b850b108a 0x114c3a585490d52 0x1c3c38d8b1f0f36 0x12c0378003072e) (w 0x21b201bc4cd04c6 0x35c44680130666 0x23b402c80690e02 0x142c58f8131085e)))) (q (q (q (w 0x3d401b8487012e 0x12c266850309ca 0x98c037859700b6 0x139c00081b701d6) (w 0x1c0432d4013803a 0x1f141d882890df2 0x1aa43cd87970efe 0xda411c8c210a92)) (q (w 0xc61480d1184a 0x4c61d850b090e 0x16c025806f099a 0x139c00081b704c6) (w 0xe05388c9003a 0x1e743c8809b0369 0x1ebc3d987b70e9a 0x3a009c01d0b46))) (q (q (w 0xf5c009403782ae 0x1334001844d089e 0x6dc131804b00de 0x3d41d440038002) (w 0x1bc025801d03be 0x4e266800304c6 0x1a2c2e98639126d 0x1bdc443887d0da6)) (q (w 0x340a00ec85b110a 0x167c2d0831301ea 0x4c22e83d7003a 0x53c285840500de) (w 0xf5426680010006 0x16c02580a7036e 0x1c041b6401384c6 0x403781b70006))))))) (q (q (q (q (q (q (w 0x21b2001c2630096 0x98c02580030026 0x30842b588c88007 0x29c131806f0a82) (w 0x133400184e9036e 0x12c2b782868027 0x10dc27481b700b6 0x142c09884830006)) (q (w 0x98c0378013090e 0x4e05388c9099a 0xea200ec6e30791 0x12c009836d0ade) (w 0x400184e9036e 0x6131806f099a 0x6cc1e982db0579 0x98c02d81bb0096))) (q (q (w 0x223438080eb1472 0xe131804b10da 0x23ec44d8c671255 0x4e44688171a76) (w 0x8ec1eb8701039a 0x165c02d804b0006 0x6dc075826300de 0xea4266856f09d2)) (q (w 0x23ea001c2630096 0xccc0c98131136e 0x205c446886d06b6 0x1c3c3a58c3100b2) (w 0x8fc61289b314f2 0x16c02584cd0006 0x6dc00080eb04c6 0x4c44db88988007)))) (q (q (q (w 0x1640c981890a6a 0x26cc387874b1862 0x8fc1ad8c2514f2 0x21ac40a888b1166) (w 0x40db80030032 0x16c02584cd01d6 0x346a000c0a704c6 0x444682630096)) (q (w 0x640cc80a48007 0x12c03784cd0006 0x1c14000c00104c6 0xc55780d48007) (w 0x98c0538001078e 0x200420989548003 0x252c07580128007 0x22d426684e90006))) (q (q (w 0x42eb87030e02 0x16c025806f0b2e 0x4e26684eb04c6 0x218c44183891051) (w 0x4c2b782648033 0x4e382826300b6 0x15240da85d90df1 0x8fc3c78b070b3e)) (q (w 0x13ac3078005184a 0x400984e91296 0x98c0378487099a 0x824161826e80bf) (w 0xbac01d8311067e 0x30a439a8bcf047a 0x30ec285805f0216 0x133427584e907ca))))) (q (q (q (q (w 0x4c131805b0096 0xeac610405f8002 0x82454840979212 0x121c3c783db012e) (w 0xda42858239047e 0x13340028149184a 0x159c00080130c1e 0x16131806f0a82)) (q (w 0x9a204bc1d11111 0xc04b81ff0712 0x165c28184e50e02 0x159c2ae801900de) (w 0x98c02d804b0bae 0x6600083db00be 0x400c89ad00bd 0x142c3f68732812f))) (q (q (w 0x25c00d8c3b0216 0x1504002801909da 0x12c03784cd00be 0x4c307826300b6) (w 0x8e413540058002 0x196400e82e50ece 0xbac55e87150bb2 0x218c19988828033)) (q (w 0xc199888c80bf 0x1be2001c81700be 0x183c2ee87990a92 0x41400c871500de) (w 0x252c274897d01ea 0x98c02d80050ade 0x17e0098001099a 0xadc15f80590005)))) (q (q (q (w 0x1be438086a10672 0x4c411c856f0bae 0x1d9c02f84870a16 0x165c025871518e2) (w 0x824075860f00de 0x642ee85db003a 0x252c4be80f5020a 0x1334274826300b6)) (q (w 0x400980050ade 0x2f3c35086f88007 0x41400c85dd0006 0x25f44a584e901ea) (w 0x16c26680050ade 0x1c14000801304c6 0x98c02586008007 0x27844fa40058006))) (q (q (w 0x6638580048027 0x2e1a00ec0031191 0x20fc18b835102be 0x226c40b853510f6) (w 0x1c5202fc6cf116a 0xd4407a832f0402 0x205c43d8a6f062e 0x17c2d0859f0f32)) (q (w 0x175c037805b0d9e 0x13ac075894b0032 0x98c27483e107ca 0x21b400e8001099a) (w 0x25fa02fc2630096 0x1e3c22184470bf2 0x4c44e94097880a 0x121c246850b077a)))))) (q (q (q (q (q (w 0x29bc2b68c208137 0xc8418a40a58a82 0x25a053c4cd01d6 0x4c4102850b05d6) (w 0x98c5c3832f0fa6 0x51c04b850a8187 0x3c01a80790e2a 0x226c061810d0236)) (q (w 0xf6c3cc826311f6 0x29c27683d507ca 0x26c0528a6f0ada 0x22d443d831706a2) (w 0x175c266801d0d9e 0x17c40b85410002 0x98c02d806f0032 0x17e131804b10da))) (q (q (w 0xe941d0828d0f65 0x30ec3eb833b0b46 0x83c10484ed0d4a 0x33d454283e11512) (w 0xc000804b099a 0x150402f8019000a 0x205a001c26300de 0x22d204bc26300b6)) (q (w 0x7ac463409b8032 0x29e38480a59136 0x144a5806f0b2e 0x25c00084cd04c6) (w 0x33427640978136 0xda411e856d146e 0x16841d38a0f0006 0x150402f8005099a)))) (q (q (q (w 0xe131806f012e 0x29200eca6f0039 0x120c3848af5086e 0x742b68c21090e) (w 0x175c00c88b5102e 0x25c2ae85410006 0x1bc2cb8001000a 0x12c436826300b6)) (q (w 0xc0c667400184c6 0x164e68c128007 0x133440b87a109d5 0x7638088b28033) (w 0x205c025c10309d5 0xbc41bf405b90da 0x133400c805a80bf 0x1be1858bce8033))) (q (q (w 0x25e2438483086d 0x27ba04dc06f1785 0x30e6098303070e 0x3ac4b8894b1135) (w 0x442b835f099a 0x1c0c45a84eb019b 0x6426688c9111a 0x2343248b988033)) (q (w 0x19143698b1c819f 0x343440b40d18446 0x133402d84cd09d6 0x35e000885681ab) (w 0x191410f86650be1 0x88c5ba895c81eb 0x252446d883e820b 0x21b40838833017e))))) (q (q (q (q (w 0x19141e9839f020a 0xd7c0be88c70606 0x35c00c8a07117a 0x223426684eb01aa) (w 0xffc04082848033 0x3561c082fa817f 0x416173810711f1 0xe044fa82fb1449)) (q (w 0x133408284ea8217 0x26a00cc88d0032 0xec285409b899a 0x2cc40c18153872e) (w 0x55e26681fb01e2 0x6561a8834f14e5 0x312a0ccc70b0031 0x1334078813d02a6))) (q (q (w 0xda4669850a82a7 0x114c1d3814f141e 0x22c22241b39842 0x6d631d8b7c8117) (w 0x2fa20dbca1f0031 0x23450841bb8a6a 0xacc49c41c78a6a 0x73e07e8a6e839b)) (q (w 0x6dc266881709d6 0x191433085f083a3 0x7ce206850a83bf 0x7fe45a89711431) (w 0x35c1ae819901d6 0x33a06bc1d10bae 0x35c27540cf8a6a 0x35e26684e9099a)))) (q (q (q (w 0xd7445e80d11279 0x13a407583d510ae 0x426680d709d6 0x2002068c1d10032) (w 0x35e4a687fb020e 0x16e26680d100b5 0x29a0e8c15103e5 0x29e45a85971296)) (q (w 0x1c2446386610405 0x22d405388bd0d96 0x21b408388330332 0x165c26684eb00b6) (w 0x6606881b70032 0x6202dc10102ad 0x13345a140a78b66 0x404668839681a3))) (q (q (w 0x53c46a81830266 0x4041f18a768267 0xda419f80410e2a 0x406881330392) (w 0x191c1404041829e 0x88c0da41338446 0x63a0ccc6d302af 0x30820c7c08d0a6a)) (q (w 0x15ac61384530082 0x121c00c85410ace 0xf74276404181a2 0x7442a081b3062a) (w 0x16d2068c56d099a 0x4040a9405b80b6 0x15042298c2118d6 0xec03841538032)))))))) (q (q (q (q (q (q (q (w 0x6040f183db07ca 0x4f40bf8a770a16 0x15046138c210e4a 0x1334276856b0ace) (w 0x6ce0b1890c80e3 0x6d617982fd0529 0x1c541b4819d030d 0x26c19384ed003e)) (q (w 0x1d0c266806f0616 0xf8c0a18a76830f 0x6de09e8bc8833b 0x11943db8bc309d9) (w 0x7262a08c210b46 0x65c3d681870f51 0x133403785410392 0x4f40ee817e830f))) (q (q (w 0x10dc01d81c8832f 0x170a0e4c097087a 0x5340f941d18a6a 0xc941ee82a8829b) (w 0x13340a682b509da 0x7220f9c5a108a6 0x15046108483179a 0x26c19242018ad6)) (q (w 0xc2c2a085a108a6 0x1bc4002409b8ad6 0x83e43d886d0407 0x8661e083bf0529) (w 0x230a107c20f0c95 0xd0411b82550c0a 0x16842858a390262 0x40c0388487091a)))) (q (q (q (w 0xd4c1078019099a 0x1c6000885710f6 0x454046892b0321 0x230a08ac8fb1136) (w 0x26dc202820f9782 0x286438a81470a16 0x13340a6842f07ba 0x1c43808088828f)) (q (w 0x1c632580190ade 0x22647d8bad1135 0x121c28581310402 0x21b4037809b1842) (w 0x1334446835f0712 0x15ac00088570a82 0x642b788330ace 0x1c140388041102e))) (q (q (w 0x1c606a8cce8083 0xe444198197107e 0x215c44686010206 0x21ec02088c90002) (w 0x16c556409b902e 0xe54464405b8b36 0x73412340d58082 0x1c4c46187590c0a)) (q (w 0x50409b8017174a 0x614243848d0262 0x7bc0a984ed02fe 0x354419856d01fa) (w 0x215c2668317032a 0x21ec02088c90002 0x6440b809b00b6 0x10451a898a81ab))))) (q (q (q (q (w 0x40c276801900b6 0x2f404c41cd899a 0xe7c0dc83cd0536 0x1cac39f834b0342) (w 0x230c38a86db04aa 0x61419485ff002e 0x7bc18486a5061a 0x50409b81cd169e)) (q (w 0x121c246850b0262 0x31ac276846502a6 0x16c06a886d0206 0x150426688170136) (w 0x21ec00088570032 0xd5c085888c80b7 0x53444d409990f6 0x13340758315031e))) (q (q (w 0x12b416980ba8137 0x22f202bc44300ae 0x10145df85cf0266 0xd412981b300ae) (w 0x2340c7810d001e 0xf540a388fb1136 0x230c45a84cd09da 0xc5c1ab892b174a)) (q (w 0x20fc43d800110ae 0x13b40a3889a80af 0x215c266805703a2 0x1d6c45a887b0002) (w 0x1e64610809b0386 0x22d42a0855d0b2e 0x64537856d014e 0x1044648a1b1256)))) (q (q (q (w 0x442b805b06ae 0xf0449c405790f6 0x20fc3028237194a 0x230c243848d0b42) (w 0xd5c50d892b174a 0x21ec0008857062e 0x104464805b00ae 0x9f416d83cc80af)) (q (w 0x1b410283a303d2 0x22f43918a850422 0x9545e087150e1e 0x13b421e88c301ee) (w 0x118423289b7029a 0x15044198cf5022a 0x44053835702fa 0x57c41f892b0102))) (q (q (w 0x4c4285840510f6 0x16c04c805710da 0x442b80411192 0x1712036c4cd0032) (w 0x15b40f9809b91f6 0x57c41f806d0177 0x21ec2a0855d0b2e 0x21b405388b502fa)) (q (w 0x1b600c805b00ae 0x119441981c90229 0x1504610856d08c2 0xdea05ec87b06ae) (w 0x33d408a846108ca 0x2ec43d83571066 0x165c266806d017a 0x22d40be85410aba)))))) (q (q (q (q (q (w 0x16c02b886d014e 0x6400088570082 0x139c097893c80db 0x10bc0e48a1907aa) (w 0xd5c2ae8833022a 0x168424180a710f6 0x26402b886d00da 0x215c02088c900b6)) (q (w 0x26626680190002 0x1a945358ba51185 0x25dc5a78bcd0612 0x168428581310132) (w 0x15c436806d090e 0x21ec02d817d06ae 0x442b8019099a 0x16e537886c80af))) (q (q (w 0x205c0ce80fd0206 0x15c02088c90002 0x165c068809a80db 0x157445a83951066) (w 0x29c0368d070032 0x26602b80411192 0x286411181df1279 0x224217809707aa)) (q (w 0x264243850b0262 0x215c266835d1a0e 0x1b402088c90002 0x414192406d814e) (w 0x25e18587d7111a 0xc2c04b8b4f030d 0x15c053806d10da 0x6600c80411192)))) (q (q (q (w 0x233a020c01f183d 0x25ec40140578286 0x1304324869a80db 0x2661088322812f) (w 0x31a404dc6e10d51 0x2ee18e8ba4814f 0x101c0cf8c2709d1 0xe844a040bd899a)) (q (w 0x27c2068c2490ed6 0x9344ae40d581fa 0x4c409e883f187e 0x15c43d886d119e) (w 0x4360008857102e 0x93426689f706cd 0x4c409e883f187e 0x15c43d810d119e))) (q (q (w 0x442b8019102e 0x4344fa88c8821b 0x4f441f8c3f049a 0x15c43d88cf0262) (w 0x442b8019102e 0x30c41f410d911a 0x233c101887b029e 0x644368d071192)) (q (w 0x442b810d06be 0x2bf460e40c3911a 0xd7c45a87031192 0x434446800110ae) (w 0x4ce5b7887a822b 0x4c45f380eb022a 0x6428184e5119e 0x442b810d06be))))) (q (q (q (q (w 0x304a08ac0c3111a 0x2e9436287db0c7e 0x215c202840b1186 0x21ec28386f10002) (w 0x3340534147899a 0x42438a8c27017a 0x101c0a4806f0616 0x22426681470a0e)) (q (w 0x6406188cf0262 0x22341af81150b62 0x1be0008857021a 0x13b42758561033d) (w 0x51c0a4850700de 0x233c0988089099a 0xd7c08a85b10032 0x442b810d111a))) (q (q (w 0x414009813280df 0x233c098806f1192 0x2234086835f0186 0x4e00088570032) (w 0x5c60f406f8e0a 0x20cc0f78563030a 0x13b42758465072a 0x230c03788c9039e)) (q (w 0x21b40ca8317174a 0x21ec0008857099a 0x233c0a0813100ae 0x1fe2053c0130032) (w 0x22f40fb86470116 0xf5400b83e5030a 0x102c1078a188117 0xe1205ec405085e)))) (q (q (q (w 0x3043b580c38566 0x2f14045867b0e36 0x10144198cf50a7e 0x226c2d888c908ca) (w 0x13b405e8325061a 0x442b805710f6 0x141c20881370206 0x133402587050496)) (q (w 0x4c4678141014e 0xca2045c019102e 0x50404585630082 0x12c2328019119e) (w 0x1334053810309da 0x11fc3434041902e 0xf041f28c4719f6 0x19041a588bd0256))) (q (q (w 0x230c36d8bc104aa 0x226c19283090082 0xf5412585b1017a 0x12c38284ed08ca) (w 0x141c20280a70206 0x4f40a08137107e 0x15c43d88cf0262 0x6426684e5102e)) (q (w 0x106009800110ae 0x222025c3171749 0x10400088570e16 0x6400988cf0262) (w 0xf540ab81fe8113 0x2324367870b09d2 0x22420588c300de 0x215c020835d01d6))))))) (q (q (q (q (q (q (w 0x133400985070002 0xc54537408b8032 0x141c04484070116 0x6426688cf02a2) (w 0x442b804106ba 0x178a053c06f1192 0x230c2e7808b09ce 0x22f449582050096)) (q (w 0xc5c5d88a1b065e 0x232436780a710f6 0x1041ae80eb00de 0x222025c00110ae) (w 0x442b804106ba 0x28640cc88c280df 0xf54037842f0816 0x6426684ed0a0e))) (q (q (w 0x12e025800110ae 0x92a037c1c71279 0x4c400088570376 0x6400988cf01d6) (w 0x1c2c00940898082 0x26406180d08117 0x215c5758661117a 0x232449e88c30616)) (q (w 0x22444d840b0e0a 0x1c6c08388330002 0xfc08487130eb2 0x4c46784cd0a0e) (w 0x12c43680f70032 0x230c05d800e807f 0x2f8c0c4840b0102 0xd5c45a818f1136)))) (q (q (q (w 0x3ac01f887b0e16 0x4c4020800110ae 0x13340098507119e 0x1b143ed403f8032) (w 0x1bc45a4089974a 0x10400088570116 0x13340098507080a 0x2322020c89b0032)) (q (w 0x241c382820506c2 0x230c43d863b0ba6 0x10bc20580bd1432 0xfc27683d50082) (w 0x4c025886d0a0e 0x4266801910ae 0x4e32885e08003 0x9f200cc255176d))) (q (q (w 0xbec4f7403f80b2 0x9f2020c38f0702 0x8d2025c24f00ee 0x1be13e82830c8a) (w 0x31da045c5351739 0x4041cb409987ba 0x12c42e340a781e2 0x22631f80888177)) (q (w 0x191433086cb05c5 0xc41e40bd95f2 0x71444c40c1918a 0xd7c02040c390fa) (w 0x17e02f89988083 0x33641980fd102d 0x34625b83f10885 0x257a07bcc830505))))) (q (q (q (q (w 0x1a0c3064105843e 0xbcc3428698821b 0x17ba08ac9390dfa 0x16ba09bc6610c8a) (w 0x1704201849908ae 0x51e06781c70982 0x33c0a385870805 0x52603b800e828f)) (q (w 0x1bfa0a6cbdb0bdd 0x2f6a0a9c671137a 0x55e2f985ef005e 0x216a0c3c2a713dd) (w 0x4520c4c81d0722 0x276c5d441158962 0x198c1f785f0831f 0x676033843a832b))) (q (q (w 0x67e2bc858708b5 0x234c24d81b501ed 0x9545d280890636 0x3de0ae80368113) (w 0x57635586b70be5 0x33a0d0c98d001d 0x6ce26081c71242 0x1a720dcc3c10695)) (q (w 0xd4c02f41bb8972 0x7160ac834680bf 0x18520e4c4050a0d 0x1af409b41cd8852) (w 0xa5209bc6cb15f2 0xd2c362831b021a 0x2ffa0e7c6db0432 0x74657c87dd0dd2)))) (q (q (q (w 0x20ca0efc30b169d 0x7e44a941e9820e 0x7de68587c083e7 0x8b20fcc6810255) (w 0x1a0434941ff854e 0x17bc1c78bbc8403 0x1b2c33086370bda 0x8ac2f942038ba6)) (q (w 0x144308420f87ee 0x8ee3658b6280a3 0x22f2123c2fb0505 0x18c446342499836) (w 0x198445e424f90ae 0x215c341862b0d2a 0xe0430b8aa713ea 0x226a132c24f04a7))) (q (q (w 0xbec4ab8283011a 0x9941af838f0702 0x440b88c30c2e 0x99613288c284d3) (w 0x214c427838b0405 0x2da42144203912a 0x31943308491101e 0x27d4341869b0d2a)) (q (w 0xe041c789570606 0xf4a140c503118e 0x27d4330869505aa 0x204445b830306be) (w 0x18a41018281117e 0x9a421786350c5e 0x2782101c0010c2e 0x23f43fd415f82be)))))) (q (q (q (q (q (w 0x9a6478830b169e 0xa0612382d10d29 0xbec04689f50cc2 0x206c41780c31056) (w 0x30e1c883810de2 0x25c34a8661115d 0x91e046824705a2 0x4311839104d1)) (q (w 0x13344a242698406 0xa1c123889a850f 0x188c30b8aa710ae 0x27d446380010c32) (w 0x30c000861f0702 0x188c30b8269102e 0x80c00086190c3e 0x27d417d82808187))) (q (q (w 0x1cf443488e3011a 0x30c42e88011082 0x185c1c583810de2 0x430c861f0c46) (w 0x188400040c38406 0x184a061c2030186 0x5040fb42038982 0x98c31182648283)) (q (w 0x186446142478002 0x42e1a9810a84cb 0x1a0c04b426990f6 0xa1e468886c8503) (w 0x9a442b42898716 0x30e06182470512 0x7da123c55d025d 0xa9c64c42898566)))) (q (q (q (w 0xa2e33085d30bde 0x24fa0fcc41903f1 0x30c446428d87de 0xa6e340845a8187) (w 0x1a52154c6811699 0x199c22d42b58592 0xae630e8a74856f 0xad215ec6850d25)) (q (w 0xa842f742b585a2 0xc3466242bf9932 0x2adc14a42c3861e 0x2c9a169c6bd0dd6) (w 0x9640dc42dd8c6e 0xb7e153895e8373 0x7320dcc6db0371 0x73605980b105ae))) (q (q (w 0x2612015c02b1481 0xc5c63f42d78a52 0xb96293896e85c7 0x3282173c31718e5) (w 0x190c0ca42ef8a46 0x7e631e81f8832b 0x56a17dc35b17b9 0xd5c651415b8a4e)) (q (w 0x83e369820e861b 0xaa2189c6db156d 0x188c64942a98c7a 0x6ce29a81b2862b) (w 0xaea0e6c2cf0399 0x18fc04442438486 0x51e29a81468113 0x65a15dc61b181d))))) (q (q (q (q (w 0x1ac608432181fa 0x169c2bc85c08667 0x12bc342869a866b 0x1ba42bc8152866f) (w 0x13340e481c686c3 0x22424d8ccc8393 0x24e2044cc511782 0xffc25d86930d06)) (q (w 0x174c16e85ed0456 0xd9633086cf0c6e 0x21b2193c20b064d 0x41c415436783d2) (w 0x92c061436990ca 0x213c30c885086db 0x924000436f94d2 0x215c31188c286f7))) (q (q (w 0x226c101824a8743 0xafc06188570c6a 0x19842e980010c2e 0xaa422d424b8d96) (w 0xe8e35a86e9057f 0xe9621f846d07fd 0xdea1d3c93d0185 0x15e414d424b8496)) (q (w 0x13041d186930dfe 0x92c2f6836507de 0x185c27283a10ba6 0xdec33086cb0002) (w 0x205a125c3a706da 0x21b41b3810305c2 0x15e40d3855a85c3 0xa5436183f108b6)))) (q (q (q (w 0x1014566861119f2 0x214284850b0b2e 0x4c40b4816f001e 0x73c18682d303f2) (w 0x139428186db04aa 0x92c2608923099a 0x205a0b7c0010c2e 0x205a02bc1c900ae)) (q (w 0x165c05281a791a2 0x92c0b7887b00ae 0x15e00086290d16 0x2960e48c6b102d) (w 0x170420c83f112f1 0x14d40e380cf028e 0x2942cb8c6b102e 0x13041708057107e))) (q (q (w 0x140c45e8a1d10da 0x30c125800109ca 0x99445e405786da 0x15e0008057014b) (w 0x8020a3c66115d5 0x161c1ff845b0982 0xdb40a381d10af2 0x174c16e85ed044a)) (q (w 0xf1c000861709ca 0x1984365824b0186 0x293c0e8414780ae 0x226c10182f3070a) (w 0x188406183c7099a 0x15c0a3836d1186 0x226a02bc0010496 0x230c310805705c2))))))))) (q (q (q (q (q (q (q (q (w 0x15e1b681470002 0xa02061c1df1065 0x450e893905e6 0x2941b680570496) (w 0x320c63241478002 0x5be1498683176a 0x15e42c3811508b5 0xdb40a38223026e)) (q (w 0x15e1d3824b00ae 0x1a6a08ac6370515 0xb427c41378d06 0x71e1fe8963028f) (w 0xa520e4c0ab13e9 0x14bc60241cf84b2 0x22d444d87f90b06 0x16b405681d883a3))) (q (q (w 0x174c31c892e815b 0x3184155823483f3 0xb2c14a420184fe 0x95436d8be08407) (w 0xc1426381368497 0x8443df4137870a 0xf7c48742118652 0x178a132c2131632)) (q (w 0xc6c1a54017802e 0x1acc34888d28503 0xb2e1fc845a8517 0x85a170c7131709) (w 0x85e185820d040e 0x215c3fc863f026d 0x326a09bc06b00ce 0x2a4062430d89aa)))) (q (q (q (w 0x5460a88a4c8153 0x172c5f587811611 0x14c42c1890306cb 0x1ef40758a2886db) (w 0x13e21bdc6cd18ba 0x25cc194438581d6 0x10045d143a38f7a 0xea636582dc874f)) (q (w 0x27d21d7c4d909f5 0x2c821d8c3d3059a 0x2d521dfc6b90d76 0x19841f98643172e) (w 0x136427b43c98d9a 0x2eca1e5c6cd0afa 0x3ec46a43cd847e 0xc2c11f833c87af))) (q (q (w 0xf860758b6e87bb 0x157437e8b2b0b79 0x7542aa81ae87c7 0x43c00780b103b2) (w 0x2d1a0d7cb4509f6 0x1a141f143e5827a 0xfa62be858d08b6 0x13e426d818f001d)) (q (w 0x81402583e909f6 0xc2c192832301d6 0x140c61c86cd0662 0xf9440b835f04d2) (w 0xe444fa883303c2 0xf32025c303107e 0x132c52b418f829e 0xf3646c8509064a))))) (q (q (q (q (w 0x6dc1f8cba1102d 0x63c43d83911066 0x20fc461804b10ae 0x802025c5031872) (w 0x255c1af86950cc2 0xfa41c242018c7e 0x8343de832907aa 0x215c1298115117a)) (q (w 0x7841f288170402 0x27d44198aa70d06 0x1b341c8838f0702 0x20fc2818c39063e) (w 0x1a8c283404b8096 0xd4c653891084a7 0x3ec0f883d710f6 0xe3c4fa8833076e))) (q (q (w 0x10602088170722 0x22f20a0c0fb0281 0xc2c57c83859972 0x2e840d7887b0d7e) (w 0xf340988141102e 0xe0402088570d9a 0xe3c1db83911066 0x6be4fa82b30096)) (q (w 0x1a143fc84b50d31 0x1bf41f4845b03ea 0x27d40d7857d0b1a 0xe0455383911066) (w 0x226c2058cd8835f 0x1a6425a84af0ff2 0x163437e845b0d0a 0x5040bf41f58afa)))) (q (q (q (w 0x1984280414181f6 0x2dbc65c80eb117a 0x205c5d0887b0616 0x16dc2dc81f50282) (w 0x215c46183a1035e 0xe44419804b0082 0x27d41598381154e 0xf365d0887a83eb)) (q (w 0xc8c0a0830b102e 0x22f40d7820d0b72 0x20cc15981f5022a 0xc7c366839113ea) (w 0x3074025804110ae 0x63c1e6404b9556 0x30e44618857107e 0x6dc47c418f8a06))) (q (q (w 0x63e41f818f102e 0x102c134814f0a19 0x140c61c85331136 0xf94419414f907e) (w 0x53c40b81e70722 0x53e461883f031e 0x10dc33e836b0fa1 0x264416285b70b36)) (q (w 0x8fc1638c8b19b6 0x2e8444d887b0816 0x5020c7c68b0a66 0x27d441982b303e2) (w 0x63c40b81418722 0x53c02088570742 0x53e60e804b1186 0x21ec09886b91a41)))))) (q (q (q (q (q (w 0xc2418588d906f6 0x1a0c0f08cb907c6 0x27d44198aa7117a 0xe441c78381022a) (w 0x140c61c831f0d9a 0x226c31a8857107e 0x215a0c7c8570a66 0x63c0a0c8170282)) (q (w 0x12e0a78c1d0096 0x78410083e5102d 0xe044fa88330d06 0x12c1818391071e) (w 0x53c60e831f107e 0xc7c08a83848097 0x1b345d0887b0616 0x12c020814110ae))) (q (q (w 0xecc5558c1d029e 0xa441e240419556 0x19b422d404b851e 0x2f437482ca8283) (w 0x163422d40bd95f2 0x317407d88f8829f 0x6dc41f418f902e 0x33840fb41af9066)) (q (w 0xdb440b41e181f6 0x1a9400986fe83eb 0x1b341bd8cb90d7e 0x782009c20d0b06) (w 0x2fb41b241e18566 0x3ac09741f78b06 0x22d2100c6cd09fe 0x4c45e42698082)))) (q (q (q (w 0x21b4134824910ae 0x10e403581f48027 0x226c205820107aa 0x225443688571186) (w 0x1afc59b86cd022a 0x9a4009858315f2 0x8062c18bec8027 0x9a2163c38b0025)) (q (w 0x80444d436583ea 0x20cc0f7818300d6 0xe540a18857111a 0x4c40dc88c28403) (w 0x312c0c1840b107e 0xf5444d806b12a2 0x1b345ab84ff0a5e 0x305444d41b98b06))) (q (q (w 0x60c284806b0b2e 0x2cc2d681da86d7 0x4f441f8219056e 0x39c37f836b0262) (w 0x1b3435f84cb09b2 0x742073c2930b06 0x3ac0c2806b00ca 0x24e418b80e70372)) (q (w 0x215c419887b03de 0xe5410088bd111a 0x9a402083650726 0x230a020c2c70026) (w 0x1a14349863713ca 0x13fc1ea82cb0962 0x39e35f8b371136 0x1ac07380eb0309))))) (q (q (q (q (w 0x226c49c81ef0c6a 0x29bc4468857102e 0xe2c37486610d9a 0x2be435f8b3711d2) (w 0x9a400980410b06 0x1062be814e8027 0x4140da8b8b0529 0x191433086bd0dd6)) (q (w 0xc0c5c589f481cf 0xe4446f8832820b 0xc2c1b688170373 0x1c402f81ae83a3) (w 0x205c0e8807190f6 0x2d9a0d7c3b306da 0x3ec5b741d183da 0x4c0d7826883b7))) (q (q (w 0x1e0415b8500835f 0x6ce0d988168403 0x230a15bc0671895 0x20cc28681370816) (w 0x20fc0db813d1896 0xb1e2cb85a7026f 0x2d2c41f82b70ff1 0x156c1b98399034a)) (q (w 0x136437f8669058e 0x22342c186cd0dd2 0xaec46142b790da 0x2fd434c863f0cee) (w 0x1bfc37581b50577 0xadc22d86670976 0x160c36688bd1136 0x6d62c18bed03ea)))) (q (q (q (w 0x160c298811f0401 0x173c626833c83eb 0x13fc1ea85df0d4a 0x3ac07c80ed19a2) (w 0x8060a1817f0306 0x3ac196803f0309 0xd3c126840109fe 0x1944100887b05c6)) (q (w 0x115c37484d90dfe 0xacc2c182630d9a 0x28741ca883305e6 0x12ec15d403f917a) (w 0x7bc01f845b0cce 0x226c41981f5102e 0xbcc1ca88bd111a 0x3ac635403f9272))) (q (q (w 0x23a427d883f102e 0x116c44684d9066a 0x14bc260864917ea 0x1b3449c82f3007e) (w 0x4da01fc1b50b06 0x21b405d85970b5a 0x205c2c1888d1136 0x884200413786da)) (q (w 0x47c1ae8af70d8e 0x6d62c1853111d2 0x2cc467585471429 0x1f2c3e887cd0eea) (w 0xef41ef83d90cfa 0x173c20585df1812 0x22f444d88171186 0x1a6c32886170c7e))))))) (q (q (q (q (q (q (w 0xacc17986850d32 0x12c423f868b1272 0x2fb422a8137036a 0x2d141d341378b06) (w 0xfa0dac5830d9a 0x9a400981af026e 0x2be407380bc807f 0x4c1348583007e)) (q (w 0xfe0a18c968027 0x102c01f40e7847e 0x2e0c22d403f847e 0x1b3429885cb06c2) (w 0x63c1d941378b06 0x9a409b8857117a 0x24f4446418f8026 0x3c03980a8835f))) (q (q (w 0x27d4264810f05fe 0x2d1427d802b0702 0xf2c1c8866f166e 0x1b3422d86e909b2) (w 0x14c42c185cb1706 0x784436402b835e 0xe441c589f51066 0xac039c857102e)) (q (w 0x9a400981af031e 0x63e2988bea8153 0x4c05481af00e6 0x4da039c2690b06) (w 0xc2c0dc402b8056 0x9a401588170153 0xeca09bc3b30026 0x205c09b807180e2)))) (q (q (q (w 0x4c13480730056 0x1c405483b28057 0xac2c1818f102e 0x4c0d7807304d2) (w 0xae35c84fe8027 0x172a038c0d90251 0x54c35f81b51706 0x1ce2c186cd03ee)) (q (w 0x2e8a054c6890d31 0x1b3416581411702 0x4c45341378b06 0x2064194401380ae) (w 0x172a0a0c20d0722 0xab40104153833e 0xe2c64c418f818e 0x198457c86bd071e))) (q (q (w 0x8605780208373 0x622057c35502bd 0x14cc27b415f97ae 0x14cc5aa418987e6) (w 0x7d614d869a83c3 0x7de32383f30889 0x5e4b28213002d 0x806463862f1135)) (q (w 0x1e045c1849508b5 0x19841818b710d2a 0x230c310889a8427 0x936205895a8443) (w 0x2812134c11d16a1 0x12422042b787aa 0x239c40b42bb8896 0x5260878148858f))))) (q (q (q (q (w 0x116a171c9af0322 0x60a17fc4af0972 0x17d219ac13d03ba 0x2f4a1aec22b07fa) (w 0x145a1b0c20d0c5a 0x1a621b2c4d70a46 0x5cc056436b93a2 0xdee34089fa86e7)) (q (w 0x13aa1c2c6b10a2d 0x3fc38a43939262 0x8e611c8cca8733 0x13da1d3c6e31282) (w 0x196a134c4f904d2 0x120c12943bd88ce 0x15412f4253890a 0x27ba1e2c60d0c16))) (q (q (w 0x26c21e6c387138e 0x15e42e242cd859a 0xf6602b88ac87af 0x22721efc6ab0a35) (w 0x4c44043e38026 0xfa600988ac87cb 0xf061e089df0695 0x614035810b1081)) (q (w 0x217441a881d03ba 0x1e9454b82948807 0x394290842b071e 0x6ac00680df0352) (w 0x14a426e86dd08b2 0x3962d2891707ae 0x2e42fb828b173d 0x13c21581c90992)))) (q (q (q (w 0xeec0b981d90a42 0x137436e845708b2 0x2e41c880e48173 0x15e42e383d70a52) (w 0x2e600988ad0b4a 0x3a072c4170a2d 0x292455c8acf1312 0x135c29182ef00e6)) (q (w 0xe4441340738172 0x212c4548c5d01f6 0x1ce03988611016 0x228205dc5a90175) (w 0x2024424885f0282 0x1ce009838b00e6 0x4dc2d48c5b16fd 0x1b7426b852305de))) (q (q (w 0x1cc45380b9115a 0x2a0a039c10b0026 0x1b2c08a413787b6 0x5061ec8072822b) (w 0x3962d4852901c9 0x3a0d4c3bb06e5 0x105c56f8c5b15ae 0x7262d48529095a)) (q (w 0x7743f981a91075 0x20ac07e818503da 0xa2e4a684ee8353 0x2534145871712a9) (w 0x224c03581a88517 0x213a145c28b0353 0xa2c40d8847145a 0x1ffc38b880e8517)))))) (q (q (q (q (q (w 0xe2c145880101ae 0x15740a0810b00e6 0x2e42c3845b0b16 0x203c62e88008517) (w 0x16ac5a943738ffe 0x3174201885d1496 0xa2c1c580d706e6 0x104e085814100e6)) (q (w 0x20ec25e85ab0b8d 0x6140f681dd0fe6 0x224c415845b00d6 0x35c1b980b90826) (w 0x504039828b0716 0x3304427428b8216 0xa2a20ac841108e 0xdcc20a84130352))) (q (q (w 0xe2c039814101ae 0x1f920d4c3910216 0x5fc36087e31792 0x14840988173102e) (w 0x174c0e786148517 0xcc5a8828a839f 0x246419483d5040a 0xe3c05081cf0c9e)) (q (w 0x125424880930702 0x1b7405d85c70966 0xe4406b84e5012a 0x1cc08581a90716) (w 0xce0a085a908aa 0xca448c8205056d 0x2e4019845b0cda 0x6a41c5839101ae)))) (q (q (q (w 0xf044fa403380e6 0xeec0b981d711c2 0xcc40084030b56 0x1b7405c839101ae) (w 0xce039838b0282 0x5cc0f680ad0fcd 0x1ac20181850776 0x21040cf885d103a)) (q (w 0x162c06b81411002 0x1cc085838b0066 0x208c0ee88388127 0x2560bf818100d6) (w 0x162c06b83930125 0x1cc1c580330aba 0x1ce29480a28067 0x116a049c065191d))) (q (q (w 0x2e4050c9a100e6 0xce0a080330a52 0x2e422d807307c5 0x160c01985351342) (w 0x27840b388ac8147 0x15c019835513ea 0xf6445340a38146 0x28c5f5845a8283)) (q (w 0xcc05c85351342 0x27840b385ae8147 0x17145f589f5015e 0x2be01983550172) (w 0xcc057852b0281 0x2e429880ae8173 0x160c0a040af8066 0x26bc57d40b9815e))))) (q (q (q (q (w 0x2e42958167195a 0x162c0858a270716 0xd5405180af0b06 0x1b0c30a40338066) (w 0x116a051c6d90a2e 0xf7446140af8922 0xcc436887b10ae 0x172405785190262)) (q (w 0x2e629585870af2 0x2e40a0c5a9033d 0x1a4176826e8173 0x21c442187e910ee) (w 0x6a44b0886c8353 0x28c56a82370c2e 0x1254361813102ca 0x108c2e485170a32))) (q (q (w 0x1b640cf89a70b52 0x2e629580330172 0x2284502820504e1 0x228c4f68633190a) (w 0x12ec238846d00d2 0x116c42487ef10be 0x16945f58c63111e 0xda20d4c52b0b8a)) (q (w 0x32e4238846d140a 0x41c102881b08b6 0xe441858b6f0646 0x17142d28c6317d6) (w 0xcc43d81a90a56 0x12f405cc0b910da 0x16945f58c6308b6 0x116a0f6c52b0b8a)))) (q (q (q (w 0x13940f64271897a 0x2e4259819e83db 0x1722145c1ed09ca 0x14ac0f6828b0282) (w 0x16a45ac80b88283 0x2e62958583033e 0x6a41b68b830991 0x17145f585a504e2)) (q (w 0x14ac0a080b918c6 0x5062d48b588173 0x116a05cc38b0171 0x1aac47241a9937e) (w 0x21ec5b783b283db 0x2492138c03301d6 0x14ac138818d1636 0x2fba138c0b906be))) (q (q (w 0xbc41668271016e 0x2de05c835f0a56 0x27d205cc5a507ad 0x1aac1c240b7816e) (w 0x2e405080b684e3 0x160427b40b78a56 0xe401d86028517 0x2ce201cca8b0306)) (q (w 0x2a9a15bc6d5024a 0xb361a183d30636 0xbb61b086a31979 0x82415c829904d5) (w 0xa6633083a88413 0x59c1728b110a39 0xae629384d70dba 0xb962428409086d)))))))) (q (q (q (q (q (q (w 0x267a1b0c66d0be9 0x40c17643698b02 0xdce23785c485db 0x16941c0c5770b89) (w 0x14ac0b08912870b 0x3c4080871a8753 0x182c168868681e3 0x1ac64841018c22)) (q (w 0xf0636a84f685a3 0xf5e0b183551391 0x2d821ecc5a916c1 0x156422d43e38b4a) (w 0x100e2e984230d92 0xde21cdc39b0be9 0x2c8a209c71f09b6 0x47427e44158daa))) (q (q (w 0xdee211837a8863 0x116c14d84af18a5 0x112c26287f88867 0x2fc2032c05900ca) (w 0x10d614782a10556 0x51a21fcc0d09f9 0xfcc5a841478062 0x113e33185ec889b)) (q (w 0x632226c44d16a9 0x3de07b81910292 0x3dc08e80250325 0x5ac0b8800e81ef) (w 0x5ae07d89068293 0x5da0b8c6dd0f4d 0x52406c86dd008a 0x2f1428f80e50886)))) (q (q (q (w 0x23dc2bb8acf08b6 0x215a228c52509ae 0x88431a85d318da 0x116a230c89b0c2e) (w 0x16a42d282cb0516 0x3a145c6d109ae 0x18d42308857044a 0xf2c0a744619136)) (q (w 0x1c0c60e88c91712 0x53e59a83f30a4a 0x15dc22d89270a3d 0x149426b88f708a2) (w 0x11440a788b488a3 0x2f641f98b35005a 0x4ca0a7c8a70da2 0xa2c2c2812918b6))) (q (q (w 0x4ce279886d01d6 0x1146291828b0b89 0x198405e86450209 0x2aac3818c1d1192) (w 0x84a228c451116a 0x1c0c60e88c90c8a 0x13cc09988b51556 0xb4153822d08a2)) (q (w 0x4ce0a788a7065a 0x3ac099832911cd 0x2bc2e44133840a 0x13ec14585770a32) (w 0x13f4018892716ba 0x1b4409984d70a4e 0x270c4614451914e 0x8dc11f8405118e))))) (q (q (q (q (w 0x18d41368439145e 0xd7c02c887b10ae 0x11960c6818b195a 0x1c0c60e82131191) (w 0xf5410284648427 0x149c27e8031124e 0x2aac44d86d109ae 0x22d4453814f0266)) (q (w 0x1264165445188a2 0x135c570851d0a9e 0xdec16544658db2 0x119407086c90aa2) (w 0x88410084610db2 0x179c01886d109ae 0x182c24f851688c3 0x1a4c60e44698db2))) (q (q (w 0x23241c5822c88d7 0x1c0c109c4350426 0xc40a7843f1556 0x1b4409984d709fa) (w 0x1ac42b4483914e 0x21b40c184858446 0x1614419816b03ba 0x122636884fb040a)) (q (w 0x179c23484831839 0x299443d8489116a 0x4c40188149107e 0x205c36884fd087e) (w 0x53c44d813308a2 0x22d2234c8a709ae 0x21ec24484838e06 0x53c44d813114ca)))) (q (q (q (w 0x13f40188149107e 0x229c368813309ae 0x11aa245c451102e 0xb2c234849b0922) (w 0x22d424588c90afa 0x299441f887b0912 0x205c44d81310292 0x10fc2f5803108a2)) (q (w 0x4cc26b84fd09f6 0x11a6453814f0da2 0x2aac38182131839 0x53c21f803108ca) (w 0x135c27e84fb08d2 0x84e45386d10266 0x76c21c848510d9 0x20cc36e840510f6))) (q (q (w 0xa2c2c289b50a32 0x11842348213116a 0x13f427d843f07aa 0x4cc45386d109ae) (w 0x114440b814f1136 0xa2e0358ac28427 0x30740dc81050179 0x20ca05ec6d11556)) (q (w 0xe2c1c8886d17aa 0xc146548856820b 0x2f4464443f85b6 0x22d42f584f10e06) (w 0x2f645382130a46 0x34c230c66114fd 0x80636882210402 0x84c29184611169)))))) (q (q (q (w 0x12945b84461914e 0x752232c5bd1556 0x6f41db845b0166 0x20fc446857f06fe) (w 0x7c40f381fb1066 0x17401e8182837b 0x241c077839883ab 0x1f343b081d5177e)) (q (w 0x17fc160867d0fa2 0x2b9429084050c06 0x21b40de84650b2e 0x8141318223043e) (w 0x6f6345855d09ae 0x21ec5cf87a51555 0x8141368237047e 0x6f442b806b0d8a))) (q (w 0x1adc2e680d31186 0x2a3410084610bda 0x148c45a86d1017a 0x226c45381330426) (w 0x10d42288817029e 0x2f4368846101a6 0x1bd914e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,1085473625350676639),(2,138551418609845),(3,220453289377796),(9,2072663),(11,31435797993665150559920133),(12,8523251547150365376681),(14,138553498411104),(16,515045625780947563244552421521),(20,98967322140813),(21,9113790571682171748500),(25,139103321989303),(27,716156463525970052),(28,31435871794176983291863047),(31,3800421132487614603289),(32,139103053717710),(37,105015575683230),(40,74357498236005667501695111),(43,16979255381),(45,16978968604),(47,106115154387101),(50,596757224602989712116029792265),(54,6715317487940734992405),(55,4888516330822665503396764843049092),(56,6641530511650326749316),(57,123709488226505),(62,7969822201690033627269),(63,65289853509024612403519621),(68,596756922851208703378961391785),(69,8301940157861751627911),(72,7379454324941129851014),(73,184664628830322705),(74,60452120854442834489688084),(75,8892402623947866505385),(76,27203967239142594794635270),(77,563003835598651442),(78,7674638263315883761806),(80,9335065931074456182985),(81,71939609662750368669941926),(82,15436906601),(83,1842018978516606982),(84,72846488530926476014780590),(86,8301967182756440096913),(87,119860794851527),(91,1139534415212847257),(92,1139534415481471191),(93,1085491220020125903),(94,8560320692726621577300),(95,38551912253738524056602089324346114201),(96,76169447903185738757177374),(97,85767611670581),(100,1013428677307343007),(102,85772108210197),(103,8892344063958235553945),(104,68010047270111171421732997),(105,9003096605238333579460),(106,562997787881611289),(107,810733705034899477),(109,108312298430598),(114,9076811512392852299977),(115,3800421130838347161625),(116,968373436022988947),(120,1824004580007124998),(122,1085493417432424617),(123,65289853400920626946105497),(128,74357793388417197140459718),(130,139101173219353),(133,139101174423721),(134,74357830281905344559308966),(138,9335137995816191819944),(147,117110136283270),(149,1071984270166769830),(151,76473450452714097404715028),(153,1031442523242012756),(154,247715573369307155),(155,3984965150914137202761),(160,1013428677844263057),(163,990910679572848773),(164,118208171532420),(166,4949482416688578056022604863799428),(167,1031442525658062932),(168,391843407506776071),(169,1139534415280079054),(171,604184865318429938479321612437),(173,7933059319581075726472),(174,1112516666678870180),(175,139092516306972),(181,247727118979670041),(183,40047699464041621140919992578110488745),(184,64986884076261718724280470),(195,869295894964773023),(196,73752924596187168736092313),(199,7674764365754650468494),(202,1085493418036633764),(203,391830211957825556),(204,1040457421158785193),(205,65289853472986468395065491),(206,3837283095438648614929),(207,139103322218702),(208,74356280539203979342659716),(209,959367336615452819),(211,83568588415029),(212,68010047315149916877668502),(213,86871888846994),(215,1966272),(217,1085491218744680472),(218,626466576952128180762808254664),(219,391842306719981593),(220,626471413245774516029014679720),(221,8892393620597171101872),(222,596757225082668112833630355540),(224,67405731727066671241920652),(226,74355727132375418844422291),(227,70126147164368727669645445),(228,8560302678328783478967),(229,824242854582960260),(230,609136323133382041685091147919),(231,609138438938101360918879723692),(232,328778717394550801),(233,1013430876867518665),(237,30240126771225),(239,46732935602205),(240,8449568167941815607444),(244,85767611654165),(245,1085491220154228889),(246,139104798736604),(249,436871705521209361),(250,72846340961482983658324144),(251,69218862422772157221511304),(252,1040457422299799716),(254,139105066926284),(255,98967322140804),(257,105015844151468),(260,3837386693621563334694),(263,8560320698774204096645),(264,3726481018959689728004),(265,1031443076353400916),(266,722988418740655753939327975428),(267,1764713253186938012756388855562244),(268,105015642783903),(270,70124486732196270763475077),(272,15436677225),(284,17531453724441157293981700),(285,9335137996365948010660),(288,463926292795170823),(289,468430989786751023),(291,76473450452700896352968724),(292,15302197353),(293,574474002033391393988452622470),(294,31435871731112847029379097),(295,16107503721),(297,3837386685927398170694),(306,3837377671029682503685),(308,40546159957511018193840255936633307289),(312,1103503968993730758),(320,9076653871010919268502),(323,98961751203865),(324,788159074599600134),(325,31435871668052554829561881),(326,76473561146694288360972489),(332,1139543212379906212),(333,1085498917339742412),(335,3837206519949386104840),(338,76171219038349435975893196),(340,9076883578784056991945),(346,1085497268139057319),(347,8302025743299115393181),(348,69521167687169556727668870),(349,8560262142083443753095),(350,8892393620597372477615),(351,74357830277398995616235721),(353,2109625644049131875874698221133828),(355,81919253839896),(357,1031444175731146949),(358,4990069519117602404422251179262120),(360,3136275284443231625238),(361,626473529050466816413817823404),(363,1040455223679312073),(366,9003096605238333579428),(367,1139538264443338925),(368,2109623154869799301617614323761156),(369,65289853400920626140725397),(370,3837386691974577856580),(371,1031424932129742981),(373,3837314625581896466439),(374,3726625148993387438105),(375,1139534415213011077),(380,8892267488468435869836),(381,7859218305040390627481),(383,132505782591689),(390,51682885427219),(393,8892375605650314944687),(394,463901001410486280),(396,9003002018649833898131),(400,391859898906026009),(403,238718270792957957),(409,3210062261837581459476),(410,391830211957825544),(411,8892375592454497632431),(416,855785096552431766),(417,609136019573626447386241253544),(420,8523251547150365401238),(430,73753182891143744342892677),(432,76473561133181838802059428),(434,9076811516241478590662),(435,98966516178965),(436,1013428677710029001),(437,4990069520931544509144258372305071),(438,1139543211977121945),(439,126459139391593),(441,1013431976446271693),(444,9076897086833086128283),(445,74357830281905344760963279),(447,12953436317),(448,1013431976647655637),(450,1013430327178879189),(457,50583239565332),(459,224851335888900),(461,621519652645884097418803576988),(464,15436415081),(465,544758907138607916221458620452),(466,954878033323925636),(467,2535605752446502591130864111992836),(468,1013428126947205273),(471,9003002020299303198868),(472,1139516820946288807),(473,16980123700),(475,106115691282591),(478,13429734148748914237484),(479,611611296037914189755713912985),(480,8117540287063797563573),(482,609138438975003871658447847592),(484,76473450452711899523522708),(485,1139531116745236676),(486,1085473625417883807),(491,74356907769034882113806471),(492,74357239914028594649227399),(494,463901001746030614),(495,9039904513996642467990),(496,9999671349),(497,74357239927539943622721671),(498,139102583783488),(499,25390246441303524251942918),(500,2072790),(504,1139543209829392408),(513,40878710350326971185439954536978858139),(521,609140252142291278483858571411),(522,8117553797861740028052),(530,8191327264457945694343),(536,73752444949314404688797829),(537,596757225156468599929766781093),(543,72844311432262626429927449),(550,4706086069875033720009534223843460),(551,73753367372096930460573892),(552,1031442523242045524),(553,224306412503116),(577,1835133),(609,9335047902374241239068),(625,981902380739747991),(636,990910679573102740),(652,999917878962077846),(655,1013428127551529110),(683,7933050317332106633369),(760,1062977070777794724),(765,68726725247035),(787,16107995241),(805,1572989),(855,1022418282630906004),(857,139104060407987),(864,711654505246302225),(886,74357940935341591244529842),(903,213856219611140),(904,292764214899236889),(906,218254266122244),(909,222652312633348),(911,959366236768223379),(912,3984965149814021595204),(915,12953026612),(945,106111194005532),(949,222105241501740),(951,33852284393686771224117264),(956,74357498236005667501957255),(967,30830929165428868883472390),(972,217709342736460),(975,222108194734179),(978,106115691372716),(990,468429891147571241),(993,37480832969667857997201445),(995,2990405),(999,8892362091552025682056),(1002,8892362091551219982469),(1004,8560329705973257527462),(1018,9335137994714801275044),(1036,7822122094977765023765),(1042,954848886466691097),(1125,463922444504809545),(1128,46732935602201),(1131,999917878961578119),(1132,51682885394454),(1133,391847256133115935),(1134,7969952822025367494789),(1135,29140413816857),(1143,73753182891143743537709225),(1146,8523368657784919367830),(1147,73752777004220180550230217),(1148,16980123676),(1152,8117540287063462060180),(1153,1085491220020011161),(1155,30240126828564),(1157,990910129817165977),(1162,65289927187904617560326279),(1165,105015575634078),(1166,131407076188334),(1167,8892402627796627202245),(1171,118207768879236),(1172,100615582834820),(1173,84122774044726),(1175,8560320698775009566884),(1180,16980025518),(1181,3691421732),(1182,1966145),(1184,34088551882790),(1185,76473634987712128990462130),(1187,8412616123095850721344),(1188,869295894964723869),(1189,454914145604223049),(1190,810733700538114069),(1191,76171219038349435975631020),(1195,1040433780048076967),(1196,4058752127206357917734),(1198,12953493678),(1200,30240126844950),(1201,8560320698775009263749),(1203,3726571094801937383449),(1204,8449599696438547423365),(1205,1139528917520195737),(1206,972878684850667541),(1208,8301940157860812103828),(1210,9002984003701568995476),(1214,562996688168656916),(1216,963857191877664901),(1217,74357239914028594649227462),(1219,9076770979995400183955),(1220,972895730301067411),(1222,9076694401758298259591),(1223,131957435981998),(1225,8781695141208258961583),(1226,972878685790216327),(1227,73752444818694071368491141),(1229,132504104607901),(1230,1085473625417900189),(1233,1085491220154351823),(1234,1013428677844271263),(1235,1085491219751690447),(1236,1013431976647655581),(1237,1013430327178879133),(1239,972878684850667653),(1244,968391031027835033),(1245,887266306565939208),(1248,72846230177428602139115695),(1250,3837283095438514528273),(1253,106115691372725),(1254,132504104657077),(1255,8449437547608159715461),(1256,9076874545743393079471),(1260,9002839869819446468756),(1261,963870386419851397),(1262,9076897086833086128306),(1267,7859218307238809895077),(1268,65289853477490068022427795),(1271,869295894964830367),(1273,1139534415213011092),(1274,16980123822),(1275,562996688168853533),(1276,138550546129052),(1278,73752444949314401467441285),(1279,1576312652513779742),(1280,16913399873),(1283,2064497),(1284,9298185943824139460677),(1285,7896021713497137275014),(1286,125355601207437),(1292,125357748035653),(1294,15302459497),(1295,2064449),(1296,8892344075504718643407),(1297,66498890031610683836121220),(1301,3136320334185749331972),(1302,3726656680789190877209),(1308,106115690315806),(1309,391851654649405465),(1313,1026932878649893029),(1314,3837386691973973729321),(1315,65289669037080275546341511),(1316,1139528917520589001),(1321,328785314934104086),(1322,279253416822431769),(1325,1026930672377962578),(1327,1040453574143418569),(1329,3837386676580274069545),(1330,118209782145156),(1331,30239858483222),(1333,468430992672219143),(1340,468396903785209861),(1342,1482849),(1343,2064481),(1346,468429892825489444),(1350,9003002018100078477460),(1351,3837283095438648746009),(1353,108312969494662),(1354,3837359656632179695633),(1357,8412417914134711181333),(1358,1040449725718405270),(1359,7932969250889076744342),(1362,184661330094096391),(1363,132504104681649),(1365,1572961),(1368,106114751266832),(1369,247725469846462489),(1372,7969961829224622252167),(1373,50583642480708),(1376,468430992873914404),(1378,463926292258414633),(1379,72846304000439192561197192),(1380,604183655912936430039030988932),(1381,463926291520200745),(1383,981902929958609095),(1385,70125667467949770584162437),(1386,609136625549358428175966994566),(1387,8560262142083443769477),(1388,574473094970082798742581878982),(1389,73752444949314404689027219),(1390,65289669010057028514799751),(1392,8523395679932774531204),(1393,562996688168656921),(1395,4612154448320548937801),(1396,1067478469435760772),(1398,463901001544548359),(1401,1035950524204638342),(1404,1139548160853319900),(1406,1139543209829400759),(1407,7969961819877565210772),(1409,563017030409355341),(1410,3837377677628094857224),(1413,8892375604549595537584),(1414,1067410293070250052),(1415,905307647540011140),(1417,609136020532996765652469596294),(1418,7969822189595405721735),(1419,423386199433338911),(1420,454892702778163205),(1421,972878684850651271),(1426,73753367372096930460377261),(1428,9076770979996407218326),(1430,463922444504735766),(1431,8301994201055266668677),(1433,232759931426677612220204130308),(1435,8449622216635707965641),(1437,1035925232349929606),(1438,8892393620598513279152),(1439,1085491220154351817),(1442,9003002018649834406021),(1443,238708374383042582),(1444,8117540287063193264261),(1445,1085491220154384529),(1447,46732801359901),(1448,70126147096801536703266948),(1450,8449581680390569533588),(1451,9335065929974743187604),(1453,279253417023758361),(1454,9002984002601856114836),(1455,106115221553215),(1458,9076770979996205637767),(1460,70124818773587398310961287),(1461,72846340893922941463986312),(1462,549493036112338997),(1463,3691421716),(1464,8892393620597372362921),(1465,8449599694788474871961),(1466,8560158546096129646756),(1467,8191327264457945718919),(1469,1031441426146336915),(1476,8892362086054467592393),(1478,1049465172316979241),(1479,534855084371945943980223701127),(1480,83016819294246),(1481,752158315597078536),(1482,9076798003793396162710),(1484,72846340934460285912645768),(1485,7969898764532966408327),(1487,7932955736241568268438),(1488,1139543209829392537),(1490,8523224525002509721750),(1491,7859141737249454194841),(1495,8301940157860812103830),(1499,8523251547150365376678),(1500,589329584920792349826102902918),(1502,887308094182588581),(1506,123709689569481),(1507,423386197889835030),(1509,7859218300091782865044),(1513,3837377684775725768740),(1514,29139474292761),(1519,130618134431408136),(1522,1085491219550249117),(1525,123709823844559),(1526,1085491220020109513),(1527,7969862727489610219653),(1529,954875284611965093),(1530,9335137996365679403184),(1531,1085491220154351761),(1532,1085491220020134093),(1535,132506252427473),(1536,463926291520102436),(1537,3837386660635610390535),(1539,995412079304810661),(1545,2064624),(1547,1139510765578272796),(1550,1966177),(1554,47832447107091),(1559,7969961814929628668051),(1561,8301994201055266766984),(1562,138551418560681),(1563,1135013221721637033),(1566,1085491220154261661),(1568,1139534415213011140),(1569,8523409190731656716435),(1572,123709689569425),(1575,201761591705604),(1579,4058752127205888016406),(1580,4058752127205888040982),(1583,454892702778335252),(1585,1013430876867526809),(1587,7969898769482647806085),(1590,8560329705974398263431),(1594,16913006705),(1597,990909029500002437),(1598,66498890031625530464845957),(1600,391847256133115929),(1603,74356870835014338048475289),(1604,972878684850643080),(1605,463904850171043881),(1606,81915763957782),(1607,139625333820366856),(1608,382835107062530056),(1610,454893802491289620),(1612,604186074354943536044875022504),(1614,959350843269759108),(1615,1013431976244936861),(1620,3837251556495415607321),(1621,31131795439656287464644612),(1622,7969862735186191630484),(1624,31435871762645741338026025),(1625,4132570614954423861292),(1627,46733808017433),(1628,55528894382121),(1629,1035941177416278159),(1630,454910297112125460),(1632,454910296507981849),(1633,563005484866117705),(1635,3837377684775725506565),(1636,3837283095438514528281),(1642,8892402629996791070865),(1646,65289853400911829846261893),(1655,6789226075724599967846),(1663,72846304040972138493558980),(1665,12953493532),(1669,29140078370836),(1676,12952436764),(1685,55529028624425),(1686,29140413947945),(1690,1085491220154384602),(1693,45340178904179563020337176)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1970206 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a340de858d14fd 0x22d405e81330da2 0x307445382130a46 0x229c1098523116a) (w 0x6f664588c2817b 0x7c4419859114fd 0x148c45a8451102e 0x2f42f48a8d0426)) (q (w 0x75609988a70da2 0x20cc03580fb0309 0x1c9c322859110ae 0x2aac3818c1d1192) (w 0x114440b814f1136 0x2a341098523116a 0x229c36880bd0bd2 0x307205ec1d50266))) (q (q (w 0xf7442b41338c6e 0x8ac112887b10da 0x756098814902e6 0x20fc0f3813114a5) (w 0x53c44d80bd03aa 0x229c1098523116a 0x21ea0eac451102e 0x8944368a651276)) (q (w 0x8140ea88570446 0x1bac53f41d5817a 0x3c4ab80e10d92 0x87c31d8c6d0c22) (w 0x22d436884d7044a 0x143c28888a70a46 0x230c2e98213017a 0x14456a41fb83aa)))) (q (q (q (w 0x1462e988b50266 0x5cc41f81e70305 0x7ec42b806b00a2 0x144428781d51186) (w 0x148c45a80bd0262 0x226c22888170426 0x29fa028c8a7029e 0x135c27e80bd8d9a)) (q (w 0x29f4153822e8267 0x1b642118982829f 0x79e2bb845a83ab 0x2520a3c1470b02) (w 0x23dc5ae82b701d6 0x148c09884d70b02 0x10041e040958daa 0x25422d82d70aee))) (q (q (w 0x249c0a48233102e 0x22d429181d5028e 0x25642b84d7029e 0xf040eac3d51801) (w 0x7ee29188bd09ae 0x77464681d509f9 0x1b540fd85851066 0x5241198817107e)) (q (w 0x22f426b8205124e 0x25446188570262 0x1a5c60941d58a46 0x126c32682a10556) (w 0x9c4072822f0922 0x13f42d486ab0daa 0xc401682ef028e 0x25426b852303aa))))) (q (q (q (q (w 0x2540a788b4812b 0x14453e8232812b 0x94293818a829f 0xc409941d5805a) (w 0x7c40c24133805a 0x23242c8883301f6 0x1ac05e8a8d0e06 0x205c09985251136)) (q (w 0xb453e886d03aa 0x25442b814f0062 0xf7a05ec8a700a2 0xb40a384fd0b52) (w 0x1092099c52309ae 0x44c22d800f0b52 0xf0427e85810aee 0x135c09982330daa))) (q (q (w 0x300446141338a46 0x1ac0c2414f95c2 0x23dc0fdc89b03ab 0x169441f845b03ba) (w 0x20cc0a785a90b56 0x81407582c7024a 0x148c42b88bd09ae 0x8cc36a831f07aa)) (q (w 0x2f445a81330062 0x53e4538051012a 0x15dc100c51f08b5 0x53c27d8b5d1592) (w 0x4cc01882330daa 0x25405e88b50a46 0x25602888a709ae 0x2f636a82a70469)))) (q (q (q (w 0x2f456441338062 0x29fc45a40bd8062 0x15dc109c57d029f 0x230c0528ac08467) (w 0xa8645e820504e3 0x127c22482730255 0xa8452f86410926 0x13ec1198acf08b6)) (q (w 0x135c05e83ed0266 0x10fc06540bd87aa 0x10dc02c84a7118e 0x2a543fc84050872) (w 0xc140804133902e 0x9cc308410184ee 0x4cc08080cb04f2 0x173c3fc88c30db2))) (q (q (w 0x8142f18a950b9a 0x40645a881707aa 0x2e945cf83530785 0x11dc23681008267) (w 0x226c50e840108aa 0x2f429385250a46 0x4ca05ec031117a 0xa440b5887b04aa)) (q (w 0x8d440b8833051e 0x43c08880dd10da 0x1474213800f024e 0xc426b82050db2) (w 0x81413880bd09ea 0x14404a83d5117a 0x9c445e40dd914e 0x307431f8b708203)))))) (q (q (q (q (q (w 0x310c20088b508da 0x2aac1ea8101153a 0x16ac21388b5001e 0x2a74570851d15d2) (w 0x81406e81010db2 0x13d401883d509ae 0x229c0288095017a 0x406102890681bb)) (q (w 0x20cc0ee8c8d0179 0x20fc080886d024a 0x249c0a4887b102e 0x3ac06e813114ca) (w 0x1444538031017a 0x1b5456d4051812a 0x310460e88b4817b 0x16045fc40dd9826))) (q (q (w 0x4041c2845a8203 0x1c0c45a8125934e 0x376453805101ba 0x21ec483832d10d9) (w 0x25407582050216 0x310427e88b51556 0x135c06e88c90d9a 0x2232028c8a700a2)) (q (w 0x8140824095943e 0x22d43818aab1192 0x1442938523102e 0xb8c6564051914e) (w 0x22b4009800481bb 0x120a082c051000b 0x38400741338a5e 0x2f5402f883281c3)))) (q (q (q (w 0x12946644149840a 0x2f9464f83eb1136 0x1c0c60988b513fe 0x1c541cb87b10f12) (w 0x215c11782eb0bae 0xc3c46c85970292 0x2f5419188330d4e 0x22b400988c9040a)) (q (w 0x414153886d0262 0x26040e18011114e 0x226a008c17d00a2 0x215c11786350f9e) (w 0x1c0c60988b50006 0x944c080111192 0xa9c456817d0026 0xe4538051020a))) (q (q (w 0x30da008c30307a5 0x1e94001822d06a6 0x22b40098105054e 0xd4c008400380a2) (w 0x1614015834a8023 0xc8c41982370612 0x1ac31a826d17aa 0x9401687cf1136)) (q (w 0x8bc1168bbd0da2 0xa9c3d2801110ae 0x304c45a886d040a 0x22b400988c90e06) (w 0x1444538003000a 0x185c4a786268007 0x1a845428b02800b 0xec1cb833b08a6))))) (q (q (q (q (w 0x16842cf80f901da 0x2f1c0cb81831476 0xb5441f81dd000a 0x50c464839f076e) (w 0xd641e94005917a 0xbc41c48833000a 0x21ec111821b12ba 0x14445680130006)) (q (w 0x136c05e4005840a 0xae5dc869a8023 0xee43682051275 0x14076c93b10d9) (w 0x16001887b040a 0x172207cc5770829 0x106441f845b0b4e 0x20cc0328cff066a))) (q (q (w 0x22d45f2852f0982 0x19600988c90e06 0x1d621080750889 0x17b4032c66300c9) (w 0x93c44d85d307e6 0x185c1d086350492 0x41601d86d510ae 0x2f626d81330179)) (q (w 0xfcc45680131192 0x184627867c8267 0x9ac1368c5714ce 0x39c11f8411184a) (w 0x131403a40618286 0x230c03280d280eb 0x4cc007803500c2 0x814115864307e6)))) (q (q (q (w 0x19634586d5115a 0x7cc45a852f19fd 0x108431e80750ff2 0x142c243878e80eb) (w 0x195c29f80e78a12 0x178c2f284330d46 0x8c403a83d507da 0x215c1028009006a)) (q (w 0x18f42fc88bd085e 0x14fc0a880e680eb 0x10cc35286a30cae 0x279c1f685e30bca) (w 0x17e4217820507aa 0x2f400740e78c7a 0x2f600988c9044e 0x1fe455884c50195))) (q (q (w 0x14bc5cc41338d16 0x9409981f3116a 0x1d407380bd0462 0x50c00988c90c7a) (w 0x4140328a0d117a 0x1d642b88ad0076 0x1d4461824100c1 0x215c1028065117a)) (q (w 0x1a2c45681050076 0x1960e88d0280c3 0x136427e40759136 0x131c25f853d08b6) (w 0x2f606280cb092e 0x14f422d84d91591 0x31c25a84c7097e 0x283401280910086))))))) (q (q (q (q (q (q (w 0x2f425f8a428087 0x1d43fc80430196 0x10e36a817d141a 0x17ac66484a50d39) (w 0x53a03ac63707aa 0x7d2048c8ad0026 0x1fe404880f9098e 0x1b5406986630c6e)) (q (w 0x3ac021807500ca 0x32a419988c305b6 0x814030889b007e 0x41401d88570286) (w 0x21ec0028c13115a 0x22b445380130006 0x22b4009809500a2 0xca4163400380a2))) (q (q (w 0x16001820501d6 0x2dec3ea8b0f0f9d 0x22b40098a1e8077 0xb45f7404380a2) (w 0x21ec49580dc805b 0x66c076406186be 0x8145e58b1b02f6 0x184198835f01ee)) (q (w 0x304a030c531005a 0x87c61a835f00de 0x632032c531005a 0x186298835f00c2) (w 0x265408f80650469 0x184087800f00ee 0x4c298802d054e 0xd7c02888ad114e)))) (q (q (q (w 0xc40b8043111a 0x22b400988c90906 0x144048402d80a2 0x312417a802080c3) (w 0x16042bb808f08b6 0x3c511823116f6 0xa9c4ae8389004a 0xb1c1ad8c331636)) (q (w 0x229c298802d10da 0x205c021888d00c2 0xc7c0ff40218006 0x16b44d18c1280cb) (w 0x62c619835513b6 0x4c0328025028e 0x840028531115a 0x10c446802d00c2))) (q (q (w 0x229c0288003102e 0xe8420582c28007 0x265436d889b19de 0x24ac1aa83d70116) (w 0x82c18486a510f6 0xca41928b6f1a16 0xb1c087800f10ae 0x229c298817d01d6)) (q (w 0x5f44958d3a800b 0x22f401d8c128043 0x10bc010830b1972 0x8642b88a70b62) (w 0x1641338b910315 0x304c31b8b50805b 0xf5420584fd1186 0x18d4009843d0876))))) (q (q (q (q (w 0xee45386d110ae 0xa7a021c45f07d5 0x17ec1d382170472 0x82c2b884630df2) (w 0x114c269809a80a3 0x102c203879f00a2 0xb401d80430872 0x22f438d83970f12)) (q (w 0x32e40a8820b01e6 0xc2c49d8b6f1a5a 0x18d400988c9063e 0x24ac656403b90ae) (w 0x14c42e5405190f6 0xebc62440618b0a 0x271420087f90da2 0xf5403084a508da))) (q (q (w 0xec419858509f2 0x14442b842f0c6a 0xee4538531000a 0x4c01d80211135) (w 0x382010c005078e 0xd6c5d3818d1636 0xc002802110da 0x4c04a88a70a62)) (q (w 0x287c1b6893c800b 0xd5448a4021914e 0x2dc0928c128077 0x144568021111a) (w 0x91a002c8a70a62 0x8627684eb07aa 0x9fa028c5a51729 0x33fa030c3590606)))) (q (q (q (w 0xfd42184065883a 0x136c08984fa80df 0x1a9c4fb40758daa 0x19ac0dd408b969e) (w 0x115422c85928123 0x2f616a82948137 0x4a2062cacf0a39 0x2fe422d40c78012)) (q (w 0x1a6c15780bc81bb 0x10e205ec3710d3a 0xbdc34440e1881e 0x253a073c69d0d26) (w 0x3b61bf838d0d06 0x1bba07bc99b1291 0x3e61bc86c90ab2 0xa02082c4b91615))) (q (q (w 0xdea089c6dd076a 0x198c06941338db2 0x5cc36e8520828f 0x18c02e87148293) (w 0x5ae5358aec82a3 0x2ae17a80ab031d 0x4ca0b9c083161d 0x5b41a341338c6e)) (q (w 0x7da0c5c6dd063a 0x33520c7c07b0836 0x4744fe4197860e 0x31e00680c6823b) (w 0x36e27b80db0ab5 0x6ee36883fd1519 0x80a0f9c48104a5 0x10a0fac3710546)))))) (q (q (q (q (q (w 0xa742ee83bd0f8e 0x4c500401f803e 0x1b6c21087788087 0x8a415785ee83ef) (w 0x80e36985d303ff 0x9644c982d50695 0xafc339421b8db6 0x17cc2f7847507fe)) (q (w 0x1b6c1a483830656 0xa4400586d30ba6 0xdc427080e309b6 0xc5c2e986db13ba) (w 0x7fc14a400b8da6 0x2c36985d304b2 0x7fe36981fe844f 0x1b24609828d03f9))) (q (q (w 0x86c0b680e30852 0x126c0ff8295021a 0x2c11387d90c1a 0xc5c2e986db001a) (w 0x55c4e7400b8da6 0x38e369822b041e 0x684308825d001d 0xc5c2e986db01c6)) (q (w 0x18d444d40e38016 0x83c007415790ae 0x431a889b03ee 0xd3c4568857114e) (w 0x38e071800b0ba6 0x116a0fbc6d31649 0x1b2426c82cb089e 0x10a4029834b06ee)))) (q (q (q (w 0xa5436983170c12 0x38c2e9831303ee 0x3a0fec6810db6 0x139400141ff92c6) (w 0x7f4308825d03fe 0x1b6c07185d30016 0x3c11581fe83fb 0x174c306825d03ff)) (q (w 0x89e36d80e30016 0x263a117c22b001d 0x9743ec80530436 0x2c18b85d303fe) (w 0x7e20ffc22701c6 0x7fc0fe81f98006 0x38e07184e5044e 0x7f636d84270ef1))) (q (q (w 0x116c1c186810ce5 0x3c54983fb0bde 0x17ca0ffc6d30ba6 0xa5437681ff045e) (w 0x184430582590406 0x2c36983170db6 0x7fe2e980e303fa 0x96408686fb0ce5)) (q (w 0x1bb426e82950d92 0x17cc2f783fb08b6 0x1b6c101800f0456 0x7f400586d3062e) (w 0x38c0ff84230ba6 0xddc33686ee8017 0xd340d740e388ae 0x109c303800f0316))))) (q (q (q (q (w 0x304a0c5c00b0c6e 0x250a0fec00b0c6e 0xfec1b041ff89ba 0x8ac0fe81ff08b6) (w 0xc5c2e986db0316 0x5e20c5c4230da6 0x2edc4c683470776 0x5e618b86db069a)) (q (w 0xd1c3d280d913b1 0x21fc1a68179176e 0x7f618b86db0e12 0xb9c1a88929068d) (w 0x1b4c18b86db03fa 0x7f60c5800b0c0e 0xb9c1a881c50341 0x1e940d741a1862e))) (q (q (w 0xe6a0e2c31713b2 0x3c1158121005e 0x1b240e280d902f2 0xd1c214845909c6) (w 0xc5c2e98bb7131a 0x181c0d086390da6 0x62c36d800b0c6e 0x43848880805f)) (q (w 0xd340c5800b0c2e 0x22aa017c1fd005e 0x62c01788a30002 0xbe00586370c2e) (w 0xd2c0298169001d 0xc5c11582290432 0x2c31b804280a7 0xd344e58bb68087)))) (q (q (q (w 0x10c4444121862e 0x18dc30381211156 0x5a638480438016 0x10c0b483e518e9) (w 0x10e00586070242 0x1544090c47908b5 0x5a636981bb06ba 0x17d42c780530359)) (q (w 0x15641fc80e309fe 0x1c7c2098b9f0806 0x1b240b4800f02da 0x109c21184d7024e) (w 0x1b6c303802f0086 0x2c36983170ba6 0x10e4e881ce805f 0x14e63a8a011111))) (q (q (w 0x2c31b838b035d 0x25741c3804281c7 0xc5c36d834d06fa 0x38c029402f805e) (w 0x2e017800b0c6e 0x7660e801d1161 0x31a014c02908f9 0x136427e84f70afe)) (q (w 0x10e07d8bde805f 0x19840698c070531 0x3c42688cbc80a7 0x18c3a587530e1e) (w 0xb3c12f40e380ba 0x4ac25186db009a 0x1b440c4404d8c16 0x49e29788f681e3)))))))) (q (q (q (q (q (q (q (w 0x4120b4c4dd07c5 0x14a403241058c86 0x30601980c080cb 0x9320bcc6291609) (w 0x7d405e41898c4a 0xee0b1803a817b 0x8220b1c6b505a5 0x1894145418b8c3a)) (q (w 0x5be147816e8343 0xe20ddc6d104d1 0x2fc07a40398c32 0x15c60940bf843e) (w 0xdf44ab806081eb 0x1862e981f70446 0x3d403080570129 0x3d20e2c0010c2e))) (q (q (w 0x234443d41cf8366 0x620fec86d03ef 0xa5418d87a506a6 0x7f43828313111a) (w 0x185c02b821f1192 0x7142e980f50002 0xd4c13f4019839e 0x2324382888d0606)) (q (w 0x185c0fe805704aa 0x640e781c50002 0xa40ca401981ea 0x106402640298cc6) (w 0x65626086810b5a 0x20fa0a3c3ef028d 0x65443d8597162e 0xa6c22d8419009a)))) (q (q (q (w 0x3d426080010c2e 0xf12026c0190ba6 0x65634b860d0592 0x21b40e2c9f71065) (w 0x1b4c01485891192 0x15c02683ef028e 0x6407a84c1099a 0x16241b384ea809b)) (q (w 0x116c1f780290aba 0x13400586db0552 0x174c07a84c1099a 0xdfc44640198032) (w 0xc4c02b88c90e0a 0x3d400086170ba6 0x1334005886d038a 0x205a005c0571192))) (q (q (w 0x15c464883301aa 0x7ac2a789028053 0x3d400c8029009b 0x15ec48180f48053) (w 0x287c1c4888c81ab 0x35440b81fd00ae 0x2e00c800b0052 0x25f200cc389050d)) (q (w 0x64014c833019a 0x13340be8a1f111a 0x6cc43d80571192 0x2c00083a101ea) (w 0xd5c4948bae8033 0x35600c83f7102e 0x3d406a80cf102d 0x33e000800b0742))))) (q (q (q (q (w 0x287c446805f0051 0x133402b80010742 0x33c0be80190016 0x30419088308053) (w 0x15c345888b00be 0x23043118855143e 0x3d400080570052 0x2e06780190016)) (q (w 0xa9200cc001014a 0xabc33a4029923e 0x21b202fc3030d3a 0x232404580a586fa) (w 0x3b4419408b80ae 0x17c33582950116 0xc0c34e80970d06 0x1304000861700ae))) (q (q (w 0x25400c800b01ea 0x2c00080570492 0x6625884a28017 0x1b4c0cc82230299) (w 0xd4c325405f8ba6 0x140c464887b0112 0x69a044c0f500ae 0x15c04a830316d2)) (q (w 0x22407a80010c2e 0x17c43682570016 0x2c000861709ca 0x2c00081570012) (w 0x17e0058001143a 0x2260058a1d0001 0x215c125806103f9 0x287c446889b0c6a)))) (q (q (q (w 0x430b80570a06 0x174c02f800b01ea 0x2fc14a405f8112 0xdc425884bb02de) (w 0xd7c18183d3017a 0x226c40b863510ae 0x17c30b8a1f111a 0x15c00084e50a06)) (q (w 0x884044800b01ea 0x116a000c0010016 0x19409982d707de 0x215c56588bc8017) (w 0x4fc053405f9186 0x4d2030c1850306 0x18c02e8397014e 0x44418c405d80c2))) (q (q (w 0x88c1d2819480c3 0x174c36c860b0456 0x1b4c31b80d305ba 0x16ac1b989a48113) (w 0x25e0ba8b9e8117 0xe02002c005102d 0x11bc2e440bf8b4e 0x54407040c18b8a)) (q (w 0x134417287991456 0x11cc56c40cf899e 0x16145a440d58882 0x6942bd855a81eb) (w 0x13642bb8b368267 0x51e24f845a826b 0xa120a6c0850439 0x13c16c4151844a)))))) (q (q (q (q (q (w 0x13e31b825b0256 0x1b5408e86c7132d 0x133c268809882af 0x2e6a04cc4ef09d6) (w 0x28aa0b7c1650a5a 0x18b43518ae7198e 0xac423d8674832b 0x6964e883428333)) (q (w 0x24ba0e2c08515a5 0x73e3618b51004a 0x2a3a0fec6d105b9 0x1a8c10a42038c6a) (w 0x61465e806301c6 0x546042815081c7 0x323a071c1ef01c5 0x127465d420980ce))) (q (q (w 0x8664ae886c842b 0x86e00987031149 0x8760b483d908b5 0x4ca076c3d101d9) (w 0x16142e241338b4e 0x88e2c08900843f 0x110a112c41b0881 0x19d202ac055008e)) (q (w 0x2cf40a881c5029a 0xcc1a983030c92 0x11e433a414d8982 0x18f420e8ad682a3) (w 0x724344869a838b 0xd942ca41c98982 0x1164113c5a903a6 0x1a64344891d08aa)))) (q (q (q (w 0x1e941dc83cf055e 0x8a636e84c10066 0x8a41e982f70599 0x13040e2899d0dba) (w 0x542114c529029a 0x190c2e58033055e 0x1a220a8c4c10a52 0x7240a88699134e)) (q (w 0x5462608529038a 0x269c2e5858908b5 0x14a44fc81c99356 0xd3401981510982) (w 0x105c11341518452 0x229a113c45508b2 0x160402c88171922 0x4c4289845b01a2))) (q (q (w 0x17242e581130b4a 0x240a88aa71676 0x21b41aa81c5029a 0x7241138229069a) (w 0xcc36e84c10a52 0x21b44a6881881a3 0x24618080908227 0x22b40a6c001114d)) (q (w 0x2fb20e2c0d102a3 0x7160e281c98b02 0x10b4011863d1731 0x116c2bb8c7d09f2) (w 0xfd429780090982 0x8a620c8cfe844f 0x8ae2608af30b91 0xfd411382290012))))) (q (q (q (q (w 0x1b043f142298a5e 0x20fc09e83350306 0xf1c4c08d3b00b2 0x22b401185b10662) (w 0x1fc22180830192 0x3d41fa82270452 0x172a03fc4c10a5e 0x542041c5c90a9e)) (q (w 0x231c06881c500fe 0x34619a883e80ff 0x20ca07ac9cd10d9 0x1304221805901a2) (w 0x3d2068cbe50a5e 0xa4324863d00be 0x126406883d507e6 0xcc2e480c9093e))) (q (q (w 0xd02014c52f0982 0x116a022c047008a 0x12014c1510052 0x54401481b309ca) (w 0x54429784c10106 0x1603f88c7115a 0x5b44c48051159d 0x802014c6dd0a52)) (q (w 0x1b74294817502d2 0x17c014800e80bf 0xda2002c07f000a 0x11cc2e540298a52) (w 0x5d42608b9f00aa 0x1562948ab90d8e 0xee4553866b0151 0x15402fc3b50f4a)))) (q (q (q (w 0x17a02ac4550982 0xa436b405f88aa 0x41437785d50d92 0xcc1308b3b0526) (w 0x17c54f8b9f08ae 0xc740b684c109be 0x1b742fc8055001e 0x5b402f834506a6)) (q (w 0x17e402a800f063a 0x230a014c6dd0982 0x11c5cf40558c7a 0x2b1c4c486c7001e) (w 0x1e94461841d11ea 0x14a426080550122 0x88a014c02914ca 0x7240a840478a5e))) (q (q (w 0x231c03f80050052 0xe2c0a780059136 0xee44fa402990da 0x119c60183e680ab) (w 0x40c07d85e1105a 0x1ef419486a5061e 0x84202fc20d1972 0x7c407d8039002e)) (q (w 0x17c428881b0b9e 0x5c02f884c802f 0xacc1c8836f117a 0x10741f4401793ea) (w 0x18f434182590256 0x141f889f5002e 0x5e01488c71136 0x205c18f81130651))))))) (q (q (q (q (q (q (w 0x116c3fa857d040a 0x25c0b6800f07ee 0x6941a5835507d2 0xad434a86b70d8a) (w 0x41419b81b91932 0x190c3658661022a 0xa418f889b002e 0xbdc1c8838f00aa)) (q (w 0x5e08588c713ea 0x702014c20d0745 0x116c61e8589013e 0xdc0c640398266) (w 0x54a01bcb1500fa 0x21b202ac1411892 0x5840c6405f8712 0x18c07f818080fb))) (q (q (w 0x1fe09d820880c7 0x6ea048c417171d 0x21b204bc53307e6 0xd6c436409f822e) (w 0x326197886c8153 0x21b2068c38710d9 0xc7c0944105823e 0x44e18f812c8217)) (q (w 0x21b208ac11b10d9 0x1b5443641178d9e 0x47e369886c8237 0x21b2094c35910d9) (w 0xd44436412d869e 0x50618b886c8267 0x21b20a9c31f0739 0xc7c1b141618706)))) (q (q (q (w 0x5b618f822c82d3 0x21b20bac32b10d9 0x26e44364183872a 0x6ce49c886c834b) (w 0x21b20dcc9cf10d9 0x282c43641bb8d5e 0x7164f4886c8383 0x21b20e4c8dd10d9)) (q (w 0x2dcc436420194fa 0x3a6074886c840b 0x2d42108cba710d9 0x242c4364223863e) (w 0x8a6617886c844f 0x21b20cdc19b10d9 0x319c436422d85f6 0x35e18f80d6845f))) (q (q (w 0x21b2107c20f10d9 0xf344364231877e 0x1c618f80708467 0x21b203ac07510d9) (w 0x4443642358782 0xbe18f802e8023 0x21b2063c31f018d 0xc7c0e740898112)) (q (w 0x55e0ab886c839f 0x21b211cc31f0899 0xc7c04b4037806e 0x4fe09f8aa4812f) (w 0x5541d583ad0ed5 0x1e003871b0e76 0xc9a021c0670085 0x154c0d640ff81fe))))) (q (q (q (q (w 0x2ae055821882ab 0x232421787010009 0x292404a41ad8066 0x16942e241ad835a) (w 0x1b74072852908b6 0x2ca20d6c1ad09ae 0x20ca120c41f15ba 0x76e43d881703b6)) (q (w 0x3a123cc7b1939 0x9040238b490222 0xfb426b81270d56 0x76a124c529096e) (w 0x9041238235035a 0xfb426b81270d56 0x9240238529096e 0x147c06d845a808f))) (q (q (w 0x1aac35a8b4500e2 0x1c602384d70a52 0x8740bb80510189 0x147c0d440518a52) (w 0x116a062c41f0a52 0x14540d5855b03a6 0x1ad45a2800f018a 0x135c29480510d56)) (q (w 0x2e52028c047035a 0x147c22d85a500e2 0x14a4006807501b2 0x16ac2e2400d808e) (w 0x36294800d00a2 0x312028c21d001d 0x31ec087800f02ca 0x145410f4071808e)))) (q (q (q (w 0x1c40068047018a 0x14a45a4800f0a52 0x144038800d0222 0x1c40068b490222) (w 0x3602384d70a52 0x87427c83f5001d 0x135c00684fb0d56 0x156a028c529008e)) (q (w 0x116c2d28b9501be 0x1aac35680e500a2 0x14a4023800d09f6 0x160c609400d89ae) (w 0x14a42d48b3f001a 0x342bb858108b6 0x14a426089a4801b 0x14607580c8808f))) (q (q (w 0x1c611e814b0679 0x115422c859517d5 0x198c32185ec80eb 0xbfc22540c587de) (w 0x4640f040c98c86 0x36e1f48c1281b3 0x14cc225864309ae 0x37e1f98b7b02e6)) (q (w 0x72072c46f0b25 0x11bc22d84af178a 0x72088c0df09b2 0x2f1408880970c86) (w 0x2ba04bc4d901be 0x191c477844708e2 0x1b0c29983f30da2 0x37c5bd817309b2)))))) (q (q (q (q (q (w 0x25c26b83e8815f 0x12bc06d4097815e 0x25c102846f08b6 0x25e26c84d701be) (w 0x16045e28a4708b5 0x1e407883f3026a 0x25c0378b7b001e 0x392057c6d10a66)) (q (w 0x146422180410a9e 0x14cc0b2841f0122 0x4c00e404180f2 0x3c0578041115a) (w 0x1b44299806f16f6 0xfcc04b80d901e2 0x106587844a803b 0x11bc03cc21308b5))) (q (q (w 0x10425784c101e2 0x2dec368806f0c86 0xfcc2998097003a 0x13042578078803b) (w 0x190c1f9844108de 0x26c0fc842c8083 0x10427285030026 0xf2c22d40798b62)) (q (w 0x23245c483f31492 0x1e603c88ad0e06 0x126c34d4091916a 0xaac0b6845b04ea) (w 0x1adc0ae85ed004a 0x130432183f30da2 0x25e3e78581026a 0x25c11585d3057d)))) (q (q (q (w 0x10404881350b02 0x8c0e78b548083 0x22d2011c3f3010a 0x10603c8041001a) (w 0x1ec06287cf0b25 0x2d541e482390d86 0x10400480c7005e 0x190c00e83f30da2)) (q (w 0x136c0e3810a8013 0x2427b84f90d86 0x190c00e83f30da2 0x1ec5b5845a8013) (w 0x1364111800f018a 0x13dc4b480610d86 0x2432183f30da2 0x3c257818e805f))) (q (q (w 0xfcc26d845b0446 0x12bc11240418c86 0x6fc5aa406188b6 0xbc2c7857f0082) (w 0x8c06440418012 0x24017857f0082 0x3a004c64307e6 0x461f980090022)) (q (w 0x8e03084b90575 0xbe10786c30391 0xbc1f980230021 0x53a004c6430012) (w 0xfcc00483cb026a 0x24297814e8013 0x26004852507d2 0x6ca008c4d908b5))))) (q (q (q (q (w 0x1a9c0104023857a 0x33a010c107169e 0x562768181002a 0xbe21e848102f1) (w 0x282020c0fd01c5 0x215a030c5290172 0x2dc1f4407986be 0x20240ef87fa80f7)) (q (w 0x2161c8830b104a 0x148c5ab80eb0649 0x2141f4830b09ae 0x203a03dc3b300f6) (w 0x2164a584eb1536 0x4da048c3ab11b5 0x14ac5f740978c36 0x249c20f8b288137))) (q (q (w 0x8c40e281c9001e 0x149c054822d003a 0xecc0a7401d89ae 0x2b2408e8c330143) (w 0x149c082811b0152 0x76456801d09ae 0x17c052815501d1 0x149c03e8227001e)) (q (w 0x2c6a057c1050152 0x31629381050152 0x31405783fd0039 0xf4a00ec8ad034a) (w 0xcec1cf8c13154e 0x2be37c86a110f6 0xc2435381b914b5 0x13a40178194818b)))) (q (q (q (w 0xbe31a8a19117a 0x1c4017811f0be9 0x20fc0578651018a 0x20ca038c1bb10f6) (w 0x215c1d980710ade 0x29402f802700b2 0x4c4453889b004a 0x6340c988c900fa)) (q (w 0xecc295822f15fe 0x2a408a88b50136 0x3a012c01d115a 0x22d4054852b0452) (w 0x298a012c8ad004a 0x2ffc4e040278c42 0x1642b78c13005e 0x226c41988a710ae))) (q (q (w 0x16942d4845b0432 0x64404f807711ae 0x5bc4648b1b02ca 0x2a401a80b70a56) (w 0x22b400e8025116a 0x16ba00ec7270e06 0x2a40bd81c500ea 0x17c1d9801d0a06)) (q (w 0x8cc02681eb0a6a 0xecc50340258152 0x2c6c0c68025118e 0x9629a80a912e2) (w 0x2a40018211114d 0x7428181c10002 0xdc054818d1636 0x400e40358152))))))))) (q (q (q (q (q (q (q (q (w 0xd42988150806f 0x23a01ac01d0a06 0x30cc29881571636 0x53400e404d8152) (w 0xd60128035009a 0x27bc0bd819b114d 0x136068850304ea 0x532038cb750431)) (q (w 0x140c054817b0336 0x9ec1e983b7003a 0x64c0c6804d00e2 0x344054801d1636) (w 0x960128035006e 0x7401285310299 0x3d460940258142 0x532012c3b3004a))) (q (q (w 0xd600e8025020a 0x41400e821b113d 0x53a012c025006a 0x600e800100ae) (w 0x9200ec07710ad 0x12ec63140018002 0xec15c40258b12 0xde0b28190806b)) (q (w 0x136296815b001e 0x215a02bcb5b10f5 0x14bc1b440718c92 0x1be299806e80eb) (w 0x13a029c6cb00a5 0x2e402a404f8d06 0x1de0848b1880ab 0x8a03ec05f0155)))) (q (q (q (w 0x82c10b40238dfa 0x26e17e8856811f 0x215a04fc30310ad 0x18fc42b40a18c8a) (w 0x2a61a98856814b 0x215a055c12910ad 0x21c42b40af85e6 0x2360468856810f)) (q (w 0x215a040c08110ad 0x94442b40c5825a 0x32612a8856818f 0x215a067c27f10ad) (w 0xa0c42b40d984fa 0x37e131816c81b7 0x1dba071c26302d1 0x1fc3888ab30622))) (q (q (w 0x3a604f80da81cb 0x116a078c0a907a5 0x2a407441058202 0x42607e8bde81d3) (w 0xa52085c5a703ad 0x17c204dc09b015e 0x1a72088c66307f2 0x12ec331809f0142)) (q (w 0x4660878cac822b 0x64208ec081165d 0x462093cc890396 0x114007411982b2) (w 0x740074045824e 0x2d945894127824e 0x59c36e83410aae 0x7600e80368253))))) (q (q (q (q (w 0xc3c655803d05c1 0x83462f82650302 0x337201bc96700d6 0x1e400e403d8102) (w 0x82c53c8906803b 0x8fc6458d2d000e 0x4b60a2814b0616 0x25c56082e50f85)) (q (w 0x15a41c941358b9e 0x41c8883303d2 0xc1d880ce828b 0x5140528079013e) (w 0x53603c8afc8297 0x1e4046806f0099 0x4c44b0404d89ae 0x3640078237007a))) (q (q (w 0x25d201ec52702b6 0x1fe408784a91376 0x1640408087001e 0x134110889b007a) (w 0x229c3668527003a 0x53443d81450006 0x404f80790296 0x1c1ea80e0803b)) (q (w 0x6c103802d12ea 0x2dbc49d80eb01e6 0x226c11f894107ba 0xa6400488c30442) (w 0x25ac4198d2b117a 0xc45386cd0a4e 0x443d830b02fa 0xe440614007911a)))) (q (q (q (w 0x74003800110f6 0x53c44683e90026 0xe4a003c8b50e16 0x1a00dc569020e) (w 0x22d4385888d1742 0x7c447c4007829e 0x1c2c1c8888c803b 0x22f2016c8b5029e)) (q (w 0x2443d803d9a56 0x3ec0ea889b002e 0x74383802d1066 0x53c0038817114e) (w 0xecc45a870b111a 0x22d40a7870b111a 0x21ec0548170802f 0x2d1c184830b0262))) (q (q (w 0x20cc1c780fb064a 0x5c1d9801d0722 0x1c2c446814f07d2 0x1e45a8007102e) (w 0x5e05280c70219 0xe44419801b0401 0x22d40a7870b111a 0x22d438388c7000e)) (q (w 0x6e11f8958800f 0x17b411d8bf517e5 0x2be41ba86bd0136 0x7605086cb0cc2) (w 0x26c0b081e90725 0x162c0cf84b10d3a 0x229c003801d0aba 0x18449e80a10cc2)))))) (q (q (q (q (q (w 0xb600988ad000e 0x13603482e90629 0x205c06681030305 0x171c2d5883e80df) (w 0x205c03781d503ca 0x22b422d84bb18c6 0x20644d80070026 0x1c57c86e90176)) (q (w 0x321a043c013115a 0x8dc36e81410266 0xba4026826f10f6 0x14ac5fb87f900d2) (w 0x752026c635000e 0x205c037806983de 0x20cc2d48021009a 0x230c043858b033e))) (q (q (w 0x226c0038013115a 0x6cc34180888043 0xc457c816301be 0xa64069805305be) (w 0x22b401086370ba6 0x24f433088a70026 0x1c030802d0d96 0x2aea010c013115a)) (q (w 0x372016c1350ac6 0x22b4003852b0172 0x10402d40318026 0x16a45104041996e) (w 0x16e2958031009b 0x1c020806f902e 0x269a020c013115a 0x22b4043c19f0a56)))) (q (q (q (w 0x205a044c0070026 0x162c4198089145a 0xaf2044c0070aba 0x1acc0ff80810962) (w 0x6cc04b865103da 0x1045c68acb022e 0x1c46185d50112 0x286445e8013115a)) (q (w 0x1a52020c89b143a 0x5c05785cd161a 0x1ba040c0a50d06 0x1c04081b3196e) (w 0x1be00988ad0db2 0x20cc06681ef03f5 0xc440b82ed0306 0x1c03780bb1136))) (q (q (w 0x1c82018c013115a 0x157405286930ca2 0x28c16780b480df 0x14ac5fb8b770752) (w 0x662d484230032 0x6440b80cd00d1 0x20cc14d84b100de 0x161c2c58579033e)) (q (w 0x286450e80410062 0x4c45680071136 0x229c0108061117a 0x4c4568007127a) (w 0xc63518a6a8043 0x21fc03d803310e5 0x1ec019887a8083 0x22b2030c007035e))))) (q (q (q (q (w 0x184003801300b6 0x4bc1ea8cb680b7 0x330444240698206 0x20da037c87d00d2) (w 0x1fac0ee8b4b0b56 0x1ac07e8109030a 0x4c456801d02be 0x21f403080070082)) (q (w 0x7fc22d401d8042 0x19740f686b308ba 0x2f4c3e48651053a 0x1bc4437805d012e) (w 0xdaa02ec5cf0c42 0x3f40ea80af018a 0x7fc22d866702be 0x22b402e86dd0282))) (q (q (w 0x1c01080410026 0x1840d981170d16 0x20dc0ee815e80bb 0x1c02e85c70b56) (w 0x1760108013115a 0x131c3f580670879 0x1c010805d094a 0x26a02ec62100c2)) (q (w 0x2063498699171a 0x1a140408651026d 0x22144a3805d0962 0x6cc0b0801d0baa) (w 0x221c402862100de 0x1c010804110fa 0x21d200ec05b00c2 0x21c440180691982)))) (q (q (q (w 0x1ec02ec0330766 0x84020805b003a 0x21c00ec061000e 0x1c0308013115a) (w 0x1a607e839280b7 0x262011c0a10045 0x1ac0c084eb0062 0x28b444240318c42)) (q (w 0x3f403480310046 0x221c261805b100a 0x8402085b110fa 0x67c258847f0aba) (w 0x8e0038061003a 0xcc03683930765 0x162c011807b016e 0x4c456801d0aba))) (q (q (w 0x7600380210082 0x172011c0211119 0x104011807b016e 0x22b403080070042) (w 0x28b440240238026 0x16c443e84c3110a 0x28b443a405b8aba 0xcc4018871103e)) (q (w 0x1a0400c805b00f6 0x15742c5819f00a6 0x4c456801d0046 0x18400380210082) (w 0x22b429485ca8033 0x1c00c84c10026 0x1cc0cf401d80c2 0x22b40038019003a))))))) (q (q (q (q (q (q (w 0x4040da40198026 0x135c0d7804d0596 0x2e4620800d0b06 0x4c45680190a46) (w 0x2f7c60b401d800e 0x19c1e389f301d6 0x21c429180550fd2 0xcc4018019001a)) (q (w 0x22b400e80b700f6 0x254009c0070026 0x21e45ad883c8033 0x4c609401d902a) (w 0x8e03c83d28043 0x2db40b582e51455 0xc2c1ed85cf00ee 0x20244088803101e))) (q (q (w 0x1bcc1ed87208067 0x2024019880f0dea 0x10629885c88067 0x229a026c56f0725) (w 0x542029c87b034e 0x229a02ac0070a56 0x1a02dc87b0186 0x26a402d405d82a2)) (q (w 0x1544d380c108b6 0x174010800700a6 0x27c011805280b7 0x4b2029c0210032) (w 0xc2c11f83dd1566 0x14c43d88c3107e 0x884003805b0b56 0x54a029c05d0a06)))) (q (q (q (w 0x18663183710b12 0x740198cc11179 0x64009811500c2 0xe7c44d88a70442) (w 0x117402985ab0096 0x16a42d2845b0976 0x84003805d00b6 0x740de887a803b)) (q (w 0x67200ec053073e 0x230c40b87f90816 0x2d2c29184a5115a 0x76c2c2821f0b8e) (w 0x88444d8021000e 0x16940824033803a 0x2cb2025c5230b52 0x22b443d88c30286))) (q (q (w 0x205c01985970096 0x7444d80070046 0x14e00c8021013e 0x4042e284b103cd) (w 0x116a020c5310082 0x148c04580bf134e 0x205c02b883e80b7 0x22b46408a3880c3)) (q (w 0x205c03081c300b6 0x740108019000e 0xf840c64061873e 0xca034cbc70262) (w 0x7401080070082 0x226c65888c28067 0x12c456406d8442 0x84003805300da))))) (q (q (q (q (w 0xcc2cb801d10f6 0x1b403c806880a7 0x184298804b115a 0xcc2cb8053073e) (w 0x8400c8007003a 0x1fc3fb401d90f6 0x2ac1e94033907a 0x12e00c8021013e)) (q (w 0x2912029c0131191 0x2b8c01886a30812 0x17c06688330ade 0x229c02580531186) (w 0x440b82211136 0xc643d8019003a 0x17c2ae80a10109 0x131c35385c7017a))) (q (q (w 0x8cc41e803314aa 0x226c00988a7000e 0xe7c43d8001102e 0x6405580210062) (w 0x2b8c68c4033803a 0x8cc41f8a550d4e 0x229c01080ab0066 0x6400e8001102e)) (q (w 0xce018839f10f6 0xa5c030c3111965 0xc5419c84090486 0x8fc0d080270036) (w 0xe7c019806b1186 0x226c010868b0062 0x7400088170442 0x39200dc87b0032)))) (q (q (q (w 0x68418a8243052e 0x1ac461883f047e 0x88444d80210d16 0x6400e8001102e) (w 0x17400d85ab10f6 0xb43b14027800e 0x1a2c46088bb1412 0x88444d8013114e)) (q (w 0x9c08a801d08ba 0x169422d80190042 0x1c02e801b0b52 0x114c12280a6805b) (w 0x2b04172833f002a 0x286409d85cf1986 0xb4461883f117a 0x9c0258115073e))) (q (q (w 0x16942d5845b08ba 0x174453801b0b52 0x226c1108021000e 0x6400e8001102e) (w 0x39441f401590f6 0x68402d8243052e 0xfc11f88ad04de 0x1a2c003806b1186)) (q (w 0x205c44d82210042 0x21ec00c801d0002 0x1440bf401b802a 0x295409d81dd0612) (w 0x8cc02f883f1066 0x2ac025839f0006 0x54272811b0036 0x21ec00e8001102e)))))) (q (q (q (q (q (w 0x6200ac0210032 0x261c089401b81e2 0x269c57f89af0856 0x1b7402a81670076) (w 0x1c010899d00ba 0x32a00ec0150032 0x19c3fb84c7055a 0x41c0ee818500b2)) (q (w 0x226c0098831107a 0x640038021133a 0x1344194027802a 0x7440b802701ae) (w 0x267400d87a50776 0x8400c809f0152 0x4a200dc8a7002a 0x5400c835500aa))) (q (q (w 0xa241bf402780ba 0xb609c81dd1066 0x1374275855d1a69 0x76410a81490996) (w 0x4c4016883f0b56 0x1ac08182d1030a 0x8400c8027102e 0x6c003801500ba)) (q (w 0x72013c89b114e 0x7600a801906aa 0x65c04e84a10d11 0x7743fc8833098e) (w 0x22f451c866503c6 0x1ac08182ed030a 0x1e94553801d102e 0x6c01383b9076a)))) (q (q (q (w 0x8400c8007114e 0x6e00a83311136 0x4641aa811d024d 0x148c092401d8a62) (w 0x4c44b68324804f 0x102c465850d0d4e 0x10401a8597115a 0x1c40b853106aa)) (q (w 0x5444d80210032 0x28e2016c8c30036 0x9c1e988ad036e 0x27c054899d1066) (w 0xcc40108019000e 0xc6016801b002a 0x1a9c26980ff1665 0x7c37c40339196))) (q (q (w 0x20cc46f8bd50d42 0x165c2e38c9f0aba 0x117c25281f30066 0x22b420581890406) (w 0x843458007004e 0x14c461801b09ca 0xc444d802d0442 0x5407a80208037)) (q (w 0x116a00ac0190036 0x2eda00dc0bf0b5a 0x2cbc18d80591726 0xf4c02282db154e) (w 0x116a00fc11906aa 0x964d389ab004a 0xb641981e90099 0x1744538055004a))))) (q (q (q (q (w 0x14c00388170042 0x33c48d8022804b 0x29404f8079003a 0x14c402081010036) (w 0xeb4047893a803b 0x8e46d8091061a 0x15dc2df829b0d31 0xabc0fe88bd0052)) (q (w 0x21ec00f87a503ea 0x20fc00e86350046 0xc2cb88ad0036 0x14c402080270202) (w 0x1c40b802509ca 0x5444d80210032 0x740fb88a6803b 0x31c027802a803f))) (q (q (w 0x8e2e980a50d06 0xdfa012c1dd0309 0xa631b85d30626 0x3c1a581230071) (w 0x2c435e86c50d86 0x96416c81cd0166 0x1b6c0d1837f0d06 0x8c076400f8776)) (q (w 0xe7c41983d306fe 0x27c0528c8111be 0x7c01388ad0616 0x5400e8013000e) (w 0x7e43d80190042 0x61c07d8025107d 0x267406780591066 0x7c05480c901d2)))) (q (q (q (w 0x8400c80a5013e 0x2d7a00fc01d002a 0x20fc03f80571562 0xc2c46f883301ee) (w 0x1a2c00c887b01c6 0x7c00e817d0042 0xa401640239136 0x6445382ed117a)) (q (w 0x14c00e80150042 0x96011889b003e 0xb8410680291179 0x2d2c2cb850d081a) (w 0x60410480ef0ff2 0x161441f813d00c6 0x542fc8019001e 0x8c198806b0c6a))) (q (q (w 0x840128027115a 0x7c44d801d000e 0x116c07c810a801f 0x18dc2e981110022) (w 0x22f409880ad0da2 0x28e441f87f90612 0x237c68580370302 0x20cc07d81b70086)) (q (w 0x9c00188ad001e 0x4c003802509ca 0x1ac31a80210032 0xcc400e889b003e) (w 0x3e00a80230db6 0x2ac4021899b1065 0x843458019001e 0x253a007c01d1136)))))))) (q (q (q (q (q (w 0x86434180170ba6 0x4604f80a501a2 0x2ee4095804901b5 0x2f435b8683018e) (w 0x2941e980110432 0x8400980ab013e 0x4600c800f002a 0x5e00c800f1a31)) (q (w 0x20fc2f981750465 0x18dc2e9811f07aa 0x4fc01784ef03ba 0x84066856f030a) (w 0x14c43d806b002a 0x3c00088170022 0x760d8889b0032 0x20fc31b811100f9))) (q (q (w 0x6640cb401f8ff2 0x7c10c868305f2 0x74441f87f9098e 0x9c4568143066a) (w 0x5c00e88a70006 0x21ec03580150026 0x1c008802101ea 0x640078001102e)) (q (w 0x15dc5e240039136 0x3e29785c90b8a 0x1cc04181210b95 0x20c0a340118a52) (w 0x1742978075001e 0x27c34d8b3d0022 0x304c260801900e2 0x3e00180070026)))) (q (q (q (w 0x190c0f48c951179 0x1624239806501ce 0x4404185cb08b6 0x174453852900e6) (w 0x1443d8c130982 0x10bc0038013140e 0x5600780190006 0x3c00a80090079)) (q (w 0x304c503800510f6 0x10bc00c8013000e 0x24c3fc40158006 0x315c33b8011032e) (w 0x230c09d823f0c46 0x17402384c1107e 0x281c002887b1826 0xc21780070026))) (q (q (w 0x6400a8001102e 0x3542e54011801e 0x4431e800b083a 0x304c02e84c10a52) (w 0x2e0018013000e 0xcfc19e82c500c1 0x8fc62c8ac50316 0x2445e862b0286)) (q (w 0x281c002887b1826 0x440b842f0026 0x344568019002a 0x3c00380030016) (w 0x6c24f85ae8003 0x4042e48083054a 0x2400088c30c7a 0x342978c130982))))) (w 0x1c00980030016 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h59 h60 h63 h64 h80 h81 h94 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1970206 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3923,(R u1 Z3 1),(R u1 Z3 1)⟩,Z801,(R Z1761 u97 97),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z181,Z4069,Z181,Z181⟩,Z1039,(R u37 Z1959 37),Z2838⟩,⟨Z474,Z1223,Z2169,(R u64 (R u60 Z3275 60) 64)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u94 Z1530 94),Z2366,Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3946,(R u65 Z62 65),(R u65 Z62 65)⟩,Z923,Z1801,(R u60 Z2655 60)⟩,⟨⟨(R Z297 u69 69),Z4116,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1103 85),(R u101 Z2000 101),(R u57 Z2925 57)⟩,⟨Z502,Z1296,Z2222,Z3328⟩,⟨(R Z644 u5 5),Z1554,Z2400,Z3689⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4017,(R u1 Z104 1),(R u1 Z104 1)⟩,Z946,Z1865,Z2683⟩,⟨⟨(R Z376 u136 136),Z4152,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u21 Z1142 21),Z2054,(R u121 Z2941 121)⟩,⟨Z521,Z1388,(R u37 Z2278 37),Z3446⟩,⟨(R Z719 u80 80),Z1596,(R Z2482 u128 128),Z3774⟩⟩,⟨⟨⟨Z155,Z4040,Z155,Z155⟩,(R Z985 u81 81),(R u37 Z1907 37),Z2790⟩,⟨(R u65 Z446 65),Z1189,(R u121 Z2109 121),(R u57 Z3111 57)⟩,⟨Z545,(R Z1442 u124 124),Z2335,Z3506⟩,⟨Z781,Z1729,(R (R Z2563 u58 58) u178 178),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3929,(R u65 Z19 65),(R u65 Z19 65)⟩,Z896,Z1771,Z2639⟩,⟨⟨Z185,Z4075,Z185,Z185⟩,(R u21 Z1046 21),(R u37 Z1970 37),(R (R Z2858 u117 117) u127 127)⟩,⟨Z479,Z1235,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u64 (R u60 Z3282 60) 64)⟩,⟨(R Z612 u80 80),(R u94 Z1538 94),Z2370,Z3641⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3952,(R u65 Z67 65),(R u65 Z67 65)⟩,Z927,(R Z1813 u97 97),(R u60 Z2661 60)⟩,⟨⟨Z332,Z4125,Z332,Z332⟩,(R u85 Z1108 85),Z2029,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z506,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2254,Z3372⟩,⟨Z663,Z1561,Z2413,Z3745⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4023,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z959 u17 17),Z1869,Z2692⟩,⟨⟨(R Z404 u80 80),(R (R Z4167 u63 63) u127 127),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u85 Z1156 85),Z2060,(R u121 Z2945 121)⟩,⟨Z528,Z1392,(R u37 Z2290 37),Z3471⟩,⟨Z734,(R u64 Z1615 64),(R (R Z2486 u80 80) u128 128),Z3817⟩⟩,⟨⟨⟨Z160,Z4046,Z160,Z160⟩,Z1001,(R u37 Z1912 37),Z2794⟩,⟨Z455,Z1199,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3137 121)⟩,⟨Z550,(R u21 Z1462 21),Z2342,Z3522⟩,⟨Z785,(R Z1735 u33 33),Z2583,Z3902⟩⟩⟩,⟨⟨⟨⟨Z35,Z3933,Z35,Z35⟩,Z901,Z1782,Z2644⟩,⟨⟨Z191,Z4105,Z191,Z191⟩,(R u85 Z1062 85),(R u101 Z1985 101),Z2897⟩,⟨Z492,(R u57 Z1248 57),Z2206,Z3318⟩,⟨(R Z616 u80 80),(R u94 Z1542 94),Z2374,Z3647⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3959,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z932 u81 81),Z1819,(R u60 Z2665 60)⟩,⟨⟨Z343,Z4137,Z343,Z343⟩,(R u85 Z1112 85),Z2045,(R u121 Z2933 121)⟩,⟨Z512,Z1341,Z2262,Z3390⟩,⟨Z671,(R Z1577 u63 63),Z2435,Z3753⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4027,(R u65 Z128 65),(R u65 Z128 65)⟩,Z969,(R u37 Z1879 37),Z2753⟩,⟨(R u1 Z414 1),(R u85 Z1168 85),(R u57 Z2074 57),(R u121 Z2980 121)⟩,⟨Z532,Z1423,(R u101 Z2310 101),Z3493⟩,⟨(R Z748 u143 143),(R u94 Z1643 94),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3825⟩⟩,⟨⟨⟨Z164,Z4053,Z164,Z164⟩,(R (R Z1015 u28 28) u148 148),(R u101 Z1934 101),(R Z2802 u117 117)⟩,⟨Z463,Z1213,Z2154,Z3158⟩,⟨Z556,(R u94 (R u85 Z1475 85) 94),Z2349,Z3546⟩,⟨Z790,Z1751,Z2590,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3940,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z908 u17 17),Z1797,(R u60 Z2649 60)⟩,⟨⟨(R Z270 u5 5),Z4112,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1080 21),(R u101 Z1995 101),(R Z2909 u128 128)⟩,⟨Z498,(R u121 Z1271 121),Z2218,Z3323⟩,⟨Z622,(R u94 Z1547 94),Z2383,Z3665⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3969,(R u1 Z91 1),(R u1 Z91 1)⟩,Z941,(R (R Z1842 u44 44) u164 164),Z2676⟩,⟨⟨(R Z349 u69 69),Z4144,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1132 21),Z2049,(R u121 Z2937 121)⟩,⟨Z517,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2272 u124 124),Z3425⟩,⟨(R (R Z692 u30 30) u142 142),Z1584,(R u64 Z2445 64),Z3765⟩⟩,⟨⟨⟨Z141,Z4034,Z141,Z141⟩,Z980,(R u101 Z1895 101),Z2771⟩,⟨(R u65 Z434 65),Z1180,(R u121 Z2096 121),(R u121 Z3039 121)⟩,⟨Z541,Z1431,(R u101 Z2322 101),Z3500⟩,⟨(R Z775 u80 80),Z1724,Z2547,Z3868⟩⟩,⟨⟨⟨Z176,Z4063,Z176,Z176⟩,Z1031,(R u101 Z1939 101),Z2813⟩,⟨Z470,Z1218,Z2165,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z560,(R u85 Z1490 85),Z2358,Z3606⟩,⟨Z795,Z1755,Z2594,(R (R Z3917 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3924,(R u1 Z5 1),(R u1 Z5 1)⟩,Z802,(R Z1763 u97 97),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z182,Z4070,Z182,Z182⟩,Z1040,(R u37 Z1960 37),Z2839⟩,⟨Z475,Z1226,Z2170,(R u64 (R u60 Z3276 60) 64)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u94 Z1533 94),Z2367,Z3632⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3949,(R u65 Z63 65),(R u65 Z63 65)⟩,Z924,Z1808,(R u60 Z2656 60)⟩,⟨⟨(R Z298 u69 69),Z4120,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u94 (R u85 Z1104 85) 94),Z2009,(R u57 Z2926 57)⟩,⟨Z503,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2250,Z3351⟩,⟨Z645,Z1556,(R Z2406 u63 63),Z3690⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4018,(R u65 Z115 65),(R u65 Z115 65)⟩,Z954,Z1866,Z2685⟩,⟨⟨(R Z377 u136 136),(R (R Z4153 u63 63) u127 127),(R Z377 u136 136),(R Z377 u136 136)⟩,(R u21 Z1143 21),Z2055,(R u121 Z2942 121)⟩,⟨Z522,Z1389,(R u37 Z2284 37),Z3449⟩,⟨Z724,(R Z1603 u127 127),(R Z2483 u80 80),Z3810⟩⟩,⟨⟨⟨Z156,Z4041,Z156,Z156⟩,Z989,(R u37 Z1908 37),Z2791⟩,⟨(R u65 Z447 65),Z1193,(R Z2112 u97 97),(R u57 Z3112 57)⟩,⟨Z546,(R Z1444 u124 124),Z2336,Z3517⟩,⟨Z782,Z1730,(R (R Z2565 u58 58) u178 178),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3930,(R u65 Z21 65),(R u65 Z21 65)⟩,Z897,Z1773,Z2641⟩,⟨⟨Z186,Z4077,Z186,Z186⟩,(R u21 Z1050 21),(R u37 Z1971 37),Z2859⟩,⟨Z480,(R u57 Z1239 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u64 (R u60 Z3283 60) 64)⟩,⟨(R Z613 u80 80),(R u94 Z1539 94),Z2371,Z3642⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3953,(R u65 Z68 65),(R u65 Z68 65)⟩,Z929,(R Z1814 u97 97),(R u60 Z2662 60)⟩,⟨⟨Z334,Z4129,Z334,Z334⟩,(R u85 Z1109 85),Z2035,(R u121 Z2930 121)⟩,⟨Z508,(R u94 Z1325 94),Z2256,Z3375⟩,⟨(R Z665 u69 69),Z1565,Z2415,Z3746⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4024,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z962 u17 17),Z1870,(R Z2695 u124 124)⟩,⟨(R Z405 u80 80),(R u85 Z1157 85),Z2064,(R u121 Z2977 121)⟩,⟨Z529,Z1393,(R u37 Z2296 37),Z3488⟩,⟨Z736,(R u64 Z1626 64),(R (R Z2487 u80 80) u128 128),Z3820⟩⟩,⟨⟨⟨Z161,Z4048,Z161,Z161⟩,(R (R Z1011 u28 28) u148 148),(R u37 Z1913 37),Z2795⟩,⟨Z459,Z1200,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3138 121)⟩,⟨Z551,(R u21 Z1464 21),Z2346,Z3524⟩,⟨Z786,(R Z1737 u33 33),Z2586,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3936,(R u1 Z37 1),(R u1 Z37 1)⟩,Z903,Z1785,Z2645⟩,⟨⟨Z192,Z4106,Z192,Z192⟩,(R u85 Z1066 85),(R u101 Z1986 101),(R Z2906 u128 128)⟩,⟨Z495,(R u57 Z1251 57),Z2214,Z3319⟩,⟨(R Z617 u80 80),(R u94 Z1544 94),Z2379,Z3651⟩⟩,⟨⟨⟨Z87,(R (R Z3960 u63 63) u127 127),Z87,Z87⟩,(R Z933 u81 81),Z1822,Z2666⟩,⟨⟨Z346,Z4139,Z346,Z346⟩,Z1129,Z2046,(R u121 Z2934 121)⟩,⟨Z513,Z1353,Z2264,Z3412⟩,⟨Z678,(R Z1579 u63 63),(R u64 Z2438 64),Z3754⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4030,(R u65 Z129 65),(R u65 Z129 65)⟩,Z970,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2764⟩,⟨(R u1 Z417 1),(R u85 Z1169 85),(R u57 Z2076 57),(R u121 Z2981 121)⟩,⟨Z533,Z1425,(R u101 Z2311 101),Z3495⟩,⟨Z763,(R (R Z1657 u80 80) u128 128),(R u121 Z2516 121),Z3854⟩⟩,⟨⟨⟨Z172,Z4054,Z172,Z172⟩,Z1018,(R u101 Z1936 101),(R Z2803 u117 117)⟩,⟨Z465,Z1215,Z2156,(R u64 Z3160 64)⟩,⟨Z557,(R u94 (R u85 Z1481 85) 94),Z2353,Z3547⟩,⟨Z791,Z1752,Z2591,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3943,(R u1 Z43 1),(R u1 Z43 1)⟩,Z920,Z1798,Z2650⟩,⟨⟨(R Z272 u5 5),(R (R Z4113 u63 63) u127 127),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1082 21),(R u101 Z1996 101),(R Z2910 u128 128)⟩,⟨Z499,(R u121 Z1274 121),Z2219,Z3325⟩,⟨(R Z640 u5 5),(R u94 Z1550 94),Z2387,Z3666⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3973,(R u1 Z92 1),(R u1 Z92 1)⟩,Z943,(R (R Z1843 u44 44) u164 164),Z2677⟩,⟨⟨(R Z350 u69 69),Z4146,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u21 Z1133 21),Z2051,(R u121 Z2938 121)⟩,⟨Z518,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2273 u124 124),Z3427⟩,⟨(R (R Z695 u30 30) u142 142),Z1585,(R u64 Z2451 64),Z3767⟩⟩,⟨⟨⟨Z149,Z4035,Z149,Z149⟩,Z981,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2776 u53 53)⟩,⟨(R u65 Z437 65),Z1182,(R u121 Z2100 121),(R u121 Z3040 121)⟩,⟨Z542,Z1432,Z2325,Z3501⟩,⟨Z776,Z1726,Z2551,Z3871⟩⟩,⟨⟨⟨Z177,(R (R Z4064 u63 63) u127 127),Z177,Z177⟩,Z1034,(R u101 Z1941 101),(R (R Z2827 u53 53) u63 63)⟩,⟨Z471,Z1219,Z2166,(R u94 Z3193 94)⟩,⟨Z564,(R u85 Z1493 85),Z2359,Z3608⟩,⟨Z796,Z1757,Z2606,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3925,(R u1 Z9 1),(R u1 Z9 1)⟩,Z883,Z1765,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z183,Z4071,Z183,Z183⟩,Z1041,(R u37 Z1961 37),Z2842⟩,⟨Z477,Z1227,Z2188,(R u64 (R u60 Z3277 60) 64)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u94 Z1536 94),Z2368,Z3635⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3950,(R u65 Z64 65),(R u65 Z64 65)⟩,Z925,Z1809,Z2657⟩,⟨⟨(R Z323 u5 5),Z4122,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1106 85),Z2011,(R u57 Z2927 57)⟩,⟨Z504,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2251,Z3353⟩,⟨Z648,Z1558,Z2409,Z3742⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4019,(R u65 Z116 65),(R u65 Z116 65)⟩,Z956,Z1867,Z2686⟩,⟨⟨(R Z400 u80 80),Z4163,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u21 Z1144 21),Z2056,(R u121 Z2943 121)⟩,⟨Z524,Z1390,(R u37 Z2285 37),Z3469⟩,⟨Z725,(R Z1605 u127 127),(R (R Z2484 u80 80) u128 128),Z3813⟩⟩,⟨⟨⟨Z158,Z4042,Z158,Z158⟩,Z990,(R u37 Z1910 37),Z2792⟩,⟨(R u65 Z449 65),Z1194,Z2117,(R u57 Z3124 57)⟩,⟨Z547,(R Z1446 u124 124),Z2340,Z3519⟩,⟨Z783,Z1732,(R (R Z2567 u58 58) u178 178),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3931,(R u65 Z25 65),(R u65 Z25 65)⟩,Z898,Z1774,Z2642⟩,⟨⟨Z187,(R (R Z4078 u63 63) u127 127),Z187,Z187⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1972 37),Z2875⟩,⟨Z488,(R u57 Z1242 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u64 (R Z3288 u63 63) 64)⟩,⟨(R Z614 u80 80),(R u94 Z1540 94),Z2372,Z3644⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3954,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z930 u81 81),(R Z1817 u97 97),Z2663⟩,⟨⟨Z335,(R (R Z4132 u63 63) u127 127),Z335,Z335⟩,(R u94 (R u85 Z1110 85) 94),Z2042,(R u121 Z2931 121)⟩,⟨Z510,(R u94 Z1331 94),Z2258,Z3384⟩,⟨(R Z668 u69 69),Z1570,Z2417,Z3749⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4025,(R u65 Z126 65),(R u65 Z126 65)⟩,Z967,(R u37 Z1873 37),(R Z2697 u124 124)⟩,⟨Z406,(R u85 Z1166 85),(R u57 Z2067 57),(R u121 Z2978 121)⟩,⟨Z530,Z1421,(R Z2299 u173 173),Z3489⟩,⟨Z741,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2488,Z3821⟩⟩,⟨⟨⟨Z162,(R (R Z4049 u63 63) u127 127),Z162,Z162⟩,(R (R Z1013 u28 28) u148 148),(R u101 Z1932 101),Z2796⟩,⟨Z460,Z1201,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨Z554,(R u21 Z1467 21),Z2347,Z3525⟩,⟨Z788,Z1749,Z2588,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3938,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z904 u17 17),(R Z1788 u33 33),Z2646⟩,⟨⟨Z193,Z4107,Z193,Z193⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1987 101),(R Z2907 u128 128)⟩,⟨Z496,(R Z1256 u17 17),Z2215,Z3321⟩,⟨Z619,(R u94 Z1545 94),Z2380,Z3661⟩⟩,⟨⟨⟨Z88,Z3964,Z88,Z88⟩,(R Z934 u81 81),Z1825,(R u60 Z2667 60)⟩,⟨⟨(R Z347 u69 69),(R (R Z4140 u63 63) u127 127),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u21 Z1130 21),Z2047,(R u121 Z2935 121)⟩,⟨Z515,Z1355,Z2267,Z3415⟩,⟨Z684,Z1580,Z2439,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4032,(R u65 Z130 65),(R u65 Z130 65)⟩,Z971,(R u101 Z1889 101),Z2766⟩,⟨(R u1 Z420 1),(R u85 Z1170 85),(R u57 Z2080 57),(R u121 Z2982 121)⟩,⟨Z534,Z1426,(R u101 Z2317 101),Z3496⟩,⟨(R Z771 u80 80),Z1712,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3865⟩⟩,⟨⟨⟨Z174,Z4057,Z174,Z174⟩,Z1027,(R u101 Z1937 101),(R Z2804 u117 117)⟩,⟨Z466,Z1216,Z2158,(R u64 Z3161 64)⟩,⟨Z558,(R u94 (R u85 Z1482 85) 94),Z2354,Z3559⟩,⟨Z792,Z1753,Z2592,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3944,(R u1 Z44 1),(R u1 Z44 1)⟩,Z921,Z1799,Z2651⟩,⟨⟨Z287,Z4114,Z287,Z287⟩,(R u21 Z1083 21),(R u101 Z1997 101),(R Z2911 u128 128)⟩,⟨Z500,(R u121 Z1277 121),Z2220,Z3326⟩,⟨(R Z642 u5 5),(R u94 Z1551 94),Z2389,Z3668⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3979,(R u1 Z102 1),(R u1 Z102 1)⟩,Z944,(R (R Z1844 u44 44) u164 164),Z2679⟩,⟨⟨Z365,(R (R Z4147 u63 63) u127 127),Z365,Z365⟩,(R u21 Z1140 21),Z2052,(R u121 Z2939 121)⟩,⟨Z519,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2274 u124 124),Z3428⟩,⟨(R u94 Z707 94),Z1587,(R (R Z2457 u44 44) u176 176),Z3769⟩⟩,⟨⟨⟨Z150,Z4038,Z150,Z150⟩,Z982,Z1905,(R Z2777 u53 53)⟩,⟨(R u65 Z440 65),Z1187,(R u121 Z2102 121),(R u121 Z3041 121)⟩,⟨Z543,Z1434,Z2329,Z3503⟩,⟨Z778,Z1727,Z2560,Z3872⟩⟩,⟨⟨⟨Z178,Z4067,Z178,Z178⟩,Z1036,Z1957,(R (R Z2830 u53 53) u63 63)⟩,⟨Z472,Z1221,Z2167,(R u94 Z3204 94)⟩,⟨Z565,(R u94 Z1527 94),Z2361,Z3609⟩,⟨Z798,Z1758,Z2610,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3928,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z894,Z1770,Z2630⟩,⟨⟨Z184,Z4072,Z184,Z184⟩,(R u21 Z1044 21),(R u37 Z1969 37),(R (R Z2856 u117 117) u127 127)⟩,⟨Z478,Z1228,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u64 (R u60 Z3281 60) 64)⟩,⟨Z611,(R u94 Z1537 94),Z2369,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3951,(R u65 Z65 65),(R u65 Z65 65)⟩,Z926,Z1811,(R u60 Z2658 60)⟩,⟨⟨(R Z326 u5 5),(R (R Z4123 u63 63) u127 127),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u94 (R u85 Z1107 85) 94),Z2028,(R u57 Z2928 57)⟩,⟨Z505,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2253,Z3359⟩,⟨Z660,Z1559,Z2412,Z3743⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4022,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z957 u17 17),Z1868,Z2689⟩,⟨⟨(R Z403 u80 80),(R (R Z4164 u63 63) u127 127),(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1154 u151 151),Z2057,(R u121 Z2944 121)⟩,⟨Z525,Z1391,(R u37 Z2287 37),Z3470⟩,⟨Z731,Z1606,(R (R Z2485 u80 80) u128 128),Z3816⟩⟩,⟨⟨⟨Z159,Z4043,Z159,Z159⟩,Z992,(R u37 Z1911 37),Z2793⟩,⟨(R u65 Z450 65),Z1195,Z2135,(R (R Z3129 u53 53) u63 63)⟩,⟨Z548,(R u21 Z1461 21),Z2341,Z3521⟩,⟨Z784,(R Z1734 u33 33),Z2577,Z3901⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3932,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z899,Z1775,Z2643⟩,⟨⟨Z190,Z4103,Z190,Z190⟩,(R u85 Z1060 85),(R u37 Z1973 37),(R Z2882 u184 184)⟩,⟨Z489,(R u57 Z1245 57),Z2205,Z3317⟩,⟨Z615,(R u94 Z1541 94),Z2373,Z3645⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3957,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z931 u81 81),Z1818,(R u60 Z2664 60)⟩,⟨⟨Z336,Z4133,Z336,Z336⟩,(R u94 (R u85 Z1111 85) 94),Z2043,(R u121 Z2932 121)⟩,⟨Z511,Z1338,Z2260,Z3385⟩,⟨(R Z669 u69 69),(R Z1575 u63 63),(R Z2434 u127 127),Z3752⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4026,(R u65 Z127 65),(R u65 Z127 65)⟩,Z968,(R u37 Z1875 37),(R Z2698 u124 124)⟩,⟨(R u1 Z408 1),(R u85 Z1167 85),(R u57 Z2070 57),(R u121 Z2979 121)⟩,⟨Z531,Z1422,(R u101 Z2304 101),Z3491⟩,⟨Z742,(R u94 Z1634 94),(R u57 Z2490 57),Z3823⟩⟩,⟨⟨⟨Z163,Z4050,Z163,Z163⟩,(R (R Z1014 u28 28) u148 148),(R u101 Z1933 101),Z2797⟩,⟨Z462,Z1206,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3155 u117 117) u127 127)⟩,⟨Z555,(R (R Z1470 u30 30) u157 157),Z2348,Z3545⟩,⟨Z789,Z1750,Z2589,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3939 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z906 u17 17),Z1796,Z2647⟩,⟨⟨Z261,Z4110,Z261,Z261⟩,(R u21 Z1077 21),(R u101 Z1988 101),Z2908⟩,⟨Z497,(R u121 Z1265 121),Z2217,Z3322⟩,⟨Z621,(R u94 Z1546 94),Z2382,Z3663⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3966,(R u1 Z90 1),(R u1 Z90 1)⟩,Z936,(R (R Z1839 u44 44) u164 164),Z2674⟩,⟨⟨(R Z348 u69 69),Z4141,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1131 21),Z2048,(R u121 Z2936 121)⟩,⟨Z516,Z1358,(R Z2270 u124 124),Z3417⟩,⟨Z689,Z1582,(R u64 Z2443 64),Z3757⟩⟩,⟨⟨⟨Z139,(R (R Z4033 u63 63) u127 127),Z139,Z139⟩,Z972,(R u101 Z1891 101),Z2770⟩,⟨(R Z429 u137 137),(R u85 Z1171 85),(R u121 Z2093 121),(R Z2998 u124 124)⟩,⟨Z539,Z1428,(R u101 Z2320 101),Z3498⟩,⟨(R Z773 u80 80),Z1723,Z2541,Z3866⟩⟩,⟨⟨⟨Z175,Z4061,Z175,Z175⟩,Z1028,(R u101 Z1938 101),Z2806⟩,⟨Z469,Z1217,Z2164,(R u64 Z3172 64)⟩,⟨Z559,(R u85 Z1488 85),Z2356,Z3560⟩,⟨Z794,Z1754,Z2593,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3945,(R u1 Z45 1),(R u1 Z45 1)⟩,Z922,Z1800,(R u60 Z2652 60)⟩,⟨⟨Z291,Z4115,Z291,Z291⟩,(R (R Z1102 u30 30) u150 150),(R u101 Z1998 101),(R u57 Z2923 57)⟩,⟨Z501,Z1288,Z2221,Z3327⟩,⟨(R Z643 u5 5),Z1553,Z2395,Z3670⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3980 u63 63) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,Z945,Z1845,Z2680⟩,⟨⟨Z370,Z4150,Z370,Z370⟩,(R u21 Z1141 21),Z2053,(R u121 Z2940 121)⟩,⟨Z520,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2276,Z3445⟩,⟨(R u94 Z716 94),Z1591,Z2463,Z3773⟩⟩,⟨⟨⟨Z151,Z4039,Z151,Z151⟩,(R Z983 u81 81),(R u37 Z1906 37),(R Z2778 u53 53)⟩,⟨(R u65 Z443 65),Z1188,(R u121 Z2106 121),Z3105⟩,⟨Z544,Z1437,Z2330,Z3505⟩,⟨Z780,Z1728,(R (R Z2562 u58 58) u178 178),Z3892⟩⟩,⟨⟨⟨Z180,Z4068,Z180,Z180⟩,Z1037,Z1958,(R (R Z2832 u53 53) u63 63)⟩,⟨Z473,Z1222,Z2168,(R Z3205 u128 128)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u94 Z1529 94),Z2362,Z3612⟩,⟨Z800,(R Z1760 u97 97),(R (R Z2615 u59 59) u179 179),Z3922⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
