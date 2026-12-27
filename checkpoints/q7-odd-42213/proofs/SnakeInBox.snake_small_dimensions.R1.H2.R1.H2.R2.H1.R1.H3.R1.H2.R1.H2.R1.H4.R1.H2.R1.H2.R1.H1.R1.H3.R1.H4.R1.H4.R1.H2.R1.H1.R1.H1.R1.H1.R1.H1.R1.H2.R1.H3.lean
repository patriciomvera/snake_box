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
private def s1970206 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109962437656616) (lf 57349) (lf 57349)) (lf 125905692598437) (lf 127007083520135) (lf 7047258153)) (node (node (lf 84122371432581) (lf 1966275) (lf 84122371432581) (lf 84122371432581)) (lf 3288703013) (lf 8707854109071898083468) (lf 679987)) (node (lf 46731190542357) (lf 3557179412) (lf 1761367) (lf 3277079)) (node (lf 13745371906056) (lf 11732412989545260630046) (lf 6376087639) (lf 117657408552976))) (node (node (node (lf 2483200005) (lf 117659824472116) (lf 2483200005) (lf 2483200005)) (lf 56628540137479) (lf 114912455614661) (lf 1925227)) (node (node (lf 95118293082253) (lf 14227955796) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 16040845519) (lf 1728691)) (node (lf 117110136316053) (lf 7010591510958326464662) (lf 119311441764505) (lf 3244331)) (node (lf 102815008776339) (lf 565315) (lf 123709958095064) (lf 117657945423896))) (node (node (node (lf 4764803079) (lf 126456051843126) (lf 4764803079) (lf 4764803079)) (lf 26940786663461) (lf 745551) (lf 132507057627309)) (node (node (lf 927837191354310790) (lf 126459138850916) (lf 927837191354310790) (lf 927837191354310790)) (lf 26941189333009) (lf 123709085556881) (lf 16980599003)) (node (lf 30238247673863) (lf 864792845495992488) (lf 8255135771) (lf 3162443)) (node (lf 3468267126628559306766) (lf 97926090784102505085681668) (lf 486445941139210276) (lf 116558702215196))) (node (node (node (lf 40133852209159) (lf 2064576) (lf 40133852209159) (lf 40133852209159)) (lf 8560081976655523119240) (lf 7315529805) (lf 132507192107217)) (node (lf 10134659219) (lf 1466419) (lf 14698569875) (lf 3187075)) (node (lf 100615582834823) (lf 12953493677) (lf 139103053766869) (lf 3244397)) (node (lf 303139) (lf 1630279) (lf 128108608413863) (lf 117658348077086)))) (node (node (node (node (lf 1106053) (lf 125355600674856) (lf 1106053) (lf 1106053)) (lf 125906229502117) (lf 7896134315035445444742) (lf 128108608659657)) (node (node (lf 110512261111941) (lf 117661166649416) (lf 110512261111941) (lf 110512261111941)) (lf 486415151055273996) (lf 7449747535) (lf 2007267)) (node (lf 46731190509573) (lf 12416622757) (lf 47834259308566) (lf 3326241)) (node (lf 119309428007049) (lf 106115691372703) (lf 6376054815) (lf 15771762704))) (node (node (node (lf 10000343173) (lf 12080472116) (lf 10000343173) (lf 10000343173)) (lf 100617059377319) (lf 119310502125705) (lf 1007723)) (node (node (lf 918828892453707908) (lf 15034138710) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702695) (lf 1712209) (lf 16980549813)) (node (lf 6641530511650192507012) (lf 9076653869361651826838) (lf 123709622493385) (lf 3277107)) (node (lf 837756402579759250) (lf 1614019) (lf 1859683) (lf 10201423896))) (node (node (node (lf 9597689991) (lf 16912924726) (lf 9597689991) (lf 9597689991)) (lf 468400752277372964) (lf 1679555) (lf 9298240007368015970476)) (node (node (lf 2951695242168969052172) (lf 16913301604) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 132503030849705) (lf 8855378520966094717072) (lf 16980599021)) (node (lf 47832446984211) (lf 4228341787) (lf 14832853147) (lf 3293515)) (node (lf 999886538786652302) (lf 125907840344261) (lf 9003074085041039229092) (lf 126454307012636))) (node (node (node (lf 40134925950981) (lf 14228676692) (lf 40134925950981) (lf 40134925950981)) (lf 483373) (lf 7315628109) (lf 132507057660081)) (node (lf 14161207443) (lf 3959873587) (lf 50583239802948) (lf 3260675)) (node (lf 118209782145171) (lf 16980123821) (lf 139103322218709) (lf 3252619)) (node (lf 1351717) (lf 47833655336967) (lf 8781695141208057757862) (lf 10604077086)))) (node (node (node (node (lf 1597575) (lf 16107503656) (lf 1597575) (lf 1597575)) (lf 1026919682631049348) (lf 1646665) (lf 128108608430249)) (node (node (lf 6198790635083801870468) (lf 13422649416) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11611185293) (lf 7449862223) (lf 2023651)) (node (lf 99516071190675) (lf 1499191) (lf 9076798002144061571270) (lf 3309861)) (node (lf 7969822186296669536392) (lf 864796144299262110) (lf 123710025162911) (lf 92369177608216))) (node (node (node (lf 13221601413) (lf 12886392886) (lf 13221601413) (lf 13221601413)) (lf 127005875314855) (lf 119310502109321) (lf 2056427)) (node (node (lf 96217938927759) (lf 16107880534) (lf 96217938927759) (lf 96217938927759)) (lf 12819226791) (lf 123709085573321) (lf 1135041811574325428)) (node (lf 7822230220957885309060) (lf 101717107974297) (lf 1008925627905638600) (lf 3178821)) (node (lf 51129237069837) (lf 1613893) (lf 1053968771944571074) (lf 86871887822876))) (node (node (node (lf 10134610055) (lf 14228652116) (lf 10134610055) (lf 10134610055)) (lf 92919941079177) (lf 1794255) (lf 13503516619794991923246)) (node (node (lf 936845489248256140) (lf 1966187) (lf 936845489248256140) (lf 936845489248256140)) (lf 106114751766697) (lf 5704933395) (lf 1007711)) (node (lf 84022336846697872777953286) (lf 1532059) (lf 1810525) (lf 3277149)) (node (lf 8191210140077751713934) (lf 125907571875973) (lf 9003074085041038983332) (lf 16912711708))) (node (node (node (lf 40134926082057) (lf 1835203) (lf 40134926082057) (lf 40134926082057)) (lf 10994736881380318609442) (lf 15906513101) (lf 1085498367919390896)) (node (lf 1220629) (lf 12550840499) (lf 121510599237843) (lf 3178761)) (node (lf 118209782145159) (lf 16979959965) (lf 139103322218653) (lf 85771570872336)) (node (lf 29139809902597) (lf 56630687883271) (lf 1908841) (lf 12080021539)))) (node (node (node (node (lf 1409359877) (lf 12080144436) (lf 1409359877) (lf 1409359877)) (lf 30239321546759) (lf 360328107062231048) (lf 132506789159081)) (node (node (lf 7379454317793767399558) (lf 117661971955796) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 15906218125) (lf 14027448463) (lf 2056403)) (node (lf 99516339658901) (lf 34088551858198) (lf 9076798002144061472918) (lf 3260711)) (node (lf 10404369013426501156891) (lf 106115691389105) (lf 123710025212113) (lf 10201096216))) (node (node (node (lf 7231862348606289805445) (lf 116560447045686) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875298439) (lf 8560262138234951729288) (lf 132507057823949)) (node (node (lf 113811198828687) (lf 1835115) (lf 113811198828687) (lf 113811198828687)) (lf 16040583343) (lf 132505178595473) (lf 135805122822326)) (node (lf 47830433718291) (lf 106115288703145) (lf 1794139) (lf 3211591)) (node (lf 14832345237) (lf 46734143692805) (lf 486445941139456068) (lf 12886179868))) (node (node (node (lf 13355901063) (lf 15436611686) (lf 13355901063) (lf 13355901063)) (lf 128105521225897) (lf 1053962173398220994) (lf 131407143362735)) (node (node (lf 1543675923) (lf 2064624) (lf 1543675923) (lf 1543675923)) (lf 106114751733905) (lf 14698586323) (lf 8255168575)) (node (lf 118207768879251) (lf 12953542813) (lf 12839352759550854397980) (lf 3228003)) (node (lf 18143888220177) (lf 125908377182341) (lf 495453140528414758) (lf 12886196254))) (node (node (node (lf 110510650499207) (lf 1925187) (lf 110510650499207) (lf 110510650499207)) (lf 1532079) (lf 13758931085) (lf 1007699)) (node (lf 46731190509587) (lf 837769598330101906) (lf 9003002018649834406036) (lf 3211535)) (node (lf 7896026205551422750854) (lf 4228341815) (lf 139103053652125) (lf 12886081552)) (node (lf 55528894275589) (lf 127007486189767) (lf 7047274569) (lf 100066832859176))))) (node (node (node (node (node (lf 155653) (lf 116559507521576) (lf 155653) (lf 155653)) (lf 99517145063557) (lf 127008023109831) (lf 57731139051561)) (node (node (lf 110510650499205) (lf 2064451) (lf 110510650499205) (lf 110510650499205)) (lf 7315267629) (lf 1695823) (lf 67076786634802)) (node (lf 29138736029701) (lf 29140413874196) (lf 52232641372183) (lf 3277083)) (node (lf 17593863946248) (lf 106115691405495) (lf 52232909938719) (lf 15033565200))) (node (node (node (lf 4630683653) (lf 15033860148) (lf 4630683653) (lf 4630683653)) (lf 88858040197222780681601030) (lf 110514274869385) (lf 893035)) (node (node (lf 112710479093893) (lf 15772319828) (lf 112710479093893) (lf 112710479093893)) (lf 4228243495) (lf 14966972559) (lf 9224480056518695862450)) (node (lf 117108525670533) (lf 9076653869361651925158) (lf 123709622509769) (lf 3309867)) (node (lf 120407194820755) (lf 581699) (lf 123709958095056) (lf 15033630744))) (node (node (node (lf 2617434119) (lf 12214689846) (lf 2617434119) (lf 2617434119)) (lf 22542605918217) (lf 876635) (lf 139104127590605)) (node (node (lf 44533509529617) (lf 15301697636) (lf 44533509529617) (lf 44533509529617)) (lf 26941055115281) (lf 132506252353737) (lf 16980598971)) (node (lf 47830433718279) (lf 833265998702641304) (lf 14967087323) (lf 3195211)) (node (lf 122606218076311) (lf 97926681079912863791333380) (lf 125909316706469) (lf 117658213859356))) (node (node (node (lf 40134925950983) (lf 13422362691) (lf 40134925950983) (lf 40134925950983)) (lf 8560118009301034123400) (lf 6241755205) (lf 132507192107185)) (node (lf 10403094675) (lf 3691421747) (lf 8043744303020015894674) (lf 3195139)) (node (lf 118207768879239) (lf 12953493661) (lf 121510733455517) (lf 3342701)) (node (lf 319523) (lf 47834058006599) (lf 131407143297191) (lf 15033679902)))) (node (node (node (node (lf 1204357) (lf 126455112319016) (lf 1204357) (lf 1204357)) (lf 125906229436549) (lf 8486430125394151096454) (lf 128108608659625)) (node (node (lf 92919001391241) (lf 15034024008) (lf 92919001391241) (lf 92919001391241)) (lf 1450157) (lf 6375989319) (lf 2007251)) (node (lf 46732801187861) (lf 12416622741) (lf 51682885550102) (lf 3178789)) (node (lf 828746454143238280) (lf 106115691307167) (lf 123710025195735) (lf 16912613392))) (node (node (node (lf 11074084997) (lf 15772057652) (lf 11074084997) (lf 11074084997)) (lf 96218610196615) (lf 119311039013061) (lf 1941739)) (node (node (lf 9961593105864873598982) (lf 125358687682646) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12819243183) (lf 44535523123217) (lf 16443547861)) (node (lf 7822122132367603810436) (lf 9076653868811560468630) (lf 123709622493337) (lf 3309875)) (node (lf 981886983952629915) (lf 1630403) (lf 6913040483) (lf 15771828248))) (node (node (node (lf 10134560903) (lf 1572931) (lf 10134560903) (lf 10134560903)) (lf 468396903785332744) (lf 1794253) (lf 9298226494919463764140)) (node (node (lf 114910844559497) (lf 15772467302) (lf 114910844559497) (lf 114910844559497)) (lf 106114751783057) (lf 1728595) (lf 16980549853)) (node (lf 47830836371463) (lf 8254873627) (lf 14967070931) (lf 3342667)) (node (lf 999903581552459926) (lf 112713432342661) (lf 8707908163813707907236) (lf 10469859356))) (node (node (node (lf 22541666230281) (lf 14362001475) (lf 22541666230281) (lf 22541666230281)) (lf 483375) (lf 6241755149) (lf 1085498367919587536)) (node (lf 12013756563) (lf 3691405331) (lf 50583239802900) (lf 3293443)) (node (lf 100615985488007) (lf 16980123805) (lf 123709890928797) (lf 3187075)) (node (lf 29140078370853) (lf 56629748359175) (lf 9076843046387410583718) (lf 15771877406)))) (node (node (node (node (lf 1597587) (lf 16912810024) (lf 1597587) (lf 1597587)) (lf 1368103) (lf 44535120453701) (lf 132506789388489)) (node (node (lf 7379382255801213173892) (lf 15772221512) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906218149) (lf 14027448519) (lf 2023635)) (node (lf 117108257235091) (lf 30239992635415) (lf 8191327264458147414166) (lf 3326245)) (node (lf 972878684850667656) (lf 860289795624386718) (lf 123710025097375) (lf 98966247473176))) (node (node (node (lf 11074183301) (lf 12214362166) (lf 11074183301) (lf 11074183301)) (lf 127004935774343) (lf 8560262142083443769540) (lf 1941613)) (node (node (lf 113810124972175) (lf 16913186902) (lf 113810124972175) (lf 113810124972175)) (lf 11745419407) (lf 132505178595529) (lf 16577781975)) (node (lf 1237015) (lf 106115288719529) (lf 1008925627905638552) (lf 3227973)) (node (lf 51129505521685) (lf 46734412161093) (lf 1876069) (lf 92369446043676))) (node (node (node (lf 11208351879) (lf 14362869846) (lf 11208351879) (lf 11208351879)) (lf 101716705222823) (lf 1925327) (lf 132507192058063)) (node (node (lf 936845489248256136) (lf 1966315) (lf 936845489248256136) (lf 936845489248256136)) (lf 132503030833321) (lf 6107619411) (lf 909375)) (node (lf 84023517546408279781031942) (lf 2056379) (lf 51133398294557) (lf 3342685)) (node (lf 18144022470681) (lf 125908377247941) (lf 1892455) (lf 92369580261406))) (node (node (node (lf 79791760533807327459983364) (lf 15301640259) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1433773) (lf 14027432077) (lf 1085498367650955440)) (node (lf 15944596496403) (lf 12148170899) (lf 119311307415701) (lf 3227913)) (node (lf 6715326495144419672198) (lf 864793395117523100) (lf 139103053717709) (lf 86871082516496)) (node (lf 55528894308389) (lf 98531217785703672605851654) (lf 7047274597) (lf 1572899)))) (node (node (node (node (lf 2483101701) (lf 13087703092) (lf 2483101701) (lf 2483101701)) (lf 56628540153895) (lf 468414498119122952) (lf 1080992019110461608)) (node (node (lf 7379454317793767399556) (lf 15034122324) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 1433647) (lf 14966972615) (lf 2056371)) (node (lf 117108525703317) (lf 30239925518358) (lf 9076798001593970114710) (lf 3309863)) (node (lf 10404369013426501148690) (lf 12953526449) (lf 123709890961617) (lf 13087473688))) (node (node (node (lf 1105927) (lf 117659958689846) (lf 1105927) (lf 1105927)) (lf 819750800968704134) (lf 8560262142083443769480) (lf 132507057823917)) (node (node (lf 783713206245908614) (lf 1925344) (lf 783713206245908614) (lf 783713206245908614)) (lf 16040452239) (lf 123709085556937) (lf 2056315)) (node (lf 17044108140551) (lf 106115288703129) (lf 6376104027) (lf 3227975)) (node (lf 990878240020267148) (lf 55530236715013) (lf 486445941139456036) (lf 10469531676))) (node (node (node (lf 13356032135) (lf 1572971) (lf 13356032135) (lf 13356032135)) (lf 128105521160329) (lf 1679437) (lf 1080995317913600174)) (node (lf 3422724115) (lf 132504104607913) (lf 14295916691) (lf 7449862207)) (node (lf 87421443301511) (lf 16980123835) (lf 123709890978005) (lf 3309923)) (node (lf 1297054836638056472) (lf 7822338331541218279556) (lf 468430992672604198) (lf 13087522846))) (node (node (node (lf 92919001325703) (lf 1597547) (lf 92919001325703) (lf 92919001325703)) (lf 1925295) (lf 15906611405) (lf 1007667)) (node (lf 46732801122323) (lf 1482805) (lf 9002984002601856041108) (lf 3326223)) (node (lf 1253401) (lf 4228309039) (lf 9298167940976811278492) (lf 13087408144)) (node (lf 88255274378863047984037892) (lf 113812943986823) (lf 7047274537) (lf 12886278184))))) (node (node (node (node (node (lf 155655) (lf 117659019165736) (lf 155655) (lf 155655)) (lf 125906229469349) (lf 118211393151111) (lf 7047028777)) (node (node (lf 92919001325701) (lf 2064579) (lf 92919001325701) (lf 92919001325701)) (lf 7315234853) (lf 5436465223) (lf 2023669)) (node (lf 46730922074117) (lf 3557064724) (lf 51682885648454) (lf 3326235)) (node (lf 17593863929864) (lf 106115691405471) (lf 6376054863) (lf 125353990062096))) (node (node (node (lf 4630814725) (lf 125356405981236) (lf 4630814725) (lf 4630814725)) (lf 88859811084653856798556166) (lf 119311039013063) (lf 909419)) (node (node (lf 918828891648401540) (lf 16107864148) (lf 918828891648401540) (lf 918828891648401540)) (lf 3154436111) (lf 16040714383) (lf 16980549861)) (node (lf 117110136348821) (lf 9076653869361651925142) (lf 123709622509721) (lf 3326251)) (node (lf 120409073901723) (lf 680003) (lf 123709958062288) (lf 125354526933016))) (node (node (node (lf 4764917767) (lf 15772074038) (lf 4764917767) (lf 4764917767)) (lf 57727112241189) (lf 12175328519692063703106) (lf 139104127590573)) (node (node (lf 2951623176328392572936) (lf 15772450916) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 1369121227842879504) (lf 123709085524113) (lf 16846119099)) (node (lf 47832447000599) (lf 864792845495894168) (lf 14832853203) (lf 3244363)) (node (lf 122606218076303) (lf 97926681115943859833552900) (lf 128108474179749) (lf 15033663516))) (node (node (node (lf 22541666164741) (lf 13423370312) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034107016) (lf 7315497029) (lf 132507191877809)) (node (lf 12013707411) (lf 3959857203) (lf 1744981) (lf 3227907)) (node (lf 118209782161559) (lf 16980123829) (lf 139103053766813) (lf 3285391)) (node (lf 417827) (lf 56630151028807) (lf 9076870068535266394310) (lf 125354929586206)))) (node (node (node (node (lf 1597573) (lf 11275165736) (lf 1597573) (lf 1597573)) (lf 810742502202318980) (lf 8486466154191170060422) (lf 132506789404873)) (node (node (lf 110512261177481) (lf 125357748158536) (lf 110512261177481) (lf 110512261177481)) (lf 15906250925) (lf 7449731143) (lf 2007219)) (node (lf 46732801122309) (lf 12148056213) (lf 122609976533143) (lf 3195173)) (node (lf 972861642219094152) (lf 105015911309471) (lf 123710025195679) (lf 85772107743256))) (node (node (node (lf 13221568645) (lf 16107601972) (lf 13221568645) (lf 13221568645)) (lf 127005338443943) (lf 114912455598217) (lf 1958123)) (node (node (lf 87420906365063) (lf 14362173526) (lf 87420906365063) (lf 87420906365063)) (lf 11879702671) (lf 1513254010252525640) (lf 16443547829)) (node (lf 7822230220957885309074) (lf 106115288719541) (lf 119311307448473) (lf 3211583)) (node (lf 981886983818403986) (lf 1728707) (lf 106993846205060452603936802) (lf 16107372568))) (node (node (node (lf 11208302727) (lf 1597632) (lf 11208302727) (lf 11208302727)) (lf 468400752277372936) (lf 1925325) (lf 1957999)) (node (node (lf 792713258540826760) (lf 16108011622) (lf 792713258540826760) (lf 792713258540826760)) (lf 132504104607919) (lf 5839167571) (lf 16980484317)) (node (lf 47832447049751) (lf 549473243359494170) (lf 14698569883) (lf 3178833)) (node (lf 999903581552459918) (lf 125908377215173) (lf 9003056068993060733092) (lf 15771861020))) (node (node (node (lf 40133852274697) (lf 14362894422) (lf 40133852274697) (lf 40133852274697)) (lf 876591) (lf 14027432133) (lf 1085498367919587504)) (node (lf 14161240211) (lf 92484965266054652776169490) (lf 46734747664404) (lf 3326211)) (node (lf 118208171532423) (lf 16980025517) (lf 139103322218701) (lf 3219847)) (node (lf 24741763391493) (lf 56630687948871) (lf 9076870068535266164902) (lf 16107421726)))) (node (node (node (node (lf 106662426886276) (lf 100067638165556) (lf 106662426886276) (lf 106662426886276)) (lf 30239724216359) (lf 40136939708425) (lf 132506789388457)) (node (node (lf 7379454313395251101828) (lf 16107765832) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1417357) (lf 14966989007) (lf 2023603)) (node (lf 117108525670547) (lf 34638307581975) (lf 9076798002144061571222) (lf 3211559)) (node (lf 972878684850651272) (lf 12953575609) (lf 122609976598687) (lf 100065759117336))) (node (node (node (lf 13221666949) (lf 13087719478) (lf 13221666949) (lf 13221666949)) (lf 100617059360903) (lf 7969930299079227113608) (lf 1639370194860736556)) (node (node (lf 113811198713999) (lf 15302656100) (lf 113811198713999) (lf 113811198713999)) (lf 16040452263) (lf 132506252353743) (lf 16577781943)) (node (lf 17044108140563) (lf 106115288719513) (lf 977398781112287384) (lf 3293509)) (node (lf 144131132739452940) (lf 55530505183301) (lf 55531981545509) (lf 98966515908636))) (node (node (node (lf 13355835527) (lf 1835200) (lf 13355835527) (lf 13355835527)) (lf 97318121808009) (lf 1794243) (lf 132507192058031)) (node (node (lf 936845489248239752) (lf 2064491) (lf 936845489248239752) (lf 936845489248239752)) (lf 106114751766673) (lf 5839151123) (lf 778303)) (node (lf 87421443301523) (lf 16845889723) (lf 51132995575837) (lf 3318163)) (node (lf 18144022470673) (lf 117111747289221) (lf 61029808136231) (lf 98966650126366))) (node (node (node (lf 79791760605864921497911300) (lf 15302418532) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1532077) (lf 14832738501) (lf 1085497268139327664)) (node (lf 29138736029715) (lf 12550856883) (lf 9003002018649834406084) (lf 3326217)) (node (lf 7895918115861830975622) (lf 1135009372759752860) (lf 121510330736797) (lf 98965710602256)) (node (lf 55528088969221) (lf 98531217821735768159698950) (lf 57731273498697) (lf 2064419)))) (node (node (node (node (lf 4630585349) (lf 109963242962996) (lf 4630585349) (lf 4630585349)) (lf 56627600613383) (lf 468418346611163144) (lf 1049465172316979368)) (node (node (lf 9887797121271134789636) (lf 125358553464916) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3288719399) (lf 16040714439) (lf 1859795)) (node (lf 99516071190661) (lf 34088551759894) (lf 123709622509781) (lf 3326247)) (node (lf 87421711769747) (lf 106115624272048) (lf 1013431976714764496) (lf 109961363914776))) (node (node (node (lf 1543577607) (lf 15033876534) (lf 1543577607) (lf 1543577607)) (lf 1035923583082487942) (lf 8560262142083443753096) (lf 139104396091597)) (node (node (lf 927828394321764486) (lf 1966304) (lf 927828394321764486) (lf 927828394321764486)) (lf 8781505959783715618958) (lf 132505178579145) (lf 1007707)) (node (lf 30238650343447) (lf 101716973658265) (lf 8255152219) (lf 3293511)) (node (lf 1302559) (lf 55531042086981) (lf 468429893160960036) (lf 13087506460))) (node (node (node (lf 1122313) (lf 1925312) (lf 1122313) (lf 1122313)) (lf 6789194545579406164104) (lf 5436448837) (lf 1076488969238724782)) (node (lf 3422740499) (lf 132503030800529) (lf 14698602707) (lf 67077592039486)) (node (lf 100615985504407) (lf 16980074677) (lf 139103322218715) (lf 3342691)) (node (lf 1297054836638056464) (lf 8412634141899923931268) (lf 495453140528185382) (lf 109961766567966))) (node (node (node (lf 110511187370119) (lf 1925315) (lf 110511187370119) (lf 110511187370119)) (lf 128655344124076) (lf 14832738445) (lf 811091)) (node (lf 15944596496389) (lf 29140480991253) (lf 9003002017000365523092) (lf 3178773)) (node (lf 13745439023113) (lf 4228309023) (lf 9298154428528259072156) (lf 109960827043856)) (node (lf 88255274414894044026257412) (lf 127008023060679) (lf 57731273269289) (lf 11274838056))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033761832) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905424130181) (lf 127008023044231) (lf 132506789404901)) (node (node (lf 110511187370117) (lf 116561655005256) (lf 110511187370117) (lf 110511187370117)) (lf 7315234829) (lf 6376005711) (lf 2056437)) (node (lf 46732801155093) (lf 101716973740181) (lf 51682885648406) (lf 3211553)) (node (lf 84122774184073) (lf 106115691372719) (lf 52232641437727) (lf 9664552976))) (node (node (node (lf 9463472261) (lf 126455917625396) (lf 9463472261) (lf 9463472261)) (lf 88859811120685952352403462) (lf 114912455614601) (lf 876643)) (node (node (lf 918828892453732493) (lf 16913170516) (lf 918828892453732493) (lf 918828892453732493)) (lf 7449468967) (lf 8781650092566125265038) (lf 16980549845)) (node (lf 117110136283269) (lf 9076626847213796245654) (lf 119311441666201) (lf 3178801)) (node (lf 120409073868947) (lf 811075) (lf 123709823844560) (lf 126454038577176))) (node (node (node (lf 4765048839) (lf 16107618358) (lf 4765048839) (lf 4765048839)) (lf 26940786663433) (lf 1695949) (lf 8855504637150434525356)) (node (node (lf 2951695233922430500872) (lf 16107995236) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 106114751783081) (lf 132506252353681) (lf 1135045110511911098)) (node (lf 47830836371475) (lf 1531963) (lf 16846135515) (lf 3260747)) (node (lf 855771350710796430) (lf 117111747322053) (lf 9003074085041039229124) (lf 125354795368476))) (node (node (node (lf 40133852209157) (lf 14227767363) (lf 40133852209157) (lf 40133852209157)) (lf 385069) (lf 5167947789) (lf 132507057856721)) (node (lf 10403111059) (lf 3557187603) (lf 51132995510293) (lf 3252619)) (node (lf 100615985488019) (lf 12953428125) (lf 123709890928845) (lf 3342703)) (node (lf 811043) (lf 56630687899719) (lf 9076870068535266394278) (lf 126454441230366)))) (node (node (node (node (lf 1204359) (lf 15771959336) (lf 1204359) (lf 1204359)) (lf 1026915284316102788) (lf 8486466157489704943750) (lf 132506789404841)) (node (node (lf 110512261243017) (lf 126457259802696) (lf 110512261243017) (lf 110512261243017)) (lf 1417381) (lf 5302181903) (lf 2056439)) (node (lf 83417800140907063963435012) (lf 9002839869819446395028) (lf 135804653068439) (lf 3227941)) (node (lf 972878684850667668) (lf 105015642808479) (lf 123710025162959) (lf 86871619387416))) (node (node (node (lf 11074117765) (lf 16912908340) (lf 11074117765) (lf 11074117765)) (lf 100616656707719) (lf 128107668906181) (lf 1925347)) (node (node (lf 96216999387271) (lf 15772336214) (lf 96216999387271) (lf 96216999387271)) (lf 16040468655) (lf 1513254010252525584) (lf 16443416757)) (node (lf 7822230220957683957892) (lf 101717107974313) (lf 123709622395033) (lf 3350935)) (node (lf 1286173) (lf 1859779) (lf 15504023779) (lf 16912678936))) (node (node (node (lf 13355786375) (lf 13423345736) (lf 13355786375) (lf 13355786375)) (lf 468400752277356552) (lf 1695939) (lf 7449927727)) (node (node (lf 936828446616682632) (lf 16913317990) (lf 936828446616682632) (lf 936828446616682632)) (lf 132503030849681) (lf 6107603027) (lf 1139548161054703836)) (node (lf 47832446984199) (lf 1564859) (lf 9224371956933029675162) (lf 3178845)) (node (lf 999903581552427150) (lf 117111478853765) (lf 9003074083391570215076) (lf 16107405340))) (node (node (node (lf 40134926016521) (lf 1835075) (lf 40134926016521) (lf 40134926016521)) (lf 876603) (lf 14832771277) (lf 8892402629997261095088)) (node (lf 7748434236364146507923) (lf 12282405043) (lf 50583239688212) (lf 3350935)) (node (lf 118209782210711) (lf 16980025501) (lf 123709890863261) (lf 83572547584016)) (node (lf 55528357437477) (lf 47834057990151) (lf 9076870067985174806694) (lf 16912728094)))) (node (node (node (node (lf 1089541) (lf 12886376500) (lf 1089541) (lf 1089541)) (lf 56628003282983) (lf 468418346611163204) (lf 128108474212521)) (node (node (lf 7379454317793297612932) (lf 16913072200) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1941677) (lf 16040730831) (lf 2056419)) (node (lf 117110136283283) (lf 34088551858214) (lf 9076770979996205891734) (lf 3227943)) (node (lf 10404368998033204142098) (lf 12953575601) (lf 1004422578034032798) (lf 12886147096))) (node (node (node (lf 13221798021) (lf 109963377180726) (lf 13221798021) (lf 13221798021)) (lf 127005875364007) (lf 8560226109437932765320) (lf 139104396091621)) (node (node (lf 96217938911367) (lf 15436873830) (lf 96217938911367) (lf 96217938911367)) (lf 12819226767) (lf 123709085573265) (lf 16577650871)) (node (lf 30238247673875) (lf 101717107875993) (lf 1008925627905540248) (lf 3342661)) (node (lf 414348759850500108) (lf 55531042054213) (lf 59930162274341) (lf 100066027552796))) (node (node (node (lf 11208417415) (lf 15302393956) (lf 11208417415) (lf 11208417415)) (lf 128104447385737) (lf 1925339) (lf 132507191861423)) (node (node (lf 1204243) (lf 2064619) (lf 1204243) (lf 1204243)) (lf 132504104607917) (lf 14430150867) (lf 8255299679)) (node (lf 100615582834835) (lf 12953542837) (lf 1567303803656044572) (lf 3162467)) (node (lf 18144022437905) (lf 125907840311429) (lf 495453140528414790) (lf 100066161770526))) (node (node (node (lf 84122371432583) (lf 15436636262) (lf 84122371432583) (lf 84122371432583)) (lf 1925293) (lf 15906480325) (lf 1007715)) (node (lf 46730922074131) (lf 12282388627) (lf 8117540287063797563540) (lf 3178765)) (node (lf 7896026202252887867526) (lf 1564735) (lf 139103053717661) (lf 100065222246416)) (node (lf 55528894341157) (lf 118211393167559) (lf 57731273498665) (lf 98967321215016)))) (node (node (node (node (lf 4630618117) (lf 116560312827956) (lf 4630618117) (lf 4630618117)) (lf 56628540203047) (lf 468418346611146760) (lf 1080992019110232232)) (node (node (lf 112709673787525) (lf 126458065109076) (lf 112709673787525) (lf 112709673787525)) (lf 4228259887) (lf 13893165199) (lf 1859763)) (node (lf 117108257235077) (lf 279253416822489110) (lf 119311441764553) (lf 3162411)) (node (lf 120407194837147) (lf 1597507) (lf 1013431976714764496) (lf 116558433779736))) (node (node (node (lf 2617319431) (lf 125356540198966) (lf 2617319431) (lf 2617319431)) (lf 1384489) (lf 647245) (lf 139104396091565)) (node (node (lf 927837190414786694) (lf 2064608) (lf 927837190414786694) (lf 927837190414786694)) (lf 1450033) (lf 132506252353741) (lf 1007675)) (node (lf 47830836387863) (lf 106115288604825) (lf 6376087635) (lf 3342663)) (node (lf 52229017165847) (lf 55531042021381) (lf 486444291670442020) (lf 109961632350236))) (node (node (node (lf 22541666164743) (lf 1966272) (lf 22541666164743) (lf 22541666164743)) (lf 8560118009301034123428) (lf 6241787981) (lf 132507192107241)) (node (lf 3025491222364862709779) (lf 132504104607889) (lf 14430134419) (lf 3162371)) (node (lf 118208171548823) (lf 16980074653) (lf 123709890977949) (lf 3178861)) (node (lf 1297054836638023696) (lf 8412670172895966150788) (lf 131407277777063) (lf 116558836432926))) (node (node (node (lf 110512261111943) (lf 1966147) (lf 110512261111943) (lf 110512261111943)) (lf 1417261) (lf 15906480269) (lf 811059)) (node (lf 29139004497941) (lf 3557179428) (lf 9003002018649834291348) (lf 3211543)) (node (lf 17593863946260) (lf 4228243487) (lf 1826911) (lf 116557896908816)) (node (lf 95119098552453) (lf 118210990497927) (lf 7047258185) (lf 13087604776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xca246dc3e70a09 0xc92190c3210d2a 0x1334283432985de 0x237e083830091bb) (w 0x41c0bf48e185c6 0x172c34485d091c7 0xdec10a83168b97 0x1c2c39081fb04e2)) (q (w 0x1b7c37286e10dce 0xaec05f41fb800e 0x1a5434f85e68ba3 0x239e0a2817e91cb) (w 0x13e431b803507b9 0x1a9c36086cf09ea 0x1a0428348e989b2 0x13fc34584f691d7))) (q (q (w 0x1b3c34c84f889ef 0xb8c18c44ff8d4e 0x1462477c14d11db 0xfdc289c5130d26) (w 0xf3c27d45198b1e 0xbd40d648f1824e 0x1d9438c48f385ee 0x20bc31b88248e33)) (q (w 0x1a3c36748f5905a 0xcf419d87fa91ef 0xe141c5827c91f3 0x23ee2d585d6870b) (w 0x141247ec12109f1 0x19f42de48ff899a 0x213c30b88569203 0x18dc2e349038ff6)))) (q (q (q (w 0x241e30b85c6920b 0x24263fd83371061 0x242419a833f0ff1 0x1e4419987969213) (w 0x66a485c9090f2a 0xc920cdc5410696 0xff428b434b8d6e 0x1e4419c87968a83)) (q (w 0xf1c27a490d91f2 0x213c2978854921f 0x23f635788fc9223 0x22d2489c3ff0a25) (w 0x1bfc0a849158be6 0xb46168827c922f 0x24663dc833f0f65 0x169a48dc3c709ed))) (q (q (w 0xb8c181491d8986 0x205c19f87f6923f 0x1d543a448f991f2 0x248613884450e46) (w 0x1c9613886ef0e49 0xc82491c4d709f1 0x19fc2de4925845e 0x15dc35384f8924f)) (q (w 0x8c435a85ec9253 0x24b611483209257 0xc9a497c5910a25 0x153a498c6930d42) (w 0x1a0427649338d82 0x1c8e3918270926b 0x24de308823304c5 0x19aa49cc49d0cb9))))) (q (q (q (q (w 0x11d422c493b88ee 0x16942d3849b0a86 0x24fe34686ce927b 0x250631f82d30ce9) (w 0x5643edc7db0029 0xc9a4a1c15f02c6 0xb6c13149458d6e 0x15d448d49478c32)) (q (w 0x252e1e685cc9293 0xc024a6c6c50d45 0x1bc3b7494f8d02 0x25463b486e48edf) (w 0x9f24a9c0070e42 0x1d124aac35d06da 0x2546222800712a2 0x1d124abc2e305fd))) (q (q (w 0x190c2e349598ed2 0x2576171831692b7 0xd7e1af837104f9 0x3ba376c6ef0dd9) (w 0x19f42dc46ef85e6 0xa3c13e495f89d2 0xbbc194830f071a 0x258e17a86a292c3)) (q (w 0xd7a4b2c2f504f9 0x1b043514967846e 0x25ae08584ea92d3 0x25b642b83b7109d) (w 0x192c339828d0cd5 0x94c11d428d8cd6 0xd9c1c242538552 0xedc274496f873a)))) (q (q (q (w 0x25ce08087b492e3 0x1b9637386e5000d 0x1b9e181868109d5 0x19b433984710c95) (w 0x25de301841a92eb 0x25324bcc4a90ce5 0x1c44bb497b89ba 0x20741db882492ef)) (q (w 0x20fc1db883692fb 0x8dc4b2832492ff 0x2606116827c92cb 0x9c24c1c107123d) (w 0x1c84138495392a6 0x261633f83168e43 0x11124c3c0710835 0xd5c13e47458e8a))) (q (q (w 0x262e0cf854e9313 0x25ca471c13d11c5 0x19142e44973820e 0x263e09e831c931b) (w 0x1b7e37086df000d 0xc6a370c37d131d 0xf642e6499185c6 0x7cc301824a9327)) (q (w 0x28605080d0932b 0x26524cbc3d909ed 0x674077499980e2 0x8c43fd499b822a) (w 0x3c40c7499d9062 0x268626b8514933f 0x6524d1c2b3017d 0x4cc28449a5811e)))))) (q (q (q (q (q (w 0x26261b08988934f 0x16ea4d4c4d709f5 0x26b618189ab8cfe 0x26be1f385890a15) (w 0x26c6284867d0bad 0x26ce1ce82cb1311 0x186a4dac1010f6d 0x148c21a84390986)) (q (w 0x9cc13a8390936f 0x2c00481749373 0x26ee2c7851082eb 0x14424d4c51d1351) (w 0x145a4dec4dd0b16 0x1adc0b489bf89be 0xedc48084ec9383 0x19c42ef86749203))) (q (q (w 0x1c4035877c8bbf 0xd9446b89888efb 0xd641b3827c9387 0x27164b684ec86b3) (w 0x271e02c805b064d 0x176a4e4c49d0cb5 0x25b420d49cb8cfa 0x16bc2f349cd8822)) (q (w 0x654015830e939f 0xe1c1ac49d1823a 0xb341ac49d3873a 0x12ec2d349d593a6) (w 0x13b24ecc56d13af 0x276e20884cd12fa 0x16924eec5910b49 0x16824efc4b50b1e)))) (q (q (q (w 0x278e2c589e18abe 0x279645985890fdd 0x279e0c98029031d 0xe144f4c2a90739) (w 0xaf24f5c3611312 0xe1416589ed8162 0x27ae1b0898913d6 0x14224f7c2370645)) (q (w 0x14744d049f19396 0x18142fd888e93e7 0x27de1f3850893eb 0xc3a4fcc12109f5) (w 0xe724fdc6890d3e 0x11c42d349fd855e 0x184c261867293ff 0x1bb637680069403))) (q (q (w 0x107a501c58b0a25 0xb344c44a0580de 0x282630088c6940f 0x282e1ce83871311) (w 0xc3a1c8c34f0721 0xc8a506c6ad0416 0xac41934a0f856a 0x9f4508c2ef0652)) (q (w 0x1762509c68f0d86 0x1ad44f74a158b56 0x285e35a832893df 0xca61948a110721) (w 0x1a8a1c8c28f061d 0xacc0e74a1986a6 0x28761c783211437 0x176a50fc2a90641))))) (q (q (q (q (w 0x25841944a218b56 0xf9c20d43299422 0x28961e6820e9447 0x10ea513c30f09f6) (w 0xe72514c4c30c1a 0x15a427c4a2b870a 0x28be297881c945b 0x28c61b4835b04f9)) (q (w 0x28ce139827906e9 0xe7251ac5af0bc9 0x13ea50fc387143e 0x47c0ca8a37805a) (w 0xc8251cc6930d0a 0x10045144a3b8712 0x11144ac87329453 0x181444a49598786))) (q (q (w 0x1fbc0a68848947b 0x281e5038a0a947f 0x282e36786970b9d 0x290644b83b71191) (w 0x5e617782f302f1 0x290e0178291041d 0x268a2e8c4a50ba1 0x18c436349a380a6)) (q (w 0x1976316865c8d8f 0x102a207c3ab081d 0xebc2d8440b8756 0x10261d584088b63) (w 0xf7a271c3ad09c5 0xea41ed43df8752 0xf761d483dc87b7 0x103228cc5230a31)))) (q (q (q (w 0x18b432d440d8756 0x191e31586468cb7 0x192a324c62b0c91 0x18b449c464b8c56) (w 0x272631689c89273 0x88a31ac6230c69 0x78c113422383c6 0x78e0f18224844f)) (q (w 0xf12112c1e505d9 0xe841e142ed8742 0xf161d183f48787 0xf021f9c3a307e5) (w 0x189432843c18742 0x16b631385ac87eb 0x24da0fec1e103f9 0x1aac4a5465180fe))) (q (q (w 0x252e352898c926f 0x27e24c6c6ab1325 0x4fc4d749938d5e 0x282e3528a0a93f3) (w 0x259249ec3a91279 0x115447449658d6a 0x2586508896091d3 0x1a0fdc1e103f5)) (q (w 0x1b8c00346eb8dd6 0x1e37480068dc7 0x892138c71f04e1 0x1cac11246e98e52) (w 0x1c7e3a08444844b 0x1112394c7430889 0x1d24222472b8e8e 0x11163a584448e83))))))) (q (q (q (q (q (q (w 0x16b23a1c7590b59 0x1d6c2d647478eba 0x16b63ab85ac8e93 0x1c7a138c76b04e1) (w 0x1dac2d6471f8ed6 0x1c363b6870c8b5b 0x1ca2371c76d0dc5 0x1da437947298eda)) (q (w 0x1c3e3b4870e8de7 0x1cca38bc7690e2d 0x1da439d47338ed2 0x1d0e3b487428e77) (w 0x1caa003c765000d 0x1d5439a472b8eca 0x1cf63aa873c8e6b 0x1d02375c7550dd5))) (q (q (w 0x1cbc37d47418eaa 0x1c4e39787128df7 0x1c72382c72f0e09 0x1cbc37a471d8e5e) (w 0x1c2639787088deb 0x52397c87d0029 0xeb400a444f889e 0xea61d48014875b)) (q (w 0x523a5c87b0029 0xeac00a439f873e 0xebe1d780148757 0x52224c4490029) (w 0x1ffc00a445588aa 0x1d5e43a80148eab 0x523acc8650029 0x213400a475b90d2)))) (q (q (q (w 0x1d9644280148ebb 0x523b4c8810029 0x20d400a476b90da 0x1ffe43b80148edb) (w 0x523cdc79b0029 0x206c00a483590e2 0x1dee3bd80149037 0x116200ac7bd0029)) (q (w 0x3422c40138026 0x460088458801b 0x1d2222cc1e70e8d 0x79c2d6474783ce) (w 0x79e0f387428b5b 0x23a23a1c9650641 0x7cc4d647498896 0x5840ab875c8f7b))) (q (q (w 0x7cc49382fe909b 0x21a603e8a2890cb 0x13dc26d83cf0759 0x21b6353856909f2) (w 0x21c630286011119 0x21d617382e512a5 0x21de182830103e2 0x130c30983cd0879)) (q (w 0xe44015820e90f7 0xf4421e487d861e 0x17aa440c6130986 0x23a611888858d6a) (w 0x19d436182d306e5 0x185435286370d9e 0x191e14b864692cb 0x15a427f84f708ee))))) (q (q (q (q (w 0x23be1be88ee935b 0x284610282f3061d 0x28a626186190875 0x188c14184651241) (w 0x209a522c5bb0b7a 0x1b92523c81d07ce 0x141c28584d507d2 0x80e101830e9493)) (q (w 0x20da525c6a905de 0x1b3a526c83f0bfe 0x12d42ce46478c8e 0x294626d83a8949f) (w 0x2092529c4f711fa 0x225a52ac81d0bfe 0x206a52bc8c90bfe 0xe7252cc16102ae))) (q (q (w 0x28c41658a5b870e 0x297e1d884fc94bb 0x298615582b70199 0x298e26884cf12a1) (w 0x13ba532c9ab0631 0x24d41804a678202 0x85c10e8952926b 0xb54165827c92a7)) (q (w 0x29a609b86e485ab 0x1c02535c21b1429 0xc620a9c153000e 0x29be09b8a6d85d6) (w 0xcb40b783890649 0xc62538c6b705de 0x11e40544a738d02 0x29de1fd843494eb)))) (q (q (q (w 0x243a53cc12509f1 0x4c3ae4a7b8ae6 0x107a53ec00d0022 0x13aa53fc071076e) (w 0xcb41924a818aa2 0x29a60a08a689507 0x244a542c13d0631 0x1654289416d82da)) (q (w 0x23c635788f08b2b 0x244e1d283a109d1 0x188c38f875f0c69 0xb1413887268ebf) (w 0xb1638f874c84e3 0x1442393c379062d 0x18d2543c6b307fa 0xba43934a898506))) (q (q (w 0xf0437687368e4f 0x27b21e0c3a10046 0x189c2dd49ed871e 0x18b415a89549517) (w 0x2a3e33f85da951b 0x2a460b881690ec9 0x2a4e14f829d0639 0x6122edc0450bb5)) (q (w 0x16ea54ac065020a 0x12442eb4a978b56 0xd941b187d09533 0x176e02185da9537) (w 0x16e254ec4611511 0x11a42e04a9f8b56 0x3cc2ac4aa188c6 0x1cac372875101ee)))))) (q (q (q (q (q (w 0x11a42dc45598e8a 0x2a9635788a69547 0x1072553c4d709f9 0x188c5454aa980e2) (w 0x2a0e1778a829517 0xcaa555c0370751 0x841254aad846e 0x2abe08087c68043)) (q (w 0x3400980110ead 0x135c28f85408eaf 0x2a963548aa49563 0x2122559c6b71505) (w 0x49c3b24ab586ca 0x2ae61b787b8956f 0x2af654d8abb90c2 0x9f255fc3651105))) (q (q (w 0x217453e4ac1859a 0x1174230895e94fb 0x188c31385b888c3 0x2cc25c80d08c47) (w 0x2b0e00983aa92bf 0x2b1632a82370bcd 0x4c00680110ed5 0xe445134ac7915e)) (q (w 0x23c435782f3022e 0xffc0b88516944f 0x84c1254ac98d6e 0x2b3626784e89597) (w 0x92a567c5ab0b79 0x4f40c14ad18436 0x18341fe843a95a7 0x13ec23a83dc95ab)))) (q (q (q (w 0x2b5e005811709f2 0xf7256cc6550bd9 0xae44c44adb801a 0x2b024c4c9eb1366) (w 0x2b2c19349eb85ae 0xfdc1ff8ac29583 0x4c00887689587 0x45c1d54acb91a6)) (q (w 0x2b7e26b88f095bb 0x8ea570c3cb0879 0x2b8e2f585e5056a 0x10ca2d8c62f0b61) (w 0x10ca21dc43b005a 0x45c27d43df87be 0x2b9e025843495cb 0x2ba628981330639))) (q (q (w 0x144a2a3c5470d8d 0xeb2575c3ff02e2 0x2c40684aed89be 0x244c4334aef859e) (w 0x2bc61f085109227 0xc6a579c47707b9 0x1c843758a690442 0x12142eb42218e46)) (q (w 0x7a418744898912 0x34c01380a895eb 0x12c42d2402781a2 0x103a57cc59315ef) (w 0x4740ca4afb8936 0x18dc3674afd810e 0x4bc007809495ff 0x287c5184b018326))))) (q (q (q (q (w 0x27ac52d4b0382ba 0x63a582c35b1462 0xedc20d4b0782ca 0x19d2585c3e71613) (w 0x18cc2dc4b0d8c72 0x2c460b28514961f 0x16c15a85e30479 0x59449885169627)) (q (w 0x2c5603e83ac9263 0x145458bc49b0815 0x53446e4b198a2e 0x20042fc880a9637) (w 0x63c0258194963b 0x28961e78a24963f 0xf0a590c9fb0b99 0x83a591c6df0e62))) (q (q (w 0x8f2107c30f0722 0x73a592c2b30d6a 0x8242e44b27817e 0x16bc2e44b298c76) (w 0x283e15c8a0e9657 0x13da596c4d70a2d 0x12a43384a25944a 0x299e1db8a66965f)) (q (w 0x8f2598c3e70a15 0xa143af4b3380ae 0x4e40a186ec8ebf 0x2cd63a284451492) (w 0x13d259bc4d709e9 0x289259cc529079a 0x14744914a258a52 0x2896512830e9677)))) (q (q (q (w 0x19d259ec2a90479 0x70c0dd4b3f8986 0x163c258859c8387 0x2d0e26185a49683) (w 0x14fc2754b458a46 0x514284453f8a76 0x2d262d786a2968f 0x2d2e27a803509f1)) (q (w 0x2d1a5a6c0ff02fd 0x23f25a7c3a50746 0xf3c27b48fd8a56 0x131c2d14b518246) (w 0x2d561fc85e496a7 0xe7a5abc0b9039d 0x12d41cfc013001a 0x169424c81ce96b3))) (q (q (w 0x2bde2c78af696b7 0x28425aec10b0601 0x1acc28b4a118d5a 0x2d86149820c96bf) (w 0x168a5b1c52b10dd 0x21ac29885050afe 0x21ba5b2c3a50746 0x12a45b28b678a4a)) (q (w 0xe8c2088605082e 0x21ba5b2cb630742 0x2d944318b698a5e 0x2dae25485a296cb) (w 0x15fc0c5805d0832 0x14c428485050266 0xe841d283a310d6 0x3c45b48b6710c6)))))))) (q (q (q (q (q (q (q (w 0xe841d2886709da 0x2d8c5b287fd067e 0x1506359854090c7 0x13ea5acc4bf16b1) (w 0x100c5714b63879a 0xf7e21d83de95c7 0x1a0a5b2c6a71459 0x2d9e1d383a50d76)) (q (w 0x16fa5b4c4b70b49 0x16fe1d383a103e6 0x13ea5b6c2e31509 0x2d625b7c4f908ea) (w 0xdf45b64b5990f2 0x2dce2b384f696e3 0x2dd628880590a29 0x1722202c4050a25))) (q (q (w 0x15c28b4b778c6e 0xe9408384ec80af 0x1b40c14b798742 0x244e2a8891296f7) (w 0x2df603d833f04c5 0x29ea5b1c6ab16c5 0x29ee26b851f0d4e 0x1a8a5bfc4b30879)) (q (w 0x1a9457f4b8185c2 0x2e0e1b5884a95ff 0x5b25c2c3510351 0xb8c180416d8b22) (w 0x63419d812e970f 0x130c2d14b898326 0x2e365a3886a9717 0x20645c7c3630f75)))) (q (q (q (w 0xe942768b790202 0x2e325c8c8670742 0xe941d18b910a3a 0x218a5c6c84b1066) (w 0x1e64425852b1226 0x445ac4863971a 0x2d661e684f69227 0x12a42d34b8d8242)) (q (w 0x2e4e26d84f89723 0xe721cfc011073d 0x21e44894b958562 0x2afc4254913896a) (w 0xe7e43c839e957f 0x2202202c1630809 0x3c40c64881810e 0x2e6626d8b62972f))) (q (q (w 0x167a5cdc5af0b99 0x162c4994b9d8b26 0xe841d284ec9267 0x42c5c187ba973f) (w 0x219c55f8819173e 0x24743a447bb9106 0x2e0e3dd88631106 0x16fc33986190ff9)) (q (w 0x244c1cf82cd0cae 0x11dc518887307ba 0x21e436786330c6e 0xb8c5a584f516ce) (w 0x244c2d3439f8d4e 0xe7c34c86cf0c7a 0x2e0c441884b0d4e 0x20cc55f881910c6))))) (q (q (q (q (w 0x15a4441439f8f76 0xe7e43f87bb073e 0x10ca2dfcb750755 0x11b42d347bb87f2) (w 0x218e34c86ce9067 0x1a9c236847109ea 0x2afe1be83189227 0x2d9e35983fd0bd9)) (q (w 0x21f25c1c2970c91 0xe7c4374b9f811e 0x184c1e68432873f 0x19b25d0c3f70966) (w 0x8fc30e4ba38cae 0x2e362968b8c974b 0x248e09085211245 0x93259bc3cd166d))) (q (q (w 0xcd44254ba78426 0x2eae26e85149753 0x171a5d6c69d0b8d 0x1a2c34e85cd16c2) (w 0x2d865d4839e8d17 0x220a5d4c4c30879 0x212c1cf8879160a 0x2e625b0cb6110fe)) (q (w 0x1f40c94baf8226 0xcaa5d9c1611763 0xcd45824bb58d6e 0x15a435384f4976f) (w 0x2eee11883269773 0x1adc026804f1261 0x268635b89a09263 0x2ef617786ad061d)))) (q (q (q (w 0x1ab41028111061d 0x2f060478192977f 0x2e7c0c84bc38a5e 0x2f16148820c973f) (w 0x2f1e19782051779 0x10d25c7c101171d 0x23ac18d4bc98106 0x34009875a9797)) (q (w 0x2bb25e6c8a30022 0x1acc2898515080e 0xb4616382d095db 0xd7c32a82c90cd9) (w 0x8b41648262979f 0x2f4e35a832297a3 0x10f424e804f081d 0x1acc2044bd58866))) (q (q (w 0x2ac25ebc5e70bd2 0x1ad44b14ab18d66 0xde41bd892092c7 0x2f6e01b820c97b3) (w 0x1bb25eec5af11d1 0x1e6a5efc0fb021a 0x1eac00680110026 0x136c08b86ee8f37)) (q (w 0x157426e893297c3 0x12c425d80109267 0x2f962fc88cc97c7 0x5145f3c8eb0631) (w 0x2fae1a7827c97d3 0x2b2a5f6c6cf052e 0xbe2565c8d3001a 0x2d32183c0e5060e)))))) (q (q (q (q (q (w 0x57405e4b4d83a6 0x268c19a832100a2 0xcc014825c80a3 0x21d643a8300817b) (w 0x2f7259bc6ab166d 0x159c4874bdd8c16 0xc6c0238508921f 0x59428b4bef829e)) (q (w 0x1abc093820297e3 0x2b7e28f8ade8407 0x292a5f9c3b70b79 0x273a5fac32f023a) (w 0x24c40c949cf846e 0x1fce1b287f297ef 0x1fd25fcc47707b5 0x8b456c47f38fe6))) (q (q (w 0x289e26d8a268feb 0x2b662f4849317ad 0x10225ebc1d90309 0x62a5fdc5e7093a) (w 0x13f25fec16100f6 0x23a25ffc6ab079a 0x15ac2d34bfb97f6 0x992600c4c30a52)) (q (w 0x78417f41ff83fe 0x7863f987f103ca 0x26920f2c52f1239 0x23c29847f18a5e) (w 0x13f2298c18f0316 0x23c0c647f38d32 0x168424a85a6923b 0x300e35e8682934b)))) (q (q (q (w 0x301626185290b4d 0x6524e7c6b5139d 0x1972603c33f010a 0x30263368675092e) (w 0xf6a605c05d0495 0x12fc33a4c0d806e 0x131c2d24c0f8c7a 0x1a9c28e8a2c9823)) (q (w 0x12fc2d34a2d89ae 0x275260ac56d1827 0x2d843cc4c17866a 0x1d1e1d387468f33) (w 0x11620f3c3a703cd 0xe9c2d64459874e 0x16b65a78798874f 0x1e620b6c52302d9))) (q (q (w 0x147c59b4b4f96f2 0x2d862968bae966f 0x21ea491c6af1245 0xcbc525487b8a52) (w 0x21a629788689497 0x2852510c5f31441 0x1aac59c4b798be6 0x244e23789129673)) (q (w 0x2f42440c52f1101 0x147c5d04baf8c1e 0x2efe19e8bbe9743 0x2ff23fac60f0fe9) (w 0x15843a44bd1866e 0x21b6294886c8e93 0x2b5a54bc5f3152d 0x148c5a04ad78d5e))))) (q (q (q (q (w 0x281e1968a0697fb 0x29fa529c12114a5 0xe445124a7f8c06 0x2f3e3078bce944b) (w 0x26604c80090135 0x26e096800b0261 0x4b62f486910bd9 0x29aa098c2f3177d)) (q (w 0x136c56b45e98bee 0x118622f84608bdb 0x2302512c6af1449 0x26fa535c5fb0c02) (w 0x7cc2de49bf81c2 0x27d458e4ad78b56 0x1df43b7879c93eb 0x1df62f98ad68edf))) (q (q (w 0x1a0a58ec5ff10c9 0x7e41814bbf88b2 0x87402f824a9833 0x2c8e0f08b229837) (w 0x25e260ec5710f71 0x13142d349798c9a 0x308623a8c0c983f 0x16842d184c30a69)) (q (w 0x26164c285d89847 0x175a612c2a1053e 0x30a62d58c2787ce 0x1d5a615c1450301) (w 0x14a42ce4757918a 0x4e42834c2d8986 0x3c004812e985f 0x4e41f689509863)))) (q (q (q (w 0x25460f088dd0a0a 0xc6a56ec12715b9 0x43a619c14905d6 0x43e0f086df0dfa) (w 0x63a37ec28103f9 0x2f2a61ac1590222 0x2e5412e4c37828a 0x30e62958194972b)) (q (w 0x30ee46385ff1129 0x2eea61ec365117d 0x30fe3468685066e 0x4400680130ef5) (w 0x53c0874c418f12 0x168a621c1450292 0xc82622c4bf0ade 0x2ee2623c3890666))) (q (q (w 0xa545f54c498a3a 0x72c0e481bb056e 0x45c50885ec97d7 0x12c02785128bdb) (w 0x1acc1fe89bc9423 0xdf40a6831c9897 0x2f261e78bc8989b 0x2482627c73f07e5)) (q (w 0x31460f085810b0a 0x3246fc2e511bd 0x1b3a629c4c1096e 0x13f262ac6470c8a) (w 0x21da62bc6890d3a 0x7844a9487783c2 0x29160f08a4492a7 0x1a36fc1e10dbd))))))) (q (q (q (q (q (q (w 0x784371400783c2 0x298e0f08a628dc7 0x1b92376c1e10dd9 0x78437546e583c2) (w 0x1c8e0f087228dd7 0x1c82392c1e10e49 0x784524472183c2 0x54e0f081529493)) (q (w 0x9c2490c1e11241 0x7842ac427183c2 0xf060f083c08ab3 0x882534c1e114d1) (w 0x78459a422183c2 0x2f660f08bd8966b 0x2f7a43ac1e110e9 0x1c6c0f141e183c2))) (q (q (w 0xcdc4244bdf8dd6 0x183c4954c598f5e 0x8c430585e69257 0x7cc4024c5b8b5e) (w 0x119431a4c5d9156 0x7cc2d58ad70b76 0xc9c114827c98bf 0x3186347869b0d86)) (q (w 0x20d2378c6df0de1 0x22ec009800d0022 0x18f425e866a98c7 0x319e376844498cb) (w 0x176618d867f0bb1 0x137c35b81690a29 0x31a631b86748a2b 0x1eb43d18c6b8986)))) (q (q (q (w 0x7cc1814c6d8f5e 0x98c015825e98df 0x24fe34d893e98e3 0x31ce0eb81d90f61) (w 0x41c63ac0ff0f81 0x14942d34c778602 0x31ee4c0812c98f3 0x3b6076854d0359)) (q (w 0x1a4c0b283350649 0x5944d0454d8d42 0x2bb420585129343 0x31fe19d8afc98fb) (w 0x32062c283e30a09 0xf9c1f481e108b1 0x245e37189169907 0x1acc11984070bd5))) (q (q (w 0x321e06c810e990b 0x322608e83311419 0x2eea645c3b318cd 0x14b427b4bbb8d6a) (w 0x10d2646c3cf023e 0x323e1e784f70052 0x13f2101c32f0405 0xc62648c6af024e)) (q (w 0x1b9a649c2e3028a 0xb6c4074c9583e6 0x130c3354c9791a6 0x325a64cc62b0c5a) (w 0x1ad462d4c9b8c0a 0x327e0278408993b 0x93a650c2db11a5 0x1cec1f94ca383e6))))) (q (q (q (q (w 0x3840ca4ca58e8a 0x86c4ae4ca78326 0x114c2268c629953 0x17ec64b4cab88ae) (w 0x263e10d898e992f 0xb7c6208a051125 0xec4226845708a6 0x19ac254862f0b8e)) (q (w 0x32aa656c62d0c56 0x32b64078cad1932 0x1e6c657c1d70305 0x2b1c0b781650fd6) (w 0xc8420d813307ce 0x86c2e788450762 0x93c12681e90426 0x18ac22b8453089a))) (q (q (w 0x184c449806f0c5e 0x203c1cb82bf195a 0x115c22982df1882 0x325e1cd8c97089a) (w 0x2112656c1070301 0x32c6109821b0646 0x325e64b86a511ad 0x329c0c981630e5d)) (q (w 0x231464b88d28e5f 0x32ce10d8c36992f 0x32c265ac21b0499 0x2112658c6b705de) (w 0x7cc4158cb1196a 0x32c62fb824f049a 0x1ac3c482df11a5 0x7cc48f4cb7901e)))) (q (q (q (w 0x3c408e88451056 0x64c0ca872f02ca 0x17465b87ab0a4a 0x22ec6588c97101e) (w 0x2b1c4078397057e 0x325c226845308ae 0x2ccc192472f8736 0x9ec4e14b338646)) (q (w 0x32c636d831c84f7 0xf9c18184d50781 0x237428588eb0a0e 0x1eac0ae87eb0b12) (w 0x8741908133196e 0x1194124824f0426 0xe5c15f877d152e 0x325c0f9872f0bee))) (q (q (w 0x1cbe13d882b101e 0x92265bc11f1871 0x7cc39788450436 0x17dc15f827b1056) (w 0x32841cd880f192e 0x84c1f0812c8bef 0x313e3768c4e8e5f 0x325e18d8681168d)) (q (w 0x224c3ab806f1945 0x11342f8860d0c0e 0x1072650c45708a6 0x326c037824d0e5e) (w 0x19ac64c84a91126 0x203c13d882b1942 0x22ec16f82db1882 0x113431682bf11a6)))))) (q (q (q (q (q (w 0x232c315845708a6 0x2f6c2e3444d8bee 0x52428344538b92 0x17de08983aa88af) (w 0xeaa397c335160d 0x168a071c03501c6 0x1a9c3674b078ad6 0x2d1a620c62b0c62)) (q (w 0x3122539c14514e6 0x135c5a54c4989ae 0xc8264cc5690d4e 0x5fa64dc33702ba) (w 0x140c18e4ca18266 0xb9c4a94cb99442 0xedc56b4cbb85ca 0x1bc6378807295af))) (q (q (w 0x27c61f8814f13e1 0x2a3e10d8a8f062d 0x32e610d8cb91965 0x23742758133172d) (w 0x1c41274b97899a 0x1136226885c997b 0xc1202bc05b00ad 0xd8c3e64cbf83d2)) (q (w 0x330e226839c9983 0x2bb2662c1071269 0xbfa576c15f13ce 0x1542054cc783e6) (w 0x332e1db84ec9993 0x33060c181d91981 0x1fac2c8851d0a25 0x4cc0a2813d115e)))) (q (q (q (w 0x22bc1bb8c92999b 0x147441583431986 0x1f342b584f706c6 0x6040c180f103b2) (w 0x29fc4518311199a 0xec455483e1118a 0x1eac03884a9083e 0x1e2433685f1101e)) (q (w 0x18ac3168671098e 0x9ec4154cc3889a 0x1ad42f78213132a 0xf846558cc3108a) (w 0x224c40780711552 0x181c306860f118a 0x17c442e87ab0c5e 0x18b433884a90cda))) (q (q (w 0x2656226862b11a6 0x33041db8ccd1145 0xf8420f8615118a 0x1e2403684a9083a) (w 0x19c42618893098e 0x18b4226866d0be2 0x7a42e74cc18c56 0x187410d86ad0496)) (q (w 0x232c3178cc1101e 0x1b4254841f0762 0x19b42f884c70f12 0x18b433884c31126) (w 0x235a660c44d0c56 0x330e1db88a31892 0x33361f388af0762 0xde40f88a690e41))))) (q (q (q (q (w 0x92c18d8c250586 0x203c10d8cb51952 0xb8c66688c50c2a 0x107420f8cc11056) (w 0x19b42f888790c42 0x1e2403688cb0952 0x19c42618893098e 0x203e226862b0c5a)) (q (w 0x19b430a8cc31189 0x18b433884c31126 0x29a61d8844d0c56 0x13ec612c0330419) (w 0x1aac28e84d70b9e 0x9de317862b04ee 0x54c660c2e70601 0xee40c0818503ae))) (q (q (w 0x187413b88a3020e 0xf9c1d888af14d2 0x20ac20e841f07d6 0x1e24036880f04f6) (w 0x32ac26184c71126 0x17c425489951196 0x18ac316866d0ce2 0x234c42e844d10f2)) (q (w 0x4dc0bf42778f56 0x18ae1db893487d7 0x14742cf462d820e 0x54a3c4c56b0b22) (w 0xb14257415385ce 0xbdc0b3899a858b 0x3dc0c044af89b6 0xefc2de47ab8272)))) (q (q (q (w 0xfc451045bd83ea 0x1c420f421d843a 0x1c8410c86e4901f 0x4e40a186ec9197) (w 0x26562b48c4091a7 0xe724cdc0590811 0xfc64b4a218666 0x14d2534c1450082)) (q (w 0x31062d185a1098a 0x28820ccc3490331 0x9ec42e43498712 0x1bb4246844484f7) (w 0x9423185530dba 0xc1427585050cf6 0x24d40a581470602 0x18842c484cd11ba))) (q (q (w 0x224a310c10b10f2 0x231463c84270c56 0x270435186a50d96 0x63c09784df05ee) (w 0x1adc0b2819313ce 0x42c31088af0a4a 0xddc1c487cd0fd6 0x18c419a839d06d6)) (q (w 0x9ec415844d0c5e 0x9de4ca88a304ee 0x42c13d8b871055 0x9dc422836b0f9a) (w 0x9ec41589951146 0x9ee091899684ef 0x22ec42e827711ad 0x109e263867084ef))))))))) (q (q (q (q (q (q (q (q (w 0x1072226c87d0315 0x844130462180de 0x18be08686e48c57 0x18c602f81430301) (w 0xfcc02080470499 0xef455184e88d97 0x9bc37486828f9b 0xfb454c426f8c52)) (q (w 0x1b94137874512a2 0x155a374c4cd000e 0x155a3a8c72b0ea2 0x1414469853f0ea6) (w 0x13b423183a10a12 0x14ca3f5c4cd09d6 0x14ce21c84370986 0x2c2a415c4c70b4d))) (q (q (w 0x189c137484580e2 0x188c29d855884df 0xedc4b883e908c2 0x122c08284cd14fe) (w 0x21761de84e88ab3 0x17a4619862518cd 0x2a2c39448798436 0xfcc61987390486)) (q (w 0xefc5348879189e 0x30ac29f8463076e 0x122c2d684eb09da 0x51446e84cd168e) (w 0x122c2ac8c4e8b5b 0x29f22acc0f7020a 0x186c21b48798b26 0x13ac2a98abc8c37)))) (q (q (q (w 0xd9455c4893899a 0x22be0808abc9147 0x16f43e686e91126 0x4e417d84cd0b56) (w 0x4b2449c8dd0286 0x255430682370caa 0x20c442c827710be 0x133428283e112da)) (q (w 0x1ad41c48a829177 0x16cc1b288ba918b 0x22ee266889309da 0x1fba46bc4c50b45) (w 0x233c4248861118a 0x4fc09988bb118b 0x89a45dc89311ba 0xa76125824f053a))) (q (q (w 0x231445d81011145 0x2374099813f1126 0x2d4c262861a9127 0xd944e2877910aa) (w 0x235c45f461b8aa2 0xf8430d88970f16 0x1eac284805d00d6 0x15441d886e90272)) (q (w 0xbec27584ed0a7e 0x174c449857f0b66 0x1f342de8845043a 0x1ba230dc4cd0b56) (w 0x1f3430d80f70b02 0x13342d5821d0b7a 0x1c7a2dec89305f6 0x155c3f5874f0916))))) (q (q (q (q (w 0x13ac27684630a7e 0x17c0c0461b899a 0x1eae46986ed0dd3 0x1ce4284800507e5) (w 0x111439488d30f56 0x14fc42d87eb8b0a 0x133427584ed08c6 0x13b41df83b706ca)) (q (w 0x23543f54845899a 0x118c1db83bf108a 0x133427584ed0a7e 0x2116023824a8fd7) (w 0x22ee0a1805f0a12 0x2aea4cac8d70ef1 0x16f43f589978202 0x40454d4a219126))) (q (q (w 0x224c2de8a210fd6 0x212c5c784ec8b7b 0x1b6c2f447eb8742 0x224e0a288dd1972) (w 0x7bc14f87cd18a1 0xc7433f82e9049a 0x8645f7805f1176 0x2d1c2d688930ab2)) (q (w 0xa7e0a288dd099a 0xa7c42d83630f95 0x1fac2de85ad0202 0xd94409429f899a) (w 0xa7c2d6c7fb0ab3 0x75c0cc80de853f 0x1d453782eb03b2 0x111438286f50dda)))) (q (q (q (w 0x118c1db83bf14d2 0x13b44738c2b0a7e 0x13345a3848b09d6 0x89206fc14511ba) (w 0x1a0c0ccc1fd04d2 0x1c54388853d053a 0x116403883e3166a 0x234c59186e30dd6)) (q (w 0xe8c0a18139028a 0x17aa112c4630a0a 0x213c12586090426 0x8941dc801d004a) (w 0xf8442c86b50b5e 0x216c42b84cd0a0a 0x31a2134c1451062 0x131442f85bd8c26))) (q (q (w 0x228c0ec88550ef2 0xafc54a884f10ae 0x2c8c00e8025049e 0x4e417d826907ce) (w 0xe8c27584630286 0x237426684ed0a0a 0x9bc112426990c2 0x50c09c8145000e)) (q (w 0x89a112c5050746 0x1bf40fe824d04ce 0x265c13441fd853a 0xf9c5914267853e) (w 0xe8c0a18139044a 0x28ea112c4630a0a 0x9a642487ef065a 0x74012824b0426)))))) (q (q (q (q (q (w 0x13ac2768365044a 0x4fc0a2813305f6 0x99c45784cd11ba 0x121c2224267853e) (w 0x1c591826f1552 0x4e40a283a111a6 0x161438f426f8a06 0x1c162ab874f10b6)) (q (w 0x76442a8995109d 0xe842a8857f0e0a 0x118c1378a950772 0xa7c276853f0c62) (w 0x99c26684eb05f6 0x84c1b282688e0b 0x7401287050496 0x4cc0a2813f04de))) (q (q (w 0x99c29f829f05f6 0x13ac27684630c62 0x235c3c34705899a 0x1ac4ac88911172) (w 0x604245807100ca 0xe8423187050a12 0x13ac276853f0aa2 0x99c2bf829f099a)) (q (w 0x111214fc99704cf 0x2a6c14f47058b0a 0x7f2133c2670202 0x1b8c37587150e22) (w 0x1d3e1d98c4e853f 0x1bf412547cd888a 0x1c443f5c21b196a 0x22e2449c6eb189e)))) (q (q (q (w 0x1bf412648af8b3e 0x105459148bb8496 0x10544ac48e7803a 0x14240c0848b003a) (w 0x118c46e853f132b 0x288626684eb09da 0xc12133c2670b59 0x28ee40b85ad83e6)) (q (w 0x218254cc2a70499 0x1c8c13b829b06be 0x110c29e868305ca 0x6bc3d587530aae) (w 0xa740f586eb0e8e 0x1b8c38a8b2307ce 0xe8c0a1813911ce 0x8940a284630a0a))) (q (q (w 0x133446e84ed09d6 0x216c59a47ab9476 0x14141f183a30aa6 0x28ec59187b9099a) (w 0x23740a181390f56 0x13b423185050746 0x205a3d5c4cd09d6 0x13b43d58025060a)) (q (w 0x41c40b47ab899a 0x1eae13387ab1477 0x20bc551c36b0f69 0x2c2e009881a957b) (w 0x10dc607808300f2 0x163441682df0c1a 0x7643ba84c50b46 0x9dc41383b1030a))))) (q (q (q (q (w 0x10dc306882c971f 0x1740358775098a 0x11144138483171e 0x25f455e855312a2) (w 0x20a43ea8823105e 0x50c46983e1027e 0x154428283a311ba 0x16cc27584630762)) (q (w 0x2af62d684cd09da 0xb0412682a5018d 0x14f434182e50e46 0x155c04e81dd0886) (w 0x18941c086dc813b 0x2cd446f862904da 0xa740f5809d0aa6 0xf9c20983e30e8e))) (q (q (w 0x8944738b23030a 0x1bac09f8145157a 0x1c5438388d30ea6 0x1b7c37b86e30e5a) (w 0x50c28283a30272 0x13ac276846311ba 0xdac417409d899a 0x274083822592e6)) (q (w 0x2b42c68b0a813b 0x131401385a30946 0x76450587750c86 0xdac1b487b5041a) (w 0x208c40e8825105e 0xc14136c2770faa 0x9412782bf0aa2 0x13b41d883b9077e)))) (q (q (q (w 0x4140328a9509d6 0x4fc3d5809d002e 0x27613384cd11ba 0x18c4414826f1329) (w 0xb9c341426f8742 0x288447386290c4e 0x1c12152c5090302 0x11121c0c82911a6)) (q (w 0x14d42548487115e 0x234c59184111552 0x5ec28081390a06 0xa941d086310afe) (w 0x14fc31884e504de 0x13b423183a10aa2 0x1dd2137c4cd09d6 0xe040c0806b11ae))) (q (q (w 0x14fc2bf882312fa 0x13b423183a10aa2 0x9bc2d984cd09d6 0x274133826f0b5a) (w 0x9bc1338a3a84df 0x340088b0a854b 0x41c11282a48703 0x205a112c26704de)) (q (w 0x2a540df801704da 0x13ac1d88551013a 0xafc0c083bf0772 0x4142768025049e) (w 0x8940328267099a 0x4142768025060a 0x111204ec4cd044a 0x4e44698b2307c6))))))) (q (q (q (q (q (q (w 0x1fea0dfc3a30286 0xdac4094225813a 0x154c137c7b304db 0x1c8c14d8a30854b) (w 0x203418288df03ee 0x8944098277020e 0xefc0a181390dd6 0x13343fb810709da)) (q (w 0x2743fe826711ba 0x203415281be8273 0x9418242a588c6 0x89409c82a50827) (w 0x13ac27688dd0a0a 0x99c26687f7020e 0x104c4694139813a 0x28842c28445044b))) (q (q (w 0x1d40ec861a854b 0x14240c0817f0082 0x161422286f511a6 0xefc29f84eb08c6) (w 0x133408384ed076e 0x1fdc40687fd00eb 0xa9409c809d04ce 0x20343fe81390a7e)) (q (w 0x41c27584ed08c6 0x99c266809d0fee 0x2bf45d9875c8273 0x35c0a488310662) (w 0xa960f2885e84cf 0xedc209c855109e 0x4e43cb85510887 0x186e26684ed09d6)))) (q (q (q (w 0x189630684c30865 0x7bc32782e90e45 0x16ac54b85e90d06 0x1bd61b287ae8bd3) (w 0x1f43b246f78f26 0x63c0c981110e0b 0xd94520852f18fe 0x4cc61e872d8676)) (q (w 0x20b23d5c5b311ba 0x208c4be88af83ca 0x16cc09c86f70f56 0x13ac2a8861b0f57) (w 0x7f230dc4cd09da 0x1c7c3a2870b0e2e 0x1bb40a481fc91af 0x237e22287130e3a))) (q (q (w 0x99a37bc6f70f2d 0x99e591884f1222 0x265634183131175 0x237c40b85531571) (w 0x99c1f1841507ce 0x114231881710c2 0x1c2c38e81fc84cf 0x99a1d3c3a708b2)) (q (w 0x133428288dd0f32 0x1a3c57f885e84cf 0x84c19882ef064e 0x99c1dc84128e3b) (w 0x14f446b42678aa2 0xa7c06e83a70d06 0x1c4429e8994874f 0x9412548d788b2))))) (q (q (q (q (w 0x239c1f3821b1646 0xee41f18c6691bf 0x13ac13384ec932b 0x4e430d86f7099a) (w 0x22be457881c84cf 0x287c4244a3b9046 0x2a5619d83651386 0x15440998abd9476)) (q (w 0x133428283e711ba 0xee41f183a69617 0x154409984cd157a 0x23121d3c04508c6) (w 0xcd40c94abd86ca 0x208c40e88150a5e 0x10544738147157a 0x4cc58583a700ba))) (q (q (w 0x1334282804508c6 0x79446c43a791ba 0x15441b28897117e 0x1bb437588d6957b) (w 0x239c26683b9132a 0x118c022814911be 0x235c55e8a3a91af 0x13342828551074e)) (q (w 0x1bdc133879911ba 0x133427584ed0272 0xd9446a42678c36 0x186e41483a790b6) (w 0x85c490426784ce 0x9dc50946f787da 0x248611c85ea91af 0xc941c1838704f9)))) (q (q (q (w 0x15546334a1384ee 0x2ae451dc1090aa6 0x2184152884f07c6 0x1e6442d88550f2e) (w 0x11406c85510272 0x2ae646e84cd0a0a 0x2122010c0190041 0x99a55ec7af0662)) (q (w 0x107c4884ab99572 0x21542d185a10952 0x1ce06480729617 0x32631486270d05) (w 0x2ae2313c7150539 0x225a314c2fb1536 0x28ec0c783e30a5e 0x22fc3d788d50676))) (q (q (w 0x1414022862906ca 0x237455c813301b2 0x3c409c8799099a 0x302a314c2fb04ce) (w 0x24445cf81910e3a 0x7a442c83e7109e 0xbbc194830f0d6a 0x9dc35488310662)) (q (w 0x322403e875c8e3b 0x213c4888b9f0322 0x21640d583e70dde 0x157434986b506ba) (w 0x1c7419882ef0652 0x245c0de88551062 0x1e6428280450266 0x64613b86a9035e)))))) (q (q (q (q (q (w 0x6ae2d982a512d9 0x17420a8911172d 0x1bbe266850509d2 0xecc34186bd1329) (w 0x86c209831308b2 0x13a422186fd0496 0x11437587110dda 0x216c46e84cd0a0a)) (q (w 0xfd436e44138dde 0xf0a220c4410d7a 0x1bb439b89950886 0x13a401180d90f2e) (w 0x141402287990c52 0xbec13388dd099a 0x1d3a221c85b0272 0xc542208443087e))) (q (q (w 0x104c1268cb5042a 0x64437687670dde 0x14140228c870f2e 0x18a427480230f32) (w 0x99c07888dd01b2 0x104e266813905f6 0x313c22286bd0bd1 0x92c4b883bd0b6e)) (q (w 0x1c4437684e91176 0x11043e644438dd6 0x110c10a83150436 0x15743778a7d0906) (w 0x216c42a84130ada 0x1bb43b380f10322 0x8c64380d90f2e 0x1143cc862909d2)))) (q (q (q (w 0x99c46e84cd0a0a 0x646430813905f6 0x642160c2c10e41 0xf9c44b441386ca) (w 0x9061208443853a 0x90445d85b31481 0x63c0c5852f00ba 0x141402284e90266)) (q (w 0x90645f88dd099a 0x7a451f8bbd1481 0x62c297805d049e 0x22fc19d8133031e) (w 0xbec48b81bd0482 0x1c44371871509d2 0x1143d7833b0dd6 0x1e6446e84cd0a0a))) (q (q (w 0x85418a84408483 0xecc1f388bb132a 0x1c443768767076e 0x133428280450dd6) (w 0x17444b831591ba 0x4cc0c7818b0a5e 0x235426684e911ba 0x1ebc19d8241117e)) (q (w 0x13a401181910826 0x1e6426688dd01b2 0xbec13380f10272 0x7ac18241918c52) (w 0x104e09c87968483 0x282a2dbc191102d 0xf9c31b829d03d2 0x133442789c5082a))))) (q (q (q (q (w 0xa0c12745e98762 0x7cc3de8c5f00ba 0x18941e1843510b2 0x17a4208852f0986) (w 0xec42a883e110be 0x1cdc27584ed08c6 0x1b8c38a86ed0ec6 0x23742668505008a)) (q (w 0x1102141ccc10f32 0x7ec4ca826b06f2 0x7ac3b38b2311be 0x52448f86ed03e6) (w 0x2374282804505c6 0x133427584ed08c6 0x110414188548883 0xc12141c85b0f32))) (q (q (w 0xa0e14185e983e2 0x16bc30389670bd5 0x2c7442c88570d6a 0xa9442f884f07ce) (w 0x139c13b857107c2 0x1ee441884cd0a0a 0x19542f746298216 0x1a3c34b8859046e)) (q (w 0x25b457f83e706be 0xf84152885f109e 0x18a427482770ae2 0x133428288310f72) (w 0x300a152c2830216 0xedc1d989951906 0x93a314c0fb099a 0x320c0f985c1153a)))) (q (q (q (w 0x117c2ab853d0d06 0x17431484e9083e 0x13340c7818b1222 0x1d8c3a9810b01e2) (w 0xc44171834103c2 0x4cc0c881390f32 0x23742668505008a 0x21521a0c5b710b6)) (q (w 0x16dc1418341054a 0xa7a141c1390826 0x2a8a14fc023076e 0xf9c14f84e91476) (w 0x14bc02e881d07c6 0x205419a818f0316 0x141402281330f32 0x3c44148793099a))) (q (q (w 0xfd2152c8dd01b2 0xc5c36e821b091a 0x9ac1bc82e90d7e 0x2be42ae838084d7) (w 0x25f43d5852f13b2 0xa9458d87d50b66 0x4e413388230f26 0x184c219434184ee)) (q (w 0xc521c0c52f0986 0xc562668505082a 0x10fc5cb805d1125 0xc5440e83c30a5e) (w 0x8c37687370682 0x1414022879909ce 0x237406c8829099a 0x99c4118793054a)))))))) (q (q (q (q (q (q (q (w 0xa9609c81910506 0x321c51d83e3115d 0x133428280450f32 0x237406c88290f26) (w 0x42455143158aa2 0x208c15284e9062a 0x64409c84cd04ce 0x154c3c642678506)) (q (w 0x16b41e1899506d6 0x1143cc86ed0e6e 0x118c3d488dd0a0a 0x17a426684eb09da) (w 0x7c422042a59982 0x1e321a0c91f062b 0xa9408583f586d6 0xa8454c42a58272))) (q (q (w 0xb94390837f0dba 0x116429e81eb0d06 0x239c1f38995053a 0x13b423185ad1646) (w 0x1c5437686e509d6 0x133428280450dc6 0x2c1446842a191ba 0xdfe13b8843066a)) (q (w 0x1143cc82a1122d 0x330446e84cd0a0a 0x104e2f4837f0543 0xb8c48f80c90629) (w 0xc563cc84cd0826 0x63419a852f12fd 0x2a2454b44138316 0x104c02e829d049e)))) (q (q (q (w 0x21942d98763077a 0x2edc463441383e6 0x1f3a21fc277107e 0x10fc1b587bf0702) (w 0xf841d886290883 0x1a3c509453d8216 0xcd431b8aff127e 0xdac1b487b70f9e)) (q (w 0x13a42a88557887e 0x42c17e853d0b6f 0x1b8c38a837f0826 0x3c40f080fb021a) (w 0x4cc2668505008a 0xf9c14e437f91ba 0xec4220853d882a 0x1c54209810b07c2))) (q (q (w 0x78407d810d0dc6 0x1334282804501e2 0xdfc2db88dd0266 0x42c07881330826) (w 0x434371871503c2 0x23742668505008a 0xdfe3cc831501f6 0x7ea209c2e3198d)) (q (w 0xbfc220c2e303d6 0x324135c41304d6 0x7843b3837f05c6 0xa9418a810d01f6) (w 0x141402281390f32 0x99c14188dd099a 0x22e40f882a0854b 0x22e43cc8341060a))))) (q (q (q (q (w 0xcd458288bc862b 0xdfe13b87a3107a 0x9aa220c1f30881 0x7843b3837f05c6) (w 0x22e418a810d01f6 0x1e641418267054a 0x133428280450272 0x644417426791ba)) (q (w 0x17a4150419184ce 0x1af43a2428391aa 0x13a420f868308be 0x225c1f186291906) (w 0x63c0c5852f00ba 0x22fc3d78849066a 0x3ec37280f1099a 0x7cc17e8799021a))) (q (q (w 0x218402288d50266 0x133446e85050506 0x14bc02e84428543 0x212419a818f0316) (w 0x218415088bf0f5e 0x43407d86e30e2a 0x4cc3cc828301e2 0x23742668505008a)) (q (w 0x7843b3826a8507 0xb8c0a48341021a 0x99c0c888d50506 0x133446e8505008a) (w 0x205a0c8c1390f32 0x1d043a342679576 0x20c2135c3e307ce 0x63a141c7b706d6)))) (q (q (q (w 0xb0c16042a1866a 0x22d42b887c6854b 0x222c2b887be8583 0x18dc30985ca85fb) (w 0xd0660e8854862b 0x217c42b8381109d 0x231a1bfc8550f2e 0x9dc412883f140e)) (q (w 0xf9c20a829e8887 0x13b42318b22853f 0xdac3e245b789d6 0x1a9436685ce8bd3) (w 0x4340f8891e8ddf 0x215461e88228e3b 0x1d3e0ef81b68e6f 0x10fe42b843f0f49))) (q (q (w 0x1d4e427831510bd 0x282a3b3c36b0f7d 0x1f3631b87ab997e 0x224e45c85710f95) (w 0x22be1d983e91329 0x1114284814b03c1 0x3ec26683b3115e 0x239e2978b4291bf)) (q (w 0x160e2c3858311bd 0x211246fc57103c9 0xf412548458082 0x211642285090086) (w 0x1b0425a800d0419 0x282c57f85a306e2 0x223417e87bf0c6e 0x2d5a17ec27711ce)))))) (q (q (q (q (q (w 0x67c1af8c63071e 0xdc613b815d17d6 0x10cc02e81891581 0x159463184b3086e) (w 0x245c28483e106e2 0x7a4348869f108a 0x18dc30983150b8e 0x1f8c445815d0d4a)) (q (w 0xbf441e88b50f8a 0x15c45c541898f32 0x6243d1878d0f3a 0xec4266845b0766) (w 0x1114550885c8313 0xdc63e6843e85fb 0x211c3f683351605 0x9dc1b887ad10be))) (q (q (w 0x12d402881ce86e3 0x168c1c4815d098e 0x212446c88bf0fde 0xec41b888610f5e) (w 0x14627584ed0aa2 0xdc63ec836b0f61 0xa0c53e815d0aad 0x2bfc25f84b50d82)) (q (w 0x21522b2c43f0b46 0xfd43cb485d8bd2 0xdc61b8885d0aca 0x16bc1b585db0f91) (w 0x21140f485cf0b52 0x256445781e10a12 0x224c3528637088a 0x13341b882c10682)))) (q (q (q (w 0x3ec086810b0f32 0x154427481890762 0x3c417d84cd06e2 0x62607d810d0216) (w 0x1f3c0ae85710aad 0x22f442f88470fda 0x62608581890f5a 0x212446c8c170fa1)) (q (w 0x42c0c488610f5e 0x16242c0858500a2 0x14613b857f099a 0x7842c0858505f9) (w 0x7cc54588450b5a 0x4e43cc84cd00a2 0xbc5e240518322 0xb06031841c8313))) (q (q (w 0x313a17ec52f0b41 0x160c284831b0436 0xb8c266814d0b0e 0x1afc1a6455781f6) (w 0xb8c0f581fb06f2 0x32a436d85dc83f7 0x7ec17f434d8436 0x155c2c08197832e)) (q (w 0x42c26682e30192 0x1e6407d80070e06 0x86c36c8bbe83f7 0x65a2abc31b0632) (w 0x7ec274853b0b12 0x1c381810b0192 0x1c740c88b8701f6 0x14426682e317de))))) (q (q (q (q (w 0x215a0cbc1390f32 0x331c0cb41fb8ea6 0x213a028c05105c6 0x65e3cb885511ce) (w 0x161c2b2c1510a11 0x1c22287010916 0x4343cc84cd03c2 0x18c20d458381f6)) (q (w 0x86c2ee46db87d2 0x27dc20a81fc8bbb 0x1bb406e81fd8a12 0xe0441644158786) (w 0xf8454a8823148e 0x1e8c61187ac8e3b 0x55c1b287648ea7 0x205242eca5902c2))) (q (q (w 0x1c7442e884906ca 0xf841bf84430ea6 0x1c6c14e85d30a02 0x16242b287990e82) (w 0x1ca437f85510afe 0x941dc801d0f32 0x1cc420a80170006 0x1c7c22287110e36)) (q (w 0x14fc3cc84e50e82 0x13ac27684630762 0x1c6414e4415899a 0x245c3808025003a) (w 0x14242eb80dd02a2 0x105424584910b0e 0x1334276867f0f32 0x666388819881bb)))) (q (q (q (w 0xf0c24584870581 0x21140cc87350e82 0x118c06e80050002 0x133427584ed0a7e) (w 0x1440c881390f32 0x235c0ae87e881bb 0x18dc1b686cf0b12 0x154446883310d52)) (q (w 0x235442184cd09d6 0x4e441488c30f52 0x37606e80510322 0x7a446b853d134d) (w 0x18dc1b68aff1416 0x1c420ccc3310762 0x107445d83c30e6a 0x121c284803d0086))) (q (q (w 0x1422160c0010916 0xfa403188bb0086 0xb043a089590e22 0x1a3c19240638002) (w 0xe240ae8335127e 0x1f5440b86a50d9e 0x1e4c412881511ea 0x215c0cc885e8583)) (q (w 0x20c20ccc3650f2e 0x2564160819906ca 0x18c2c487410e36 0x15443cc80c908c6) (w 0x1334276853f09d6 0xdfc1b282c08333 0xee40a8850907c2 0x1bfc1d881990006))))))) (q (q (q (q (q (q (w 0x118c03187290b12 0x13ac2a887990192 0xe26684ed0a7e 0x9a454180531649) (w 0x5461c4815d039e 0x1ebc42487ef10c2 0x15fc2c48003105e 0x4e40c8805101ba)) (q (w 0x1d92001c1910b0a 0x1c6c0fe40dd82c2 0x14220ccc0d90e22 0x1e642668917053e) (w 0x18c3a081990046 0x1e6426680230766 0x7f634b85c68333 0xa8214fc0f91475))) (q (q (w 0x205c0cc815d145e 0x1e4c41488150faa 0x63a160c0f11046 0xcc40cc815d1222) (w 0x20c43cb885b0fb2 0xb0607882c106ca 0xe7406584991345 0x62c2d18321039e)) (q (w 0x205c19a838902ba 0x208c3c988150faa 0xcc457a88448197 0x1e5c42d829f05de) (w 0x1aa41b282671062 0xb0427485510196 0x3c42bf8799099a 0x32e2c285810b12)))) (q (q (q (w 0x1ad40cc8a23119d 0x1742978961112e 0x1ab40ae818b031e 0x212445f87ef157a) (w 0x235441787af1192 0x16242c085850196 0x64409c827701e2 0x1a0a001c00300a2)) (q (w 0xc6413580cb8db2 0x1bb40a482eb0a12 0x20741dc8585088a 0x20a403185a10a5e) (w 0x15fc3cc88230f26 0x13b423185510a7e 0x171a0ccc4cd09d6 0x52453642678c0e))) (q (q (w 0x32e17580cb04d7 0x1b3c42b863710bd 0x1422160c6a906ca 0x7412583f30626) (w 0x1a0c37680250772 0x161426687470196 0x9400e824a86ff 0xb021e1cc330dda)) (q (w 0xf0c10d837f0d76 0x1d0439484450e72 0x16143cc84cd00c6 0x10561b2885a8583) (w 0x154429f81990582 0x133427584ed08c6 0xb0c0ef81b48333 0x9400e801f049e))))) (q (q (q (q (w 0x1afc0cd86ed18a2 0x86c3a3837f0196 0x1ce438183c3042a 0x1ca439584450e0e) (w 0x18c2c287510e82 0x118c2c4819911aa 0x133427584ed0a7e 0x22bc627401d8f32)) (q (w 0x6420f401f8046 0x10602088ba8333 0x10428441b58432 0x1c34371814f0432) (w 0xb06322820c8083 0x99a1bfc3b307e5 0x20b435282678b5e 0x110e412882711ea))) (q (q (w 0x24f213ec27704f9 0x9dc1c2449184ee 0x126613b8742870b 0x25ba29ec27712c1) (w 0x9dc4ba453f84ee 0xd7e13b835e8acb 0xa321acc27706b1 0x9dc4e9428d84ee)) (q (w 0x175e13b8a068b0f 0x28c2322c2771455 0x9dc4aa46bb84ee 0xca613b83288dff) (w 0x32380c2771365 0x9dc16a400d84ee 0x4613b801085ab 0x2b6a009c2770025)))) (q (q (q (w 0x9dc4c4470d84ee 0x1c6613b89ea8e23 0x275238dc2771609 0x9dc561471d84ee) (w 0x1cc613b8a5c8e57 0xb4239ac27717d9 0x9dc5e742d184ee 0x217613b8be28e87)) (q (w 0x2faa449c27718a5 0x9dc63d48d784ee 0x24f613b8980922f 0x9c213bc27718c1) (w 0x1c3c54982a50502 0x21140da86cb05d2 0x7c45781b597de 0x8c26680410e72))) (q (q (w 0x1cf41bf8740803f 0x7c00280cb0e8e 0x1e642668443082a 0x140c2c285810762) (w 0x117c0cc401f803a 0x1d44621881d0333 0x20a42d08a3b0a5e 0x15443cc88230f26)) (q (w 0x228a1bfc14f01b2 0x53c1bf84151476 0x15fc3cc850901b2 0x160404e8051003a) (w 0xc27481910b0a 0x43a1bfc4cd047e 0x1b6c14f87510332 0x42445141998f32)))))) (q (q (q (q (w 0x313c39c81b48e83 0x1e640cc87410082 0x133427485850b02 0x7420a837f0a06) (w 0x2740c880510006 0x90c14441b5847e 0x1cf41f9841f048e 0x11ac234845f0e4a)) (q (w 0x155c10a83790e8e 0x30cc13580cb0ea2 0x6d400280f901b6 0x14400e8799082a) (w 0x13a42c28581013a 0xdfc28184cd0006 0x9aa0dac23f0322 0x14bc40e81990daa))) (q (q (w 0x208c3c988290b42 0x13342748551036a 0x144001801d0afe 0x6442c28581013a) (w 0x1c9c15241b5847e 0x1e6437286f1048e 0x66c152874e848f 0x22ec18986830d7e)) (q (w 0x1c38186e5048e 0xa963cc86df0e16 0x85412182890e45 0x1a0c35f86d9062e) (w 0x7ea144c7990dd6 0x7ee12481e906ca 0x31c0ef42498626 0x93410a80ab036e)))) (q (q (q (w 0x92434182890336 0xecc2328467054a 0xec420a844508ba 0x1c38186ed09ce) (w 0x110c3cc802301b2 0x1bb437c870708b2 0x3640a78c430082 0xec4011801f0a12)) (q (w 0x743cc84cd036a 0x27402880030b12 0x8fc0c885850b02 0xecc12381fa800f) (w 0x16142c08415088a 0x1c2c45d83c30762 0x30cc3cc89f10dbe 0x7401180070436))) (q (q (w 0xc04e819100a2 0x239c416401f847e 0x20a422283b3103a 0xf0c00f88230f26) (w 0x274028857f0f32 0x27c40c885850b02 0x8fc00180070436 0xa7c20a8828803f)) (q (w 0x7c2748021021e 0x1c10d8c3313e2 0x644266801d0b0a 0xc04e879900a2) (w 0xf445d4007847e 0x1bf436585090086 0x1ad429e401f908a 0x4182ba)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,50778721796989554121949225),(3,9334520930639700205609),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(14,17281992421399176251784976024339677204),(15,29781351910990546753891787877465450443621221326852),(16,468396903785209861),(19,62871669684270893469147278),(32,604184561426574396359009575060),(40,6198574430962116370473),(43,9076770979996205637767),(49,9683608122196288601960393816705640708415636709383),(57,359351473208921209955036354238706356371460),(58,2150185510590211043912462387970073),(76,900812294652559497),(77,954862087519273109),(78,6198574430962116272153),(80,7674638263315883761806),(94,6789194545579406041221),(100,7181320242),(101,3615989728245931499539),(110,9297983256004196974724),(111,2150185508172285532132468093820948),(113,896324638145159302),(118,116010960257179),(150,1071984270166769830),(152,1031423831812808851),(156,756661917842055193),(168,41875185040057030866186240926119542814),(169,1744450650321683476025132579864580),(182,1013428127148531847),(186,963857191877664901),(188,7896021713497137275014),(196,98967322140813),(200,6198574434810541547561),(203,1085489568872464408),(204,79328117658972581886562873238830525952849691449401362),(213,68010194785490571153285189),(223,17614299407966004495187798652459606020),(225,67405731727066671241920652),(240,15089819494550180372486),(241,10847144907794660253702),(242,1085491220020011161),(243,218259904036963),(254,9261364533069216522436),(255,70124486732196270763475077),(257,7859137233649826865285),(263,604183654732200676539210301572),(270,463926292795170823),(272,144296838723706290810476723457673614475268),(273,10846928735012546469894),(274,1012661248817965631938094096404),(275,10847144912193109417990),(288,29140078370836),(297,833265998501306502),(307,9003096605238333579460),(308,76169447894176891979350046),(309,47832917008403),(310,106114147655720),(311,106114146697244),(312,3910970979345934680080),(315,76473819184913245789298838),(317,8449599696438547423365),(318,12483674284),(321,139100435169308),(326,76171219038349435975893196),(334,727940178934492589958258294790),(335,262471398990104467994314973190),(336,7969862735186191630484),(352,76473302878739515617616004),(354,32039854998555396720312336),(360,106115355779241),(362,106115355779217),(374,11953940565911115702276),(382,1013431976714641561),(387,837771247731761301),(394,9335137994714801275044),(400,855785096552431766),(404,609140250887782074883392061588),(416,139103053545500),(420,869295345208991903),(421,7932955736791659724950),(422,31435871767139993908584489),(428,12953436317),(431,16979968157),(440,5132046383926308176945158916636696),(448,72846230253987597116801177),(450,106115691282591),(456,9002839869819446468756),(463,1491011),(467,1482859),(468,108311694327940),(469,109411205955716),(470,116008275722372),(471,124804368744580),(480,25390246441303524251942918),(482,12027736550504854511622),(493,954875284611965060),(494,1026932878649892996),(495,574473094970082798742581878982),(501,247715573369307155),(506,1139516818797592600),(514,8191327264457945718919),(516,963883583378350214),(517,1035941177416278150),(518,1035945575462789254),(519,1035945575865442438),(521,55529028624425),(531,8892402629996791070865),(541,8560262142083443769477),(543,1139536056761630744),(544,17613609726801645568886776846857846788),(546,15053020595190753755202),(548,112709740839044),(550,4949472499566187942209211126169748),(551,113809252466820),(553,604186074354943536044875022504),(554,120406322233476),(555,423386199232012307),(556,224307217989731),(560,468429892288651341),(580,468430992672694351),(584,1013428677374435525),(588,8523251547150365327510),(599,959367336615452819),(625,981902380739747986),(635,990910679573102740),(639,9335115471769868869780),(649,999917878962077846),(650,999917878961954963),(652,1013428127551529110),(664,554661822953447988318941921428),(665,4888635183343634662821144357437576),(671,869295894964723869),(672,8523368657784919367830),(675,138555311235258),(678,7933050317332106633369),(684,106115020161064),(690,76171219038349435975631020),(705,144295509982560145972425375716587975385094),(707,869295895434625181),(714,7969961827575153287318),(726,55528894308372),(728,15436906723),(731,2028451434957481487536541967368196),(734,9335137994715271078064),(735,609133602681357536394053042308),(741,1062977070777794724),(744,131401304367238),(747,132504104657077),(748,4058752127205888016406),(749,468430992672219143),(750,4058752127206894788649),(751,8892393620047616409767),(756,139103254880284),(758,65289853472986468395065491),(763,7859209275848755560580),(781,876596),(784,3837283095438648746001),(785,58830852235332),(786,72846304040972138493558980),(787,970576426634427123838486642694),(788,144294180653117646485695560117057491214342),(789,4706083583113257583045430704406660),(790,454910296507981849),(791,119989023840511190087385094),(792,391835709247488007),(794,200118431744044),(802,869295894964830367),(803,76473782561672415852331212),(804,1135039063399170220),(805,1135037413527748780),(808,8523301086745796616327),(813,131957436039342),(814,131407076245678),(837,70126147096801536703266948),(861,16980123822),(867,138555311210682),(877,3837314620635906121735),(879,1751936540138848260),(880,30239120154649),(881,1769950938648330244),(882,1787965337157812228),(883,414377898519330836),(884,184661330094096391),(885,1823994134176776196),(886,1842008532686258180),(887,9335083949871347564708),(889,3252489),(890,106115020029976),(891,144296839210555928168030771995941166981159),(893,3350799),(895,16980025518),(896,869299194036658321),(898,9298064320797154025604),(900,3350817),(902,8412697195593711812805),(903,3252517),(904,869295895300268177),(905,3350821),(907,3252519),(908,132504104681649),(909,1139543209829400759),(910,1085473625417900189),(911,14352044320389790793794),(912,1783483730447679532),(913,1819512527466643500),(916,14499618272979467206722),(917,8043748802220925706372),(918,564568667112745176352225402949),(919,7969961819877565210772),(920,1139516820946346129),(921,3252549),(922,9335178535359059845294),(923,1835060),(925,3252551),(929,9335137998565105016989),(930,14610298737421724516418),(932,9335137989218249908424),(933,80273342496875),(936,32039965719552235623956508),(937,8191345278307034923032),(938,756685010740740136),(939,1026940575633997924),(940,900800198816596040),(941,954843394345042004),(942,105562915258500),(943,4021795574921199894565),(946,138548264091780),(947,1139520669840113692),(948,131951194325124),(949,963850593599782998),(950,819735405523927094),(951,900803498021822473),(957,657604719426961424),(958,463926291520200745),(964,8302003224201131188381),(972,548888),(973,981897982155882520),(981,76473265985273360309198868),(989,70126220906302428560302276),(990,3984965149811403989012),(998,76473450452714097404715028),(1005,711649014467035166),(1013,5922721126927988574507789111590916),(1016,8301940157860812103828),(1017,9261364524271848161428),(1018,9076883578782177681577),(1023,1035908187637710950),(1031,3837283095438514528281),(1037,810728206269186100),(1045,1085491220020134033),(1049,1013430876934611141),(1050,123155101302916),(1058,3837314625581896466439),(1062,864791744037970052),(1070,1013429776953188487),(1073,1139544861982818515),(1074,468429891147571241),(1076,8892371098750474723463),(1078,9335065928324669931654),(1080,125357748199465),(1082,262463237560086321246666539012),(1083,262463237560086321248075939846),(1084,8302039255746661056671),(1085,8892362091552025682056),(1086,604183654732200676539210301577),(1088,8892362091551219982469),(1090,8560329705973257527462),(1097,1013429776952729733),(1105,16980025372),(1111,2150158273491421285300415744196626),(1117,722988418703555085364703068164),(1122,9297974247152385703966),(1125,17613609726801645310645872814238875652),(1129,15089828501747556081668),(1131,67103500272163014149587092),(1133,463922444504809545),(1134,51682885672982),(1135,9335137992515777699993),(1136,46732935602201),(1137,3136194219649335025689),(1138,1071984270166614182),(1139,1085491220154228889),(1140,8560329705973257527465),(1141,51682885394454),(1142,34088551882774),(1143,47832447229983),(1144,7969952822025367494789),(1145,981885336094474395),(1146,130304208306228),(1147,1139546511787262172),(1148,101715093651496),(1149,495453140528439366),(1150,8302025742199402438809),(1151,51682885673030),(1152,3837377677628094578708),(1153,1049444273005068328),(1154,76473561187228334476247236),(1155,73753182891143743537709225),(1156,101715093667880),(1157,101708449775640),(1158,101716972601368),(1159,73752777004220180550230217),(1160,119309897769032),(1161,1139529467276435661),(1162,125359358812263),(1163,71939646596761015184359593),(1164,833251703238492188),(1165,8117540287063462060180),(1166,7969898756286629200020),(1167,30240126828564),(1168,74357498236005667501957255),(1169,990910129817165977),(1170,7010591510957722353799),(1171,468429891147554852),(1172,9335025395928627650708),(1173,8892402627246200119465),(1174,7010591510958125162646),(1175,8302007728899599098006),(1176,65289927187904617560219783),(1177,1139534415481462938),(1178,46733808017428),(1179,8560320698775009566884),(1180,131407076188334),(1181,8892402627796627202245),(1182,1040433780048076967),(1183,139104060407987),(1184,9335137996364538290345),(1185,968358042658701342),(1186,7932928714643804045462),(1187,72845197092194933510815880),(1188,7969952819276588228756),(1189,9335097462319832473764),(1190,74357940935341590908985522),(1191,5570469908),(1192,1182079707477549035912689670677829907248103428),(1193,2150190453584585897409895756611588),(1195,3691421732),(1196,2150183033198643116711202311913476),(1197,76473561146694288360972484),(1198,34088551882790),(1199,8892262985418564313228),(1201,75566866777478066511241399),(1202,5132046386041928847735396098187420),(1204,76473634987712128990462130),(1205,414377900465627165),(1206,1026930679088848965),(1208,454914145604223049),(1209,810733700538114069),(1211,3726571104149598183449),(1212,1085495065357181009),(1213,74357940935341591244529842),(1214,8412616116498780954676),(1215,8412616117598292582454),(1217,382836208453320729),(1218,4058752127206357917734),(1219,3837251568591855493145),(1221,75566055071195379098968221),(1222,8560320698775009263749),(1223,3800308532600386084889),(1224,30240126844950),(1225,7969952822025031950489),(1227,864790639961907221),(1228,3726571094801937383449),(1229,963883583378350231),(1230,1040437078246473768),(1231,972878684850667541),(1232,8191327264458348617881),(1233,113260906021007),(1234,123709823844559),(1236,9003024536098215329940),(1237,486445941139071012),(1238,76473413554725100480798868),(1239,463918595274170390),(1240,4058752127208035762198),(1242,6715317451105014849557),(1243,4665518777507808689520197888180360),(1244,105565935476894),(1245,74357239914028594649227462),(1246,9076811514592278274246),(1247,9076770979995400183955),(1248,972895730301067411),(1249,12953493678),(1250,8412616123095850827796),(1251,9076694401758298259591),(1252,131957435981998),(1253,468430991665971238),(1254,68915855736179262816305160),(1255,8781695141208258961583),(1256,73752444818694071368491141),(1259,1013430876934611145),(1260,1139534415280054473),(1261,68915412937760300121620500),(1262,1013428677844271263),(1263,1085491219751690447),(1264,1013431976647655581),(1265,1013430327178879133),(1266,138552827691103),(1267,972878684850667653),(1268,869299194036609191),(1270,71937838568131166416920721),(1271,8523251547150365376687),(1272,3837386685925653004295),(1273,9076811516241478590614),(1274,126457260343401),(1275,463918595878494230),(1276,463918595274170393),(1277,1022418282630906004),(1278,1076466426565820591),(1279,1067476821510652109),(1280,8892402626148500578480),(1281,8302021240249378193558),(1282,3837283095438514528273),(1284,131956697014313),(1285,9335115476717939490980),(1286,8449437547608159715461),(1287,9076874545743393079471),(1288,999917878961578119),(1289,74356059178275094828253334),(1290,495453140528439334),(1291,8523251547150365401238),(1292,9076897086833086128306),(1293,8191210148874717225110),(1294,8191183131675536384150),(1295,869295895434616982),(1296,262473514684107295087332081684),(1297,3837386685926861209608),(1298,4564086918821627727067571132104852),(1299,65289853477490068022427795),(1300,72846082639502610793832584),(1302,1139534415213011092),(1305,138550546129052),(1306,9076870068535266418886),(1307,73752444949314401467441285),(1308,9113664467042368168069),(1310,131954817966121),(1311,1135007172259405847),(1312,1135032463845400645),(1313,125355601207437),(1314,17282012711237326575327518455906025508),(1315,8486403092793753395252),(1316,119989355976491107170304004),(1317,9334876759545986842757),(1318,1026930678417924150),(1319,8892344075504718643407),(1320,959382732328190084),(1321,66498890031610683836121220),(1322,1026930678283706420),(1323,138553767559273),(1325,869295895434625199),(1327,9003002017000365129797),(1328,860283745827127432),(1329,262468981064678267941168398340),(1330,32644834507259970219966486),(1331,3726656680789190877209),(1332,391843405828792327),(1333,126459138875433),(1335,34088551653395),(1336,968380035039142047),(1337,391851654649405465),(1338,887303695062114436),(1339,65289669037080275546341511),(1340,73752592536779443454517405),(1341,1139528917520589001),(1342,119860593524928),(1343,3726625152843020312601),(1344,121501739794452),(1346,279253416822431769),(1347,8523395679932775022793),(1350,139104261415079),(1351,3837386676580274069545),(1352,1135025315879510148),(1355,59380540940324),(1357,12953493532),(1359,486445941273698372),(1360,468429892825489444),(1362,16443154516),(1363,9003002018100078477460),(1364,3837283095438648746009),(1365,108312969494662),(1366,74357461157846294518423702),(1367,8412417914134711181333),(1368,1040449725718405270),(1369,7932969250889076744342),(1370,106115087376438),(1371,9298118379386046660742),(1374,1135008823070081048),(1375,30239925461014),(1378,74357830281905344559374511),(1379,981902380337037398),(1380,7969961829224622252167),(1381,131956026753228),(1382,50583642480708),(1383,468430992873914404),(1384,3837386668332527419400),(1385,247715573772001288),(1386,72846304000439192561197192),(1387,31435871794169839217975337),(1388,589329584920792349826102902918),(1390,959376134184804486),(1391,968391031363379333),(1392,70125667467949770584162437),(1393,4990047236500344320192460119933062),(1394,73752444949314404689027219),(1395,65289669010057028514799751),(1396,67103352950434537419497510),(1397,8191327264457543311495),(1398,69823657410009291241545881),(1399,8892267488468435869836),(1400,9076798002144061571143),(1401,1067478469435760772),(1403,1013428677844263113),(1404,1013428677307343007),(1405,1035950524204638342),(1406,7969898764534845481093),(1407,1139548160853319900),(1408,2408769074122888558802038028300305586097094788),(1411,1013431976244936861),(1412,3837377677628094857224),(1413,67103500420779599473442824),(1414,8892375604549595537584),(1415,1067410293070250052),(1416,74357129233564152391721113),(1417,131404995559591),(1418,7785431306752970793092),(1419,1035950523265114246),(1420,609136020532996765652469596294),(1421,423386199433338911),(1423,972878684850651271),(1424,604184865318294815096062640276),(1425,247610980104290664207699984388),(1427,549707644132965457223742521478),(1428,73753367372096930460377261),(1429,9003074085041173471396),(1430,9076770979996407218326),(1431,1085498367919128657),(1432,463922444504735766),(1433,609136019573626447386241253544),(1435,1031445275377049801),(1436,8449622216635707965641),(1437,9003024538847128756372),(1438,1035925232349929606),(1439,8892393620598513279152),(1440,8302025743849005637833),(1441,1085491220154351817),(1442,1085491220154343625),(1443,391858252256043033),(1444,75566940623003906559590578),(1445,9003002018649834406021),(1446,238707824627228694),(1447,5704802357),(1448,8117540287063193264261),(1449,1085491220154384529),(1450,74357719601440902302261449),(1452,8449599696438547783828),(1453,68010268680582949835628694),(1454,46732801359901),(1455,8523368657784919343254),(1456,1031441426146336915),(1457,8449581680390569533588),(1458,9335065929974743187604),(1459,8781695141207319584934),(1460,1013431976446255249),(1461,123709958094929),(1462,279253417023758361),(1463,9002984002601856114836),(1464,30240126787609),(1465,8302007727800557535380),(1466,9076798002144061571207),(1467,76473561187228334476247204),(1468,60480052568102),(1469,328780366661992465),(1470,70124818773587398310961287),(1471,72846340893922941463986312),(1472,9224480056518695862323),(1473,138554573168844),(1474,86871888846994),(1475,3691421716),(1476,4381525419301844682499234724905092),(1478,8449599694788474871961),(1480,123709823844433),(1481,9003002018649833898131),(1482,58337459990954735821947016),(1484,8449581680389965119635),(1485,9003056070092773687460),(1486,8302025743848535875743),(1488,8892362086054467592393),(1489,8892393620597305114799),(1490,1049465172316979241),(1491,752158315597078536),(1492,72846340934460285912645768),(1493,9076798003793396162710),(1494,9003074085041039106244),(1495,8892371076208741654664),(1496,7969898764532966408327),(1497,7969898764534979698823),(1498,7932955736241568268438),(1500,9335065929974743187652),(1501,8523224525002509721750),(1504,7969898764534040174742),(1505,8301940157860812103830),(1507,1031424932129874068),(1508,65289853509024612403519621),(1509,423386197419933718),(1510,981901280825409620),(1512,824251650810216583),(1513,8523251547150365376678),(1514,591805464962424588981524570308),(1515,130618134431408136),(1516,262470492037476332793527459884),(1517,887308094182588581),(1518,1040457421293019305),(1519,252559716987521837668862312452),(1520,959366236768223379),(1522,131956831232073),(1523,423386197889835030),(1524,423386197889835033),(1527,391858251249369095),(1528,74356907868128918665355417),(1529,3837377684775725768740),(1530,9334876759545986883717),(1531,65289927187904617560326279),(1532,1067469673342738564),(1533,40878466961410820634091620507504132230),(1534,1013430876867518665),(1535,8449599694789079015572),(1536,1085491219550249117),(1537,53882177339442),(1538,1085491220020109513),(1539,7969862727489610219653),(1540,8892393620598848618670),(1542,954875284611965093),(1543,9335137996365679403184),(1544,1085491220154351761),(1545,1085491220020134093),(1546,1139543211977146573),(1548,454892702778163205),(1549,3837386660635610390535),(1551,1013430876934578321),(1552,995412079304810661),(1553,72846082666534654992613528),(1554,810742502202318997),(1555,4058752127208774099017),(1556,4058752127208975425609),(1557,391843405828882440),(1558,8892344075504718618825),(1559,423386199231766547),(1560,954862087519248519),(1561,47832447107091),(1562,7969961814929628668051),(1563,423386197419933721),(1564,8301994201055266766984),(1565,131956697792617),(1566,15033966773),(1567,9039945028248259469462),(1568,68010268698601198112145553),(1570,1085491220154261661),(1571,7121267464103569645718),(1572,1139534415213011140),(1573,8523409192380991725769),(1574,47832447107103),(1576,262472003526792244406432153644),(1578,76473782561672415315329197),(1579,1022438075987951764),(1580,1135008822264774680),(1581,9076870067985376010409),(1582,8412679160296561352741),(1585,123159933731020),(1586,9335137999664684048585),(1587,262470492037476332790507159556),(1589,76473450466229846036521136),(1590,8560320685028630790168),(1591,454892702778335252),(1592,8560118009301034123397),(1593,711654505246302225),(1594,7822122094977765023765),(1595,954848886466691097),(1596,1013430876867526809),(1598,549710667369995835210221011076),(1599,7969898769482647806085),(1600,47834259382345),(1602,8560329705974398263431),(1604,8449433044008532385925),(1605,17614096571487847391846150224063021060),(1606,990909029500002437),(1607,66498890031625530464845957),(1608,8117526774614708363397),(1609,391847256133115929),(1610,3726656680787848798228),(1611,3210048751038498021398),(1612,9335065929974877429893),(1613,7010586999661312336025),(1614,1071983720276615337),(1615,963883583378350217),(1616,83015275585556),(1617,3837377660034230853640),(1618,2150187984958800258232302042628102),(1619,972878684850643080),(1620,463904850171043881),(1622,382835107062530056),(1623,139625333820366856),(1624,499951789131743254),(1625,3800452665381587591193),(1626,3837386668332997222408),(1627,8301994201055266668677),(1629,2150190453584401461496005454520324),(1630,3837251556495415607321),(1634,46733808017433),(1635,55528894382121),(1636,1035941177416278159),(1637,454910297112125460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1970206,get4 s1970206 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1970206 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32a063c23f0005 0x11143a286ed03ce 0x23542c0858500c6 0x2743cc8051099a) (w 0x31c003823f0322 0x5543b240238046 0x31fc58f818f00c7 0x22fc44b833b0a5e)) (q (w 0x279441787af10c2 0x64428080230766 0x1c11f809d00a2 0x66400f402381e2) (w 0x1cec07c8109053e 0x11143a287510e26 0x14ec04e879900a2 0x8fc0c884cd09d2))) (q (q (w 0x155454d882e803f 0x8fc0288861003e 0x133401184e9000e 0x235411f81910b0a) (w 0x27dc44b401f800e 0x6540c5852f0266 0x1b7c38588bb00ba 0xcec619802113e2)) (q (w 0x1ebc43088bf0436 0x3c400f8003105e 0x2743cc8051099a 0x206a003c007047e) (w 0x5ac190401f801a 0x1c00e80028043 0x8fc0288191013a 0x1e47388468007)))) (q (q (q (w 0x93a00ec19710bd 0x291414384ad00e6 0x1bdc05581ef152e 0x1b5c35f8a15042e) (w 0x1d342d581db0d06 0x329437986fb0e12 0x16043a284450e3e 0x364284848b0b12)) (q (w 0x1427580f901b6 0x64404e8799099a 0xef41db83bf047e 0x57446240238006) (w 0xd943d7884913ca 0x14bc0ae82a080e7 0x1e4c40a897d0faa 0xcc4020407380e6))) (q (q (w 0x20c43ec88590d52 0x1cc40b879710c2 0x1d14372821d0e6e 0x8c2c485810b0a) (w 0x64428083bf077a 0x8fc04e879900a2 0x13ac07880030b66 0x8e26684e9099a)) (q (w 0x86c24585811949 0x140a48c330a12 0x3142002c799099a 0xba418e81ef06f6) (w 0x53c5f78219108a 0x16143a286e50083 0xefc1de80050b02 0x1334011897109d2))))) (q (q (q (q (w 0x8fc04e87990322 0x14bc63f40058006 0x57439640238eca 0x1ebc42488bf0fde) (w 0xbf44be407386ca 0x1ce03988230f26 0x2bf40c781110eb9 0x2444198815d1766)) (q (w 0x1e5c418896d0fb2 0x16cc1db8073102e 0x21240a887ee80e7 0x1aea055c3650f5e) (w 0xcd40ae80c7943e 0x1e4c41788150faa 0x3c422640ab8156 0xbbc198815d09da))) (q (q (w 0x218441887d90d52 0x1cc05588170f2e 0x14404e84cd0b12 0x16cc11f81910afe) (w 0x1ce00285510006 0x8a055c29f09d9 0x1cb4520815502b6 0x106020829e8047)) (q (w 0x1f442aa802309da 0x1ebc45f89e506c6 0x16cc3cc84cd0a02 0x16140018073000a) (w 0xd9411f809d0322 0x1d441218aa08047 0x276c0cc829f1866 0x20744be86db083e)))) (q (q (q (w 0x16842d1852f0952 0x14401188230f26 0x16cc2bf809d0f32 0x1cc002853b0aa2) (w 0x8fc0c885850006 0x142a881aa8047 0x8fc04e87970006 0x1d42065c02310aa)) (q (w 0x14ec04e87990082 0x8fc0c88585000a 0x1cc26680cb09da 0x155445140038006) (w 0x8c40b88610006 0xe11f8051000a 0x1600680130ed9 0x34011c0130ec9))) (q (q (w 0x10625d84b110ba 0x3400980110ffd 0x14430d800280e7 0x4e43c84003847e) (w 0xb6c1a440518006 0x32e2eb88d8813b 0xd6206cc10709d5 0xb8c5f740db858e)) (q (w 0x1912084c1e101f3 0x2364087c2db06c2 0x23c30c8ba882a3 0x213c48883b10323) (w 0x65e42a897109d2 0x81430a86ad1641 0x4c008801e8333 0x80431d85c8803f)))))) (q (q (q (q (q (w 0x18ec2e5419b8c2a 0x9920d5c6150402 0x25ca0dac3db010a 0xd6c16841b786d6) (w 0x34009875483b7 0x1aec1688a5a83bf 0x41c3ca41e186b6 0x133408441e7902a)) (q (w 0xcc419780508213 0x85e3058b9a83f7 0x8e00680110045 0x28a210ec52f1239) (w 0x172a121c52f011e 0x1efa123c6150c6e 0x14bc0c842498fe2 0x1e3408587928323))) (q (q (w 0x21c3aa428792e6 0x14bc2cf818d10ba 0x1ab41028216831b 0xa2605880cc842f) (w 0x9f2152c1611249 0x98417ec2c905a6 0x51451043138c32 0x4fc5a640df81be)) (q (w 0xece0e9817e86ff 0x2f0442743bd827e 0xe3413e43c39222 0x76c1a4438d871e) (w 0x7ec19c883083b7 0x2054199881683f7 0x254442c41fb83f6 0x13344818611077e)))) (q (q (q (w 0x51446e4349909e 0x4c008801487e7 0x26d43ca4015801a 0x6640cb8856882b) (w 0x235a0cbc4e90762 0x25b45854199833a 0x21403d875d0262 0xf0c208818b00ba)) (q (w 0x130c30c86728887 0x37606e8848889b 0x13341f188af0155 0x942db40ab8aa6) (w 0x11a60fb82fe88cf 0x1d7442c82f71775 0x77e00881de88d7 0x5ec62c8bc3112d))) (q (q (w 0x12b600880048917 0x270a29dc38304f9 0xefc633453d8452 0x155e1778bba877f) (w 0x16de5dd869f11d1 0x156230dc2a303c5 0xc3fd87f70006 0x1afe31985ba8ab3)) (q (w 0x1bd2365c23117a5 0x1e5a36bca9b0202 0x37a36bc6d7132e 0x113236cc311073e) (w 0x1b6e16d861917aa 0x1b7e55a83650195 0x1b5c00186f50db2 0x1bc60b3875c8db3))))) (q (q (q (q (w 0x8a41c7832102d6 0x37a379ca4b0dfe 0xb2442f40df8006 0xc84070812b017a) (w 0x4ae37f8229071e 0x4aa010c22f0041 0x37c41886f306de 0x212c3cb88610fb2)) (q (w 0x156427286d70db2 0x6dc3c9412b8b12 0x37c0ed8814836f 0x1e4c41787d5036e) (w 0x15640958819102e 0x265c06f412b8b12 0xe7c001890d0672 0x6dc06f46d78622))) (q (q (w 0x1b5c40b8793105e 0x4ac0fd8311073e 0xfcc37a40df8ab2 0x6de1df87a48257) (w 0x4ae06f812b0dbd 0xb2419080bd0de1 0xe3401086ff0452 0xefe379885f06da)) (q (w 0x1f6436bc13f11b9 0x7ec4188861077e 0x1564095879707e6 0x1b5c3ea412b81be) (w 0xfcc40a882f03b6 0x37c09588170f26 0x5444f240df8ab2 0x23e42ac850106ca)))) (q (q (q (w 0x62a095c00301be 0x6620a8c07b02b6 0x13340cb419982aa 0xa7c1f489cc832f) (w 0x4c40c5805d032e 0x213c0bd879902aa 0x1614451885f0fe2 0x21842c487d910aa)) (q (w 0x4cc4fb885883f7 0xa7e042818b175e 0x1d7409881fb1389 0x213c37f885f053e) (w 0x1f6426687f102a2 0x4c643088550b12 0xec44b68205048d 0x8ac164825c82a3))) (q (q (w 0x1ec42f86ff061a 0x4c4088811d0eba 0x23e42ac812b10c2 0x1912095c0df0006) (w 0x4c61b4835b05a2 0x4ac40b87d5105e 0xc47c85590b12 0xe1c29d412b81be)) (q (w 0x191451f88dc83f7 0xd841ab82d10196 0xc47c812b06ca 0x542065c55901be) (w 0x2c3a0a8c3b10322 0x95c42c866d0b56 0xc840c585570572 0x8a4187884d10ae))))))) (q (q (q (q (q (q (w 0x1aa41778bf5178e 0x110c2c688788457 0x95c0cb8c0f0aa2 0x1ec3ae82f3061e) (w 0x5340c587d9010a 0x8ac41888dd0266 0x1bfc42f815105fa 0x23e443086a906ba)) (q (w 0x4ac06588550006 0x1bfa0a8c55901be 0x213c1f38859175e 0x217c47f83e10486) (w 0x4743ae886100f6 0x32c42a81510222 0xc06f88f90ab2 0x185410840cb8256))) (q (q (w 0x20520a8c25d04c6 0x4c438d87d51636 0xc47c882f105a 0x37c09580cb102e) (w 0xa9c0f140cb8ab2 0x4ae2978bb281bf 0xee427680190835 0x65e2b881988033)) (q (w 0x1bb20f1c3b91915 0x1d62115c0f7020a 0xf420d42578332 0x326a14fc3e90a12) (w 0x122c45f42a7871a 0x110e22c8c02877f 0x1ad45ee89c918b5 0x16342c9801e8a77)))) (q (q (q (w 0x1f6438d87ec8aaf 0x10fc46445598fde 0x21640ed88ce887f 0x1a6c39a88608daf) (w 0x30fc5dd8c471936 0xcdc50e86d70462 0x1c6c45e469b82ba 0x105a36cc855117e)) (q (w 0x1a6c2d183e70952 0x15fc19b85590db2 0x1d4a34dc5510b12 0x13b436fc4e5020e) (w 0x15fc06584cd0a02 0x4b2379c5510de3 0x4c442446f58cc2 0x1bde3eb89091062))) (q (q (w 0x162400186f30d36 0x217c30788e88d37 0x8c45dd8c470d3e 0x1b5e1f083e70dae) (w 0x1a6e266869b09d1 0x5740c5808504ad 0xcdc3f882490fba 0x926078810b17a2)) (q (w 0x13b212bc1db0785 0x15fc06584cd0492 0x92634d85510b12 0x13b4379c0f10315) (w 0x222c3f1808f02ba 0x1a6c2c484cd0492 0x27444a4249866e 0x92427446f98786))))) (q (q (q (q (w 0x76c3cb4249899a 0x92437846fb8f5e 0x92626684e90aa2 0x20dc41e857f000d) (w 0x1c0f384ec800f 0xbec266869b0492 0x12d42d140078196 0x174484818a83cf)) (q (w 0xa7c2c1845f083e 0x235c0cf818d1002 0x42c2a887b30332 0x57427684e901e2) (w 0x1443fc88070fa6 0xc26680070272 0x16042c4857f0196 0x217c1ac87ce800f))) (q (q (w 0xe345934139943a 0x107402e818b1862 0x168c25484b5098e 0xcdc0ae8a1d0356) (w 0x23640ed885e831b 0x5ec36b843f031a 0x6362bf815d066e 0x13941db8751035e)) (q (w 0x15441d880cb05f6 0xe842c2858108c6 0x95c1df4199800e 0x66619b815d0332) (w 0x6642c483370ab1 0x6741c681ca8333 0x15c452087650356 0x5745e183b10b46)))) (q (q (q (w 0x1da20cecbd1066e 0x2f440ce88d9032e 0x91c12882a6832f 0x1f443e387cf0356) (w 0x65e04283b1032e 0xdc40c6871d10c1 0x63c09c81970b36 0x1394078810b0de6)) (q (w 0x5ec1d880cb05f6 0x5741db857f0b12 0x13342758007066e 0x5745e186f90332) (w 0xcdc2c48559066e 0xc37b83370db2 0x89451041398b12 0x139c065800300ea))) (q (q (w 0x16142c08463088a 0x1bec3c740758742 0x1c2c48075031b 0x16240c641978272) (w 0x1334065819701b2 0x1d406c418d8272 0x133409c818d0f2a 0x1aea003c0070196)) (q (w 0x57448487fb143a 0x1443e988130ff2 0xc2bf8589000e 0x21641b588ce800f) (w 0x217a03ac2310f92 0x21843dc88590e86 0x4cc00388dc8273 0x236438e87d0831b)))))) (q (q (q (q (q (w 0x11ac0ccc0c7032f 0x122c063884e833b 0x62c042819d11b6 0x42c5e887f1031a) (w 0x1c06584cd01e2 0x1fd439a418b866e 0x26e413b86b5187e 0xcdc430885f10b2)) (q (w 0x1d41908199031b 0xa942354075866e 0x16da0c6c337031a 0x2364467819d8c1e) (w 0x1b9400b818d018e 0x1d42aa85530e8a 0xf8c1f38559028e 0x5ec3cc85510dae))) (q (q (w 0x11409983e1066e 0x122c06383c280eb 0x1d60998075066e 0x1b64266818b09d9) (w 0x183c096418b866e 0x23fc1f083e71082 0x20dc35d82b10572 0x211c16d81e5073a)) (q (w 0x1c001890b1062 0x636424817b0aa2 0x62e0c5883d0316 0xa1c3d7836b0f2d) (w 0x92617d8107044b 0x62c06584cd09da 0x9461b587ce8317 0x23720cbc1970e36)))) (q (q (q (w 0x1a940fe407580ea 0x7f657f86150c6e 0x95e430885f138a 0x1c26680750a09) (w 0x303c1578c6480eb 0x16342c98a7d06be 0x4fc30c87d91846 0x1e5c42f87b9109e)) (q (w 0x1de213bc50110c2 0x174046818503b2 0x217c42783490a66 0xec428084e50f2e) (w 0x133428283e10742 0x18dc1f681b6853f 0x1e3c59f87a7028e 0x1bec16d819d0c32))) (q (q (w 0xe843d787ad0f3a 0xccc02283e10266 0x236404e87ee836f 0x6dc09f80c7013b) (w 0x114099829f0666 0x1eba063c4cd0a0a 0x4cc0cc429f87ea 0x1e920ccc33311ba)) (q (w 0xa963d787ad03fa 0xa9446e81bf0a09 0xedc12b81990aa6 0x154426684110772) (w 0x66623184e70762 0x6fe638821104bd 0x9dc063c553018d 0x139c2a8800309ca))))) (q (q (q (q (w 0x6dc282425788c6 0x118c266829f0aa6 0x1d40cc88dd04ae 0x1ec20dbc0070316) (w 0x2741b581db018e 0x237412b81b7027e 0x1c00180750332 0x1d60c5846309ce)) (q (w 0x31e4278767112d 0x21540ccc3330e35 0x1d603a88bd117e 0x6320dbc1fd108d) (w 0xdac424418d80ea 0x63441e42579062 0x1fc002418d80ea 0x303c299858d0b26))) (q (q (w 0x25fc16d86191846 0x13940db8831108e 0x62c1d885510a02 0x237409f87d71092) (w 0x6343ca850507c2 0x20f400384cd00ea 0x67442c400580ea 0x7f442f400790be)) (q (w 0x10fc0cb88610682 0x42c3f880c7076e 0x13a427583b101e2 0x1334065800501b2) (w 0x1d619b86d9066e 0x1403a824909d5 0x1eda03ac4cd0196 0x1403a825712d6)))) (q (q (q (w 0x2042002c0cb099a 0x1fec48488130e36 0xc00280510ff2 0x78c3768442800b) (w 0x14c203ac3b9076e 0x4c2063c855067e 0x213c44b80d9867e 0x894063821d0fba)) (q (w 0x1112063c0f109ca 0x6420b86ed08be 0x16d4591401983c6 0x13b41818463004a) (w 0x20440f288068317 0x1b7c063818d9002 0x14042a880190316 0xe7c07c82fb0006))) (q (q (w 0x16042bf88ef0622 0x133436886830b0a 0x140c0998c9304d6 0x1417186d50632) (w 0x9b400e40198196 0x78c08580c70f66 0x4cc00c84e909d6 0x1b5413583191926)) (q (w 0x14042bf85810b0a 0x3e417182fb0006 0x23bc188839f099a 0x1b7200cc0050196) (w 0x1c8200ec95d01be 0x7dc00e837b06f2 0x215c2dc85c10cee 0x4e442f86330c6e)))))))) (q (q (q (q (q (q (q (w 0x11a439040df90c2 0x7422c837b06f2 0x117c3a886bd0d06 0xcfc379805d083e) (w 0x1b94371871501be 0xc086810909ce 0xf9c640813305c6 0x133407c88ff0156)) (q (w 0xe7c00c88dd0292 0x7600280cb0622 0x1eca06fc2fb0449 0x9bc3fd410986d6) (w 0x1d427680df003a 0xc64083e70156 0xe7c26680f905c6 0x52447f83f30622))) (q (q (w 0x14065801911ba 0x1d617d80c6803b 0x2ae17185010602 0x74055818d00a1) (w 0xfcc47780030aa2 0x32c00c88dd0266 0x237c400401d800a 0x1444098811100e)) (q (w 0x42c31480750f66 0x4cc00e84e909d6 0x641f988ff11ba 0xb8c07c839f11de) (w 0x140406580050622 0xe9c002c003099a 0x161a00cc0051052 0xb8c064401d81b6)))) (q (q (q (w 0x235438d88d080a3 0x64028884310b6 0x216a03ac005099a 0x14442180750666) (w 0xc002880d0032 0xf2c21a4003899a 0x284c19440058976 0x98a00cc2ef0722)) (q (w 0x8044a54051993e 0x2ae32a85e680eb 0x19c2063c59303cd 0x19242e540c98cae) (w 0x18dc30a85c88197 0x21403d876481b7 0x4365fc85c881bf 0x4e632389ff0d9d))) (q (q (w 0x17342e4803517f1 0x5261478644806b 0x4a0c5c0090421 0x205a0c6c55f0ade) (w 0x34a0cbc7b506d6 0xf6a0dbc25b04b2 0xf242e5421d840e 0x15b400f42258c72)) (q (w 0xbf402842498aba 0x67417a88e5093a 0x602028c2311776 0x95e0a1819d80c2) (w 0x142a031c15b00c5 0x17320adc58507da 0xeaa12cc6850d22 0x5ac3b2425b938e))))) (q (q (q (q (w 0x12440c8426b82ce 0xcaa0c8c4c30486 0x12f433a426d871e 0x76199801c84df) (w 0x1f4213bc19f0375 0xfb4633429f86b2 0x9427642a587e2 0xa9e20485ee804b)) (q (w 0x1a7c17a80ab04f9 0xabe35a838d0656 0xca649a84670609 0x110219bc2e316b9) (w 0xd34282434983e2 0xdc61c281ca869b 0xe241ce835b05a9 0x78e1d081e2874f))) (q (q (w 0x21da1dfc58911b9 0x194c09643c38482 0xfb6147820c8797 0x2f6a1dfc14d077d) (w 0xfd62e385c906d2 0x16bc35286370c0e 0x7ec4fe89ce887f 0x4b2220c3690d76)) (q (w 0xb042e644438552 0x1732160c6a50b8e 0xfd222cc3d10416 0x1eb435285af0c6e) (w 0x17c43c886010f4a 0x117e32a86ba87eb 0x1eb416d87a3089a 0xbec3d3879d07ea)))) (q (q (q (w 0x10fc43843f58006 0x180445a44679002 0x130c31b8469900e 0x11ae2f886730cda) (w 0x11aa245c6a516ed 0x1aec235c7190caa 0xbec001846706b6 0x139e50488108923)) (q (w 0xcd4281cb87108d 0x14c61b587cf0216 0x42c29884410a05 0x1244273836b0f9e) (w 0x12461fa80030be2 0x31c433686370421 0x1aec49e865504be 0xbec16d836906b6))) (q (q (w 0xb441314503867e 0xefc22088368a63 0x23c61d81310fba 0xda41ad893d0a62) (w 0x17c4248833f0a06 0x22da220c3f50006 0x18dc1ad8719167e 0x17c44058a6b119a)) (q (w 0xefc0f088408923 0x124419f81310fce 0xfd40018441111e 0x209430087f687eb) (w 0x1c6432a866c8883 0x110441686bb0c6e 0xc2f8835b06ca 0x23c298450387ea)))))) (q (q (q (q (q (w 0x24f43c9881d067e 0x140c1b4835b06ca 0x140e1fa80030be2 0xfd42818365104d) (w 0x20241b2843e87eb 0x1022281c9f51022 0x18dc24987a516fa 0x1954339866d122e)) (q (w 0xda449e82db0d76 0x55c24c455986b6 0xefc423458383f6 0x2df43b485830b0b) (w 0x4c41688c710fda 0x24f42ac87ad067e 0x15661ad83690a02 0x18dc33682b90739))) (q (q (w 0x230416d833f0d76 0x140c2ac8be50f4e 0xfd420886050bfe 0x28021fac0030be2) (w 0x234445c87190caa 0x156640686011186 0x1e320aec15d143d 0x242c1718b5d1232)) (q (w 0x1e941688c6c8b07 0xc2f8879d0f22 0x14c415a866c8b0f 0x202463588068b37) (w 0x18dc45a45b59002 0x14c415a844d0cda 0x78441b45b7811e 0x4c42db87dd077e)))) (q (q (q (w 0xc2f887190b6a 0x1fb411485848b6f 0x204404781310a62 0xd6c35d85b7112a) (w 0x160c2c380030be2 0x17cc2fd836b06b6 0x166a2c1c3f50006 0x23d404786bb05a2)) (q (w 0x1e4c3fb88f9105a 0xd941ad8583103a 0xc2f985fb0be2 0x17e4001458387ea) (w 0x23ca1fac3f50b06 0x71e0e781c70b1a 0x28f22c1c4c30b79 0x17ec11f888f08ce))) (q (q (w 0x16161d188fe88cf 0x12442ac81430785 0xa6c233823f11ba 0x156600185fb0b0a) (w 0x1616413846b1059 0x119c2fd823f0ab2 0x10942f545598006 0x1ad411b85a30b42)) (q (w 0x238422988470d9a 0x231c45e86a50b5e 0xda42f8849108d6 0xc1b286bb06b6) (w 0x25cc2ac857f0b0a 0xdac1b286bb08ce 0x8fc30085fb06b6 0x12c04944258006))))) (q (q (q (q (w 0x78619981e08127 0x202a233c6d51925 0x16cc40084e708d6 0x1954226446b8be6) (w 0x207441388230923 0x20f4248884089cf 0x8a40df4491949a 0xfcc24841bf8666)) (q (w 0x17c42d981bf0be6 0xfcc42345598006 0x17c42d981bf0ab2 0x119c27343f38006) (w 0xc2f985b30922 0x20b423388468923 0xb440df83f30922 0xc2f885b308d6))) (q (q (w 0x204438c85b487e7 0x208a233c0030be2 0x6fc41f446b8b06 0x20dc2c1883c8923) (w 0x20920ccc4910332 0x11ac40e449191c2 0x17c40cc849111c2 0x238441641998006)) (q (w 0x11ac0f0884688d7 0xfcc23382d10332 0xd941ad83690d76 0xf0a0ccc3f5084a) (w 0x164c5ad43f38536 0x119e22f866c884b 0x20b441388f505b6 0x18dc233446b8be2)))) (q (q (q (w 0xb6c41f884108cf 0x11ac47081e1108e 0x140c2fc85f107ea 0x66420886050bfe) (w 0x114a0ccc3650006 0x18dc2d785c9051e 0x217c42c86a507eb 0x8fc30085fb10ae)) (q (w 0x24440c8446b8be2 0x11ac3fd884f10aa 0x217c0cc87970006 0xfe41e544918332) (w 0x15742b68a7c8797 0x4fc15787d889cf 0x153c53e42af8266 0x9f436783510c7a))) (q (q (w 0x1fd434b86890d3a 0x23741f0857f11d2 0x139c4a082af0a12 0x1ad41e588550986) (w 0x12444708831133a 0x13342f9885f10b2 0x11ac3fd88170be2 0xabe0cc884f0006)) (q (w 0xbf43618a8115fd 0x66426688550b06 0x215c248810710be 0x1fec40b884f055e) (w 0xabe0cc800308d6 0x11b423a874312c9 0x36c2e3820707b6 0x216431b86a50b5e))))))) (q (q (q (q (q (q (w 0x17fc2fc885f10ae 0x11ac3fd85f10822 0x12461e4895a81b7 0xc27280db055d) (w 0x113442a40db8332 0x36c37f86550592 0x17fc42786010ff6 0x66400185f310b2)) (q (w 0x19b42108442855f 0x171c37f86550cd6 0x17ec42788590b5e 0x18dc35485f10c0a) (w 0x2a3421683128887 0xb24427866d0cea 0x216437f835d0bf2 0x81412385c90b5e))) (q (q (w 0x215c31b84430ff6 0x66400185f1055e 0x66442f80db0d52 0x6663298b5481b7) (w 0x19aa123c2a90cd9 0xad412342af8cae 0xc4e3038b2a848f 0x1b3a216c4b11739)) (q (w 0x114a281c6430af2 0x60a2acc6cf0d2e 0x27642ab457980be 0x161657c82490b42) (w 0x9b22c3c34f06e5 0xa3c4a5426d846e 0x16d614785ce8b37 0xa9a136c6b504d9)))) (q (q (q (w 0xa9e05c80b70576 0x312a2dbc03114e9 0xbbc10145c18a46 0x18a629089a08407) (w 0x3262323c2ef1911 0x184c11246778a3a 0xf2e30683ca844b 0x2b1222cc6ad08b1)) (q (w 0x18340cc46838d6a 0x140e35285028333 0x32d234dc3a514c5 0x180c56b46bd8bf6) (w 0x64629781908da3 0x2bb21d0c3a112b1 0xce408746d78b22 0xa961d182a4821f))) (q (q (w 0x142153c2b3054d 0x110c23540518c1e 0x1b662fa8c288887 0xef236bc5250dad) (w 0x1c461546df8202 0x12cc32b86728de3 0x1bde1ed85ca8de7 0x1be6360855d0271)) (q (w 0x2f74028849d1335 0x184c4824051993a 0x19ac32a86fe8df7 0x171c10583db097e) (w 0x1aa430385af0626 0xcd438d46fd8c6e 0x209408587c68e07 0x1c2e31e87428e0f))))) (q (q (q (q (w 0x29ac40485f31015 0x201c2fd88b68e27 0x108423683da8e3f 0x1c9e48a88b68e4b) (w 0x1cb62ff85f3111d 0x1cb444685f91181 0x2ebc64f89168e5b 0xeba39ac2790caa)) (q (w 0x1cde0088013001a 0xfd239ec6c10d9d 0x136c49443f58c0e 0xe9c3f14741822a) (w 0x1d0e0ec81d30f06 0xf644c6803309ed 0x1d3605886ba8e8f 0x1f023a7c3f30d75))) (q (q (w 0xb84195475186d6 0x1d5611b827c8ea7 0x1ef23acc529183d 0x7c414e47b18c02) (w 0x164c05981ce853b 0x15742b68bcc8f7f 0x16bc30489368fe3 0x190c1e985ce8fff)) (q (w 0x14a42c2480b8d4e 0x9b434f81c7054e 0x1f541c4836b0d76 0x1ad42808133027e) (w 0x31c41498210838f 0xaac13e421184be 0x8c435a8bfa84db 0x16bc103898c8557)))) (q (q (q (w 0x15a42b887c08b0b 0x21362c68c229033 0x21e61d783ab11d1 0x7e460c83bb124d) (w 0x223e23683dc8777 0x2f7a457c2f50655 0xdac09448bb89aa 0x141c1bd88ba9183)) (q (w 0xc441cf8be91796 0x11c28548bb828a 0x235e32c85ee918b 0x19841308c9f0259) (w 0x183c2d181e70cd2 0x9840c5840884c3 0x183c2d186f503ce 0x9862948b588317))) (q (q (w 0x2392334c52916c9 0xea2333c93f0cce 0xf641e980110026 0x4c1d684fc8deb) (w 0x1c36008800d0e1a 0x15e2313c6e30c4d 0x13644c541438286 0x1d9a2bcc5770d82)) (q (w 0x13f429483b10832 0x168425487510d4e 0x15fc2f488190b46 0xfc02384cb0a16) (w 0x36c11f8bdf01f2 0x51418d8311073e 0xfe649837b05c6 0x5145e588c51175)))))) (q (q (q (q (q (w 0xd6c38c864481f3 0x134c283441986d2 0x52c52447518b02 0x18fc2db47678dca) (w 0x1b0426c86cf09fa 0x35406984a30b2e 0x1dbc26382df0b46 0x1dbe2b486a700ba)) (q (w 0x257222bc4d508ad 0x3321bdc37b042a 0xea45dc40af815e 0x440068013075a) (w 0x169c4d28749097e 0x336295856903ca 0x18cc0f989ab198d 0x22ee57f86cf116a))) (q (q (w 0x16b443280f114bd 0x7ec24c48c58d4e 0x23961ee8bb891bf 0x1aea474c6a50625) (w 0x2d8a47ac39d0562 0x18dc1e68613175a 0x136427a48f98d4e 0x2f2a47fc6a70ac2)) (q (w 0x86c18d49038436 0x3c45c3490585c6 0xcfc04789469213 0x240e0a689029217) (w 0xcfc33686370421 0x1412486c60f127a 0x328449649118cfa 0x18861f38620922b)))) (q (q (q (w 0x142c48183e71001 0x10ac3394903829a 0x13f427c85370c32 0x9cc13a8392922f) (w 0x13f40058af28727 0x13f2183c30705f2 0x3400883ad0252 0x1a9c32186f50026)) (q (w 0x7f436086f49233 0x4c09441fd95fe 0x3fc31883c2923b 0x231434c88ba8c63) (w 0xcd43d148bb8d4e 0xc1417180ff107a 0x15dc3e2892585fe 0x22d423481f31176))) (q (q (w 0x21d2234c823100e 0xa6c0fb825784ae 0x3fc1dd86bb060a 0x4242ff880d0ffa) (w 0x14ac29487911002 0x1d2425f81de8213 0x15a460285a7134a 0x1b3a084c8090212)) (q (w 0x331c34c867f0d7e 0x7cc2b486a7118a 0x18c614d86308d7f 0x230c1b586bb0f8e) (w 0x21c435f87a510e6 0x11a40848529019a 0x1c34006891c8213 0x169c4d28749097e))))) (q (q (q (q (w 0x15a4353836b180a 0x11a408487fd819a 0x1b644bc8aa88213 0x1fdc30e8827148e) (w 0x110640e8441104a 0x7643ea89ed0ee9 0x8dc0e3818303a6 0x1aec3da84410caa)) (q (w 0x1c41a1836b0736 0x3343c987f7103a 0x11a42b48109180a 0x1c6c4ab883c8213) (w 0x208c40388b503e6 0xdfc3e941c78212 0xda41ad87190c8a 0x3343c8836b0f66))) (q (q (w 0x110630086be8687 0x1e943f2837f0f8d 0x33438c86450882 0xd0c1ad836906d6) (w 0x132c334876e8687 0x5fc283818301e2 0x1f542c4813f03a6 0x3343c987b50a02)) (q (w 0xd0c3fb836b0832 0x105a084c109038e 0x318c1d88657165e 0x24940f4880b0b9e) (w 0x1b04309888b07ce 0x1f1457f85590d2e 0xda4411863706d6 0x1c7c45b86bb0736)))) (q (q (q (w 0x1e0a0e3c6a707ea 0x12cc25c888b0c42 0x318c32b86710952 0x71c1a1c5610ae6) (w 0xe6c35d88b70e3e 0x201c31b86a707ea 0x20f40998a12838f 0xf9c2c489030a16)) (q (w 0x19143f1439b9116 0x156434786130736 0xda431b8aff127e 0xfd445b835b0e32) (w 0x1c6445b871f0686 0x1a9c1ad83f50d76 0x71e0e38637100e 0x1a9c27e80f10f99))) (q (q (w 0x173c61284fc8687 0x1aec38c80c88737 0x106625a80c986b6 0x1a64360839b0dea) (w 0x15a436783690d2e 0x1a9c0848637038e 0x1afa0e3c8550213 0x4243fd885708d6)) (q (w 0x11060848817038e 0x1c4234c0cd0f2d 0xf9c1a183b10836 0x205c3fd8859109e) (w 0x2ce435383f513ea 0x11042b48aff0d32 0x2152084c109038e 0x2f9a0e3c10906ca))))))))) (q (q (q (q (q (q (q (q (w 0x5362c4814d06fa 0x30121a1c0c70f1d 0xd9408444418ad2 0x11ac23481c688d7) (w 0x2e42c981d088d3 0x764577877883a3 0x1c440781830952 0x13f442783b10b6e)) (q (w 0x1ee42b486a70882 0x7a436a8a648973 0x1b3c18785070c66 0x12e434c86a10996) (w 0xdb437f836f0d4e 0x5343ec81450ad2 0x301442744b98c02 0xd1425c80f10de2))) (q (q (w 0x5ec2b481091062 0x1b3a25cc1c70ff6 0x17bc34b85a9161e 0x216411b86550d6a) (w 0x213c4bb83e707c2 0x2d9427e85290762 0x1f622acc5690d4e 0x16241f084a70172)) (q (w 0x142628385090afe 0x4fc3ec838d03a1 0x12d432b85090266 0x3b4367863d14fa) (w 0x1a9c34c84cb09b2 0xc820e8c2790ad2 0x8d40b5838d0616 0x49c1de875d0fb2)))) (q (q (q (w 0x7442ac80f1022e 0x1ee430086ff0972 0xdbc23487fb10ae 0x11ac08481c706da) (w 0x181c511885882d7 0x1bd425a86570cd6 0x213c03884fd0762 0x23f43cb87fb1672)) (q (w 0x13cc4d241d18d32 0xc344058a0b14fa 0x1fec22186ff03a2 0x1b0434b86370d4e) (w 0x4240b58aff06ca 0x20f2084c1c70ad2 0x3643f181e111de 0xf3c315416b9046))) (q (q (w 0x14dc218842f056a 0x9cc27c84fd122e 0xc04171883c838f 0xe1405c82bd0452) (w 0x318c32b837f0fc6 0x1b3c3e2863d01fe 0x71c34c84d906d6 0x1aec13982db0a02)) (q (w 0x5ac3d188230d4e 0x7ec3a18914838f 0x9cc5c3883d0666 0x3c42f488230d76) (w 0xd940b587a3038e 0x7840a6883c82d7 0x324a0e3c0d90fc6 0x22dc41e8b790da6))))) (q (q (q (q (w 0xaf4109822d0452 0xb6c32b838b0172 0x1e8c1bf87e30d76 0x1f1445a8823038e) (w 0x15cc2b08c630aee 0x2154084816b06ca 0x15842b98c6282d7 0x9f20e8c1fd038f)) (q (w 0x1b0c03a82fd1746 0x1d630a86370d2e 0x215416d8ba30d75 0x5ac31b861503a2) (w 0x8b4096416b8212 0x102435186b90c1e 0x2c00485a905f2 0x13f41d883dd0b72))) (q (q (w 0x1b3c319830101e2 0x1a9c22586c109b2 0x23020e8c2790ad2 0x1a9c386800d0026) (w 0x19c211ac0cd0ad2 0x74411a863d097e 0xc1a0e8c2db089a 0x84400780e510da)) (q (w 0x1b3c351865f05f2 0x15a435386c109b2 0x8d6220823481cb 0xbe63d386d90f39) (w 0x3fc1bc8221007d 0x188c17c8c9301ea 0x7e40fb84fd0762 0x1a6418082ff01e2)))) (q (q (q (w 0x18f460786cf0c32 0x16c435c80e5046a 0x7443268655056a 0x33416d850105c6) (w 0x15a435d829b04f2 0xfe188839f0d4e 0x155a072c1d916f5 0x2d4c05881b7181e)) (q (w 0x20740728775098e 0x4c41b58c050f6a 0x1e4c0a2814d0faa 0x15a435d80cd05b6) (w 0x74607f8b86836f 0xfc3d2836b0f8e 0x95a01fc0cd036e 0x8d618281f70776))) (q (q (w 0x3fc11a8c05106d 0xe7c3ca88430506 0x15a435d829b019a 0x5d40498150846b) (w 0x6fc114892d0c32 0xccc0ed873103f6 0x20fa049c27305b6 0x24c01f8815046a)) (q (w 0xfe28080cd0d76 0x102402a83950579 0x1954116812d0e6a 0x17c413982db0e5a) (w 0xfc2b48501180a 0xd94084816b0d76 0x1f7461387e6807f 0xaf428380b90cfa)))))) (q (q (q (q (q (w 0xddc36a86d30426 0xd0c0a28c930636 0x3340db814d05c6 0x19cc30785f1089a) (w 0x1aec32b82db096a 0x31c3eb41b78ad2 0x1e5441b884113f2 0x183c2808093036e)) (q (w 0x195c22684b50ce6 0x33416d85690d76 0x5ac084803f06ca 0x13fc31e870c807f) (w 0x14ac09087490d4e 0x2f7c18d40938ad2 0xec42dc867f0b56 0x3f40798a6909fa))) (q (q (w 0x5140bf818301e2 0x16342bc87b8818f 0x5345c387d901fe 0xd7c35a87f4836f) (w 0x142c3dc885907c2 0x1f6409f837f13f2 0x21620dfc57f0b1a 0x67c0c587d913f2)) (q (w 0xd4413e83730452 0x6dc41881bf0a9e 0x1b0426c86cf0c7e 0x205c2b486a70a02) (w 0x1b6442c418b909e 0x303c338860f0c9a 0x1b3c36182fd036f 0x62c53e863d097e)))) (q (q (q (w 0x1a9c42780cd0f2e 0x15a460288570ad2 0x12c4d780068317 0xc343ae825d009e) (w 0x8a41ee84fd022e 0x5344188203065e 0x1de2003c84f027e 0x1d720dfc1d916a6)) (q (w 0x80c197838d0042 0x68c0df80c71062 0x1c3ec858d0a9e 0x1b0426c86cf0c66) (w 0x212c11f86a70896 0xb2414d836f0f72 0x17fc2b4836d0dfe 0x6da003c857109e))) (q (q (w 0x1c53e863d097e 0x215c049884f0f2e 0x30140c586ff0592 0x2d2c47240078ad2) (w 0x2162010c5690d4e 0x5344fc88311256 0x164c250849b0fb2 0x15a4066879703ce)) (q (w 0x15a46028007109e 0x1e0b58109007e 0x1c57f807503f9 0x1e084816b0ad2) (w 0x309a01fc1d11079 0x325a03ac8db0cfa 0x1c45e4093828a 0x42610d8092818f))))) (q (q (q (q (w 0x24e10d83e70125 0x244c00883a909e9 0x1be434c811f0226 0x14ac09c89ad0b4e) (w 0x9420b5c5690d4e 0x62e46385ad01fe 0x62c0dbc3651059 0x31c0b588110f5a)) (q (w 0x1dc057418b800e 0x132408982d508aa 0x13e42db835b0d76 0xdac62a8b391696) (w 0x2b2c36084d911fe 0x15a42d389130d4e 0x20b2057c85f0a56 0xd9435d87cf0c62))) (q (q (w 0x234443f881106d6 0x217c0c580af0f5a 0x26920c5c0c7000e 0x39c0d641bf8a56) (w 0xe1405c81cf039a 0x20b41bf87ed0b26 0xd941ad86bb0f9e 0x1eb4228836906d6)) (q (w 0x217c2b481ad837e 0x62e06380070316 0x6fe3e781d11059 0x211c1bf81db0fd9) (w 0x5aa0e6c7cf105a 0xdac0df40af815e 0x31c05787ad05f6 0x4c43f6416b800e)))) (q (q (q (w 0x5ac4168339029a 0x732098c0070316 0x6dc17d8847003a 0x62c05787ad0262) (w 0x15a40d68007018e 0x1c42f8007018e 0x2be0708128800f 0x31e29484bb0b39)) (q (w 0x1a6401089130b4d 0x15a435387fd0272 0x4e632e86708263 0x1bd448c88631771) (w 0xeb20b5c5690d4e 0x9ec34c85030022 0x1bd40b58bb90e82 0x1c44d416b8ad2))) (q (q (w 0xd9440f418b81b6 0x22744018413035b 0xc120dfc00701b6 0x7360f9836b18ea) (w 0x36c003879f1006 0x6fc41c8703035a 0x6fe00380db113a 0x229400380db10a2)) (q (w 0x26c20fec00701b6 0xf9c11aca730da6 0x40c1dd4251828a 0x94464986d501f2) (w 0x43c06c881f0f3e 0x1c428814d0fbe 0x36611f85ff01b6 0x1f043cf837f0359))))))) (q (q (q (q (q (q (w 0x76c00e87030fbe 0x1c06c883910a2 0x221c0fe88a501b6 0x36606d8007113a) (w 0xf9c30289cb0699 0x200c44381ad0436 0x10fa0fec00701b6 0x1fc42d342518dfa)) (q (w 0x2aa409984a9084a 0x3fc3ef83890302 0x1c4302818b06fe 0x1c06d8803110e) (w 0x1c0c29a879f035a 0x227c1f381fd1072 0x14041b587c104a2 0x1c0c580d9110e))) (q (q (w 0x1c06d88a501b6 0x7f606d800710a2 0x12d43f8873d1799 0x185416d8c0f0cea) (w 0x2294128c6a50c6e 0x7f40c580d901b6 0x1c06d8851000e 0xdac63a830081b3)) (q (w 0x95e16686ba83fb 0x62c06c81bf0b06 0x214400380db114a 0x1c8a0dfc0db000e) (w 0x87c37582f986f2 0x1d6c41c80d71926 0x84403f80890666 0x84c1f083f10a66)))) (q (q (q (w 0x16e45bc88fb0762 0xbec54b81f703f2 0xb6c45088670a02 0x16ac3cf86330c32) (w 0x2cfc0d6889d0be6 0xb6c226864d0c32 0x6fc42888a50322 0x36c00380d90316)) (q (w 0x6b422f889e835b 0x214445282db089a 0x62c06c80db000e 0x94442840d9837e) (w 0x62c0df80d9114a 0x9a003c00701b6 0x114a013c0d1052a 0x2bfc34b836906ca))) (q (q (w 0xe9428240d98c6e 0xcd40ae418b8746 0x65e451819682bb 0x1bd400983af0ddd) (w 0x15cc2b08011001a 0xf3429684f4835b 0x7e611c8bd2837f 0x1d9a108c52d16c5)) (q (w 0xc120a3ca49028e 0x19446941b38366 0xe7415b86ba80cb 0xcfc16c808b01a6) (w 0x40c07a86ec843f 0x185c1e6843681eb 0xbf630b893684a3 0x2072183c00d0759))))) (q (q (q (q (w 0x261a185c8270bf2 0x16d41cd430d87ce 0xd3608f868a8687 0x282a1afc02f0419) (w 0x13c219436d8762 0x12f4006436f887a 0x1354617438d8966 0x4fc0e98182872b)) (q (w 0x82c1ec85ce8737 0x7cc3018bf28747 0xf760938a0c874b 0x4400680130e95) (w 0x10960998bb487e3 0x10be26b851d0a21 0x235442d870311a1 0x283c33844319086))) (q (q (w 0x135c28e8928887f 0x41c07f88a10f96 0x1d340e7444181e2 0x1fa43c385910712) (w 0xdac3e581d303b2 0x11040c281810266 0xccc414880d00e2 0x1106448871b065a)) (q (w 0x2d144ef858b07e1 0x2344220852313b2 0x1ea446a885b1172 0x11060b787be87e3) (w 0xfc2221c6531469 0xfc642188ad0862 0x232a218c94f09d5 0x156c2cf4215842a)))) (q (q (q (w 0xd3427a444d8b1a 0x21ec44b434d89ee 0x11a645f88a71192 0x11ae24484871221) (w 0x179c2f2805b0475 0x19141ab8718890f 0xac44f444b986c2 0x13562ae85a08563)) (q (w 0x13ce41d813d02fd 0x226227fc0db1161 0x1c4294503800e 0x14ce1b588508a13) (w 0x14cc28e836b0a11 0xccc496453389aa 0xe1c03888050a6f 0x74c07384f3030a))) (q (q (w 0x22243e187e10352 0xd44367829704fa 0xb8c0a941a98d4e 0x614180803d00ce) (w 0x4cc0c0403d82fe 0x2c440281cf00e2 0x76441d878103b6 0xe2c180803d05c6)) (q (w 0x9f41b981a9037a 0x22242a78351052e 0x14a426c80ff0d9e 0x1f0c3d088210d4e) (w 0x1574360889910d6 0xf6003853309aa 0xf601e83650a11 0x54e3bf8b531149)))))) (q (q (q (q (q (w 0x207c07f818500da 0x6a6443885106ca 0x1f040d481d902a5 0xf4291851d0f3e) (w 0xf626a855d0a66 0xf429585250a05 0x286c195403d89aa 0xb9c1944153871e)) (q (w 0x75c3bc41a98d02 0x7843fb41db8fb2 0x1ed40e9818500e2 0x9f2194c81d0faa) (w 0xda41a8c1fb155a 0x69c075851b0816 0x11445c2800f01ce 0x135429184dd0d6e))) (q (q (w 0x2ed2075c58b1266 0x13244d185d10cce 0x146c02a840b0e9a 0x11441c4816f039e) (w 0x15626e86b70896 0x148c02a836b01d5 0x162c2ae85a309aa 0x61402f874e80ab)) (q (w 0xd9441080ff10d6 0x1f842c68c4080bf 0x17c0ec81d30f02 0x3ae2ae87a109ca) (w 0x16343f081d300bd 0xcd43d080eb007a 0x784402831107e2 0x1c6c458405f80aa)))) (q (q (q (w 0x1543e1805500be 0x106202ac36b000e 0xfdc288405f8c6e 0x1cac4e083a881d7) (w 0x19dc0988a7b1592 0x15426b851d1892 0x69e1b587c28263 0x22ac2d6837381fe)) (q (w 0x4c441087a1100a 0xe3e2c781e68263 0x200c40f81cd1139 0x1c1b281310f3e) (w 0x282c1b4835e8263 0x12ec1e486430902 0x7345a08bcc839b 0x17c45241cd8a46))) (q (q (w 0x17e02a81cd0fe2 0x1dfc3ef83890f7d 0x6040ec81d30266 0x20643f880ff030a) (w 0x163c0f388a4839b 0x176c1a8889e86bf 0x19fc0c083c30266 0x1aec0fe80ff0536)) (q (w 0xdac36187c106d2 0x2f3432186cf127e 0x181403881cd06be 0x1a9402a805f110e) (w 0x1adc40f880310ce 0xc441f888990f3e 0x17e098800706ca 0x163c21785150b7d))))) (q (q (q (q (w 0x135c28e867702d6 0x79c458416b8d6e 0x74c0d341cd8ad2 0x20843d08373030a) (w 0x1540b585930fc2 0x1e043ac8888834f 0x7320f3c06b00e2 0x1e8440281e7034e)) (q (w 0x69e2b4805502d6 0x1b3c34b86990685 0x69c37a8ac70c86 0x1a9402f856902d6) (w 0x1c02a83650262 0xedc54f405f83c2 0x5ae24e86708263 0x36c08383651041))) (q (q (w 0x73635283f4834f 0x131445882df0b79 0x1ac3c080711112 0x20143d081a7030a) (w 0x79e02f80db03c2 0x20140f385ad1155 0x20843d081a703c2 0x79e02f80db06ca)) (q (w 0x282a0d9c1b30dcd 0xc041d886811502 0x6cc0f48c5d126a 0x7841b587c301b6) (w 0xd9441087a1034e 0x6ce0f3805f01b6 0x1ec445586371161 0xd9441081e1100a)))) (q (q (q (w 0x6cc3d081a70c66 0x3aa0d3c05f01b6 0x1102075c58f0a46 0x10ec1d641b38712) (w 0xfdc0758aeb0a2a 0x163c35b85230962 0x1e140d987e483cf 0x4040c281d903a6)) (q (w 0x25cc27741b38f8e 0x7f464a897c83fb 0x1c40d941fd92e6 0xd0e0fe81b3911a) (w 0x1ecc4008a671011 0x32543d243438686 0xd0c3c982870f22 0x69c0f0805f06ca))) (q (q (w 0x7f21a1c5710aa2 0x77c3cd875706ca 0x15442b685710686 0x7f60f0805f00aa) (w 0x1e443d285ad0f25 0x29fc2c88b6a8687 0xd0c2d68329103a 0x17c0fe8365050e)) (q (w 0x168a1a8c1e1034e 0x1f94260835f8b22 0x6140ec81d30f0a 0x22343e3875700e2) (w 0xa1c1a1805506a2 0x69c02f81fd06ca 0x18b440441fd83c2 0x7f21b9c7f71002)))))))) (q (q (q (q (q (q (w 0xd0c1b983510366 0xd9402f81a7050e 0x1dca0d9c36b03c2 0x5fc6398771169a) (w 0x146c099816f0f5a 0x16bc3aa85ee83fb 0xe434581fc8687 0x24d418283b103d2)) (q (w 0xda405383430c3e 0x125c249809906b6 0x1adc1c785a3096e 0xdac14384e50136) (w 0x17c0f081b306ca 0xe60d3858f088e 0xc1449a81e906d9 0x1eaa04cc79b0c86))) (q (q (w 0xc0204dccc50762 0xeb41d786c91702 0x190c0088013001a 0x15401c80990136) (w 0xdac14381a70d6e 0x17c0d986a506ca 0x23cc0a986ba8073 0x16441c4816f0396)) (q (w 0xa1c01c87930652 0x69c35b805506d6 0x1dd201cc05f06ca 0xe240b781d90f7e) (w 0x1ed40388329030a 0x1e4c3fb8249103a 0xe42b88287034e 0x10c402f81e106ca)))) (q (q (q (w 0xe42a88571050e 0x2bda01cc05f06ca 0x1ac657405f8a46 0x9245a680148133) (w 0x1cc42d3832d0ae2 0x1f6c04c877b098a 0x144428b85910266 0x4c006872b075a)) (q (w 0x276402f81df0022 0x148c35b81e100aa 0x189204dc1a70072 0x2b2c03983a90e56) (w 0x148c0088013001a 0xe429189d8814f 0x17c3cd4153834e 0x69c01c809b02a6))) (q (q (w 0x17c281403980aa 0x14bc4ec8055179a 0x22c204dc5690072 0x1c0c35d8a1f02ca) (w 0x26c06d8039066a 0x54e009812e8137 0x2fc20d3c4ff1149 0x2f3406d8ac70d6e)) (q (w 0xea41d583ad1772 0x26c4d28013001a 0x154297812b13b2 0x165a04dc039066a) (w 0x1aec0ae8a1f02ca 0xcd402a85a1134a 0x14940d340558072 0x57601c870300aa))))) (q (q (q (q (w 0xe40ae852b00a9 0xe438184fe80ab 0x1542b480071132 0xa844f38b0082bb) (w 0xd940ae852502ca 0x15a42b881e10e62 0xe419a809b00aa 0x144434e85ee8073)) (q (w 0x4420540558d66 0xdf418f409b8926 0x12b417189430436 0x92400681df00e6) (w 0x1ce099855d0ada 0xb8c4828abf0fcd 0x277c41688471022 0x57c099803900e6))) (q (q (w 0x15742d2809b0a26 0x2e2204dc5250ada 0x4c0068073012a 0xe404d858f0022) (w 0x15742b8856d0a4a 0x4cc55f89428137 0x12b404a82e31712 0x9240088013001a)) (q (w 0x15c42b685250072 0xdf418e415d8aba 0x84c42389910faa 0x125c099815f00aa) (w 0x163c20185a50a26 0xe404d815d13be 0x12fc452409b8a4a 0x162c4d28c79179a)))) (q (q (q (w 0x1c1a0aec5250b42 0x331c238846d1416 0x42c0f487b3002a 0xdac1718b8705fe) (w 0x16842c58c79134a 0x211a0d3c15d0a4a 0xe40d384ad097e 0x16842c58c79134a)) (q (w 0x12fc41641a78a4a 0x26942c581a7003e 0x149404d8c790b42 0x31e400f84c10137) (w 0x14942d0858b134a 0x1ca0d3c4e5034e 0xeb463e85110d66 0x224c00880130756))) (q (q (w 0x15b429284b70b32 0xcdc00a40738aba 0xe42d2858f095a 0x15742b8856d0a4a) (w 0xe4039809a802b 0x922039c1a709ca 0x1cc2d280150b1e 0x26a00ac525034e)) (q (w 0x15a43f8858f16d2 0x3122039c0150a4a 0x44009809b8752 0x69e2608893179a) (w 0x57406689130991 0x16844d2858b034e 0x149400a807318f2 0x1ce2c78b68802b)))))) (q (q (q (q (w 0x2a200ac3650029 0x23d453084c1017a 0x6541b486bb043e 0xb64045839d06d6) (w 0x280c009408b867e 0x30c409781870816 0x14940668151121a 0xac413c827306ca)) (q (w 0xb1c1ce82b906d6 0x54a0a8c015067e 0x132463c85690aba 0x1494045836502a2) (w 0x23da045c01506d6 0x2e1c0db41518d0a 0x15b463c84bf108e 0x22e01c80f10116))) (q (q (w 0x5643b688ed1035 0x22c0c78b1f0266 0xddc1b285250072 0x5419f82c7073a) (w 0x22c05e8c068117 0xcfc29282c70562 0x162c26a408b802a 0x22e04586ba817b)) (q (w 0x301c01982c71729 0x56422786bb010a 0x1694249851302c6 0x5419f808b0b1e) (w 0x276456540158a4a 0x5402f8525017a 0x7c1be895c8117 0x16441b2821b0fb6)))) (w 0x64447380a703be 0x4c00884ad0116 0x544ec805f001a 0x5601c8525017a)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6980034645),(2,68010047270111171421732997),(3,2072663),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,1139534415212847257),(12,74357940746170613403664532),(14,106115154387101),(15,981897982156111924),(16,626466576952128180762808254664),(17,138553096519884),(18,382851050786422789),(19,7674764365754650468494),(26,604184865318429938479321612437),(28,139103321989303),(30,1139534415682822228),(31,1008906375646126105),(32,1135030815786934473),(40,596756922851208703378961391785),(42,71939609662750368669941926),(43,9076770979996205637767),(47,123709488226505),(49,1134994527540666500),(50,123615875086324775648419849),(57,1013428677844263057),(58,4058752127208505663561),(73,3800421132487614603289),(76,184664628830322705),(77,76472860093849492270399620),(78,1135013221251751966),(80,7674638263315883761806),(83,68010121102126211715899494),(85,74357830281905344559308966),(87,6641530511650326749316),(94,1139534415481471191),(99,8302034753247149400265),(100,9335137998563561824449),(101,623994323909329222978881552548),(102,1139543211977121945),(108,626471413245774516029014679720),(109,16979255381),(110,9297848146915528572982),(111,1135000025098764425),(113,896324638145159302),(114,328778717394550801),(117,9076811512392852299977),(118,116010960257179),(122,15089733919008555704326),(124,30831076779902308186267652),(132,3800421130838347161625),(134,4949482416688578056022604863799428),(135,1085473625216458911),(149,8301940157861751627911),(150,1071984270166769830),(152,3984965150914137202761),(156,72846488530926476014780590),(161,391835709717291015),(163,119989355976491107170377732),(164,869295894964773023),(166,5838921759),(168,139104798736604),(173,56630687948822),(181,8892393607403165769904),(182,1013428127148531847),(186,963857191877664901),(188,7896021713497137275014),(196,98967322140813),(197,6308945987),(198,1013431426018943123),(200,1085491218744680601),(203,16978968604),(204,9076883578784056991945),(205,9003096601389706879145),(206,328776518169952263),(211,626465669999504546960073957460),(212,247613700187371279179850088454),(213,1085493417432424617),(214,9335083947122031706276),(218,38551912253738524056602089324346114201),(223,73752924596187168736092313),(225,67405731727066671241920652),(227,1139533865859850446),(230,9335137995816191819944),(232,30240126771225),(237,864777999537676313),(239,981897982156013608),(240,139101174423721),(241,262470492295739760873408970758),(242,1085491220020011161),(243,8560302678328783478967),(252,8523251547150365376647),(253,106115691372716),(255,70124486732196270763475077),(257,959367338091946117),(263,604183654732200676539210301572),(264,8449568167941815607444),(266,2150098843603716459575852614696964),(267,1040457421158785193),(270,69218825511269061470003365),(272,144296838723706290810476723457673614475268),(273,10846928735012546469894),(274,1085493418036633764),(275,10847144912193109417990),(277,15089819494548301324294),(282,31435871731111196889391126),(288,29140078370836),(289,8892344063958369771673),(291,1085497268139057319),(292,9335065932723052249140),(296,69218862422772157221511304),(297,833265998501306502),(299,139104395731121),(300,1112516666678870180),(301,74356280539203979342659716),(304,8449622216635707891860),(307,9003096605238333579460),(308,76169447894176891979350046),(309,1135007722082852996),(310,105015844151468),(311,8892393620597171101872),(312,3910970979345934680080),(315,8117553768172308562060),(317,8449599696438547423365),(318,12483674284),(321,139100435169308),(324,6494042131301458346120),(326,76171219038349435975893196),(334,5963285945831363350983996258435077),(335,138551418535964),(336,7969862735186191630484),(338,262474421489161483201370275844),(339,609136323133382041685091147919),(341,574474002033391393988452622470),(343,8892393620597372477615),(344,106115221545127),(352,626467786025566774630070681732),(354,32039854998555396720312336),(360,106115355779241),(362,106115355779217),(374,11953940565911115702276),(380,14905446627756126617644),(382,8449626716386238996644),(387,8043730788922128744582),(389,1035937877538447412),(390,31435871731112847029379097),(393,9003096605238333579428),(394,9335137994714801275044),(400,855785096552431766),(411,46732935602205),(416,139103053545500),(417,609138438938101360918879723692),(420,2150098843603716500108249126813702),(421,7932955736791659724950),(422,40546159957511018193840255936633307289),(428,12953436317),(431,1013430876867526815),(439,8560262142083443753095),(440,8191223658023794983062),(445,30240126918697),(447,391842306719981593),(448,72846230253987597116801177),(450,106115691282591),(454,1085487370991116421),(456,9002839869819446468756),(457,105015575683230),(458,51682885181459),(461,391830211957825544),(463,1491011),(464,262473514794756239832910438404),(465,73753182891143744342892677),(466,3726683702386955296809),(467,9334921797192467603601),(468,108311694327940),(469,109411205955716),(470,116008275722372),(471,124804368744580),(473,139627533044989972),(477,3837377671029682503685),(478,391830211957825556),(479,47834460512287),(480,25390246441303524251942918),(481,32038969428721474560229382),(482,12027736550504854511622),(485,1085494517682479270),(493,954875284611965060),(494,8449568153646822473861),(495,574473094970082798742581878982),(501,247715573369307155),(502,98967322140804),(504,7181353014),(505,52894415615150368034553862),(514,8191327264457945718919),(516,963883583378350214),(517,1035941177416278150),(518,1035945575462789254),(519,1035945575865442438),(521,55529028624425),(522,6715317487940734992405),(530,7932955736241568268311),(531,8892402629996791070865),(534,8302025743848468717727),(535,9076811516241478590662),(536,50583239565332),(541,8560262142083443769477),(543,4990069520931544509144258372305071),(545,74357830281905344760897734),(546,15053020595190753755202),(548,112709740839044),(550,8302021240249244057759),(551,113809252466820),(553,604186074354943536044875022504),(554,120406322233476),(555,51682885427219),(556,8560320698774204096645),(559,1139543212916793537),(560,468429892288651341),(563,76473450466230945816518832),(564,9298244455433312567368),(565,3837386685927398170694),(579,609138438975003871658447847592),(580,468430992672694351),(581,9335137996365948010660),(584,76473561146694288360972489),(588,8523251547150365327510),(599,959367336615452819),(604,1085473625417883807),(625,981902380739747986),(627,1139534415615606976),(635,990910679573102740),(649,999917878962077846),(652,1013428127551529110),(664,70124818818631641123307656),(667,7121298996998146695318),(669,8855477612800871088297),(670,869295345544536231),(671,869295894964723869),(672,8523368657784919367830),(675,138555311235258),(678,7933050317332106633369),(690,76171219038349435975631020),(706,8560329707623531487365),(707,864796143896592540),(714,7969961827575153287318),(717,1139538264443338925),(728,15436906723),(731,108313439338637),(736,1040455223679312073),(741,1062977070777794724),(747,132504104657077),(748,4058752127205888016406),(749,468430992672219143),(750,4058752127206894788649),(751,8892393620047616409767),(758,65289853472986468395065491),(763,7859209275848755560580),(781,10847144917140509089798),(786,72846304040972138493558980),(787,17282032914407886015162881710728724484),(788,999917329071923353),(790,454910296507981849),(791,119989023840511190087385094),(794,200118431744044),(802,869295894964830367),(803,1031424932129742981),(804,1135039063399170220),(805,1135037413527748780),(808,8523301086745796616327),(813,131957436039342),(814,131407076245678),(827,1139534415213011077),(833,8892375605650314944687),(837,70126147096801536703266948),(845,32039670540121858879045636),(861,16980123822),(862,463901001410486280),(867,138555311210682),(869,8523251547150365376681),(872,3800484189480675614761),(875,8523409190179820527769),(877,40047658884367738124248332023035863209),(879,391859898906026009),(880,30239120154649),(881,1769950938648330244),(882,1787965337157812228),(884,184661330094096391),(885,1823994134176776196),(886,1842008532686258180),(889,8892375592454497632431),(890,1031444175731146949),(891,584377824689800799288105926788),(893,76473561187226685007274180),(895,16980025518),(896,869299194036658321),(897,1139543209829392537),(898,9298064320797154025604),(900,3350817),(901,9335137995814581117085),(903,3252517),(904,869295895300268177),(905,126459139391593),(907,3252519),(908,132504104681649),(910,1085473625417900189),(912,1783483730447679532),(913,1819512527466643500),(914,954878033323925636),(915,126459139850345),(916,14499618272979467206722),(917,8043748802220925706372),(919,7969961819877565210772),(921,3252549),(923,124809201172684),(925,3252551),(930,14610298737421724516418),(931,70126147164368727669645445),(936,6107619350),(937,9076653868810755031091),(941,954843394345042004),(942,105562915258500),(943,4021795574921199894565),(946,138548264091780),(948,131951194325124),(949,963850593599782998),(950,819735405523927094),(958,463926291520200745),(964,8302003224201131188381),(972,548888),(989,70126220906302428560302276),(990,3984965149811403989012),(998,76473450452714097404715028),(1013,5922721126927988574507789111590916),(1016,9335065932723455115348),(1017,9261364524271848161428),(1023,1040457422299799716),(1031,3837283095438514528281),(1045,1085491220020134033),(1049,1013430876934611141),(1050,123155101302916),(1058,3837314625581896466439),(1062,596755109130460413805024501912),(1070,1013429776953188487),(1074,468429891147571241),(1076,8892371098750474723463),(1083,262463237560086321248075939846),(1084,70126220757662196286144644),(1085,8892362091552025682056),(1086,604183654732200676539210301577),(1088,8892362091551219982469),(1090,8560329705973257527462),(1095,1026935627428962436),(1111,9076653871010919268502),(1131,74357461319989076585472166),(1133,463922444504809545),(1134,51682885672982),(1135,8523265057949247438998),(1136,46732935602201),(1137,3136194219649335025689),(1139,1085491220154228889),(1140,9335137998565105508516),(1141,51682885394454),(1142,34088551882774),(1144,7969952822025367494789),(1148,76473450452711899523522708),(1151,1139531116745236676),(1152,3837377677628094578708),(1154,463901001746030614),(1155,73753182891143743537709225),(1156,9999671349),(1157,8892235973167320187033),(1159,73752777004220180550230217),(1165,8117540287063462060180),(1167,30240126828564),(1168,74357498236005667501957255),(1169,990910129817165977),(1175,8302007728899599098006),(1176,65289927187904617560219783),(1179,8560320698775009566884),(1180,131407076188334),(1181,8892402627796627202245),(1182,1040433780048076967),(1183,139104060407987),(1184,9335137996364538290345),(1186,7932928714643804045462),(1188,7969952819276588228756),(1190,74357940935341590908985522),(1193,2150190453584585897409895756611588),(1195,3691421732),(1198,34088551882790),(1199,8892262985418564313228),(1201,75566866777478066511241399),(1204,76473634987712128990462130),(1206,1026930679088848965),(1208,454914145604223049),(1209,810733700538114069),(1211,3726571104149598183449),(1213,74357940935341591244529842),(1214,8412616116498780954676),(1217,382836208453320729),(1218,4058752127206357917734),(1222,8560320698775009263749),(1223,3800308532600386084889),(1224,30240126844950),(1225,7969952822025031950489),(1228,3726571094801937383449),(1230,1040437078246473768),(1231,972878684850667541),(1233,113260906021007),(1236,9003024536098215329940),(1243,4665518777507808689520197888180360),(1245,74357239914028594649227462),(1246,9076811514592278274246),(1247,9076770979995400183955),(1248,972895730301067411),(1249,12953493678),(1251,9076694401758298259591),(1252,131957435981998),(1255,8781695141208258961583),(1256,73752444818694071368491141),(1259,1013430876934611145),(1260,1139534415280054473),(1262,1013428677844271263),(1263,1085491219751690447),(1264,1013431976647655581),(1265,1013430327178879133),(1266,138552827691103),(1267,972878684850667653),(1271,8523251547150365376687),(1273,9076811516241478590614),(1275,463918595878494230),(1276,463918595274170393),(1277,1022418282630906004),(1281,8302021240249378193558),(1282,3837283095438514528273),(1286,8449437547608159715461),(1287,9076874545743393079471),(1288,999917878961578119),(1291,8523251547150365401238),(1292,9076897086833086128306),(1295,869295895434616982),(1298,4564086918821627727067571132104852),(1299,65289853477490068022427795),(1302,1139534415213011092),(1305,138550546129052),(1307,73752444949314401467441285),(1308,9113664467042368168069),(1312,1135032463845400645),(1313,125355601207437),(1316,119989355976491107170304004),(1319,8892344075504718643407),(1320,959382732328190084),(1321,66498890031610683836121220),(1322,1026930678283706420),(1323,138553767559273),(1328,860283745827127432),(1331,3726656680789190877209),(1335,34088551653395),(1336,968380035039142047),(1339,65289669037080275546341511),(1340,73752592536779443454517405),(1341,1139528917520589001),(1342,119860593524928),(1343,3726625152843020312601),(1344,121501739794452),(1346,279253416822431769),(1347,8523395679932775022793),(1351,3837386676580274069545),(1352,1135025315879510148),(1355,59380540940324),(1357,12953493532),(1362,16443154516),(1363,9003002018100078477460),(1364,3837283095438648746009),(1365,108312969494662),(1367,8412417914134711181333),(1368,1040449725718405270),(1369,7932969250889076744342),(1371,9298118379386046660742),(1374,1135008823070081048),(1380,7969961829224622252167),(1381,131956026753228),(1382,50583642480708),(1383,468430992873914404),(1384,3837386668332527419400),(1385,247715573772001288),(1386,72846304000439192561197192),(1388,589329584920792349826102902918),(1390,959376134184804486),(1391,968391031363379333),(1392,70125667467949770584162437),(1393,4990047236500344320192460119933062),(1394,73752444949314404689027219),(1395,65289669010057028514799751),(1396,67103352950434537419497510),(1400,9076798002144061571143),(1404,1013428677307343007),(1405,1035950524204638342),(1406,7969898764534845481093),(1407,1139548160853319900),(1411,1013431976244936861),(1412,3837377677628094857224),(1414,8892375604549595537584),(1415,1067410293070250052),(1416,74357129233564152391721113),(1417,131404995559591),(1418,7785431306752970793092),(1419,1035950523265114246),(1420,609136020532996765652469596294),(1423,972878684850651271),(1428,73753367372096930460377261),(1430,9076770979996407218326),(1432,463922444504735766),(1433,609136019573626447386241253544),(1435,1031445275377049801),(1436,8449622216635707965641),(1437,9003024538847128756372),(1438,1035925232349929606),(1439,8892393620598513279152),(1441,1085491220154351817),(1443,391858252256043033),(1444,75566940623003906559590578),(1445,9003002018649834406021),(1446,238707824627228694),(1447,5704802357),(1448,8117540287063193264261),(1449,1085491220154384529),(1455,8523368657784919343254),(1456,1031441426146336915),(1457,8449581680390569533588),(1458,9335065929974743187604),(1459,8781695141207319584934),(1461,123709958094929),(1462,279253417023758361),(1463,9002984002601856114836),(1464,30240126787609),(1465,8302007727800557535380),(1466,9076798002144061571207),(1470,70124818773587398310961287),(1471,72846340893922941463986312),(1473,138554573168844),(1474,86871888846994),(1475,3691421716),(1478,8449599694788474871961),(1480,123709823844433),(1481,9003002018649833898131),(1484,8449581680389965119635),(1488,8892362086054467592393),(1490,1049465172316979241),(1491,752158315597078536),(1492,72846340934460285912645768),(1493,9076798003793396162710),(1495,8892371076208741654664),(1496,7969898764532966408327),(1498,7932955736241568268438),(1507,1031424932129874068),(1508,65289853509024612403519621),(1509,423386197419933718),(1513,8523251547150365376678),(1515,130618134431408136),(1516,262470492037476332793527459884),(1519,252559716987521837668862312452),(1520,959366236768223379),(1523,423386197889835030),(1524,423386197889835033),(1529,3837377684775725768740),(1531,65289927187904617560326279),(1534,1013430876867518665),(1535,8449599694789079015572),(1536,1085491219550249117),(1538,1085491220020109513),(1540,8892393620598848618670),(1542,954875284611965093),(1543,9335137996365679403184),(1544,1085491220154351761),(1545,1085491220020134093),(1546,1139543211977146573),(1549,3837386660635610390535),(1552,995412079304810661),(1553,72846082666534654992613528),(1557,391843405828882440),(1558,8892344075504718618825),(1562,7969961814929628668051),(1563,423386197419933721),(1564,8301994201055266766984),(1566,15033966773),(1570,1085491220154261661),(1572,1139534415213011140),(1574,47832447107103),(1579,1022438075987951764),(1585,123159933731020),(1591,454892702778335252),(1593,711654505246302225),(1594,7822122094977765023765),(1595,954848886466691097),(1596,1013430876867526809),(1598,549710667369995835210221011076),(1602,8560329705974398263431),(1606,990909029500002437),(1607,66498890031625530464845957),(1608,8117526774614708363397),(1609,391847256133115929),(1614,1071983720276615337),(1617,3837377660034230853640),(1619,972878684850643080),(1620,463904850171043881),(1622,382835107062530056),(1623,139625333820366856),(1624,499951789131743254),(1625,3800452665381587591193),(1627,8301994201055266668677),(1629,2150190453584401461496005454520324),(1630,3837251556495415607321),(1634,46733808017433),(1635,55528894382121),(1636,1035941177416278159),(1637,454910297112125460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1970206 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22e0b881690751 0x1c720a9c3890695 0x1a845b7415d866a 0x27ec4c641b38d1a) (w 0x49459d41b78416 0xeb428841fd8d5e 0xbd438c421f8756 0x236a143cb33073a)) (q (w 0x332a163c4d30b02 0x208216cc3a50cfa 0x18dc474431f800e 0x18a458b85168653) (w 0x148426b86b702ca 0x12241f284168697 0x3ee07d862e86a3 0x275a1b6c4d109d5))) (q (q (w 0x41c16c43738ace 0xe962b584f6871f 0x16821f2c46f0b41 0x105e2c583f58ab6) (w 0xcaa0fec56b03f9 0x106635b816f0712 0x1106292815f125d 0x3de07b81050dd5)) (q (w 0x17ac2f282b50cb5 0x12260388cac820b 0xe9224bc6af09e9 0x163c5ba43a58a56) (w 0x13262c58b74895b 0x8be197822f04b9 0x110a12ec11f09f5 0xf3434544d58806)))) (q (q (q (w 0x13fe31c85c689e7 0x2b42279c4f316c5 0x100c4dd450380e2 0x1c40c245098d66) (w 0x14ce3578ae48a2b 0x22122abc5671825 0xb6c1ce45598b5e 0x14ce26d85328ae7)) (q (w 0x32f22bbc4db09f5 0xa442db45798c0a 0xfb617d83ec8523 0x2fda176c45d05d9) (w 0x8741334581866a 0x2eaa10ec6a50652 0xb6c12f45838b16 0xff431245998672))) (q (q (w 0x9761e7825c8b5b 0xe922dac56309f1 0x45c27c43a58236 0x2e0a2dec6af09b6) (w 0x164463e45bf86ca 0x13e40168a508ba3 0x15ac1d28b1f032a 0x9be320826e874b)) (q (w 0x17a631c86150ce9 0x17be39583f70019 0x7a30ec3d316e5 0xaec060461f8ab6) (w 0x188615c827c8577 0x4a2311c5ef0a2d 0x304c00f46298012 0x18ae05e89df0492))))) (q (q (q (q (w 0x18be25a84bf003d 0x18ba318c1d315a5 0x18fe2d085a70b16 0x19d433982970c41) (w 0xc7c4174621869e 0x27ca32dc5010c87 0x187a32fc6b702de 0x147431f89df0aae)) (q (w 0xd9c32a85648c3f 0xb341ac463f86b2 0x16c129453f8a7e 0x20ba129c5e50bce) (w 0x12f4586466781b6 0x1adc1c188ae8cd3 0x187e30f88228d1b 0x99a26ac6b309a9))) (q (q (w 0x1ae637a86998c72 0x146e0b786b70a35 0x1b9215dc4a50575 0x144235fc06700c2) (w 0x2c42288c4d70a42 0x18ec13346c38d6e 0xb2c05880268db3 0x1b960438b14804f)) (q (w 0x208c291862b1059 0x181c26a46e7863e 0x1bbe14a80a889ab 0x1bc62d7860b1909) (w 0x94237cc40716bd 0x109a128c07f07f6 0x1b9c417442785be 0x1bf608f8a368dcf)))) (q (q (q (w 0x18a230fc61f1059 0x38c2a74629801e 0x163c00f40e389ea 0x158c13b401f8b16) (w 0x11ae242846a84ef 0x9b61a7828b04d9 0x1f0a145c2d501a5 0x1c1e41087a101fe)) (q (w 0x8a386c0e50ee9 0x10b6216871b8b1a 0x27e1ea809f0901 0x1c7e35a84011241) (w 0x82610482970b91 0x1824395c6ad0b5e 0x9f4270894c8e5b 0x19240cc86830046))) (q (q (w 0xd3c24c47318d6a 0x1ad435180e90612 0x126613e835305de 0xae435180e90655) (w 0x9e411b89cf0d8e 0x112c1e485cd0932 0x1ab417786b50e62 0x16bc38f84590eca)) (q (w 0xcaa24cc72d0c12 0x1ad411b89cf0572 0x19240cc80128e5b 0x17342e4847707b6) (w 0x1ad450b835d0612 0x9d400586ad0b5e 0xd3c27080e909b6 0xbbc2d786b51432)))))) (q (q (q (q (q (w 0x82413e42758d5a 0x9d435685af046e 0x82635682088613 0x236424886c10025) (w 0x5a407484090d46 0x82413e80ab0e5a 0xc2444285e7093a 0x16bc35a800f04ea)) (q (w 0x2832074c6ad05de 0x1ab41058459006a 0x41411c844e806b 0x1ad401a825b0bd6) (w 0x41607482ef0b5e 0x114413e84e31431 0x11642e484090c76 0x96e35680090416))) (q (q (w 0x16413ac72d0dfd 0x16bc1778239110a 0x1d6c06d876a8613 0x9d223bc0e90612) (w 0xcc4177847702ea 0x18dc1d485c682eb 0x5d401a81050612 0x3a435682ef0b5e)) (q (w 0x1a0c4e1417590c2 0x5d42d7832d020a 0x7e401a8834820b 0xbbc2d78389065a) (w 0x1024442403581d2 0x1bfc11b89cf0cb2 0x16bc23b800908b2 0x41401a886102eb)))) (q (q (q (w 0x19241ae827c806b 0x17342e483d70412 0x8e41d5820b04b6 0x1ad42f385e5139e) (w 0x3a435682ef0b5e 0x171c330859c820b 0x152c2a2844b07b6 0xd41aa86a309c6)) (q (w 0x2724198832b0a6a 0x8e444289c700b2 0xbbc2d786b50e3e 0x1d9408280e90d5a) (w 0x1cac13e817501d2 0x152c2a2859c83f3 0x194c33086a3001a 0xd429a864906a6))) (q (q (w 0x11642e685c907ae 0x9f40fc86470416 0x1ab417785af0d6a 0xd63958175020a) (w 0x1641d584590811 0x8dc32c872d110a 0x3a417785af006a 0x1ab45944035820a)) (q (w 0x1bd427f8010820b 0xcac1aa86a309b2 0xbbc2f1840900b2 0x1a0c082827d0d5a) (w 0x194c35a80350b5e 0x8e4105876482eb 0x17344c683a883f3 0x82431b81f88413))))) (q (q (q (q (w 0x3a40ba85eb0472 0x1ad401a85af0d5a 0x8e41048aab0b8e 0x1ab42d781750bd6) (w 0x5d635a803501d2 0x8e41d5820b0411 0x1ab42d785e70bca 0x7e635a803501d2)) (q (w 0x1ab4104820b0ed1 0x16439689c88413 0x16bc1048239110a 0x7e401a80e905de) (w 0x171c31b849880b3 0x7e402c8175079a 0xd635685af006a 0x16635a84071241))) (q (q (w 0x341ae86530c91 0xea455583d70b92 0x1d920bac6ad0b5e 0x171c10587690c6e) (w 0x9f44bd81750b9a 0x17ac2f282370e56 0x3a435682ef0d6a 0x5d62d7803500b2)) (q (w 0x8dc05586c90c91 0x25ec26e827d0d46 0x17342e483d7001a 0x1ad439583ab0416) (w 0x16407486ad05de 0xd40ba84030b5e 0x3a626e8968806b 0xcb45e983871385)))) (q (q (q (w 0x181c2f0885f05de 0x283c1a14175806a 0xcb41ab89c306c2 0x5d60ba82ef0d6a) (w 0x5d401a860710bd 0x1aac37a85c6806b 0x6260c4848082eb 0x13ec27a85630c51)) (q (w 0x47c22741f989b2 0xf3436c411f8226 0x3fc5eb42098d56 0x99c61083288473) (w 0x1aac5a4425b8c6e 0x8ac26784ec84eb 0xc2639c873f0e52 0x1ad402982b30475))) (q (q (w 0x8ee2f2812d094e 0x71a198c5690fe1 0x182c2c241c78ad2 0xd562c8865e8687) (w 0x31a1ebc3870a6d 0x1aac0df40c78ace 0xe8e35683a2837f 0x243a093c127036d)) (q (w 0x5bc0a941b78a52 0xf6e303844282a7 0x19a2203c4dd0991 0x148c2d644098c26) (w 0x27601c809c8887 0x69a23bc5ff1611 0x17f418641a7896e 0x12461368620861b))))))) (q (q (q (q (q (q (w 0x87224cc1610b01 0x17f4281421d8c6e 0x13860c58a488993 0xd320a3c18b028d) (w 0xab4060418b8d56 0x233a067c0d5019e 0x2322156c8970bf2 0x6aa1a6c8cf0be6)) (q (w 0x23620d5c201036a 0x41c41741b581b6 0x24f42cc44e38f5e 0x16bc082820506ae) (w 0x140e06d886089ff 0xc2f881b509fe 0x14de0c881b48a6b 0x21222a5c0db0f5e))) (q (q (w 0x160606d86671306 0x16160fd83330d95 0x1a0c13e82f510c2 0x16bc2f880db0b02) (w 0x6d40f482010006 0x97a100c54b0a6a 0x21222c0c2db0666 0x2384424459981b6)) (q (w 0x152c29a80db0cce 0x8c42c088608a6b 0x17c406d82010a6a 0x2a02100c1b50006) (w 0x15fc4738c2309c6 0x133406d84e50a02 0x42c0ae87d08a6b 0x8922a5c82f09c6)))) (q (q (q (w 0x14120c4c6390312 0x15641f084cd0a6a 0x6d400185f1006a 0x172c0158090844b) (w 0x13b41d88381086e 0x177c2a58b1305be 0x130c26688610cd6 0x16bc00185f10e3e)) (q (w 0xd41008225036a 0x21343f7409181b6 0xe841f78504844b 0xc1418081f10352) (w 0x36c44188d50b66 0x13b427584630a72 0x140c2a58535099a 0x20bc10088130822))) (q (q (w 0x36c31c8023006a 0x6d404886b50332 0x10b42cf40918b5e 0x138c2a881e48353) (w 0x13341d884ed09d2 0x6a21d0c0db036a 0x1d941fc818d0312 0x220443483810fa2)) (q (w 0x130c271810b0a5e 0xc6a0c6c7ef105e 0xc0a28983048a 0x14bc0d4424585c6) (w 0x15440c482450f5e 0x1fbc1d0818d09d6 0x204c424882f077e 0x6d426184cd01b6))))) (q (q (q (q (w 0x21820c4c0910402 0x5540c7818d8676 0x165a0aac1110a5e 0xf2c47381e50a86) (w 0x5543f78c4d0426 0x36c28088690eca 0xfe411d4155836a 0x6a626186530b26)) (q (w 0x13aa0f2c3c90d31 0x15442af87d10202 0x140411284cd01b6 0x1ab40f2802309ca) (w 0x1ebc1df87ef0352 0x6d42d7845902aa 0x21240c480030be2 0x24606d82010122))) (q (q (w 0x19bc2f382a9090d 0x62606d87ae82ab 0x14dc40985fb119d 0x24406d80030312) (w 0xc6436a88dc8313 0x2184087865b05c6 0xefc3f78145036a 0x24446785fb1026)) (q (w 0x6242cc80db0006 0x27436f87d08353 0x7606d8861003a 0x36c46785fb1026) (w 0x6240d480910006 0x24406d834c8123 0x1804409409d8006 0x24ec14641899192)))) (q (q (q (w 0x1ebc0c881888353 0x2440da800301b6 0x43c470882e8323 0x1f4408083bd0fde) (w 0x218416d85f10c7e 0x64400e8849013a 0x6d400180910312 0x12d4253401d81b6)) (q (w 0x85c102810c8123 0x218204ec5af0d5a 0x36c28080510666 0x1460da80db1092) (w 0x2df4086c8e10f5d 0x6d406d886105b6 0x14400185f10466 0x139404e882f003a))) (q (q (w 0x7400185f101b6 0x181442740518012 0x1814409409d8ff6 0x740288191912e) (w 0x36c52b800301b6 0xa028c01d0006 0x80600e80db14ae 0x191424884bf0355)) (q (w 0x23843d7833f073a 0xb6c41783bf0fde 0xaac424886109fe 0x14410085af0322) (w 0x17c406d84e50a02 0xab400e81b50006 0xe00180db003a 0x13542e083c9014d)))))) (q (q (q (q (q (w 0x8aa00ec5d30886 0x1460c281830282 0x184376822b07d5 0x25a028c05100ce) (w 0x20d2030c00b001e 0x2e4a0d5c15902c6 0x1c940aa41b5822a 0x1acc2f2820b040a)) (q (w 0x181c13383130b5e 0xf944ee41558d5a 0x13c2e842018b22 0x110429289e70326) (w 0x5c45da421782be 0x229c00188b2844b 0x8ce29585250457 0x1692122c58d07e9))) (q (q (w 0x1e2a154c5a108de 0x180c65142ab80da 0x156c2b380228703 0x10cc23a83de8743) (w 0xc2618483c4877f 0x153a1efc56b16a1 0x10320cfc19f0abe 0xd121f2c00f1732)) (q (w 0xe8c17e86130b7e 0x20bc1ee820b08b2 0x1f441fd80ff0eca 0x15ac350869d0046) (w 0x18741f28b630ab6 0x14a40bd80f104c2 0x82e4598003114e 0x98626c855b1671)))) (q (q (q (w 0x10f430b81091025 0x98402083cd0a52 0x30aa084c003114e 0x174c105810900ba) (w 0x4261f088b30622 0xf84084834d0469 0x42645981450ba6 0x2fa4105c37d0fdd)) (q (w 0x236217ec57f0b1a 0xbf42ce43458986 0xc45385290ab6 0x14a42d242fd868a) (w 0xf961a28003114e 0xf1c0d484a10045 0x204c46c86190866 0xbf41f2857f1966))) (q (q (w 0xc4538529068a 0x10cc30988d885fb 0xbf41e682610082 0xc45385290212) (w 0xb4412f41099166 0xbf619c820506ae 0x37c2f68c350455 0x7fa115c233011e)) (q (w 0xc45f41ff8112 0x47408887648007 0x81e1038264868b 0x372132c0870e09) (w 0x8ac61c40dd82ae 0x229c430833d187a 0x8cc45f422b8006 0xfae119818e87cb))))) (q (q (q (q (w 0x11f406843ef917e 0x12dc05a80d087eb 0x16dc45f855b0dea 0x25452985330596) (w 0x5e443e89d10eca 0xfbc5528501037a 0xd844e18b1f0456 0x2d60ca8003114e)) (q (w 0x5e637e86a113a1 0x65405a87ef00c6 0xfbc0018aa5114e 0x374424406387ca) (w 0x2bf458f8764816b 0x229c031852d144e 0x1d92031c22b0006 0x22fa03bc08100ee))) (q (q (w 0x3764598081803a 0x1d9426c803316c5 0x10e425984010046 0x14b45b08265087a) (w 0x1aac0f283cd0ffe 0x64426188be8067 0x136413a41bd91b2 0x9f401182f50d8a)) (q (w 0x16bc35a86830332 0x82635581e50412 0x98429487bb0045 0xf340f281bd117e) (w 0x17c400188a70d56 0x233c0c8818911b2 0x233c06e88130bf6 0x23640c481910bf6)))) (q (q (q (w 0xc06e41899026 0x2f2a06ec209114e 0x194c11d82130afe 0x22fa0c8c3cb0966) (w 0x82601181bd84c2 0x7943d781450322 0xc45386ab0066 0x37442480811166)) (q (w 0x79410440338b5e 0x22cc00188a70d56 0x236401983fd07f2 0x58c0ac87648067) (w 0x18e03188608103 0x14ac09086af074a 0x22fc0c689231166 0x20403188b281bb))) (q (q (w 0x4840c7819502f2 0x3742b5852b0d5e 0x37a031c18d117e 0xc4598195186a) (w 0x37619e8063114e 0x374090c525117d 0x18c45380031166 0x133c26881e281bb)) (q (w 0x5e6090819282b3 0x474088808101be 0xc459833d01ba 0x13aa06ec063114e) (w 0x107206fc4ef02b2 0x19e425586dd091a 0x1fbc27580df06fa 0x21242bf85910f16)))))))) (q (q (q (q (q (q (q (w 0x24c4508807701e2 0x14940c9818f00ba 0x62446a8897117e 0x58c01d800f01ba) (w 0x18c45380031166 0x58c2938bb08223 0xc0bc88b2823b 0x25120acc063114e)) (q (w 0x1fac1e2417985de 0x281420e83b70772 0x6463a2870f0e76 0x123c06281b10381) (w 0x7545c8841d0322 0xdf43e885550aa6 0x28443f781190afe 0x22fc2928441031e))) (q (q (w 0x1343c581791092 0x56402e8077009e 0x47444b81110aa2 0x204c17d888311aa) (w 0xec00780dd0312 0x229c00188b302c6 0x2fca03bc18d00c6 0x283410a88c903de)) (q (w 0xb8433f82eb05d2 0x5c44b8319063a 0x4cc040837d04ca 0xfac3f78195186a) (w 0x22fc19d84b90a4a 0x220c46a886111b2 0x18c45380031166 0xd1406e81891026)))) (q (q (q (w 0x4840c7408180ee 0x2044248abd02ca 0x22cc0bd8077068a 0x18e03188a70006) (w 0xf5c3b2804b045d 0x5fc032818480ef 0xa6423f864a80cb 0x35402482ba8103)) (q (w 0x283c599404981a2 0x4460448ae0818b 0x1a74345802b126d 0x47635583128233) (w 0x205a090c6051551 0x566411882f0072 0x142a0bcc089040d 0x1494315418d827e))) (q (q (w 0x208a0c8c823063e 0x1c343da41958b46 0x18f41b5864d084e 0x2a1433d882f0dba) (w 0x7c3ea837d027a 0x208c0ca857f0b22 0x190c0ac8815102e 0x208c2c58642803f)) (q (w 0x1b0457f897c832b 0x107c4178823007a 0x18bc3ba806d032a 0x207400f84a9098e) (w 0x17a200fc6e71046 0x874417403d897e 0xb6c01e86430c3e 0xc2c52a86050fee))))) (q (q (q (q (w 0x7c4118817103a 0x5040ce401f8dce 0x15c4241897301be 0x205441188290492) (w 0x207400f855102b2 0xf6417881f0dce 0x7c01e8569105d 0x644417401f9046)) (q (w 0x32ba00fc01f0f26 0x32c461b403d80da 0x7c4164159828a 0x64624f8cc8803f) (w 0x298406984730151 0x270c1b0826d056e 0x6564e1801e8153 0x1c1c08580cd1131))) (q (q (w 0xdac5c387c305f6 0x7a066c0391076 0x22cc066819d86ca 0x33645888531152) (w 0x1da0d8c4c30db5 0x2f1c10189c3022e 0xc7203bc35705a2 0x5141098c370daa)) (q (w 0xbf430a88d88383 0x1c06e87af0382 0x10a421185768383 0x224096876515ba) (w 0x270c5d7822d0caa 0x236452b82db0ca2 0xce435785f1069a 0x60c0ec878a83ab)))) (q (q (q (w 0x1844298805d011a 0x140408488be811b 0x78e00380dd0f5e 0xce41b081fb0ae5) (w 0x233c0f1884911b2 0x1dc42441e3800e 0x1de00382050382 0xc8413589f90fdd)) (q (w 0x1ebc101836103f6 0x78c44b833901ba 0x8d20e0c007119e 0xf9c0e08849028a) (w 0x233c0f18897055a 0x37600380dd0f5e 0x14044f2810f11b1 0x8b44e1410f800e))) (q (q (w 0xbbc1b085848383 0x225c0338c2a83c7 0x2f7c54d808d01fa 0x142c61b8457008e) (w 0x174c19c823f1106 0x43c03187af028a 0x21244e182790536 0x23600381c103c6)) (q (w 0x233c0ea81590bb1 0x18c3d781450426 0x1dc04680dd000e 0x1dc29e884880ef) (w 0x1de003808d01ba 0x21243f7826b04d1 0x764388878a811b 0x1f441de87ef02fe)))))) (q (q (q (q (q (w 0xcb403187af06c6 0x134c4fb40dd9092 0x1bb423284450782 0x2a5c0ad8c1b159e) (w 0x43e44188d51192 0x236402e807108d1 0x74c2d984e50306 0x7a408783dd011a)) (q (w 0x3c407980fd061e 0x1394190813301ba 0x1f44177832d0d5e 0x18c3d7884906c6) (w 0x37619682b0811b 0x232079c117156d 0xe1c4f788cf01ba 0xcb440981891386))) (q (q (w 0x22fa046c84905de 0x3cc18780371352 0xbbc35781711522 0x147445f40dd9166) (w 0xc9c00c80f300ae 0x22cc26b86b701ba 0x212419682ef011a 0x5b43f740198d5e)) (q (w 0x1c40e98897117e 0x270a046c18102fe 0x4f41d940dd8716 0x18c3d780dd0fde) (w 0x43e07881250fa2 0x174530802f0151 0xd8c04c81830f16 0x2a6c0e9813d1386)))) (q (q (q (w 0xe143f780630f5e 0x204c357830f0722 0xbe00c810f0032 0x2a645f859113e5) (w 0x1ebc54280dd0fdd 0xbc170837700c6 0x2a4459402f8032 0x2a1409981450fde)) (q (w 0x2a603187af0632 0x3420d858f15e1 0x13e427d855b0762 0x22fc038851d0366) (w 0x1ebc3578adf112e 0x376350869500c6 0x25dc4e183e111ad 0x13ec47883b1112e))) (q (q (w 0x3cc03187af0d5e 0x1c04072878a821f 0x1f440878529112e 0x1ebc2ad856b001a) (w 0x9c3f7410f80c6 0x394254839b0f16 0x270c44b880f00e2 0xd8c29483b11536)) (q (w 0x1abc0878b4b09fa 0x43e07980630f5e 0x43c2b383d509f9 0x233c45f80f30d5e) (w 0x51418d82130436 0xb8446480dd1166 0x1a7c35082f30eca 0x18c3d780f30d2a))))) (q (q (q (q (w 0xde409b822081bb 0x132435e831b0502 0x225c46780710436 0xa6c5c186130c0e) (w 0xe8c64889c308f6 0x2a406e83d9024e 0x1a841798765002e 0x235434a82e10d3e)) (q (w 0x2a603187af1106 0x225c2bc82bf0739 0x15ea06ec0630f5e 0x10621a846f0082) (w 0x1c41cd81cb0fdd 0xf842bf8041112e 0x5dc0a28b470a0e 0x151427880ed1166))) (q (q (w 0x1ebc18884cb09ae 0x3b629488be8083 0xdc02084fb01ba 0x2a6c031800b0056) (w 0xc3c0f4836306ae 0x10635780f30152 0x289a019c6090065 0x151c13a40dd81da)) (q (w 0x1e2a087c3570d66 0x49e0ec81178e02 0x60c54d80630f5e 0x233c08788b3028a) (w 0x37444b80710992 0x1043b2820f09b6 0xc3c0f480630f5e 0x640c4802f0152)))) (q (q (q (w 0x10635780f31026 0x1e2c3f782d50511 0x1bd2087c1d903a6 0x1fbc0d186b315c6) (w 0x51409e8be11166 0x233c08781830266 0x17142e182910992 0x37427e889700c2)) (q (w 0xc441ee876509b6 0xd5c54d80630f5e 0x270c18781e906c6 0x640c4802f0152) (w 0x10435780f31026 0x60c0a288b280c3 0x290c01b810f154e 0x1ebc030887d041e))) (q (q (w 0xd5c54d830f00c6 0x62401780a91386 0x1abc07988130032 0x289445f40618082) (w 0x1ebc0308071112e 0x62401780a900c6 0x10407988130032 0x101c25680108083)) (q (w 0x2a6035811680c3 0x174078887b041d 0x74c569808d11b2 0x1abc0b687ef027a) (w 0x1f4400480630f5e 0x376409869503fa 0x1fbc05b8591039d 0x3c40468133027a))))))) (q (q (q (q (q (q (w 0x13240f4830f1386 0x1acc46780dd112e 0x1ebc40986af0d2a 0x1f44017801900c6) (w 0x23206ec04103fa 0x2dbc3f780f1027a 0x3745ba80610b22 0x1abc28e81fd0fa2)) (q (w 0x6403187af1026 0x23645f84d70082 0x2a603180a90f5d 0x131403c82f10515) (w 0x1fbc3c5820f015a 0x30ac1cd81d901e2 0x233c01980a90306 0x51401788130212))) (q (q (w 0x22cc45f80630f5e 0x640208009011a 0x49c0c140338d5e 0x18c3d78071028a) (w 0xbc4098033112e 0x2a6c00c808d1166 0x16bc3038104805f 0x4f42c48be68067)) (q (w 0x147420b404186fa 0x159c419849680f3 0x8c4ef88d8811b 0x135c28e8079011a) (w 0x104459408d917e 0x18c3d787ef011a 0x5a419540198032 0x1ad4378887905ee)))) (q (q (q (w 0x66c29d40418c16 0x29f2046c5af04e6 0x258a054c6ab0d72 0x9f405484d90d8a) (w 0x1aac04685af0a76 0x214c0038860811b 0x127404682b90082 0x229a020c343193a)) (q (w 0x3022046c8b30006 0xe641c2838b0c76 0x247c0be824a8153 0xde409b81410692) (w 0x37610d895d120a 0x2b2a079c58d033d 0x148c05e89d900be 0x236445e80071162))) (q (q (w 0x15ac2d04105912a 0x43e2b3891a8213 0x7a08bc3fb0865 0x13421a4127865a) (w 0x7fc325405b80b6 0x186459f81790222 0x130c01c833305b6 0x4de23d864a8223)) (q (w 0x56630683fd0875 0x130c0f3865d0ce5 0x2ff4217857c82b7 0x111c228816d8b1e) (w 0xa5c338865d1272 0xe40fd8387072e 0xa1a0bbc6b70986 0x1adc0bb839d059a))))) (q (q (q (q (w 0x44426181590e3a 0xa5c09b41778a46 0x148c30985a70072 0x277c32e41378986) (w 0x5640ad81370ce2 0x3209bc4c30a46 0x278c4ef85a70ade 0x5e607f87bc82b7)) (q (w 0x130c291815b1465 0x5dc1968039026e 0x11441fb816c826f 0x32b4453416d888e) (w 0x142b3805d0f5e 0x162c099850d001a 0x2cf42d285a70d1a 0x44400481370e32))) (q (q (w 0xcb400f833502b2 0x148c0ad816d02ee 0x1601c86b70986 0x44600f897318e9) (w 0x23209bc2d704dd 0x5b6002815b8072 0x5b40bbc5671809 0xa43068ba882db)) (q (w 0x156c64784f7081e 0x14a400484c3001a 0xfe4312417d879e 0x130c57d85a48313) (w 0x5f40c480090337 0x1dc20c4c529079e 0x4fc1cd818318e6 0x3343d7805d0fde)))) (q (q (q (w 0x10d40438af90072 0xf3c0be81891792 0x21e261852907be 0x5f62d285430b4d) (w 0x140b6808702b5 0xdfc00f4005820a 0x5b601c8022810f 0x1f420c4c5d7003d)) (q (w 0x6c400c87ef010e 0x300429480390c4a 0x23243be801e810f 0x183400c8813119e) (w 0xec41e681a90c32 0x2be4250849b010e 0x14a426180390b4a 0x13402583208033))) (q (q (w 0x56c00c816c810f 0x4ac08f82a08033 0xc443d780b5066a 0x5b400c85290072) (w 0x14a4261817d02b6 0x1408280cd02b6 0x22c1d584328033 0x17ba045c17102d2)) (q (w 0x148c0b489c10b06 0x146400840b58d6e 0x1adc2918171080e 0xe405a8764823f) (w 0x660028019023e 0x169a08fc52306e5 0x130c5da805b08ea 0x148c56486a102e2)))))) (q (q (q (q (q (w 0x1c64320813880b7 0x4ae1c181fb070e 0x16e22384c300b6 0x1ac2095c4470255) (w 0x1b1c2d886a3023e 0x8f459e82790812 0x2acc5da844b0072 0x5a426184df0256)) (q (w 0x174c02d844905ee 0x4ac19283330d6e 0x16c22482f702d2 0x16e35b84c30ba6) (w 0x47e01c860d119d 0x2ed2095c039119d 0x270435083a9009a 0xff42a0844315aa))) (q (q (w 0x47c09b81fb0256 0x1122026c5230986 0x16c026817102d2 0x16e294810e809b) (w 0x56a069c2df01a5 0x1400c804d02ee 0xe444b4005820a 0xa3c0fd4005800a)) (q (w 0x136002888a8033 0x181c31b82570ce9 0x23403b802e821f 0x18c3d7402f9166) (w 0xd9400288be80ef 0x1c066411f803e 0x4de1c386ba8257 0xf0209cc0071151)))) (q (q (q (w 0x16ec3e484651836 0x19fc173810701fe 0x7cc6638865060a 0xdac38988b5100e) (w 0x4b41fe812a82b7 0x56c3068655046e 0x1c0c3d1415b8d76 0x414026800502b6)) (q (w 0x444182415b823e 0x15840f487a305f6 0xebc1e8800d062a 0xcd4095822502d2) (w 0x1a4434f80c50656 0x36422982470cda 0x18dc0e684090de6 0x140ad86130d4a))) (q (q (w 0x4dc08f82fb009a 0x1aec166836b06d2 0x169a026c1e1020a 0xe3c42740c58982) (w 0x1c7a082c85710a2 0xe3c46441118d3a 0x4160828796823f 0x31142b780a30385)) (q (w 0x1502051c0f3001a 0xfa4285408b8116 0x57c2ca4137829e 0x56e26c85b4829f) (w 0x12ec258885d060d 0x5b6008830682d3 0x1cc0d383310b4d 0x67e25d8aca82ef))))) (q (q (q (q (w 0x6020d3c363003d 0x1fca033c0670206 0x4f401e41a98d0e 0x6ce3068b668363) (w 0x112c13b83670149 0x14b41e6818a814b 0x7060fe801e8317 0x77a092c125003d)) (q (w 0x204405e89df182a 0x238400f41c39026 0x1fec01c87f906ca 0x147440185250f22) (w 0x204c00388050386 0xd8400f41c3900e 0x4a617d8128839b 0x7a097c2fb025d))) (q (q (w 0x1abc00f41d58d52 0x77e19c801e83b3 0x7a0f0c32f003d 0xbec1ba41e385de) (w 0x79e1ae801e83cb 0x7a0f7c2fb0419 0x1bfc00f41fd9326 0x80e17d8a3283ff)) (q (w 0x7a102ca71003d 0x2a6c00f420791e2 0x8365c6801e8413 0x1a2a107cbe1003d) (w 0x324400f421d85f6 0x8ae17d82c08443 0x161a117c459003d 0x12e400f423585f6)))) (q (q (q (w 0x2be17d80ae8477 0x7a123c5bd003d 0x14cc00f4249892e 0x95e17d84e28497) (w 0x18a20fcc2fb03f1 0xd400f426585f6 0x5560aa801e806b 0x462031c063003d)) (q (w 0x1dc00f411985f6 0xbe017801e80ef 0x7a134c2fb09e5 0x29e400f40338066) (w 0x62e17d818a803f 0x8e20a0c1410dd1 0x11b42e5423980da 0x67a136c6390cea))) (q (q (w 0x9c0ca419f8962 0x9be53d8860804f 0x67a139c4110009 0x9d62918c8f137a) (w 0x2d6139826f0169 0x1682137c27304dd 0x3ac291800d0b16 0x9be13784d70d6e)) (q (w 0x2b24137809b0ec9 0x26e05a852309ae 0x17042c58c2d1199 0x9be53d88ce816b) (w 0x29e5fe80b5014d 0x12c3b440b584de 0xff413a80e1086a 0x1a1405a84431562))))))))) (q (q (q (q (q (q (q (q (w 0x12ec1e3805b036e 0x12e26b8523014e 0x29e1ff8ae71659 0x21243f78b710f5d) (w 0x9be64685f6816b 0x9ce64681130891 0x26c05a8591018d 0x29c139824914f6)) (q (w 0xf1c26b81b70d0a 0x16e02d85230976 0x146428980e30025 0x1a3c5a580af0252) (w 0x16c26b85230d0a 0x5cc2c18622814f 0x42057c52300c2 0xffc29185191406))) (q (q (w 0x153c5fe8aca816b 0x2d42878c2d170a 0x1a3c5a584f50752 0x135c29180af0d0a) (w 0x2eaa063c05b0136 0x1464009858b014e 0x148c007824701c2 0x16442d0400f80b6)) (q (w 0x3e291800f018e 0x2cb41218187136d 0x18413787690752 0x174c59b84d70a46) (w 0x12c0898c8d00b6 0xea40b180b48097 0x44c025868509ea 0x16c26b8523191a)))) (q (q (q (w 0x2d428781088097 0x148c025800f00b6 0x29c6008768814f 0x3c08a852316a2) (w 0x130c3c440a78096 0x29c03080af0ed2 0x12c0078b51022a 0x16c04d84d70a46)) (q (w 0x13dc1e783a8801f 0x3c27c868500c2 0x12e291805b09ae 0x162c5d580e70a9d) (w 0x1a1c075804b0026 0x16c00784f90d0a 0x2362007c4d70a46 0x163c5a1800f0ad2))) (q (q (w 0x156c2b380230a46 0x2772007c00f0ad2 0x2122025c5230986 0x22fc3f788b306aa) (w 0x36c001405b914e 0x3845b288608007 0x135c5ba89f3043e 0x2182030c6b30a3a)) (q (w 0x2182030c0610cee 0x106c1d8809b9892 0x213c3fd809d00e2 0x4cc28b83e1001e) (w 0x29e35984d70a3a 0x17403680cf0ef1 0xf5444784790836 0x215c2ff809b0762))))) (q (q (q (q (w 0xf8405382310082 0x4f428b86f91062 0x3c42786b30266 0x162c53e85910fb2) (w 0x10626b851d0a12 0x213c01e80c50ef1 0x159c2c887d9001e 0x1474284858b14fa)) (q (w 0xf6030804109ae 0xb74020cc0f10c1 0x2d32030c60f03b6 0x1ee449f8235084a) (w 0x21844a0870b0c7a 0x267441884bf0c1e 0x162c53e806111c6 0x21442c887d90b1e))) (q (q (w 0x2182030c23f007a 0x162c53e80610ada 0xb240ff40618b1e 0x183c0308861181e) (w 0x217c2c7858b14fa 0x1934167867080c3 0x217c36e81ff0c7a 0x130418c8b710cf6)) (q (w 0x4f443080990ef2 0x7442b409986fa 0x1fec300809d10be 0x22c088875c8137) (w 0x183429181591382 0xafc020408b87fa 0x1064428213049a 0x12240f4813b0c4d)))) (q (q (q (w 0xee401a86390b96 0x11dc20d88570762 0x1d7406b804107c2 0x1c42e9884b00b2) (w 0x20c425f808b109e 0x162c53e809b0132 0x15fc2c785910fb2 0x1843fd803d10a2)) (q (w 0x18cc27386ce813b 0x215c4b685b910c2 0x1a5c34485a90b5e 0x4ec09a8626814f) (w 0x18e42e5848903d2 0x106c42b83b1006a 0x2741f0801708ee 0x1c42e9884b0082))) (q (q (w 0x12fc04580a7109e 0x162c53e80991062 0x26c2bf85910fb2 0x21442c780610ff6) (w 0x4040c04041807a 0x1214184813b032e 0x25b453f847710c2 0x1043038857020a)) (q (w 0x12fc045884f00e2 0x174c280885b1096 0x264418845b02f6 0x1f642c58a7d0ff6) (w 0x1842c7857f0b22 0xf642f803d10a2 0x1061f085d515d1 0x85c220849313b9)))))) (q (q (q (q (q (w 0x18e430985c680c3 0xe3421e408b8792 0x46c10840998c26 0x27609588d88137) (w 0x14b421e861309ae 0x29e1e68b610dca 0x5b425981691179 0x29c5b084d908de)) (q (w 0x62c30988bc815f 0x13640538169015e 0x124c0b640af96c2 0x185c483843908e2) (w 0x1a7429683cd0d56 0x29c5b086e509b2 0x12cc04e40af815e 0x2bc106846f02da))) (q (q (w 0x2d8426c84d7014e 0x217453b8aca813b 0x6fc1e682610ace 0x9745b0876900fa) (w 0x22f4355852d013a 0x10cc03e83aa814f 0x158423440af887a 0x10442d9807d0022)) (q (w 0x12cc0df846f09ca 0x1aac12e8613015e 0x14b404e80a716c2 0x23c115407d879a) (w 0x11541d784390af6 0x11bc261807d0756 0x9740538613015e 0x2740fe809b037e)))) (q (q (q (w 0xf343558b610a5a 0x1cdc31b817480fb 0x158445f409b8af6 0x11bc26184b30136) (w 0x27630983cd0866 0xf3453d88ff0135 0x4e2053cba10c26 0x19ca057c8bf0ad2)) (q (w 0x7bc0098255093a 0x2d8c01582930252 0x1a4434982590b8e 0x184c03e83cd0d56) (w 0x21ec2b382610986 0xac00983aa816b 0x66c2d787ff0332 0x21ec1308567016a))) (q (q (w 0x2d8a04ec09d015e 0xf3404480290232 0x3c05388be8113 0x21ec2bd409d813a) (w 0x9a434e807f0116 0x9940fc8b6311f2 0xf34355809d0012 0x4a204ec61300fa)) (q (w 0x13dc34e84db0e8e 0xf34355809d09ea 0x4203ec61300fa 0xeb4045807f16fe) (w 0x6d434e84d9043a 0xf3435584f504f6 0x94203fc07d0c26 0x5b410e83ad0966))))) (q (q (q (q (w 0x22e30983cd09b6 0x27600884b3022d 0x158c04581b916c5 0x22e03e807f0aea) (w 0x158c04580890131 0x184c1e6807d00fe 0x274117844e80fb 0x2d8c0ad869d02da)) (q (w 0x184c35581251292 0x1fe1e6807d0496 0x10cc12484c30135 0xeac224844f075a) (w 0xf3403e824b0c26 0x12f41b7407f80fe 0x1a741034089813a 0x22403f408b845e))) (q (q (w 0x184c03e808b079a 0x1f447f81bc80fb 0x4ac076807d879a 0x5b203ec07d0a3e) (w 0x22fa03fc4db09b2 0xabc0ff40898c6e 0xb2c05883f48117 0x3d2013c195004e)) (q (w 0x1b0a032c0650286 0x121423b40998a4a 0xcfc0e1409b883e 0x29e00a812a813b) (w 0x31dc3cf83370f19 0x2d61b580af85c6 0x14745b280f10601 0x2d409582e309ae)))) (q (q (q (w 0x1e92053c19d014e 0x2d64b884eb155e 0x72a062c5f50261 0x67403140c782be) (w 0x33e2fc8a8e80c7 0x222a06bc6330901 0x70a06dc89b00fa 0x12641a5407b80f6)) (q (w 0x20f420988b481c3 0x3fc01d83c281c7 0xa6c34187c50816 0x10440ce86bb06d6) (w 0x127443788b9009a 0x17740e1403b917a 0x1e8c41e888b1216 0x6b437b40e7807e))) (q (q (w 0x38c136863701b2 0x245be83ed0386 0x1e8c07384110816 0xd6c38c819d007e) (w 0xad4326836b0f8a 0x1aec32a88b70cae 0xcdc06d403f87c2 0x20f401f85f90e4e)) (q (w 0x22dc1b587c5033a 0x1e8a01fc6bb0caa 0x1a7c19a81c30076 0x5c4112832107ae) (w 0xfc02684110816 0x195c15c82b50272 0xee35d88bd0caa 0x6741b581d10f89))))))) (q (q (q (q (q (q (w 0x3663d1883d007f 0x1db206dc6a50df5 0x1d9441a8039014e 0x18640e140e38eba) (w 0x3ae261819e81cf 0xdca069c4c701a5 0x76400f40ed8a52 0x3d6352825a803f)) (q (w 0x9a082c0bd02ed 0x1b340454027834e 0x26e2ff809a8117 0x70a088c2d30385) (w 0x18540e1411585b6 0x46630b81c2822f 0x70a08dc60f0385 0x77c0e141258666))) (q (q (w 0x4ae16481c28253 0x70a047c08f0385 0x7840e14085810a 0x50e11481c2826b) (w 0x70a0acc22d0385 0x97c0e1415b8462 0x5a613181c282c7 0x7ba0b6c23f0479)) (q (w 0x8fc04a4171847e 0x25e11f8096812b 0x23e293808f0871 0xe720b9c37d11d9) (w 0xe0408a4175824a 0x1aac2e74177857e 0x2060408670830f 0x1e2a0c5c5930e35)))) (q (q (q (w 0x194c072867305be 0x15ac01187d1096a 0x66643085670ab6 0x15e407e82c303b9) (w 0x186c0f681830302 0x1afc1f3837d17b2 0x2f2c2858be909c2 0x1d1438b8457026e)) (q (w 0xc441cf84450e12 0xc6207ec1450ea2 0x3f40a286810daa 0xb7c040895e81fb) (w 0x8c303878b0ca6 0x159c2ad819901ca 0x20658385a30fa2 0x29413b80310351))) (q (q (w 0x6043e880f101e6 0x1e2c2ad806d01ca 0x12fc263807f0046 0x218445f8081096a) (w 0xc645388cf0fde 0x8a040c129005d 0x155c0be85a50946 0x174035878b01a6)) (q (w 0x8a035c4c30a52 0x2be422680a58aae 0x1f44035839b0fde 0x2342948c010986) (w 0x1fba035c8bf0a02 0x164c3e8818303a6 0x12d42d385a50ad6 0x1c445f8145011a))))) (q (q (q (q (w 0x49c424806b112e 0x1dc04088b3005e 0x23405288be81a7 0x1e2c07287d0814b) (w 0x156c26c882b003e 0x51404680d3014a 0x21240358897117e 0x1dc459802f024e)) (q (w 0x1624018401f8102 0x22cc0a280030afe 0x22fc0c58030805f 0x116c3f788b30006) (w 0x141c1be83e301fa 0x24c46c8be90a16 0x3e2001c8b311aa 0x21840408b3100ce))) (q (q (w 0x2f7a001c8b30006 0xc602383e700ce 0x40c0c0801b0605 0x1bac46a82f88037) (w 0x32a023c8830036 0x1f422d83cd0232 0xc446482a5112e 0x9fc0f581f717be)) (q (w 0x23445988d51106 0x11c5f3403183d2 0x134c475801b0062 0x22cc28583950a0e) (w 0x2ffc2b588be8063 0x7cc1f388c9112e 0x2340188223044e 0x1c5428384cb0a16)))) (q (q (q (w 0x6c1ca88830dc6 0x1f4407888b311d6 0x23ac17f401b81fe 0x6c18040319166) (w 0x6e45988eb0062 0x2322018c10117ad 0x268c16c816d07b6 0x41c09282b300a6)) (q (w 0x8140a98419039e 0x1adc43088d90712 0x16c0b784410f5e 0x21242c886a10a02) (w 0xe2443040478fde 0x68c2c681ca80a7 0x14c0ba886080b7 0x120431987bc80d7))) (q (q (w 0x2ce41e380f11192 0x68404b80ef041e 0x5ec005816709b6 0x2362005c56705ea) (w 0x3fc3de88c90c72 0x65443040778c66 0x1de0dd87d100ee 0x2342b381c50b45)) (q (w 0x38c014809f00ee 0x2b404685670016 0x153a005c0b104fa 0x156c2c681a50d8a) (w 0x9f4005807f0046 0x2e05980b1011a 0x88403f8297013d 0x254c422862680ef)))))) (q (q (q (q (q (w 0x7cc34082e705ca 0x61c4648cc71332 0x234459888311aa 0x315c03b829704fe) (w 0xac0168029112e 0x23418880170106 0x5e200bc0d500ba 0x8c46483c701ae)) (q (w 0x16c1238b390fa2 0x14a426d84af00a6 0x5c13580970eca 0x1ac005817b011a) (w 0x34405980ad01aa 0x23406880b30742 0x444095827c8017 0x18e41e985ca802f))) (q (q (w 0x45408b86748047 0x5b2014c4bf0c72 0xd7c3f7402b815a 0x14e2c88370805b) (w 0x32da02dc1130541 0x584071406b810a 0x16a03bcca70326 0x21c071405b82ae)) (q (w 0x1ec071407f80ee 0x1a414e407780ee 0x638b81470002 0xc842a680571631) (w 0x212202bc1650d6e 0x1a63d788a701c2 0x4cc0b281731079 0x1aec209815880f7)))) (q (q (q (w 0x20e42a845f0366 0xb9c65d80430c4d 0x7cc63783bb0302 0xc8a042c99900e2) (w 0x46c0b4408782da 0x1aec45f409782b6 0x22604487270caa 0x22dc45a810f117d)) (q (w 0x27e42a85fb0c02 0x45433a80890ce5 0x2262f88855013e 0x19b401d808f01b1) (w 0x17c439386370d4a 0x10440268139022a 0x23e2d780da8077 0x117c09681590d75))) (q (q (w 0x22fc09c803b07fa 0x22fa01dc8550be2 0x180445b88b5011e 0x22d201dc03b0bf6) (w 0x150c57f819d0106 0x4e426e86c1150e 0x20f425984bd18c6 0x20e20888bf009a)) (q (w 0x150c06c81ab0a25 0x20c39383d115fe 0x22fc09c804d0d82 0x12cc25e8c630822) (w 0x22401d842b0842 0x119c45f403b90aa 0x17fc08a88b7116a 0xec44586050bf2))))) (q (q (q (q (w 0xee45e88550be2 0x2d3418081330ea5 0x20e1b587c501fe 0x932044c49302d5) (w 0x9c41e181810086 0xa6c038824105ca 0xe9c35d81250602 0x1f1407f82390f06)) (q (w 0x22e4437836b009a 0x20c28a81428087 0x1f141c381d301fe 0x1adc1b586bb009a) (w 0x20f402187e30272 0x20f40c4803f0076 0x144201dc8bd007e 0x71c04480c9092a))) (q (q (w 0x1a9c29084f90d9a 0xcdc078889b09ae 0x1f140318139170e 0xfe35d82cd06d6) (w 0xfe01f87031079 0x12543f1807b0a25 0x71c04480c9029e 0x226c29084f90d9a)) (q (w 0x20f45c3833701e2 0xfc34286930d6e 0xdac35d87c5059a 0x4e401d87a300c6) (w 0xee42a88bf117a 0x31456783510ebd 0x564055403f8b56 0x86c4c240438236)))) (q (q (q (w 0x4400980e2809b 0x15b42ae800d801a 0x122c6078c0c8023 0xd4c34b80170b8e) (w 0x45c352863715fe 0xfc2a98acc8027 0x1ee2c78a4e807f 0x20e008852513bd)) (q (w 0x4ac2d48b0f0cd9 0x22608d86550086 0x110402a82b30175 0x2442928c11080a) (w 0x176a02ac58f0806 0xe441c408f8cfa 0x211a048c851014e 0xec42f80a70072))) (q (q (w 0x277c6098a7c813f 0x149400a80a5817a 0x27c01d8007019a 0x1f341d88cc48157) (w 0x18b442b40ad820e 0x1f62059c84f015a 0x1de40e98b530b22 0x1c40808031030a)) (q (w 0x1c0668013032e 0x213c04f803b0122 0x116c0748a7c8177 0xa1431a8151127e) (w 0x3145f987630c66 0x17e4425883100a2 0x4d421f40518b56 0x65c08085150256)))))))) (q (q (q (q (q (q (w 0x78c0748a7d0c7a 0x1c06680510d6e 0x7fc0ea803b0122 0x74c0cb4051813e) (w 0x1442d185910fb2 0x14600380cd0076 0x131c3bc806d083d 0x27c01d80510952)) (q (w 0x2e9400b40518bf2 0x4c200bc66b0ce2 0x12d432b80170c66 0x16c442b896d00a2) (w 0x2cc0ff81e70176 0x213c42c87970bf2 0x2ac04f803b0122 0x2b4316883e80a3))) (q (q (w 0xe40ce88370f2a 0x2ac02880a7015b 0x14604f803b0122 0xdf454780410099) (w 0x33404180508083 0x20e01d809f000e 0x22a055c1010861 0x23c06f408b822e)) (q (w 0x17e4038818109d6 0x22c5338856811f 0x1e5c08080ab011e 0x213c42c83410106) (w 0x120c2a8809110b6 0x27c0288011096a 0x10c40ce40838076 0x29c00a8039082a)))) (q (q (q (w 0x1442a885710106 0xec0488007019a 0x33429280a480a3 0x20e04f803b000e) (w 0x99c2cd803702e1 0x4c30385af0652 0x3312009c6370d4a 0x14404f801312da)) (q (w 0x20c3cb803b0122 0x18dc01a81548027 0x2245b5880e806b 0xd442b896d0bfe) (w 0xf400981ff0caa 0x24442780830f2e 0x144359809f0076 0x2b2009c007019a))) (q (q (w 0x24400980a7002a 0x1c066809f0076 0x215c53387968027 0xd62a8884f0682) (w 0x20dc3db8a67107d 0xd405380390f2a 0x4407a865300aa 0x14400985510ae2)) (q (w 0xec0488007019a 0x148c2d34013813e 0x4c2618007019a 0x4201ac09f0076) (w 0xec009803500be 0x82008c007019a 0x217c03d86f50aae 0x3124007856909ae))))) (q (q (q (q (w 0x334008851d017a 0xa0a009c03b000e 0x1b451680f117ae 0x147427281050eee) (w 0x1e54008800f106e 0x4c00a80a70072 0x1e01d8007019a 0x12a426382ab0839)) (q (w 0x4e263878a8023 0x212200ac00710c1 0x1c4538021821a 0x1ebc31688c8806b) (w 0x263c3f74037914e 0xe646787af1092 0xf6453811f0f5d 0x1ebc4248b6d0fdd))) (q (q (w 0x229c24487ae80a3 0x233c049884880ab 0xa8c09b801a80f7 0x6e0a289911926) (w 0xe72041c00711b1 0x14ac2d24089813a 0x23e00382ac8117 0x1fba048c00707c9)) (q (w 0x1c46788490082 0x244063808f0083 0x236003808c8127 0x225a04fc007114d) (w 0x152404940a5800e 0x277c2d082a9001a 0xd404480938122 0x23404180150076)))) (q (q (q (w 0x234049803a814f 0x5404180a7022a 0x8604f80070042 0x5408a80890069) (w 0xdf465440358106 0x24e46788490fde 0xec0108591006a 0x792010c08d000e)) (q (w 0xd3c006839313c2 0x2444ef82a900c2 0x234003803b013a 0x14fa01ac0150106) (w 0xdc02881170152 0x2940418015000e 0x2124057802106ee 0xde0108007006a))) (q (q (w 0x11040af81910391 0xaa400685490082 0x20c04889df0b42 0xec01b808d011e) (w 0x212406e87ae8083 0xdc02088d5119e 0xde1cf808f000e 0x31e41a7856f03c9)) (q (w 0xe4c1bb800700a2 0x3425f80210b22 0x23401b858f0b16 0x1f42010c0830076) (w 0x1c42487af03a2 0x1ebc1f38010806f 0x168c28e80cd119e 0xec01b856b0212)))))) (q (q (q (q (q (w 0x23c0528083000e 0x1c3d740118042 0x1062ab800c806f 0x18628e858f0b16) (w 0x184066801b1091 0x22401b80110afe 0x8405280070076 0x29e00a8083022a)) (q (w 0x12d4054c55b0019 0x14ac04585570b42 0x9144ef800c8117 0x142055c51d0402) (w 0x324c4244051800e 0xdc02880ab019a 0x8404180070076 0x24240c7405186ee))) (q (q (w 0x2122056cbe70266 0x22c00840af800e 0x4601080830076 0x233c65486d300e9) (w 0x2ce04780a5000e 0x29c05980610199 0x8405780830076 0x2b2053c0110afe)) (q (w 0x18406680b3013a 0x29c1bb80510a56 0xec01080110afe 0x460578083002a) (w 0x863f781b10f15 0x20c08a81290739 0x9c5a94051802a 0x824018878b098e)))) (q (q (q (w 0x233c10d86e10fde 0x1c04f80830076 0x294057805100e2 0x540088063006e) (w 0x154408b80b4804f 0x1a042d18491034e 0x1fbc0108a85098e 0x1c04f803b0476)) (q (w 0x2bc0318037014a 0x4a4041802706ee 0x92010c011002a 0xba439186eb01ee) (w 0x11432782810d02 0x13435e8317063a 0x233c10d84c9019e 0x840388a6f11aa))) (q (q (w 0x27c1cf802706ee 0xdc04780a5000e 0x2bc00a801100c6 0x9610580388043) (w 0x540088063000e 0x2340108591015e 0xfc10440278076 0xe7c46788c91482)) (q (w 0x23c0528007013e 0x9c014801108b6 0x162c00680150106 0xec04680210b1e) (w 0x1f4431887ee8043 0x1ec06681c10156 0x2bc04180070076 0xdc05280710042))))) (w 0x9e00a801100c6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,65965048913993410947616297034203865119),(1,76170222265563686533013526),(2,123708011634760),(3,253),(5,343042014734638115482657430219157798715417),(6,14631420108),(7,123709488275657),(8,126457260458037),(9,1135039612349718544),(10,192),(11,596759038729719519000762319034),(12,106115691372709),(13,623986460799560780370848161817),(14,8892371100951109099721),(15,9298244499421428981812),(16,126458065911990),(17,8892375604549931081892),(18,76170812957737548201254953),(19,126457260458025),(21,69519654846967387146805289),(22,9298172444026481541150),(23,623994625476129322898316255257),(24,382821912922955784),(25,1085494519158644788),(26,549709457890706334479945211944),(27,1245208),(29,224),(30,76170739305865938347663401),(32,8892344073305426927822),(33,9076883578784056729640),(35,5111724358125447590035731457163294),(36,8818480512723286368396),(37,1085491219684466847),(41,68010010322563882938482838),(42,76170148739796169948209174),(43,4665489063923997853001620215226521),(44,8560329705974398378119),(45,7969952812678310469779),(47,123709488226505),(49,12953264180),(50,123615875086331373792002073),(51,328791911534084101),(52,5111736737828219481728865446314008),(53,8301994201055266644008),(57,1013428677844263057),(58,4058752127208505663561),(59,65288783485251954796429352),(60,123709756727509),(62,132506520821961),(63,65289004850700932082712708),(64,1135024766793973800),(65,240),(66,144297005587127241578641472097975290503188),(67,4990042272347147856988088348753961),(68,869299193499557928),(69,1085491220154327193),(70,1753300),(71,15436677225),(72,1777817),(73,9298194941130070990889),(74,7379346223155702169641),(75,72846303856306410151280680),(76,8302034750498168823961),(77,3726625152293264719880),(78,106115288473640),(79,1736788),(80,7674638263315883761806),(81,41543263486129594965541750688483278981),(82,1638472),(84,1013431426489106636),(86,534845713204113624451470778421),(87,1490998),(102,1753174),(113,9798992004),(114,328778717394550801),(115,132506789158952),(117,123709689569481),(118,123709353992393),(125,14647097636781151133702),(138,132504104607784),(139,132506789388328),(141,132506789404712),(142,8892393620049025999012),(144,360328107062009881),(146,106115288719400),(148,106115287646248),(150,1071984270166769830),(151,7822122130718134927413),(160,247720521171632135),(164,869295894964773023),(166,5838921759),(172,127005338427432),(173,127005875298344),(174,1085473625350578329),(177,8560118009300832780328),(180,8560118009300832550952),(186,869299193969508392),(187,72844901872186523944132616),(190,123709756735696),(196,132504104656948),(198,423386198426509337),(200,126457260597391),(202,12953436212),(224,1013428127953821748),(230,12953428020),(236,16443416628),(253,106115691372716),(257,138550210428981),(260,12952436764),(266,2150098843603716459575852614696964),(281,138553566371993),(284,328791911802544145),(285,1085473625417703476),(288,29140078370836),(290,1013430327178862751),(297,609138438975003871658649239729),(299,1134990674685763605),(310,8892375604549393973412),(326,76171219038349435975893196),(335,138551418535964),(339,609136323133382041685091147919),(354,32039854998555396720312336),(355,56630956449865),(374,11953940565911451246596),(390,3800421132488487018521),(411,46732935602205),(428,12953436317),(438,50583239294995),(445,30240126918697),(447,391842306719981593),(448,3726571094802407170056),(458,51682885181459),(479,574473095154568256077478568134),(504,7181353014),(505,52894415615150368034553862),(517,1035941177416278150),(521,55529028624425),(524,7932969247040450379935),(531,8892402629996791210129),(536,50583239565332),(545,8892371098751414640836),(546,15053020595190753755202),(560,468429892288651341),(565,468430991934496847),(580,3136275284443231625238),(584,132506722107583),(588,7969961819877565210759),(599,959367336615452819),(618,1085494519158989007),(650,328785314934104084),(653,8191322758108935544991),(683,1085491219751674061),(690,76171219038349435975631020),(700,328789163828871193),(705,9076811514592278274198),(787,17282032914407886015162881710728724484),(794,200118431744044),(814,131407076245678),(833,8892375605650314944687),(845,32039670540121858879045636),(872,3800484189480675614761),(875,8523409190179820527769),(887,112160656171140),(908,132504104681649),(910,1085473625417900189),(912,1783483730447679532),(919,7969961819877565210772),(921,3252549),(930,14610298737421724516418),(972,548888),(1074,468429891147571241),(1083,262463237560086321248075939846),(1135,8523265057949247438998),(1136,46732935602201),(1142,34088551882774),(1152,3837377677628094578708),(1195,3691421732),(1222,8560320698775009263749),(1231,972878684850667541),(1247,9076770979995400183955),(1263,1085491219751690447),(1265,1013430327178879133),(1267,972878684850667653),(1295,869295895434616982),(1308,9113664467042368168069),(1312,1135032463845400645),(1343,3726625152843020312601),(1388,589329584920792349826102902918),(1439,8892393620598513279152),(1447,5704802357),(1449,1085491220154384529),(1463,9002984002601856114836),(1491,752158315597078536),(1513,8523251547150365376678),(1596,1013430876867526809),(1627,8301994201055266668677),(1635,55528894382121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1970206 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x2dbc27c80730151 0x5fc07280f10f16 0x1fbc3e8813d03a6 0x8ec26b851d0382) (w 0x20c003803b0102 0x7640318037014a 0x8401380150252 0x52008c0af0022)) (q (w 0x26fc097402182ea 0x277c39789e70816 0x1adc04881650932 0xec041871d011a) (w 0x352013c011002a 0x1b43c584c7052a 0x42c0e9818500ba 0x29400387d10fde))) (q (q (w 0x5401d80830e3a 0xe2401380370022 0x454092802103f6 0x27c0088083002a) (w 0xcd404880568043 0xa60468011002a 0x74c3e883f306b1 0x2c401540398276)) (q (w 0x146c35080470832 0x1fbc2c881cf0322 0x15428a81330072 0xfc400a800704ae) (w 0x44188808d0a02 0xdc04f8b4f0076 0xa601080a50052 0x4400a8335004d)))) (q (q (q (w 0x284252865c804f 0x1e2c3e884c7084e 0x95c28a81d703a6 0x1fbc36888c90c76) (w 0x84003803b119e 0x7ec1c380a5013e 0xa41c187190712 0xdc04180150022)) (q (w 0xbd40434021804e 0x45438c80091472 0x16c19a839d00fe 0xcd403580768013) (w 0x21da013c52b00b6 0x193c099814b133e 0x1fbc01380750a16 0x240fd838904fe))) (q (q (w 0x15fc066820307ce 0xcd40ae808b00d2 0x5401d87af0a56 0xc4404780a50106) (w 0x220c01084e50022 0x2600388cf11aa 0xa5c14a8049002d 0xe0c0fd8389022e)) (q (w 0x1e2c263839d0922 0x49438e87d10472 0x1e40204017822a 0xbb2014c51d13be) (w 0x30c2bc838103e2 0x1d1416280650e66 0x48422e846b088a 0x3341f382c7061a))))) (q (q (q (q (w 0x2400b80710052 0xec44188d5119e 0x2940418015000e 0x842728011011e) (w 0x440c480828013 0xd2004c0150012 0x342c584dd0132 0x4540448491097e)) (q (w 0x20c00a803b0236 0xa7a008c08d0012 0x5e1ce82cd066e 0x278c303826d0019) (w 0x104c3e881e91192 0x277c004833712ae 0x86003803b0106 0xdb4332855118f1))) (q (q (w 0x1c8410a825301f6 0x7c410c86070b5e 0x93c12688c903d6 0x1e2c1a3806f02ee) (w 0x8415f82df0e32 0x1acc46a8799002e 0x2bc1bd86050012 0x277c00880a5013e)) (q (w 0x20c0038233011a 0x5e01b803b002a 0x31e42b783370fa1 0x4cc2c1800d097e) (w 0x2bc00b837711da 0x2344ef80090d66 0xdc01d80830466 0x34200bc007013e)))) (q (q (q (w 0x25416b8295098e 0x279c46f8a1f0182 0x59424c86d70326 0x277c0088017066a) (w 0x540048083011a 0xec01b80070466 0x2bc1bb80ac8023 0x45404e80270112)) (q (w 0x22c2bf80070466 0x20c00a8029019a 0x164c00640178076 0x2e9c5e94021848a) (w 0x1c6465b82f500ba 0xcd41ce807f057e 0x18d42dd402780b6 0x219466383b50cfe))) (q (q (w 0xa3c08e88c903e6 0x9c0fd827f052e 0x53400088490ec2 0x5c30280210fde) (w 0xa42ab857f019a 0x1c11980110116 0x242e980a50106 0x601d8015006e)) (q (w 0x1c04f82570601 0x46171800102f6 0x56c1ce801902c5 0x1c0088849024a) (w 0x20c08a80090236 0x23840574011802a 0x10c200bc001013e 0x73c05f8b530aa2)))))) (q (q (q (q (q (w 0x220c01c87ef0b22 0x4cc0bd825711aa 0x75c00986748033 0x7ec3f787190c76) (w 0x16400c83890706 0x135424480170d06 0xf428a86070b5e 0x23404f82570022)) (q (w 0x2404180150076 0x1c00080a502f6 0x20c017801a8023 0x1c05280090ba6) (w 0xa4009c001019a 0x5e01d80830022 0x3fc3f781d30309 0x58c02e87d10292))) (q (q (w 0x4940ad80970e3a 0x46c08a80171092 0x40048083002a 0x1a0c1ac4017800e) (w 0x7cc46486070b5e 0x19c1ca83e90c4e 0x4fc2c4818d0fa2 0x242e9801506fe)) (q (w 0x212406680711106 0x4400080290026 0x5c302803b0106 0x28a00cc007014a) (w 0x1a74071832b0246 0x2e405b86970d3e 0x195411b82bd054e 0xe2435a84af06b2)))) (q (q (q (w 0x8c4c686ee8037 0x131c00586070b5e 0xc143c588c903d2 0x3fc11c8241010a) (w 0x2354441801b0fa2 0x179a005c8490052 0x181c2d7811d0cc6 0x93446481e90426)) (q (w 0x2c15f81770af2 0x212435a80190fde 0x181403880290026 0x1c01d8011002e) (w 0x2940048083002a 0x16bc2b240018002 0x7340ca86550086 0x5a2005c1150236))) (q (q (w 0x56456c812d009e 0x65424886910caa 0x45408d839d0016 0x2404180070252) (w 0x1a6a005c0150002 0x240404d846103ea 0x290453f814109da 0x235403886050202)) (q (w 0xbc00140119192 0x174c04180cd028a 0x18c01b80a50012 0xe00380150002) (w 0xa404f80110411 0x20c0c480af0006 0xdc01d800b000e 0x29400a800100c6))))) (q (q (q (q (w 0x18e42a4857c8023 0x1fbc0298675005a 0x1e2c0e98133098e 0x40401881850302) (w 0x181c0198209035e 0x27c03880090022 0x62405780030052 0xec00580070106)) (q (w 0x540008063006e 0xb340ca4003814a 0x5400080830006 0x16842ad80ea8003) (w 0x32001c5290b4a 0x17c0be85a708f6 0x128400640098a46 0x14a4076800302fa))) (q (q (w 0x19cc59f8009011a 0x130c00a80e7022a 0x401d800711b2 0x11d422180928013) (w 0x17c0be85a7001a 0x130c04685230096 0xec003800511b2 0x2400a80010822)) (q (w 0xa3430680928017 0x5f4010800d0942 0x14a4076800300fa 0x130c00280090016) (w 0x54003803b11b2 0x92001c0010822 0x2bc46c808d0096 0x104401d8007000a)))) (q (w 0x5400180630002 0xefc2d340058012 0x14306801d07fa 0x236404684c30a46) (w 0x1600080070076 0x3c294801f11b1 0x540008003000a 0x3b000e)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h44 h58 h59 h60 h63 h64 h80 h81 h94 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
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
  have u62 := (R u64 (R u63 (R u60 Z3265 60) 63) 64)
  have u56 := (R u64 (R u63 (R u60 Z3269 60) 63) 64)
  have u48 := (R u64 (R u63 (R u60 Z3270 60) 63) 64)
  have u32 := (R u64 (R u63 (R u60 Z3271 60) 63) 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1970206 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4022,(R u1 Z3 1),(R u1 Z3 1)⟩,Z922,Z1801,(R u60 Z2662 60)⟩,⟨⟨Z178,(R Z4096 u56 56),Z178,Z178⟩,(R u21 Z1077 21),Z1957,(R u57 Z2928 57)⟩,⟨Z472,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2170,Z3427⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1574 u32 32),(R u63 Z2394 63),Z3908⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4040,(R u1 Z43 1),(R u1 Z43 1)⟩,Z956,Z1845,Z2700⟩,⟨⟨Z287,Z4118,Z287,Z287⟩,(R u21 Z1133 21),(R u101 Z1998 101),(R u121 Z2944 121)⟩,⟨Z501,Z1388,Z2253,Z3521⟩,⟨Z656,(R u37 (R u1 Z1666 1) 37),(R (R Z2484 u80 80) u128 128),Z3930⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4058,(R u1 Z92 1),(R u1 Z92 1)⟩,Z990,(R u37 Z1879 37),Z2795⟩,⟨⟨(R Z352 u69 69),Z4141,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1188,Z2052,(R u121 Z3137 121)⟩,⟨Z520,(R Z1442 u124 124),(R u37 Z2296 37),Z3661⟩,⟨(R Z748 u143 143),Z1734,(R (R Z2567 u58 58) u178 178),Z3950⟩⟩,⟨⟨⟨Z150,(R (R Z4077 u32 32) u62 62),Z150,Z150⟩,Z1038,(R u37 Z1908 37),Z2888⟩,⟨(R u65 Z434 65),Z1235,(R u121 Z2109 121),Z3318⟩,⟨Z546,(R u94 Z1537 94),Z2361,Z3813⟩,⟨(R u21 (R u1 Z836 1) 21),Z1765,Z2630,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4026,(R u65 Z19 65),(R u65 Z19 65)⟩,Z927,Z1813,Z2676⟩,⟨⟨Z183,Z4104,Z183,Z183⟩,(R (R Z1102 u30 30) u150 150),(R u37 Z1961 37),(R u121 Z2932 121)⟩,⟨Z477,(R u94 Z1325 94),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3475⟩,⟨Z611,Z1585,(R u63 Z2401 63),Z3913⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4044,(R u65 Z63 65),(R u65 Z63 65)⟩,Z967,Z1853,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z298 u69 69),(R Z4124 u48 48),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1156 85),Z2011,(R u121 Z2979 121)⟩,⟨Z506,Z1392,Z2260,Z3559⟩,⟨(R Z665 u69 69),(R u101 (R u65 Z1692 65) 101),Z2488,Z3934⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4063 u62 62),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1011 u28 28) u148 148),(R u101 Z1890 101),Z2803⟩,⟨⟨(R Z377 u136 136),(R Z4146 u62 62),(R Z377 u136 136),(R Z377 u136 136)⟩,Z1215,Z2060,(R u94 Z3193 94)⟩,⟨Z528,(R u21 Z1461 21),(R u101 Z2311 101),Z3668⟩,⟨(R Z772 u80 80),Z1750,Z2589,Z3954⟩⟩,⟨⟨⟨Z157,Z4082,Z157,Z157⟩,(R u21 Z1046 21),(R u37 Z1913 37),Z2901⟩,⟨(R u65 Z447 65),(R u57 Z1248 57),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3323⟩,⟨Z554,(R u94 Z1541 94),Z2367,Z3854⟩,⟨Z883,Z1774,Z2643,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4030 u56 56),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z934 u81 81),Z1818,Z2683⟩,⟨⟨Z188,Z4108,Z188,Z188⟩,(R u85 Z1108 85),(R u37 Z1972 37),(R u121 Z2936 121)⟩,⟨Z488,Z1341,Z2217,Z3495⟩,⟨Z615,(R Z1603 u127 127),Z2415,Z3922⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4050 u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,Z971,Z1859,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z334,(R Z4129 u56 56),Z334,Z334⟩,(R u85 Z1166 85),Z2042,(R Z2998 u124 124)⟩,⟨Z511,Z1423,(R Z2270 u124 124),Z3632⟩,⟨Z680,Z1712,(R Z2537 u81 81),Z3940⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4068 u32 32),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1018,(R u101 Z1895 101),(R Z2829 u56 56)⟩,⟨⟨(R Z403 u80 80),(R Z4154 u56 56),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1219,(R u57 Z2074 57),(R u64 (R u63 Z3214 63) 64)⟩,⟨Z533,(R u94 (R u85 Z1481 85) 94),Z2329,Z3746⟩,⟨Z776,Z1754,Z2593,(R Z3959 u62 62)⟩⟩,⟨⟨⟨Z161,(R Z4086 u48 48),Z161,Z161⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1934 101),(R Z2909 u128 128)⟩,⟨Z459,(R u121 Z1268 121),Z2144,Z3351⟩,⟨Z558,(R u94 Z1546 94),Z2371,Z3896⟩,⟨Z897,Z1785,Z2647,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4036,(R u1 Z37 1),(R u1 Z37 1)⟩,Z944,(R (R Z1840 u44 44) u164 164),Z2692⟩,⟨⟨Z192,Z4114,Z192,Z192⟩,(R u85 Z1112 85),(R u101 Z1988 101),(R u121 Z2940 121)⟩,⟨Z497,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2221,Z3503⟩,⟨(R Z642 u5 5),Z1637,Z2463,Z3926⟩⟩,⟨⟨⟨Z87,Z4054,Z87,Z87⟩,Z982,Z1868,Z2791⟩,⟨⟨Z346,(R Z4135 u48 48),Z346,Z346⟩,(R u85 Z1170 85),Z2047,(R (R Z3050 u124 124) u127 127)⟩,⟨Z516,Z1431,Z2276,Z3644⟩,⟨(R u94 Z716 94),Z1727,(R (R Z2562 u58 58) u178 178),(R Z3946 u32 32)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4072 u32 32),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1033,(R u101 (R Z1904 u69 69) 101),Z2851⟩,⟨⟨(R u1 Z408 1),(R (R Z4163 u56 56) u62 62),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1225,(R u121 Z2096 121),(R u63 Z3227 63)⟩,⟨Z542,(R u94 Z1529 94),(R Z2354 u62 62),Z3769⟩,⟨Z788,Z1758,(R (R Z2616 u59 59) u179 179),(R Z3966 u32 32)⟩⟩,⟨⟨⟨Z174,Z4092,Z174,Z174⟩,(R u85 Z1066 85),(R u101 Z1938 101),(R u57 Z2924 57)⟩,⟨Z466,(R Z1282 u81 81),Z2166,Z3384⟩,⟨Z564,(R u63 Z1566 63),Z2375,(R Z3903 u32 32)⟩,⟨Z903,Z1797,(R u60 Z2655 60),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4023,(R u1 Z5 1),(R u1 Z5 1)⟩,Z923,Z1808,Z2663⟩,⟨⟨Z180,(R Z4099 u62 62),Z180,Z180⟩,(R u21 Z1080 21),Z1958,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z473,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2188,Z3446⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1580,Z2395,(R Z3909 u48 48)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4041 u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,Z957,Z1848,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z291,Z4119,Z291,Z291⟩,(R u21 Z1140 21),(R u101 Z1999 101),(R u121 Z2945 121)⟩,⟨Z503,Z1389,Z2254,Z3524⟩,⟨Z657,(R u37 (R u1 Z1672 1) 37),(R (R Z2485 u80 80) u128 128),(R Z3931 u48 48)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4059,(R u1 Z102 1),(R u1 Z102 1)⟩,Z992,(R u37 Z1885 37),Z2796⟩,⟨⟨Z373,Z4142,Z373,Z373⟩,Z1194,Z2054,(R u121 Z3138 121)⟩,⟨Z521,(R Z1444 u124 124),(R u101 Z2304 101),Z3663⟩,⟨Z763,Z1735,Z2577,Z3951⟩⟩,⟨⟨⟨Z151,Z4079,Z151,Z151⟩,Z1040,(R u37 Z1910 37),Z2889⟩,⟨(R u65 Z437 65),(R u57 Z1239 57),Z2112,Z3319⟩,⟨Z547,(R u94 Z1538 94),Z2362,Z3817⟩,⟨(R u21 (R u1 Z842 1) 21),Z1770,Z2639,(R Z3972 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4027,(R u65 Z21 65),(R u65 Z21 65)⟩,Z929,Z1814,Z2677⟩,⟨⟨Z184,(R Z4105 u48 48),Z184,Z184⟩,(R u94 (R u85 Z1104 85) 94),(R u37 Z1969 37),(R u121 Z2933 121)⟩,⟨Z478,(R u94 Z1326 94),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3488⟩,⟨(R Z612 u80 80),Z1587,Z2409,(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4045,(R u65 Z64 65),(R u65 Z64 65)⟩,Z968,Z1855,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z326 u5 5),Z4125,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1157 85),Z2018,(R u121 Z2980 121)⟩,⟨Z507,Z1393,Z2262,Z3560⟩,⟨(R Z668 u69 69),(R u101 (R u65 Z1698 65) 101),(R u57 Z2490 57),Z3935⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4065 u32 32),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1013 u28 28) u148 148),(R u101 Z1891 101),Z2804⟩,⟨⟨Z398,Z4149,Z398,Z398⟩,Z1216,Z2064,(R u94 Z3203 94)⟩,⟨Z530,(R u21 Z1467 21),(R u101 Z2313 101),Z3670⟩,⟨(R Z773 u80 80),Z1751,Z2590,Z3955⟩⟩,⟨⟨⟨Z158,Z4083,Z158,Z158⟩,(R u21 Z1050 21),(R u37 Z1914 37),(R Z2906 u128 128)⟩,⟨(R u65 Z449 65),(R u57 Z1251 57),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3325⟩,⟨Z555,(R u94 Z1542 94),Z2368,Z3866⟩,⟨Z894,Z1775,Z2644,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4032 u62 62),(R u65 Z32 65),(R u65 Z32 65)⟩,Z936,Z1819,Z2685⟩,⟨⟨Z189,Z4109,Z189,Z189⟩,(R u85 Z1109 85),(R u101 Z1985 101),(R u121 Z2937 121)⟩,⟨Z489,Z1355,Z2218,Z3496⟩,⟨(R Z616 u80 80),(R Z1605 u127 127),Z2417,Z3923⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4051,(R u65 Z69 65),(R u65 Z69 65)⟩,Z972,Z1865,Z2753⟩,⟨⟨Z335,(R Z4131 u62 62),Z335,Z335⟩,(R u85 Z1167 85),Z2043,(R u121 Z3039 121)⟩,⟨Z512,Z1425,(R Z2272 u124 124),Z3635⟩,⟨Z684,Z1723,Z2541,Z3943⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4069 u32 32),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1020,(R u101 Z1896 101),Z2838⟩,⟨⟨(R Z404 u80 80),(R Z4155 u56 56),(R Z404 u80 80),(R Z404 u80 80)⟩,Z1221,(R u57 Z2076 57),(R u64 (R u63 Z3220 63) 64)⟩,⟨Z538,(R u94 (R u85 Z1482 85) 94),Z2336,Z3749⟩,⟨Z778,Z1755,Z2594,Z3963⟩⟩,⟨⟨⟨Z163,Z4087,Z163,Z163⟩,(R u85 Z1060 85),(R u101 Z1935 101),(R Z2910 u128 128)⟩,⟨Z460,(R u121 Z1271 121),Z2158,Z3353⟩,⟨Z559,(R u94 Z1547 94),Z2372,Z3897⟩,⟨Z898,Z1788,(R u60 Z2649 60),(R Z3987 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4037,(R u1 Z38 1),(R u1 Z38 1)⟩,Z945,(R (R Z1842 u44 44) u164 164),(R Z2695 u124 124)⟩,⟨⟨Z193,(R Z4115 u48 48),Z193,Z193⟩,Z1129,(R u101 Z1995 101),(R u121 Z2941 121)⟩,⟨Z498,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2222,Z3505⟩,⟨(R Z644 u5 5),(R u94 Z1643 94),Z2472,Z3927⟩⟩,⟨⟨⟨Z88,Z4055,Z88,Z88⟩,(R Z983 u81 81),Z1869,Z2792⟩,⟨⟨(R Z347 u69 69),(R Z4136 u48 48),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1171 85),Z2048,Z3105⟩,⟨Z517,Z1432,(R u37 Z2278 37),Z3645⟩,⟨(R Z719 u80 80),Z1728,(R (R Z2563 u58 58) u178 178),Z3947⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4073 u32 32),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1035,Z1905,(R Z2856 u127 127)⟩,⟨(R u1 Z414 1),Z1226,(R u121 Z2100 121),(R u63 Z3231 63)⟩,⟨Z543,(R u94 Z1530 94),Z2356,Z3773⟩,⟨(R (R Z800 u32 32) u48 48),Z1760,(R (R Z2618 u59 59) u179 179),Z3968⟩⟩,⟨⟨⟨Z175,Z4093,Z175,Z175⟩,(R u85 Z1068 85),(R u101 Z1939 101),(R u57 Z2925 57)⟩,⟨Z469,Z1288,Z2167,Z3390⟩,⟨Z565,(R u63 Z1571 63),Z2379,Z3905⟩,⟨Z906,Z1798,(R u60 Z2656 60),(R Z4019 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4024,(R u1 Z9 1),(R u1 Z9 1)⟩,Z924,Z1809,(R u60 Z2667 60)⟩,⟨⟨Z181,(R Z4100 u62 62),Z181,Z181⟩,(R u21 Z1083 21),(R u37 Z1959 37),(R u121 Z2930 121)⟩,⟨Z474,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3449⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1582,(R u63 Z2399 63),Z3910⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4042,(R u1 Z45 1),(R u1 Z45 1)⟩,Z959,Z1849,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z296 u69 69),(R Z4120 u56 56),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1141 21),(R u101 Z2000 101),(R u121 Z2977 121)⟩,⟨Z504,Z1390,Z2256,Z3525⟩,⟨Z660,(R u37 (R u1 Z1677 1) 37),(R (R Z2486 u80 80) u128 128),Z3932⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4060,(R u1 Z103 1),(R u1 Z103 1)⟩,Z993,(R u37 (R Z1888 u5 5) 37),Z2797⟩,⟨⟨(R Z375 u136 136),Z4143,(R Z375 u136 136),(R Z375 u136 136)⟩,(R (R Z1206 u32 32) u56 56),Z2055,(R u121 Z3150 121)⟩,⟨Z522,(R Z1445 u124 124),(R u101 Z2307 101),Z3665⟩,⟨Z765,Z1737,Z2583,(R Z3952 u48 48)⟩⟩,⟨⟨⟨Z155,Z4080,Z155,Z155⟩,Z1041,(R u37 Z1911 37),Z2895⟩,⟨(R u65 Z440 65),(R u57 Z1242 57),Z2117,Z3321⟩,⟨Z548,(R u94 Z1539 94),Z2365,Z3823⟩,⟨(R u21 (R u1 Z847 1) 21),Z1771,Z2641,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4028,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z930 u81 81),Z1815,Z2679⟩,⟨⟨Z186,Z4106,Z186,Z186⟩,(R u85 Z1106 85),(R u37 Z1970 37),(R u121 Z2934 121)⟩,⟨Z479,(R u94 Z1331 94),Z2214,Z3489⟩,⟨(R Z613 u80 80),Z1591,Z2412,Z3918⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4046 u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,Z969,Z1857,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z331,Z4127,Z331,Z331⟩,(R u85 Z1158 85),(R (R Z2032 u48 48) u56 56),(R u121 Z2981 121)⟩,⟨Z508,Z1421,Z2264,Z3608⟩,⟨(R Z669 u69 69),(R u101 (R u65 Z1703 65) 101),Z2511,(R Z3936 u56 56)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4066 u32 32),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1014 u28 28) u148 148),(R u101 Z1892 101),Z2806⟩,⟨⟨(R Z400 u80 80),(R Z4150 u56 56),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1217,(R u57 Z2067 57),(R u94 Z3204 94)⟩,⟨Z531,(R (R Z1470 u30 30) u157 157),(R u101 Z2320 101),Z3689⟩,⟨(R Z774 u80 80),Z1752,Z2591,Z3956⟩⟩,⟨⟨⟨Z159,Z4084,Z159,Z159⟩,(R u21 Z1052 21),(R u101 Z1932 101),(R Z2907 u128 128)⟩,⟨(R u65 Z450 65),Z1256,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3327⟩,⟨Z556,(R u94 Z1544 94),Z2369,Z3868⟩,⟨Z895,Z1782,Z2645,(R Z3977 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4034,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z941,Z1822,Z2686⟩,⟨⟨Z190,(R Z4110 u56 56),Z190,Z190⟩,(R u94 (R u85 Z1110 85) 94),(R u101 Z1986 101),(R u121 Z2938 121)⟩,⟨Z492,Z1358,Z2219,Z3500⟩,⟨(R Z617 u80 80),(R u94 Z1633 94),Z2426,Z3924⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4052,(R u65 Z70 65),(R u65 Z70 65)⟩,Z979,Z1866,(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z336,(R Z4133 u48 48),Z336,Z336⟩,(R u85 Z1168 85),Z2045,(R u121 Z3040 121)⟩,⟨Z513,Z1426,(R Z2273 u124 124),Z3639⟩,⟨(R (R Z692 u30 30) u142 142),Z1724,Z2551,Z3944⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4070 u32 32) u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1027,(R u101 Z1898 101),Z2839⟩,⟨⟨(R Z405 u80 80),(R Z4158 u62 62),(R Z405 u80 80),(R Z405 u80 80)⟩,Z1222,(R u57 Z2080 57),(R u64 (R u63 Z3221 63) 64)⟩,⟨Z539,(R u85 Z1488 85),Z2347,Z3756⟩,⟨Z779,Z1756,Z2613,Z3964⟩⟩,⟨⟨⟨Z164,Z4088,Z164,Z164⟩,(R u85 Z1062 85),(R u101 Z1936 101),(R Z2911 u128 128)⟩,⟨Z462,(R u121 Z1274 121),Z2164,Z3359⟩,⟨Z560,(R u94 Z1551 94),Z2373,Z3901⟩,⟨Z899,Z1791,Z2650,(R Z4013 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4038,(R u1 Z39 1),(R u1 Z39 1)⟩,Z946,(R (R Z1843 u44 44) u164 164),(R Z2697 u124 124)⟩,⟨⟨(R Z272 u5 5),Z4116,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1130 21),(R u101 Z1996 101),(R u121 Z2942 121)⟩,⟨Z499,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2250,Z3506⟩,⟨Z645,(R (R Z1657 u80 80) u128 128),(R Z2482 u128 128),Z3928⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4056 u48 48),(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z985 u81 81),Z1870,Z2793⟩,⟨⟨(R Z348 u69 69),(R (R Z4137 u48 48) u56 56),(R Z348 u69 69),(R Z348 u69 69)⟩,Z1180,Z2049,(R u63 (R u57 Z3117 57) 63)⟩,⟨Z518,Z1434,(R u37 Z2284 37),Z3649⟩,⟨Z724,Z1729,(R (R Z2565 u58 58) u178 178),Z3948⟩⟩,⟨⟨⟨Z141,(R Z4074 u32 32),Z141,Z141⟩,Z1036,(R u37 Z1906 37),(R Z2858 u127 127)⟩,⟨(R u1 Z420 1),Z1227,(R u121 Z2102 121),(R (R u63 (R Z3237 u59 59) 63) u191 191)⟩,⟨Z544,(R u94 Z1533 94),Z2358,Z3774⟩,⟨(R (R Z801 u32 32) u48 48),Z1761,(R (R Z2619 u59 59) u179 179),Z3969⟩⟩,⟨⟨⟨Z176,Z4094,Z176,Z176⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1940 101),(R u57 Z2926 57)⟩,⟨Z470,Z1296,Z2168,Z3412⟩,⟨Z567,(R u63 Z1572 63),Z2380,Z3906⟩,⟨Z908,Z1799,Z2657,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4025 u48 48),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z925,Z1811,Z2674⟩,⟨⟨Z182,Z4103,Z182,Z182⟩,(R u21 Z1086 21),(R u37 Z1960 37),(R u121 Z2931 121)⟩,⟨Z475,Z1317,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3470⟩,⟨Z593,Z1584,Z2400,Z3912⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4043,(R u65 Z62 65),(R u65 Z62 65)⟩,Z962,Z1851,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z297 u69 69),(R Z4122 u62 62),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1142 21),Z2009,(R u121 Z2978 121)⟩,⟨Z505,Z1391,Z2258,Z3545⟩,⟨Z663,(R u37 (R u1 Z1678 1) 37),(R (R Z2487 u80 80) u128 128),Z3933⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4061 u56 56),(R u1 Z104 1),(R u1 Z104 1)⟩,Z995,(R u101 Z1889 101),Z2802⟩,⟨⟨(R Z376 u136 136),(R Z4144 u56 56),(R Z376 u136 136),(R Z376 u136 136)⟩,Z1213,Z2057,(R Z3155 u127 127)⟩,⟨Z525,Z1447,(R u101 Z2310 101),Z3666⟩,⟨(R Z771 u80 80),Z1749,Z2588,Z3953⟩⟩,⟨⟨⟨Z156,Z4081,Z156,Z156⟩,(R u21 Z1044 21),(R u37 Z1912 37),Z2897⟩,⟨(R u65 Z443 65),(R u57 Z1245 57),Z2135,Z3322⟩,⟨Z550,(R u94 Z1540 94),Z2366,Z3825⟩,⟨(R u21 (R u1 Z849 1) 21),Z1773,Z2642,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4029,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z932 u81 81),Z1817,Z2680⟩,⟨⟨Z187,Z4107,Z187,Z187⟩,(R u94 (R u85 Z1107 85) 94),(R u37 Z1971 37),(R u121 Z2935 121)⟩,⟨Z480,Z1338,Z2215,Z3491⟩,⟨(R Z614 u80 80),Z1596,Z2413,Z3919⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4048 u62 62),(R u65 Z67 65),(R u65 Z67 65)⟩,Z970,Z1858,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z332,Z4128,Z332,Z332⟩,(R u85 Z1159 85),(R (R Z2035 u48 48) u56 56),(R u121 Z2982 121)⟩,⟨Z510,Z1422,Z2267,Z3613⟩,⟨Z671,(R u101 (R u65 Z1704 65) 101),(R u121 Z2516 121),(R Z3938 u62 62)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4067 u32 32),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1015 u28 28) u148 148),(R u101 Z1894 101),(R u63 Z2824 63)⟩,⟨⟨(R Z401 u80 80),(R Z4152 u62 62),(R Z401 u80 80),(R Z401 u80 80)⟩,Z1218,(R u57 Z2070 57),(R Z3205 u128 128)⟩,⟨Z532,(R u94 (R u85 Z1475 85) 94),Z2325,Z3742⟩,⟨(R Z775 u80 80),Z1753,Z2592,(R Z3957 u56 56)⟩⟩,⟨⟨⟨Z160,(R Z4085 u48 48),Z160,Z160⟩,(R u21 Z1057 21),(R u101 Z1933 101),Z2908⟩,⟨Z455,(R u121 Z1265 121),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3328⟩,⟨Z557,(R u94 Z1545 94),Z2370,Z3895⟩,⟨Z896,Z1783,Z2646,(R Z3979 u62 62)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4035 u32 32),Z35,Z35⟩,Z943,(R (R Z1839 u44 44) u164 164),Z2689⟩,⟨⟨Z191,(R Z4112 u62 62),Z191,Z191⟩,(R u94 (R u85 Z1111 85) 94),(R u101 Z1987 101),(R u121 Z2939 121)⟩,⟨Z495,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2220,Z3501⟩,⟨(R Z640 u5 5),(R u94 Z1634 94),(R Z2434 u127 127),(R Z3925 u32 32)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4053,(R u65 Z71 65),(R u65 Z71 65)⟩,Z980,Z1867,Z2790⟩,⟨⟨Z343,(R Z4134 u48 48),Z343,Z343⟩,(R u85 Z1169 85),Z2046,(R u121 Z3041 121)⟩,⟨Z515,Z1428,(R Z2274 u124 124),Z3641⟩,⟨(R (R Z695 u30 30) u142 142),Z1726,Z2560,Z3945⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4071 u32 32),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1031,(R u101 Z1901 101),Z2842⟩,⟨⟨Z406,(R Z4159 u62 62),Z406,Z406⟩,Z1223,(R u121 Z2093 121),(R u63 Z3225 63)⟩,⟨Z541,(R u94 Z1527 94),(R (R Z2353 u48 48) u62 62),Z3765⟩,⟨Z782,Z1757,(R (R Z2615 u59 59) u179 179),Z3965⟩⟩,⟨⟨⟨Z172,Z4090,Z172,Z172⟩,(R u85 Z1064 85),(R u101 Z1937 101),(R u57 Z2923 57)⟩,⟨Z463,(R u121 Z1277 121),Z2165,Z3372⟩,⟨Z562,Z1553,Z2374,Z3902⟩,⟨Z901,Z1796,Z2651,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4039,(R u1 Z42 1),(R u1 Z42 1)⟩,Z954,(R (R Z1844 u44 44) u164 164),(R Z2698 u124 124)⟩,⟨⟨Z286,Z4117,Z286,Z286⟩,(R u21 Z1131 21),(R u101 Z1997 101),(R u121 Z2943 121)⟩,⟨Z500,(R (R Z1367 u59 59) u155 155),Z2251,Z3517⟩,⟨Z648,Z1659,(R Z2483 u80 80),Z3929⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4057,(R u1 Z91 1),(R u1 Z91 1)⟩,Z989,(R u37 Z1873 37),Z2794⟩,⟨⟨(R Z349 u69 69),(R (R Z4139 u48 48) u62 62),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1182,Z2051,(R u63 (R u57 Z3118 57) 63)⟩,⟨Z519,Z1437,(R u37 Z2287 37),Z3651⟩,⟨Z731,Z1732,(R (R Z2566 u58 58) u178 178),Z3949⟩⟩,⟨⟨⟨Z149,(R (R Z4075 u32 32) u56 56),Z149,Z149⟩,Z1037,(R u37 Z1907 37),Z2886⟩,⟨(R Z429 u137 137),Z1228,(R u121 Z2106 121),Z3317⟩,⟨Z545,(R u94 Z1536 94),Z2359,Z3810⟩,⟨(R (R Z802 u32 32) u48 48),Z1763,Z2627,Z3970⟩⟩,⟨⟨⟨Z177,(R Z4095 u56 56),Z177,Z177⟩,Z1076,(R u101 Z1941 101),(R u57 Z2927 57)⟩,⟨Z471,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2169,Z3424⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u63 Z1573 63),Z2382,Z3907⟩,⟨Z921,Z1800,(R u60 Z2661 60),Z4021⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
