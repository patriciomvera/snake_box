import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1969818 : Store4 := (node (node (node (node (node (lf 286725) (lf 103916265447589) (lf 106993846205060452603936802) (lf 14362001475)) (node (lf 46732801187861) (lf 106115691405471) (lf 16443416757) (lf 46732801187861)) (node (lf 837756402579759250) (lf 8486430125394151096454) (lf 3522871) (lf 837756402579759250)) (node (lf 88859811084653856798556166) (lf 9002984002601856041108) (lf 109961766567966) (lf 88859811084653856798556166))) (node (node (lf 13221666949) (lf 9076653869361651925158) (lf 6913040425) (lf 125357748158536)) (node (lf 7822122132367603810436) (lf 4362575905) (lf 8389369917) (lf 7822122132367603810436)) (node (lf 855771900802154638) (lf 745539) (lf 3539285) (lf 855771900802154638)) (node (lf 828759099802173576) (lf 123709622509769) (lf 16912449571) (lf 828759099802173576))) (node (node (lf 110511187370119) (lf 8254890043) (lf 139104127590573) (lf 14362214486)) (node (lf 100615582834823) (lf 1728707) (lf 1024065) (lf 100615582834823)) (node (lf 123708011454623) (lf 15906480269) (lf 3187075) (lf 123708011454623)) (node (lf 15906218149) (lf 53332555767837) (lf 12080144436) (lf 15906218149))) (node (node (lf 10134659219) (lf 139100906021045) (lf 2056439) (lf 1925232)) (node (lf 101715094462613) (lf 8412634141899923931268) (lf 3522841) (lf 101715094462613)) (node (lf 88255274378863047984037892) (lf 14430134419) (lf 126454038577176) (lf 88255274378863047984037892)) (node (lf 106114751733905) (lf 139103053652125) (lf 12214730806) (lf 106114751733905)))) (node (node (node (lf 1204357) (lf 9002857885867424759956) (lf 1099008066820260036) (lf 15301640259)) (node (lf 99516339626131) (lf 12953575607) (lf 16577781975) (lf 99516339626131)) (node (lf 88521223397525) (lf 40136939708425) (lf 3260741) (lf 88521223397525)) (node (lf 127005875314855) (lf 188022797295686) (lf 12080021539) (lf 127005875314855))) (node (node (lf 4764803079) (lf 9076653868811560468630) (lf 925797) (lf 138551887888456)) (node (lf 1237015) (lf 106115557105825) (lf 1139548161054703804) (lf 1237015)) (node (lf 18144022437905) (lf 1794253) (lf 3539287) (lf 18144022437905)) (node (lf 1433773) (lf 123709622493337) (lf 11274838056) (lf 1433773))) (node (node (lf 110511187370117) (lf 12685107355) (lf 16040911055) (lf 15772418144)) (node (lf 118209782145171) (lf 55531042021381) (lf 7584096321) (lf 118209782145171)) (node (lf 123708011454621) (lf 14027448463) (lf 3416479) (lf 123708011454621)) (node (lf 11879702695) (lf 123709890978005) (lf 117659824472116) (lf 11879702695))) (node (node (lf 10403111059) (lf 139101174472885) (lf 2056419) (lf 10403111059)) (node (lf 6789122479188201341064) (lf 47833655336967) (lf 3326245) (lf 6789122479188201341064)) (node (lf 99517145063557) (lf 186923151433796) (lf 10469269532) (lf 99517145063557)) (node (lf 3691405331) (lf 52232909938719) (lf 109964048269376) (lf 3691405331)))) (node (node (node (lf 1597587) (lf 1499191) (lf 1099008066820014244) (lf 1925187)) (node (lf 99516339658901) (lf 12819325111) (lf 13946297033705294348346) (lf 99516339658901)) (node (lf 8117288054694580748428) (lf 110514274869385) (lf 3162443) (lf 8117288054694580748428)) (node (lf 819750800968704134) (lf 972895731106496662) (lf 1597475) (lf 819750800968704134))) (node (node (lf 13355786375) (lf 106115288719513) (lf 925737) (lf 126458065109076)) (node (lf 47832447000599) (lf 869299194036617376) (lf 16846282943) (lf 47832447000599)) (node (lf 35736342732825) (lf 1053962173398220994) (lf 3318163) (lf 35736342732825)) (node (lf 128655344124076) (lf 1794139) (lf 117659019165736) (lf 128655344124076))) (node (node (lf 7379454313395251101828) (lf 1548349) (lf 1076488969238724782) (lf 15301697636)) (node (lf 118209782145159) (lf 125908377215173) (lf 3350935) (lf 118209782145159)) (node (lf 123708011454609) (lf 123709085556937) (lf 10200834072) (lf 123708011454609)) (node (lf 16040452263) (lf 123709890928845) (lf 12080472116) (lf 16040452263))) (node (node (lf 14161240211) (lf 139100905971885) (lf 1859763) (lf 14161240211)) (node (lf 7969822190145161576584) (lf 127007486189767) (lf 3326251) (lf 7969822190145161576584)) (node (lf 125906229502117) (lf 1531274456545656852) (lf 109961632350236) (lf 125906229502117)) (node (lf 12550856883) (lf 6510338141) (lf 125357211287616) (lf 12550856883)))) (node (node (node (lf 10000343173) (lf 1396149973036613654) (lf 1108016365720846502) (lf 16913031292)) (node (lf 99516339626117) (lf 12819226783) (lf 2056411) (lf 99516339626117)) (node (lf 52231030431767) (lf 936859236700815496) (lf 3342667) (lf 52231030431767)) (node (lf 101716705222823) (lf 1108003719927611542) (lf 15301640227) (lf 101716705222823))) (node (node (lf 13356032135) (lf 101716973658265) (lf 1941739) (lf 123159664394326)) (node (lf 47832446984199) (lf 581699) (lf 16779165886) (lf 47832446984199)) (node (lf 106113677910169) (lf 15906513101) (lf 3359091) (lf 106113677910169)) (node (lf 12685025453) (lf 14698569883) (lf 11275165736) (lf 12685025453))) (node (node (lf 927837191354310790) (lf 68723570810909) (lf 2056437) (lf 15772467302)) (node (lf 1253401) (lf 117111747289221) (lf 3490067) (lf 1253401)) (node (lf 319523) (lf 14430150867) (lf 10201096216) (lf 319523)) (node (lf 106114751783081) (lf 123709890863261) (lf 109963377180726) (lf 106114751783081))) (node (node (lf 29139004497941) (lf 1564735) (lf 16980549845) (lf 29139004497941)) (node (lf 120407194837147) (lf 127007083520135) (lf 3522869) (lf 120407194837147)) (node (lf 1026919682631049348) (lf 121510330671253) (lf 10603487262) (lf 1026919682631049348)) (node (lf 1387141674136125476) (lf 123709823844512) (lf 138551351017536) (lf 1387141674136125476))))) (node (node (node (node (lf 548869) (lf 101716973625493) (lf 15504023779) (lf 14362894422)) (node (lf 86321931657363) (lf 12953575611) (lf 2023655) (lf 86321931657363)) (node (lf 981871590655615122) (lf 8486466157489704943750) (lf 3277119) (lf 981871590655615122)) (node (lf 100617059377319) (lf 9003002017000365523092) (lf 10604118046) (lf 100617059377319))) (node (node (lf 13221798021) (lf 9076653869361651925142) (lf 925799) (lf 126457259802696)) (node (lf 7822230220957885309074) (lf 106115691421873) (lf 139105067180221) (lf 7822230220957885309074)) (node (lf 1318945) (lf 12175328519692063703106) (lf 3359063) (lf 1318945)) (node (lf 828759099802157192) (lf 123709622509721) (lf 98967321215016) (lf 828759099802157192))) (node (node (lf 110512261111943) (lf 4228341787) (lf 130307497500845) (lf 138552827412566)) (node (lf 118207768879239) (lf 1859779) (lf 925793) (lf 118207768879239)) (node (lf 106113677893785) (lf 6375989319) (lf 3219847) (lf 106113677893785)) (node (lf 15906349229) (lf 68725718556749) (lf 13087703092) (lf 15906349229))) (node (node (lf 10403094675) (lf 139100906021021) (lf 2023651) (lf 16912449648)) (node (lf 88520954912905) (lf 8412670172895966150788) (lf 3326235) (lf 88520954912905)) (node (lf 99517413531813) (lf 14698569875) (lf 15771828248) (lf 99517413531813)) (node (lf 864788446912544912) (lf 8265136760400524181660) (lf 138550679928886) (lf 864788446912544912)))) (node (node (node (lf 1597573) (lf 9002839869819446395028) (lf 1099008066820260004) (lf 15435874371)) (node (lf 117108525670547) (lf 106115691307167) (lf 16577781943) (lf 117108525670547)) (node (lf 103914654638235) (lf 4899512329) (lf 3342661) (lf 103914654638235)) (node (lf 127004935774343) (lf 188022797295638) (lf 12214255651) (lf 127004935774343))) (node (node (lf 4765048839) (lf 106115288719541) (lf 827465) (lf 117661971955796)) (node (lf 30238247673875) (lf 869299194305118384) (lf 1139548161054572732) (lf 30238247673875)) (node (lf 35736342749209) (lf 1695939) (lf 3178845) (lf 35736342749209)) (node (lf 1532077) (lf 119311307448473) (lf 13087604776) (lf 1532077))) (node (node (lf 110512261111941) (lf 12819325083) (lf 16040911023) (lf 15033303136)) (node (lf 100615985488007) (lf 97926681079912863791333380) (lf 3227907) (lf 100615985488007)) (node (lf 106113677861009) (lf 16040714439) (lf 3383707) (lf 106113677861009)) (node (lf 12819243183) (lf 139103322218715) (lf 123157382692916) (lf 12819243183))) (node (node (lf 12013723795) (lf 106115557073053) (lf 2056403) (lf 12013723795)) (node (lf 7969714099905612644488) (lf 56630687948871) (lf 3309863) (lf 7969714099905612644488)) (node (lf 125906229469349) (lf 186923151433748) (lf 92369446043676) (lf 125906229469349)) (node (lf 12282405043) (lf 52232641437727) (lf 116561118134336) (lf 12282405043)))) (node (node (node (lf 106662426886276) (lf 1396149973036711974) (lf 1892455) (lf 917571)) (node (lf 99516071190661) (lf 12819325087) (lf 2072827) (lf 99516071190661)) (node (lf 8117414157133615939732) (lf 114912455614601) (lf 3195211) (lf 8117414157133615939732)) (node (lf 1035923583082487942) (lf 1108004270019068054) (lf 14227767331) (lf 1035923583082487942))) (node (node (lf 11208351879) (lf 101717107875993) (lf 598057) (lf 15772319828)) (node (lf 47832446984211) (lf 869298094524989600) (lf 16779231470) (lf 47832446984211)) (node (lf 53328528777241) (lf 6241755205) (lf 3514795) (lf 53328528777241)) (node (lf 1417261) (lf 6376104027) (lf 123156577386536) (lf 1417261))) (node (node (lf 95117487743109) (lf 33539064504349) (lf 1007667) (lf 15301738596)) (node (lf 6715326495144419672198) (lf 117111478853765) (lf 3547567) (lf 6715326495144419672198)) (node (lf 7084274890716363292816) (lf 123709085524113) (lf 92369177608216) (lf 7084274890716363292816)) (node (lf 16040583343) (lf 139103322218709) (lf 12080513076) (lf 16040583343))) (node (node (lf 7748434236364146507923) (lf 139100905971869) (lf 1728691) (lf 7748434236364146507923)) (node (lf 7969822190145161560200) (lf 113812943986823) (lf 3375413) (lf 7969822190145161560200)) (node (lf 125906229436549) (lf 121510330785941) (lf 125354795368476) (lf 125906229436549)) (node (lf 12282388627) (lf 6510338081) (lf 126456722931776) (lf 12282388627)))) (node (node (node (lf 11074084997) (lf 105015777091751) (lf 1108012517094375590) (lf 116561655005256)) (node (lf 117108525670533) (lf 7084410014100092207262) (lf 2056379) (lf 117108525670533)) (node (lf 88521357615255) (lf 972888033719779464) (lf 3375445) (lf 88521357615255)) (node (lf 101716705222821) (lf 123709622509781) (lf 15435874339) (lf 101716705222821))) (node (node (lf 7305658333200028598407) (lf 106115288604825) (lf 1958123) (lf 125358687682646)) (node (lf 100615582834835) (lf 811075) (lf 16510730430) (lf 100615582834835)) (node (lf 123705863954585) (lf 14832738501) (lf 3391859) (lf 123705863954585)) (node (lf 15906250925) (lf 16846119067) (lf 11275206696) (lf 15906250925))) (node (node (lf 6493974569610265067656) (lf 106115557187765) (lf 2007267) (lf 15435956326)) (node (lf 1261025489527685140) (lf 125907840311429) (lf 3375385) (lf 1261025489527685140)) (node (lf 417827) (lf 14698586323) (lf 109961363914776) (lf 417827)) (node (lf 106114751783057) (lf 139103322218653) (lf 125356540198966) (lf 106114751783057))) (node (node (lf 46731190542357) (lf 35738356211743) (lf 16980549813) (lf 46731190542357)) (node (lf 102814874558611) (lf 127008023109831) (lf 3359031) (lf 102814874558611)) (node (lf 1368103) (lf 9003002018649834406084) (lf 92369580261406) (lf 1368103)) (node (lf 1387141674136125460) (lf 123709823778976) (lf 13422362691) (lf 1387141674136125460))))) (node (node (node (node (lf 9518817198302440767492) (lf 6936804533563976614036) (lf 1876069) (lf 15033172035)) (node (lf 99516071190675) (lf 106115691372719) (lf 2023639) (lf 99516071190675)) (node (lf 981886983818403986) (lf 1646665) (lf 3350935) (lf 981886983818403986)) (node (lf 127005338443943) (lf 9003002018649834291348) (lf 138549069316126) (lf 127005338443943))) (node (node (lf 7231862348606289805445) (lf 9076626847213796245654) (lf 843849) (lf 13422649416)) (node (lf 7822230220957683957892) (lf 106115691389089) (lf 139104127525053) (lf 7822230220957683957892)) (node (lf 18144022470681) (lf 1695949) (lf 3408215) (lf 18144022470681)) (node (lf 483363) (lf 119311441666201) (lf 100066832859176) (lf 483363))) (node (node (lf 84122371432581) (lf 8254906427) (lf 1067481769849749676) (lf 125359358771296)) (node (lf 118209782161559) (lf 1613893) (lf 925761) (lf 118209782161559)) (node (lf 123705863938201) (lf 14027448519) (lf 3277179) (lf 123705863938201)) (node (lf 15906218125) (lf 68725718556701) (lf 109963242962996) (lf 15906218125))) (node (node (lf 12013707411) (lf 106115557138605) (lf 2023635) (lf 12013707411)) (node (lf 119307817394325) (lf 1630279) (lf 3227941) (lf 119307817394325)) (node (lf 95119098552453) (lf 8043744303020015894674) (lf 10201464856) (lf 95119098552453)) (node (lf 1466419) (lf 9298154428528259072156) (lf 12885450816) (lf 1466419)))) (node (node (node (lf 1204359) (lf 9002857884217955877012) (lf 1062975421309026468) (lf 15436636262)) (node (lf 117110136283283) (lf 12953575599) (lf 16577650871) (lf 117110136283283)) (node (lf 121506572230805) (lf 114912455614661) (lf 3293511) (lf 121506572230805)) (node (lf 127005875364007) (lf 188022327394326) (lf 12885426211) (lf 127005875364007))) (node (node (lf 10134560903) (lf 101717107974313) (lf 827433) (lf 123159530176596)) (node (lf 30238650343447) (lf 869299194305118368) (lf 1139548160517701820) (lf 30238650343447)) (node (lf 53328528793625) (lf 1794255) (lf 3277149) (lf 53328528793625)) (node (lf 1532079) (lf 123709622395033) (lf 109962437656616) (lf 1532079))) (node (node (lf 110512261177481) (lf 12550824091) (lf 131407143362735) (lf 138553498501216)) (node (lf 118208171532423) (lf 117111747322053) (lf 3252619) (lf 118208171532423)) (node (lf 123705863905425) (lf 16040714383) (lf 9664593936) (lf 123705863905425)) (node (lf 16040468655) (lf 123709890977949) (lf 125356405981236) (lf 16040468655))) (node (node (lf 14161207443) (lf 139101174472877) (lf 2056371) (lf 14161207443)) (node (lf 7969822190145161576596) (lf 98531217785703672605851654) (lf 3244331) (lf 7969822190145161576596)) (node (lf 125905424130181) (lf 186922681532436) (lf 98966515908636) (lf 125905424130181)) (node (lf 12550840499) (lf 12913153249393756454942) (lf 117660629778496) (lf 12550840499)))) (node (node (node (lf 4630585349) (lf 1396149973036711958) (lf 6912794663) (lf 1597552)) (node (lf 117108257235077) (lf 12819292335) (lf 16980599003) (lf 117108257235077)) (node (lf 8117414157133615890572) (lf 972891882211819716) (lf 3244363) (lf 8117414157133615890572)) (node (lf 1384489) (lf 9076770979996205891734) (lf 14362001443) (lf 1384489))) (node (node (lf 11208417415) (lf 106115288703145) (lf 876643) (lf 14227996756)) (node (lf 47830836371463) (lf 1597507) (lf 137455464202430) (lf 47830836371463)) (node (lf 106113677910173) (lf 14027432133) (lf 3342691) (lf 106113677910173)) (node (lf 4094009381) (lf 8255152219) (lf 125355600674856) (lf 4094009381))) (node (node (lf 918828891648401540) (lf 35738221977629) (lf 203417839222834) (lf 138553766936676)) (node (lf 7895918115861830975622) (lf 125907571875973) (lf 3383707) (lf 7895918115861830975622)) (node (lf 8264866511433774596240) (lf 941365585509941392) (lf 98966247473176) (lf 8264866511433774596240)) (node (lf 16040452239) (lf 123709890928797) (lf 138550545711156) (lf 16040452239))) (node (node (lf 1220629) (lf 139100905906333) (lf 9224480056518695862450) (lf 1220629)) (node (lf 10404369013426501156891) (lf 127008023060679) (lf 3391797) (lf 10404369013426501156891)) (node (lf 810742502202318980) (lf 117112149942421) (lf 126454307012636) (lf 810742502202318980)) (node (lf 12550824083) (lf 123709890896033) (lf 15772155968) (lf 12550824083)))) (node (node (node (lf 13221568645) (lf 105015642841239) (lf 1108016365720617126) (lf 117661166649416)) (node (lf 117110136283269) (lf 1581121) (lf 2072701) (lf 117110136283269)) (node (lf 105014166282391) (lf 972891882211819656) (lf 3391829) (lf 105014166282391)) (node (lf 828759099802173604) (lf 119311441764553) (lf 1925155) (lf 828759099802173604))) (node (node (lf 1122313) (lf 833265998702641304) (lf 2056427) (lf 126458199326806)) (node (lf 118207768879251) (lf 1614019) (lf 1024113) (lf 118207768879251)) (node (lf 106113677910161) (lf 15906480325) (lf 3506547) (lf 106113677910161)) (node (lf 12684992677) (lf 1126020867820241050) (lf 138549740404776) (lf 12684992677))) (node (node (lf 7674638256168252833928) (lf 106115557187741) (lf 2007251) (lf 138553901154406)) (node (lf 1261021641035644936) (lf 125908377182341) (lf 3408153) (lf 1261021641035644936)) (node (lf 811043) (lf 14295916691) (lf 123155503644696) (lf 811043)) (node (lf 106114751766697) (lf 139103053717709) (lf 126456051843126) (lf 106114751766697))) (node (node (lf 46730922074117) (lf 11732417495893935505438) (lf 16443547861) (lf 46730922074117)) (node (lf 120407194820755) (lf 127008023044231) (lf 3408183) (lf 120407194820755)) (node (lf 30239724216359) (lf 8117540287063797563540) (lf 98966650126366) (lf 30239724216359)) (node (lf 1387137825643986964) (lf 123709555343520) (lf 14227767363) (lf 1387137825643986964))))) (node (node (node (node (lf 1106053) (lf 9002857885867424759972) (lf 6778560549) (lf 15033983072)) (node (lf 117108257235091) (lf 106115691372703) (lf 2023607) (lf 117108257235091)) (node (lf 981886983952621714) (lf 4899528773) (lf 3227973) (lf 981886983952621714)) (node (lf 100616656707719) (lf 1761367) (lf 11274616867) (lf 100616656707719))) (node (node (lf 1105927) (lf 9076653869361651826838) (lf 843817) (lf 13422690376)) (node (lf 7822230220957885309060) (lf 106115691323553) (lf 1139548161054703836) (lf 7822230220957885309060)) (node (lf 53328528793629) (lf 1679555) (lf 3490135) (lf 53328528793629)) (node (lf 10994736881380318609442) (lf 123709622493385) (lf 105564391079976) (lf 10994736881380318609442))) (node (node (lf 92919001325701) (lf 12819341499) (lf 1135037413930401964) (lf 126458870415456)) (node (lf 118208171532435) (lf 55531042054213) (lf 794689) (lf 118208171532435)) (node (lf 123705863938193) (lf 16040730831) (lf 3342715) (lf 123705863938193)) (node (lf 4228243495) (lf 105181121531399715726917660) (lf 116560312827956) (lf 4228243495))) (node (node (lf 14161191059) (lf 106115557138589) (lf 2023603) (lf 14161191059)) (node (lf 119309428007061) (lf 47834058006599) (lf 3260709) (lf 119309428007061)) (node (lf 125905692598437) (lf 1744981) (lf 138548666662936) (lf 125905692598437)) (node (lf 3691421747) (lf 53332690001951) (lf 13087801408) (lf 3691421747)))) (node (node (node (lf 1597575) (lf 9002857885867424645268) (lf 1099004218327990436) (lf 876611)) (node (lf 86321931657349) (lf 12953575583) (lf 2056315) (lf 86321931657349)) (node (lf 6936696433977169445004) (lf 119310502125765) (lf 3342663) (lf 6936696433977169445004)) (node (lf 127005875298439) (lf 1108004270019068102) (lf 548899) (lf 127005875298439))) (node (node (lf 11208302727) (lf 106115288719529) (lf 925769) (lf 125358553464916)) (node (lf 47830836387863) (lf 869299194305052832) (lf 1139544861982818492) (lf 47830836387863)) (node (lf 18143888220177) (lf 1794243) (lf 3211615) (lf 18143888220177)) (node (lf 1925295) (lf 977398781112287384) (lf 116559507521576) (lf 1925295))) (node (node (lf 110512261243017) (lf 9224227824150620029082) (lf 16040714415) (lf 126459138850916)) (node (lf 118209782210711) (lf 125907840344261) (lf 3326211) (lf 118209782210711)) (node (lf 123708011454617) (lf 123709085573321) (lf 85772107743256) (lf 123708011454617)) (node (lf 12819226791) (lf 139103053766869) (lf 126455917625396) (lf 12819226791))) (node (node (lf 12013756563) (lf 139101174472861) (lf 1859795) (lf 12013756563)) (node (lf 7969822186296669536392) (lf 118211393167559) (lf 3260715) (lf 7969822186296669536392)) (node (lf 99517413499013) (lf 1531274456545656852) (lf 10469531676) (lf 99517413499013)) (node (lf 12148170899) (lf 1843297) (lf 123158187999296) (lf 12148170899)))) (node (node (node (lf 4630814725) (lf 1396146124410372118) (lf 1108016365720846534) (lf 16912449603)) (node (lf 117110136316053) (lf 12819292319) (lf 16980598971) (lf 117110136316053)) (node (lf 52231030448159) (lf 7969930299079227113608) (lf 3260747) (lf 52231030448159)) (node (lf 2751782921) (lf 1108004270018969750) (lf 15033172003) (lf 2751782921))) (node (node (lf 13355901063) (lf 106115288703129) (lf 1007723) (lf 138552693194836)) (node (lf 47832447049751) (lf 565315) (lf 16779231422) (lf 47832447049751)) (node (lf 123705863954589) (lf 14832771277) (lf 3285391) (lf 123705863954589)) (node (lf 11879686309) (lf 14832853147) (lf 126455112319016) (lf 11879686309))) (node (node (lf 96217938927759) (lf 33538661785629) (lf 2023669) (lf 15435915366)) (node (lf 7896026205551422750854) (lf 125908377247941) (lf 3326217) (lf 7896026205551422750854)) (node (lf 303139) (lf 1008921229322190992) (lf 105563317338136) (lf 303139)) (node (lf 8781505959783715618958) (lf 139103322218701) (lf 12214362166) (lf 8781505959783715618958))) (node (node (lf 46730922074131) (lf 7084401006900703232156) (lf 16980549861) (lf 46730922074131)) (node (lf 102815008792731) (lf 118210990497927) (lf 3506485) (lf 102815008792731)) (node (lf 1026915284316102788) (lf 119311307415701) (lf 10469900316) (lf 1026915284316102788)) (node (lf 1482805) (lf 123709823844560) (lf 12885819456) (lf 1482805)))) (node (node (node (lf 11074183301) (lf 7010591510958326464662) (lf 843877) (lf 123158724870216)) (node (lf 6641530511650192507012) (lf 4362592317) (lf 8389615677) (lf 6641530511650192507012)) (node (lf 855771900802187406) (lf 972891882211803272) (lf 3490133) (lf 855771900802187406)) (node (lf 828755251310133384) (lf 119311441764505) (lf 917539) (lf 828755251310133384))) (node (node (lf 79791760605864921497911300) (lf 4228358203) (lf 139104127590605) (lf 15772336214)) (node (lf 118208171548823) (lf 1630403) (lf 1024097) (lf 118208171548823)) (node (lf 123705863954577) (lf 15906611405) (lf 3252619) (lf 123705863954577)) (node (lf 11611185293) (lf 1810525) (lf 105565196386356) (lf 11611185293))) (node (node (lf 10109040946669330530323) (lf 139101174472891) (lf 2007219) (lf 917611)) (node (lf 1261025489527668744) (lf 7822338331541218279556) (lf 3490073) (lf 1261025489527668744)) (node (lf 1351717) (lf 14698602707) (lf 125354526933016) (lf 1351717)) (node (lf 106114751766673) (lf 139103053717661) (lf 12214689846) (lf 106114751766673))) (node (node (lf 46732801155093) (lf 106115691405495) (lf 16443547829) (lf 46732801155093)) (node (lf 120409073901723) (lf 7896134315035445444742) (lf 3506487) (lf 120409073901723)) (node (lf 30239321546759) (lf 9003002018649834406036) (lf 10603749406) (lf 30239321546759)) (node (lf 1387141674136010772) (lf 1013430876934635680) (lf 14228676692) (lf 1387141674136010772))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1782248c4370921 0x89a2eec5dd0846 0x83a10fc21f08ce 0x88a102c20508be) (w 0x5a4102420f83d6 0x6fc08742278132 0xa340d8410f837a 0x116425641bf8506)) (q (w 0x1fc0fd44ad895e 0x8dc10444af83ce 0x12141c7466584ce 0x19a62a585228ccf) (w 0x136c335c54b09f5 0x1fc0f380db042a 0x103422d84108cdb 0x119c2388418881b))) (q (q (w 0x19be05880da8823 0x19c6232846b0965 0x19ce08480630201 0xdf233ac66909b5) (w 0x8521bec38508ba 0x19de05b838583ce 0x19e623c8493094d 0xe3233dc4850725)) (q (w 0x11941cb467d816e 0xe5e17783918722 0x19fe04e82d30701 0xa06140828b0361) (w 0xdfa145c4930955 0x152c28d4681812e 0x11ec14545238a46 0x148c1b6454b84d2)))) (q (q (q (w 0x135429c84548d07 0x1a160a083f88a73 0x1a1e24982710955 0x1a2630f83a50c71) (w 0x1a241d183ad0c39 0xee17b803a8d13 0x13ca345c28f096d 0x152428e468d8cd6)) (q (w 0x13ee27d82128a3b 0x106a26ac4d509e5 0x135427d468f85ea 0x123411144d583fa) (w 0x1a4617a839489f7 0x12a2349c2cd06f5 0x120434046958926 0x1a5e17b83908d03))) (q (q (w 0x6c234cc4670411 0xb341be469b83ba 0x1a7e0f381fc8d3b 0x171e23d84790b8d) (w 0x1a862e980970c69 0x12aa351c1ef0411 0xac2352c47b04d2 0x13c2353c139051e)) (q (w 0x1352278c1a709a2 0x121c11144d583ce 0x1aae14781208d53 0x58c356c1bf0555) (w 0x11ec25546af84d2 0x125c0d8427384e6 0xc6c19a831c8d63 0x1ad60db81b08d67))))) (q (q (q (q (w 0x13da35bc54909e9 0x157a35cc51f0a66 0x4a35dc5650852 0x60c10f46bd83e6) (w 0xa4614881b08d7f 0xfe228fc5330a3d 0x1b0e09d86c187a6 0x682362c4950779)) (q (w 0xf6c13946c78316 0xbe435e82248d93 0x68a35ec1890916 0x1aaa365c1dd02c6) (w 0x9bc15946ab8282 0xb4420746cd8286 0x1b4624984b28d9f 0x102420781c1088d))) (q (q (w 0x1b560e081a28da7 0x6c236bc4470376 0x7e236cc26104e2 0x14fc28a46db83ce) (w 0x1b7621f84088a2b 0x1b7e0fa849708e9 0x6c2370c1e70425 0x133a131c26304ea)) (q (w 0x7c423a427589a2 0x13462998526899f 0x224351452789fe 0x1b8e0f881b08d47) (w 0x1b961e0808106d5 0x642373c27f0559 0x6c20ccc1c90332 0x149c10b46e98936)))) (q (q (q (w 0x138626984e08dd7 0x122b6c07b0ad9 0x81a265c4cd0996 0x134c28044cd83d6) (w 0x1bb60c281b08a03 0x13e2377c07f0d3d 0x13b40d344d389a6 0x37e09180de89db)) (q (w 0x102a27cc25b0361 0xd8436f46f18886 0x13d42a484dc8dbf 0x6f60de820889eb) (w 0x15b2379c07f03f9 0x1104205456d80fe 0x1bde28e84dc8deb 0x2c433786750719))) (q (q (w 0x79c375838c8df3 0x10f437446eb8162 0xdac37b80da8dd3 0x55c0ad86f28df7) (w 0x1bf616283688de7 0x12d237fc27b0431 0x9e410c47018926 0x1c1616e840e8e07)) (q (w 0xe4a07cc0f90225 0x13c079470786b2 0x13e613284f88e13 0xe02385c68d03f5) (w 0x76c27c470d86b2 0x6fa387c2b1055a 0x1c4615682b303be 0x352389c3c506d5)))))) (q (q (q (q (q (w 0xe3a38ac009000e 0xd841ca471786be 0x81238cc48d0192 0x12da38dc2b3036e) (w 0x1c7e246871d8512 0x1c861c5852306d5 0x1c8e12e826b0361 0x892392c1490565)) (q (w 0x1062393c0370072 0x73c0c947298806 0x73e01780f08327 0x89411187270325) (w 0xe320c9c0c5072a 0xd441ff47278a46 0x3b2396c3d70e57 0xac2397c0f10032))) (q (q (w 0x99427c82810392 0xacc0ef82808e63 0x15c0eb4733855a 0x13e4398828103b6) (w 0xaca02bc73304ca 0xa2411041d78376 0xe6c3834281890e 0x1cc625e85648e0f)) (q (w 0x1ad239ac0350321 0x11c410346b58396 0x120c20d473788b6 0x1cee19f83fe8e73) (w 0x1cf622d84710415 0xffa39fc1cd0969 0x9d400247418672 0x10c42168652800b)))) (q (q (q (w 0x178405b858284eb 0xa4614a82908e87 0x12d43a2c1d10441 0x12d62438493052a) (w 0x82a107c48b041d 0xb440bb41bd837a 0xdfa0bbc20b0702 0x12f42e9474787a6)) (q (w 0x9b412f81b08e93 0x1d3604087128e97 0x1d3e3a581cd0e01 0x12da3a8c01d0701) (w 0x114c247821504f2 0xc8c28a850688a7 0x131433145078596 0x10c431345158982))) (q (q (w 0xa4c25b47538866 0x1d5e37481b10eab 0x12e625c84610975 0x12ee2bb87130cc5) (w 0x1142181c2bf0605 0xafc18044518876 0xbfe15f82fe8603 0xb8a1b2c2c106c9)) (q (w 0xaf416f42e3857a 0xb8615e82e085bf 0x11121cbc3a1072d 0x10e422344458872) (w 0x2460488664888f 0xb2a0c0c1590301 0xae417642cb856e 0x100621a840085db))))) (q (q (q (q (w 0x1a1a0b0c15702c1 0xe8434b466588f6 0x1b1e02186c68d0f 0x1b3a365c2350d95) (w 0x11dc37a46cf88fa 0x1c1623e87048deb 0x1b5a37fc0b70dfd 0x4f439944398872)) (q (w 0x1af615f86bc8daf 0x17a02bc13d00ad 0x13bc0d3405f89b2 0x13662888322834f) (w 0xc8a277c5130645 0x146419145118a2e 0x100629a84008647 0x1152289c53b08a9))) (q (q (w 0x151424844558a7a 0x12462a384908a2f 0x137a289c5490a25 0x14cc02f44df8a66) (w 0x13662a084d880bf 0x1392277c54309dd 0x14dc27344e58a7e 0x142629b850889cf)) (q (w 0x14420d3c537034d 0x14c428645118a6e 0x13a628284e88a1b 0x135a271c50509c5) (w 0xcac00944d78a0a 0xb0616080128657 0x4a15ec2bd0025 0xad400945058b22)))) (q (q (q (w 0xafe15f8012856b 0x4a161c2c30025 0xcbc0094327864e 0x14662d58012865f) (w 0x4a298c5ff0025 0x186400945338bce 0x14de30a80128a6b 0x4a29dc6030025)) (q (w 0x181c009453d8c1a 0x4e2e180128a7f 0xcc2008c0110661 0x3c198400b8016) (w 0xcc60ae8400801f 0x1aba151c2a30e9d 0x12340c94401846a 0x9ec05b82148327))) (q (q (w 0x150e245841a8a83 0x140410a45458312 0x15260e184aa8a8f 0x72c0f14591888a) (w 0x5ac0f7820a83c7 0x170e14886a88b57 0x174c2f081e70a81 0x7ac0b4820a8a83)) (q (w 0x10a42e645e788f6 0x10a42f045ff8ba6 0x10bc31045db8bb6 0x10a433146038852) (w 0x10a431a46078caa 0x10a432d460d8c5e 0x16442534615883e 0x124c1bd833d0b23))))))) (q (q (q (q (q (q (w 0x18661e984790cf2 0x9ec0f3870b0ced 0xa8c14682b08c43 0xa1415842a38e96) (w 0xa8e15182ac8c5f 0x111232ac01f040d 0x81c357c33f0382 0x118423384a90956)) (q (w 0x1cce28e836c8e17 0x12b425581bb0d61 0x1d3e24984b68d63 0x76e0ef81db0361) (w 0x2ae05581e90429 0x13323acc4850e9d 0xcfc222475b8456 0x1d7e05686fa8ebb))) (q (q (w 0x1d623b0c4970955 0x27415a4763851e 0xbbc3334765811a 0x3c00885328ecf) (w 0x5fc10b47698016 0x1db605682148ed7 0x140a3b7c0cd0d2d 0x69e11f827d034e)) (q (w 0x19fa13ec39d06fd 0xadc1b445038902 0x7ac11582088cff 0xd641ce83928ee3) (w 0x1dd614b874e8ee7 0x1dc623d82690ee1 0xaf213ec35904f9 0x17d43b447778046)))) (q (q (q (w 0x130c26385f68beb 0x1de623983928ed3 0xafa3bdc33f0d29 0x3c29d477d8022) (w 0x14ee31f80110016 0x7bc04681bd02ed 0xe520bbc5030902 0x34624682f701a2)) (q (w 0x15c38781d309f1 0x12ca02bc13d0dae 0x82a09ec43b087a 0x112c25c443b88da) (w 0x10f613284f9037e 0x18fe17782f70ef9 0x1984008800f0a6d 0x1df604682be8daf))) (q (q (w 0xc6a3bfc3590a05 0x6423c0c6b305c6 0x74620d841703a2 0x1e0e18e801d0629) (w 0x822171c2e30629 0x74c22846558caa 0x1e1e3ac86d10f0b 0xb023c4c02d062d)) (q (w 0x1ec389478b86c2 0x1e3e33f85fc8f1b 0x882170c33d05c1 0x1b41b247918306) (w 0x1e561a783fc8f27 0x1e5e024809301e5 0x1c6a3ccc4bd0b75 0xdf238dc1bf04ca))))) (q (q (q (q (w 0x121c151479b87a6 0x10a42dd42a38512 0x114079479d8b6a 0x1e8602082c08f3f) (w 0x3ca3d1c0b70715 0x103a3d2c0ed005a 0x50c15647a78e7a 0x1eae21785ba8f53)) (q (w 0xe523a2c1d30e89 0xf7c14547ad86b2 0xd428c47af84de 0x1ec6111822100c2) (w 0x12e425b87450dd1 0x12f42de47b38522 0xe9c168837a8f6b 0x1ee61a783f68f6f))) (q (q (w 0x84a3ddc3b306d5 0xe32109c15902b6 0x841bf47bd8162 0x7bc3bb47bf86f6) (w 0x36a3e0c2050412 0x18c15a47c380f2 0x1f1e15c87bc8f8b 0x1b943e4c6b903f5)) (q (w 0x130c30947cb8102 0x12e40ea81208f9b 0x1f1604a87c48f9f 0x184a3e8c23b0b51) (w 0xeb43e9c5fb085e 0xedc3ebc3f90fab 0xea434047d9829e 0x1f343ec86048d03)))) (q (q (q (w 0x1f6e25e86128fb3 0x9ce13987dd8c2e 0x146c1b6807b0ade 0x1f7e1db83bb056e) (w 0x9ce1db83bb04e5 0xa3c2bf81250ebd 0x1ec1e28485096e 0x1f8435286168fc3)) (q (w 0xedc1dd82730ade 0x1f7c33487c70c02 0x8d421e820484e7 0x16a4304860b02d6) (w 0x17ec219842b084a 0x1d94240837f074e 0xee430882730bfa 0xe9c2fd4273876e))) (q (q (w 0x1d4305837f084a 0x127c22981fb0906 0x149428084d30a26 0xae405887bd0a52) (w 0x34a21ec1e70576 0xfe433d814100d2 0x1a961db83b90736 0x115c28084530a25)) (q (w 0x1ef421e85290a4a 0xae435286010162 0x79c1db83b90576 0x1f642ac82730b82) (w 0x127c257443d8bae 0x148428d84d30a72 0x10f42fe807f06da 0x17040f382bb056e)))))) (q (q (q (q (q (w 0x175c3ec855904e6 0x18242148612887b 0x944255847708a7 0xdb429084d3095e) (w 0x27a352c2b700fe 0xdfc1bd80630042 0x18023efc3b70772 0x19a43ef839b0f7a)) (q (w 0x15bc03c81fb09e6 0x11e4255825104de 0x10f430b86a50bfa 0x79c1db83bb0572) (w 0x1f642ac82730b82 0xb4c1be42738bae 0x1f34302409b8136 0x184a139c273076f))) (q (q (w 0x10f62f283bb898a 0xae433e427384e6 0x112417884168d4b 0x10cc2d447d98906) (w 0x148c33f4047808e 0x2c15a45238d4a 0xb5418b467f8022 0xff41a481208d4b)) (q (w 0x2c15680e101ce 0x7ec12c861707ae 0x92c26985c103ce 0x15bc29080930492) (w 0xdbc15a8103020a 0x184403a8063021a 0x3860a783bf056e 0x39e2d484310c25)))) (q (q (q (w 0x53c156810d8476 0xdbe08282490496 0xdbe1b783db0fb9 0x1f4421987950bf5) (w 0x443ea814f01da 0x7ea3e8c0690c22 0x15bc12c87df8102 0x1f441eb83d90c2e)) (q (w 0x79c2fe852109a6 0x17f41df82b706d2 0x1f8623f85aa8fa3 0x15c21580510c12) (w 0x17ec30085230afe 0x3a407683ad0746 0x1a43e885c1046e 0x53c070836f0012))) (q (q (w 0xedc2fe83bf0c22 0x924133810480af 0x3a621685a881c3 0x3b41b7c3a9076d) (w 0x3b40a783b68a47 0x185a2bfc06906de 0x15a3e8c605097e 0x175c139843d06de)) (q (w 0x12402385fa86df 0xad406b813901e6 0x4e40814047870e 0xdbc02347e38286) (w 0x1f142bf87e30a46 0x9cc21e85d700ae 0x11e41ea87d0808f 0x7405f83810206))))) (q (q (q (q (w 0xd641cf80f30e5e 0xad43f180470c02 0x10f402b87c50afe 0x74200ec5d704e6) (w 0x182424482f50806 0x109c21685fb0c16 0x5d2023c5a90866 0x43400e40578382)) (q (w 0x9bc256401d887a 0x43602780ee8207 0xfe21b7c4890d21 0x1f5a291c14f0752) (w 0x115c145457f829e 0x10f42bf83b68d23 0x8d4102401d803a 0x1b241db457f82d6))) (q (q (w 0x11b40f681ef020a 0x9a423d8273041a 0xad40b480e88f8b 0x82411a80e88fa3) (w 0x11ec30487d100de 0xb441c0406f84d2 0x1bc2bf80e681d3 0x1be3ee82690f8a)) (q (w 0x8d432a847b0fb9 0x19a43de8601008e 0xdb4082851b049a 0xad407085fd0132) (w 0x1bc03a80630eca 0x156413982b70572 0x1eba037c5d7003a 0x1e0c17140e188f2)))) (q (q (q (w 0x124c13684a881cf 0x6fc082c44108ee 0x185c2498485096e 0x114c3088613097a) (w 0x1e43d7856e849b 0x79c25781fb0bfa 0x15bc1ed860484e7 0x94412b87cd0956)) (q (w 0x124423b84f104e6 0x9140e387db0c2e 0x134c2898215091e 0x2c429485250a02) (w 0x93430086eb0f7a 0xaec307858f0572 0x79c00e85590642 0x114c03785c10bae))) (q (q (w 0x1be24986c8803b 0x10f2126c5470a51 0x11e43a3401d803a 0xb8e0f3876c84e7) (w 0xfea1c0c2fb0ccd 0xf441be44538292 0xe3c01b8392891f 0xadc03f836c8923)) (q (w 0x12cc3c284b689e3 0x3a623e80e88a8f 0xadc03d86830f8d 0x100c0c587388b1f) (w 0x16a4304860f85f2 0x10c421485fb0c16 0x184c32ac42f0846 0x11ac255401d803a)))))))) (q (q (q (q (q (q (q (w 0x1b2623b84448d07 0xfe2375c7410959 0x79c2894741829e 0x1e160f381fa8a27) (w 0x1e3a3d7c3d507f1 0x44a3c7c3bf07aa 0x10f43e2c14904ce 0xdb427880750b82)) (q (w 0x14942b7851d0f1e 0x18042fe87bd0b1e 0xadc15c83a1074e 0x13c63e985d7003a) (w 0x13c627887d50ab1 0xb023c7c2d106f9 0xd8403947cd86ba 0x1ce05e808503de))) (q (q (w 0x19fe308800f0cfd 0x111a34bc0c30d2d 0x12f430b47d1838a 0x1f561a7831e8fa7) (w 0x1f7423483cb0779 0xd7c15a8173081e 0x19fc23f801d00e6 0x13c430986550faa)) (q (w 0xd8c241847480e7 0x5cc24a82b503de 0xc0c201840f0da6 0x184433f831b00e6) (w 0x184c32a87d508fe 0xd4418f407389e2 0x1792039c4f100e6 0xc0e1058237098a)))) (q (q (q (w 0x5ac3eac4310b51 0xad404281ef0606 0x195423f807305aa 0x13c3ea40738c26) (w 0x1f12039c61300e6 0x15bc2f2861707b6 0x175c2c784c5097a 0x1792181c613003a)) (q (w 0x11c26285ab046a 0x180423f8613001a 0x100c20740478606 0x5cc16a860b0607) (w 0x11fc32a82b50846 0x15643098047056b 0x19c33d404780e6 0x1ef415a860100c2))) (q (q (w 0x1d41b6851b0cd2 0x13c415b82b9008e 0x175c03985590c26 0x1ce32a8764808f) (w 0x1e6c1e8846f0da5 0xb44039837d01d2 0x184423f80470bfa 0x1822023c61309e2)) (q (w 0x11e30980470852 0x184c023842f0bf5 0x5842738516808f 0xc8400184290862) (w 0x6d424f86130007 0x14e434f81fb0482 0xdb4290851b09a6 0x79c15d82b700ea))))) (q (q (q (q (w 0xdb2039c5fd0b82 0xfe2120c2b70f92 0xc860a282b587b6 0x74089826f0fa5) (w 0x184c2eb804700e6 0x1f4a039c3bb0bca 0x1ce309807307b6 0x134c29c80030d3d)) (q (w 0x146c12c825304ae 0x2041b682410a42 0xe0f382bb056e 0xc2b7814900e5) (w 0x17f430983bb0bca 0xe02385c10bae 0xd6c023c4990779 0x9061a384b880e7))) (q (q (w 0xce412080730cfd 0xa2c0e181bf07ee 0x185c23c83d30cf2 0x184c26284bd0bca) (w 0xc278801d0c22 0xdec23584a68007 0x7623c83350672 0x111a039c14f07f9)) (q (w 0xd841b742538386 0xeee0af840c86df 0xe3a24fc0c30721 0xc1db44e78602) (w 0xede1af83928007 0x11bc20780570811 0x6240cf405788ba 0x185c0a782a289e3)))) (q (q (q (w 0x184426284bd0bca 0x10407842a38006 0x18122c7c0c10adf 0x8c430984c30546) (w 0x87a151c43d0006 0x11e41bd443d8512 0xf4c33c45ab87a6 0x8960c482248b83)) (q (w 0x14c22ebc04f01e1 0x18cc007800b0022 0xe4c17e878a8a63 0x81a2f2c4890722) (w 0x1a6a2fdc16b03da 0x122c11045fd83b2 0x181624184168c03 0x1072267c48b099d))) (q (q (w 0x100c2a2441d8906 0xf2c1af86c48c13 0xd3c1a8800e8c17 0x1094217865a8c23) (w 0x70c12381b08c2f 0x18d2319c4ab094e 0x1e403f857707be 0x198400586d68cab)) (q (w 0x1a6e09287c28cff 0x3ca362c4850e2d 0xe4236bc04f0756 0x1a4a3b2c0c50746) (w 0xd34228469387a2 0xefc39041d583aa 0xa143c8478b80ea 0x1dfe1ce877e8f23)))))) (q (q (q (q (q (w 0x167a3cdc4bd0b3d 0x13142cf47c38986 0x179a3eac58d0fa7 0x16822f3c22d0126) (w 0x72c0ce47d78f36 0x61c03480d48397 0x1ca60c6872881ab 0x161c3edc4310b3d)) (q (w 0x84c13c87588fbb 0x1f96239820a8fc7 0x14123f3c4290b3d 0x1416005800f0022) (w 0x16623f4c483096d 0x6140ce45998fce 0x5ac2fd81b10bfa 0x108c2c3859b046a))) (q (q (w 0x1674220859f0862 0x1f722cdc26908f6 0x12a4234840b02d6 0x1634134847b0b36) (w 0x85a2ccc5990fa6 0x5c437a459b8162 0x1fae24187008fbb 0x6723f6c7c30b2d)) (q (w 0x73420847ef82c6 0x1fc619e82de8823 0x1b5e0a780970dad 0x5da3f9c48303a1) (w 0x16643eb417786ba 0x11fc12d85fa8b33 0xe9434b47d7846a 0x10641a582fe8d2f)))) (q (q (q (w 0xbe420d47f58a8a 0xce420447f78316 0x56c0ac859a8ff3 0xb2c28485168b37) (w 0x694000859f085e 0xdb419983b50fce 0x1e6c03f800186d6 0x16240ae815b0a72)) (q (w 0xefc37e41a58b32 0x162c13c8212876b 0x162c14f86e08a2f 0x56411d82330b1a) (w 0x1632370c5990b12 0x94413c829f0f52 0x50c37385fc8dfb 0x1f54373c59d0d9a))) (q (q (w 0x1b8437e82130b16 0x1b9c28b82ac8427 0x228bc23b04de 0x53c28b85690102) (w 0x16642c487c30b2e 0x1f6c2c387d50b42 0x56c29c866b0f36 0x60d2855102ba)) (q (w 0xf6c1b580810ad1 0x5762cc8589077e 0x6961a081c50889 0x17f228bc3ad0e11) (w 0x8ec36682ad0496 0x57408987db0b0e 0x16740a187c30b2e 0x15a43e980750b1a))))) (q (q (q (q (w 0x7e42a8808104a2 0x427986f303fa 0x1e6c2d0815702b6 0x161a000c5990b12) (w 0x9442b487db0426 0x7f40fc85510102 0x16240ab815b0de6 0x148428084d30b32)) (q (w 0x63cd85a10002 0x1b0a089c3df0955 0x168426385970752 0x15e400085930f36) (w 0x56c0ac8217016e 0x84e1d486c082bb 0x5742c681390fda 0x56410b80b70af2))) (q (q (w 0x1684000859302b6 0x1d1a0aec5510f36 0x11e41d483d30d06 0x7e403a82510fda) (w 0x57427e86b70d3e 0x42c9815702b6 0x16642c4879b0b42 0xa443a7415d8aa2)) (q (w 0xa2c33c81c30497 0xf4c23c859d090e 0x16843e1859707bf 0x162c00085930f36) (w 0x122c394415d82ba 0x166c1ef858a8af3 0x9440fc84f30cd6 0x55c0ad83d30516)))) (q (q (q (w 0x1684000859308f2 0x5742cc85890f36 0x6ec22240018fda 0xf7e2ce850482bb) (w 0xf7a1b7c0bd06dd 0xff41e583d7068e 0x124c0a787410966 0x165c262858d090a)) (q (w 0x167c00085950986 0xf7c1d187ec87bf 0x44a1efc0010b2a 0x1bcc128859308f2) (w 0x16240ab815b03f2 0x1c7c2c641138b32 0x167c0008595098a 0x44a0fcc49302b7))) (q (q (w 0x162c24987e30d1a 0x1544000859503f2 0xf406f411387be 0x13540ad858a81bf) (w 0x1e40ac874f04f2 0xf7c2a881130ad2 0x12140ab85990b12 0x624980010b2a)) (q (w 0x1682089c3d70dd5 0x1562000c79b0002 0xaec19841578546 0x56e1a087d082b3) (w 0x1dba0fcc7c702ad 0xe941b742a38742 0xcc623e87b68577 0x17ea00ec3370039))))))) (q (q (q (q (q (q (w 0xe843dc434188fe 0xf7e22b870a86df 0x1eca26ac4850f0d 0x240534505890e) (w 0x843c040a38146 0x69408a40a78636 0x87425b41a5895a 0x1ae40ff421d88da)) (q (w 0x12a41df825106d6 0x121c3ba4551894e 0x15a633a838a8ab3 0x2c406e458781b6) (w 0x162e24987e88b13 0x1636249848708e9 0xfb20d2c3db0349 0x1df21f6c4ef0a5e))) (q (q (w 0xc3c1bf44ef813a 0x85a187c4ef0706 0x1e7a059c0b303d2 0x214076452f8126) (w 0x53c0794593817a 0x130c33145958752 0x166626186608b2f 0x180c329842b0c4d)) (q (w 0x167625f85968b37 0x764356459f84d2 0x25c1028163035e 0x16640d841af846e) (w 0x120410481ed035e 0x25c2cf820502c6 0x19240df41af846e 0x7b40b185fd0556)))) (q (q (q (w 0x25c2408209040a 0x6be0d78649046e 0x19342ccc4bd0c95 0x17f4356459f84d2) (w 0x82410281ed02c6 0x25c32484810b3e 0x6bc134859d046e 0x167e1ec83fa835f)) (q (w 0xa022d0c39b0b55 0xe422d5c22f0312 0xe422fdc0350072 0x1c5a018c02d0062) (w 0xbb2301c48905ea 0x1104253450f8a1e 0x400246758b22 0x132e00084ca800b))) (q (q (w 0x69a276c00109d9 0x62420c40018002 0x13c0d141a78806 0x1a3605885868d07) (w 0x44005800f0a7d 0x1c8c39246498c92 0x158421185648d5b 0x1aea360c58b0d73)) (q (w 0x158c36081bf020a 0x1b0624286d08ac7 0xd8424680c90725 0x17ec018803a8d87) (w 0x14c02d403b8186 0xaba02dc04503b6 0x1e5a0edc1c30376 0x2bc2c346e1846e))))) (q (q (q (q (w 0x1332373c12b0b0f 0xbf420d44cd845a 0x1b8a375c4890316 0x170e10f85c30306) (w 0x17e2371c2550fbd 0x892379c4c5097a 0xeac1be42258916 0x85237ec2d3012a)) (q (w 0x4f2384c1e70162 0x122c0d3413d8906 0x3c403080f2834f 0x196421186608e17) (w 0x1fc06e413d827a 0x198627080dc8cb3 0x1c5e02480950b29 0x6ba392c4df0d35))) (q (q (w 0x1428741af8dae 0x73e01a81ce8a1f 0x1b5e0108063057d 0x1efa2d0c3590b41) (w 0x1ca61e9847906b2 0x8823a3c1eb0441 0x1244273445f88be 0x139627284ec89cf)) (q (w 0xa5e2438297096d 0x4ec05f872f0bc9 0x9f623c827c817f 0x5fe276817f0995) (w 0xeba014c0290f79 0x132e1fd83f906a6 0x40a07ac24301e9 0xe94086410387b6)))) (q (q (q (w 0x90e1d285d6821b 0x192c2bb806f0a29 0x144429683c680df 0x1be262806e89db) (w 0x14542f085590b05 0x3d402f4511898a 0x2ac0f4812f0252 0x138c26b8005007e)) (q (w 0xb1c16480290646 0x19bc2c487bb0666 0x1ef41a1836b06da 0x692014c0b10716) (w 0xa3c2c5403f8292 0x54184850680bf 0x1eec1c680dd0686 0xdac1b683330716))) (q (q (w 0xfe137803e8157 0x15206ec7490ba9 0xebc1a783530016 0xfe40e2843f092a) (w 0x11dc25583fb022a 0x5241ed810304de 0x130c2dd4055827a 0x40e2b1856681eb)) (q (w 0x194c32d84030e71 0x8c41448222834b 0xb1e0c7841a83d3 0xb2621b84350a71) (w 0x7a2184c4770515 0xb9c16541e9890e 0x14ac29684d90a12 0x8a2173c333078e)))))) (q (q (q (q (q (w 0x8c407643c7890e 0xa4609e829089af 0x81202fc05f0b9d 0x121c12544d9846e) (w 0x124c25385e10882 0x1d3a125c13d08ee 0x1c72271c4870512 0x11a42044507890e)) (q (w 0x120c22586d08a13 0x53c38d82ac8a57 0x19fa296c13d046e 0x120c36885398892) (w 0x6fe09e81be8ac7 0x10020d8c13d0361 0x4f41314401827a 0x175e09e86d284c7))) (q (q (w 0x1c8a27cc13d09f1 0x4f435a46d3827a 0x1c7609e874a8d6b 0x1d5a36cc13d0db1) (w 0x4f43874723827a 0x2e09e800a8e1f 0x1ac2388c13d0e21 0x4f400746b1827a)) (q (w 0x4609e8010801f 0x18fa38dc13d0e35 0x4f4282463f827a 0x18ce09e86328a0b) (w 0x18422fec13d0bf9 0x4f43564611827a 0x16e09e805a8d5b 0x170a376c13d0dd9)))) (q (q (q (w 0x17c2df413d827a 0x754090405f8afa 0xd441fe41218972 0x17e02f85d48afb) (w 0xfdc25383510889 0x16fe23d84930cca 0x1b422e1c0110a69 0x1d2e24186658892)) (q (w 0x14f215ac3ad0569 0x158c0058011001e 0x16423abc3cb07ae 0x1cc42b3476f8672) (w 0x37603f80dc8e63 0xac415681d90da5 0x1dd60a4822f0512 0xacc3bec265037d))) (q (q (w 0x6fc15647878562 0x1e1c0ec81dd09f2 0xacc0ee81be8f0f 0x374398479b855a) (w 0x1e7e0df84b681bb 0x19da3d4c4bd0a69 0xfc2b647b38a02 0x17f201fc0750b96)) (q (w 0x814104840103da 0x17f23dbc47b04d2 0x4e4353879b04be 0x2c00885188273) (w 0x6fc2fe82b08a33 0x1e6c136825f0d4f 0x38c36584448f77 0x1edc34a879b067e))))) (q (q (q (q (w 0x8ec23d82690a96 0xcfe0a787ba81c7 0x4142fe81bf0555 0x8ec13480e30fae) (w 0xab413f85fc81c7 0x17f431746cb8566 0x97e365825f0e3a 0x352317c4570d31)) (q (w 0x7c412782210236 0x356243813d0362 0x170e005800f0b85 0x15762ae807f0b95) (w 0xe32037c4c700dd 0xa4c09042e985d2 0x48639181b10906 0x174a149c2990f9d))) (q (q (w 0x155214cc56500fe 0x153e2b6854f0102 0x17362e6807f0abd 0x48215ac1450569) (w 0x13142dd41218526 0x1a660a285768527 0x16ec31382330a2d 0x8d40a487868d97)) (q (w 0x11fc0b583028e47 0x97413586a68f87 0x2c4055426b8f36 0x2bc34d40298052) (w 0x2d605a82e88d37 0x16f42d284e30b4d 0x11fc0b584cc85d3 0x40e0818556899b)))) (q (q (q (w 0xaac0ec81dd01a9 0x138c2f040d58512 0x4f2353c59d0aaf 0x112c380413d8522) (w 0x5ac3d347018906 0x3dc2fe82ae8f4f 0x77415840f78da6 0x3c28c47c78512)) (q (w 0x1f3e13f81b08a33 0x15123e8c1eb0449 0x602112c22508e2 0x151429e4181838e) (w 0x15160c486008a7b 0x1d42a78055007d 0xfe2aa85cb06ce 0x68a02ac24f0361))) (q (q (w 0x15560b587d70bfa 0x163a2e5c2850f9d 0x1f400247cf875a 0xb0c29e400580ee) (w 0x14f635e82248587 0x9235ec1b502c1 0xccc27647d382b6 0x1f560b386f489db)) (q (w 0x19be1b686f70cdd 0x2aa37bc0750df5 0x13fc28e84df09a2 0x11040d847db89fa) (w 0x1bd637a81b08fbf 0x1bd23f1c2f9014d 0x72436c83410e6e 0x13c0e4c19f0346))))))))) (q (q (q (q (q (q (q (q (w 0x1fc420546f582d6 0x7260b581c88fcf 0x14a23f6c02b0a1d 0x4c433746618cc2) (w 0x843f8466f80f6 0x6c23f8c40f0816 0x82410281ed02c6 0x1e9c3f082bc8ff7)) (q (w 0xf341ec80108f4f 0x15fc39b87f08ffb 0xa6434c86ca8aff 0xb54206469980ea) (w 0xb543e986cb82da 0x147c055473782da 0x13cc27b866909be 0x1f4e05884af0157))) (q (q (w 0x1ffe22b8463081d 0xe2c10b83430fd9 0x71c00047ed871a 0x10f6117843c9003) (w 0x47a401c251095d 0x45c3d940f781ee 0xdac39086fb0a42 0x36a08fc0af00fe)) (q (w 0x2c437d47b38256 0xf41728318900b 0x1f4e03f87d28633 0x1e6a135c14904d5) (w 0xac2369c1430da6 0x50c369828d03b2 0x71c0da80008563 0x5c1734001842e)))) (q (q (q (w 0x7f41b6836b071a 0x1adc28e84d10dc6 0x79c10a84fd09fe 0x936126838a85cf) (w 0x1b4e1b684ed06d5 0xb9e1f4827b05cd 0x10fc1678509094d 0x124c06a450988ee)) (q (w 0x3da06ac22f04be 0x9bc15781d503b2 0x1d3c24184b9026a 0x4cc37d40f7851e) (w 0x1340d141358782 0x13742768732809b 0x1eca0eac0db0df6 0x134c401425f815e))) (q (q (w 0xe2c1df85290956 0x6fa276c07f0e42 0x1cce25b86e3820a 0x6fa330c6610715) (w 0x1b3434a82ad0376 0xdb20a1c26f0286 0x134c28e86ef080e 0x2c41c585290a4a)) (q (w 0x48c37c41bb80fe 0x94413c8415055a 0x2ac0fd8709042e 0x1fc05881e70fb6) (w 0xb540b9840e83f7 0x1e6e01a841a8d9b 0x76418183b50d61 0x66e23b82af0336))))) (q (q (q (q (w 0xed608281bf0e9d 0x120c2b284290abe 0x9d43ce455f8ac2 0x1e763a985ac8d63) (w 0x15ae2b584310aed 0x6823d9c1f10c01 0x120c1da48038bfa 0x892404c6b1100f)) (q (w 0x2a43a1838905ca 0xf9c28d87210cd2 0x160c04083c10dca 0x1912112c4c30aee) (w 0x8941c4c64b0852 0x4e415887bb029e 0x2dc12642258476 0x8ec19f864a849b))) (q (q (w 0x8964038224867f 0x202228dc44b0831 0x10c432d4225844a 0x191c261865a8c8b) (w 0x16dc11d87bb029e 0x8962af82250c8a 0x154e2a984310ac9 0x157e2e984310b45)) (q (w 0x1f542fe86ed0339 0x1b9620187d702d6 0x20242dbc6450b6d 0x38c40385fe8c8b) (w 0x1bd430a864e81c7 0x38c11d86230b9e 0x127411281030c8a 0x185c403859a81c7)))) (q (q (q (w 0x38e0718305044b 0x202616a816d0605 0x20439085070e85 0xf9c2bb85d30782) (w 0xcfc24982b10dea 0x4e431386530b06 0x107c2b285bb0476 0x109407184270846)) (q (w 0x6fc38040e381c6 0x194a136c71d04da 0x10b40ca85b7100e 0xf062138431067f) (w 0x1b343ee85cb0f61 0x122c115877103d6 0x16d42db85a50806 0x176a2d6c47b0b5a))) (q (q (w 0x1b9611a85dd0dca 0x6ec27684770ca5 0x1e2c3db41bb8162 0x174c276c2350a96) (w 0x3542f080b10376 0x3641c385bb0926 0x9ac0a4819a8377 0x17342ae85cf0dc6)) (q (w 0x66e06c807f0ada 0x157637786bd095d 0x13a42ae83090bfd 0xefc19982cb0a16) (w 0x1984390836d002a 0x1494269851d0336 0x2c41c584c30a52 0x6ec21186450852)))))) (q (q (q (q (q (w 0x66e2418732802b 0x3542ee88070bb5 0xe1c32280150597 0x560dd842301b2) (w 0x13b42da88070b6d 0xc2621484230162 0xc242d680d50dc9 0x108c06c8387002a)) (q (w 0x561e081bb0852 0xfe06c807f007d 0x7ea0ddc5130ba1 0xba4271841f047a) (w 0x16e42d486450b46 0x38c1e080d9093a 0xfc41f986fa83f7 0x2c41f3805f00fe))) (q (q (w 0x4a4265854c847b 0x160c33687570246 0x12cc34582790892 0x17fc24984830e9e) (w 0x2c411e864b0c2a 0x36424e838706ce 0x107c20280e3002a 0x3542ed41298852)) (q (w 0xe1c202812905d3 0x4a60fd80e301b2 0x160c07b81350aed 0xf9c11e84230532) (w 0x7ec00a80d9093a 0x1c2200ac0e30162 0x1f6c3e986ef0002 0x84400180b10156)))) (q (q (q (w 0x201c328400183ce 0x402f40ab8cae 0xefc34884b680bf 0x124c384811f04f2) (w 0x17fc0cd85ce81ef 0x1f6c02f849301ee 0x38c058849d0156 0x208fc2110006)) (q (w 0x197c2e987db01ee 0x5401f811f0846 0xe1c10880b10006 0xe1c165812901c6) (w 0x60fd80e301b2 0x1bda00ac4050d61 0x1eec3db83bf0246 0xba411a80b10a96))) (q (q (w 0x3641c38405002a 0x1b8c3f485b6802b 0x16ec2da84930846 0x48c03a8804807f) (w 0x1eec3db86e5077e 0xfc11a80d50a96 0x406c8387002a 0xa2000c0e30782)) (q (w 0x19a416484df0a3e 0x12bc27984f70cd6 0x108c2e9401583ce 0x5413680298b9e) (w 0x9bc2b682110006 0x177201fc25104d2 0xf0401f84e304da 0x193a000c0e30002))))) (q (q (q (q (w 0x15fa01fc6530846 0x3da06ac23502d6 0xc055805f0fb6 0x174c03f82110162) (w 0x1274217842b084a 0xe1c16580e30002 0x10cc2dd80e301b2 0x5202fc001085e)) (q (w 0x5603f82110006 0x174c02f82510aae 0x4217843301c6 0x9a406a865280bf) (w 0x10ac2dd805f08f6 0x41828433085e 0x10c42fb400186ce 0x2ae20381fe80bf))) (q (q (w 0x146a071c42f0bed 0x3de24181b10dda 0x17d408fc2cf0db9 0x3dc0fa847506c6) (w 0x202429987d50fb2 0x11dc30784830806 0x10a421185f10be6 0x38c2f484930bee)) (q (w 0x6000805f0b4e 0x154202fc0430fc5 0x142421f833b0776 0x4d624b87de8253) (w 0x66e21f83e1094d 0x12b20fac51d0da5 0x4d613184ab026a 0x4d20fdc76f094d)))) (q (q (q (w 0x112c2bc413587b6 0x1c41dc8364847b 0x7c4267824f00e3 0x9be1d0860284c7) (w 0x1f42164c39b0e51 0x8dc0d742cb845a 0xee1d2803a835f 0x1b32174c2350f6d)) (q (w 0x11dc0cd430988fe 0xae615c850e8337 0x1e1a1b1c2350aa9 0x8bc3e343b9846a) (w 0xf0611c86f48777 0x1cda158c23b0561 0x8ec09c43db8096 0x4d623b81348273))) (q (q (w 0x1e9a187c481061d 0x11fc06a43e188fe 0x876233821c81ab 0x16a0fcc1f90fd9) (w 0xe8c05f405b8296 0x1d3c2958632817f 0x4c437d83bf07e3 0xfce24980010162)) (q (w 0x1e4a203c13b0f29 0x574159441f8652 0x9ec126415d8952 0xd3c005424d83ce) (w 0x1b643fd427b86a2 0x108c21385ba8857 0x16cc218864a892f 0x160c218857a8967))))))) (q (q (q (q (q (q (w 0x1d4c3d5879c8997 0x19fc1e5824a89a7 0x16e4218865e8497 0x13b6263800089d3) (w 0x13ce2d284310bc1 0x88a284c3cb07f1 0xfc2111c46308e2 0x12cc262867f0796)) (q (w 0x124c24187d909da 0x16dc201811f0002 0x1ac423b84d3092e 0xa7c150866c823f) (w 0x2ac1b642a1802a 0x75435b851d04aa 0x2bc12f812b09ba 0x1f6c14f82148157))) (q (q (w 0x75623d842a8257 0x11ec36c87610361 0x138412f8510853f 0x185401f425f8a42) (w 0xfac1f480aa807f 0x10a432f85830dce 0x2ac26286528157 0xadc276849d0ab2)) (q (w 0x1aec108825f06da 0x12d431940ab8002 0x8b40f586010926 0xefc05585ff08f6) (w 0x8440c4825f06d6 0xfc00086bb023e 0x2c415085fe8157 0x120c1f9806e8543)))) (q (q (q (w 0x176c150847b0002 0x1aec08f81950156 0x17fa055c03f0002 0x2ac03f807b00de) (w 0x1d3a055c0010d76 0xe2428b814d03c6 0xa740bc801f098e 0x6840db848b0002)) (q (w 0x6242cd804f09e2 0x47c0558233007e 0x30415f82c282f3 0x5e416585e70176) (w 0x2ac01f8413023e 0x101c3ab83f88183 0x7d20bcc3ad0276 0xfac1f484fd04aa))) (q (q (w 0x160c2a0824d0c42 0xe24262865f02f2 0x104c24e85ff098e 0x3640ab859b007e) (w 0x406085db0156 0x15cc21485768183 0x1d2c3ab85be82af 0x13b41c483ad098a)) (q (w 0xfc20980010182 0xe22060c59b0156 0x15da0bcc001098e 0x5e41d684c50642) (w 0x166c00085ff0102 0x1faa0bcc0c10156 0x67c0d086b5039a 0x8e40ea81ad030a))))) (q (q (q (q (w 0x13c060807502f2 0x47c2cd803f0156 0x1314263864a8157 0xf1a0bcc0010183) (w 0x7c4267824b083e 0x1f5407b834b0522 0x100c30481a70312 0x67e249821108ee)) (q (w 0x97c2b282330d05 0xefc34a836b0372 0xa54319844102ce 0x11dc000874f0522) (w 0x189c24384930422 0x47c055819f0c2e 0x1a620d0c38706ce 0x67c30b81a10102))) (q (q (w 0xd9c1c384c50ba6 0x2ac08f81950002 0x1d542c141a182f2 0x15dc04082550c42) (w 0x1f5407b81ad026a 0x2ac08f84030906 0x17842e9849302f2 0x4d60d08001098a)) (q (w 0x79c3e980b10255 0x101c284867e8257 0x93209dc3ad0276 0x4ec3a1858305ce) (w 0x1274094812b0aca 0xfbc0558477080a 0x197c249800302f2 0x189c0d085e10ba6)))) (q (q (q (w 0x426281350c2e 0xa6415a85768253 0x185c31381290102 0x5e426285d3026a) (w 0x72c11041298002 0x1ffc252829f0306 0x8b40f5816b081a 0x189a095c4cd04e2)) (q (w 0x158209ac565009e 0x4d42118623009e 0x4ac162836d04be 0x4108822d0392) (w 0x185c09480ab023e 0x189c21186228257 0xd0411c85648277 0x178407b866f04c2))) (q (q (w 0x1f0c0cf87d5058a 0x47c1b383870806 0x304094806f0156 0xfb20bcc001098a) (w 0xbac19983b30dfe 0x1be43ed86fb082a 0x1774058866f0d1a 0x159403d81310256)) (q (w 0x185c32d86270782 0x1bc309865f02f2 0x101409484c5098e 0x6000811f0156) (w 0x1be1e783dd0a31 0xdf2055c26d0515 0x152433c411f803e 0x14c2094c4790926)))))) (q (q (q (q (q (w 0x1b3a095c3cb07ae 0x122c3fa41318806 0x7c411441798312 0xe9c3c741838522) (w 0x3c00882bc833f 0x3a0d0c2dd05ae 0x1daa0dbc335068e 0x90418f40b98172)) (q (w 0x40a0dcc6e305a2 0xd5a081c5650992 0xb440dc831f003a 0x111415386d4803b) (w 0x2ac34a83dd0e9e 0x7401f848304da 0x8ec3dd804f0296 0x11e426185f70b76))) (q (q (w 0x109c19f401d87de 0x7600e84c30bee 0x14da0dcc2250c4d 0x6e42fb41c9810e) (w 0x76263801d0986 0x2bc1f385690d35 0x95c40041b98aca 0x19ac3c28709042e)) (q (w 0x36c26e84db0d6e 0x72e03c80b103ce 0x160c0e585590bc1 0x15dc099865f0372) (w 0x4ce2b285f701c2 0x76263801d0986 0x6e606d84f50f09 0x72e23284730441)))) (q (q (q (w 0x2dc384872509fd 0x75614e8132839b 0x7541d586170c4d 0x166c1d5856483ab) (w 0x138c13c85e1039a 0x15dc2c188070e9e 0x73607081d50906 0x196c0998139092d)) (q (w 0x734147858b053a 0x763b4801d0986 0xba42dd8497067d 0x160a099c4c30ba6) (w 0x1d404b81030b0e 0x160c09383e70266 0x127407085d30aee 0x131c2fb84c3003a))) (q (q (w 0x10842dd41038986 0x9a420283df046a 0x125a093c4830cb6 0x194c08281b10fae) (w 0x120c227865b024e 0xf7433f874f0972 0xa3c2e9854b079e 0x8d40b18206820b)) (q (w 0x130c00e8104824f 0x131c26185f70206 0x6a40d5829a803b 0xb0404f83828207) (w 0x684008800b001e 0x84a082c479087e 0xa3425c4133829e 0x73600e83888273))))) (q (q (q (q (w 0x1d3c24184230c8d 0x3042f781cd0dc6 0x134a00ec01d0c96 0x4140e6c35b0662) (w 0x152c07085c10266 0x13142fa41d587a6 0x7540e681e38cfe 0xf4c2e086b1087e)) (q (w 0x109c32d41cd803a 0x4e20fac5bb03ab 0xa2c38e8139889e 0x7d2109c47907a6) (w 0x108c2f941f58e96 0x84c0fa84c5044b 0x7360e6801d0e96 0xf4c23c80ab007d))) (q (q (w 0x4ee30b813a83eb 0x4141ad83310156 0x3842a5813303ea 0x741e984790b82) (w 0x1ee2070c01d0426 0x12c3e64105874e 0xe9c18f86190086 0x16442cd81fb067a)) (q (w 0x170424983d308f2 0x1d2c082813a8267 0x92407b41f587a6 0x11c198813b0806) (w 0x10fc0fa81e306b6 0x170414581290266 0xf4c23c81cd01c2 0x114425c401d803a)))) (q (q (q (w 0x4a6030809e81c3 0x4ce1d3835107ed 0x400e84c30c69 0x736000801d0c5a) (w 0x2ae3a5812b0155 0x18d2095c4c50c69 0x18320f1c61b085e 0x18c20fac01d0002)) (q (w 0x4ac2f580ab0846 0x7340fa863508ee 0x1c0a00ec01d0002 0x2540e440ab82f6) (w 0x72628684ea8257 0x736021804b0a6d 0x7d62f0842f0bb1 0x84e19c83350811))) (q (q (w 0x8ce2ba84230aed 0x8e62b8842f0aed 0x17da125c00b0581 0x18c04f4225844a) (w 0x200c13f87b280c7 0x32e0658228849b 0x95623784650fed 0x1d1a065c18f0195)) (q (w 0x8b60c4822d0916 0x11ac12bc3a1071d 0xe3a12fc48d0e3e 0xe3a136c3590736) (w 0x46406d427188ba 0x5f40bf4117822e 0x2043e4874c8233 0x115c23185d68103)))))))) (q (q (q (q (q (q (q (w 0x924085810082fb 0x920bfc11b00d2 0x6ac0e281c10ce6 0x11141868313057e) (w 0x115c23b838f0922 0x46c0bf84ab095a 0xcb41aa402580d2 0xcc40fd41c18652)) (q (w 0xd6c1e584950382 0x131432041c188f2 0x1ffc0b9832e838b 0xa8c1c8830d076e) (w 0xa560e285ec8517 0xfdc00e81fb0516 0x3fc13b811b01fa 0x70c1fc8141026e))) (q (q (w 0x12541e584ab094e 0x4fc194832d06aa 0x3f61e583f707f2 0x7407e860b0529) (w 0x3f61e583f90282 0xef408d83930529 0x7407e845708ba 0xf2c1fc84950282)) (q (w 0x71401283b681fb 0x164422b845d077a 0x3fe24a80010652 0x12ac085860b0389) (w 0x424a80ff08ee 0xa741fb835302a6 0x3fe07e83cb07f2 0x19cc13b820101dd)))) (q (q (q (w 0x7ec33a8249081e 0x118c18683130956 0x941c9839108ae 0x1254194835f0c16) (w 0xfe40a283f701fa 0xa7407f81c50796 0x10a431d40258002 0x1904255847701ff)) (q (w 0x14ac31e410b892a 0x1904085871d0846 0x42e00083cb0bda 0x94085826f09a9) (w 0x341804025865a 0x9240bf81010722 0x12ac22b84e68217 0x414a410b8216))) (q (q (w 0x12b40d586c8826f 0x1a40bf81010956 0x4060858489076e 0x51c09b835f0c16) (w 0xcb4012835502a2 0xfe41fb84950652 0x402012c0fd0796 0xfe424a8329065a)) (q (w 0x182c1af80fd0796 0x4040a383548203 0xfdc1fc8329065a 0x7431541018796) (w 0x53409bc1c10217 0x941e583f707f2 0x984339413f8202 0xd6c13985c9077a))))) (q (q (q (q (w 0x42c1e58495003a 0x3f424a85c70956 0x9408083cb07f2 0x1efc03183bc81fb) (w 0x78c23c835b04e6 0x4dc0a380fd03ee 0xfe41fb8495027e 0x18e08080250796)) (q (w 0x5fc00e867b0c55 0xd4c0e083f9077a 0x12ac1fb8063004a 0x42a07ec4950796) (w 0xd4c0e080fd06be 0x941e583f700c6 0x3f423b860c81fb 0x9403183530382))) (q (q (w 0x1afa012c3cb07ee 0x115c22f4063845e 0xe84177838e81fb 0x42e1d087948203) (w 0xe3a09bc46f071d 0x1ca09fc2bf0582 0x115c13840738746 0x51e2428256828b)) (q (w 0x53622482fb0c09 0x1c120a8c28709f5 0xe3a0bfc1730e7a 0x1fea0e0c46708e6) (w 0x17220e2c23509f2 0xf6439541e3803a 0x9261e8872a83f7 0xfe212bc14107f9)))) (q (q (q (w 0xf241fc4271866e 0x9de1cd837a84e7 0xe8c3b184e301a5 0x130c25e86490a6a) (w 0x17d4242838f0732 0xcac15f832f098a 0x1ea2145c2c1064e 0xcac145853b003a)) (q (w 0x86214cc32f064e 0x1fe42eb429f8a4e 0x20612c80808543 0xa9e10484110ff5) (w 0xe42011c023023d 0x1e6c0e8411f8696 0xf441e4800a856b 0x7c42a240238046))) (q (q (w 0xade11781891006 0x7fe03c825903fd 0x1b2c18f83510871 0x2341bf42c385aa) (w 0x5d2165c48106ba 0xbbc005410f821e 0x1b7c37641758c7e 0x12243ea868f0026)) (q (w 0x11dc20188090dd6 0x4e2ff855f0052 0xff216ec2d7091d 0x5d41ca42e7823a) (w 0x334063813e85d3 0x1c04f40c78bca 0x4fe19b8354819b 0xbae24680cf0e0d)))))) (q (q (q (q (q (w 0xf92180c24107f9 0xe40cc4321866e 0x174a0ccc4170832 0x1b3a193c5c5085e) (w 0x19c4333432b82da 0xcce1a38345065f 0xed2009c01303c5 0x121439941e3890a)) (q (w 0xcfe02487a08673 0x33204ac0950ea1 0x1b5c1de40cd801a 0x11641de434186f6) (w 0xd5e24c8546868b 0x12dc31981d30da1 0xbd43c043938926 0xd840694395809e))) (q (q (w 0xe3e242838f0722 0xe6624582f9058d 0x8a21d9c29104c5 0x122c0c6857903a6) (w 0x8a412383b2876b 0x11fc0f584030916 0xd841ae846b0356 0x86c10443b380da)) (q (w 0x111a10dc1eb048e 0x804207840b067a 0x100c131820f04c2 0xd7423581ab08fe) (w 0xeca100c06d06c2 0x11fc03382010436 0x80437484748403 0x11fc245840303d6)))) (q (q (q (w 0x420d6c1ab035a 0x1fc423a87d90932 0x70c106808d00ce 0x5c4207840b067a) (w 0x100c245818d0362 0x8060d6847f03d6 0x83e11484b108e9 0x11fc0f5806100ce)) (q (w 0x122c20182010832 0x102c0e1820c80cf 0x6c20e1c47f02e2 0x6b403381c3047a) (w 0x6c2033c1eb0806 0x70c106844704c2 0x103c20587f105b6 0x63c15f81730612))) (q (q (w 0x122c20c84170af2 0x19c23f81eb0806 0x1c436c8054835b 0x1634249844b0522) (w 0x11fc0f584030fba 0xe6416f4055835a 0x175c20581730eee 0x11d41b28329088e)) (q (w 0x7ac201848b0dd2 0x15602a806708fe 0x843f883990579 0x100c0b881c3081e) (w 0x806033847f03d6 0xc2417f405580aa 0xed42a18037057e 0x100c02a818d089a))))) (q (q (q (q (w 0x1560d6806703d6 0x6b620787050579 0x105c0c782bf02e6 0x19c23f84030832) (w 0x14da10dc48b00aa 0x6b40b982638532 0xdd420741ad88fe 0xa4423a81710386)) (q (w 0x150c01b82290962 0x7ac20181ad031e 0x122c02a806708fe 0x19c0d640558436) (w 0xbf416341ad8806 0x984223421b8916 0x1ddc16d820d0816 0x11fc20182bd0042))) (q (q (w 0x5cc14585368453 0x8040d88229081e 0x7ac245841b031a 0x86c0d6806708fe) (w 0x111a0c6c40300aa 0x2c1af84750946 0x102c3f882db041a 0x80415f8173081e)) (q (w 0x19c23f81eb0916 0xbd4201821b035a 0x15602a818d05f6 0x32a033c4bd0c51) (w 0x5c43ad40cb8916 0x63623f85cb09f2 0x6b637985150bed 0x266044809904c5)))) (q (q (q (w 0x8f40b381830361 0x15da0c1c48b0606 0x18d433181eb8102 0x98c17c84d28403) (w 0x11f40d081828437 0x102c0b380f68453 0x60c107833d03e2 0x60e0d384030916)) (q (w 0x69e31a854f0975 0xd940c184770359 0xdc10d843d0452 0x98c007818f05fa) (w 0xbb40e481808307 0x11a424d80f68303 0x63e242870681ef 0x3820e4c22f0f21))) (q (q (w 0x12340e482890b56 0x72624b85b681c3 0x16a031c28500c5 0x994093405b8356) (w 0x4ce1e88132824f 0x1a4a0bfc09d02fd 0x126428341ab874e 0x546067815083e3)) (q (w 0x31a0c6c2850319 0xac0c040c78912 0x60602582c28057 0x1f5c13286ed0d71) (w 0x172c2fe87ee841f 0x86e0c4822d04fe 0x6242a2821d0879 0x9ac05242298512))))))) (q (q (q (q (q (q (w 0x1c9c3a640a586ce 0x17fc053815705ca 0x2940c0808f0c0e 0x3c438580f30152) (w 0x41b3804f0476 0x75a052c14f075a 0x10341a8844704a6 0x4010801f063e)) (q (w 0x7e1d6814f01e6 0x98c0e780370e71 0xeb4078870b003e 0x7243588403029e) (w 0x2ec3f9401f814a 0x860e486b10806 0x29e2de84310cc5 0x2040f381e909e5))) (q (q (w 0x3b404180650ad6 0x1ff42b54065814e 0xc4c0f3808107fe 0x2ec01084f305e2) (w 0x124020826300ca 0x7240a783ad003e 0x405280a70abe 0xffc186840c803f)) (q (w 0x1a4087811102b6 0x98c3fe86b10002 0x860e482f105f2 0x84075831307fd) (w 0xbe413180830ffa 0x7240a783ad05e2 0x13cc0f380810ad6 0x4053801f0462)))) (q (q (q (w 0x1fca010c0a50abe 0x1ac4032c403001a 0xf343a040838392 0x98c020831d0c22) (w 0x15ac1d680210106 0x8c427981e70102 0x157c00080a7003e 0x11643454021814a)) (q (w 0x35c1a885d702fa 0x23c16a80eb063e 0x8400480070092 0x13cc0f380810ad6) (w 0x100c053801f0462 0x29435881c90abe 0x53c1d68001070e 0x102439d85d6803f))) (q (q (w 0x98c38583110626 0x100c1d6800105f2 0x86358847f0392 0x1ac40e4805500c9) (w 0x98c0e787388083 0x72420180210082 0x98a010c3ad0d62 0xd8c385803f00be)) (q (w 0x1b84010804f0a2e 0xeb40a7801f046e 0x9ac050401f86ce 0x106a010c01f06ce) (w 0x84153862f08b6 0x62c363880304b6 0x10c1b1803f05f2 0x1bea010c23504c6))))) (q (q (q (q (w 0x48c03d8041878a 0x2c439183b902ae 0x181c01f821b0bb6 0x41f080438d76) (w 0x840068235003e 0x8d40008042809f 0x17e211865c8087 0x137428e878d0976)) (q (w 0x6142ee82330b12 0xf40ce8063041e 0x49c10385fd0362 0x11fc0b587d706c6) (w 0x1d403080890086 0x401081ef009e 0x10a010c235003e 0x7c010804b06c6))) (q (q (w 0xd9c13580a28043 0x1cc201ec021003e 0x6ec2ef40438002 0x174a027c437086a) (w 0x12f425085e10f0a 0x71c11f84e480c7 0x85400b821702c2 0x79c37787db036a)) (q (w 0x17542f180b1002a 0x13c1b6836b00c6 0xc00086b70a3a 0x5e1a1802a802b) (w 0x1c2410b87bd0716 0x178c21180b103ce 0x13f400085d50cc6 0x105400b402b8a4a)))) (q (q (q (w 0x1c2410b87bd0716 0x17842e980b103ce 0x13f4292802b097a 0x101403186068057) (w 0x1adc28e801506d6 0xf411780430056 0x7c182800100ea 0x5201ec021032a)) (q (w 0x18c2b38607080a 0x14741b586b70002 0x3740108195003e 0x56010801f0002) (w 0x1972021c7750a9d 0x69c11984230e9a 0x41b380290eea 0xafc03582808053))) (q (q (w 0x182429e81890732 0x1474014822f0806 0xa600f8021002a 0x181c389877502ad) (w 0x8400a80430052 0xa628e8001003e 0x13c415b81650b95 0xa402583db007e)) (q (w 0xf40008015045e 0x4f410e8504802b 0xeec06f81a28053 0xfc01481dd02ce) (w 0x8bc02182290d72 0x5426e8021003e 0xa401587308053 0x40ca8021002a)))))) (q (q (q (q (w 0x5a00ac01f060a 0x16243de838b032e 0x5e05884dd0a4a 0x147425784a106d5) (w 0x85c10a80170d6e 0x2c403f81e70fb6 0x43cc80a6802f 0x93c03884748043)) (q (w 0x66422581b10dd2 0xe1c13c82af0906 0x100c0e1814906ce 0x99c0f282090392) (w 0x1d428e878d0ad6 0x13cc00b855f08fe 0x405384050006 0xa635884e9092e))) (q (q (w 0x1ff40d880fb0f89 0x106417c82bf0896 0xae24187d9034a 0x2c4014821902f6) (w 0x10c428e878d0ad6 0x7940e183090042 0x5c2af81c90806 0x1ac4202800309e6)) (q (w 0x4053801f0aa6 0x5418284e9092e 0x9c0e8402980ea 0xb941a182b90906) (w 0x13fc26887bd0716 0x1ac40e48403092e 0x1dc03e84f30162 0xac0d98118807b)))) (q (q (q (w 0x140ac8455048a 0x7e405c817b09a2 0xf40148217042a 0x2c403a807d00ee) (w 0x10c428e878d0ad6 0x5c2af83090042 0x29c202800309e6 0x100c27484970002)) (q (w 0x7c2a986b10392 0xab2010c305002a 0x56c08a81bf0406 0xefc207840902e2) (w 0x841b6836b058a 0x1e342b5814904ce 0x11fc0e484030a3a 0xc27980170abe))) (q (q (w 0x29c00f8553080a 0xc1427484970002 0x45a010c0150d62 0x1aac15c84cb00fa) (w 0xcc0598219004e 0x112c0bd81910e6a 0xd0c25e8605034a 0x14943de838b05ca)) (q (w 0x2c401084fd09ba 0x29c24b830509e6 0x101400f85530002 0x5435881c90806) (w 0x43 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(1,1491011),(2,15089819494548301324294),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,139101711269940),(10,8301940162808613888085),(11,170158797800466775744603585863208195760153),(14,2072663),(15,8301940162807540146261),(16,8301940162809486303317),(17,8302007727800624390277),(18,139103322202328),(24,118761685328007),(29,968384431072067719),(31,1884388),(32,37782067953580825005703188),(35,120960977617050),(38,7416419876731041906833),(42,127008962437301),(43,8449559153044570308740),(45,7121222419309793493125),(47,138553901154417),(51,138551887798344),(55,9335047913926496157736),(57,1013428127618572441),(64,562996686222671901),(72,9002880402216092672153),(74,73752444949314401802985605),(76,99516339626118),(77,8117540287063193264261),(83,16912810108),(85,1396220899052937238),(90,1540278906215718919),(95,8523409190179820527769),(96,1835073),(99,1040450275608092804),(101,8523251546600273862791),(102,810733705035423879),(104,7969961829224622252167),(106,69218825493250814065942697),(112,7933027799333499977897),(113,12885499968),(115,68916741666351189388239046),(116,8449581680390569533588),(122,11275083816),(123,138004212842665),(124,66499000599473590939918484),(126,1103486374659940518),(127,125358687789142),(128,9076811512392852299977),(129,864796144030818462),(130,1013430876733300937),(133,1013428127551529120),(134,64987179224159199817810068),(137,9335065929974206136480),(143,1076479072627450006),(144,94568738709654),(148,6641530511650326749316),(149,959350843269759088),(152,1040457422299799716),(153,123709353992393),(154,761183661088899096),(155,1108010317400170694),(156,13893116079),(157,1884360),(159,995410430440046736),(161,9335151485721332916377),(162,134704671678662),(163,1013428127752855750),(166,127008761372879),(168,7932969247590541836447),(173,16913375373),(174,5132068673496402938026534823723168),(186,981902929958609095),(187,65289853477490068022427795),(188,69823804974946435258982534),(191,1031441425005715589),(193,571997517196726891597939228804),(198,1031430430359216309),(199,123709488275606),(201,4665489063924366747346849066451097),(205,1139548160047816861),(207,8449622216635707891860),(208,1031444175731146949),(213,9003024534998502449353),(214,2064576),(215,7859218305040390627481),(216,12483674284),(219,1076480171736342663),(220,18135916674775919785852948),(222,9002839869819446468756),(223,12953575596),(224,118761685827763),(226,9002880402215824334996),(228,1884328),(229,950363987329343654),(230,905316443633033328),(234,15435956265),(237,1067459227310989472),(241,139103590604993),(245,5755947162529157259314),(248,14698422455),(250,13423263798),(253,8302007723402242293917),(255,11363757328497979400217),(256,9298113862040040153138),(258,846777897163456660),(265,1099004218328096973),(271,855785096552431766),(273,1022421581367271574),(274,15436611648),(275,6936804533563372576901),(278,1040435979809628329),(284,13423050780),(288,14027448510),(289,64987179224159200287596694),(292,8302007727800557576352),(293,8043730788922128744582),(294,69822587354720234819076232),(297,138554371571901),(298,1040447525889581191),(299,1013428677374386335),(303,8302003217603390611639),(305,9798992004),(310,1108009217821417670),(311,1040455223679312073),(312,1013428677441593504),(313,1013430327178862752),(314,1867817),(315,73752777022235678772707524),(317,1013429776953188485),(318,9335043411426850447508),(320,869295895434641574),(329,11274821672),(330,14362869846),(331,16778715295),(332,80273342496881),(335,1544768760739840022),(336,9298258017367942111428),(337,1013428127148531847),(344,106114214764697),(346,74357461319984127709347991),(349,1040449724912705683),(350,108311694327940),(351,109411205955716),(352,116008275722372),(356,1139534415213011077),(357,990910679572979859),(366,8449622214436684669076),(368,1067478469435760772),(369,11437260579116945760281),(371,8302007725050838638743),(372,609132393755537921765214331030),(373,1013428127954034847),(384,1013428677307252896),(391,66498779337646440900370566),(396,936859236565573641),(400,9298154428528259113116),(401,15053020595190753755202),(403,13423247412),(405,8449626716386238996613),(407,130856380981446),(408,8449622216635707965641),(409,118761685917903),(412,1139548160047898817),(415,950370032562618505),(416,41543324320981725979971457691237392518),(418,1103502869683388570),(427,135255367049422),(433,1031430429688012936),(439,1013430876867518665),(446,990910679573102740),(448,1040450275608510671),(450,1396149973036736534),(452,15302656096),(455,65289927250954462923260038),(456,118761685827734),(457,139104731693276),(458,4685801184391377315352472852832388),(459,1013428127551529110),(475,1108005919353659542),(476,106115020169376),(496,69217792390001096586739844),(512,9334921795542730481829),(518,129757741613220),(526,130857387475110),(541,9261364504478491115668),(542,869295344739205270),(552,131407076245678),(553,1013430876397641885),(584,1108004270019068039),(591,972895730300821639),(599,11363577188362450542617),(604,1949886),(605,12544920962998016319508),(613,11275583518),(617,1638568),(618,139103657713870),(619,65289115526649130328965268),(620,7121289988698641997972),(623,3514649),(625,16980123831),(631,959376134184804486),(636,106115557138606),(640,3547447),(641,7969952822025367494789),(643,16778797239),(654,3416405),(657,1013430876733186201),(662,8301904131263621701780),(663,65288783476248604302254213),(666,1134987379439861884),(668,1076487319165960304),(671,1008886589873487968),(674,8523251547150365376681),(675,137455464136910),(677,139102986444981),(681,11275534360),(687,12080971828),(689,1139537713949147248),(695,65289410679057909309161607),(702,1013428677173125280),(709,16980435134),(711,65289410679070554162667655),(712,9335178535359596953804),(713,65289927187903518518485139),(714,68009936535594184767340680),(715,16912449633),(716,15033409632),(717,1867976),(718,2064481),(719,1013424279126278301),(720,1139534415213011140),(736,139104060448981),(737,1135026966690889852),(741,106115691372716),(754,1040450275608019076),(765,118761685573767),(766,106115355779241),(770,130857387704518),(771,16913301628),(772,1040457421293019305),(776,1013429776953188487),(791,1112492474403037332),(810,9335047858390890127381),(812,10330559516384411435016),(818,139104731586767),(819,118761685926086),(821,3383607),(822,25691961310803128658108438),(825,837758051981418645),(827,11437373172956055117855),(829,118761685926038),(830,1540278906014588959),(831,119860593524848),(832,8302025742199402438809),(834,1013430876934512799),(835,1013428127148458119),(836,977365238222078024),(837,137455463833759),(839,9076838540038265970854),(842,139104597409980),(843,118210990121095),(845,10330568523584068886553),(846,8117540287063462060180),(847,1387138925356941332),(848,689132664120836148),(849,9002857885867424587923),(850,69218973103236599478550661),(851,106110389067830),(852,855785096552530070),(854,8301904129064263073949),(855,130307430523045),(856,1867944),(857,972890232944377992),(859,3416373),(864,16980492503),(865,118761685704851),(866,120411020517574),(867,8523301086745796616327),(872,16980558062),(877,1387141674270367780),(880,65289410719601851297374341),(881,139103590424767),(884,16845750444),(888,9003042556543501705380),(894,990909029500002437),(899,1108009217821417622),(902,9002984003701568995476),(903,7121298997548305088657),(904,869298094524858513),(905,1531292598487195668),(906,963857191877664901),(907,68009936571627931669045381),(908,972895730301067411),(909,7121303501147932459156),(911,137453383458999),(918,9335065929974206242976),(919,7969822190145161576581),(920,16912678936),(927,1126035159524974767),(928,1013430876934512793),(929,819742001116930071),(930,9076874545743393079471),(932,12080619572),(933,16980435151),(935,16980558014),(937,1638441),(939,9335065932723051692134),(940,16980304062),(942,130307430523052),(943,27808430045344575414018068),(945,139102650900639),(946,1013428126947401881),(947,972895731106570441),(950,11437260579116744433689),(953,1108003720128962710),(954,1013416031312748701),(955,108312969494662),(956,1108004270018814102),(957,1139544860976062652),(958,106115691421877),(959,968391031363379333),(961,972891882211819653),(964,65289669010057028514799751),(970,1013428677307343008),(971,65289410679069454651039877),(975,137455463833772),(977,1540282755446136863),(978,7969822190145161560199),(982,9076770979996407218326),(983,1013428677709660317),(986,138549740314664),(991,9003002018649834406021),(992,73751743860435318383739014),(993,1040457421158785193),(997,3579051189256885518365),(999,68009493773203469805756551),(1003,1031430430090764457),(1004,127008761307337),(1008,8449437547607555735699),(1010,9002961468658854166676),(1011,604183958513321706073128992900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1969818,get4 s1969818 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1969818 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x137432c83190719 0x76c20440278a4a 0x50414b812108b2 0x100c05480af0996) (w 0xa614486b10392 0x147425d81490b3d 0xb3c1a88029004e 0x12f43ec81f10cfe)) (q (w 0x1fc2018001014e 0x1ac401080550abe 0x7c00a85530392 0x198a00ac001035a) (w 0x53c1d7401f80be 0x3400381828043 0xc94201860902f2 0x10bc31440278652))) (q (q (w 0xd9c11c82010102 0x18a421786628053 0x13043cf85f68057 0x10240b384590067) (w 0x3dc019403d881a 0x120c201803d0886 0x134c2cd813b0056 0x17a2019c001002a)) (q (w 0x5c2ad84c10562 0xa4019842f0c4a 0x10143e1832703ce 0xc000802b0826) (w 0x166c09d802703ea 0xe00a838709a6 0xfda00bc4bd0c4d 0xcd40d683fb0042)))) (q (q (q (w 0x41b380030676 0x160a001c387002a 0x1062010c581085e 0x9e24184b90156) (w 0x19dc19384f901a9 0x126425b82790053 0x9c224844b0cfe 0x14a428081ad097a)) (q (w 0x134c1b380b70f46 0x4ec241859b0806 0xc00080150056 0xdc21e81ac804f) (w 0xe1c304818902f2 0x126429c40338806 0x12f4147868b0972 0x7d40138021035a))) (q (q (w 0x120c2cd84d30066 0x400a802b0276 0xac42b240278006 0xf141918239000a) (w 0x14741b4836d0786 0x106c0bd821909fa 0x19f405a82e5060e 0x120c2cd840309a6)) (q (w 0x184c31381ad0276 0x401584bd0cbe 0x14a42808028800b 0x1d0c13c83eb000a) (w 0x1a2c25b81a90042 0xd9c1d884990f3e 0x4ec241859b09a6 0xac25e81ad004e))))) (q (q (q (q (w 0x161088001002a 0x843a1829f0cf9 0x9e414782e502f6 0x112425c86050832) (w 0x100c10880050cfe 0xc09d84830b36 0x401584bd035a 0xdc21e4003802a)) (q (w 0x7d4304818902f2 0x41c381ad0006 0x4ec2cd840309a6 0x2c1314003802a) (w 0x1f0c0b587e6800b 0x32a010c40308fe 0x9ec0634027850e 0xa613783a104ae))) (q (q (w 0x1a3a019c1450725 0x136201ec4890806 0x121424840438126 0x15613883fc809f) (w 0x194c2dd84210cb5 0x1360f0804c80bf 0xcc2031c3d50135 0x672032c35b0792)) (q (w 0x8d40b587d70bfa 0x1c62ce864c80d7 0x21429a40778006 0x126425b407d8126) (w 0x30c05e85348103 0x22611b81ac8107 0x23e1ad83c90d01 0x25c1be833507ed)))) (q (q (q (w 0xc02050c3d10752 0x25c0d6814f0e36 0x23c05085c30752 0x1f92044c0890c9a) (w 0x120404b80950036 0x2262cb8088811f 0x19340a784c50bf1 0x10ea04ac6630986)) (q (w 0xe942b740a188b2 0x164c29a40a38186 0xe9411b86e10146 0x22431b80770c86) (w 0x90409f40a5835a 0x1d04039852f0e36 0x20c03e81ad046e 0x190c03883a30186))) (q (q (w 0x22431b80a500ee 0x1cc048832080fb 0x11cc0d683a30e82 0x1f41db867b08ba) (w 0x190c24280710746 0x254044863700ee 0x1f6179831c80e3 0xdf2041c1890499)) (q (w 0xbbc070408985b2 0x24638f825f08da 0xc9a04ac32d06ad 0x4e3a485d50026) (w 0x1ee2bb807b0ac9 0x29632184bd0c81 0x4a055c3c90e81 0x162c31e40af89f2)))))) (q (q (q (q (q (w 0x1b8c07f40b38846 0x294059c6410166 0x9a400940a5852a 0x14d404687e0816b) (w 0x5fc03581a3005e 0x740b587d70bfa 0x1ae00e8607046a 0x9ca05bc359009d)) (q (w 0x120c04040b98736 0x2261e88088818f 0x32e32180770c6d 0xf3406ac7950cfd) (w 0x44c33f40d787b2 0x3761d080250216 0x37e2498339007d 0x18d2070c01d0c82))) (q (q (w 0x1d403f865504fa 0x254099817481d7 0xd64242864b028e 0x35c1fc40ed8b3a) (w 0x7ac1d0814901af 0x3b431a859d0c96 0x3b6070866303ce 0x4bc1fe83530a99)) (q (w 0x1e412c81b90246 0x5243d740b18162 0xe9c058857701ef 0x192c058c0150c6a) (w 0x198c07686410b3a 0x1d3a070c62701c2 0x136c335876d04f2 0x160c056812d01b6)))) (q (q (q (w 0x74320876301d6 0x120c0f386270b3a 0x1d5c01940eb81c2 0x1d2c32082f50742) (w 0x3b62418413003a 0x9542fd803d0d61 0xa41d08147071e 0xf606c821105ea)) (q (w 0x198c01e80b10c81 0x189c075864b01da 0x5431a403d81c2 0x2c61d083a70c82) (w 0xcba070c4850ee5 0x3ae33f8175023e 0x1f2a076c485076d 0x66c34a857704a2))) (q (q (w 0xbd401f8477087e 0x38431a849303ce 0x15941d280ed01d6 0x167400e8641007a) (w 0x15941d283910c4e 0x743208627007a 0xac402f40e18b3a 0xd642c8844907c6)) (q (w 0x1d9c0f1832f08ba 0xfbc36286b30cfe 0x124c00e8641074a 0xbbc2a340498092) (w 0x2f4131804905ea 0x121424980e10186 0x189c2ce801d0c82 0x19fa024c03d0aca))))) (q (q (q (q (w 0x1cc2428351012a 0x17e17a82ef0c96 0x18d412480ab01a9 0x53c02f8641002a) (w 0x2aa02fc64b075a 0x1b1432040ab875a 0xeb40558635002a 0xd4406a40ab8aca)) (q (w 0x53c00a864100e6 0x159402f80ab075a 0x92406a40e18c96 0x38431a80d58c96) (w 0x53c1d6805f0156 0xf42b280490c96 0xf4434e403d8c4e 0x164c05182628093))) (q (q (w 0x1e94131405f8f2e 0x18d435081af02ee 0x1e5c02f8641002a 0x4c11b814f075a) (w 0x140c1ad80d480bf 0x2ae001863507de 0x98c16583c901a9 0x4c00186350156)) (q (w 0x2ae313803d07de 0xf82070c10b0cfd 0x9bc0e4803f046a 0x372004c0e10012) (w 0x18433d40dd84d2 0x261b0857d0012 0x154014809507c9 0xc5a014c4850d0a)))) (q (q (q (w 0xd3c10687770036 0x5d433f81450382 0xf3407c405584c6 0x99c04c81fb00aa) (w 0x98c3bf80dd0052 0x3b400540298012 0xa4069857d072e 0x2ac320800904c6)) (q (w 0xf402f80130422 0x1ec02040098c4e 0x15942bb8125015a 0xa405b86348053) (w 0xa8c331858301ae 0xa602f801301ba 0x1061f7827301a9 0xa432080030c6a))) (q (q (w 0x26313803d0012 0x12dc1b982a50379 0x4cc33f81050f3e 0x1194235847306b6) (w 0x71435840298902 0xc5202ac48101d2 0x2341bc826305e6 0xf2433f813900aa)) (q (w 0x12040d5850307ea 0xa0c063803e80ab 0x98c00780470ce6 0xb2c082837f0662) (w 0x6ac281814100aa 0xa600980290902 0x11e03d87130aed 0xbd4019874b0ead))))))) (q (q (q (q (q (q (w 0x198c06f84130912 0x36c26e851d008e 0x18d400a807b0c82 0x5042c180ad0052) (w 0x159400481230292 0x2c4313803d00be 0x167432540098c4e 0x56320801d0012)) (q (w 0x2432587630b39 0x1f043864029802a 0x11ec2ce40338902 0x16ec19c8274808f) (w 0x4c2ce83b90926 0x54004864b007a 0x134200859c80ab 0x8d4004864b0c4e))) (q (q (w 0x93a026c03d0026 0x17e0d881bf0dd2 0x1b1c03dc363007d 0x11c35181cd04c6) (w 0x3640aa8267044e 0xfa04cc2350c96 0xd8c0d18169072a 0x159409a83a5035e)) (q (w 0x5400486270132 0x4c11a80550052 0x432026c04d007a 0x81a04cc085017a) (w 0x98a055c1ed008e 0x26611a80990d2e 0x11c0e2810900bd 0x2ac0b4809902aa)))) (q (q (q (w 0x17f40ee81e103da 0x8d402682a903b2 0x192c01e80130c4e 0x15401480150012) (w 0x9d40f1859c8053 0x1abc102403d8b76 0x11e13486950a96 0x192c00a80290079)) (q (w 0x192c35380098012 0xaec1b08192802b 0x90c397826303e6 0xa606283a50146) (w 0xeac2c7812b09ad 0x1f640118130807b 0x109c32d86b10806 0xc31a83a7032a))) (q (q (w 0xe401783168047 0xb401b8316805f 0xb44308802f043e 0x10b4329818d00ca) (w 0x654115817704c6 0xbe0018635074e 0xb4433f80570355 0x7c420187d908fa)) (q (w 0xbc213865b0d62 0x178400186350046 0x6418f4023832a 0xb4c1d083510112) (w 0x75417a825e805f 0x8e2f080230c82 0x61c13181f30d51 0xe6144822f043e))))) (q (q (q (q (w 0x1842a280e9007d 0xe9c11781f300da 0x190414480030c6a 0x1362dd80390122) (w 0xdfc1e486110639 0x1560018635074e 0x1dd4094822d00f5 0xdc07e81cb00aa)) (q (w 0x13413181cd030e 0x1904144822f01b2 0xde2dd80390122 0xc31a83a70081) (w 0x50406786410073 0xe60a080388083 0xe84246877902a1 0x8bc02080390c82))) (q (q (w 0x10611780828073 0x18d4111832b007d 0x190438a80030512 0x12c01c80410122) (w 0x8c2dd822f006e 0x98a011c5e101b2 0x18d401e87170176 0x1f3c01486410006)) (q (w 0x1592014c14f0462 0x178400a80290046 0xf92004c6270012 0xcb4177836f04da) (w 0xedc0ba4023864a 0x12341d080c90e32 0xde1d380488053 0x29a01cc14107f5)))) (q (q (q (w 0xf632180cb00d6 0x2ca01fc16f0085 0x7431c4041803a 0x112417d832e8087) (w 0x7bc046820c8093 0x10740db831c8097 0x30c131404d8636 0x15e22484b880ab)) (q (w 0x4a02ac0550bc9 0x2f42f240338066 0x1df4387405580aa 0x9ec3c1405f8e22) (w 0xd3c308824a80d7 0xd4026406d86a2 0x3c0024035805a 0xad41c840058022))) (q (q (w 0xd44002404d826e 0xccc173811e80f7 0x1b2041c4d50d82 0x194198831f06ba) (w 0x184403e408985a2 0x121404a407d800a 0x199c1a586d0811b 0x1bc1c94091890a)) (q (w 0x16c424283590122 0x1be3da801d08f2 0xe8417a825f0099 0x16c424284d30392) (w 0x13607a85b30006 0x1be026806f0b5d 0x16bc03783a709a5 0x16ec07a85b3009a)))))) (q (q (q (q (q (w 0x1be1e2875e809b 0x136149804d0b4d 0x4a04cc1ef0025 0xccc03940a3846e) (w 0x2ae0b18012814f 0x4a058c20b0025 0x99400940b38412 0x25e04b8012816f)) (q (w 0x27a05dc2050025 0x214009409f83ee 0x24e0498012810b 0x4a04ec09d0025) (w 0x120400940bd88f6 0x32623f8012818b 0x4a067c2350025 0x5ac00940d583da))) (q (q (w 0x3660b8801281af 0x4a06dc1730025 0x1c6c00940dd8a96 0x386187801281bf) (w 0x4a074c5930025 0x14b400940eb89de 0x3d61dc801281db 0x4a207cc62f0025)) (q (w 0x136400940fb83ee 0x3fe165801281fb 0x332010c0210025 0x1c400940cd83ee) (w 0x286050801280e3 0x4a047c08f0025 0x12c009403d807a 0xfe01f80128097)))) (q (q (q (w 0x4a023c0470025 0xddc08a401380be 0xe3c018807c80bf 0xd2c1928083004a) (w 0x1d6436083a109aa 0x1ee1a7807a80fb 0x232041c74508a1 0x2361fe807b04de)) (q (w 0x4161ac839d0ecd 0xc540668019057d 0x2240cf835d00da 0x66032833105a2) (w 0xd640d584590e3d 0x1c7c22c87be80db 0x34418280090532 0xa2044c3a106b2))) (q (q (w 0x1b0a014c08900da 0x54c1fc406d8742 0x18c37e83f706a6 0x98c01483a105d6) (w 0x1b41d0835901a2 0xbdc3c487ac8053 0x184017826280c7 0x6ac22b8063006e)) (q (w 0xe841a882cd06b2 0xd14005402f831e 0x1c1c07d811b0f7e 0xbc1ac83a10202) (w 0xe441a08010806f 0x1efc07d809f072e 0xd641d0845708c2 0xdc1fc4063805e))))) (q (q (q (q (w 0x34c1db82e8806f 0xd6424283a10922 0xeda014c02f0052 0x1841cb801100c6) (w 0xbc1d0800d01fe 0x115c3df8262801b 0xa415183590742 0xa8c0704061801a)) (q (w 0x18401b826d06b2 0x361d0800d0052 0xe84014c49104c5 0xde04386fd06b2) (w 0xdec15e80c30d0d 0x1bf4043803708ae 0xa201bc3590742 0x3404d808b090a))) (q (q (w 0x361ac83a1006e 0x12441be82d30579 0xd64006837f08ae 0x1a41de40298742) (w 0x4040148011076e 0x341bf845708b2 0x361ac83a1005e 0xf441e481050021)) (q (w 0x242fb4011801a 0x2c15f81468013 0xf440088105001e 0x2e1ac800d0792) (w 0x361e583d702e9 0x12000c00100ed 0xe84085872d004a 0x115c23380b0801f)))) (q (q (q (w 0x4e05180128023 0xa603983370e81 0x6fc0d8873f0555 0xde25f8598805f) (w 0xe84012807b07ed 0x18e11d804c80c3 0x12aa034c4890cc9 0x17da036c4a90eba)) (q (w 0xcb41f140778672 0xc40774087864a 0xe7c04b80a30186 0x11e05e80468113) (w 0x3f2045c59900e1 0x22c05a804701b6 0x12da04dc0930146 0x6c050801101be))) (q (q (w 0x26c0a783a301e6 0x4605280a30126 0x28c0a780e904c5 0x2d4059401b8746) (w 0x264045809b817a 0x6c051853f010a 0x202008c0a50022 0x1dec06e401b890a)) (q (w 0x191a040c0bd016a 0xbdc17e861f084a 0x2160528011093e 0x192a045c4bd00e1) (w 0x2160428689085e 0x3c204cc0d70099 0x2140a783a30062 0x29405180110186)))))))) (q (q (q (q (q (q (w 0xfa018c4bf0023 0x224019403f816e 0x2160518097073e 0x57401f80e500a9) (w 0x1d6419c81bf008e 0x50c0438005012a 0x121406e84930102 0x1c405e80b5010a)) (q (w 0xfbc05280a30062 0x12fc03840118022 0x116423680b28063 0x12f4018864a807f) (w 0x28c04d807101da 0xfc07c802e8063 0xbe01880d50146 0x11c018c03700e1))) (q (q (w 0x3b4051802f01b2 0x74038402f81fa 0x2405a808a806f 0xfe017829d060a) (w 0x18d2009c14f0025 0x2d40388047897a 0x1e940284071805e 0x28c2ca83a9011e)) (q (w 0xc0384051829e 0xfc00980510022 0xc2009c14f01ea 0x4e009802f016a) (w 0xbe00884bd006d 0x13409d80210b35 0x25c04983050866 0x12f400040218026)))) (q (q (q (w 0x4400180150022 0xbc35040018042 0x162000c0130002 0x77c02d805d0692) (w 0x46022814b0352 0x12a009c3a3014d 0xe840464015818a 0xa61d180288043)) (q (w 0x6a003c0070021 0xe9c00c4011837e 0x6e0ee804c8033 0x132017c0ab0099) (w 0x33c0264031845e 0xfe0c5804c806f 0x132022c1890099 0x5b4026404b82ce))) (q (q (w 0x1360ce804c80a3 0x1660648099081d 0xa0202dc0370555 0x9da02ec0450062) (w 0x5c314407186b2 0x11f4038861d003a 0x5e1d383d105ae 0x114c2c1869b0471)) (q (w 0xe627b84df0072 0x1142e580310441 0x7f40fa81e50916 0x9c0fa40458d3e) (w 0xd7436d81070582 0xe0c128825d08e6 0x11403a8111022a 0xe40ff85770292))))) (q (q (q (q (w 0x57c02884c101c6 0x84c02c815b0886 0x100c3318409081e 0x190432d8565003a) (w 0x5c212842f0866 0xf4416b80710652 0x5e23e83a70752 0x17ba003c053000d)) (q (w 0x10c1c480c103c6 0x6fa013c5990c9a 0xdc02d80bb005e 0x166c24980768087) (w 0x16740208009060a 0x9c26184c70bee 0xf5c2b1813a804f 0x121423b83930796))) (q (q (w 0x1314013801d014a 0xd8401682bc8083 0xe5c18e831500d6 0xd1c02083a10202) (w 0xf5c1e580050696 0x1b0424284770726 0xb6013801d014a 0x91c03640418b36)) (q (w 0x39a028c29b0206 0xe8400683f507ae 0xb4020800f00c2 0x3e013801d014a) (w 0xec19f86a504c5 0xf2c002402d86c2 0x11dc2cd403b87ae 0x4ec034803b0726)))) (q (q (q (w 0x9c00e80a5090a 0x1d9401680508083 0xccc0e984930026 0x1b0401d834d0122) (w 0xe841c8811d028a 0x843ac8061001a 0x1f42718224801b 0x18401d874b001a)) (q (w 0x74052800f0082 0x24426a400d804e 0x294006839b06b2 0x1702007c027003a) (w 0x3c1c081a105c2 0xb24005802506b2 0x294006839b0b42 0x122006c027003a))) (q (q (w 0x340d6400f8736 0x340338008803b 0x11a012c01d053a 0x9c05280cb0006) (w 0x1c0084003801a 0x2fc02a800506aa 0x4c1d180730052 0x34015402d80c6)) (q (w 0x6c402586f08057 0x116424d80050896 0x100c25b80c70972 0x128418583708077) (w 0x147426f84af0cb2 0xb8c27e84ff0d6e 0x9e41478583015a 0x9403f859b0076)))))) (q (q (q (q (q (w 0xb42b28635090a 0x9c00e80030276 0x9601584bd0bc2 0x6c4057801b0555) (w 0x12dc25c849b0896 0x1bc2bb4041806e 0xacc35680750246 0x6c05b85830086)) (q (w 0x1040df828f051a 0x12f400e8027006e 0x166c201814c808f 0x17842b28047004a) (w 0x121401584bd0c6a 0x74001813b005a 0x11b402e4025804e 0x74012802d8a0e))) (q (q (w 0xa3c00340258276 0x141aa80c70022 0xe8c039802900aa 0x3439840078026) (w 0x4e3a980248023 0x11f420181a10541 0x48c2cd83fd0172 0x15dc12c80790372)) (q (w 0x3c01584bd0bc2 0x63c054839b01ee 0x4ec00380110026 0x1e013801d001a) (w 0x3ac0df80b70065 0x13c00380370082 0x9c1ac839b04da 0x4ec2418013003a)))) (q (q (q (w 0xf44291801c800f 0x9c02b80c7000a 0x1d401c8044801f 0xb74109815f0096) (w 0x11f420181a1081e 0x3c008859b002e 0x15c063800507a2 0x4ec009801d004e)) (q (w 0xac25e8007014a 0x18c0a782b2801f 0x52402f80f6802f 0x4434d823907aa) (w 0xb5c0ad8253002e 0x100c025840f0816 0x13fc2cd84df08fa 0x6c3a18583070a))) (q (q (w 0x3c13c81bf051e 0x9c01584bd0bc2 0x4ec009800d003a 0x102003c007014a) (w 0x3e00e813b0906 0x274131803f0099 0xbc05b8043002a 0xdc00781bf0036)) (q (w 0x4ec009801d000e 0x1d4c01640078ea6 0x1e00e80070276 0xff41fc83c900f5) (w 0x9c0108003074e 0x11b4041400f800e 0xc438f84b905ea 0x4e242828904be))))) (q (q (q (w 0x197430382790075 0x178c21180ad0cda 0x8c31b85850026 0xc00884bd090a) (w 0xc1414e800d0012 0x5040a48123000e 0x9c00e800f029e 0x1f641e880048023)) (q (w 0x181c201801900ca 0x3400484bd003e 0x53c0a48305053a 0x9c003801d001e) (w 0x10c400440058022 0x740038305053a 0xe42002c005001f 0x9bc17a838f006a))) (q (q (w 0x8c00984230cba 0xe8401081490282 0x2400184bd090a 0x1c182829d004e) (w 0x3400e80050002 0x12f40044001801e 0x9c000800b007a 0x1c1828005001a)) (w 0x1d053a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h41 h44 h58 h59 h60 h64 h81 h111 h120 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u52 := (R (R u60 (R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59) 60) u188 188)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u116 := (R u52 Z2647 52)
  have good : Claims4 f s1969818 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1325,Z2511,Z4083⟩,⟨Z478,Z1582,(R u121 Z2982 121),Z478⟩,⟨(R Z665 u69 69),Z1814,Z3579,(R Z665 u69 69)⟩,⟨Z959,Z2167,Z3969,Z959⟩⟩,⟨⟨(R u65 Z70 65),Z1389,(R u52 Z2651 52),Z4106⟩,⟨Z507,(R u64 Z1622 64),(R u64 Z3174 64),Z507⟩,⟨(R Z775 u111 111),(R u37 Z1882 37),Z3715,(R Z775 u111 111)⟩,⟨(R Z1040 u116 116),Z2254,Z4013,(R Z1040 u116 116)⟩⟩,⟨⟨Z176,(R u21 Z1456 21),Z2797,(R Z4129 u120 120)⟩,⟨Z546,(R u101 (R u65 Z1703 65) 101),(R u64 (R u60 Z3277 60) 64),Z546⟩,⟨Z813,(R u101 Z1941 101),Z3866,Z813⟩,⟨(R u85 Z1109 85),Z2342,Z4036,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z434 65),Z1533,(R u121 Z2935 121),(R Z4155 u120 120)⟩,⟨Z594,Z1761,Z3439,Z594⟩,⟨Z906,(R u121 Z2106 121),Z3933,Z906⟩,⟨Z1225,Z2375,(R Z4061 u120 120),Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1337,(R Z2588 u116 116),Z4087⟩,⟨Z491,(R u127 Z1586 127),(R u121 Z3039 121),Z491⟩,⟨Z698,Z1822,Z3637,Z698⟩,⟨Z971,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3983,Z971⟩⟩,⟨⟨(R u1 Z92 1),Z1393,(R u60 (R u52 Z2658 52) 60),Z4112⟩,⟨Z512,Z1646,(R Z3206 u128 128),Z512⟩,⟨Z782,(R u101 Z1891 101),Z3724,Z782⟩,⟨(R u85 Z1060 85),Z2262,Z4020,(R u85 Z1060 85)⟩⟩,⟨⟨Z182,(R u85 Z1481 85),(R u127 Z2849 127),Z4136⟩,⟨Z554,Z1732,(R u64 Z3284 64),Z554⟩,⟨Z819,(R u101 Z1988 101),Z3875,Z819⟩,⟨(R u85 Z1156 85),Z2356,Z4040,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z443 65),Z1539,(R u121 Z2939 121),(R u65 Z443 65)⟩,⟨Z612,Z1774,Z3496,Z612⟩,⟨Z923,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3941,Z923⟩,⟨(R u57 Z1251 57),Z2395,Z4067,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1341,(R Z2593 u116 116),Z4092⟩,⟨Z497,(R u127 Z1592 127),(R Z3129 u63 63),Z497⟩,⟨Z719,Z1848,Z3661,Z719⟩,⟨(R Z983 u81 81),(R Z2218 u111 111),Z3990,(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z118 65),Z1426,(R u60 (R u52 Z2665 52) 60),Z4117⟩,⟨Z522,(R Z1657 u128 128),(R u127 Z3252 127),Z522⟩,⟨Z789,(R u101 (R Z1904 u69 69) 101),Z3756,Z789⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2276,Z4024,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z190,Z1500,(R Z2855 u120 120),Z4142⟩,⟨Z558,Z1752,Z3328,Z558⟩,⟨Z823,Z2048,Z3920,Z823⟩,⟨(R u85 Z1168 85),Z2366,Z4044,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z450 65),Z1544,(R u121 Z2943 121),(R u65 Z450 65)⟩,⟨Z616,Z1797,Z3525,Z616⟩,⟨Z927,(R (R Z2143 u44 44) u58 58),Z3949,Z927⟩,⟨(R u121 Z1274 121),(R u64 Z2438 64),Z4071,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1366 u28 28) u59 59),(R Z2642 u116 116),Z4100⟩,⟨Z502,(R u127 Z1599 127),(R u127 (R u121 Z3143 121) 127),Z502⟩,⟨Z743,(R Z1867 u116 116),Z3670,Z743⟩,⟨Z1020,(R Z2222 u111 111),Z4001,Z1020⟩⟩,⟨⟨(R u65 Z130 65),Z1434,(R u101 (R u85 Z2736 85) 101),Z4124⟩,⟨Z532,(R u37 (R u1 Z1672 1) 37),(R (R u127 (R Z3261 u111 111) 127) u128 128),Z532⟩,⟨Z809,(R u101 Z1934 101),Z3833,Z809⟩,⟨(R u85 Z1104 85),(R u101 Z2320 101),Z4028,(R u85 Z1104 85)⟩⟩,⟨⟨(R Z352 u69 69),Z1519,(R u121 Z2931 121),Z4149⟩,⟨Z565,Z1756,Z3408,Z565⟩,⟨(R u21 (R u1 Z842 1) 21),(R u121 Z2093 121),Z3926,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1213,Z2370,Z4053,Z1213⟩⟩,⟨⟨Z471,Z1553,(R u121 Z2978 121),Z471⟩,⟨Z648,Z1801,Z3570,Z648⟩,⟨(R Z934 u81 81),Z2161,Z3961,(R Z934 u81 81)⟩,⟨(R (R Z1310 u28 28) u58 58),(R (R Z2484 u111 111) u128 128),Z4077,(R (R Z1310 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1328,(R u121 Z2516 121),Z4084⟩,⟨Z486,(R u127 Z1583 127),(R u127 (R u121 Z3036 121) 127),Z486⟩,⟨(R Z666 u69 69),Z1817,Z3610,(R Z666 u69 69)⟩,⟨Z967,Z2168,(R Z3977 u120 120),Z967⟩⟩,⟨⟨(R u65 Z71 65),Z1390,(R u60 (R u52 Z2652 52) 60),Z4107⟩,⟨Z508,Z1634,Z3193,Z508⟩,⟨Z777,(R u37 (R Z1888 u5 5) 37),Z3716,Z777⟩,⟨(R Z1041 u116 116),Z2256,Z4017,(R Z1041 u116 116)⟩⟩,⟨⟨Z177,(R u21 Z1461 21),Z2798,Z4131⟩,⟨Z547,(R u101 (R u65 Z1704 65) 101),(R u64 (R u60 Z3281 60) 64),Z547⟩,⟨Z815,(R u37 Z1969 37),Z3868,Z815⟩,⟨(R u85 Z1111 85),Z2346,Z4037,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z437 65),Z1536,(R u121 Z2936 121),(R Z4163 u120 120)⟩,⟨Z602,Z1763,Z3449,Z602⟩,⟨Z920,(R u121 Z2109 121),Z3935,Z920⟩,⟨(R Z1232 u120 120),Z2377,Z4063,(R Z1232 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1338,(R Z2589 u116 116),Z4089⟩,⟨Z492,Z1587,(R u121 Z3040 121),Z492⟩,⟨Z700,(R u52 Z1834 52),Z3641,Z700⟩,⟨Z972,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3985,Z972⟩⟩,⟨⟨(R u1 Z104 1),Z1421,(R u60 (R u52 Z2661 52) 60),Z4114⟩,⟨Z515,(R Z1654 u128 128),(R Z3207 u128 128),Z515⟩,⟨Z783,(R u101 Z1894 101),Z3742,Z783⟩,⟨(R u85 Z1062 85),Z2264,Z4021,(R u85 Z1062 85)⟩⟩,⟨⟨Z183,(R u85 Z1487 85),(R u127 Z2850 127),(R Z4137 u120 120)⟩,⟨Z555,Z1735,Z3321,Z555⟩,⟨Z820,(R u101 Z1996 101),Z3881,Z820⟩,⟨(R u85 Z1157 85),Z2358,Z4041,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z446 65),Z1540,(R u121 Z2940 121),(R u65 Z446 65)⟩,⟨Z613,Z1782,Z3505,Z613⟩,⟨Z924,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3943,Z924⟩,⟨(R u121 Z1265 121),Z2400,Z4068,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R (R Z1363 u28 28) u59 59),Z2594,(R Z4095 u120 120)⟩,⟨Z499,(R u127 Z1595 127),(R u127 (R u121 Z3132 121) 127),Z499⟩,⟨Z720,Z1851,Z3663,Z720⟩,⟨(R Z985 u81 81),(R Z2219 u111 111),Z3995,(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z126 65),Z1428,(R u60 (R u52 Z2667 52) 60),Z4119⟩,⟨Z528,(R Z1658 u128 128),(R (R u127 (R Z3258 u111 111) 127) u128 128),Z528⟩,⟨Z790,(R u37 Z1910 37),Z3763,Z790⟩,⟨Z1076,(R u37 Z2278 37),Z4025,Z1076⟩⟩,⟨⟨Z285,Z1506,(R u57 Z2925 57),(R Z4144 u120 120)⟩,⟨Z559,Z1753,Z3339,Z559⟩,⟨Z824,Z2055,Z3922,Z824⟩,⟨(R u85 Z1170 85),Z2367,(R Z4046 u120 120),(R u85 Z1170 85)⟩⟩,⟨⟨Z455,Z1545,(R u121 Z2944 121),Z455⟩,⟨Z617,Z1798,Z3563,Z617⟩,⟨Z929,Z2150,Z3953,Z929⟩,⟨(R u121 Z1277 121),(R u64 Z2445 64),Z4072,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1372,(R Z2644 u116 116),Z4103⟩,⟨Z503,Z1600,(R u127 (R u121 Z3144 121) 127),Z503⟩,⟨Z751,(R Z1868 u116 116),Z3707,Z751⟩,⟨Z1026,Z2250,Z4003,Z1026⟩⟩,⟨⟨Z139,Z1437,(R u101 (R u85 Z2742 85) 101),Z4125⟩,⟨Z541,(R u37 (R u1 Z1678 1) 37),(R (R u127 (R Z3262 u111 111) 127) u128 128),Z541⟩,⟨Z810,(R u101 Z1936 101),Z3835,Z810⟩,⟨(R u85 Z1106 85),(R u101 Z2322 101),(R Z4030 u120 120),(R u85 Z1106 85)⟩⟩,⟨⟨Z400,Z1527,(R u121 Z2932 121),(R Z4150 u120 120)⟩,⟨(R (R Z588 u28 28) u44 44),Z1757,Z3432,(R (R Z588 u28 28) u44 44)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u121 Z2096 121),Z3928,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1216,Z2371,Z4057,Z1216⟩⟩,⟨⟨Z472,Z1559,(R u121 Z2979 121),Z472⟩,⟨Z650,Z1808,Z3572,Z650⟩,⟨Z936,Z2164,Z3963,Z936⟩,⟨(R (R Z1311 u28 28) u58 58),(R (R Z2485 u111 111) u128 128),Z4079,(R (R Z1311 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1335,Z2541,Z4085⟩,⟨Z488,Z1584,(R u127 (R u121 Z3037 121) 127),Z488⟩,⟨(R Z669 u69 69),Z1818,Z3613,(R Z669 u69 69)⟩,⟨Z969,Z2169,Z3979,Z969⟩⟩,⟨⟨Z87,Z1391,(R u60 (R u52 Z2655 52) 60),Z4108⟩,⟨Z510,Z1638,Z3204,Z510⟩,⟨Z778,(R u101 Z1889 101),Z3718,Z778⟩,⟨(R u21 Z1053 21),Z2258,Z4018,(R u21 Z1053 21)⟩⟩,⟨⟨Z178,(R u21 Z1462 21),(R Z2802 u120 120),Z4133⟩,⟨Z548,Z1712,(R u64 (R u60 Z3282 60) 64),Z548⟩,⟨Z816,(R u101 Z1985 101),Z3870,Z816⟩,⟨(R u85 Z1112 85),Z2348,Z4038,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z440 65),Z1537,(R u121 Z2937 121),(R u65 Z440 65)⟩,⟨Z604,Z1765,Z3491,Z604⟩,⟨Z921,Z2112,(R Z3936 u120 120),Z921⟩,⟨Z1235,Z2380,Z4065,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1339,(R Z2590 u116 116),Z4090⟩,⟨Z495,(R u127 Z1588 127),(R u121 Z3041 121),Z495⟩,⟨Z704,Z1845,Z3649,Z704⟩,⟨Z980,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3987,Z980⟩⟩,⟨⟨(R u65 Z116 65),Z1422,(R u60 (R u52 Z2662 52) 60),Z4115⟩,⟨Z518,(R Z1655 u128 128),(R Z3208 u128 128),Z518⟩,⟨Z784,(R u101 Z1895 101),Z3746,Z784⟩,⟨(R u85 Z1066 85),Z2267,Z4022,(R u85 Z1066 85)⟩⟩,⟨⟨Z186,(R u85 Z1490 85),Z2851,Z4139⟩,⟨Z556,Z1749,Z3322,Z556⟩,⟨Z821,(R u101 Z2000 101),(R Z3914 u120 120),Z821⟩,⟨(R u85 Z1159 85),Z2359,Z4042,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z447 65),Z1541,(R u121 Z2941 121),(R u65 Z447 65)⟩,⟨Z614,Z1788,Z3521,Z614⟩,⟨Z925,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3944,Z925⟩,⟨(R u121 Z1268 121),(R Z2406 u63 63),Z4069,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1364 u28 28) u59 59),(R u52 Z2604 52),(R Z4096 u120 120)⟩,⟨Z500,(R u127 Z1597 127),(R u121 Z3137 121),Z500⟩,⟨Z723,(R Z1865 u116 116),Z3665,Z723⟩,⟨Z989,Z2220,Z3997,Z989⟩⟩,⟨⟨(R u65 Z128 65),Z1431,(R u37 (R u21 Z2719 21) 37),(R Z4120 u120 120)⟩,⟨Z530,Z1659,(R (R u127 Z3259 127) u128 128),Z530⟩,⟨Z806,(R u101 Z1932 101),Z3774,Z806⟩,⟨(R u21 Z1081 21),(R u37 Z2284 37),Z4026,(R u21 Z1081 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1512,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z4146⟩,⟨Z560,Z1754,Z3341,Z560⟩,⟨Z825,(R Z2060 u120 120),Z3923,Z825⟩,⟨(R u85 Z1171 85),Z2368,Z4048,(R u85 Z1171 85)⟩⟩,⟨⟨Z459,Z1546,(R u121 Z2945 121),Z459⟩,⟨(R Z642 u5 5),Z1799,Z3564,(R Z642 u5 5)⟩,⟨(R Z930 u81 81),Z2152,Z3954,(R Z930 u81 81)⟩,⟨(R u121 Z1280 121),Z2476,Z4074,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1379,(R Z2645 u116 116),Z4104⟩,⟨Z505,Z1606,Z3158,Z505⟩,⟨Z756,(R Z1869 u116 116),Z3708,Z756⟩,⟨(R Z1037 u116 116),Z2251,Z4006,(R Z1037 u116 116)⟩⟩,⟨⟨Z141,(R Z1444 u124 124),(R u101 (R u85 Z2746 85) 101),Z4126⟩,⟨Z542,(R u101 (R u65 Z1692 65) 101),(R u64 (R u60 Z3275 60) 64),Z542⟩,⟨Z811,(R u101 Z1937 101),Z3840,Z811⟩,⟨(R u85 Z1107 85),(R Z2325 u111 111),Z4032,(R u85 Z1107 85)⟩⟩,⟨⟨Z405,Z1529,(R u121 Z2933 121),Z4152⟩,⟨(R (R Z589 u28 28) u44 44),Z1758,Z3433,(R (R Z589 u28 28) u44 44)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u121 Z2100 121),Z3931,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1219,Z2372,Z4058,Z1219⟩⟩,⟨⟨Z474,(R Z1577 u63 63),(R u121 Z2980 121),Z474⟩,⟨Z657,Z1811,Z3574,Z657⟩,⟨Z941,Z2165,Z3964,Z941⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z2486 u111 111) u128 128),Z4081,(R (R Z1312 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1336,(R u52 Z2557 52),Z4086⟩,⟨Z489,Z1585,(R u127 (R u121 Z3038 121) 127),Z489⟩,⟨(R Z670 u69 69),(R u52 Z1821 52),Z3635,(R Z670 u69 69)⟩,⟨Z970,Z2170,Z3981,Z970⟩⟩,⟨⟨Z88,Z1392,(R u60 (R u52 Z2656 52) 60),(R Z4110 u120 120)⟩,⟨Z511,Z1640,(R Z3205 u128 128),Z511⟩,⟨Z781,(R u101 Z1890 101),Z3722,Z781⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2260,Z4019,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z181,(R u85 Z1475 85),(R Z2803 u120 120),Z4134⟩,⟨Z551,Z1726,(R u64 (R u60 Z3283 60) 64),Z551⟩,⟨Z818,(R u101 Z1987 101),Z3872,Z818⟩,⟨(R u21 Z1140 21),Z2353,Z4039,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z441 65),Z1538,(R u121 Z2938 121),(R u65 Z441 65)⟩,⟨Z607,Z1770,Z3493,Z607⟩,⟨Z922,Z2117,Z3938,Z922⟩,⟨(R u57 Z1239 57),Z2389,Z4066,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1340,(R Z2591 u116 116),Z4091⟩,⟨Z496,(R u127 Z1589 127),Z3105,Z496⟩,⟨Z718,Z1846,Z3651,Z718⟩,⟨Z982,(R Z2217 u111 111),Z3989,Z982⟩⟩,⟨⟨(R u65 Z117 65),Z1425,(R u60 (R u52 Z2664 52) 60),Z4116⟩,⟨Z519,(R Z1656 u128 128),(R Z3210 u128 128),Z519⟩,⟨Z788,(R u101 Z1898 101),Z3752,Z788⟩,⟨(R u85 Z1068 85),(R Z2273 u124 124),Z4023,(R u85 Z1068 85)⟩⟩,⟨⟨Z187,Z1496,(R u127 Z2852 127),Z4141⟩,⟨Z557,Z1750,Z3327,Z557⟩,⟨Z822,Z2042,Z3918,Z822⟩,⟨(R u85 Z1166 85),Z2361,Z4043,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z449 65),Z1542,(R u121 Z2942 121),(R u65 Z449 65)⟩,⟨Z615,Z1796,Z3522,Z615⟩,⟨Z926,(R (R Z2142 u41 41) u58 58),Z3947,Z926⟩,⟨(R u121 Z1271 121),Z2435,Z4070,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1365 u28 28) u59 59),(R Z2641 u116 116),Z4099⟩,⟨Z501,(R u127 Z1598 127),(R u121 Z3138 121),Z501⟩,⟨Z734,Z1866,Z3666,Z734⟩,⟨(R u52 Z999 52),(R Z2221 u111 111),Z3999,(R u52 Z999 52)⟩⟩,⟨⟨(R u65 Z129 65),Z1432,(R u37 (R u21 Z2720 21) 37),Z4122⟩,⟨Z531,(R u37 (R u1 Z1666 1) 37),(R (R u127 (R Z3260 u111 111) 127) u128 128),Z531⟩,⟨Z807,(R u101 Z1933 101),Z3823,Z807⟩,⟨(R u85 Z1103 85),(R u101 Z2311 101),Z4027,(R u85 Z1103 85)⟩⟩,⟨⟨Z334,Z1517,(R u121 Z2930 121),Z4148⟩,⟨Z564,Z1755,Z3359,Z564⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z2061 u120 120),Z3925,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1180,Z2369,Z4051,Z1180⟩⟩,⟨⟨Z463,Z1547,(R u121 Z2977 121),Z463⟩,⟨Z647,Z1800,Z3569,Z647⟩,⟨(R Z932 u81 81),Z2158,(R Z3957 u120 120),(R Z932 u81 81)⟩,⟨Z1288,(R (R Z2482 u111 111) u128 128),(R Z4075 u120 120),Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1388,(R u60 (R u52 Z2649 52) 60),Z4105⟩,⟨Z506,(R u64 Z1610 64),(R u64 Z3162 64),Z506⟩,⟨(R Z774 u111 111),(R Z1870 u116 116),Z3713,(R Z774 u111 111)⟩,⟨(R Z1039 u116 116),Z2253,(R Z4009 u120 120),(R Z1039 u116 116)⟩⟩,⟨⟨Z164,(R u21 Z1449 21),Z2796,Z4128⟩,⟨Z545,(R u101 (R u65 Z1698 65) 101),(R u64 (R u60 Z3276 60) 64),Z545⟩,⟨Z812,(R u101 Z1939 101),Z3854,Z812⟩,⟨(R u85 Z1108 85),Z2329,Z4035,(R u85 Z1108 85)⟩⟩,⟨⟨(R Z429 u41 41),Z1530,(R u121 Z2934 121),(R Z4154 u120 120)⟩,⟨(R (R Z591 u28 28) u44 44),Z1760,Z3437,(R (R Z591 u28 28) u44 44)⟩,⟨Z883,(R u121 Z2102 121),Z3932,Z883⟩,⟨Z1222,Z2374,Z4059,Z1222⟩⟩,⟨⟨Z475,Z1580,(R u121 Z2981 121),Z475⟩,⟨Z660,Z1813,Z3578,Z660⟩,⟨Z944,Z2166,Z3967,Z944⟩,⟨(R (R Z1314 u28 28) u58 58),(R Z2487 u128 128),Z4082,(R (R Z1314 u28 28) u58 58)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
