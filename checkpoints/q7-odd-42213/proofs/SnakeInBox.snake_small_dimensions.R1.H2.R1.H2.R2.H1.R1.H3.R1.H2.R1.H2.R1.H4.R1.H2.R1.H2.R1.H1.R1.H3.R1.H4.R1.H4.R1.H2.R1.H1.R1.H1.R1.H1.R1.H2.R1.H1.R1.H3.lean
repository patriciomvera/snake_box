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
private def s1970121 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15772057652) (lf 286725) (lf 286725)) (lf 99517413531813) (lf 12027664488512367419398) (lf 7584211053)) (node (node (lf 84122371432581) (lf 15301738596) (lf 84122371432581) (lf 84122371432581)) (lf 4094042157) (lf 8707854109071898083468) (lf 3227907)) (node (lf 99516071190661) (lf 170427993604118) (lf 16846135515) (lf 3506533)) (node (lf 837756402579759250) (lf 11732417495893935505438) (lf 13208364209916567142438) (lf 98966515908636))) (node (node (node (lf 4630814725) (lf 117660629778496) (lf 4630814725) (lf 4630814725)) (lf 56628540153895) (lf 8486466157489704943750) (lf 1859763)) (node (lf 112710479126669) (lf 7449468967) (lf 53331750395921) (lf 3522845)) (node (lf 47830836387863) (lf 106115288703129) (lf 139103322218709) (lf 3408249)) (node (lf 105014032031887) (lf 12819226783) (lf 7047274569) (lf 100066161770526))) (node (node (node (lf 4764917767) (lf 117661166649416) (lf 4764917767) (lf 4764917767)) (lf 127005875298439) (lf 8560262138234951729288) (lf 16980599003)) (node (lf 7674638256168252850316) (lf 106114751783081) (lf 745491) (lf 3506485)) (node (lf 100615985488007) (lf 9224227824150620029082) (lf 123709890961569) (lf 98965710602256)) (node (lf 87046201075363972919820304) (lf 869298094524989600) (lf 128108474212521) (lf 13422362659))) (node (node (node (lf 22541666164741) (lf 123159664394326) (lf 22541666164741) (lf 22541666164741)) (lf 6789194545579406164104) (lf 5436448837) (lf 16779231470)) (node (lf 29139004497941) (lf 33538661720085) (lf 1108004270018969750) (lf 3457353)) (node (lf 119307817394327) (lf 106115557138589) (lf 13134568226422339960868) (lf 100065759117336)) (node (lf 123708011454617) (lf 125908377247941) (lf 139104127590605) (lf 123156577386536)))) (node (node (node (node (lf 1204357) (lf 13087719478) (lf 1204357) (lf 1204357)) (lf 125906229469349) (lf 113812943986823) (lf 7584194609)) (node (node (lf 110511187370117) (lf 15435956326) (lf 110511187370117) (lf 110511187370117)) (lf 11879686309) (lf 7449731143) (lf 3350935)) (node (lf 117108525670533) (lf 7010591510958326464662) (lf 1810525) (lf 3457383)) (node (lf 85837127663781805736280076) (lf 106115691372719) (lf 9076870068535266394310) (lf 116558702215196))) (node (node (node (lf 13221568645) (lf 12885778496) (lf 13221568645) (lf 13221568645)) (lf 88858040197222780681601030) (lf 12101532530700077023300) (lf 16980549813)) (node (lf 918828892453707908) (lf 16040468655) (lf 123709085573321) (lf 3309861)) (node (lf 47832446984211) (lf 833265998702641304) (lf 139103322218653) (lf 3506553)) (node (lf 855771900802154638) (lf 106115691421857) (lf 62129454227529) (lf 117658348077086))) (node (node (node (lf 13355786375) (lf 13422649416) (lf 13355786375) (lf 13355786375)) (lf 1384489) (lf 1486246157188972620) (lf 2072701)) (node (lf 172051) (lf 97318390276241) (lf 121510330671253) (lf 3473719)) (node (lf 6715326495144419672198) (lf 35738221977629) (lf 1013430876934635680) (lf 116557896908816)) (node (lf 106113677910169) (lf 1613893) (lf 128108407095464) (lf 15301640227))) (node (node (node (lf 40133852274697) (lf 15772336214) (lf 40133852274697) (lf 40133852274697)) (lf 8560118009301034123400) (lf 7315497029) (lf 16510730430)) (node (lf 46732801155093) (lf 103915996995749) (lf 119311441764505) (lf 3244363)) (node (lf 7969822190145161576596) (lf 139101174472861) (lf 130307497435301) (lf 116558433779736)) (node (lf 303139) (lf 8412670172896167502018) (lf 1135037413930598572) (lf 11275206696)))) (node (node (node (node (lf 1597587) (lf 123157516910646) (lf 1597587) (lf 1597587)) (lf 125905692565637) (lf 127008023109831) (lf 2056437)) (node (node (lf 7379382255801213173892) (lf 16912449643) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11611185293) (lf 14027448463) (lf 3178761)) (node (lf 7822122132367603810436) (lf 9076653869361651826838) (lf 68725718556701) (lf 3162479)) (node (lf 103914386186381) (lf 12953575599) (lf 9076870067985174806694) (lf 126454307012636))) (node (node (node (lf 11074183301) (lf 14228676692) (lf 11074183301) (lf 11074183301)) (lf 96218610196615) (lf 114912455614661) (lf 2023655)) (node (lf 113810124972175) (lf 12819226767) (lf 123709085524113) (lf 3457321)) (node (lf 118207768879251) (lf 4228341787) (lf 139103053652125) (lf 3416479)) (node (lf 53328528793629) (lf 106115557171377) (lf 57731139051561) (lf 15771877406))) (node (node (node (lf 13355901063) (lf 117661971955796) (lf 13355901063) (lf 13355901063)) (lf 10920940888539839889416) (lf 1925325) (lf 139105067180221)) (node (lf 10403111059) (lf 12282405043) (lf 1098997070629994644) (lf 3211583)) (node (lf 1253401) (lf 95509714830349899919622172) (lf 1013430876934635680) (lf 9664552976)) (node (lf 123708011454623) (lf 46734143692805) (lf 1958123) (lf 16912449571))) (node (node (node (lf 79791760533807327459983364) (lf 126458870415456) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10994736881380318609442) (lf 15906513101) (lf 1024065)) (node (lf 99516071190675) (lf 9002857885867424759972) (lf 123709622493385) (lf 3359063)) (node (lf 10404369013426501148690) (lf 139100905906333) (lf 9003056068993060733092) (lf 126454038577176)) (node (lf 29139809902597) (lf 8412670172895966150788) (lf 62129856897103) (lf 13087703092)))) (node (node (node (node (lf 2483101701) (lf 138550679928886) (lf 2483101701) (lf 2483101701)) (lf 1026919682631049348) (lf 8486466157489772093634) (lf 2023651)) (node (lf 86321394720901) (lf 15906218125) (lf 1712209) (lf 3473689)) (node (lf 30238247673875) (lf 101717107974297) (lf 139103053766869) (lf 3457393)) (node (lf 52231030448159) (lf 12819325087) (lf 57731273498697) (lf 138548935098396))) (node (node (node (lf 1105927) (lf 1925315) (lf 1105927) (lf 1105927)) (lf 127004935774343) (lf 128106595147913) (lf 16577781943)) (node (lf 927837191354310790) (lf 1450033) (lf 745557) (lf 3309867)) (node (lf 118209782161559) (lf 12819325083) (lf 53332690001951) (lf 85771570872336)) (node (lf 18143888220177) (lf 869299194305118384) (lf 7047028777) (lf 12080021539))) (node (node (node (lf 40133315338247) (lf 14227955796) (lf 40133315338247) (lf 40133315338247)) (lf 101716168319113) (lf 1794243) (lf 1139548160517701820)) (node (lf 15944596496403) (lf 12282388627) (lf 119311441649815) (lf 3227973)) (node (lf 1261025489527685128) (lf 103916399665309) (lf 59930162274341) (lf 86871619387416)) (node (lf 123705863938193) (lf 117111747322053) (lf 68727060930661) (lf 13087604776))) (node (node (node (lf 110510650499207) (lf 138553498501216) (lf 110510650499207) (lf 110510650499207)) (lf 1925295) (lf 13758931085) (lf 7584096321)) (node (lf 117110136283283) (lf 9002857885867424645268) (lf 977398781112287384) (lf 3514795)) (node (lf 120407060603027) (lf 35738356244535) (lf 57731273252903) (lf 138548666662936)) (node (lf 55528894275589) (lf 47833655336967) (lf 16040911023) (lf 123157382692916))))) (node (node (node (node (node (lf 286727) (lf 12080513076) (lf 286727) (lf 286727)) (lf 95119098552453) (lf 12027736546106405347334) (lf 7584211025)) (node (node (lf 92918464454789) (lf 138553766936676) (lf 92918464454789) (lf 92918464454789)) (lf 4094009381) (lf 1695823) (lf 3252619)) (node (lf 117108257235077) (lf 1396149973036613654) (lf 14832853147) (lf 3539301)) (node (lf 981871590655615122) (lf 106115691405495) (lf 131407277777095) (lf 100066027552796))) (node (node (node (lf 9463472261) (lf 123158187999296) (lf 9463472261) (lf 9463472261)) (lf 56627600613383) (lf 1646665) (lf 1126035163149254834)) (node (lf 112711552835717) (lf 11879702695) (lf 53331750363153) (lf 3244321)) (node (lf 30238247673863) (lf 101716973658265) (lf 123709890928797) (lf 3424633)) (node (lf 720663361889681550) (lf 7084410014100092207262) (lf 7047274537) (lf 105563719991326))) (node (node (node (lf 4765048839) (lf 123158724870216) (lf 4765048839) (lf 4765048839)) (lf 819750800968704134) (lf 8560262142083443769480) (lf 16980598971)) (node (lf 7674638256168252850312) (lf 97318524493969) (lf 1744981) (lf 3522869)) (node (lf 118208171532423) (lf 1548349) (lf 123709890896033) (lf 100065222246416)) (node (lf 88521357631633) (lf 1614019) (lf 128108541542600) (lf 14227767331))) (node (node (node (lf 40133852209157) (lf 125358687682646) (lf 40133852209157) (lf 40133852209157)) (lf 8560118009301034123428) (lf 6241787981) (lf 137455464202430)) (node (lf 46731190542357) (lf 169328817643556) (lf 135254360244374) (lf 3490121)) (node (lf 119307817394325) (lf 139101174472885) (lf 125909316706469) (lf 105563317338136)) (node (lf 123708011454609) (lf 117111747289221) (lf 139104127590573) (lf 125355600674856)))) (node (node (node (node (lf 1597573) (lf 109963377180726) (lf 1597573) (lf 1597573)) (lf 125905424130181) (lf 127008023060679) (lf 7583965233)) (node (node (lf 110512261111941) (lf 138553901154406) (lf 110512261111941) (lf 110512261111941)) (lf 12685025453) (lf 7449862223) (lf 3416479)) (node (lf 117110136348821) (lf 9076653869361651925158) (lf 68725718605909) (lf 3539303)) (node (lf 88521223397525) (lf 106115691372703) (lf 9076870068535266394278) (lf 117658213859356))) (node (node (node (lf 10000375941) (lf 15772155968) (lf 10000375941) (lf 10000375941)) (lf 88859811084653856798556166) (lf 12101532526851584983048) (lf 16443547861)) (node (lf 87420906365063) (lf 12819226791) (lf 123709085573265) (lf 3211559)) (node (lf 47832447049751) (lf 864792845361676440) (lf 139103053717709) (lf 3539321)) (node (lf 1318945) (lf 106115691389105) (lf 62129454227497) (lf 123155906297886))) (node (node (node (lf 11208351879) (lf 15772221512) (lf 11208351879) (lf 11208351879)) (lf 22542605918217) (lf 1695949) (lf 8389501021)) (node (lf 10134659219) (lf 106114751766673) (lf 1098999269854716100) (lf 3506487)) (node (lf 7895918115861830975622) (lf 33538661785629) (lf 123709823844512) (lf 117657408552976)) (node (lf 123705863954585) (lf 46734412161093) (lf 893035) (lf 15435874339))) (node (node (node (lf 40134926016521) (lf 14362214486) (lf 40134926016521) (lf 40134926016521)) (lf 8560118009301034107016) (lf 7315628109) (lf 137455464202430)) (node (lf 29139004465157) (lf 103916265447589) (lf 123709622509769) (lf 3342667)) (node (lf 7969822186296669536392) (lf 103915996946589) (lf 9003074085041039229124) (lf 117657945423896)) (node (lf 319523) (lf 7822338331541218279556) (lf 1067481769849749676) (lf 138549740404776)))) (node (node (node (node (lf 106662426886276) (lf 125356540198966) (lf 106662426886276) (lf 106662426886276)) (lf 125906229436549) (lf 118211393151111) (lf 2007267)) (node (node (lf 7379454313395251101828) (lf 16913358972) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906218149) (lf 16040714439) (lf 3211529)) (node (lf 7822230218758660702340) (lf 9076653868811560468630) (lf 123709890978005) (lf 3211631)) (node (lf 6936696433977169445004) (lf 12953575583) (lf 1908841) (lf 10469859356))) (node (node (node (lf 13221666949) (lf 14362894422) (lf 13221666949) (lf 13221666949)) (lf 127005338443943) (lf 119310502125765) (lf 2023639)) (node (lf 113811198828687) (lf 16040583343) (lf 941365585509941392) (lf 3522857)) (node (lf 118208171548823) (lf 12819341499) (lf 8265136760400524181660) (lf 3441021)) (node (lf 18144022437905) (lf 106115557171361) (lf 7584161865) (lf 10604118046))) (node (node (node (lf 13356032135) (lf 123159530176596) (lf 13356032135) (lf 13356032135)) (lf 10920940892388331929608) (lf 1695939) (lf 1139548161054703836)) (node (lf 12013756563) (lf 12550840499) (lf 1098999269653250196) (lf 3277119)) (node (lf 18143619751945) (lf 106115557187765) (lf 15504023779) (lf 9664593936)) (node (lf 106113677893785) (lf 55530236715013) (lf 1925347) (lf 98967321215016))) (node (node (node (lf 79791760605864921497911300) (lf 15033262176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1433773) (lf 14027432077) (lf 925793)) (node (lf 117108257235091) (lf 9002857885867424759956) (lf 123709622493337) (lf 3318163)) (node (lf 87421711769747) (lf 7084401006900703232156) (lf 9003074083391570215076) (lf 10201423896)) (node (lf 55528894308389) (lf 1630279) (lf 62129856897071) (lf 109963242962996)))) (node (node (node (node (lf 4630585349) (lf 13087801408) (lf 4630585349) (lf 4630585349)) (lf 1368103) (lf 7896134315035445444742) (lf 2023603)) (node (lf 95117487743109) (lf 8707709976289488437388) (lf 62127843434569) (lf 3490073)) (node (lf 47830433718291) (lf 106115288719529) (lf 121510733455517) (lf 3482023)) (node (lf 88521357615255) (lf 105015642808479) (lf 57731273498665) (lf 10603487262))) (node (node (node (lf 2617319431) (lf 1597552) (lf 2617319431) (lf 2617319431)) (lf 100617059360903) (lf 8560262142083443769540) (lf 16577650871)) (node (lf 1187857) (lf 35737416572945) (lf 696339) (lf 3375413)) (node (lf 100615985488019) (lf 16845889723) (lf 1843297) (lf 86871082516496)) (node (lf 35736342732825) (lf 869299194305118368) (lf 128108608659657) (lf 12214255651))) (node (node (node (lf 22541666164743) (lf 15772319828) (lf 22541666164743) (lf 22541666164743)) (lf 128105521225897) (lf 1925339) (lf 1139544861982818492)) (node (lf 29138736029715) (lf 12550824083) (lf 135254427492550) (lf 3342661)) (node (lf 1261025489527668744) (lf 139100906021045) (lf 1603340847951945796) (lf 10200834072)) (node (lf 123708011454621) (lf 125908377215173) (lf 62129722662989) (lf 109962437656616))) (node (node (node (lf 92919001325703) (lf 126459138850916) (lf 92919001325703) (lf 92919001325703)) (lf 128655344124076) (lf 15906611405) (lf 3162371)) (node (lf 86321931657349) (lf 1499191) (lf 1008925627905540248) (lf 3375461)) (node (lf 120409073885339) (lf 35738356211759) (lf 1612349146718330950) (lf 86871887822876)) (node (lf 88253503491431971867082756) (lf 56629748359175) (lf 131407143362735) (lf 125356405981236))))) (node (node (node (node (node (lf 1161947396767268868) (lf 138550545711156) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 125905692598437) (lf 118211393167559) (lf 7584210993)) (node (node (lf 110510650499205) (lf 15435915366) (lf 110510650499205) (lf 110510650499205)) (lf 7315234853) (lf 5436465223) (lf 3293443)) (node (lf 117110136316053) (lf 105015777091735) (lf 16846119067) (lf 3359079)) (node (lf 981886983952629915) (lf 106115691405471) (lf 128108608413863) (lf 105563585773596))) (node (node (node (lf 10000343173) (lf 125357211287616) (lf 10000343173) (lf 10000343173)) (lf 56628540203047) (lf 40136939708425) (lf 16980549861)) (node (lf 774704907479523460) (lf 12819243183) (lf 62127843385361) (lf 3178789)) (node (lf 47830433718279) (lf 106115288604825) (lf 139103322218701) (lf 3449251)) (node (lf 855771900802187414) (lf 1581121) (lf 57731273269289) (lf 109961766567966))) (node (node (node (lf 10134560903) (lf 125357748158536) (lf 10134560903) (lf 10134560903)) (lf 1035923583082487942) (lf 8560262142083443753096) (lf 2056411)) (node (lf 7674638256168252833928) (lf 106114751783057) (lf 1531274456545656852) (lf 3359031)) (node (lf 118209782210711) (lf 35738222026805) (lf 123709622460577) (lf 105562780467216)) (node (lf 106113677910173) (lf 1630403) (lf 128108541542568) (lf 14362001443))) (node (node (node (lf 40134925950981) (lf 126458199326806) (lf 40134925950981) (lf 40134925950981)) (lf 8560081976655523119240) (lf 7315529805) (lf 16779231422)) (node (lf 29138736029701) (lf 169328817643540) (lf 123709622509781) (lf 3162443)) (node (lf 119307817394313) (lf 106115557073053) (lf 130307766132933) (lf 13087473688)) (node (lf 7084274890716363292816) (lf 125907840311429) (lf 130307497500845) (lf 126455112319016)))) (node (node (node (node (lf 1204359) (lf 116560447045686) (lf 1204359) (lf 1204359)) (lf 99517413499013) (lf 118210990497927) (lf 111225344864161882050265136)) (node (node (lf 110512261177481) (lf 917611) (lf 110512261177481) (lf 110512261177481)) (lf 15906250925) (lf 14027448519) (lf 3547567)) (node (lf 117110136283269) (lf 9076653869361651925142) (lf 51133398294557) (lf 3178861)) (node (lf 103914654638235) (lf 12953575607) (lf 9076843046387410583718) (lf 123155772080156))) (node (node (node (lf 11074117765) (lf 12885819456) (lf 11074117765) (lf 11074117765)) (lf 88859811120685952352403462) (lf 12101532530700077023240) (lf 16443547829)) (node (lf 96216999387271) (lf 11745419407) (lf 123709085556937) (lf 3309863)) (node (lf 47832446984199) (lf 1531963) (lf 121510330736797) (lf 3187075)) (node (lf 18144022470681) (lf 106115691389089) (lf 7047258185) (lf 125354929586206))) (node (node (node (lf 13355835527) (lf 13422690376) (lf 13355835527) (lf 13355835527)) (lf 26940786663433) (lf 1679555) (lf 8389369917)) (node (lf 10403094675) (lf 106114751733905) (lf 990910679573102740) (lf 3522871)) (node (lf 7896026205551489900690) (lf 68723570810925) (lf 123709823778976) (lf 123154966773776)) (node (lf 106113677910161) (lf 55530505183301) (lf 909419) (lf 1925155))) (node (node (node (lf 40134926082057) (lf 138552827412566) (lf 40134926082057) (lf 40134926082057)) (lf 483373) (lf 14027432133) (lf 1024113)) (node (lf 46732801187861) (lf 134702322458773) (lf 123709622509721) (lf 3391829)) (node (lf 7969822190145161576584) (lf 139100905971885) (lf 9003074085041039229092) (lf 123155503644696)) (node (lf 1351717) (lf 8412634141899923931268) (lf 1135037413930401964) (lf 100067638165556)))) (node (node (node (node (lf 1089541) (lf 15772074038) (lf 1089541) (lf 1089541)) (lf 810742502202318980) (lf 127007486173319) (lf 2007219)) (node (node (lf 7379454317793297612932) (lf 16912449648) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12684992653) (lf 13893165199) (lf 3375385)) (node (lf 7822230220957683957892) (lf 106115288719541) (lf 139103322218715) (lf 3244399)) (node (lf 8117414157133615939732) (lf 105015911309471) (lf 62129454243941) (lf 15771861020))) (node (node (node (lf 13221798021) (lf 15033983072) (lf 13221798021) (lf 13221798021)) (lf 100616656707719) (lf 128107132035271) (lf 2023607)) (node (lf 927837190414786694) (lf 16040452239) (lf 1008921229322190992) (lf 3244331)) (node (lf 100615582834823) (lf 12685107355) (lf 9298167940976811278492) (lf 3383707)) (node (lf 35736342749209) (lf 106115557105825) (lf 7584161833) (lf 138549069316126))) (node (node (node (lf 7305658333200028598407) (lf 125358553464916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10920940892388331913224) (lf 1794255) (lf 1139548161054703804)) (node (lf 801725406134829203) (lf 12148170899) (lf 1761367) (lf 3547567)) (node (lf 1261025489527685140) (lf 106115557187741) (lf 1053968771944571074) (lf 138548129792016)) (node (lf 123705863938201) (lf 55531042021381) (lf 2056427) (lf 100066832859176))) (node (node (node (lf 84122371432583) (lf 15772418144) (lf 84122371432583) (lf 84122371432583)) (lf 1532077) (lf 14832738501) (lf 925761)) (node (lf 99516339626131) (lf 9002839869819446395028) (lf 119311307448473) (lf 3440993)) (node (lf 102815008792731) (lf 9298023808194401632412) (lf 9003074085041038983332) (lf 15771828248)) (node (lf 55528088969221) (lf 56630151028807) (lf 13503521126143666798638) (lf 116560312827956)))) (node (node (node (node (lf 2483200005) (lf 109964048269376) (lf 2483200005) (lf 2483200005)) (lf 30239724216359) (lf 8486430125394151096454) (lf 2056419)) (node (lf 112709673787525) (lf 4228259887) (lf 44535523123217) (lf 3522841)) (node (lf 17044108140551) (lf 106115288719513) (lf 139103053766813) (lf 3252619)) (node (lf 105014166282391) (lf 12819292335) (lf 7584161895) (lf 92369580261406))) (node (node (node (lf 4764803079) (lf 16913031292) (lf 4764803079) (lf 4764803079)) (lf 127005875364007) (lf 7969930299079227113608) (lf 3080296)) (node (lf 6493974569610265067656) (lf 62126769446953) (lf 745559) (lf 3391797)) (node (lf 118208171532435) (lf 12550824091) (lf 12986944728738600452128) (lf 9663963152)) (node (lf 53328528777241) (lf 869299194305052832) (lf 128108608659625) (lf 12885426211))) (node (node (node (lf 40133852209159) (lf 14227996756) (lf 40133852209159) (lf 40133852209159)) (lf 128104984289417) (lf 1053962173398220994) (lf 16846282943)) (node (lf 46730922074131) (lf 837769598330101906) (lf 118761685827734) (lf 3211591)) (node (lf 88520954929301) (lf 139100906021021) (lf 1603340847951945764) (lf 92369177608216)) (node (lf 106113677861009) (lf 117111478853765) (lf 68726792429645) (lf 116559507521576))) (node (node (node (lf 110511187370119) (lf 15301697636) (lf 110511187370119) (lf 110511187370119)) (lf 1417261) (lf 14832738445) (lf 3187075)) (node (lf 99516339658901) (lf 170428463505446) (lf 1008925627771322520) (lf 3391845)) (node (lf 120407194820755) (lf 34638576148511) (lf 1612349146718330918) (lf 10469269532)) (node (lf 88255274378863047984037892) (lf 56630687948871) (lf 16040714415) (lf 126455917625396))))) (node (node (node (node (node (lf 1106053) (lf 105565330604086) (lf 1106053) (lf 1106053)) (lf 99517145063557) (lf 127007486189767) (lf 7584194641)) (node (node (lf 92919001325701) (lf 15772467302) (lf 92919001325701) (lf 92919001325701)) (lf 7315365933) (lf 7449747535) (lf 3326211)) (node (lf 99516339626117) (lf 105015642742935) (lf 137453719216282) (lf 3408231)) (node (lf 981886983818403986) (lf 12953575611) (lf 131407143297191) (lf 109961632350236))) (node (node (node (lf 11074084997) (lf 126456722931776) (lf 11074084997) (lf 11074084997)) (lf 56628540137479) (lf 57729259970569) (lf 16980549845)) (node (lf 918828891648401540) (lf 11879702671) (lf 62128917192721) (lf 3227941)) (node (lf 47832447000599) (lf 864792845495992472) (lf 123709890863261) (lf 3473785)) (node (lf 855771900802187406) (lf 106115691421873) (lf 7584161893) (lf 116558836432926))) (node (node (node (lf 11208302727) (lf 126457259802696) (lf 11208302727) (lf 11208302727)) (lf 1035927981531652230) (lf 647245) (lf 2056379)) (node (lf 1543675923) (lf 106114751766697) (lf 119311307415701) (lf 3408183)) (node (lf 118209782145159) (lf 35738221977645) (lf 123709823844560) (lf 109960827043856)) (node (lf 123705863954589) (lf 1859779) (lf 128108541313192) (lf 15033172003))) (node (node (node (lf 22541666230281) (lf 14362173526) (lf 22541666230281) (lf 22541666230281)) (lf 8560118005452542083208) (lf 6241755205) (lf 16779165886)) (node (lf 46730922074117) (lf 169328347742228) (lf 119311441764553) (lf 3195211)) (node (lf 7969714099905612644488) (lf 139101174472877) (lf 128108474179749) (lf 109961363914776)) (node (lf 8264866511433774596240) (lf 125908377182341) (lf 139104127393965) (lf 15771959336)))) (node (node (node (node (lf 1597575) (lf 117659958689846) (lf 1597575) (lf 1597575)) (lf 125906229502117) (lf 127007083520135) (lf 2023669)) (node (node (lf 110512261243017) (lf 1925232) (lf 110512261243017) (lf 110512261243017)) (lf 12684992677) (lf 16040730831) (lf 3383707)) (node (lf 6641530511650192507012) (lf 9076626847213796245654) (lf 68725718556749) (lf 3309933)) (node (lf 103914386186389) (lf 106115691307167) (lf 9076870068535266164902) (lf 125354795368476))) (node (node (node (lf 13221601413) (lf 138551351017536) (lf 13221601413) (lf 13221601413)) (lf 100617059377319) (lf 12101532530700077006856) (lf 16443416757)) (node (lf 96217938927759) (lf 16040452263) (lf 123709085556881) (lf 3375401)) (node (lf 100615582834835) (lf 4228358203) (lf 139103053717661) (lf 3219847)) (node (lf 35736342749213) (lf 106115691323553) (lf 7047258153) (lf 10604077086))) (node (node (node (lf 11208417415) (lf 138551887888456) (lf 11208417415) (lf 11208417415)) (lf 10920940892388331929636) (lf 1794253) (lf 1711436585126035516)) (node (lf 12013707411) (lf 797232803100295312) (lf 1098999269854716052) (lf 3277117)) (node (lf 7896026205551489900678) (lf 68723570810909) (lf 123709555343520) (lf 125353990062096)) (node (lf 123705863954577) (lf 55531042054213) (lf 1941739) (lf 917539))) (node (node (node (lf 79790579942186610048679940) (lf 125359358771296) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 385059) (lf 14832771277) (lf 1024097)) (node (lf 46732801122309) (lf 6936804533563976614036) (lf 119311441666201) (lf 3490133)) (node (lf 7969822190145161560200) (lf 139100905971869) (lf 8707908163813707907236) (lf 125354526933016)) (node (lf 29140078370853) (lf 8412670170696942895236) (lf 1957999) (lf 105565196386356)))) (node (node (node (node (lf 1409359877) (lf 12214730806) (lf 1409359877) (lf 1409359877)) (lf 1026915284316102788) (lf 127008023044231) (lf 2056439)) (node (lf 1155085) (lf 15906349229) (lf 16040714383) (lf 3408153)) (node (lf 1237015) (lf 101717107974313) (lf 123709890977949) (lf 3285391)) (node (lf 8117414157133615890572) (lf 12819325111) (lf 7047274597) (lf 10469900316))) (node (node (node (lf 7231862348606289805445) (lf 15436636262) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875314855) (lf 114912455614601) (lf 16577781975)) (node (lf 927837191354318991) (lf 8781505959783715618958) (lf 712789) (lf 3260715)) (node (lf 118207768879239) (lf 16845873339) (lf 9298154428528259072156) (lf 83572547584016)) (node (lf 53328528793625) (lf 7121298999747529801888) (lf 62129453998121) (lf 11274616867))) (node (node (node (lf 1122313) (lf 126458065109076) (lf 1122313) (lf 1122313)) (lf 128104984289445) (lf 1925327) (lf 1139548161054572732)) (node (lf 1220629) (lf 12550856883) (lf 1540282755446259734) (lf 3178821)) (node (lf 1261021641035644936) (lf 139101174472891) (lf 1876069) (lf 85772107743256)) (node (lf 106113677893777) (lf 11953868503918762827780) (lf 1941613) (lf 105564391079976))) (node (node (node (lf 92918464454791) (lf 15033303136) (lf 92918464454791) (lf 92918464454791)) (lf 1532079) (lf 15906480325) (lf 794689)) (node (lf 117108525670547) (lf 9002857884217955877012) (lf 123709622395033) (lf 3490145)) (node (lf 120407194837147) (lf 1564735) (lf 1892455) (lf 10201464856)) (node (lf 55528894341157) (lf 56630687899719) (lf 16040911055) (lf 117659824472116)))) (node (node (node (node (lf 4630683653) (lf 116561118134336) (lf 4630683653) (lf 4630683653)) (lf 30239321546759) (lf 8486466154191170060422) (lf 2056371)) (node (lf 95118293082253) (lf 4228243495) (lf 62127843418185) (lf 3244315)) (node (lf 30238650343447) (lf 106115288703145) (lf 123709890928845) (lf 3375481)) (node (lf 105014032031895) (lf 12819292319) (lf 62129454243913) (lf 98966650126366))) (node (node (node (lf 2617434119) (lf 116561655005256) (lf 2617434119) (lf 2617434119)) (lf 127005338427527) (lf 8560226109437932765320) (lf 2072827)) (node (lf 7674566190327676371080) (lf 62125695639569) (lf 712723) (lf 3424565)) (node (lf 118209782145171) (lf 16845856923) (lf 123709890961617) (lf 92368640737296)) (node (lf 53328528744465) (lf 869299194036617376) (lf 128108608430249) (lf 1597475))) (node (node (node (lf 40133315338245) (lf 138552693194836) (lf 40133315338245) (lf 40133315338245)) (lf 128105521160329) (lf 1679437) (lf 16577847487)) (node (lf 15944596496389) (lf 1482805) (lf 135254427492502) (lf 3342663)) (node (lf 101715631349911) (lf 106115557138605) (lf 1603338648727093284) (lf 98966247473176)) (node (lf 123705863905425) (lf 125907571875973) (lf 110016824881924623630434348) (lf 117659019165736))) (node (node (node (lf 110512261111943) (lf 15772450916) (lf 110512261111943) (lf 110512261111943)) (lf 3288703013) (lf 15906480269) (lf 3195139)) (node (lf 117108525703317) (lf 170428463505430) (lf 1794139) (lf 3457381)) (node (lf 120409073901723) (lf 34638307647519) (lf 1612345848116068390) (lf 92369446043676)) (node (lf 88255274414894044026257412) (lf 56630687883271) (lf 1076488969238724782) (lf 12080472116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc26184861b0621 0xbbe177861505f1 0xbba188c2d10619 0x9ea44bc107040e) (w 0x1bf244cc3870722 0x184432c489b8e62 0x14e426b46598cb6 0x227607482e48cb7)) (q (w 0x1bc244fc63309b5 0x1cd436246f18e6a 0x55417f86951143 0x15d2452c0e91147) (w 0x5522b7c56f0c26 0x3340c04575824e 0x189c26748a78316 0x22ae09582fe9153))) (q (q (w 0x22b6313863f0ca5 0x1372457c63309bd 0xf7426848b1880a 0x38417248b3821a) (w 0x196e090865a916b 0x21e441781d10f69 0x22e60e5816c916f 0x22ee19183210fad)) (q (w 0x22f61c2838f04f5 0x195a45fc1c902d9 0x41426748c18c7e 0x7840e487aa9187) (w 0x18bc1b188c0918b 0x231e3b487630ef2 0x23261b186291181 0x214a465c1d10a95)))) (q (q (q (w 0x20fa466c84309ea 0x233646684f709e6 0x218235fc7250d7d 0x2102467c84309de) (w 0x233e46784ed09ee 0x1aea468c3930cc9 0xe7c18648d39142 0x1cc437648d58c6a)) (q (w 0x235e2e0856a8ddb 0x1aea46cc6c505f9 0x102c2c648db8d1e 0x1bde37c86f691bb) (w 0x236617388db11b1 0x138246dc8d5100d 0xc7c3b148df8816 0x132a45dc8bb0eba))) (q (q (w 0x18fc32a48e187b2 0x230e31788c291c7 0xbca472c40d09b9 0xb1c13d48e78c36) (w 0x23ae1ec84cc91d3 0x23b631486270fe9 0x23be401810510b9 0xbca478c235061d)) (q (w 0x23d607c88f385aa 0x195a47bc20105dd 0xefa47cc62906c6 0x1c8247dc1c90726) (w 0xc3247ec6bd0e62 0xe4c0d448ff8c6a 0x240e44c83b89203 0x195a482c3630402))))) (q (q (q (q (w 0x9ea483c36f0c52 0x11b422149098c86 0xa2413d490b8882 0x243e39886bc921b) (w 0x24463bb85a70edd 0x244e11b86390b1d 0x9ea48ac22f0611 0x1be43774917872e)) (q (w 0x1fe40f087ee8ddf 0x214c0f0881e9233 0x21840f088209237 0x1c8e3928722923b) (w 0x72c392c5210a95 0x248639a8704923f 0x9c2491c6410a0d 0x148446046b98d72))) (q (q (w 0x72c2a749258c4e 0x16fc11c8268924f 0x24ae29489069253 0x1dda0bcc1790a0d) (w 0x744480492d8cea 0x74c1b483c09203 0x1afe35f8732925f 0x1982399c3db0ae1)) (q (w 0x1ac39b49318c7e 0x24d638e86809267 0x17b249bc0050d6a 0x24e62b585710526) (w 0x9ea49dc29304d5 0x1ba249ec35b06da 0x24d62248005126a 0x24fe0bb851d0a0d)))) (q (q (q (w 0xb6e16d86430c45 0xd761ae837104f5 0x3521b8c6890d0d 0x1bf42ad468785aa) (w 0xb5c31146898d16 0x1bf607a88f28d17 0x9ea479c1f3049d 0x1904311494185ae)) (q (w 0x20941e7881c9287 0x251e323827a928b 0x1a72371c6f90dc5 0xd9445e469d8d1a) (w 0x25260e283c1077e 0x124a5c0e30f01 0xee2340c6830d02 0xef2341c2ab0546))) (q (q (w 0x10aa4a6c2ab0546 0x19c0ac494f8b62 0x253e036894e92a3 0x202a4a9c11702a9) (w 0xfba4aac813079e 0xb4417843ef806a 0xcee19d862292af 0x1b32359c68d0d65)) (q (w 0x8cc13d46cd8d1a 0x256e07482e692b3 0x9c2346c68d0d85 0x1ad413846c3926e) (w 0x24de036842a8d6b 0x9ea374c6e90891 0xd6413d495d86a6 0x20ac3c2835986d6)))))) (q (q (q (q (q (w 0x1c6638d871892bf 0x25861e785a90851 0x19144b1c1770a0d 0x259e2f2856c92cb) (w 0x1af635e87310d2d 0xbca398c0e30f0d 0x1c6c370428f851e 0x252e074894a8dc3)) (q (w 0x1cfa069c0d305b9 0x15b24b4c06d00d2 0x47c181496b8bc6 0x25b637686968607) (w 0x19ee33e867b0009 0x1ac20b9c1730349 0x19f634c81a58e36 0x251a358c38d0cc5))) (q (q (w 0x7a44ad49478baa 0x25c60e683b692df 0x1e824b9c63f0cc5 0x7144a649758242) (w 0x1af4173494d86d2 0x25e61ec844492ef 0xdd24bdc3e70ae1 0xc024bec297066e)) (q (w 0x134a347c68f0d8a 0x2606172897f81ae 0x260e40382370fad 0x1b14357c7350d5d) (w 0x1cd629784ce8d8b 0x188a0bbc1770329 0x2d219fc33f067a 0x23c0b740b5855a)))) (q (q (q (w 0x25761af895c930b 0x94a4c3c6b3049d 0x25724c4c5b700da 0x262e1df83bb058a) (w 0x22624c6c0cb0221 0x263e1dd83c10596 0x195430f828905e1 0x17142204991851a)) (q (w 0x1c0a5499389d6 0x17e413d49958012 0xaa414582ce932f 0x13824ccc3bf0776) (w 0x157a4cdc63b027e 0xa24177499d879e 0xe34332499f8782 0x1d1a4d1c63b1343))) (q (q (w 0x25724d2c06d00ce 0x9ea4d3c3631126 0x1e8a4d4c35506ca 0x236e08b812111b6) (w 0x9d4169821705e1 0x144029830e9357 0x26be2a9858a935b 0xc344d682ab0489)) (q (w 0x26c609c84e1061e 0xefc1e083891351 0x26d625685509367 0x1c6c38449b78a4a) (w 0x1abe35787048e13 0x5a237fc71b0dfd 0xefa382c16d004a 0xb2c45e471b8546))))) (q (q (q (q (w 0xf024dcc3bb0782 0xe4444c895d0596 0xbca4ddc1e31316 0xa341e049bd8c3e) (w 0x195c23d85410bd6 0x1bc438f49bf8caa 0xe0c13d49c189ae 0x18d41c6830a9387)) (q (w 0x78c16580c2938b 0x272627284de938f 0x90a4e5c66d0eed 0x27361558307009e) (w 0x273e43583f71099 0xf04486c2a51219 0xbe617982f905a6 0x15c24e8c10509a1))) (q (q (w 0x187433149d38052 0xbc24eac6310b22 0x10ba4ebc6130c42 0x129421749d98792) (w 0x184c31082f493b7 0x274631789d093bb 0x15424efc2a90cc5 0x11fc05449e188e2)) (q (w 0xdc61b8800493c7 0xc2a4f2c28d0ae5 0x243238dc3890e36 0x16bc440490d8706) (w 0x4ac3d949e78b6a 0xe7448b49e9902e 0x18b410982f4922f 0x27b6157830a93d7)))) (q (q (q (w 0x18d431f839d0cc6 0xc44155830e93df 0x18e418842ab85a2 0xa3e14782f493e3) (w 0xc424f9c2a30611 0xfdc2bf49f5922e 0x27d631a89f493ef 0x27e639b82bf0eed)) (q (w 0x27ee1c686350621 0x27be16889ef1279 0x13444fec3db042d 0xafc44a49ff85ea) (w 0x340a64a018eaa 0x22f41df414d829e 0x1c088414f83a2 0x14842674a03801a))) (q (q (w 0x281e1548946940b 0x9ea504c66d1005 0x25ca505c36706ae 0xefa506ca0b0552) (w 0x13424f9c38913e6 0xa342b64a0f8052 0x284e1bb86649423 0x285633886751129)) (q (w 0x285e2dc85b51099 0x28663da812b1031 0x199250dc61d0ae5 0x28764a3827b0732) (w 0xbe430f85cf0ca9 0xbe61b183bb05e6 0x199e33386170cd1 0x19a642783cf1105))))))) (q (q (q (q (q (q (w 0x287e0168291042d 0x108205ac04b0169 0x17442ff4421878a 0x10661e284188bff) (w 0x155220ec3c50839 0xf1420d43c7878e 0xfa61e183e88837 0xfaa1f8c3c307e1)) (q (w 0xf0c1f643eb8786 0x155627588b087db 0x17aa20fc3c5083d 0x173c2f645eb8b9e) (w 0x17a62e785e88bdb 0x34a1f7c3c307dd 0x19444be40d3867a 0x22c618a89fa867b))) (q (q (w 0x177a4bec4e913a1 0x7ac11445df8b96 0x8b60f5822c8453 0x7ea115c1eb0455) (w 0x17342fa41fb83d2 0x7f60f481fc8beb 0x23920ffc1e903fd 0x1fc49449d189d6)) (q (w 0x1cce31587329253 0x25ea4b5c62512d5 0x16644fb497b8c56 0x26461b6899093f7) (w 0x26e246dc12711b5 0x1a1400249b9839a 0x1633f80048d0b 0x1122138c6b704e1)))) (q (q (q (w 0x1b9c224467f8dca 0x112637584488d6f 0x1a8234dc6f90d35 0x1cb438846a18daa) (w 0x19fe396867e8dab 0x1ada002c72f0009 0x1c7435346b78e5e 0x1b6638e86d88d4f)) (q (w 0x1a12138c71704e1 0x20e400946858de6 0x114e22980128dcb 0x4a1e1c3c30025) (w 0xf1400946e78f7e 0x11362268012878b 0x4a22cc4590025 0x20c400946eb8fb2))) (q (q (w 0x1be640d80128de7 0x4a388c83d0025 0x20cc00947179076 0x1cb640480128e3b) (w 0x4a397c8370025 0x20d400947658eca 0x4e3f880128f7f 0x1172008c01108b9)) (q (w 0x3c22e400b8016 0x11763148990801f 0x24123ecc3a71419 0x18ec4d847f1863e) (w 0x206e0f982e69013 0x2112418c1f30ac1 0x1632419c5b90b5e 0x20de11b88358c72))))) (q (q (q (q (w 0x17ac41cc2970cad 0x20f629088a89077 0xbd247ec8fd05c9 0x23fa482c20905aa) (w 0xfdc3fe4991922e 0xacc1d149b18fe6 0x283631f89310cca 0xb44510c20705e9)) (q (w 0x169c3fd4a238c52 0x16b43d24a259006 0x16cc4224a278f5a 0x16b441f48458b4e) (w 0x169c44a4a2990aa 0x169c42e4a2b9106 0x169c4444a2d90aa 0x20ec3294a2f8b2e))) (q (q (w 0x18fc26584771077 0x28c62908627115a 0x1994333828b140d 0x18cc1c983bf0776) (w 0x1f641c883be940f 0xb2c4e147d99416 0x28ce1e083bb058a 0xb1451ac389077d)) (q (w 0x134a51bca331416 0x1f641dd4a398792 0xa9415880bc8fb3 0x28f601882f09477) (w 0xa9413d89ab05a6 0xbe41e083bb08ba 0x1b5e36b83d69357 0x287e1778a1f032d)))) (q (q (q (w 0x28fe25d84b91269 0x1312520c0e30989 0x157a4b6c15b12da 0x131406b82ef03da) (w 0x291614985ea9487 0x290e376889b1485 0xbc4522c47b1489 0x185c30d86550cae)) (q (w 0x292648782e4948f 0x196432b828d1211 0x292e31f86649213 0x26ae1b186291355) (w 0x9ea526c11f05fd 0x1a02527c2cb058a 0x8842be4a518232 0x29562f7866094a7))) (q (q (w 0x295e0f581e9049d 0x35249fc641127d 0x7343a74a59827a 0x176c49a4a5b8f5a) (w 0xe2c186493583ea 0x18ec1688315028a 0x254e0d5895294bb 0x238a52fc6331495)) (q (w 0xe4c3d04a618bae 0xc544ab4a63871a 0x299e23d85ea94cb 0x195a534c11f1145) (w 0xe4c52f4a6b8c86 0x29be23c80a894db 0x70e3a281c30f09 0x195a538c4090879)))))) (q (q (q (q (q (w 0x101444f4a7388f6 0x29de29588e094eb 0x1be253cc0d90d09 0x29ee005800f0022) (w 0x29f603683cf085d 0xef253fc21f0601 0xc541864a818726 0x29460918a509507)) (q (w 0x1e8a542c06d02b1 0x71439d4a87828a 0x50c4724a8983ae 0x17662ec855a9517) (w 0xcbc1c082710da5 0x2a3606b84ce8da7 0x22ca547c4e7099d 0x71454048b38c5e))) (q (q (w 0x19fc38685de9503 0x102c26d467f8b96 0x1b6a548c6370e1b 0x7e00f83d706e2) (w 0x2a4e168831505e5 0x1c421cfc39f1495 0x94254ac147027e 0x15fa54bc1eb03d2)) (q (w 0x1bfc3934a998082 0xbba37fc63d0aba 0xd843cc4a9b934e 0xd8c5494a9d86c6) (w 0xfc54c4a9f8c52 0x2a86390863c9533 0x1a6c551c7290c79 0x2a9e34e872a954b)))) (q (q (q (w 0x47c554c63d02b2 0x297c1c987b29557 0x2abe0368250955b 0xc54314836312ad) (w 0x1c8e391863c9563 0x2ace0d287270c79 0x11ac2b04ab584a2 0x2324414446788ce)) (q (w 0x11ac2ad4ab79122 0x2aee20585889573 0x2a0a55ec06d0859 0xd41e14a8385a2) (w 0x2b0600e8250957f 0x1c42561c63b1505 0x42c2694ac5821a 0x29ee4158a7a958f))) (q (q (w 0x2b2633986771059 0x1a22565caa502b5 0x20ba566c46108ca 0x2252567c6770cde) (w 0x23443da4aad955a 0x2b4e559825295a3 0xc0256ac5cb0ab5 0xddc17f4ad7823e)) (q (w 0x2b6e3198a4b15b3 0x2b7631e87090e4d 0x238a56fc47b11c5 0x2a7c01882170526) (w 0x225431483631562 0x2252570c249102e 0x1b34556811f15b6 0x19bc570863d0e56))))) (q (q (q (q (w 0xf12556c6731592 0x27342714adb8022 0x279c55649cd8cd6 0x2c007871c955b) (w 0xee2570c8690022 0x21aa571c3150712 0x27fa572caad0ce6 0x18bc16a80f9051e)) (q (w 0x51c27049ff9166 0x10ba573c63b081a 0x10aa34cc6990dc2 0x42c54943d387a6) (w 0x942370c62f06c2 0x12242bf4ae98442 0x2bae110859b14a6 0x133c268847507d9))) (q (q (w 0x136c028814895db 0x2bc600583ec95df 0x562579c6cd0e15 0x1754330467d8cfa) (w 0x187c17a4af58ba2 0x2be61f984e295ef 0x103456d4afb822e 0x3c38b4adb880a)) (q (w 0xf1257ec88f0022 0xfc42204aff81f2 0xabc121490b9216 0xf1a121c58d0b12) (w 0xa421d43c78ba6 0xfc421d40298886 0x2c0607c84d087e3 0x17fa51eca3d05e5)))) (q (q (q (w 0x297c4988b038566 0x2c1e022843c960b 0x65a577caef115d 0x47c3d44b098142) (w 0xf342ee855a9617 0x2c361f984da8bbb 0x1002587c47707d9 0x15c13244018086)) (q (w 0x2c4e11383009623 0x121624384850af5 0x121e03b80830df1 0xc2a58ac7130be9) (w 0x2c661178b17873a 0x2c6e06180230181 0x7ea58ec22f0615 0x8c05441fb850a))) (q (q (w 0x153a011c0c10186 0x4040b742858952 0xd7c4cf4b1f8112 0x18a417c499f9132) (w 0x2c8631a897285f3 0x1f661c686350fb1 0x137a591c3cf0855 0x137a592c4ed0266)) (q (w 0x169c3f44b278272 0x2040b74b298fc6 0x2cb609c84e09657 0x15ea597c5830bfd) (w 0x5ba598c5f107ea 0x27f2599c169008a 0x27742b849fd87ba 0x85e1478216966b)))))))) (q (q (q (q (q (q (q (w 0x16cc3f44b3785ea 0x27b615989ec9673 0x912520c3cf1481 0x14bc4604b3b809e) (w 0x1a9c3744b3d86d2 0x199c15489a8967f 0x25240e283930776 0x19944f689469293)) (q (w 0x1faa5a0c9170cce 0xf6c2654b438cda 0x133a5a3c4f1168b 0x1a44ed4b4989ca) (w 0x2d2e490857a93b7 0x1962486c90d12ad 0x12c0d44b4d8a42 0x78c51b404b8612))) (q (q (w 0x2d3e08389ea946f 0x151a5a8c5950ab9 0x7ac17e4b538952 0xee457189c296ab) (w 0x2b8e450871e9387 0x2d5e2658033099d 0xbbc17982d5157d 0x2d6e070815496b3)) (q (w 0xd845aecb5909a5 0xad40d44b5f8216 0x13cc4614b618cce 0x2d8e0d68a689187) (w 0x13325b2c71f0c79 0x137a5b3c10907ba 0x16225b4c11709da 0x101e31885f7080e)))) (q (q (q (w 0x2aea059c0b30351 0x3b41724abb8c6e 0x2416316890496d7 0x19625b6c63709c1) (w 0x7240b44b6f86d2 0x2dce047816a96e3 0x152a46fc63711bd 0xbba5bac1e109e6)) (q (w 0x13425bbc209063e 0x10441214b7987b6 0x2cf63138b3c96f7 0x19521f8c02907e1) (w 0x2df6312863f06ce 0x2df25bfc11f15b1 0x18fc4954b7d8bc6 0x261e4c387029703))) (q (q (w 0x1c0a5c1c4ab0a9d 0x11d42684b858d1a 0x104444f4b87899e 0x2e2e0ed854c9713) (w 0x137a5c6c51f0999 0x13725c7c4db00a2 0x50c2714b918826 0x2e5603481589727)) (q (w 0x2c0e3308b030cc9 0x2de25cbc3db0ad5 0x189c53b4b798c56 0x3fc39a4a7789ce) (w 0xd3c17240ff8c4e 0x2e662dc863c8e6b 0x19625cdc6250bd5 0x7842a549e193c2))))) (q (q (q (q (w 0x2e7e291854a973b 0x5b40b383210229 0x59e293854a822b 0x2e8609880f10d0d) (w 0x2e425d1c5af0c79 0x4dc4724b91826e 0x2e9614c85ec91cb 0x22ba5d3c5530ae1)) (q (w 0x19142834ba98196 0x2eb624786669757 0x2ebe313846d0995 0x17b25d8c1e10a9d) (w 0x4dc26e4bb3852e 0x2ede20e84da976b 0x4145dcc4e9099d 0x2ef631f89a29777))) (q (q (w 0x5b25dfc0f316f1 0x2f0e09a8bc180fa 0x132a5e2c63b0625 0x22b25e3c5210c4e) (w 0x8dc1874bc98a42 0x41431782f49797 0x2f3e1998658979b 0x2cb631d80491659)) (q (w 0x2f46168862d05e9 0x2f425e9c08f02d9 0x1bca5e8c3170412 0x216c007800b0022) (w 0x183c199830a97ab 0xa2c1ac895d06ea 0xdd616882ef05ea 0xbc25ebc63709bd)))) (q (q (q (w 0x2f6e1048bd985a6 0xc2a474c2c111d1 0x1242104bdd8c72 0x108621d84450926) (w 0x1a2a5efc6310b11 0x18c42c7468b8c72 0x2f861b787848b1f 0x15ec2bf82a10451)) (q (w 0x20de2a9883697c7 0x1d922cfc59f1661 0x1dd4005800f0022 0x1a1e07c86868ecb) (w 0x3a491c5151245 0x2222598c4a9095a 0x2c825f2c5a10b66 0x49c17f4b21922e))) (q (q (w 0x9ea5f4c8a117cf 0x195c32982970666 0x1e5c297885c97d7 0x2bf25f6c0e101d2) (w 0x2d6a57ec88f0016 0x941304bef835a 0x18ac5a24bf18062 0x2fce07882f8968b)) (q (w 0x2fd604784f502dd 0x2fde09c84ed09b9 0x238241bc5bd106d 0x29fc0fe48e18a3e) (w 0x1ad434286a7025a 0x125c2ff46a78d72 0x187c38d4bf9856a 0x1edc5e887c897f7)))))) (q (q (q (q (q (w 0x5525fec5a30b2e 0x4044f54bff954a 0xb4409a812f0dce 0x2c761c48b1c9803) (w 0x2aba4fbc1eb13ed 0x264a557c1e903d6 0x43451049938792 0x51c4784a218c5e)) (q (w 0x300e33887bc91e3 0x139c4594c059162 0x302633787c6980f 0x1c42fa86d50d21) (w 0x1b9a038c2bb0912 0x19b43e742bb846a 0x5745ff875a8913 0x5760d5811701ae))) (q (q (w 0x2ac410082571385 0x12243e887cd06c6 0x19cc3e746d5862e 0x1f3c15f8a569387) (w 0x2acc3e68a370e7a 0x164c18a86d50f6e 0x270c3e384890fa2 0x302e33a87ce8dab)) (q (w 0x1b5636a8c0d8f7a 0x288a607c2bd0f9d 0x1b9a608c3170202 0x300a609c135025e) (w 0x99c3e8822f12ba 0x81c0438c1105de 0x1b543e68c130202 0x300c3e84c11862e)))) (q (q (q (w 0x18a4609c95d1807 0xaac3e682f505de 0xc5c31a82d11822 0x305410089f4982b) (w 0x305618b8c110f9a 0x305e07881010dcd 0x30441878235182a 0x304618b82d10c6a)) (q (w 0x82413d83c70675 0xbb63e682ed0402 0xcee3148c050fa1 0xcec178836d1825) (w 0x1f34176839704f6 0xc3c11b83110556 0x99a176c31705a2 0x245a19dc207004a))) (q (q (w 0x1b9c02282670402 0x1b543e683070676 0x1f42183c0cb062e 0x16743e7433b8ce2) (w 0x1f421b6c1bb17fe 0x1ef455883978912 0x81c083877d06da 0x13c11b86e70f96)) (q (w 0x45c06583070616 0x1d6c18b82d105da 0xbb631a80d71822 0x1b9c183ca230675) (w 0xb4446a813b0282 0xcea1b6c2ed062e 0x52a46ac7cd127a 0xd04558c23501a2))))) (q (q (q (q (w 0x27d448b827b0616 0xbcc17786110402 0xc5c16887cd11aa 0xdb431a84d505da) (w 0xb4431a8b191822 0x81c131436d862e 0xc2c09f82a50dce 0x23c436a822f0556)) (q (w 0x2356168863b062e 0x81c511837504c5 0x1f34187813f0dce 0xc5c47882ed0daa) (w 0xdd646a82d10c76 0xd645ff80e30ef9 0x288410387c305de 0x4fc3cd86e7036a))) (q (q (w 0x1d6c3e68117028a 0x18ec18b88f11822 0x1f2c5fe88d505a2 0xdb43e28375046e) (w 0xbb4183437585da 0x18a419d4307862e 0x35419c827b051e 0xdd418883070dce)) (q (w 0x1f1431d88f111aa 0xc5c16887cd06da 0x34415d430785da 0xe0c1a083110616) (w 0x1844103820104f6 0x257417982ef0c1e 0xbb418b82d10f9a 0x271215dc3070f7a)))) (q (q (q (w 0xc1c3de82bb045e 0x22ca15dc2d1062e 0x78438d42ed89ea 0x1f44168866f0f8e) (w 0x1c2183c635153e 0x27dc2be857f057a 0x1acc4908a5704a2 0x1ef431e872b0e3e)) (q (w 0xc00081eb060e 0x8f43e5826f03d2 0x1f242d7839d0616 0x1d6c09c87c51802) (w 0xb4415d87b70556 0x8f44d740018c6a 0x295c60787bc8007 0x1edc31e872b0d66))) (q (q (w 0x26ec60440718576 0x1c454f87d10f9a 0x1acc12880670e7a 0x1edc31e81e90e56) (w 0x60f580010576 0x16bc3e580030f91 0x18d44f680010b46 0xaec3db86d505a2)) (q (w 0x18e411e8b168003 0x2f439e407185a2 0x1df45ff81b902ba 0xac08380250eb6) (w 0xa8c11d86e70202 0x35c1ce830b055a 0x1edc03887cb0b46 0x32c08b82d10576))))))) (q (q (q (q (q (q (w 0x631a80010556 0xc54038c6750f79 0x1f3a000c0010f9e 0x8ee3db815d8b6a) (w 0x1f344ae893d1805 0x12dc3e140018002 0x18a4179810504df 0xb4418c84890fa2)) (q (w 0x26344fa42a38002 0x2304149892b0a42 0xbcc3e688e30c7e 0x43148a3d05e2) (w 0x64e187c705a2 0x5b2151c2a3072e 0x78460b84ed165a 0x454f87c70272))) (q (q (w 0x1f1424487d11386 0x302c3de83150546 0x1ec03a82ce8003 0x11741528137022a) (w 0x305c08280fd0202 0xbe41e08bf30776 0x1d6190836303c2 0x3f62da82bd14ad)) (q (w 0x4565aa837714bd 0x3032151c8a116c9 0x22fc3cd407580ea 0x45c09587bd00ae) (w 0x1acc18080fd152e 0x1edc31e872b0d9a 0x1eec03a87c503d6 0x22e43cd42ad8002)))) (q (q (q (w 0xc0215dc1170256 0xc1e31e82bd95c6 0x2f64474431183d6 0xd8c0f083c104ae) (w 0xab403886290f9a 0x2a5a038c5930f9e 0x1cac15d86b300ae 0x1f143db863d0622)) (q (w 0x95e00087bb00ea 0x1ec0e58c1702d1 0x45c09582bb0f36 0x1eea0e5c0010f76) (w 0x95c0e580010622 0x195203ac0750f8a 0x2d620e5c5250bd6 0x1f3a12bc93d182e))) (q (q (w 0xaee03a82ad8b4e 0x15c4119823904ad 0x1f2c047855304ce 0x1f3c2d9859d0f82) (w 0x1f3415d87c90412 0x8ec03a80710c52 0x44373407180ea 0x1f3a03ac00b001e)) (q (w 0x1ef40ae8ab301fa 0x1c419183210f6e 0x3f6318866480e3 0x13b43e284f304dd) (w 0xab43e4407180e2 0x102c2bf87ca82bb 0x1f1427584dd07e6 0x1c7c08b81271242))))) (q (q (q (q (w 0x1d6c0f5863d0622 0x95e00087bb00e2 0xddc3db831f0775 0x1e6c5aa8aaf03a2) (w 0x1cac08f86cd0d66 0x43dd863d0622 0x1c43ad82570f82 0x660587bd06c6)) (q (w 0x9ec474823304c5 0x1f2c18f820917b6 0x1f3c2da859d0f6e 0xd8c31487cd0bc6) (w 0x82411d40718b26 0x1c432a861d0ada 0x302c3de83630c52 0x40ae80010b26))) (q (q (w 0x1c609383008003 0x1f1a0aec4e716f1 0x6000823b9386 0xfaa12bc5ef0ccd) (w 0x4145fa426f88ee 0x41cb42ad83c2 0x18b41a98bda8003 0x6e40ad42bb863e)) (q (w 0xce627788e48623 0x134a19dc5a30c79 0x15aa1b6c62b07b6 0x7ac038437588e2) (w 0x11fc14c85ea80e3 0xe7627b8984872f 0x195a36ac90f1541 0x13cc48f46e78a5e)))) (q (q (q (w 0x12243e886770f8e 0x4ac3cd84b70f86 0x1c9239ec1eb0602 0x72411d872589e6) (w 0x4ac3cd873d0f7a 0x12dc3e181eb0602 0x1cf63ad84890fa2 0x8ec31384f31409)) (q (w 0x1b1c48782e701ae 0x12dc3e181e90e7a 0x43dc84890fa2 0x245c525473d8eb6) (w 0x230445682970f37 0x148431387cd0c6a 0x1f444e187c70f6f 0x1eec25b87c30912))) (q (q (w 0x18e4001473d8e7a 0x1c43db87ba8007 0xd0c17186bb1142 0x189c0f485211182) (w 0x12243e884b70f86 0x8ec39e80010f72 0x1aee14685ea80e3 0x237a03ac7cd00e9)) (q (w 0x123c03a473d8262 0x19842a785150a4a 0x18cc31f81e1173a 0x19cc3e386750f7a) (w 0x1d63e780710f8a 0x1f1403a84ed0475 0x189c373407580e2 0xb8c4b783430f86)))))) (q (q (q (q (q (w 0x8ee00087b903d2 0x1f1433a89a30f79 0x18fc373c7cf00e2 0x454469823a8f6f) (w 0x1f143db87bb0c7e 0x45603a875b00e2 0xddc46c86e70f75 0x1df407081eb1496)) (q (w 0x1ee403a875b022a 0x1f1431981e90002 0x2782000c63f00e2 0x43e840718a4a) (w 0x11fc5d240018912 0x4562758a8a80eb 0x2efa0f4c4e71689 0x18bc5dd41eb89ea))) (q (q (w 0x11fe277873c8477 0x2b1a244c3171445 0x165c2bf46e78c5e 0x1d6e2cb857c8e7b) (w 0x2d1a3bec5971531 0x11bc5d747b78c56 0x1bfe2cb86fe8f73 0x291a3ddc4eb16a5)) (q (w 0x16c453e47bd8c1e 0x1f0e3198b048f83 0x2d7a3e2c62f16b9 0x18cc4e647c78c5e) (w 0x1f2e31a8b408f93 0x29e23e6c59b14a5 0x1d9a3e7c00101be 0x201a3e8c9a51266)))) (q (q (q (w 0xe5c0cb48b9950e 0x23f431e48bf8cb2 0x31c54c86c291a7 0xb9c171829d065e) (w 0x1a3417e8301049e 0x411086cd0d66 0x93c14082e2853b 0x884359868d053a)) (q (w 0xa7400b82e6853b 0x28fc1eb429d8d1a 0x423486e90db2 0x19ec25c86d68d87) (w 0x109423486c30982 0xa74381855f0aba 0xf43e685cd15d6 0x8842cd857f04a2))) (q (q (w 0x7e4173429d8002 0x130623b8658884b 0x1b0e1738b850abd 0xfb21cfc635073d) (w 0x1b5e5c380350ace 0x55a36cc3f70af5 0x18fc07e48d5824e 0x18fc31a862281fb)) (q (w 0x23c629488be91b3 0x7a47ec03b0451 0x40ad8159018e 0x247e57182fe818f) (w 0x24ce08f892b8c7a 0xf361e685db0ab5 0x133a4b7c10d15fd 0x10ce4b784d30866))))) (q (q (q (q (w 0xc024c2c63309c5 0x9fc0ff41298252 0x9fe0808b2a83ff 0x263609880f102d1) (w 0x41431782171799 0x13cc0f0816e842f 0x26be1578260934b 0x223a4ddc6731129)) (q (w 0x16b442649c38ce6 0x26ea422c8451102 0x27861b189cd8cde 0x240a4fac5f90b1d) (w 0xbbc10082790582 0x9ea4fbc321020a 0xbcc16989f71386 0x278417782010c5e))) (q (q (w 0x22624f0c321020a 0x80447483b910ea 0x18bc17982ef05a6 0x278443a8321020a) (w 0x27de336887693c3 0x288e1b18a0590f2 0xb4c10088e91205 0x18bc51182f305de)) (q (w 0x2734190810510ea 0x265a481c9e106c6 0x265e31885910ba2 0x128e25384a31099) (w 0x1532253c4e5178d 0x8dc4e249e18952 0x12426e4a238636 0x73c0d14a47808a)))) (q (q (q (w 0x12bc255800a8347 0x20ec2f1865294af 0x4840da815894f3 0x24d60008934836b) (w 0x1233dc0010cf5 0x451f40058002 0xdc60008370947f 0x1a12340c0010d01)) (q (w 0x435c46858002 0x1ad600086b48d73 0x7a138c00104e1 0x4369401f8002) (w 0x29460008a508da7 0x8aa000c0010d4d 0x982115c6850d5a 0x19ec34846a78436))) (q (q (w 0x3c3df407380e6 0x1a4643a80110016 0x1f3253ec3710891 0x18f438f892104ae) (w 0x19cc3bb4a878b36 0x2a5e28a876d1517 0xaf631e82210579 0x1484557c6730ed9)) (q (w 0x18cc3b584b70ed2 0x2b1e52587771192 0x1db429084b70ed1 0x24c2545c8c91516) (w 0x2a2c3b54aeb8c66 0x26fc5574aff95d6 0x18fc17882d515de 0x2bfc32f8a8b0ed6))))))))) (q (q (q (q (q (q (q (q (w 0xd8c31488e30526 0x2df43bb838d0726 0x197e3ba8ac71132 0x1db402b89930fa1) (w 0x226c33982530ab6 0x27e438587070d66 0x1dc406082210f9a 0x17dc249848f092e)) (q (w 0xc7c1d68a970eca 0x1dac2d3865f1176 0x1dbc57f85ef1516 0x1d845be828d0532) (w 0x1ddc563838d1132 0x2324471847b0bae 0xe943ba862906c6 0x1c1e15188aa8cbf))) (q (q (w 0xe4c3b088ab0eb1 0x137a385c377071a 0x11d426047cd827e 0x6cc0dc877a8983) (w 0x264e07087889177 0x26c05e49bf81d2 0xef24fcc081149e 0x2c7a545c297051a)) (q (w 0x105c2c64a978642 0x2502557c6370472 0x25061848991045e 0x2646080831913d5) (w 0x20ba1a4c34916d5 0x29f2563c6750cda 0x18e45e54aff8796 0x40c27a84cc960b)))) (q (q (q (w 0x9421e4b1787ba 0x288258cc3dd099a 0xe3440a4b2b862e 0x2d06336888e965b) (w 0x2d16395868d05cd 0x173c2ea86250ca9 0x2d563188af4968f 0x173c31585bb172d)) (q (w 0x189c32a4b5d8ba6 0x1a425afc5cf0baa 0x19b44494b858cde 0x2e9615182fc972f) (w 0x19525c9c4171725 0x2ebe2e785d50c52 0xe9c5d78b411125 0x2eee1108ba49683))) (q (q (w 0x2cb61bb8b2d0b46 0x45c09a892b1029 0x1ec447816d0b3a 0xeac1bb8b2d0fce) (w 0x2cb65aa8887075e 0x5b4270808f0839 0x216c25b8ae10262 0x175432a86270c1e)) (q (w 0x173c22d845708a2 0xebc1d5888f172e 0x2cb43728b55074e 0x5b4065816e972f) (w 0x6941298057177f 0x205411082fd0d92 0x2e5c3f385a3071a 0xddc15c8b2d0dca))))) (q (q (q (q (w 0x2d5444383af0756 0x1b163628252965b 0x9743f3822105fa 0x9762c982b900ae) (w 0x1b1611086c505fd 0xc413385931255 0x45c1bb808702de 0x91c1d583af0e0a)) (q (w 0x2054596800704f2 0x224a5cbcb55071a 0x21fc3ca8b470e6a 0x5bc0f980d701f6) (w 0xae42c9825d049e 0x694363890f0442 0x1c1408b82ff0d92 0x21fc019856e81f7))) (q (q (w 0x15c0f681f302de 0x3ec2d186c5049e 0x88417f86c9034a 0xe3440a8b970fce) (w 0xae45968705022e 0xebc1d583770b9e 0x20045aa8887074e 0x88417e40fb9682)) (q (w 0x13cc5c28892849f 0x116c22b845116be 0xeae25b885a84bb 0x270c348425d84ba) (w 0x114412e8ae109da 0x3ec1d3845b08ae 0x9762ce888e81f7 0x2ffa181c2210605)))) (q (q (q (w 0x2dfc40a46c581ae 0x1d941c987b1071a 0x114422b845b01f6 0x2d54443825d0546) (w 0x11460d9815881f7 0x199a22bc0e902ad 0x3ee07d845b8ba2 0x1cd61858b3b0619)) (q (w 0x85a4c3c9870ab9 0x40c4d2421785da 0x2fba044c08905db 0x3843ca4b2d8d36) (w 0x269c5d7479591a6 0x240a13cc2791126 0x49c34742ad855a 0x2d0633888929677))) (q (q (w 0x2d1e01980cd0789 0x194a5aac5230a99 0x2d7e2e785d50c4e 0x2e1639586cd17cd) (w 0x2e5e290862716ad 0x13125d7c675111d 0xb4418542e185c2 0xa0c143855c9797)) (q (w 0x2f363198660850f 0x20aa5edc5d10baa 0x3ee07d8baf975e 0xc2a372c0310dc9) (w 0x2e3c5db4bf38c2a 0x2fd61ff857e976f 0xbf25fec3770ccd 0xbc2600c72b0d9a)))))) (q (q (q (q (q (w 0x952601c60f0c36 0x1abc2be4c0580da 0x1a1435646af91e6 0x3a452446ad97c6) (w 0x29260998bd691e7 0x1e525f1c1f305c5 0x1ac23cac34306d2 0x17562e885d50c6a)) (q (w 0x156a358c0310429 0x15220fdc55f03f6 0xf542af4c0989ca 0xffc39e41f583ea) (w 0x189c54742238446 0x2a3e07488d287ab 0x1a02605c06d085d 0xc02606c6b5043e))) (q (q (w 0x4941b84c0f8442 0x14845af411b8236 0x167455d888696bf 0x17462e985d10b26) (w 0xefa2e9c6330cc5 0x1e544004abb8636 0x20ac30788e304f2 0x1dd42e7867515ea)) (q (w 0x21a213cc893111e 0x2d742e8885b096e 0x16cc443887f1096 0x223c13c859d0b4e) (w 0x152c25884f884f3 0xe2c55d45cf8a9a 0x223c33682788ba3 0x1dd62948b6e84f3)))) (q (q (q (w 0xddc1c988ab0f61 0x18f439586cd08b6 0xeaa22dc5d5102a 0x21d44158b4116be) (w 0x2f6c43443ab88b6 0x16d444743ab8756 0x9741d5445b8756 0x2efc372826a84bb)) (q (w 0x13dc047839d1252 0x221c1d5859301f6 0xc9443a81e104ba 0x3ee22d87e704f2) (w 0x3ec42585b3111d 0x2fd207dcbaf0756 0x13bc5b9425d844e 0x3ee4e180fa84f3))) (q (q (w 0x94a1cec4ef17a5 0xeae201803d0086 0x21dc3cb8b811429 0x116e125857c8807) (w 0x1eca201c6750805 0x19d450a8817073e 0x1b9629488c08bab 0x1e8a3cac36317c1)) (q (w 0x29ea3d8c807073e 0x27123f3c5170a4e 0xc544e24801809e 0x20ae0ed88f0902b) (w 0x7fe12881ff04a5 0x1fb43cf839f1009 0xd4413886ce84a3 0x9c61b4882a84a7))))) (q (q (q (q (w 0x29a1a8ca091009 0x13e425484b10016 0x152c14c85e10c82 0x189432b854d032e) (w 0x76c294877506d2 0x19cc40146cf81f6 0x212e33987e89057 0x216e3af865f0ef1)) (q (w 0x21e2434c3630781 0xe3418648759192 0x9042c6487f863a 0x223e00b8ac0910f) (w 0x20ba449c6251181 0x18d443f48f1942a 0x270e31a831290ff 0x5a22a8c1e10aa1))) (q (q (w 0x3ec5904169863a 0x245e07d89169577 0x142e287850b0dd1 0x292a287c9171385) (w 0x224a4e1c635122e 0x224e07d87791416 0x1ffa43ac8750ff1 0xc8417747ff956e)) (q (w 0x2a6e1908a9a956f 0x205c2f186350f35 0x3ec312863f0ca6 0x21cc29487928f37) (w 0x2b061c68a4a8f27 0x204c4128af58c6a 0x2d061bb82569643 0x195c3c8852910e1)))) (q (q (q (w 0x18fc332860f0c62 0x268631a89a096bb 0x1fba5afc2210b01 0x24c25b7c7ed15ea) (w 0x24f45b9c6310bf2 0x18a446488c1104e 0x267c1dd4b8181f6 0x2ebe07d832103c2)) (q (w 0x2f4e49885f715f9 0x3ec44c4bdb8c62 0x9ee07d827a9133 0x1fc245ec0fb1179) (w 0x3ec1ae47f181f6 0xd6607d835886bb 0x257249cc0fb1271 0x3ec4d4495d81f6))) (q (q (w 0x26ce07d89b29353 0x53a4dcc0fb1371 0x3ec505414f81f6 0x24f607d893c9417) (w 0x27ba50ec0fb1439 0x3ec4c549ef81f6 0x2e07d800a9317 0x28ca4d5c0fb1355)) (q (w 0x3ec4c74a3381f6 0x242607d8908931f 0x3a527c0fb149d 0x3ec008400f81f6) (w 0x2bc607d8af08023 0x1f624cfc0fb133d 0x3ec56d47d981f6 0x1f2e07d87ca95b7))))))) (q (q (q (q (q (q (w 0x28da4a4c0fb1291 0x3ec4864a3781f6 0x2f8607d8bea921b 0x2cc2474c0fb11d1) (w 0x3ec52b4b3181f6 0x27e607d89f894af 0x25024acc0fb12b1 0x17e44d340fb81f6)) (q (w 0x25061c986670776 0x23143b681d10eb1 0x199c5fc81a8918b 0xe3438d87348353) (w 0x2a4a38dc2d10c6a 0x7843c6473586c2 0x12b42a74beb83a6 0x3046005801297eb))) (q (q (w 0x208a1bdc37b0d71 0x282c1dd487590ea 0x4439649f393e6 0x245c332472d8016) (w 0x19d440b4c138c6a 0x305e0088710982b 0x12b42548b310016 0x306e2fb89309833)) (q (w 0x307e4388c1d8c62 0x2c008800f0e5d 0x1cbe28a852517b6 0x1e5a610c4711075) (w 0x1982611c82d038a 0x71439c4c258c3a 0x1de20e1c1c3039a 0xb044d449cb9396)))) (q (q (q (w 0xc6c1c683bf0776 0xd7c44c4c2783b6 0x30ae1df83c11853 0xb1c4ae88990775) (w 0x3042615cc2b0582 0x2262608c011001e 0x30b61dd83c1058e 0x2faa617c0590859)) (q (w 0x19b44024beb81da 0x1ed44a487989863 0x30d633687109867 0x30de45e88e9076d) (w 0xbcc3f882d311d1 0x30e6314836305de 0x30b461dc35711d1 0x1baa47dc1c911f6))) (q (q (w 0xefa375c00b0022 0xd5c61ec89911d2 0x78461fcc2d06ce 0x310e1b486e49883) (w 0x242415d86430395 0x21a4160845d11d2 0x23a20e5c62906c6 0x11761e083bb0706)) (q (w 0xd5c50588e91469 0xb4c506486988ba 0x189445f4a358c36 0x239a622c63f0cae) (w 0x66c55848e78c1e 0x9ec16b83410616 0x2cd207dc63501f6 0x16f45d34ab18b82))))) (q (q (q (q (w 0x2c0078c16966b 0xd141a386b8974f 0x2f842928764868b 0x24c452585f90bee) (w 0x100a1a3c63f0c62 0xe640d444038cee 0x6a650e827b0c62 0x200a1ccc3a116c1)) (q (w 0x1d7a3b2c77701d2 0x2d864a5875701da 0x1fa20d4c3990351 0xd7462243998cea) (w 0xc7c0ed8c2a982f 0x24b64968762988f 0x312631682091669 0x30f260acc15100d))) (q (q (w 0xd56616835506ca 0x2fba1b2c0af0179 0x5d413d4c3d8242 0x31361928c3e9897) (w 0x1d8a3d0c1d10f41 0x313e3b0877915ea 0x484628c1ad17fd 0x20de41b882698a7)) (q (w 0x1fac3ea839f0f39 0xe6c1ca827a98ab 0xe6e61d85d0872b 0x236a2e8c85b0ec5) (w 0xb1c07d48db9162 0x3ee1c683b90582 0x205a61dc4930cc1 0x31664e68c5795ea)))) (q (q (q (w 0x1d8c08b82d111b5 0x25ca46dc1171162 0x195a4b9c6310bf2 0x2ac262dc629127a) (w 0x2dcc60b4ab18412 0x1d6c300855a982f 0x12ac2578ba68eb7 0x14a460b4c5d8eaa)) (q (w 0x1bae00786ea982f 0x9ea396c00f0e59 0xb445824c5f8706 0x318611b8bdc960b) (w 0x6540bac175186d 0x11f416680a6986f 0x22f461b8193076e 0x1e84408417582ea))) (q (q (w 0xe6e1cd845c8327 0x18a41b189bd11f1 0xe6e0e8839a88bb 0xaec2e088e904d5) (w 0xb1c45e47a18412 0xd5c474814e937b 0xe2462f414f86ce 0x8c403d8260986f)) (q (w 0x318e27b8bc298bf 0xdc257fc3d115fd 0x234a632c0dd01ce 0xa0c0fe4c678686) (w 0x9c6367827098d3 0xc2c130828b122d 0x1db2635c6350d9f 0x1d62636c78d01c6)))))) (q (q (q (q (q (w 0x25aa3acc77b01c6 0x23dc0ba496b840a 0x15320bac361112e 0x20ec32988f788e2) (w 0x17b42b74c6f8c7e 0x31ce2f1827a98e3 0x17aa63ac1e10395 0x1ec3884c778a4a)) (q (w 0x91c5f84c79810e 0x15b4019826e97e3 0x80413d426f8ae2 0x31ee17982ef05a6) (w 0x17ce2f982250af9 0x2ac655889050785 0x31f628b85270021 0x96e12f825b0185))) (q (q (w 0xd7212fc69902b1 0x275c13746998566 0x82460149d796ee 0x14542928c1096ef) (w 0xeec2f188bc9807 0x1740ab4c7f8caa 0x81450882649903 0x183c30c85709423)) (q (w 0x32164d683c49907 0xc3a643c29f0da5 0x76c1aa4c89825e 0x74c4d483c086ab) (w 0xffc1fe8a7c9917 0xb24161827a87fb 0xb261bc837a8587 0x94a1bcc5e311c5)))) (q (q (q (w 0x18fc07d42538506 0x9aa07dc31b10d2 0xd0c4604283811a 0x32361ae865686f7) (w 0xd1c5b9851517c1 0xeea1a3c63f1496 0x26f41dd4c8f917a 0x53e0e8814f0782)) (q (w 0x24224dec9210539 0x13420d4909854a 0x1bec35989bc809b 0x1bee0f9855d0e06) (w 0x19944decb7d1131 0x324e1b488c09923 0x27ca4a8c1bf12a1 0x27ce3d2838b03a2))) (q (q (w 0xe8449e83791439 0xa3444c43799496 0x74c49788e30776 0xabc2ff41d386d2) (w 0x24be0e88c8e8743 0x15c250ec1d10f39 0x1632647c3df0426 0x22645254c95809e)) (q (w 0x279c5944c9796fa 0x326650b87da9653 0x9a264dc2d717b9 0x18c464b4c9d91d2) (w 0x21dc2d3886e993f 0x328e2fc858a9943 0x1f4a652c5b51111 0x1f92653c8030b6a))))) (q (q (q (q (w 0x82c59a47e5994a 0x7d414e43df87be 0x1b2444d81a50e12 0x17fa0d2c1f30d8e) (w 0x293c05341f58552 0xd9c44c8972814f 0xc6c1cd429d9416 0x49c09081928553)) (q (w 0x256c634889c8737 0x1c2607d88168d93 0x25ce3fe859d1005 0x21ee440859d10f5) (w 0x275e18f820913ad 0x2cd628a852514f5 0x328a634c5b31059 0x328e318827b12b2))) (q (q (w 0x15720d2c1a5049d 0x190c639424f8b36 0x329602d815898e7 0xd7432b8c730cb1) (w 0x31ce199837286bb 0xd72610cc210ca5 0x17e40014ca98a52 0x32b60f782e29957)) (q (w 0x2a42537c02f14dd 0xb445954caf89d6 0x264616889909657 0x2c125cbc4e5172d) (w 0x16a41e64b05862e 0xab619082ac879b 0x323a2d4c31f1871 0xe9c4864c398c5a)))) (q (q (q (w 0x243631b84e2874f 0x30aa3d0c31f0f41 0xc7c0e54c2b863e 0x31d61928c748397) (w 0x21a247dc32511f5 0x18941ae48698636 0x323e3128ca886bb 0x28d2219c62f0865)) (q (w 0xc5438d4a3585a2 0x5d618f81748e37 0x275a558c62d1561 0x166c35749d78c5a) (w 0x32a60708c528d5f 0x31124a0c1d11281 0x166c37d4c458a52 0xd1e31883468df7))) (q (q (w 0x31fa49ac5cb1269 0xc541d34c7f8c4a 0x1b662cc86d8874f 0x27e23ecc31d0fb1) (w 0x13b452449f983ba 0x5d60e281749493 0x23523adc5a70eb5 0x19453e4cb180da)) (q (w 0x1aec1e04065893e 0x187c18946bb8caa 0x2bcc2bf4cb38c2e 0x10a4032842a95e7) (w 0x29cc47140658b6e 0x29ce34786948b6f 0x1d9a65ac2c70bd5 0x38c3bf47318e62)))))))) (q (q (q (q (q (q (q (w 0x2dcc49e4cb78eba 0x78419089aa9973 0x1dc407187909357 0x32f649e8c7a9977) (w 0x1fa265fc8330fb5 0x21da660c59d0b46 0x1f8a661c7e10b6a 0x1f8e4198cbf0b5a)) (q (w 0x20ce50b8b391931 0x2ce657e85150f35 0xc3630c86210619 0x9ea64cc6291979) (w 0x29ae314893d14d6 0x328a43dca2f10f5 0x21da517c62105ae 0x213265ec6750cee))) (q (q (w 0x211a65fc777011e 0x206a423c84d0b3a 0x190441d4cc5921e 0x146429586ea998f) (w 0x332e14e88c09993 0x22b2666c0310999 0x20e6313863f1072 0x9ea667c34305c9)) (q (w 0x14945ea4cd1847a 0x16ec3994cd38a2a 0x24241e04cd58aa6 0xa9413d49098776) (w 0x14842948788854b 0x33661e686e899af 0x4844f980690e75 0x6ac0aa815b022e)))) (q (q (q (w 0xc6c0a78a3710d2 0x3ee14e80fa90d3 0x123c15b8c4b034d 0x27ce2908cca834f) (w 0x3232385c70b1495 0x164251bc6270a5e 0x441e14c4b8bf6 0x32361f383e1001e)) (q (w 0x1e2266dc1db1211 0x1184215427184e2 0x4960928ca499bb 0x14be297864112c5) (w 0x60f981ef0001 0x1d024b1c36919b5 0x27cc3c647418372 0x13c441e49f38c4e))) (q (q (w 0x13ea652c78d0f0e 0x49c4ba4cdb87ba 0x337e19a837292eb 0x1c2a617c4a5185d) (w 0x125c02a470b8c62 0x1efa20ac4150b22 0x2f2670c0f30206 0x333c4844ce3815a)) (q (w 0x4b453f4909900e 0xfb61f68bc699cb 0xf6c2e08bad0889 0x17f43334bc7937a) (w 0x33a650583a919cf 0x174210bc61b042d 0x109233cc7770cf2 0x12f425083fd01d6))))) (q (q (q (q (w 0x1bdc26b84bf0a7a 0x1c7c394868d0de2 0x22344f4863d0e56 0x1a9a075c7b30a72) (w 0x23043478219076a 0x142438f8b171072 0x205c4f480eb0c7a 0x16fc440888915ea)) (q (w 0xb7c31385930b82 0x6ac59e8797011e 0x30fc0ee875311f6 0x25e441d4219864a) (w 0x2bd407585091842 0x18fc313887b1102 0x3ae4448b3d0f2e 0x2f1c22287b90969))) (q (q (w 0xebc49d44b587b6 0x238c2958a4b0bd6 0x3ac318829d1996 0x7743a98219096a) (w 0x23ec61f808f0356 0x19cc41687e9064a 0x261a075c53b0c4e 0x8660f986af0c02)) (q (w 0x175c471834305c5 0x1cac34681f30dfe 0x303a25ac5a30c7a 0x132a353c81713d2) (w 0x1a9a357c6270a32 0x6a2353ca4b0c6a 0x205c1108301022e 0x2df435381c90fb2)))) (q (q (q (w 0x1b3425a8881137a 0x189c2d1863d0e56 0x220448f8ba2896b 0x26f41c9881713d2) (w 0x18c45258ac106ee 0x19cc41684b51112 0x270431e40eb81d6 0x2bd43d9853913d2)) (q (w 0x2f9444483f7096b 0x1c8c37a47b991f6 0x327c28488450a7a 0x1d4c25187b91996) (w 0x1ecc0d581dd0a72 0x189c19288fb187e 0x88462b44a3909a 0x1c5a37ac88113f6))) (q (q (w 0x95c5af472381e6 0x7243ec88170f73 0xfdc37a89bd0d4e 0x1c7c490872b0d9a) (w 0x22ac3d946a79732 0x2b041bb8393102e 0x1a9c44486311496 0x20cc5cc872b0d9a)) (q (w 0x213441684a30fd2 0x3ae33b80eb0ce6 0x1a3a251c34b0da5 0xd0c38446a78442) (w 0x196c2bc82e515ae 0x330448788a10de2 0x30f465486970d2a 0x22243bb80e109aa)))))) (q (q (q (q (q (w 0xc041a58c868da7 0x22841728be70deb 0x55434b8695121e 0x205a384c0e1024e) (w 0x1b4c3d98709073e 0x2cf43cb81bd111a 0x2f4a369c777105a 0x18c466585190a56)) (q (w 0x3ac339882d0da6 0xb92075c6270cee 0xaf235ec1550d7a 0x4ac35347098b46) (w 0x22ae06b8cc48d4f 0x4ac5f38b2d0d95 0x24ee1d286d2923f 0x21344e78be50969))) (q (q (w 0x24ec27a84d51112 0x211427a8776896b 0xddc40b8707123e 0x1ecc64f8a4b15ea) (w 0x2cf425a86310f2e 0x1c7c49087b8896b 0x33044e788170c7a 0x23ec27a87d90fd2)) (q (w 0x135444486d30392 0xe4c07e8393074a 0x3ae0758673096a 0x2b2225ac1270e11) (w 0x1a9c5b240eb81d6 0x2fa433c46a79982 0x2e8c149871f1536 0x22042f583770722)))) (q (q (q (w 0x22243188c9f1496 0x16a440b87e90d4e 0x1ecc4018649153e 0x15e444446a78ce6) (w 0xddc525863d0c62 0x1a3c5f4872909ae 0x55434a869b0de2 0x19e462b87b30242)) (q (w 0x14ac35380d7020a 0x23240d8853911c6 0x200c3cb87b306c6 0x3ac3138649167a) (w 0x270c40341b18ce6 0x19dc0d8882c8af3 0x2a1c3f441b18ce6 0xd8c2ab87bd063e))) (q (q (w 0x197a33cc6311112 0x45c09381a90392 0x1fa46608221060e 0x22045be827b0576) (w 0x18c42fe88890cf2 0xe7c52588170cce 0x232428c852b15fa 0xbc21cfc3931006)) (q (w 0xe7a33cc31f0402 0x20b40d8867301d6 0xe8a075c6770ce6 0x134a0d8c27304ea) (w 0x3234008800b021e 0xb721cfc6270bc2 0x33e31184d3019e 0x1acc346888f1035))))) (q (q (q (q (w 0x7cc37d824f0e06 0x1d0a127c2210b36 0x182410c42dd80d2 0xc0210cc221049e) (w 0x784392424f95e6 0xda445a878e8b37 0x8844fd46098686 0x1a9e0d586c48d1f)) (q (w 0x1b4e28c852b0d21 0x2e5237dc3910ccd 0x2d5c1f647038372 0x26021f6c5210c4e) (w 0x328431e872b0d1a 0x1c9631388c10686 0x1db43a1c0e111a5 0x11dc39247bd91f6))) (q (q (w 0x192441d8875115a 0x307a392c63f0c4e 0x1f6657a88110432 0x307a447c1051535) (w 0x223c3b68127057a 0x238c2f582730526 0x19243ec87f906c6 0x14ac4378ca10c4e)) (q (w 0x1c943698af51022 0x3ac43b8cbd1046 0x238c65a83b88fb3 0xddc1928c3f19d2) (w 0x189c65487070eda 0x20446508b3d0f1a 0x3ac65e882315ea 0x1db42518be6911f)))) (q (q (q (w 0x223c3d588fb0f7a 0x1c7c36689210be6 0x1e34439863d0e56 0x1f842958ca1167a) (w 0x1b4c57a88110fb2 0x21dc65e88230e4a 0x1eaa392c0eb10e2 0x292c1bb83930e0e)) (q (w 0x204465087250c62 0x3ac65e882315ea 0x6ac1cd8bfe8e4b 0x16a4615876d01ae) (w 0x1f8439287f91206 0x208c6508af50fb2 0x1921cdc0eb197a 0x4a406b85f11472))) (q (q (w 0x88467282e516be 0x2484395868d0d9a 0x18f439486e30e3e 0x23140d4406587ee) (w 0xc0408b812b0f56 0x18f425a872b0d9a 0x49c12745f18442 0x1c960938306849f)) (q (w 0x18c44388cc30be1 0x2bd440887e11496 0x17c64118b7d137a 0x189c357816309a5) (w 0x33840b284ce8d5f 0x15942b48c5f04d6 0x1db41928c3f0d5e 0x1ef416087ab1952))))))) (q (q (q (q (q (q (w 0xd0c505859d0d22 0x22b446088710bc2 0x192436988751996 0x2cf43c688770c4e) (w 0x282a357c5f11046 0x95c5a547bd99ce 0x60c0f5884307ee 0x1ef41dc88e90682)) (q (w 0x2cf431f88fb064a 0x18c4438861b08aa 0x18f438f89bd1496 0x2f9c37a88d28307) (w 0x1db465480e1024e 0x18f439586cd0306 0x204459e878d10e6 0x2dda0c1c82315ea))) (q (q (w 0x1fe212bc363063e 0x21c42ce82570306 0x17c43578a4b0c62 0x32f4411839b137a) (w 0x22220c1c0eb10ee 0x220466581f30dfe 0x13cc2a8439b8fd2 0x17c60f98b508aa3)) (q (w 0x1dfa357c75d0ede 0x1bd617284b501c2 0x1ef63bf8ca918a9 0x1bd43de85f10c11) (w 0x1a341a186490d5e 0x18f4390889b0e56 0x182638587708be3 0x22d4357c9f30f21)))) (q (q (q (w 0x175c1cd85f10c12 0x189c46083431792 0x1cac34686cd167a 0xe6e2908b290c7a) (w 0x5622f8c1270579 0x4840d685ef08b6 0x1fb4128870b9576 0x332c3fe8b510be2)) (q (w 0x1fec3c0880310b6 0x226c490839b0fa6 0x1cac390871f0d3a 0x175c41c86490c7a) (w 0x232459e8b291792 0x189c31f8c210aa2 0x2f8c44042518a42 0x2f8c412439b8fd2))) (q (q (w 0x1a341cd86750fae 0xe6e594863d0e56 0x148427988ef1151 0x2ffc094801e8f7b) (w 0x1b3409382210d1e 0x1c7c49082230e56 0x17bc22d41298c7a 0x205c2ea8abb036a)) (q (w 0x12dc37f855b0252 0x1c8444d872b0d3a 0x4a631e871f1242 0x6ec0948b731111) (w 0x29ac20187bd0eee 0x200c3f4882d1102 0x117c5948839096e 0x9441cd863f1076))))) (q (q (q (q (w 0x1484460834301d6 0x60c5e485d70c4e 0x13cc08288a88253 0x1c2c3d841b58a42) (w 0x1a745a885f1100e 0x2484390889b0e56 0x231c5c0863d0e3e 0x20943f78795036a)) (q (w 0xe6c09486750fae 0x175c41c84b70c92 0x148446083431792 0x60c1288b290c4e) (w 0x2dd43bb412981d6 0x2ce46658889096a 0x2f242f086270fd2 0x19430441b58a42))) (q (q (w 0x1d743b98c4f0ece 0x1b341d286270c92 0x2422032c63d0e56 0x1e0c65480e10326) (w 0x18f4395868d074a 0x1bd407086ae8327 0x1a34032819305ca 0x23041a1863d0e56)) (q (w 0x2bd459e86270a42 0x64e110824e80cb 0x2dbc66587fd1362 0x6d403285d10fa6) (w 0x13fc1d286270c92 0x166c1cf87b71066 0x14844648b3d1792 0x23242cd8af50652)))) (q (q (q (w 0x3fc66f40658a42 0x14844608bab1186 0x29ea07fc4f30c4e 0x93a0dacafd0cea) (w 0x2dcc444822107ee 0x2ce43bb884d04f6 0x64c40342238fd2 0x2dcc41383f71826)) (q (w 0x1f5c3b1881d04f6 0x20cc31f82230cea 0x2eac07f87b7066a 0x4a42f08065036a) (w 0x189c5e488c11072 0x1960c1852101d6 0x1ddc3cd84b51111 0x17f437d42238fd2))) (q (q (w 0x14844608a0b04a3 0x230c639439b8c4e 0x152c2a381d5175a 0x3074111439f89e6) (w 0x230441c839b073e 0x17c2111c5210c4e 0x1f5c3b188070b3a 0x88c33a8c13104e)) (q (w 0x20e460e839b073e 0x1484313863f1182 0x19609480650306 0x1a34094c6271301) (w 0x244431e82238e56 0x23041a1864910b6 0x18fc290883b08ee 0x200a1cdcbc90c4e)))))) (q (q (q (q (q (w 0x29f2201c797116a 0x116e25f859f097a 0x13c44db86a71151 0x156c010845b0fe6) (w 0x332c3fe86ff04ba 0x100c09487fb0ffe 0x1c7c346889b1242 0x49c31e872b0e42)) (q (w 0x175c59e83a50c92 0x117c46488c10686 0x18fc290883b08ee 0x1e0a094cbc90c4e) (w 0x2cf457a84038e86 0x189c29088c10686 0x2bd43f6839b0252 0xe6c29088c90252))) (q (q (w 0x4a4665887a8253 0x1c7a094c5210c4e 0x199c31e85ef1696 0x1dc42d983f70737) (w 0x1ddc1a387670722 0x10aa1a3c6491126 0xfdc474821b1622 0xc041e485650ad2)) (q (w 0x134c65289f30f22 0x35c07086cd0dc6 0x18f4469872b0e52 0xe6a2b2c1270c4e) (w 0x332c44c87fd1362 0x2cf441c86270aca 0x100c5b7439b9192 0x232459e83a50736)))) (q (q (q (w 0x2f94423439b95ea 0xd1c1cd8ccb0807 0xd5c2cd81290f6e 0x189c5e488c10686) (w 0x187c17841298a42 0xd8c18f88f90412 0x60c0758128868f 0x13cc51840eb80ca)) (q (w 0x20ec23b84d28253 0x2f24313863f0a42 0x2ffc0d58c6e8737 0x1484313839b01ae) (w 0x60c094892d024e 0x270c40b412981d6 0x60c09485211072 0x159641c85788737))) (q (q (w 0x14842b286750735 0x4a609480eb0306 0x8c403b80ad00a9 0x12cc20c827b08b2) (w 0x134c2a6863107ce 0x63c0c6814d141a 0x178431f852f02f2 0x1edc41c80ff1792)) (q (w 0x14844608bab066a 0x2d045a540778c4e 0x18f4056c71f170a 0x22241cdc9cf029b) (w 0xfdc0a6441989aa 0x1062297cb81103a 0xdcc29786751972 0x19426a82fb00ee))))) (q (q (q (q (w 0x189c4608bab066a 0x6d407f87b7125a 0x20e45e481290bc2 0x1de0c180eb0a42) (w 0x1dc07fcc131829 0x3ac29088390c7e 0xf6c11140778306 0x159640184190c7a)) (q (w 0x2b41ed83f71039 0x1fbc413863d0446 0x4a41a185650cea 0x1dc1cf892d183a) (w 0x148441c86271182 0x2d4a094c0eb0306 0x19d4297422389e2 0x24b460e81290832))) (q (q (w 0x20e431388c1073e 0x148403b80eb0446 0x20e431f80ff0306 0x1de0c1852101d6) (w 0x3fe42284f11461 0x148460e82230805 0x154c19a8ca28253 0x6d45d587b70806)) (q (w 0x164c07f85e10252 0x2f24460883900ee 0x1484313806501d6 0x17fc33340658306) (w 0x3ae065810e80ef 0x3fe27884ad0a8d 0x24c2094c9771961 0x1c7c49086d90bde)))) (q (q (q (w 0x21720c1c5ad0c7a 0x214c25b80650ce6 0x55a0dac4b700ca 0x284c383439f81ae) (w 0x215c31888d10f4e 0x12dc032868f0833 0x2032297c63f0b5a 0x207c297856595ea)) (q (w 0x1c7c490885d0cea 0x20fc2d687dd0c7a 0x14be03284b710aa 0xb1c4608c7711c5) (w 0x7b413282670762 0x86c21686ff00ae 0x1b644fd86030c02 0x1ca430789210dc6))) (q (q (w 0x16b431e81830e3e 0x215442e8675103e 0x60e1fb8065096e 0x1da406b8c530f4d) (w 0x31d42d48789029e 0x53e25b8c47063e 0x14bc2bb85c30305 0x12dc03281b5107e)) (q (w 0x19d440f85ad0832 0x20fc42a885d0c7e 0x207c2b28065096e 0x12dc032885d0cea) (w 0x30746698cca8307 0x4ac0d487a684cb 0x1da40f08307022e 0x16e41fb82210326)))))))))) (q (q (q (q (q (w 0x99442b85650fba 0x60c312883f16fa 0x4ae03284b7036a 0x207c133c67510b9) (w 0x12dc032812b0763 0x10661928c408257 0x95e4de82571495 0x20344348c271325)) (q (w 0x18f439580ad0d3a 0x10643b482570fea 0x16cc132885707ee 0x189425b883f10ba) (w 0x19409581b50306 0x4ae03284b70762 0x234a0c1c5ab0431 0x8661a183691326))) (q (q (w 0x14ec21188cd1739 0x22ac138452f99a6 0x1da431e8ca90e42 0x307446887a70a5e) (w 0x13540c188570c62 0x1f742d581b50256 0x19425b885d0c7e 0x1da42f8885684e3)) (q (w 0x1fd447689ab04ca 0x21542d581b504e2 0x19425b87dd10ba 0x9c603284b70aca) (w 0x23340f082850a5d 0x1da2297c53b0846 0x215c110852f0e4a 0x1f7409585b504ca)))) (q (q (q (w 0x19425b885d036a 0x12dc2b282710c4a 0x12dc03283b100ca 0x9c61e481fa8257) (w 0xddc460860f1495 0x4ac20c876917ce 0x14be25b8065036a 0x32a4251c4a305c9)) (q (w 0x8642978cd701c2 0x1b3442c8be70be6 0x1c7c490872b0d1a 0x207c20c87690c7a) (w 0x1940da812b0cea 0x32a43c4452f896e 0x20341548c270f4e 0x10643b4852f0553))) (q (q (w 0x6d40958675103e 0x4aa297c4b700ca 0x53e03281b5029e 0x2f9c654837716b9) (w 0x3ec468880d0f4e 0x215c3668631053a 0x1fd431e852f0e56 0x207c20c8769029e)) (q (w 0x18fc42e8a2d0cea 0x4ac0da853b09aa 0x128a07dc065096e 0x1b943c480e117de) (w 0x2f9c10c8301053e 0x1a743668859024e 0x167431e872b0d1a 0x1fd4312826510ae))))) (q (q (w 0x207c20c876904ae 0x4ac07d885d04ce 0xaa425b8065036a 0x1da43fa88570b3a) (w 0x207c20c825704ca 0x3ec42e862504ce 0x19425b81b50256 0x30414a802280cb)) (w 0x47 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,8781695141208258961583),(2,216055242866692),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,810728206269186100),(15,25390246441303524251942918),(17,515044718533180521813973803150),(20,8560262142083443769477),(37,57430765657760714324099207),(38,963883583378350223),(50,2072663),(56,9335065929974206136480),(57,21762140573662811898560516),(58,16913375373),(59,126457663176878),(68,68009936571627931669045381),(83,61662338081325388810788996),(86,113945095885364726375833625),(89,7637807826662960914582),(90,113260906021007),(99,5679282685921314877181950060199942),(103,41543364945224170936768829274176536756),(105,100067639189659),(117,6641530511650326749316),(126,16980435134),(127,1013430876733284553),(138,1013428127148531847),(141,1842020078028251140),(146,10330568516987066195975),(148,215423631761244696245591810068),(166,3837386685926659776537),(174,1031442526463664276),(179,1013428677172789405),(180,65289115526649130328965268),(185,7010483411371720622227),(186,7121258456903845126292),(187,66499000599473590939918484),(188,1126020867819806867),(193,4169428086949006450729),(201,31435871731111196889522201),(209,8301750990182512992398),(210,257522661737839316826474324009),(211,34730280319139297086324911542025560206),(212,94568738709654),(216,864796144030818462),(225,725166955476254736),(229,9335065917328211648672),(233,9335151485721332916377),(244,1031445275377049801),(245,1031441426146336915),(250,131407076245681),(253,881501563393400291938766487556),(254,10773348923201055662084),(255,6004316231099598000573751083728900),(267,611611296037914189755713912985),(273,1013430876733300937),(276,10846928735012546469894),(277,30829305680793252013326340),(278,10847144912193109417990),(285,990910129817165977),(289,609136625549358428175966994566),(295,31435871731111196889497625),(296,13893116079),(297,307041168638452088749129244700),(301,70427603671345663134802062),(302,13208337187767973240839),(303,257515709381282286892631638024),(307,14227767361),(311,604184865318429938479321612437),(312,881501566824508218589567057924),(316,64987179224159199817810068),(317,12483674284),(319,65288783476248604302254213),(321,70125113957525223174865041),(322,1013428677307343008),(323,1603338648727035949),(327,9002839869819446468756),(334,139103724642493),(337,2547816),(338,105015844151468),(341,9076626847213997645974),(342,7859218305040390627481),(349,1031430430090764457),(350,468430989786685462),(353,102266461036689),(356,14905446628856175190060),(365,9335160520960952983699),(366,6715263401312416636937),(368,102762089250996398223433765),(374,68009936535594184767242373),(375,846777897163456660),(380,9334921797192333394068),(385,93695551328666361425813529),(387,57178295943190),(388,855785096552431766),(390,1022421581367271574),(392,10330307299411780313096),(412,118210990121095),(413,25233776681),(414,1130533811484336284),(415,1108019663919866011),(418,14905446628856040955950),(419,76473561133178539461746857),(420,1387155418836803613),(424,16912908340),(426,1013416031379857565),(428,103915996954781),(430,1139536614571491485),(434,53199193144132843315757192),(438,1031445275242733716),(440,224851335888900),(442,73753035317191154398240964),(444,9335160520961154261151),(445,139104597278781),(458,105015642783903),(459,15906668685),(460,11274821672),(461,529898787237662592618434322457),(462,64987179224159200287596694),(463,1261089810957910024),(464,131407076245671),(467,9002880407713986551985),(469,6612798422729536300421297610293289),(472,14228652116),(481,108311694327940),(482,109411205955716),(483,15436906723),(486,1603343596529492041),(489,99135754586070623149162501),(490,9335043411426850447508),(495,9003051565391755419781),(500,1026937276964864197),(501,954875284611965060),(502,76472970819351584565723336),(503,1026937276696404133),(504,574473094970082798742581878982),(510,262474421489161483201370275844),(512,12027664488512367419431),(513,15436677225),(515,1044962122311262409),(522,609136323133350497794323972231),(524,1139534413736255641),(525,963883583378350214),(526,1035941177416278150),(527,1035945575462789254),(528,591805464962424588981524570308),(530,1387164214124249093),(537,8117526769667107364998),(548,1837526928123871308),(550,112709740839044),(552,10330316306611169271816),(553,113809252466820),(555,10330559516384411435016),(556,120406322233476),(557,7261382444596511148637054381899780),(558,9335043399330276221076),(563,13134550210374026240036),(575,1040449724912705683),(578,1612345848116158543),(579,7084310912915574169664),(580,9334876759545986842757),(595,1139534415213011140),(602,463918594066292761),(608,139101979844796),(645,14610384314611744284750),(647,824256599887757462),(680,8302025742199268319385),(682,1013428127551529110),(690,1139527266909978678),(695,1062977070777794724),(698,10330568524683647590420),(700,1139516270384250934),(711,1071984270166769830),(724,1139516820744904852),(731,1139548161054449852),(743,68010194884602202508427409),(745,137454927143102),(746,4362518558),(748,13134644792564009181252),(750,13134644787616005333065),(751,13429788193594314162220),(756,138554371768492),(757,130307430383788),(758,138554371571884),(760,3837386685925653028889),(762,1648379043718479918),(767,131407076245678),(812,139104060407996),(813,12618009843414641926169),(815,1139516820744765464),(819,1949886),(820,9298185943824139460677),(828,73751596286481079238762665),(829,213856219611140),(830,1337586683192983560),(831,37480832969667857997201452),(832,218254266122244),(833,869298094524981415),(834,222652312633348),(835,959366236768223379),(836,1878060425221546052),(837,9224471042172615352503),(838,3547445),(840,1008926177124515936),(844,1139542110183596189),(845,3514649),(846,3547417),(848,3547421),(854,7261360160767892013333686882713604),(856,810742502202318997),(857,3547433),(858,1783483730447679532),(859,1769972933713313868),(860,1819512527466643500),(861,5132068673496402938026534823723168),(862,2213847997219260776468),(863,3121461),(865,3837377668280903565332),(866,671093521230536726),(868,762659319474357767117593583620),(870,3547447),(871,4989940759450500810372508963602568),(873,9335061429123894853728),(874,2531432),(875,604185167070210942827740045460),(876,13208364209366677250121),(880,959372835784401053),(881,3514697),(883,990909029164687517),(884,1783483732595425356),(885,981897982156013608),(886,3416405),(887,3514709),(888,3383639),(889,954843394345042004),(891,3514721),(892,864771401797632064),(894,9002857885867424587923),(897,10330505459994743455761),(898,7969822190145161576581),(899,468422194163539999),(900,56628540153878),(902,1108012516423426249),(904,1134987379439861884),(907,80273342496880),(908,3481969),(909,8486371569251938271392),(910,963850593599782998),(913,7859002108065866612848),(918,981897982156128310),(919,9335065932723051692134),(920,7379400274594278998037),(921,8560320698775009566884),(922,9002880403315805626516),(926,1612345298226036774),(928,6641476413471297085465),(929,468407350152372249),(940,5829873772402676318229),(941,108211995446253181857202214),(946,810731503327289365),(954,1139540463197888669),(958,1612345298225651719),(969,1139532208941039644),(976,8449514115399096279176),(987,1031448024491663561),(988,108205871086688311559249961),(989,1013430876867518665),(991,1008886589873487968),(992,99135643833552435346219033),(993,139103657713870),(994,66498779238557902041153670),(995,66498779261075900178079878),(996,9224444011776878903463),(997,101167352135852),(998,1108004270018846867),(999,1823973793681547270),(1000,900803498021822473),(1009,125357748715625),(1010,126455112343654),(1011,8302030241949530955840),(1016,9334921795542730481829),(1024,7121271975400583651463),(1028,569517707998462831072835338393),(1034,869295345544609958),(1037,1387164214124421140),(1045,12080390196),(1048,107598382910851808959569961),(1049,13423149161),(1050,8560329705973257527462),(1051,69218308948382454345678912),(1053,9335178535359596953804),(1054,1139534415280119956),(1058,15302459497),(1061,11275083816),(1085,15436906601),(1087,869295345343078550),(1091,74357498236005667501957255),(1099,6936804533563372576901),(1100,12953575596),(1101,3416421),(1102,1387155418501259289),(1103,14497276102),(1104,3383607),(1105,2287643980713353723924),(1106,25691961310803128658108438),(1107,837758051981418645),(1110,139104060408021),(1111,14497276054),(1112,106115154485398),(1113,972894630990749829),(1114,1387141674135953433),(1115,9297884160865784561694),(1116,7932964725840985636894),(1117,711654505246302225),(1118,106115691282591),(1119,76472970796818189708927124),(1120,139104597278908),(1121,1013430876733087897),(1124,139102986444981),(1125,1013430876934512799),(1127,977365238222078024),(1128,137455463833759),(1129,57178631610388),(1130,10330568524683177787400),(1131,73753182891143743537709225),(1132,1139544861311426738),(1133,55617340025839021009141783),(1134,74357498236005668642955430),(1135,1040450275608436886),(1136,9003024536647971217609),(1137,139104597409980),(1138,972895730502148231),(1139,1112492474403037332),(1140,106115355779241),(1141,8117540287063462060180),(1142,139104663273524),(1143,689132664120836148),(1144,16913006716),(1145,1878047777884643353),(1146,9002970478057333629075),(1147,1067476821510561952),(1148,1139548159443738805),(1150,10846928735012546469897),(1151,855785096552530070),(1152,1013416029701980302),(1154,8449437547607555735699),(1155,1139548159443640477),(1157,574473094970082794893887996036),(1158,127008023036054),(1159,3416373),(1161,8781695141206178586793),(1162,7010591510958125162646),(1163,12819292332),(1164,6641553030194527731764),(1165,7822144650911939199040),(1166,7895931627206777421888),(1168,3383655),(1169,139103322202266),(1170,139103322153148),(1171,1013428677374107801),(1172,8523301086745796616327),(1173,57178765844502),(1174,12886147096),(1175,8301904131263823184031),(1176,16980558062),(1177,468408449798234137),(1178,2292182186669900681311935191465990),(1179,99135754459968184181399577),(1180,76171329691790631067287748),(1182,139100905971886),(1183,139102919057565),(1184,69823767986873899437777020),(1185,9335160520960953245874),(1186,8412616123095850721344),(1187,16845750444),(1188,106115221414045),(1189,810733700538114069),(1190,9334921792243591536797),(1191,99135643779503741924089881),(1192,10330613552982870114321),(1193,1261096416483418132),(1194,8412616117598292582454),(1195,9002857885867559002276),(1196,1040433780048076967),(1197,1387155418031357977),(1198,106115557138606),(1199,7084401004151520624668),(1200,99136086627470547662479430),(1201,76473561115164140952289437),(1202,120960977199261),(1203,73753035317191154129543332),(1204,756683907134595081),(1205,9335097462319832473769),(1206,27808430103891370167140360),(1207,959376134184804486),(1208,58337681405931764137058449),(1209,126455917649972),(1210,819741999438700567),(1213,8560320698775009263749),(1214,968391031027835033),(1215,1098999269653250069),(1216,93096291112343445877260341),(1217,8523260544995784310824),(1218,14430027926),(1220,89464679944432381115809817),(1221,7121298997548305088657),(1222,65289927187903518518485139),(1223,869298094524858513),(1224,1031424932129742981),(1226,963857191877664901),(1227,8523413684433733386406),(1228,72240439020971640621367440),(1229,972895730301067411),(1230,13134550210373489336356),(1231,7121303501147932459156),(1232,16778797239),(1233,137453383458999),(1234,68009936535594184767340680),(1235,869298644079460476),(1236,106115557081245),(1238,9076694401758298259591),(1239,72240106916522971331068040),(1241,7121271975400449507485),(1242,8302025743848334500000),(1243,9335065929974206242976),(1244,869298094524850321),(1245,16912449633),(1246,139103590424767),(1247,954848886466486293),(1250,869295895434641574),(1251,68009752068147399820951688),(1252,1108009217821417622),(1253,16912678936),(1254,2064481),(1255,963880278937100359),(1256,1013428127148458119),(1257,73753035317191151377784965),(1258,1071983718196297894),(1259,574473397053909698367259582633),(1260,12101951378660031799304),(1261,99136086640974748669124625),(1262,1022418282630906004),(1263,1126035159524974767),(1264,1013430876330598560),(1265,1067447680156934276),(1266,73752924623199418436657316),(1267,15301681193),(1268,819742001116930071),(1269,8449437547608159715461),(1270,9076874545743393079471),(1271,1139514621923090613),(1272,8523251547150365401238),(1274,1044962120431952038),(1275,15033409632),(1276,58337533764408135539343493),(1277,13208332683068834390054),(1278,7859218307238809895077),(1279,65289853477490068022427795),(1280,1134986279256465449),(1281,954848893111279751),(1282,16913268832),(1283,968380035106078879),(1284,12080619572),(1285,139101174472878),(1286,9335160492370966266014),(1287,9002984002597694808197),(1288,604184865318429917036764512392),(1290,2064449),(1291,13422633001),(1292,9297978755151536250903),(1293,9261364533069014925476),(1294,8301904120267162320926),(1295,4624934140076169162931527503552660),(1296,7859141737249454235781),(1297,1040437629077045417),(1298,125356406022196),(1299,1026930676807311390),(1300,1026937276695650388),(1301,138553766936681),(1302,125358553505876),(1303,8560329682332482371753),(1305,7121289990349184565393),(1306,1139516270989172894),(1307,1139548158973821085),(1309,7047444454062500708488),(1310,9002857885867424759941),(1311,3911092592480805240836),(1312,102762421323924269040902169),(1313,8458230325794783761826883509592132),(1314,130307430523045),(1315,118761685328007),(1316,1040455223410417817),(1317,16980558014),(1318,1396149973036556313),(1319,106115355779217),(1320,1787959290313760772),(1321,13208364209916567019561),(1322,16779231343),(1323,1013429776952729733),(1324,7932901679850289528979),(1325,8412584580857035210768),(1326,968380035039142047),(1327,16980304062),(1328,139104597016685),(1329,106115690315806),(1330,9002880406064719110308),(1331,130307430523052),(1332,2287643980713756401684),(1333,1139531664151920812),(1334,139102650900639),(1335,108313439338637),(1336,65289669037080275546341511),(1337,154485075001366),(1338,118761685901513),(1339,1139528917520589001),(1340,9335178535359059951789),(1341,981897982156210240),(1343,1396146123806261255),(1344,869298093987979421),(1345,9076667383459068944534),(1346,10330505466592283009046),(1348,869283249304879120),(1349,1067459227310989472),(1350,1098999269854715925),(1351,468421094517678105),(1352,127008090284233),(1353,9002880406064719110292),(1354,9298127387684947132540),(1355,65289410719601851297374341),(1356,1612345848115683335),(1358,869298644079050780),(1360,3407976),(1361,3506280),(1362,2302056),(1363,3088665),(1364,468391955110477832),(1365,3837170482905358737416),(1366,8412683671043752402969),(1367,8560329705974398263431),(1368,567037293304356864596162691204),(1369,2433128),(1370,468396903785332744),(1371,7121289988698641997972),(1372,13134550210374026240068),(1374,99135754491495030974652441),(1375,108312969494662),(1376,139104731275447),(1377,7932969250889076744342),(1378,76170185763930494244798588),(1379,16913006705),(1381,468391955110461448),(1382,1878058225996800077),(1383,16913006689),(1384,9298285048309339881502),(1385,468400752277372936),(1386,1603340298196131908),(1387,1396146123605008409),(1388,170437120548886),(1389,8043748802220925706372),(1390,2941032),(1391,1139544860976062652),(1392,981902380337037398),(1393,3088695),(1394,8412530502476195242009),(1395,972895730502393991),(1396,89464348038150891455676424),(1397,16980492503),(1398,73752887684684622135984260),(1399,74356907868113522817958034),(1400,8412697195593711812805),(1402,16980123831),(1403,9261364504478491115668),(1404,135254359851079),(1405,135254359203863),(1406,119860593524848),(1407,262470492295739760873408970758),(1408,9002984002600916394131),(1409,137455464136910),(1410,1040432131384615062),(1411,65289669010057028514799751),(1412,66498484090639526938181777),(1413,7895918079571503816727),(1414,135254427492423),(1415,1067478469435760772),(1417,1396172513024851975),(1418,1765472634030112814),(1419,990909029500002437),(1420,66498890031625530464845957),(1421,7674638256168252850309),(1422,74356059178275094828277929),(1423,65289410679069454651039877),(1424,1139536056761712694),(1425,99135754586077220420763656),(1426,1108009217820975257),(1427,1108004270018846873),(1428,15302197353),(1429,959367338091946117),(1431,1076488417872240814),(1432,1013429776953188487),(1433,7969822190145161560199),(1434,9335065932723052347456),(1435,604183654732200676539210301572),(1437,1860034478551121945),(1438,139102516682909),(1439,1319612970976264268),(1441,138549740314664),(1442,207261498900500),(1443,896324638145159302),(1444,9003024538847128756372),(1445,1860047126223708230),(1446,1139540463198052540),(1447,8449437547608159789189),(1449,1013430876934627529),(1450,1013427028106674333),(1451,1098999269854716037),(1452,73751743860435318383739014),(1453,10330415389651731947542),(1456,810733705034899477),(1457,2287643980163866370068),(1459,8117540287063193264261),(1460,1108009217820925975),(1461,1387155418501259293),(1462,1040450275608412310),(1464,65289115531152180200521876),(1465,16980435119),(1466,1013430876733186201),(1468,1031443076219478164),(1469,4990047236500344320192460119933062),(1471,1396220891536547865),(1472,1139531664151330880),(1473,1013428677307007121),(1474,1697904892435685401),(1475,1098997070630068372),(1476,127008090284239),(1477,1013430876397641885),(1478,8302007727800557535380),(1479,135254427492487),(1480,972895730904801415),(1481,1108012516355858567),(1483,1139534415213011077),(1484,25233530921),(1485,1139545411805610156),(1486,1013430876934512793),(1487,1013428677709660317),(1488,968373436022988947),(1489,25233760297),(1490,57178765844518),(1491,1135026966690889852),(1492,118761685426323),(1493,14765744282),(1494,14027448510),(1495,8301904131263621701780),(1496,1013428677374386329),(1497,138554371571901),(1498,972895730300821639),(1499,9076834030941080502472),(1500,9003002018100078125204),(1501,468430990256562217),(1502,139102650900663),(1503,7969822190145161552008),(1504,65289410679057909309161607),(1505,65289410679070554162667655),(1506,7932955736241568268438),(1508,139104060448981),(1509,9076653869361651949734),(1510,16779165911),(1511,1139540462862327995),(1512,1031424932129874068),(1514,981901280825409620),(1515,127008090284182),(1516,9002857887516893552804),(1517,1139537713949147248),(1518,8523251547150365376678),(1519,1071984270166999238),(1520,9335178535359059845294),(1523,1396163717401862169),(1525,58336611337101117405700117),(1526,9335047858390890127381),(1527,10330415389101976133654),(1528,4665409825786960047547857780129925),(1529,9076901570639759335590),(1530,1013428677173125280),(1531,1013428126947401881),(1532,16040902799),(1533,75869171848198141246824608),(1534,1949759),(1535,468391955110477844),(1536,207262103035942),(1537,9335065932723052249140),(1538,89464347903039054343864345),(1539,968391031363379333),(1540,8302025743299115614368),(1541,99135754491495030840434713),(1542,2150079035656061487387155575750660),(1544,981897982156111924),(1545,16778715308),(1547,9335092956516752531604),(1548,9298172442926567202940),(1549,139104731586767),(1550,16980435151),(1552,9335178535359596953809),(1553,725166958697775132),(1554,16510730467),(1555,1013416031312748701),(1556,106115691421877),(1557,106115020169376),(1558,869298094524932256),(1559,99136086640974748803276807),(1560,138550545621044),(1561,9298028309041088020508),(1562,1134987379439861873),(1563,106115691372716),(1564,8560320698774204096645),(1565,137455463948487),(1566,10330568523584068886553),(1569,1139544861244399773),(1570,9335065914578023194772),(1572,1040457421158785193),(1573,74357461319989076585472166),(1574,1139516819939524761),(1576,3837062394864631726100),(1577,3837314597543544561684),(1579,139101173841974),(1580,106110389067830),(1581,1139548159443640494),(1582,9298172442926566572048),(1583,55617081744409742328144007),(1584,8523251547150365376681),(1585,68009493773203469805756551),(1586,1842018978516606982),(1587,103910828580884),(1588,105560163295296),(1589,467996952189886081485147242632),(1590,8264843990133075779605),(1592,76170886956408317247062180),(1596,9297920205609078169724),(1597,73751411801025943365296276),(1598,1013431426018943123),(1599,626473226191606417275875491999),(1600,10330505457795518857223),(1601,1112516666678870180),(1602,74356280539203979342659716),(1604,74355727132375418844422291),(1605,7121271971552024567961),(1606,1031444175731146949),(1607,1139536614907035805),(1608,1139548161188864193),(1609,1139544860908855453),(1610,74357498236005667501695111),(1611,139104731570369),(1612,9334881263145949929620),(1613,8523251548799699968166),(1614,70124818818631641123307656),(1616,125359358812256),(1617,8560329705972452130985),(1619,98967321649204),(1620,3837314609638306717721),(1621,1044962122512392367),(1622,1387141674136084521),(1623,127008694264009),(1624,84628017435285879810891796),(1625,1130507972356915350),(1627,6198808653876867432469),(1629,8486204919017993052181),(1630,1835073),(1631,761183661088899096),(1632,11275149415),(1635,9335151504965202829516),(1636,9335047913926496157736),(1637,1139544861647274177),(1638,8117540287062857785477),(1639,169337474686996),(1640,1040433780786299047),(1641,9335065932723455115348),(1642,1040457422299799716),(1643,1139534415614607388),(1644,980556109681408477466892812361),(1645,67707852749234655196283013),(1646,99135754496000829826842632),(1649,53199193144125146398785671),(1650,1396163716931985415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1970121,get4 s1970121 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1970121 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17aa07dc1bd0ae9 0x13d4265412b9516 0x9045ee414f87b6 0x86611e89f4836b) (w 0x1c8a030c0610235 0x20dc403411b8206 0x173436c888484af 0x1adc1508b1484cb)) (q (w 0x99613286d913f6 0x1bc34984bf0009 0x974214842d0036 0xfdc056406f87ee) (w 0x9760938b5a815b 0x1c5a0bac10b02e9 0x1cca03fc07f0116 0x11b42b542958b82))) (q (q (w 0x16cc3cb42a188e2 0x33408742a98f0e 0x32741c18c9a819b 0x128e1fb89368707) (w 0x2ffa297ca1d0fad 0x18c1e9456981c2 0xfdc25f86ac87a7 0x167e031842a8b37)) (q (w 0x16ae09081ad02b1 0x2f2a2e6c2cd12e1 0x174611b83170c72 0x17ce10983e70ae5) (w 0x17fa2cdc9210b35 0x138c15785870926 0x18d433286671966 0x180627584da8bfb)))) (q (q (q (w 0x31ac17746098c76 0xb4411b8207062e 0x102c2df858c8d1f 0x16c41e786c28d27) (w 0x4344f545b183e6 0x1ab627284da8d4f 0x3032357c3cf15a9 0x294418046c3843a)) (q (w 0x1b0e06d80e50d86 0x144417286bf0c9d 0x24e2327c34f01da 0x60235fc60f0c32) (w 0x66c0688335031a 0xa4c45380368db3 0x10dc1e282750532 0x136c5c785eb0862))) (q (q (w 0x195c32c860f0c4a 0x1b96068819b0db2 0x1bd622784550965 0x190437a87b71841) (w 0x21aa37ac6270a2a 0x84c22c46fb8cea 0x10c421a84df1906 0x208237fc11509ba)) (q (w 0x308437f870b8df6 0x66c0be854700ca 0x7440e3817f06e6 0x195c32982970a96) (w 0x115425986410a2a 0x151c2a581cf089e 0x1c2a0e3c9230a2a 0x183c283819b09be))))) (q (q (q (q (w 0x19040e88065038e 0x137a0e3c5150a96 0x183c28386fb0dca 0x190425b844f1076) (w 0x195c0c68922839f 0x79432081cf0c4a 0x152c1d285470962 0x5aa0e7c1c70a2a)) (q (w 0x15c4453837305d6 0x195c6108a79066a 0x18642188435086e 0x1b9426f84dd0c1e) (w 0x71c320844f1246 0x14542a581d50a8e 0xe940e786fb03ab 0x75448e41cf896e))) (q (q (w 0x14542a5853b173a 0xbae08f8bfe83ab 0x169c4d08373901e 0x1ea432b862510c6) (w 0x1f7a218c64110d6 0xdcc565891500ce 0x16745b9886486e7 0xecc28386d906e6)) (q (w 0x252c2188a0b0752 0x1dac43588f903b6 0x6ac32088210f52 0x12dc0e385150a96) (w 0xece65787c286e7 0x11540e781d506e6 0xecc3a541cf896e 0x151c22a84b1039e)))) (q (q (q (w 0x10720e7c4b70a2a 0x1b640c084dd001a 0x2e3c20e41d5866a 0x195c3078bb686e7) (w 0x12dc38541d583aa 0x196413a8b9a8767 0x34436c81810cae 0x7560ea863709be)) (q (w 0x78c0ec83b31246 0x113c22a81cf0966 0x14542a585470c82 0x11540ea41cf838e) (w 0x14542a58641089e 0x12ca0eac923038e 0x113c22a81d503b2 0x75628a85470a96))) (q (q (w 0x1bd41d9c06510a1 0x151c2a581df0863 0x10d60ea81cf0a2a 0x229a21bc0651041) (w 0x20f43fb850706b6 0xecc28a864100ca 0x71c32088ed0cae 0x73c0ea85150a96)) (q (w 0x4842d985688c33 0x214441f885d0f12 0x141a372c7a70ed2 0x189c41e8b57019a) (w 0x76430c82df0dca 0x151c32084350862 0x71c28a854b0356 0x2142066c1d5039e)))))) (q (q (q (q (q (w 0x141c36c8065115e 0x73c25886f50a96 0x145432b8547019a 0x137c1d941d58c82) (w 0x141c307854b0db2 0x12c437a81d50c82 0x73c28a8547019a 0x14ec33a891a8863)) (q (w 0x12c437a885d0a96 0x73c28a8547019a 0x34426f8850886b 0x1e9c3c481811952) (w 0x76c33a881e8c33 0x9d421a87690c32 0x28b421886590bd6 0x183c31288ed0a0e))) (q (q (w 0x12c437a885d03aa 0x151c0e381cf019a 0x1454320844f0a96 0x12cc27583b2819b) (w 0x71e066844f08aa 0x71c2a681db0761 0x305c3e141c78a2a 0x2e405e41cf831e)) (q (w 0xa640898007004a 0x17ac45f8273051a 0x73c32b86590c4a 0x71c0ec85cf1246) (w 0x241c0bc844f08aa 0x71e49f86410a2a 0x20fc0e7c5b310b9 0xb0c671845883ab)))) (q (q (q (w 0x1a43ef83e70e96 0x10bc605886300ae 0x1ca444d86e30ab6 0x21942d0863d0e42) (w 0x134c24c83c9182e 0x63c0c885d70a9a 0x141c51b8335031a 0x21043b586570ca6)) (q (w 0x19431384f109ca 0x14543208179038e 0xc6c48a418d819a 0x234c2d9886a831f) (w 0x38432b88410686 0x1dac3fb862709e2 0x145432088510f16 0x646032818d019a))) (q (q (w 0x23e421b80650df5 0x64628a86410322 0x20343d3811f0ad1 0x195c30789a311a2) (w 0x1d0a0e3c8f90fea 0x23e43fa81c70686 0x71e0ea8267103e 0x207c0eac63311a1)) (q (w 0x71c0d681bb0f4e 0x13ac27287690f12 0x1454320818d0322 0x13b41d9418d819a) (w 0x636066818d09e6 0x2b2a0c8c1b91595 0x19c56541bb92d2 0x6ec3a387db038f))))) (q (q (q (q (w 0x99e1b386588377 0x20fa19ac60f17e5 0x136a1d8c74900d2 0xf3c2ad4431880a) (w 0x16cc0348aca886b 0x186652088628bd7 0x18ec218c4eb0861 0x19642eb855a8ca7)) (q (w 0x1cea372c89b0db3 0x2ffc45d873917de 0x1bd631e872b0d3a 0x1bee2a98cd10b21) (w 0x114237fc4eb0509 0x12dc5ea445180ce 0x123c575472395c2 0x1234007841c8e4b))) (q (q (w 0xe4424785fe8e87 0x7842a78a5f15d6 0xf1426d479189da 0x3c008800b0f2b) (w 0x18dc28a852509da 0x152c3c88c1d0f22 0x2ec23c8c4ed03c2 0x183c26d479b89da)) (q (w 0x180631986008f63 0x1ef637f89530aa9 0x75456d814909b9 0x3c008800b0c7e) (w 0x75627580cd15ea 0x7560ea84eb14e9 0x2f7a3e9c51b12c9 0x22d23ecc5f70822)))) (q (q (q (w 0x5c0aa47fb869e 0xffc127401782b2 0x78c06143ff844e 0xd361a68cac8ffb) (w 0x1ffe10989dd12f5 0x56401d803d0afd 0x42c5a4403d8efa 0x186c26d477d8c5e)) (q (w 0x80e1018260901b 0x2d2a16bc2d7149d 0x32c0a5483794aa 0xc7c4ae8c7a9073) (w 0x215e03287f6908f 0xfd624283f50851 0x26d242dc5e10ae5 0xfec2c048698a4e))) (q (q (w 0x123420e4227844e 0x160628f89b487f7 0x15ea43ac0e90b61 0x153a200c57d0802) (w 0x5241fd857d83a2 0x152a1fdc4df09b6 0x144c2a5488588de 0x224e24d8a3e911f)) (q (w 0x199a3bec5230ef9 0x10741fd8493071a 0x142436c43fb8c66 0x1b422b441d898a) (w 0x22ae27284ca9153 0x52245ac62f0995 0x1c442768a6d15ea 0x138c339866d0d22))))))) (q (q (q (q (q (q (w 0x19d453d863309b6 0x113422983c508b2 0x2b840328c349177 0x116422684531176) (w 0x114e1c985cc889b 0x279222dc92108b5 0x141400845cd8512 0x23162a984110c46)) (q (w 0x1a1a19ec33d0ae5 0x8d4130433f867e 0xdd449c48c7862e 0x10fa466c43b06eb) (w 0xa4c2388215004e 0x134221fc9390ad6 0x200445848ed8206 0x1c72400c2d1062a))) (q (q (w 0xd2238ec12f026a 0x36c00248fb921e 0x240e44d899c81b7 0x166e031805d0b35) (w 0x134233ec67d04a9 0xd466646d78dae 0x242616289a8920f 0x153c289851f0e85)) (q (w 0x1b5417347438a96 0x24460368ae88dab 0x90a48ac06d1551 0x146c0054243992a) (w 0x144c005451b8a5a 0x2b2a483c9070a3e 0x18bc580491b80da 0x24de2dc8c04923f)))) (q (q (q (w 0x1b6249dc29114dd 0x1b6644d88f30686 0x133a476c3dd11d9 0x2a49fc62f01f2) (w 0x25624a5cadb080a 0x25ac349801305b6 0x154c1ef8aaf0c6e 0x289465389730c4a)) (q (w 0xf845c640138b26 0xf7e15a80b885b7 0x1642349c9990cc5 0x4f43ca4953984a) (w 0x2bb24accbd70286 0x2e0c3a0496981d6 0x6ac2948c030f02 0x12ca3a0c1ab0a96))) (q (q (w 0x5144e4478188de 0x16542ad49718c76 0x198c0fa83b88b2b 0x198e5d6854e83eb) (w 0x28ca4b9c24b0abd 0x200a484c9b31212 0x1fe23f9c7f30b66 0xc426949778ce6)) (q (w 0xf7e24b83de8063 0x125e031805d0d01 0x215a14ac20b0529 0x20ac3fc47258e4a) (w 0x1c963928c030ff3 0xd42415c63b164d 0x123444f47258e4a 0x261e54c8b1292f3))))) (q (q (q (q (w 0x325a009c01310ad 0x2bc01149938c66 0x3242011c2c5039a 0x26dc60840af8c66) (w 0x33429481db16a6 0x1e7a0e6c85709d6 0x1fd42be8b6105d6 0x1d040098a77095a)) (q (w 0x1d7c57a87ed09d6 0x7540e688570f22 0x19d43f788570f22 0x136a009c80312ee) (w 0x152a0b0c4e302c2 0x28fa0e6c54f0e4a 0x105c5b641d581ce 0xb6409f830e858b))) (q (q (w 0x40c507457d8c76 0x132c5a385068e4b 0x1fd630885068e83 0x134a4bbc6451605) (w 0x24c24ccc62b07ce 0x18fc3328be10566 0x15260ec85489357 0x25aa374c4970dd1)) (q (w 0xfaa4b5c5530b7a 0x17621f5c02f08f2 0x242a23cc89b079e 0x23e047840b0b7e) (w 0x1bca06dc0e501b5 0xa92379c135025e 0x1ff2152c3330516 0x3843c549b1949e)))) (q (q (q (w 0x9923fbc7f70ed6 0x6c1eb42658aee 0xf5e0328a148037 0x26ce42f84b710d9) (w 0x221a4dac4f109d6 0xc4a4e0c639081e 0x18e411e80030566 0xb444a386229387)) (q (w 0x277631686390aa6 0x424f2c27504ee 0x9bc31184070c8a 0x11dc14b82f701f2) (w 0x9ec10785710ada 0xb442a98639047a 0x188a4f9c9e50c5a 0x32c4fac3130cba))) (q (q (w 0x27cc2c5862d05a2 0xbda4f9c6390aa6 0x18b4107856d052e 0xa5c655827a852f) (w 0xb442a989e513e6 0x17b41ad827a93cb 0x9bc1f2829705ee 0x84c61c85710ada)) (q (w 0x16240018241078a 0xb442a986390b16 0x2362001c9e50c5a 0x27ce31682d10aa6) (w 0xcc13789c10785 0x154c10782970ae2 0xa5e4f2862d05a2 0x30e420d49c193ba)))))) (q (q (q (q (q (w 0x270c41a8051078a 0x154c4e0823d0bf6 0xe00189e505a2 0x106e2b8897b0785) (w 0x162412083c50426 0x279431685530b16 0x1c5a2c4c6390006 0x106c10985fb889a)) (q (w 0x1444fa441b8c5a 0x154c20d8241106a 0xc4f2862d05a2 0x106a001c5890c72) (w 0x221a20dc55313ca 0x17b22c4c639082e 0xf9417b856d06b6 0x154c1e18033157e))) (q (q (w 0x22ec38b435b8c5a 0x9ec1ad85710426 0x18e42c6823d052e 0x106c4f2862d05a2) (w 0x8f62a980030b12 0xbdc31186510bd9 0x15c42b6826f07ca 0x18e414b83c50426)) (q (w 0x106c4f2862d05a2 0x8f420585530b12 0x179448b40038006 0x20b446c8a14847b) (w 0x154c1e2857d062a 0x105c2c2862d05a2 0x2054416426f8006 0xc2c282d1142a)))) (q (q (q (w 0x2c1f2885a852f 0x9bc10982971286 0x18b416885530c72 0x19b4427426f8822) (w 0xc2c18a8ac6852f 0xc2c282d10c72 0x2b1a1adc26f13e6 0xa6a20dc26f13e6)) (q (w 0x257410785e50146 0x30dc1d3857d190a 0x18b416883150712 0x161431c835b0836) (w 0x2ecc2b940a38006 0x84c4f58a3d0066 0x154c31c857d190a 0xc2c2862d05a2))) (q (q (w 0xc54563826e86b7 0x28e4f980a306b6 0x26b4187838b0295 0xb4431c831517ba) (w 0x30dc065828e8297 0xc540a58bdd061e 0xb4431c8675103e 0xc64379830e84df)) (q (w 0xb4431c826f1322 0x28c00185850c5a 0xc646448c8484df 0x245a18cc2d11322) (w 0xcf21adc2d1051e 0x84c0838a3d0066 0xd6c065814b078a 0x2f744d6830f0c46))))) (q (q (q (q (w 0xc6431682d10aa6 0x28c31c80030b0a 0x12dc33a88208067 0x9bc01983150146) (w 0x217425b886a8067 0xce051803304df 0xc4c028813b0789 0xb44109820f072a)) (q (w 0x2f741c4895c8147 0xb4418a814b11ea 0x21ac1eb882c8297 0x18e418c80330296) (w 0xcf631680030b0a 0x10dc563435b8cea 0x18b40a5833d06b6 0x18e400185850632))) (q (q (w 0x11ec005414b8066 0x18b44cc85f30a02 0x14b405181848633 0xf8411e84d30ae6) (w 0xcfc5e288c50a0a 0xc641e2813f0d0e 0x105c208896f0c46 0x18e42c280330296)) (q (w 0xc31682d10aa6 0xce23d8bb28007 0x2574051c9ed0df5 0xc54549828f06a6) (w 0xc31682d10c72 0x8f632389968297 0x30dc4ae820f14c9 0x285441643198c5a)))) (q (q (q (w 0x27b418c433d958e 0x16441688315036a 0xc2a986390482 0x297c2fc8be0836b) (w 0x208c60e8aeb166a 0x90631f86750ce6 0x18e44f882ab0631 0xd7c05142ab862a)) (q (w 0x17ec51e835312ba 0x52c0da82ab0196 0x18b41688639062a 0x27cc19e40038006) (w 0x41c2fd40038006 0x12dc3b540a381ea 0x273450240f58ed2 0x6d60f18b828297))) (q (q (w 0x99a155c0e10621 0x191c65142678bce 0x18cc4e443118c3a 0xd6e18d8b1c867f) (w 0xd6c1c68a2300ed 0x18944d540778c76 0x754262435b8a52 0xe5666087e483ab)) (q (w 0x1b4a1d3c52119a5 0x4e438e43d78a42 0x10de31788f48837 0x27e20c7c389031d) (w 0xd7c33c427584ea 0x3fe28f80fe8a03 0x17ca0a7c62b029d 0x4343ff45058c5a)))))))) (q (q (q (q (q (q (q (w 0x161627888e08afb 0xc622c4c6451341 0x18a41a343198712 0xe262948962868f) (w 0x25622c6c5ad1645 0x169425145ed8c6e 0x8f630e823c8947 0xde22d2c5a51221)) (q (w 0x12440d343798c52 0x166e036859a834f 0xf21fdc3fb083d 0xa9c05c403d8b2e) (w 0x222a05fc0c5017e 0x220a153c84f0b42 0x225220fc88b0b2e 0x222a2cbc7eb0b6a))) (q (q (w 0x3a440245f38b3a 0x17cc44a46238ef2 0x30dc18d8c608be7 0x213c2d988948c73) (w 0x19e6336884c8ca3 0x26aa369c00b0bf5 0xdbc0cb46f38f62 0x30dc185436f8a52)) (q (w 0x3404a430b862a 0x4dc3df46fb8012 0xcbc17f47178262 0x154c2dd88dc8e3b) (w 0x40455b47e58c6e 0x20563198b8e8fff 0x153a410c0f7099d 0x7c4b94835910a)))) (q (q (q (w 0x16c09380c90602 0xb34141405b80da 0x216e03287ea8507 0x221627984ed1365) (w 0x1ec2443c9790a9d 0x148c5b3437386e6 0x1a94064867a9177 0x226c2af801d03f6)) (q (w 0x13c406b8b78803b 0x32643684b710be 0x1faa33dc5130f6d 0x11142f985c10326) (w 0x30641ed84f10aee 0x64e25b885f0cf6 0x1a544508bfd05fd 0x15c21c88d50842))) (q (q (w 0x32433d8c190326 0x13c4093857707b6 0xfcc43684b710be 0x32420f814c8193) (w 0x326436857707e6 0x2c0c5ff860f1519 0x15dc2a586450356 0x49c60c84a90a26)) (q (w 0x107c25b885f09e2 0x92400e414d8aee 0x10f422183c90b8a 0x2ffc554856900ae) (w 0x64e31e87210aee 0x1e640c981ab0a9d 0x217c27881270a46 0x220c0a683ff096e))))) (q (q (q (q (w 0x13c42a38577083e 0x5360a684b710be 0x164c2e085f10fd5 0xf6c33d8c190876) (w 0x217c27880c9029a 0x98a064c86d096e 0xc7c10482bb11d2 0x5640df8754829b)) (q (w 0xb9a0c9c057011a 0x1e640ba880501b6 0x1b440028017037a 0x36e1d287b50702) (w 0x6fe1128127097e 0x6fa1c0cb850c79 0xdb444141bf8a72 0x128429e850908ce))) (q (q (w 0x5c06b807307fa 0x6dc4278bff1552 0x135c06d84bd07ee 0x217c44881bf097e) (w 0x1fac1ff8127096e 0x226c395868d044a 0x1bdc38f86f10e42 0x177a06dc63d0e52)) (q (w 0x157c234801f08b6 0x98410488830aba 0x5c3e780570e1e 0x6f407d80d91552) (w 0x201418f81750f32 0x226c47487b505c6 0x9b41be832f0d1a 0x1cac390871f065a)))) (q (q (q (w 0x224410d863d01b6 0xffc09384b710be 0x2cec38f40db8fd6 0x49c06d8306837f) (w 0x78447840db8702 0x9b6442810102de 0x1c42183c9cd10f1 0xb3a196c10101e2)) (q (w 0xeec145869317f6 0x1992145c38d077e 0x10cc35842cf8c8a 0x24e4149847b06da) (w 0x18ac66a83db0ad6 0x103c43684b710be 0x10fa197c5530816 0x103e2a98cd507b6))) (q (q (w 0x266c20fc9b5060d 0x237a210c4b710da 0x32bc43c4439883e 0x217c25b886d139a) (w 0x21b221fc5530e66 0x103a21cc4b70872 0x107c220440f8c56 0x108454a8abf004e)) (q (w 0x1f9431b804f0486 0x217c25b843910da 0xcbc2a9843f081e 0x18dc121890c809f) (w 0xcbc2a984b710da 0xc1a121c04f0006 0x217c1ed88cd09e2 0xcbc027862d0486)))))) (q (q (q (q (q (w 0x269c532404f8aa6 0x4dc09887108487 0x103e190833c865f 0x151a20fc5131185) (w 0x13cc08284cd08da 0x267c33144218a3e 0x13cc082833d03c2 0x21e420f8421174e)) (q (w 0x18bc392440f881e 0x103e4dd840e883f 0x21e40f08675105d 0x2bda210c8950ce6) (w 0x2f3443644398c22 0x10fe207885f096e 0x2b3c4d383b5135d 0x1c440b7826d10f2))) (q (q (w 0xbbc21c843f18f2 0x4c4457426d8646 0x12dc436826d087f 0xc1a136c40f10be) (w 0x21b4136844189da 0x9b6207885f096e 0x273443c84ed115d 0x21b41368207065e)) (q (w 0x9b6207885f096e 0x4dc03d844102d5 0x217c25b886d04da 0x2bfa03dc323081e) (w 0x5b2136c4b90976 0xcbc63c84210882 0xc8c03d810101e2 0x103c42f84b710da)))) (q (q (q (w 0x9b613684c480f7 0xc8e09b84ef1781 0x2a5c191898d0e21 0x12dc43684ef0642) (w 0x10fa220c40f10be 0x110419e443f89da 0x267c5d687808883 0xc845ce879b04fe)) (q (w 0x4dc197832d067a 0x12dc436830709da 0x22bc207885f0882 0x12dc436830709da) (w 0x199213fc40f10be 0x108413f432d8752 0x1c4402288c684ff 0x11ac51f418f831e))) (q (q (w 0x152a197c3cf098a 0x8dc1c1440f8356 0x554030815a8707 0x125c66e842c80c3) (w 0x17d438987150d6e 0x110633a87ee8843 0x31c03086db0035 0x133200dc125003e)) (q (w 0x16e455e401f87c6 0x31e42b835080c3 0x49613d89470d15 0x19d43f78af51861) (w 0x242414543519006 0x82c2e3428b86aa 0x1da105c56b0ae6 0x268c304861f080a))))) (q (q (q (q (w 0xc0457d857e80ef 0x1b8c57c896086ab 0xa644f1445b8e52 0x119e1f989848533) (w 0x3202235c11f0f3d 0x128613684978246 0x2aa229cc46d0999 0x25da29ec0690366)) (q (w 0xddc495457f88aa 0x20140098a5f0fe6 0x31c1a887ed1412 0x11ae235875e8027) (w 0x11020e6c1cd0ff1 0x1e7c504880514da 0x734276875f023e 0x4c40183510fda))) (q (q (w 0x11aa063c7f9018e 0x1fb43f7891903a2 0x19d43fc853b06a2 0x4e0098803018e) (w 0x31e3cb80e30eed 0x28ec06184730151 0x25741af82a50562 0x21b4336886a8153)) (q (w 0xa965ba8521039b 0xac606682850e45 0xd4629084f10a95 0x183436e84610d6d) (w 0xef42f782b90802 0x1ea2200c8670cce 0x11061bb8393149a 0x292c200860f14c1)))) (q (q (q (w 0x1c6426284b90882 0x1c9c36686ed1242 0x18f439587210e3e 0x21943c5859d01c6) (w 0x307428485291416 0x108c24189e104a2 0x2bd4407835110a2 0x234c307837a8803)) (q (w 0x14542bb859d0afe 0x6cc2d38bfe86f7 0x18943d48863023e 0x21943188ccb11a2) (w 0x1d2c00980e906f6 0x2b8428a85cf1192 0xac427b876b0802 0x2bd4407863f10d6))) (q (q (w 0x15320d9c35110a2 0x21840d98525095a 0x1c8c292854a8367 0xac626184f9019a) (w 0x23043fb8c670025 0xe9c3138b3d1192 0x1862158c2b110a2 0x2eb4376878b137a)) (q (w 0x153c39085090a52 0x214427c863d0a96 0xac41288a0b124a 0xbf2158c8410ed6) (w 0x3b4136435186ee 0x17bc19082270026 0x282c1a886670776 0x1e2c570848304a2))))))) (q (q (q (q (q (q (w 0x142428a85290a4a 0x10643ef822110ce 0x2daa1a8caf5101e 0x324c460878b0686) (w 0x4c0c188630c4a 0x1bb449083511192 0x1c8438f86cd0d1a 0x2bd4407863d0e56)) (q (w 0x16cc15884190fbe 0x21b438581b31082 0x21ac33988610cda 0xd44152885086a3) (w 0x21042d988610562 0x19cc336886d0366 0x20c2152c86b0e16 0xac62eb8863079e))) (q (q (w 0x2e0432c89bd0026 0x214431885151496 0xd46432829d124a 0x196400986250561) (w 0x1c8c29288c91996 0x18f4390889b06a2 0x24944288c1d0fbe 0x1c8a158c865053a)) (q (w 0x313427c80cd00e2 0xa7460e89250562 0x21042d982a510ca 0x19d4430886d0366) (w 0x21ac38586730cda 0xa962898b9c8367 0xcea158c95d0025 0x2192181c30315c6)))) (q (q (q (w 0x38c5ff859d01fa 0x6cc0d5892510a2 0x1af207ec67310c2 0xd0c1b180130fee) (w 0x1dac08f81db0356 0x7443d483a5123a 0x218457a880f0366 0x218a1a8c86b0ce6)) (q (w 0x26f40718bff0b4e 0xd4449280fd10a2 0x1e2c3d4880f023e 0x76c0e88af50ed6) (w 0x21ac3398861123a 0x3f61d281b30356 0x73638581b3839a 0x63a1a8c3630025))) (q (q (w 0x2f44595824301f2 0x63e15d88e90c5e 0x1b34093821b0601 0x2b444542438e56) (w 0x5342e085bd109e 0x18f403d87790486 0x3e4482424380ca 0x53413580470e22)) (q (w 0x23a412185930afa 0xc7c03282090576 0x211c21b8ac48487 0xaee18f862f12ba) (w 0xb04474895d17b1 0x36c0c981ed04c2 0x21e431e872b0d3a 0x49c12180c91456))))) (q (q (q (q (w 0x1de4317824909aa 0x36e18f806500f6 0x20640c9c2d11389 0x194445831f01b6) (w 0x90c0c7881881b7 0x64a0c7c0650412 0x33642104193863e 0x122c1e984bd0d02)) (q (w 0x2d2c37184d7097e 0x1c7c394889b0de2 0x93c31e82250e42 0x64c40c812707fe) (w 0xa9c1fb818f1106 0x224444580db109e 0x1ee032807b0ef2 0x18f206dc5bd0299))) (q (q (w 0x1ca40c781939456 0x1d540dc85750d36 0x2574423845301ae 0x9fc3bc831f0c5e) (w 0x5d603281750f32 0xaea06dc0db00f5 0x1ed2112c2390466 0x18e20bacc5302ea)) (q (w 0x1e62119c2d10a02 0x211c06b810b02ea 0x206411280db1456 0x9fc3bc862f0466) (w 0x16fc02640db80ca 0xadc188823d092a 0x18c41c885f90cd6 0x89406d82730582)))) (q (q (q (w 0x64a026c06509aa 0x9fc3bc821b037e 0x63c026807b00ca 0x8bc11a82ba81b7) (w 0x13403d80db1032 0x2004388404d80ca 0x10dc168862f147a 0x1ee40c831512ba)) (q (w 0xb4403d82730f95 0x2b1203dc819062a 0x6f448d40db81f2 0x13942738879109e) (w 0x1e6406b827f0ef2 0x6f45ff41758216 0x2a94658418f824e 0x63c43c84f1109e))) (q (q (w 0x9fc3bc817510da 0x5d6085879901ae 0x2ac25889c71179 0x15c42787550f6a) (w 0x235465881b9035a 0x63c43c8aa50aea 0x21e408a87b4831f 0x1b40de81ad109e)) (q (w 0x213a0c9c15702aa 0x1cac08a86b30b4a 0x220c5728ba310f2 0x257417881ed041e) (w 0x9fc3bc838f117a 0x47c62841bf90da 0x1de40c781bf0f6a 0x21b4162888b04fe)))))) (q (q (q (q (q (w 0x36c3cc8175031e 0x1de431780d70216 0xb405441bf84fe 0x5643aa80571476) (w 0x269c1b08aa508a2 0x2a740d6811f0752 0x22f43da827f0ef2 0x18bc17982f5051e)) (q (w 0xb62cb807b0fd6 0x45c4368aa50325 0x36c0df8799031e 0x1ec01680d70216) (w 0x165c13f87790fd6 0x2a60ba8b8e805b 0x5d657289c910f1 0x22f44ae82ef041e))) (q (q (w 0x135413f8779071e 0x24cc3da8143031f 0xddc13f87790152 0x2a41c0886c8153) (w 0x2a61bb827f0ef2 0x49c3da818f10d9 0x1de417f8a4d022e 0x36c151837704fe)) (q (w 0x1fac016861b0152 0xbba016c07b0b2e 0x84c28289990066 0x49c43681750067) (w 0x9fc3bc82ff022e 0xf24586842a8153 0x21e403684e509a2 0x13546038ae5109e)))) (q (q (q (w 0x186c13f87790c5e 0x269c1f98c4a8287 0xf245ac884f129e 0x1de431784d11166) (w 0x1d520bac0db04fe 0x1504427898b0e06 0x2c3cc817509e2 0x9fc3bc85130a46)) (q (w 0x1d5401187b482eb 0x1b438184990b56 0x2a744d3884f1816 0x1f143e384f10792) (w 0x18bc0ba8b5709a6 0x8e06d827f0ef2 0x8c28f83e309a5 0xee2011c0db0c5e))) (q (q (w 0x13ec042803705d2 0x18bc5c383e3013a 0x2761698a4f04fe 0x5c20baca4f0771) (w 0x62419883ab0cb6 0x108c0428037012e 0xde0de84d109f6 0xdc54283dd109d)) (q (w 0x16c34f86df088e 0x13fc3408371049a 0x6f429a80d91552 0x2a741b082e901f6) (w 0x130c28481750686 0x1acc00a82d30c5e 0x1bc4390889b0d42 0x88467280a90e3e))))) (q (q (q (q (w 0x25443aa86cd0602 0x18f4395869d10f2 0x21b4093861b0c42 0x134a01bc27f0ef2) (w 0x27401b8b5719b6 0x8c43c89510eaa 0xc0410d82211116 0x220c0a1886d024e)) (q (w 0x1cac34e86cd0c5e 0x1c4431e87290dc6 0x36c30d862105aa 0x1c44019827f0ef2) (w 0x8e06d862105aa 0x1de443c8aad09f5 0x15041df403384fe 0x213c49b82b90066))) (q (q (w 0x6a019c27f0ef2 0x6e2af855d08d2 0x21e407d81bd01b2 0x108c27384f110da) (w 0x1a74359889b0066 0x13445d1872b0e42 0x130c35380351106 0xbcc54e827f0ef2)) (q (w 0x36c01182f503da 0x16ec02740338c5e 0xdc2f8888a806f 0x1de43f5815d10da) (w 0x1692027c59704fe 0x19cc43c405b9566 0x162c44a86d709ca 0x2ad431b85530436)))) (q (q (q (w 0x7b417989a70bf2 0x213c036862f05ea 0x1d5204bc27f0ef2 0x2760d581b91316) (w 0x2aa454e827f0ef2 0x222c04b886d024e 0x13c427806d00b6 0x9fc3bc8033166e)) (q (w 0x8c17982f503da 0x1fac03d8597005a 0x2252019c62f01b6 0x25e33e825f0c16) (w 0x1d543da8a4f06c9 0x2a60d581b9035a 0x5f431b8b7b1919 0x47c343886d0f6a))) (q (q (w 0x2a404b8117024e 0x158c49d805b1116 0x213c37d83c90ace 0x1a9c388804f09a6) (w 0x2a7413f877905f6 0xbd40f6836106a6 0xb401182f3134e 0x36c3f5807b0b2e)) (q (w 0x134a027c0330c5e 0xbd40278b37006a 0x1ec2cb802d0046 0xcc31780db0fd6) (w 0x213c4fe84d2809f 0x9fc3bc804f00da 0xb4011828f05ea 0x36c3f5807b0b2e))))))))) (q (q (q (q (q (q (q (q (w 0x262a011c0330c5e 0xce033875503c6 0xc1c01184e51029 0x16e0938914809f) (w 0x226c180824b0035 0x1c8406c86cd0d3a 0x2e8c5548bff0e56 0x17c444580371106)) (q (w 0x21e40de805b109e 0x1de409385970fd6 0xcc3bc401b84fe 0xb4c4d8403384fe) (w 0x2cdc05584b100f2 0x6e406b87b50eaa 0xcc0ac88d50b56 0x220c5d1872b0d3a))) (q (q (w 0x1fac064888b006e 0x9fc3bc8127005a 0x1c027886d0036 0x130c317807b0046) (w 0x49c04e8aa88037 0x213c13f877900da 0xb42cb87eb0036 0x6e03d804f10da)) (q (w 0xedc1f08291014d 0x76c2698197143e 0xbcc16982ef0a46 0x2aa2019c62f0216) (w 0xcc183403780ce 0x1c00d8a9d0f32 0x223a00dc02d0046 0xb2c1de402389ca)))) (q (q (q (w 0x18c4167402d86be 0x13e56e873c8067 0x2b1a02dc33704f5 0x147c00f40798482) (w 0x24fc5ab86f880f7 0x1cd406340978c5e 0xa1457e409d81ae 0x2a62938517014f)) (q (w 0x2254070834f11a5 0x2ae1d28a6d1846 0x2ac3d9811f0e11 0x1eca055c4b510d6) (w 0x21ac384811f140e 0x1fa41ca80ab096a 0x54416f82fb0652 0x1c457e40ab9112))) (q (q (w 0x1c627580cd0dfe 0x2bc3de887b1549 0x21ea064c63f0f86 0x21dc0db8bff1326) (w 0x29b43d9811f0192 0x2172064c06510d6 0x35c0748bed07aa 0x19443580c901b7)) (q (w 0x15fc07f894a8193 0x3ee31988770c02 0x2a42a540ff939a 0x235a054c4eb03b6) (w 0x2c0c1e486110c3a 0x1bbc43d8431098a 0x193c36088d30bae 0x1e5c3fd834f0a22))))) (q (q (q (q (w 0x3a44e688770152 0x225431980ff10ba 0x12c43a940a98192 0x1af40d581b90a9e) (w 0x3fe09380e1069e 0x1e5c0a1c1db173d 0x217427880ff02bb 0x273443b80ff896e)) (q (w 0x32444a80a910d6 0x292a054c84d0156 0x2284055ca4d06ee 0x47c0db81550d2a) (w 0x21ac53680db0f66 0x18c442689cd00ca 0x1cbc37940c98152 0x3074435840b09d6))) (q (q (w 0x36e318857700ca 0x225465780ff10d5 0x2134064887701b6 0x12dc42e40a98152) (w 0x13ac278826e8193 0x1c7414f825281b7 0x227a07fc30105fe 0x5c6032886b09de)) (q (w 0x5c420584051605 0x19443586330c7e 0x2a43bb884d139a 0x12b42bf8afc82e3) (w 0x101443b879b0c66 0xa9405341758816 0x21ac25b885d0b02 0x21dc27b81e102ea)))) (q (q (q (w 0x62627b82a482eb 0x217425b889f10d5 0x6263bb84f70312 0x21ac3cd84ad014d) (w 0x62427b81e1096e 0x63e43b877702ea 0x29e43b8581014d 0x5d40c4818f10ba)) (q (w 0x5c443b81e109ee 0x2a642680a90eee 0x17ea0b8c51f11d5 0x5d658f898d0646) (w 0xab44ff8b330bf5 0x21ac25b885d11de 0x78427b8b1f02ea 0x21720c4c0130642))) (q (q (w 0x29a0c7c4b71166 0x17ec0c9c93f0a26 0x4c25b885d031e 0x63e42680a90a76) (w 0x2bf20c9c53b0325 0xc7c55841bd8dfe 0x6b45ff839510f6 0x35452c81170f66)) (q (w 0x145c2818797018e 0xb540048777195e 0x152c0c9885d037a 0x1c61b1807081ab) (w 0x3565fa8ba901a9 0x20d4657857f0a6d 0x10f20c9c6331196 0x12a417b8abf004e)))))) (q (q (q (q (q (w 0x252c57e87b1101a 0x145c0bb41bd8bf6 0xd840518869037a 0x17ec60380710326) (w 0x524457407181aa 0x63c43580d500e2 0x2a40c4801305f6 0x223c0534071909a)) (q (w 0x12dc42e80a38a76 0x2134038881510d6 0x1fa4594803680e3 0x29e3178b79108e) (w 0x17ec2c984090875 0x35c07c84c918a6 0x94453a886b014e 0x6ac2a1851315fa))) (q (q (w 0x7443d981db0f2e 0x161445981e30ea6 0xcc43d40a78c5e 0x21ac4538c53070e) (w 0x3c06b88151756 0x88c26787b70bf6 0x76c3cb80a7127e 0x161445981d10f66)) (q (w 0x1ecc08f80130c5e 0x29e0c4877703a2 0x21ec1ca821b0299 0x1ecc44f840b15ae) (w 0x164c25b886b0eee 0x2ffc0aa86951142 0x47c053885d018e 0x6ac0ed81d10f66)))) (q (q (q (w 0x6243bb801300e2 0x213406d884d0152 0x1c44e6887680e3 0x2732053c86b00ca) (w 0x29c038887714da 0xc84277817481ab 0x18bc5ac84d081b7 0x5d631489cc829b)) (q (w 0x18fc3f480af15c9 0x1ddc26a89cd1856 0x2a4009884d01b6 0x36e053807110ee) (w 0x1a74490803d00e5 0x1cac38f80df01b2 0x18f45548bff1112 0x92442685930b7e))) (q (q (w 0xa0c3f889cc80e7 0x1e8408f888100e6 0x75c04687770f2e 0x21dc42680bb03ba) (w 0x6ac06a87b300e2 0x2a4009831f01b6 0x22644a3834080e7 0x21ec5ff408d84f6)) (q (w 0x8c442380d70f42 0x1fc2fd82691252 0xd8444b81750dfa 0x21dc0a8811f03ce) (w 0x2ee18f81ab0f66 0x222443d83f3009d 0x81c10d808f1216 0x1e8413582691102))))) (q (q (q (q (w 0x1ddc65f84ef055a 0x29c038884d0176 0x4c18f80db01aa 0x9e2027c0730152) (w 0x174a039c0f10262 0x9844ae83a9055e 0x4041038ab70872 0xc7c03983390bf6)) (q (w 0x35c2d489cc811f 0x23c3bb811f17fe 0x4c0d587b310ee 0x15c5558cbe811f) (w 0x21340278593011e 0x1ecc05380710152 0x13e06d81ab01aa 0x23e169817505e1))) (q (q (w 0x1cc05dc3390bf5 0x62c0464073863e 0x1cc0f38175108e 0xb34169808f040e) (w 0xed416088e9058e 0x4c426831f009e 0x29c03888770152 0x2732027c0db01aa)) (q (w 0x135457280739326 0x3c405d408d8fd2 0x21da047c0130202 0x2914177407380e6) (w 0x238c464808f0177 0x21dc4e6862906c6 0x2322047c0130642 0x2ee1b188e30176)))) (q (q (q (w 0x2343bb8073011d 0x1c443b80a7009e 0x13e42680a90026 0x4fc2fd86c513d5) (w 0xc545618117028e 0x4a038c31905a2 0x13c62c40739002 0x11fc404408d90ee)) (q (w 0xe7438285fb05b2 0x23e09c84ef0646 0x13d45e1811b02d1 0xb4451080c8814f) (w 0x13c40f180a28153 0x4a064c4b710ba 0x36615580d59166 0x154c203890719a9))) (q (q (w 0x18f444485931652 0x36e27882490676 0x36208dc3150025 0x19c06d872b0d3a) (w 0x22ec3cb80c90ea6 0x32625b885d09e2 0x30f43d981d10145 0x1a7425b885d09e2)) (q (w 0x13c40ae80130e56 0x12a06cc4b710ba 0x1ecc1c581d10282 0x16bc59b80d718a6) (w 0xb4418a82490aae 0x217437087970c5e 0x10f2025c5fb096e 0x10f206dc053008e))))))) (q (q (q (q (q (q (w 0x36c184804500a2 0xc6433d83db1662 0x27fc2fd804b1102 0x21742788249062a) (w 0x161457e404b896e 0x16242a984070c56 0x18f444485931652 0x32402580d90676)) (q (w 0x92440b84b710ba 0x102c2e284448097 0x147c03d8b19004a 0x3261ee84eb095a) (w 0x36629d8caf01f5 0x2d3c3d981ad0f2d 0xc541688a5d00e2 0x13ac0ed816680e3))) (q (q (w 0x3ee3fd879681b7 0x1a34038801301b6 0x22241ca833b0e56 0x36e1248af5112a) (w 0x36c20585bb0051 0x1822014c4eb095a 0x26405f40db9296 0x15c3cb87530962)) (q (w 0x115c5f784510356 0x4c3b2869d17fe 0xcec03887b30e56 0x22241ca8117028a) (w 0x36c22a8caf09be 0x13ac12481510052 0xa6003885d0c76 0x21405f802f0889)))) (q (q (q (w 0x11443a984b103c6 0x13ac08b81450f66 0x1a7426f8653000e 0x22242e2833b0e56) (w 0xa431d84eb0492 0x102c304402981b2 0x4fc2fd40298052 0x13ac457402f828e)) (q (w 0x12c4358029005e 0xb6447f4029902e 0xc6c18482350bf6 0x8bc19a404b871a) (w 0x148c0ca88211352 0x9c2038c31b03b6 0x5c3e7891f0d52 0x6b46298013007a))) (q (q (w 0x248403887971952 0x1c8438f869d1136 0x220443d863d0e56 0x3446308b791112) (w 0x13c418d82d90196 0x21ac1c684b710ba 0x1fa4025811700ee 0x226c35481fa802f)) (q (w 0x314c39080df0f9e 0x110c2c9863d1952 0x220428983c91662 0x13c45bc84cf09a2) (w 0xe601c84b710ba 0x133c01c85230f2d 0xe625b885d09e2 0x314c2e887a110f5))))) (q (q (q (q (w 0x35c613879701d6 0x8d402883350072 0x54400b85fb00fe 0x1dc435838d0636) (w 0x17ea00bc7e90096 0x5c3d981410276 0x28a00bc7e90096 0xe625b885d09e2)) (q (w 0xf60e8814510d6 0x137a01cc1d10071 0xe443584eb0c76 0x16fc1c14039807a) (w 0x21ec654403d8636 0x13c445d82950f2e 0xe3442e8013061a 0x21ac4ca84b70152))) (q (q (w 0xe43d9803d00ee 0x1fa418d80170116 0x5e40b81510052 0x29c044812f0bf5) (w 0x23c43584b710ba 0xa60f0831d18c6 0x23401480170eed 0x5e426804f102e)) (q (w 0x10143dd86ad0a6d 0x2d12014c44b08aa 0x114184403981d2 0x168c5ff403d808e) (w 0x18ec27587cc808f 0x13e27881708097 0x1ab2028c1d10a99 0x4bc43f407187f6)))) (q (q (q (w 0x13400d407785b2 0x1ffa00dc86d1366 0x19407e404d841a 0x216032886080ff) (w 0x156a044c3e50015 0x1572045c81312aa 0x1424372408d8bb6 0x23e0ad896d0d2e)) (q (w 0x2072051c1db0515 0x29e412881f10ea 0x1d8a054c8751105 0xd640cb40a7814e) (w 0xb5407c82f681b3 0x2c28d801e81b7 0x4b41fc84d6803f 0x3e609b85fa81bf))) (q (q (w 0x254a07ec5f70ccd 0x2f5a096c5f7091a 0x53400940f981f2 0x3e40988bd6825f) (w 0x263c614898a81f3 0x4e60938b0a8263 0x145c09dc00f0da5 0x4ea0a0c52718fa)) (q (w 0x12bc2a4413b8022 0x1474298813a829b 0x1464295813a82bb 0x2e240b4cccb02cf) (w 0x5d61d8815882e3 0xa6a0bbc4ad0275 0x70c3bd418988fa 0x56c08f80691512)))))) (q (q (q (q (q (w 0x56e1d281ab02aa 0x4a40f884bf0001 0xc0410e86b50d86 0x61a681271142) (w 0x18443d88c3b06e5 0x62e29188208253 0x15fa0c7c4eb0a95 0x1d0426741938c66)) (q (w 0x65632085190c4e 0x6f632c8b9b0cad 0x331a0dfc3610025 0x25e40a041c3889e) (w 0x184453a8b0283cf 0x1a1435486c883e3 0x227c249893083f7 0x33244d5421d8c66))) (q (q (w 0x189c3ef8633043a 0x4cc5b8422380ca 0xe4c09e81728267 0xf7c05e413d838a) (w 0x29b403287de82e7 0x8ce51e8012844b 0x18e03180e502ad 0x2d0a11acaf51685)) (q (w 0x1f840ed854d0a52 0x2cf45a1423d9096 0x90e5bf86648483 0x12bc25586eb0c8a) (w 0x1cac29e86cd0e7e 0x20cc3ae863d023e 0x18cc27584ed0fb6 0x212c3f084b70fbe)))) (q (q (q (w 0x9340f3854a849b 0x9043ee84b70fbe 0x212c3f081db047a 0x2d0a0f3c2350faa) (w 0x79c112c79d044a 0x8f652f8b4283cf 0x9063ef866d10b5 0x14845a1423d847a)) (q (w 0x93642587e10a9a 0x1e6c3ae8cb716c5 0x9343ee84b70fbe 0xe4c1c6879d0faa) (w 0x212c3f0823d06ee 0x2d0a11ec1e70efe 0x11bc4bc86eb0a2a 0x12dc3ef823d0a7e))) (q (q (w 0x1f5211ec84b0fc2 0x1dfc0d682eb046a 0x32dc112823583ce 0x63c27688330eba) (w 0x12dc3ef823d0a96 0x63e0f3884b0fc2 0x212c3f084e50481 0x2d0a112c18f0fba)) (q (w 0x1f7411282238446 0x13ac386418f831e 0x8d44198395044b 0x12dc65b87df0c66) (w 0x1d741d2852f03ce 0x212c3f0818f03c2 0x79c11187dc83cf 0x20cc090853c8447))))) (q (q (q (q (w 0x139427887df0fb6 0x1cfc0f387dd0446 0x78429781e30eba 0x212c3f083a5031e) (w 0x79e30884d2831f 0x1fa2111c11f0a79 0x2c6c04a418f831e 0x1df400940958186)) (q (w 0xe640c787d6846b 0x8f616a8012831f 0x286a06cc10b01b1 0x40c03d410b8c22) (w 0xc84009407b89e6 0x9062de89d68207 0x4a126c9790f35 0x834009424f86d6))) (q (q (w 0x8061008012841b 0x4a12fc2f10025 0xbcc009426b85ea 0x9c61a9801284df) (w 0x4a13cc35f0025 0xbdc0094105820a 0xa1617780128507 0x44a087c2df021d)) (q (w 0x41c009411385be 0x3c60788012820f 0x4a080c1010025 0x18a4009410d821a) (w 0xa4631780128517 0x4a14ac62d0025 0x81c00942a3863e 0xa9618b8012840f)))) (q (q (q (w 0x4a153c2d10025 0x82400942b985a6 0x83e10780128413 0xcaa109c2130025) (w 0xb7c19442bb85be 0xb4616f8326858b 0x4a10ac2df0429 0x257c00942d392ae)) (q (w 0x34e16f80d285ab 0x4a174c8b10025 0xa3c00942ef92fa 0xbc649e8012851f) (w 0x4a179c9ef0025 0x122400942f593d6 0xbe617c801285ef 0x4a184ca430025))) (q (q (w 0x2b0c009430d9506 0xc5637380128623 0x4a18bca930025 0x2324009431993fe) (w 0xc8654e8012863f 0x4a193cae50025 0x2d640094329933e 0xcc647c80128657)) (q (w 0x4a19acba10025 0x10cc009423b8476 0xce64c68012866f 0x4a1a0c96f0025) (w 0x197c00942ad855a 0xd4e5c08012869b 0x4a1accbaf0025 0x1c6c009435f946a)))))))) (q (q (q (q (q (q (w 0xd8e16f8b6086c3 0x4a1b2c8db0025 0x3124009436b960a 0xdce4a0801286e3) (w 0x4a1bdc2df0ec9 0x72c00943819856 0xe0e22e80128397 0x4a1c5c8e70025)) (q (w 0x275c009437986f2 0xd1e1a38012872b 0x4a067c2df019d 0x3264009439994d6) (w 0xeae2808012873b 0x4a10bc2170025 0x1a3c00943b798b6 0x3ae16f80ea87ab))) (q (q (w 0x4a1f1cab70025 0x22d400943f9927e 0xffe16f896887f7 0x4a16fc2df0c45) (w 0xc2c00940038006 0xdbe1b780128617 0x4a13fc27f0025 0x107c00944018872)) (q (w 0x25e04b8012880b 0x4a00dc01b0025 0xb4009409d813a 0x36e06d8012805b) (w 0x4a026c04d0025 0x4c400940bb8176 0x36606c80128263 0xaaa009c2410025)))) (q (q (q (w 0x131c0cb424180d2 0x10661c686628813 0x244c30e87c90b1d 0x107e20887d90bee) (w 0x297c3e183050aa9 0x1f0c249889e8843 0x5da219caeb09d6 0x27b42ff41778952)) (q (w 0x6162818184886f 0x153c0bb8caf0325 0x10ee2738a748873 0x268c21ec61116ad) (w 0x2b9c2118017089a 0x152a220c04b09d6 0x2c5c2a384b103ca 0x110427589711176))) (q (q (w 0x12c2758ae70bf6 0x222c33688888097 0x13ac5c784db032a 0x7c20cac633195e) (w 0x79627585850c1e 0x6563dd81950275 0x1614307822503ca 0x2c1c2704195832a)) (q (w 0xb445f841e5881a 0x17a40e88273051a 0x3240a484811812 0x32c2fd8b170056) (w 0x6542bb804b03d2 0x7941fd804f14ee 0x12b41ec85850c1e 0x2a015c33f09d6))))) (q (q (q (q (w 0x3ac0cd8b570fea 0xac27584311392 0x13743a08010809f 0x2d5c075810f0aaa) (w 0xac275860f0c2e 0x13e027854a8193 0x12c31984eb15dd 0x32c06484de8097)) (q (w 0x326275800d07f2 0x13ac3078b570bf5 0x43e064804b022a 0x13c3568115066d) (w 0x13ac064804b021e 0x13e5c785fa8097 0x3260798b1709d6 0x132c1e1813713a1))) (q (q (w 0x2c5c07980c90c1e 0x18cc02740c989d6 0x3240258b6701ee 0xf741e1404b89d6) (w 0x133c3078b8f099a 0x141a027c4eb0096 0x13c00884df01a2 0x133c30786110862)) (q (w 0xae275802b0096 0x147c289843b0021 0x5c41640118056 0x2c1e28600802f) (w 0x147c008843b001e 0x252a007c02b0a26 0x1982008c5150a4a 0x4ea015c6330c8a)))) (q (q (q (w 0x13ac37f89b7019a 0x13e00183268097 0x1762064cb970679 0xba079c825128a) (w 0x32631b89c90192 0x4240a48965003d 0x534578401f8012 0x13345d5862b0e8a)) (q (w 0x2ea4068818b0a7a 0x7c2f687950f46 0x20bc3fd87850a46 0x201c17f837714be) (w 0x1cac366868d0192 0x2e2441685b30c7a 0x272408b84e5171e 0x3c40e81510c6e))) (q (q (w 0x147c2898a7a803f 0x32400f80968193 0x18dc2728b89171e 0x3a42078bfe803f) (w 0x137c08b801f103e 0x207204bcc690c6e 0xb540cb40c9995e 0x172420f82190fce)) (q (w 0x115c1cf80990006 0x6ac0d6869d0f0a 0x14f4554872b0e8a 0x207c124806d0c7a) (w 0x3242d98423003e 0x22e40178117105a 0xc1410140d185f6 0x5ec3328c130586)))))) (q (q (q (q (q (w 0x2fc52b86451756 0x6b43c280990fce 0x22e40a281470356 0x26609f848705f6) (w 0x2ffc06b80e907a9 0x14f43a284870132 0x45c00f881f0c6e 0x26617d88b9027e)) (q (w 0x307444d80f3105d 0x95c31e80990e42 0x15dc06887d71306 0x16cc211801f103e) (w 0xbec017882d0192 0x17456688928133 0x20a4412858d12c2 0x542d9801f103e))) (q (q (w 0x25c0a08784802b 0x1b8c00a800317de 0x1cac39087290d3a 0x20b406485b30c7a) (w 0xbec45c802f022e 0x26426c841107e6 0x2b1c59a8352802b 0x15dc05385c9083e)) (q (w 0x324211801f02a2 0x261204bc249105a 0x185403c4099802a 0x2bac56340a7905a) (w 0x264053830f0b0e 0xaec00a882d0c6e 0x25c12481510006 0x8144e98a108007)))) (q (q (q (w 0x185416c8a2f078a 0x126c37440978aa6 0x143c4b58ac68133 0xf3404c4097812e) (w 0x116c2c684bb0972 0xfcc20b8097104a 0x226c31b8829121a 0x18f439486e30e42)) (q (w 0x25e00f881f0b66 0x20bc271858315d5 0x25c2de882508f2 0x1f5c4c1863d0e42) (w 0x3242d980150006 0x7c40f863705f6 0xf344494003905a 0x20a441283d312c2))) (q (q (w 0x2bfc2cf4015903a 0x12ec24d849f147e 0x7ec1b840978972 0x25c21483c907a2) (w 0x20a43eb85570976 0x125c39486e30d1a 0x16cc31e872b0d3a 0x143435181c0812f)) (q (w 0xf441368aff0d02 0x126c252811f0232 0x18456581570856 0x125c00a809700da) (w 0x1bb4395869d1052 0x1ca437187211136 0x5640e85b30c7a 0x20b44a2829500f1))))) (q (q (q (q (w 0xdba03cc0e90816 0x13fc4178a7b0142 0x7640ea84490a16 0x10a43a2849b093e) (w 0x3194340807913b6 0x1c8437684111052 0x16cc31e87290dc6 0x39c07480d7103a)) (q (w 0x54071878501ba 0xfcc205882d0a76 0x1e600f881f100e 0xf241b88a7f0fad) (w 0x1742c6842b104a 0x5407480790246 0x1cac39486cd0dc6 0x201c00f881f0c7a))) (q (q (w 0x207441685b307e6 0x9aa00ac53b0816 0x300200fc60f0c36 0xddc3dc405d8442) (w 0x17638f805d1242 0x2e7203cc1030261 0xba204bc79b08de 0x277c1dc40998836)) (q (w 0x27da050c89904f6 0x29c409d40a78cde 0xf6c33d851f1662 0x7ac2fd807d029e) (w 0x1f631584f511da 0x52a05fc4f511c9 0x1f405f81cd00ca 0x13d447681eb0bf6)))) (q (q (q (w 0x4e4407407d8c56 0x86c53940bf92ea 0x83414140c982aa 0x14b458440d1849e) (w 0x39e0bb854681bb 0x2cfa079c4ed1055 0x840fe84b90796 0x1bb40748039098a)) (q (w 0xfc17f40218e42 0x35c141403985fa 0x297c34c8658807f 0x109207bc52915d6) (w 0xb8448140ef81de 0x33407341098dda 0x1b440540e789d6 0x43e0d68acb05d6))) (q (w 0x145413684830275 0x31fa08ac5090a4a 0x1d3c2f182890216 0x333c4dc892f0782) (w 0x91caf5058a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,562197647966791730944219014152751562432537),(1,69823768085957489419878425),(2,216055242866692),(5,119860593524869),(7,123709488275657),(8,9335065932723656401095),(9,571997516975338937817461235764),(10,571996308160195283480757141529),(11,7516782656),(13,9298122889585092427828),(14,1032473428561865705878389432326),(15,1112490274037334068),(16,513163423616188120063032123494243206758425),(17,1013430327111753888),(20,76171403447234030657413276),(21,15973703895),(22,7121298991499581726772),(23,118209782145156),(24,9003002016999425745029),(25,15503941822),(27,3837107432510172872721),(28,170428463505415),(30,855785096552194183),(31,9002857882567747993621),(35,3800213944362753769492),(37,1139534415212912800),(38,7121289984299857125428),(39,69822218027972258880102425),(40,1013430876397641887),(45,138001394286764),(46,13909313462567795351593),(48,12101424440460527869977),(49,10330505473188882989061),(50,2072663),(55,487338849888236701955296390821897056747536),(56,334876068919159280285525745920487898366086),(57,106115154108468),(58,16913375373),(59,106115154256019),(60,869282699281571892),(61,1013427027905290373),(62,125908377215129),(63,16980295873),(66,139103255052384),(68,1031444175261311109),(69,881482224122426133587744694326),(70,13134590744420476887076),(71,42040648717225507679179721829435736072),(74,4219236426774196490002951008534662),(75,8302007728900069138585),(76,7121267455305194324020),(78,604173076594254919707864236053),(80,75566940393296683177803948),(81,9076811500296479367325),(83,1835133),(84,623990693146725068796143673369),(85,11438120871649268195353),(86,113945095885364726577160217),(87,1139548160047898817),(89,7637807826662960914582),(90,113260906021007),(93,76473561128660095823151156),(95,963870386418819095),(99,702645112270397461),(100,6161460236192359563284),(102,139103322202328),(103,41543364945224170936768829274176536629),(104,73751042816591677388529716),(105,100067571884085),(106,972894630990356532),(108,66498779175494311507755060),(109,9002970478055991173172),(110,64382863906313925882445969),(111,12617996332615961337863),(115,1139534415548571849),(117,5756068781163868618805),(119,1387164216272003077),(120,84122639949876),(121,123709488029849),(122,117661972496408),(123,1139540463198068893),(124,1040450275608043652),(125,11363896979673946955801),(126,15503843518),(127,6287854018300656283510747156414486),(128,84122639835188),(129,106115288473652),(130,117108257234996),(131,86321663090740),(132,8458022326779689454908237087744053),(133,1130533264211607716),(134,117107988668468),(135,495231025676052007547784339476),(137,7822104116319625445429),(138,6896645730911677638192929737703430),(141,106115288719412),(145,28136727869174195528910734574945041504590194966544),(146,9003051563741280059564),(148,9076901592632139636936),(149,8744783623816507539616),(150,1108012515953598630),(151,65289853418943270651740212),(152,869295893890867252),(153,65289927228437564365152404),(157,14631420108),(158,968380033428332691),(161,1013428677709930653),(173,693304758610789744546911821844),(174,139103053660317),(176,1108003719122002073),(179,139103053717710),(180,9335151506614000402625),(184,76473561142183541169889473),(185,591788537418144567137638875270),(186,693310502447598723301567045654),(187,123709689569481),(188,1126020867819806867),(193,4169428086949006450729),(194,995397782834741403),(196,71334777741484990446018724),(198,139103322202196),(199,1376296),(200,3837053385466018144264),(201,15436832983),(209,8301750990182512992398),(210,257522661737839316826474324009),(211,4239536171769933726358021428469917),(212,94568738709654),(216,864796144030818462),(217,14362878038),(218,1013428677307277457),(221,60452489735315748238336020),(222,9335178522163846545580),(223,106115556941876),(225,1139544861445947611),(227,3837107432510172856337),(229,9335065917327406268468),(230,1753174),(231,116555279663177),(233,9335151485721332916377),(243,1130524467044843668),(250,619044377067026558689062912184),(255,6004316231099598000573751083728900),(256,95119098552372),(259,92919806599220),(260,125905424130100),(261,604186074281156559751379189893),(263,125905692565556),(265,125905155432500),(266,774711505958502453),(267,611611296037914189754841374772),(270,139102718189775),(273,3837251560343035125777),(275,108202919607636518232317959),(276,10846928735012546469894),(277,30829305680793252013326340),(278,10847144912193109417990),(281,9002857885867223064628),(282,1013428127953821748),(285,990910129816936500),(286,12013690932),(288,10330505473189151449105),(289,11438107360850386083865),(294,8302007728900203356313),(296,13893116079),(297,307041168638452088749129244700),(301,70427603671345663134802062),(302,84628017354219986402648089),(303,9002857885867223318580),(306,7261379967809664439706084396597321),(307,1139531665762689197),(309,9002839868169239298100),(310,841831266642862133021270769670),(311,9002857885867223187508),(312,106115557187636),(314,7121222419309793493125),(316,106115557072948),(317,12483674284),(319,138548733771828),(321,9002857882567748780084),(322,846777896022474804),(323,1603338648727035949),(325,16980549684),(327,9002839868169843277876),(328,16443416628),(330,16443547700),(331,138551887798344),(332,130302598029444),(334,139103724642493),(336,9003056068993060839629),(337,106115288604724),(338,101717107875892),(339,12282388532),(340,109961632620572),(341,10330415388002196004872),(342,7859218305039585189940),(344,106115557081140),(348,12550823988),(350,468430989786685462),(354,833265997897203765),(356,14905446628856175190060),(359,16510574782),(361,9002857885867558862900),(363,869295345410384017),(365,8449622214436684669076),(366,6715263401312416636937),(367,9297843628468399939605),(373,3837170482905358737428),(374,68009936535594184767242373),(375,968391031027605556),(376,139100905914420),(377,1139514621923090484),(378,8449437545956878884916),(379,9334876752947507666996),(380,9334921797190924009524),(385,3800308532600386084889),(387,16913268860),(388,8458230325791942949723785084305460),(389,74356059173768746019110964),(390,9076667383459068690484),(392,7932969250889076490292),(394,990909029164490804),(395,9002880406064718839860),(396,65289853477490067149840436),(399,139102986444852),(400,869298640253255708),(401,7933005276386017091719),(403,8412152194057900466201),(404,7121303501146523074612),(405,73751743860435316169031732),(406,1126035159726399649),(407,56494400865979539472231711412655800324),(408,1139548159443738676),(410,968358592548855860),(412,65289927187891973176582196),(413,25233776681),(414,2064576),(415,123709488275606),(416,959376132037197876),(418,14905446628856040955950),(419,9335083946570933411892),(420,1387155418836803613),(422,1139516818797789208),(424,139101174472756),(426,886458768956118825955314032678),(428,8301904131261742612532),(429,1139545961024725149),(430,1139536614571491485),(431,1139516270854783028),(432,8486371569251065790516),(433,702645110458195989),(434,55617339895198896143892503),(437,1040432130579152948),(438,1031445275242733716),(441,69823767986873897961095220),(442,76171329691790631067328708),(444,1139545961024184372),(445,684608721716158485),(448,106114214789172),(449,9335043399330275950644),(452,9335151503314123161757),(453,1112492474402766900),(458,574473397053909698367259484212),(459,15906668685),(460,1139531663682142260),(461,529898787237662592618434322457),(462,9334881259297323515956),(463,1261089810957910024),(464,131407076245671),(467,1139534415615606868),(469,9002880400566489784372),(472,7822320286348798533641),(473,139102583947348),(475,1139548159443583028),(481,108311694327940),(483,15436906723),(491,1139532216055480416),(495,131402243891334),(497,7121289979352054923316),(500,1026937276964864197),(501,116561655931021),(502,76472970819351584565723336),(503,1026937276696404133),(504,574473094970082798742581878982),(506,108210962388052655999623236),(508,990910679572701236),(510,262474421489161483201370275844),(511,40546078795684046355001807670527164469),(512,1130504672546816052),(513,15436677225),(514,7969952790684990742580),(515,1044962122311262409),(516,544759209370481702480035160204),(522,609136323133350497794323972231),(524,8302007724501217239200),(526,7221379694598203264339055242412052),(528,76473044606327328842653879),(536,1108009217821368521),(537,1139537164663185609),(538,13134568226422340100169),(539,74357756485908103752507570),(540,1013428677844213920),(542,1130524467246309509),(543,123709487784083),(552,10330361345906179227665),(555,10330559516384411435016),(556,120406322233476),(563,14429634631),(578,1612345848116158543),(587,10330505474288394600455),(592,56497869158019043824780073479331586068),(593,99135717629532080812924953),(595,1139534415213011140),(608,139101979844796),(668,8117540287063730528404),(670,3837251547148492914705),(680,8302025742199268319385),(690,1139527266909978678),(692,3837161475705969778710),(695,1062977070777794724),(700,1139516270384250934),(703,16510664923),(708,14698422455),(710,12101519022649973981192),(714,13134590746619634556996),(717,1022569908321455219912766332937),(725,10330568511489306730504),(728,3726625148993387438100),(731,1139548161054449852),(742,9003042556542897758381),(746,4362518558),(750,13134644787616005333065),(756,138554371768492),(757,4169292941025020641297),(761,138553901154409),(765,9798992004),(766,118210252169366),(767,131407076245678),(768,123709488177350),(772,1013428127148851383),(808,138551887888489),(812,139104060407996),(819,1949886),(820,9298185943824139460677),(828,13422796872),(829,1031448024424554697),(831,37480832969667857997201452),(832,218254266122244),(833,869298094524981415),(834,222652312633348),(836,1878060425221546052),(838,3547445),(840,1008926177124515936),(845,3514649),(846,3547417),(854,1108009217821417670),(855,13134563722822712729673),(857,3547433),(858,1783483730447679532),(860,1819512527466643500),(861,5132068673496402938026534823723168),(862,2213847997219260776468),(863,9298271529816292950212),(870,3547447),(871,4989940759450500810372508963602568),(874,57178161709076),(876,8458391268877382425687335111139353),(881,3514697),(886,3416405),(887,3514709),(888,3383639),(890,391236205834275834134270230548),(892,864771401797632064),(893,900812294652584073),(899,468422194163539999),(907,8265109703064537825376),(910,1396149423549374486),(914,9002984002598030352517),(918,981897982156128310),(919,9335065932723051692134),(920,7379400274594278998037),(929,69521536635568977767620768),(940,5829873772402676318229),(941,108211995446253181857202214),(954,1139540463197888669),(968,1139534415212847257),(969,1139532208941039644),(973,1013428127618572441),(984,134704671678662),(987,1031448024491663561),(991,1008886589873487968),(992,99135643833552435346219033),(993,139103657713870),(1000,900803498021822473),(1001,120410818732189),(1004,1044962122311327951),(1009,125357748715625),(1021,1387177408263856153),(1022,68009752068149049088393352),(1030,118761685827763),(1034,14497276039),(1037,1387164214124421140),(1049,13423149161),(1050,123709555318944),(1051,15238136640037842640966),(1052,7895918115861831000198),(1053,9335178535359596953804),(1054,1139534415280119956),(1058,15302459497),(1082,3726625148993387438105),(1091,1013428677844263072),(1100,12953575596),(1101,3416421),(1102,1387155418501259289),(1103,14497276102),(1104,3383607),(1105,2287643980713353723924),(1106,25691961310803128658108438),(1108,84627943648308485461057558),(1109,9003024538847128756420),(1110,139104060408021),(1115,9297884160865784561694),(1118,106115691282591),(1119,76472970796818189708927124),(1120,139104597278908),(1127,977365238222078024),(1128,137455463833759),(1129,57178631610388),(1137,139104597409980),(1140,106115355779241),(1143,689132664120836148),(1145,1878047777884643353),(1147,1067476821510561952),(1149,1878047778220187677),(1150,10846928735012546469897),(1152,1013416029701980302),(1153,15385052987366054633508),(1159,3416373),(1162,3837251552646520840214),(1163,12819292332),(1165,3837251552646520840212),(1168,3383655),(1169,139103322202266),(1171,1013428677374107801),(1173,57178765844502),(1174,12886147096),(1176,16980558062),(1177,468408449798234137),(1178,2292182186669900681311935191465990),(1179,10920801280799883427865),(1180,76171329691790631067287748),(1185,9335160520960953245874),(1186,8412616123095850721344),(1187,16845750444),(1188,106115221414045),(1190,9334921792243591536797),(1194,8412616117598292582454),(1197,1387155418031357977),(1203,73753035317191154129543332),(1212,118761685917903),(1215,1098999269653250069),(1216,93096291112343445877260341),(1218,14430027926),(1219,13209264929842041118727),(1220,89464679944432381115809817),(1225,139103590604993),(1230,13134550210373489336356),(1232,16778797239),(1233,137453383458999),(1234,68009936535594184767340680),(1237,139104731693276),(1241,138552828133500),(1244,869298094524850321),(1247,954848886466486293),(1250,869295895434641574),(1253,16912678936),(1254,2064481),(1255,963880278937100359),(1258,1071983718196297894),(1260,12101951378660031799304),(1261,99136086640974748669124625),(1267,15301681193),(1268,819742001116930071),(1270,9076874545743393079471),(1275,15033409632),(1280,1134986279256465449),(1281,954848893111279751),(1283,968380035106078879),(1285,139101174472878),(1286,9335160492370966266014),(1291,13422633001),(1292,9297978755151536250903),(1299,1026930676807311390),(1300,1026937276695650388),(1301,138553766936681),(1311,3911092592480805240836),(1315,118761685328007),(1316,1040455223410417817),(1317,16980558014),(1318,1396149973036556313),(1319,106115355779217),(1321,13208364209916567019561),(1325,8412584580857035210768),(1327,16980304062),(1329,106115690315806),(1331,130307430523052),(1332,2287643980713756401684),(1334,139102650900639),(1344,869298093987979421),(1351,468421094517678105),(1352,127008090284233),(1356,1612345848115683335),(1360,3407976),(1361,3506280),(1362,2302056),(1363,3088665),(1364,468391955110477832),(1370,468396903785332744),(1372,13134550210374026240068),(1376,139104731275447),(1381,468391955110461448),(1384,9298285048309339881502),(1385,468400752277372936),(1386,1603340298196131908),(1388,170437120548886),(1391,1139544860976062652),(1397,16980492503),(1398,73752887684684622135984260),(1402,16980123831),(1409,137455464136910),(1412,66498484090639526938181777),(1415,1067478469435760772),(1421,7674638256168252850309),(1424,1139536056761712694),(1426,1108009217820975257),(1431,1076488417872240814),(1433,7969822190145161560199),(1438,139102516682909),(1442,207261498900500),(1446,1139540463198052540),(1450,1013427028106674333),(1460,1108009217820925975),(1461,1387155418501259293),(1466,1013430876733186201),(1475,1098997070630068372),(1476,127008090284239),(1477,1013430876397641885),(1479,135254427492487),(1480,972895730904801415),(1481,1108012516355858567),(1483,1139534415213011077),(1484,25233530921),(1486,1013430876934512793),(1489,25233760297),(1490,57178765844518),(1491,1135026966690889852),(1494,14027448510),(1497,138554371571901),(1498,972895730300821639),(1499,9076834030941080502472),(1500,9003002018100078125204),(1501,468430990256562217),(1502,139102650900663),(1503,7969822190145161552008),(1508,139104060448981),(1511,1139540462862327995),(1514,981901280825409620),(1517,1139537713949147248),(1523,1396163717401862169),(1525,58336611337101117405700117),(1527,10330415389101976133654),(1531,1013428126947401881),(1532,16040902799),(1535,468391955110477844),(1538,89464347903039054343864345),(1541,99135754491495030840434713),(1549,139104731586767),(1550,16980435151),(1558,869298094524932256),(1559,99136086640974748803276807),(1561,9298028309041088020508),(1566,10330568523584068886553),(1569,1139544861244399773),(1570,9335065914578023194772),(1576,3837062394864631726100),(1579,139101173841974),(1582,9298172442926566572048),(1583,55617081744409742328144007),(1587,103910828580884),(1588,105560163295296),(1590,8264843990133075779605),(1592,76170886956408317247062180),(1605,7121271971552024567961),(1606,1031444175731146949),(1607,1139536614907035805),(1616,125359358812256),(1620,3837314609638306717721),(1624,84628017435285879810891796),(1629,8486204919017993052181),(1630,1835073),(1637,1139544861647274177),(1643,1139534415614607388)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1970121 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e60dd81b90e8d 0x10cc29285f70275 0x3fa09fc0e715d6 0x234c39581ad0d9a) (w 0x47c31e86d505d6 0x5062ce82ea81ff 0x4fe27580cd027d 0x1fa0a2c4b70365)) (q (w 0x20cc31e4149827e 0xc0410d82b70582 0x1a6c1bb88a10e52 0x9ec0aa88a30d2a) (w 0x2d3432b85e30c86 0x52e31385210292 0xed450580c9056d 0xbec05f814b0752))) (q (q (w 0x137205fc1d10356 0x2fc5cb80c981d6 0x151c248848f091a 0x14842a581db16ea) (w 0x112c0a483ed01ae 0x2fe2908627099e 0x2fe05f84e500fd 0x151c267848d0191)) (q (w 0x1dac5cb84e50286 0x189c5ba80bf00ca 0x10c61740bf8a42 0x1bb4371830104da) (w 0x1cac39087290d9a 0x63a064c5b30c7a 0x1ac0b680eb864a 0x1e4403f414b80ae)))) (q (q (q (w 0x18dc20884e2829b 0xcbc3ba8362829f 0x165407780390bae 0x1ddc3b78377079e) (w 0x30744c98a5f0ee2 0x1dcc0a487670906 0x2fc0a680f50ed2 0x1bb4395868d0d9a)) (q (w 0xe631e87211136 0x1d9c01c85b30eed 0x2ca01cc149029a 0x15ba059c35d071e) (w 0xfac12c85290532 0x1ff42a6825b1636 0x12ac05882cd0182 0x3be536807e8183))) (q (q (w 0x1e9a07ac6371835 0x3112077c0bf01de 0x35c4df81db06d2 0x19242d680ef01fe) (w 0x2fc42c8039074a 0x21543128c4281df 0x3fa0aac0bf01de 0x19240aa89bf039e)) (q (w 0x2fc42c8039074a 0x26e406082c482ab 0x2cc3c440c183a2 0x55c155811719ae) (w 0xd0c06083b10e92 0x2ce0e8815111a6 0x253416288e9034d 0x15342f18277071e))))) (q (q (q (q (w 0x335c3ba8c8f0712 0x1a7405980e1137e 0x21742d9863d0e56 0x18940aa87a703a2) (w 0x52417d80ef10aa 0x2ce01c8151017e 0x30605989930289 0x226c2ad8497065d)) (q (w 0x1c840fc869d0dda 0xf3c31e86d50e56 0x3a43d787ad144e 0x2b5455c8a3e81df) (w 0x226c1e781f90212 0x29b407741098e42 0x52424180390182 0x2112060c0b3028a))) (q (q (w 0x5140a480ef9326 0x1e4c2a641558166 0x1d440d581ad0956 0x55407f822305d6) (w 0x14ec05980e90182 0x2ce01c83a50c92 0x192407f8a6d0f49 0x3a40a28849074a)) (q (w 0x2fc0a480b3107e 0x20fc0a280ef0072 0xe60a480bf0166 0x2ce31285251995) (w 0x2fe49180d31285 0x18dc05f80b30275 0x211420186250aa6 0x1fc01c814905f6)))) (q (q (q (w 0x2fe44c8a5e8167 0x1eb2060c18d17a9 0x1c8444d87a5086a 0x2124357887c81a7) (w 0x4ec63384c081df 0x139441e80cd01ae 0x1fc0598039094e 0x124041845882ab)) (q (w 0x67c0d084e3017a 0x5fc52783970256 0x2dac3ab412b82fa 0x1dba0bdc34306d2) (w 0x175c2f0817d886a 0x1c8444d85250cb2 0x1a343b4817b0ece 0x5240aa863d0e56))) (q (q (w 0x178c0be417f8166 0x190432c81bd0bae 0x5ec0bf813b0a2a 0x1a3401c87670ed2) (w 0x18f4390889b0e56 0x5ee059814902aa 0x14240bec267017d 0x1c8437680e9098a)) (q (w 0x48a0bfc0b30c7a 0x1eb43a78a5b0256 0x21f444080ff13b6 0x195c2f1860f07d2) (w 0x4ec4918641037a 0x19642eb855b02fe 0xe9432484c50a12 0x1c8444d86ed0072)))))) (q (q (q (q (q (w 0x22741a187290dc6 0x1cac0bd80e90d1a 0x2cc0a481550c7a 0x12cc09582c48247) (w 0x1eb40e8854d0782 0xa34307887d01fe 0x19640de86570bc6 0x4ec28a89230c82)) (q (w 0xe41d2864905f6 0x5ec44e834301d2 0x52431e872b0d1a 0x14940be417f8166) (w 0x23dc32c417f82fe 0x4ac259418b8a4a 0x70c32c854d0c1e 0x62c09d85151246))) (q (q (w 0x212407f412b83a2 0x226c2ad80d3079e 0x18f42ab80e90e42 0x3fc09187a481a7) (w 0x4ac06985cb0ab2 0x5fc2ab881b031e 0x3a44ad889d0686 0x1a3401c83a50c92)) (q (w 0x2cc0a4863d0e56 0x5f406040b382f6 0x55401c80b3074e 0xeca01cc14d00fe) (w 0x51408182f9020a 0x2ce01c879103c2 0x63c2c983951451 0x335a060c83f0b72)))) (q (q (q (w 0x29b446087a7035a 0xa2c0c7806d02b2 0x34e1a88769107e 0x72c0d581e302e9) (w 0x2cc552876901a6 0xe41a8807f0182 0x29b43d340c18292 0x1da403f80c1023e)) (q (w 0x2e3c1e140c18166 0x129c5cb84e507f2 0x1484198861700fe 0x1cea060c0390182) (w 0xbac3d287b30bd6 0x3fe01c831e81a7 0x2aa4565811f0eb1 0x153c0d587d1069a))) (q (q (w 0x5240c7883312f2 0x14a401c80c10166 0x1494066813b036a 0x1ce2091ca6d01fe) (w 0x1cc4071811f0a7a 0x2112095c0d30eb2 0xd320a6c593072a 0x72c0d5814d0256)) (q (w 0x4ec0da8a6d0246 0x33407f85290a4a 0x30401c84c306a2 0x28fa07fc1490166) (w 0x16402f8463093a 0x1bbc2c68429098a 0xf3c2b087010dc6 0x1d9c3b987370ede))))) (q (q (q (q (w 0x138c2c983f301a6 0x7b434180cb04d2 0x23a41cc80910222 0x175c1d5823304be) (w 0x280c30b861f0c86 0xcc432c834701ae 0x78c0e885410706 0x72c15181ab03b6)) (q (w 0xe4261828b06a2 0x3fc0a480b30182 0x1140c381a280b3 0x293c06180950df6) (w 0x19fa022c3850162 0x119425d8041126a 0x163448184b9085e 0x1282020c3cf0d12))) (q (q (w 0x1043b7878f01c6 0x1c84376872b0d3a 0x10631e87290dc6 0x1d9c39881390f0d) (w 0x17c02082fe80bf 0x1143e888bd04fa 0x1454284818f0c92 0x120c07f853f0a82)) (q (w 0x3bc39586cd0a52 0x2cc31e87211136 0x52406080590fc6 0x53c65d404186ee) (w 0x45c110821f04da 0x11624182ff05fa 0x1cc43d2810f0f0d 0xddc02080450ece)))) (q (q (q (w 0x14a4284818f05f6 0x3bc376872b0d9a 0x2cc31e87211136 0x52406080590fc6) (w 0x145409d899314be 0x51401c831f0a4a 0xfd408440398182 0x1c841e788f312b6)) (q (w 0x261c39486e30d1a 0x1c7c490872b0d9a 0xec021858c8083 0x195453386568077) (w 0x1662cc8434808b 0x131202fc0af1059 0x208a04ac79701da 0x11542994015802a))) (q (q (w 0x103427040b18896 0x35400783c30e2e 0xab403e82170632 0x1f627482ef0206) (w 0x5bc200801f0659 0x1c39280350656 0x414148810315da 0x73403e82ef09d2)) (q (w 0x9c40c28334806b 0xa4419583c3037e 0x13a409982ef0476 0x5aa03ec1050206) (w 0x4140818137148e 0xf9c01a40b389d2 0x73417780b300fa 0x1f614580ba806b))))))) (q (q (q (q (q (q (w 0xf8a05dc9f704fd 0x2ec1a8807d0426 0x1992060c1010206 0x9c200801f0652) (w 0x3040f084ed02de 0x7e0e681030202 0x40c0f083390bf5 0xd44137402789da)) (q (w 0x8f405d80c18516 0x9c08187bf01e2 0xb3a00fc1cd003e 0x2b7c18f40278c66) (w 0x18fc05d40c386a2 0x2ea065c10303ea 0xa2c06140bb86a2 0x3562d08bba8187))) (q (q (w 0x3540c7820104c1 0x32c1bb8899075e 0x14c42188710176 0x103420984170092) (w 0x2643198811176a 0x73400f80070206 0xa1410088988093 0x2ad2029c1030752)) (q (w 0x32e0c7806b0442 0x7b40ee874d00a6 0x14e08183a9050a 0x2ad2077c41702c1) (w 0x86c11c818f00d6 0x14c077887081e3 0x14e08183a90716 0x21c40c7801310dd)))) (q (q (q (w 0x4e2d085b90b5a 0x14c04cc0991021 0xd400383a90026 0x233c0e684ef003e) (w 0x9fa009c04902c6 0x21dc1ce80538cda 0x2e8c0c783b90582 0xf3c2af889b0e42)) (q (w 0x40c14281ed0b42 0x21bc10480ca81df 0x40c14281ed01de 0xafc43b40cb8b42) (w 0x1684035822115a6 0x8c42e1826880d7 0x1ac0c78c5f0412 0x21c406582b1076a))) (q (q (w 0x20440ee874d0206 0x2752035c1370622 0xac411f8055056a 0x184c310826e8197) (w 0x164415a80b681df 0x3bc0788055082a 0x40c065828503da 0x1560ee874d0392)) (q (w 0x105c02a85b310ed 0x594009806b0c6e 0x12427788cf02c6 0x7c01a8853026e) (w 0x2ec1dd4013839a 0x40c61640358206 0x12406a818e8093 0xddc08183231086))))) (q (q (q (q (w 0x18dc09b84e28093 0xd40248871082e 0x156104818e8093 0x4c00380490131) (w 0x2262024c1cd003e 0x4c01a804904f2 0x13b4523816c8027 0x7c09b801303c2)) (q (w 0x19bc009c1cd0206 0xd613c804c803f 0x41427480b3025d 0x58c07c40498206) (w 0x226403e86bb006a 0x4ec2bf8a5f015e 0x18fc06181d30162 0xd440248633063e))) (q (q (w 0x40c00f827f0516 0x4e009853b039a 0x9ba00fc66f04fd 0x21da01ac6110c3e) (w 0x9fc1ac866d003e 0x28200fc1030182 0xae408180350716 0x29c13f401f803e)) (q (w 0x7c107807d0093 0x7e1f183590206 0x14a026c06504fd 0xe94211801706a2) (w 0x78403c4053803e 0x1e6336885c80d7 0x1f600f835104fe 0x13cc2028b330125)))) (q (q (q (w 0x24e0f08103134a 0x24c00984b700f9 0x7841c0805300d6 0x7c1a8804880a7) (w 0xe041b0401f80a6 0x4c336804c8093 0x4e25b8012809b 0x7c009804d11dd)) (q (w 0x31424880b88027 0x77413982cb04ea 0x86c5d2401f8102 0x14e12982e6809b) (w 0x1b3a035c4ed0499 0x8cc01282f1045e 0xa94153828b05ee 0xa4c169407d840e))) (q (q (w 0x297c48b82f311c6 0xbc1b540818516 0x1354027818f00fa 0x18fc2db404f8c76) (w 0x24e197805880fb 0x36a04cc0130699 0x2fac00940a18522 0x2be2758438814f)) (q (w 0xc2a04bc4ed012d 0x1c00f40b1854e 0x2761bd809c803f 0x9a059c60f0251) (w 0x189c0b840279132 0xa3c02d8034816f 0x63a01ac61f0c22 0x8040c7405b858e)))))) (q (q (q (q (q (w 0x2ee160818e8173 0x63a060c2cd031d 0xc6c0c740c58b82 0x356151818e8197) (w 0x63a043c087031d 0x81c0c740838106 0x3be117818e81b7 0x63a078c239031d)) (q (w 0x8140c740ff846e 0x416131818e8207 0x63a084c261031d 0x924122410f84d2) (w 0x48e12482148223 0x1712094c2490b8d 0x924162412b8492 0xa5402a85708267))) (q (q (w 0x15ac1498122826f 0x18cc03841238ae2 0x992038c4e5001e 0x6a209cc921097a) (w 0x222c2a98a810b9a 0x1acc35481ff0442 0xf4414a872b0d0a 0x108c33487c10c7a)) (q (w 0x45c190879900da 0xf2408f87b50232 0x46644a85b51816 0x138c31b81290d7d) (w 0x8d42968879064e 0xfcc08c885f062a 0x16d460580610792 0x45c3cc8423112a)))) (q (q (q (w 0x16d4552411990da 0x16d45514145912a 0x27640f34149912a 0x6a0a6c0d702a6) (w 0x6ac554414f81aa 0xfdc031822a82a7 0x6417340438086 0x21e2031c0e502ae)) (q (w 0x22543398bad16aa 0x8ac1fe845f174e 0x714031886d1122 0x2522072c9b30fa6) (w 0xdf43da80e50266 0x1a140a888910d72 0x18f4395868d00c6 0x31c2072c37705f6))) (q (q (w 0x213c22f83db018a 0x8ac021888307fa 0x224413e81ef03ee 0x10e0f689b310da) (w 0x24ac16480e5105d 0x18c02186851122 0x12fc25e872b0d1a 0x18f438f86f109ae)) (q (w 0xc1a062c86d154a 0x213c1b680e58a46 0x8b40f983f71106 0x135c4d980c50452) (w 0x18c25f80050d56 0x1cac346871f0de2 0x35c4368aa50c7a 0x220a062c0e10f32))))) (q (q (q (q (w 0x2254072836d011a 0x22441fb83fd109e 0x24e2046c9b310da 0x16ec1ed81d701ba) (w 0x18ac033884f0eaa 0x220c12a8c050aa6 0x1c7435a82870502 0x234445822b045a)) (q (w 0xd0c1a28799105e 0xb9c17180d701c2 0x1acc36689b31122 0x12f426b87211136) (w 0x1435586850d02 0x1c7c3788063097e 0x2a9431e872b0d1a 0x92c47e406790da))) (q (q (w 0x1ae40ab88d30e3a 0x22440338043018a 0x1a1425e84d70d9a 0x18c25f80050d56) (w 0x1cac346871f0de2 0x164368aa50c7a 0x342021c0e30321 0x18e30f8611020e)) (q (w 0x2712033c0d50771 0x213a046c0ff0196 0x22ac42080650cf2 0x13c428f83e10c56) (w 0x1ecc61e82a8818b 0x1b0434d80511716 0x3444bf82e681a3 0x4dc0f6867118d2)))) (q (q (q (w 0x154c44a85710542 0x21ac444877700ca 0x3142d085b30b72 0x13cc28f83e11156) (w 0x316315859309e2 0x37629d88b70a99 0x35c3cc83211611 0x55c3aa81ab035a)) (q (w 0x39608f84511552 0x17ea043c08705d9 0x3fe5df816d026a 0xf607f803d0bf5) (w 0xbd207fc5130275 0x26c00f41018202 0x32f44c98822803f 0x27dc43c80851942))) (q (q (w 0x2044499876c8137 0x297c4d088cf06ee 0x1eac31f8065113e 0x24aa083c08514da) (w 0xddc4088135822e 0x18fc52f89a109c6 0x41a09bc0850c66 0x21404d84230816)) (q (w 0x208c43b866d10f2 0x57445f4107997a 0x35c07680a70f1a 0x21bc1e7841d014f) (w 0x214c27480b682ab 0x264c14e80f502aa 0x2dc055876c816f 0x1c8436686ed1136)))))))) (q (q (q (q (q (q (q (w 0x1eac319863d0e56 0x2bd4408808514da 0x1e346368c508157 0x47c1eb815d10a6) (w 0x2ac00980990662 0x41c4218af51022 0x1eac31f809b01ea 0x21465e882314da)) (q (w 0x2ae43b866d10f2 0x2bd41bb89331021 0x1eac31980991496 0x4da04cc08514da) (w 0x21431989310926 0x208c43b866d10f2 0x62205bc09b197a 0x226413385e700b6))) (q (q (w 0x1b5407581ed03ea 0x214c43780a70306 0x18fc03e86270c4a 0x208c43880990c66) (w 0x2dc348809b197a 0x21e404280ab0326 0x2ee203ec8770cda 0x3b4429862707ae)) (q (w 0xda4172878d01ae 0x1cac346807d0686 0x21e404280990c7a 0x32f441188770cda) (w 0x204203ec0b70136 0x32f4411807d1582 0x19b443c80850c66 0x2ef4042407d90ee)))) (q (q (q (w 0x3a4029889c814f 0xdfc3c68b3d10a6 0x47c5268bef06fa 0x1a7434680a71022) (w 0x1db431e872b0d9a 0x29b43d5809900fa 0x19b44118879010a 0x26c4398877197a)) (q (w 0xac407780b080a7 0x2e444c407d84f2 0x2661fb805c810b 0x26e13c80b904bd) (w 0x35403380850509 0x29e0f9899c810b 0xee202fc63f00bd 0x32c046875305ae))) (q (q (w 0x23c40b8069071a 0x21141e7887505d6 0x108c14e805f1102 0x29b43d981b7002e) (w 0x19dc41689cd00fe 0x1a607480530ce6 0x1a420182eb18ad 0x6dc00b842301d2)) (q (w 0x273403f8a6d0f66 0x14c3398677105a 0x2114175881680d3 0x64c063805f009e) (w 0xc7c10e813b02ba 0x13f40db80690186 0x1ecc00b84230eee 0x20b44e6807f14da))))) (q (q (q (q (w 0x130c02986730cee 0x2cbc0b2810e809f 0x16c4c284df0782 0xbfc053811701d6) (w 0x1c8410d86cd1136 0x205c31e8ba50e56 0x2bd401385f906ee 0x64c015829d14be)) (q (w 0x211444080130c66 0x142404a402b8846 0x9cc133805b1916 0x29c05f80eb0026) (w 0x18f439086ed1136 0xac09d83cf0026 0x264c2118881108a 0x13c4e6807f002e))) (q (q (w 0x14c3398677105a 0x3ac0b083c08057 0x6941b3805b0926 0x22644988881102e) (w 0x2bd4444840306ee 0xac07a8a4b1326 0x5c211804f0026 0x19dc416807f0c66)) (q (w 0xae0298673139a 0x195c23b8357019d 0x18fc18f883b115a 0x24cc3bb404f8c4e) (w 0x292c10e837709d2 0x1ecc319804f02ce 0x5a2027c81714da 0x13a02fc62701ea)))) (q (q (q (w 0x211402f83c715ea 0x1fc015885d1326 0x5c41689cd0846 0xae02986770ce6) (w 0xde4136835f007d 0xd24113805505e2 0x18944d58509074a 0x2ffc08e8114807f)) (q (w 0x2fdc0d7892d018e 0x248401f88170baa 0x1c8438f868d0dda 0x2134201863d0e56) (w 0xacc2f7888d074a 0x120c1ad879714be 0x2224575813b0926 0x26ac28a852517b6))) (q (q (w 0x1940e686330c4a 0x4ec21886750056 0x18944d585250a2a 0xac03281cd0c66) (w 0xa2c17888e2807f 0x175c07b879711f6 0x18f4390889b00b2 0x19d452f8aeb0566)) (q (w 0x13e0158065039a 0x1b6417f8b691259 0x18f439587210d9a 0xedc1e78377074a) (w 0x18fc52f8aeb0566 0x13c44480f50e5e 0x1940e686750c66 0x1b6455040538056)))))) (q (q (q (q (q (w 0x14c40b80f3125a 0x222407a872f076e 0x213442283cf009e 0x2bac159863f074a) (w 0xac03281cd14be 0x17e33a803f1102 0xe8c0d883330089 0x2042b4892c808b)) (q (w 0x164c022842117ee 0x1e5c5ed8117033a 0x145426e83f10f62 0x6ac2a185250a52) (w 0x12c07384eb0022 0x21741d2803f00be 0x297c57582b30c7e 0xac03281cd0cea))) (q (q (w 0x1c7c4908a52807f 0x24b4063891a80bf 0x205c2ea8bf7035e 0xe94015863d00be) (w 0x1a62d186750f2e 0x124c03486011099 0x14545ed813b1112 0x18941ad89ab0a4a)) (q (w 0x19d457585ef0c66 0x1a60158065039a 0xedc2d880f306f5 0x222440b80f50e5e) (w 0xacc31f804f00a6 0x1940e68a5f15d6 0x279c33a88810056 0x2f6c095404f80d2)))) (q (q (q (w 0x150c292851507e2 0x12c07384eb0022 0xfc034804f109a 0x1940e6802b10ba) (w 0x145409d40118cea 0xe4590403f8a4a 0xe43b0404b904a 0x13e015892d071a)) (q (w 0x3a44df8b8b103d 0x138c08b804f17fe 0x15341db84ed0356 0x18cc31f80110a8e) (w 0x73452f8aeb0566 0x322029c02b00ca 0x57c3a2810101da 0x1be40ef8045022e))) (q (q (w 0x2cc26e880d100e 0x207c40e8785110e 0x249c5c88829105a 0x10fc03584ed17ee) (w 0x120c52f82b30c7e 0x4402985290a12 0x2bac3e1848f0926 0xac2018065039a)) (q (w 0x9b454c88a8808b 0x1a7437689210042 0x1cac390871f0696 0x86071863d11a6) (w 0x6b417585e30af1 0xde417887a311c6 0x209c3c280e30042 0x264c3128829103a))))) (q (q (q (q (w 0x2bac15986330aae 0x13c3e184830806 0x8603281cd14be 0x156401c8af50115) (w 0x1bb444d84c5128a 0x18f44df8721168a 0x202a034c0110056 0x25141e7803915ea)) (q (w 0x175c31e87210d12 0x1a414582f111c6 0x142415980210096 0x124c00880530a52) (w 0x100c57587c3091e 0x73452f8045009e 0x1592010c02b00ca 0x2f3a022c81f0072))) (q (q (w 0x151c0058a0d08e2 0x3e459280f3019a 0xfc52f84ed0f22 0x14a005c63301ea) (w 0x211429d8003002a 0x3d401f89ab0c4a 0x84005804f0c66 0x73452f8011008a)) (q (w 0x23a029c02b00ca 0x78c405895505ba 0x14c01c8af51416 0x12c422854d0356) (w 0x3a431989ab0c4a 0xfc1db800b009e 0x44022802101ea 0x73452f8aeb0566)))) (q (q (q (w 0x14e31f802b00ca 0x54403813509c5 0x5ca001c53b0006 0x22fa003c0070106) (w 0x2f200ac1790226 0x3404783df00ae 0x543c18181035a 0xe5c14681e3000e)) (q (w 0x196425988751246 0x99c405872d12aa 0x29b41c38a0b14c6 0xc01c80bf15ea) (w 0x2c02780e900a6 0xedc31288450096 0x8407a803f1356 0x18cc31f8011008a))) (q (q (w 0x297c57582b306ee 0x4fc0158065039a 0xe0158065039a 0xfbc06d80a50901) (w 0x139410e87c2800f 0xac03281cd0006 0x32345878bc88017 0x3c066800b1712)) (q (w 0xc27284a7172e 0xe0158065039a 0x2452005c633176d 0x121409c400d8356) (w 0x166c37185dd085a 0x1c7c394889b1242 0x462d083f70e42 0xcf200ac4e51711))))))) (q (q (q (q (q (q (w 0xbac45b40218006 0x234c1a183bd0356 0x217c3bc881905be 0xe94001802b0a76) (w 0x56c1de40398042 0x1cac1a1834f0d3a 0x1ddc1bd863d11a6 0xe4336885d102e)) (q (w 0x280c04840398042 0x4240df81e3004a 0x15403383bf04d6 0x2ec157803901aa) (w 0x84015865d0bfe 0x9630f86110806 0xa6c1d484750a99 0x40c2b983eb08da))) (q (q (w 0xac44c805b0bca 0xa5c00b403f8042 0x11601083a50006 0x12e0c980970275) (w 0x7344d984b700f1 0x94333404f8006 0x840258045007e 0x187430881930276)) (q (w 0xac02786331606 0x15140f18006804b 0x6fc1df81050a82 0x17a401c806701aa) (w 0x17fc13980bb055e 0x4ec20180450cba 0x2c010804b0326 0xc02786331606)))) (q (q (q (w 0x1e01285c30056 0x220c01cc0410c79 0x222c42f87791032 0x1ddc01c8880807f) (w 0x19b442e8889102e 0x26a01cc003007e 0x199c44c803901aa 0x100c0228025000e)) (q (w 0x187c30880210096 0xac02786331606 0x27141d08666800f 0x84003838d0196) (w 0x13c3198b030c3e 0x47c48087b4800f 0x1de440c82bd022e 0xac01080031116))) (q (q (w 0x17408b8466804b 0x222440b833b057a 0x965fc80250cda 0x1de440c83030f69) (w 0xc0c3d9403f9116 0x19b444488170eee 0x199c1bb8393007e 0xc0278021004a)) (q (w 0x1de416f8046804b 0x11a01fc88b10be 0x21744448777018e 0x2e2c0d5803f0cda) (w 0x224105847b0a9a 0x17f401781170542 0x187c2ff89ed0236 0x4a4012838d0cce))))) (q (q (q (q (w 0x2c0c308861d000e 0x12c0c9813b0c66 0xac0108003009e 0x2a43bc403f8806) (w 0x21d4440404190be 0x19b442e8777008f 0x27b408d803f0082 0x941c686670bfe)) (q (w 0x12c581861f000e 0x18cc01580450042 0x1e001804f0806 0x3740f1811f0de9) (w 0x1424028854d1716 0x841d282df04da 0x1c8437688910056 0x9600187790c7a))) (q (q (w 0x97c30f824315a1 0x35402a82b1052a 0x1b344908227004a 0x206431e872b0e3e) (w 0xc445885f0ef2 0x9b2012c6330042 0xfe07482e50c9a 0x14242888b8b0f2d)) (q (w 0xac414280d704da 0x89c01f80d500aa 0x1c7c34686ed1242 0x1ddc31e872b0e42) (w 0x223442e8889102e 0x17bc24780250cda 0x944027806b0906 0x1ed2012c0210056)))) (q (q (q (w 0xfe3bc88191266 0x205c3bb89330f65 0xddc1c9803f0cda 0xc03580250cce) (w 0x96010804f0056 0x740498019085d 0x157c3ad803b0c0e 0x226c49086e300b2)) (q (w 0x1c8438f87290dda 0x220c334863d0072 0x2254448888b10be 0xac03580250906) (w 0x100c0038021009e 0x16200cc003008a 0xac444d83090c96 0x18f401c872101aa))) (q (q (w 0x21744448881079e 0x11401280190cda 0x1c03582510806 0x66010804f0056) (w 0x7642f8a8f0ef1 0x21743bb809d17fd 0xac40d5801d0cda 0x16c1dc83bf0686)) (q (w 0x17f43088947022e 0x641c689a10196 0x1c03582510806 0x84027802b0006) (w 0x2b4c302805e8033 0x2064036833b0442 0x1ac44a888b0ef2 0xac010804f0006)))))) (q (q (q (q (q (w 0x1b344908354803b 0xcec110872b0e3e 0x743368889102e 0x22a200ec04f0c66) (w 0x1de4012c33b154e 0x1dda01cc88b10be 0x19b442e8889004a 0x4444e2811b0072)) (q (w 0x17f430f8117028e 0x6400e838d1342 0x100c003806b04a2 0xc02780450042) (w 0x7c01340078056 0x292407c813b0966 0x1ac276879b012e 0x7440f180d28033))) (q (q (w 0x76010802b0356 0x191c2fc805b04f5 0x7e3328667077a 0xddc1c98a4d0f69) (w 0xd0c00e801f004b 0x1b3431982df113a 0x194431e872b0d1a 0x1c00c885f0ef2)) (q (w 0xac0108003009e 0xe60f18130804f 0xdcc3da82230eaa 0x1de440c802701aa) (w 0x1c00c80450ca2 0xac0108003009e 0xe4c52687b2804f 0x1b3400f803b86ee)))) (q (q (q (w 0x74469872b0686 0x217407486330c7a 0x13c00380190eee 0x19b440b802b0042) (w 0x40c4b3403f804e 0x191c09d85f904f6 0x199401986670c22 0x109c26240538aa6)) (q (w 0x1a6c44e84570c9a 0x1b1c365890f0dda 0xe4c3d9811f149a 0x164c422805306ee) (w 0x18cc02280e9007e 0x1c00c877710ba 0x205c0158021009e 0xee202ac0270cda))) (q (q (w 0x17e413d82b100b6 0x35433286670c8e 0x35c0d58a6880af 0x9e43d980850782) (w 0xddc44c839300b6 0x19b401080d500ae 0x21142a987d880b3 0x16401f80550b26)) (q (w 0x9c33688170eee 0x13c00380190c66 0x232013c02b0042 0x9c01fc9a10c3e) (w 0x272a013c0070042 0x47c45440558006 0x281c34e87b500b3 0xb7c31e801d0e56))))) (q (q (q (q (w 0x285c022885f1032 0x64013813300aa 0x84001804f000e 0x1643d9405f8056) (w 0x743958a070d3a 0x217440b80e90c7a 0x114099805f0cda 0x6402a8027142e)) (q (w 0xac010804f000e 0xb60f1802c80b3 0x22dc08c839f0505 0x88c252821f03da) (w 0x1d544c489370086 0x9ec158802d1402 0x184430f86470bf2 0xe9429d86650cce))) (q (q (w 0x2254036802b0042 0x1acc37180250006 0x1cac39486cd0d3a 0x8442f88190c7a) (w 0xc027863309aa 0x18c5c985fa804b 0x88c3cb87b3027a 0x9ec01687530086)) (q (w 0x199433386470bf2 0xec319802b0042 0x205c31e872b0d9a 0x164012866d10ba) (w 0x6402a806d142e 0xac010804f000e 0x42a012c027008a 0xb62f2821107ca)))) (q (q (q (w 0x104336804710b9 0x8ca01dc0550006 0xb401d811b0562 0x4ec01785f9024a) (w 0x199c308861d0c3e 0x26842c485fd01fa 0x9c00c8025071a 0x84015804f000e)) (q (w 0x1ac0254007808a 0x2eb408b8ad8804b 0x1bc216813b0296 0x152c41a84990a26) (w 0x78427981510a9e 0x1b3449086e307ee 0x18f4395871f0e52 0x7344458819004f))) (q (q (w 0xac0108003004a 0x22240138816805b 0x940e6802d0cda 0x1c02280210056) (w 0x40c08440278806 0x2444c83ff0122 0x91c33383ad075e 0x1d0c12881b500e2)) (q (w 0x50c00588150926 0x139419f86ad0166 0x1c010802b0c66 0x2b440c4009804e) (w 0x2b440b402d9116 0x18f4016866d1112 0x9c02a8009039a 0x2620180450006))))))))) (q (q (q (q (q (q (w 0xd0412880350cc1 0x1ab400588150926 0x205a013c63309ca 0x53c33688890736) (w 0x35402a8027039a 0x8401580090026 0x2620180070006 0x45c3a1800d00a9)) (q (w 0x139419f86ad004a 0x1c02280210c66 0x3601580090806 0x9644580991031) (w 0x222440b89cf00b9 0x7345cc80250cda 0x100c0228003001a 0x124c00540098012))) (q (q (w 0x2e27286ad0cce 0x78404380770079 0x36065838d09e6 0x22dc3aa80c1077d) (w 0x14ec3cc8ca90482 0x841d280030056 0x9433680fa804b 0x18f4395869d0d1a)) (q (w 0x8406580a3071a 0x20e2012c6350056 0xc34039831703a2 0x94148807d0092) (w 0x18d4015800d00aa 0x360e68021071a 0x106401e807b0275 0x13cc18e81e100ee)))) (q (q (q (w 0x15ea012c589071a 0x222c1fb80610c06 0x1c7c4908003112a 0xc2013c7290dc6) (w 0x24e42b881230a3e 0x220441b862b0c3a 0x273c25180110792 0x1b8c013866d1112)) (q (w 0xbec5cc871f0e52 0x9402a8129039a 0x841c6800b001a 0x2401580030c6a) (w 0x4602280070806 0x12408d836502a5 0x9402a806d0022 0xe3400581cd001a))) (q (q (w 0xac20180090c6a 0x1c0228021074a 0x153c0118c5c8013 0x3842b4801d0372) (w 0x50c32888190f32 0x1c19f811709ca 0xc004801900aa 0xdd2005c02b0042)) (q (w 0x8c3158553191a 0x6ac2c988450a9e 0xd3c07086bd11a6 0x54005866d0f2e) (w 0xcfc08b84e50286 0x2400c8055000e 0x2e01580210006 0xd0444c8279025d))))) (q (q (q (q (w 0x205400580d500ae 0x8401584e50d5a 0x360048631000e 0xb942a880d70a71) (w 0xeec09d83430a3e 0x78427980fd0066 0xe4c50c82fe8023 0xc40c802106ee)) (q (w 0x4607580108033 0x184423683431301 0x18c4332854d003e 0x37c002401d8a3e) (w 0x2f9c14f871f0de2 0x1cac36681270602 0x9743cc40058c7a 0x15400e81ab03b6))) (q (q (w 0x3f4019813b0022 0x1b3434e868d0032 0x194440c863d0e56 0x1c00180210056) (w 0x4600681cd0012 0x7e28f8b750041 0xac07e80330276 0x1e5c0ed801c8047)) (q (w 0x84395868d0ff6 0x3f4019813b0cda 0x344173401d8056 0xb6c15081ed01ae) (w 0x18ac2a98c8d0ae2 0x18f42c98845018a 0x147c0118055003a 0xac07e80330276)))) (q (q (q (w 0x73400480070042 0x76008866d001a 0x8e07581e10781 0x148c0ed84090285) (w 0x8c02a8c3d0552 0x15b41f080751766 0x18ac2a981030ae2 0x1b2c2c988450d36)) (q (w 0x27a43d982ff0e0e 0xddc44c839300b6 0x443368817003a 0x1c00180210056) (w 0x4600681cd0012 0x84004863100ad 0x164c0788104803b 0x284111810d0bf6))) (q (q (w 0x2e413c87b3010a 0x7444c839300b6 0x19b440b80390ea6 0x4c06a801b00aa) (w 0x84015800d0022 0x2400380450006 0x4600f802a801b 0x2aa407081991865)) (q (w 0x32c4002812717ce 0x4402a813300da 0x6407e80330276 0x1b3400180211032) (w 0x7345cc872b0d3a 0x1e5c4a487b2800b 0x2f9c00087fb06fa 0x223401080550266)))))) (q (q (q (q (q (w 0x132000c66d102e 0x4ec07e812d06ee 0x445ce854f0a26 0x205c00084f303c2) (w 0x1b3434680050cda 0x7345cc872b0e3e 0x1c02280210016 0x285c01580090c62)) (q (w 0x2e1c07f4001801a 0x5440a8341099e 0xa4431884e50d5a 0x2e24c814c800b) (w 0x3943da88d100a2 0x1b8c50b86310a3e 0x5140ac8cb10292 0x140e6812700da))) (q (q (w 0xc40c80070012 0x154022802b001a 0x4601080010026 0x5607e80330275) (w 0x1e6404f852301b1 0x1ed422885ab0eaa 0x5444c83930722 0x49c0ac81ab0022)) (q (w 0x1540368819028a 0x3402280210026 0x240008005039a 0x460158003000e) (w 0x6ac2a6800b0cc9 0x18c400a851f0017 0x1a743718cb115b2 0x1cac3948aa90d9a)))) (q (q (q (w 0x19b440b863d024e 0x1b400281cd0022 0x285c000801300aa 0x114010802b001a) (w 0xba000c009000e 0x139419f89a3087a 0x2aa40058156800b 0x12bc05a400b8056)) (q (w 0x1ed4006c0511202 0x2c08b81210626 0xe3400189a10c3e 0x1b4015851f0042) (w 0x1ca4371872b0d3a 0x343d940119732 0x187c08b81210626 0x1541c689a10016))) (q (q (w 0x147c00281cd004a 0x44336802b0042 0x1cac394869d0dc6 0xfc50b806d1732) (w 0x9402a80fd0c62 0x147c00281cd008a 0x4004838d002a 0x60158021000e)) (q (w 0x153c2a5851302ed 0x2bc027800589e2 0x10da003c0010056 0x268c333840b0c3e) (w 0x18cc1c686090196 0x28ac1bb80528013 0x47c452888b0b26 0x2440c814105d6))))) (q (q (q (q (w 0xa44df885f0f6a 0x13c02a866d0c66 0x108c1d28003002e 0x7440ed81ab0002) (w 0xac010800703c2 0x101c28f813a8017 0x28ac2a987b70cf6 0x1e6465485930be6)) (q (w 0x5c02a866d0f6a 0x76c21183a50006 0x8400381e103a2 0xac000800f039a) (w 0x1d52005c00b001b 0x19b42da89bf038e 0xe94001801700aa 0x76c0d580010846))) (q (q (w 0x8400381e303c2 0x1e006802b0016 0x20640a08a911115 0x1e6401480e30012) (w 0x217c45b81ab03b6 0x19b431984eb015e 0x14ec00b804f00aa 0x421183a50056)) (q (w 0xc01080070026 0x1d5407181c68013 0x6ac0ed81e30f32 0x19b42da80af10be) (w 0xe9400b804f00aa 0x1c00980010846 0xac00480030042 0x53c33680168013)))) (q (q (w 0xc0158009001e 0xe940008423000e 0x48401b400b8042 0x19b42da88b70eaa) (w 0xc29d801700aa 0x1c0098423074a 0x4004800f039a 0x840f181ab0016)) (w 0x401580050056 0x12 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  intro h28 h41 h44 h58 h59 h60 h64 h81 h111 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have good : Claims4 f s1970121 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4045,(R u1 Z6 1),(R u1 Z6 1)⟩,Z920,(R Z1787 u33 33),(R u64 Z2861 64)⟩,⟨⟨Z178,(R Z4144 u120 120),Z178,Z178⟩,(R u21 Z1078 21),Z1957,Z3321⟩,⟨Z499,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u101 Z2310 101),Z3782⟩,⟨(R Z665 u69 69),(R Z1577 u63 63),(R Z2619 u59 59),Z3944⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4069,(R u1 Z45 1),(R u1 Z45 1)⟩,Z945,Z1817,(R u121 Z2943 121)⟩,⟨Z288,(R u21 Z1142 21),Z2026,Z3458⟩,⟨Z519,Z1432,Z2367,Z3859⟩,⟨Z764,(R u127 Z1599 127),(R u60 Z2655 60),Z3965⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4104,(R u1 Z103 1),(R u1 Z103 1)⟩,Z982,Z1868,(R u121 Z3137 121)⟩,⟨Z403,Z1213,(R u57 (R u41 Z2083 41) 57),Z3569⟩,⟨Z555,Z1496,Z2474,Z3901⟩,⟨Z801,(R Z1658 u128 128),Z2689,Z3993⟩⟩,⟨⟨⟨Z155,Z4124,Z155,Z155⟩,Z1036,(R u37 Z1906 37),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩,⟨Z471,Z1305,(R Z2220 u105 105),Z3656⟩,⟨Z598,Z1538,(R Z2567 u58 58),Z3924⟩,⟨Z822,Z1755,Z2796,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4052,(R u65 Z21 65),(R u65 Z21 65)⟩,Z924,Z1798,(R u64 Z2874 64)⟩,⟨⟨Z182,(R Z4150 u120 120),Z182,Z182⟩,(R u85 Z1103 85),(R u37 Z1970 37),Z3328⟩,⟨Z503,Z1388,Z2329,Z3789⟩,⟨Z695,Z1584,Z2641,Z3950⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4073,(R u65 Z65 65),(R u65 Z65 65)⟩,Z957,(R Z1839 u44 44),(R u121 Z2979 121)⟩,⟨(R Z298 u69 69),(R u85 Z1159 85),Z2042,Z3495⟩,⟨Z528,(R Z1444 u124 124),Z2371,Z3863⟩,⟨(R Z775 u111 111),Z1635,Z2659,Z3971⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4108,(R u65 Z118 65),(R u65 Z118 65)⟩,Z989,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3158⟩,⟨(R u41 (R u1 Z415 1) 41),Z1220,Z2161,Z3577⟩,⟨Z559,Z1512,(R Z2483 u111 111),Z3907⟩,⟨Z809,Z1712,(R (R Z2699 u120 120) u124 124),Z4001⟩⟩,⟨⟨⟨Z159,Z4128,Z159,Z159⟩,Z1040,(R u37 Z1911 37),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨Z475,Z1319,Z2253,Z3665⟩,⟨Z614,Z1542,Z2586,Z3929⟩,⟨(R u21 (R u1 Z836 1) 21),Z1759,(R Z2801 u120 120),(R Z4030 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4056,(R u65 Z32 65),(R u65 Z32 65)⟩,Z928,Z1808,(R u121 Z2931 121)⟩,⟨⟨Z189,Z4158,Z189,Z189⟩,(R u85 Z1108 85),(R u101 Z1988 101),Z3351⟩,⟨Z507,Z1392,Z2348,Z3818⟩,⟨Z705,(R u127 Z1588 127),Z2646,Z3954⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4082,(R u65 Z69 65),(R u65 Z69 65)⟩,Z968,Z1845,(R u127 (R u121 Z3036 121) 127)⟩,⟨Z335,(R u85 Z1169 85),Z2055,Z3512⟩,⟨Z542,(R u21 Z1461 21),Z2375,Z3875⟩,⟨Z781,Z1643,Z2663,Z3976⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4114,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1013 u28 28),(R u101 Z1892 101),Z3193⟩,⟨(R u65 Z443 65),(R u121 Z1265 121),(R Z2167 u105 105),Z3608⟩,⟨Z565,Z1524,(R Z2487 u128 128),Z3912⟩,⟨Z813,Z1727,(R u101 (R u85 Z2742 85) 101),Z4013⟩⟩,⟨⟨⟨Z163,Z4134,Z163,Z163⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1934 101),(R u64 (R u60 Z3277 60) 64)⟩,⟨Z488,Z1336,Z2260,Z3716⟩,⟨(R Z644 u5 5),Z1546,Z2591,Z3933⟩,⟨Z897,Z1763,Z2812,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4063,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z934 u81 81),Z1812,(R u121 Z2936 121)⟩,⟨Z284,(R u85 Z1112 85),Z2011,Z3436⟩,⟨Z515,Z1423,Z2361,Z3829⟩,⟨Z734,(R u127 Z1595 127),Z2650,Z3959⟩⟩,⟨⟨⟨Z88,Z4094,Z88,Z88⟩,Z972,Z1854,(R u121 Z3040 121)⟩,⟨(R Z352 u69 69),Z1182,(R u57 (R u41 Z2070 41) 57),Z3524⟩,⟨Z548,(R u85 Z1487 85),Z2389,Z3896⟩,⟨Z788,(R Z1654 u128 128),(R u60 Z2667 60),Z3983⟩⟩,⟨⟨⟨Z148,Z4118,Z148,Z148⟩,Z1029,(R u101 Z1898 101),(R Z3208 u128 128)⟩,⟨Z460,(R u121 Z1277 121),Z2205,Z3635⟩,⟨(R (R Z590 u28 28) u44 44),Z1532,Z2560,Z3919⟩,⟨Z818,Z1749,Z2764,Z4021⟩⟩,⟨⟨⟨Z174,Z4139,Z174,Z174⟩,(R u85 Z1068 85),(R u101 Z1938 101),(R u64 Z3284 64)⟩,⟨Z495,Z1340,(R Z2273 u124 124),Z3763⟩,⟨Z651,Z1554,Z2604,Z3938⟩,⟨Z903,Z1774,(R u127 Z2850 127),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4046 u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,Z921,(R Z1788 u33 33),(R u64 Z2867 64)⟩,⟨⟨Z179,Z4146,Z179,Z179⟩,(R u21 Z1081 21),Z1958,Z3322⟩,⟨Z500,(R (R Z1366 u28 28) u59 59),(R u101 Z2311 101),Z3783⟩,⟨(R Z666 u69 69),Z1580,Z2626,Z3945⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4070,(R u65 Z62 65),(R u65 Z62 65)⟩,Z946,Z1818,(R u121 (R Z2945 u105 105) 121)⟩,⟨Z292,(R u85 Z1156 85),Z2029,Z3471⟩,⟨Z520,Z1434,Z2368,Z3860⟩,⟨(R Z772 u111 111),Z1600,(R u60 Z2656 60),Z3966⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4105,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z983 u81 81),Z1869,(R u121 Z3138 121)⟩,⟨Z404,Z1214,Z2117,Z3570⟩,⟨Z556,Z1500,Z2476,Z3902⟩,⟨Z805,(R u101 (R u65 Z1692 65) 101),(R (R Z2694 u120 120) u124 124),Z3995⟩⟩,⟨⟨⟨Z156,Z4125,Z156,Z156⟩,Z1037,(R u37 Z1907 37),(R (R u127 Z3259 127) u128 128)⟩,⟨Z472,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R Z2222 u105 105) u111 111),Z3658⟩,⟨Z604,Z1539,Z2577,Z3925⟩,⟨Z823,Z1756,Z2797,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4053,(R u65 Z23 65),(R u65 Z23 65)⟩,Z925,Z1799,(R u64 Z2879 64)⟩,⟨⟨Z183,Z4152,Z183,Z183⟩,(R u85 Z1104 85),(R u37 Z1972 37),Z3331⟩,⟨Z504,Z1389,Z2335,Z3792⟩,⟨Z698,Z1585,Z2642,Z3951⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4074,(R u65 Z66 65),(R u65 Z66 65)⟩,Z959,(R Z1842 u44 44),(R u121 Z2980 121)⟩,⟨Z331,(R u85 Z1166 85),Z2046,Z3500⟩,⟨Z531,(R Z1446 u124 124),Z2372,Z3864⟩,⟨Z777,Z1637,Z2660,Z3972⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4109,(R u65 Z126 65),(R u65 Z126 65)⟩,Z992,(R u101 Z1889 101),(R u64 Z3172 64)⟩,⟨(R u65 Z434 65),Z1222,(R Z2164 u105 105),Z3578⟩,⟨Z560,Z1517,(R (R Z2484 u111 111) u128 128),Z3908⟩,⟨Z810,Z1723,(R u37 (R u21 Z2710 21) 37),Z4003⟩⟩,⟨⟨⟨Z160,(R Z4129 u120 120),Z160,Z160⟩,Z1041,(R u37 Z1913 37),(R u127 (R Z3263 u111 111) 127)⟩,⟨Z476,Z1325,Z2254,Z3670⟩,⟨Z615,Z1543,Z2588,Z3930⟩,⟨(R u21 (R u1 Z842 1) 21),Z1760,(R Z2802 u120 120),Z4032⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4057,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z929,Z1809,(R u121 Z2932 121)⟩,⟨⟨Z190,Z4159,Z190,Z190⟩,(R u85 Z1109 85),(R u101 Z1996 101),Z3352⟩,⟨Z509,Z1393,Z2356,Z3820⟩,⟨Z718,(R u127 Z1589 127),Z2647,Z3955⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4084,(R u65 Z70 65),(R u65 Z70 65)⟩,Z969,Z1846,(R u127 (R u121 Z3037 121) 127)⟩,⟨Z346,(R u85 Z1170 85),(R Z2060 u120 120),Z3515⟩,⟨Z545,(R u85 Z1475 85),Z2377,Z3876⟩,⟨Z782,Z1644,(R u60 Z2664 60),(R Z3977 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4115,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1014 u28 28),(R u101 Z1894 101),(R Z3205 u128 128)⟩,⟨(R u65 Z449 65),(R u121 Z1268 121),(R Z2168 u105 105),Z3610⟩,⟨Z576,Z1527,(R u121 Z2516 121),(R Z3914 u120 120)⟩,⟨Z815,Z1728,(R u101 (R u85 Z2745 85) 101),Z4017⟩⟩,⟨⟨⟨Z164,Z4135,Z164,Z164⟩,(R u85 Z1060 85),(R u101 Z1935 101),(R u64 (R u60 Z3281 60) 64)⟩,⟨Z489,Z1337,Z2262,Z3756⟩,⟨Z645,Z1547,Z2592,Z3934⟩,⟨Z898,Z1765,Z2813,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4066,(R u1 Z39 1),(R u1 Z39 1)⟩,Z936,Z1813,(R u121 Z2938 121)⟩,⟨Z285,Z1128,Z2017,Z3437⟩,⟨Z516,Z1425,Z2362,Z3830⟩,⟨Z751,Z1596,Z2651,Z3961⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4096 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,Z979,Z1865,(R u121 Z3041 121)⟩,⟨Z353,Z1199,(R u57 (R u41 Z2074 41) 57),Z3563⟩,⟨Z550,(R u85 Z1488 85),Z2435,Z3897⟩,⟨Z789,(R Z1655 u128 128),Z2676,Z3985⟩⟩,⟨⟨⟨Z149,Z4119,Z149,Z149⟩,Z1033,(R u101 Z1901 101),(R Z3210 u128 128)⟩,⟨Z462,(R u121 Z1280 121),(R (R Z2217 u105 105) u111 111),Z3641⟩,⟨(R (R Z591 u28 28) u44 44),Z1533,(R (R Z2562 u49 49) u58 58),Z3920⟩,⟨Z819,Z1752,Z2765,Z4022⟩⟩,⟨⟨⟨Z175,Z4141,Z175,Z175⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1939 101),Z3317⟩,⟨Z496,Z1341,(R Z2274 u124 124),Z3775⟩,⟨Z654,Z1558,(R (R Z2615 u49 49) u59 59),Z3940⟩,⟨Z904,Z1775,Z2851,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4048,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z922,Z1796,(R u64 Z2868 64)⟩,⟨⟨Z180,Z4148,Z180,Z180⟩,(R u21 Z1083 21),(R u37 Z1959 37),Z3325⟩,⟨Z501,Z1373,(R u101 Z2322 101),Z3784⟩,⟨(R Z668 u69 69),Z1582,Z2630,Z3946⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4071,(R u65 Z63 65),(R u65 Z63 65)⟩,Z954,Z1822,(R u121 Z2977 121)⟩,⟨(R Z294 u69 69),(R u85 Z1157 85),Z2030,Z3488⟩,⟨Z521,Z1437,Z2369,Z3861⟩,⟨(R Z773 u111 111),Z1606,Z2657,Z3969⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4106,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z985 u81 81),Z1870,(R u127 (R u121 Z3143 121) 127)⟩,⟨Z405,Z1216,(R (R Z2143 u44 44) u58 58),Z3572⟩,⟨Z557,Z1501,Z2479,Z3903⟩,⟨Z806,(R u101 (R u65 Z1698 65) 101),(R (R Z2695 u120 120) u124 124),Z3997⟩⟩,⟨⟨⟨Z157,Z4126,Z157,Z157⟩,Z1038,(R u37 Z1908 37),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩,⟨Z473,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2250,Z3661⟩,⟨Z609,Z1540,Z2579,Z3927⟩,⟨Z824,Z1757,Z2798,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4054,(R u65 Z25 65),(R u65 Z25 65)⟩,Z926,Z1800,Z2882⟩,⟨⟨Z186,(R Z4154 u120 120),Z186,Z186⟩,(R u85 Z1106 85),(R u101 Z1985 101),Z3339⟩,⟨Z505,Z1390,Z2336,Z3810⟩,⟨Z700,(R u127 Z1586 127),Z2644,Z3952⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4075 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,Z962,(R Z1843 u44 44),(R u121 Z2981 121)⟩,⟨Z332,(R u85 Z1167 85),Z2048,Z3505⟩,⟨Z532,Z1447,Z2373,Z3866⟩,⟨Z778,Z1638,(R u60 Z2661 60),Z3973⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4110 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,Z995,(R u101 Z1890 101),(R u64 Z3174 64)⟩,⟨(R u65 Z437 65),Z1225,(R Z2165 u105 105),Z3579⟩,⟨Z561,Z1518,(R (R Z2485 u111 111) u128 128),Z3909⟩,⟨Z811,Z1724,(R u37 (R u21 Z2716 21) 37),Z4006⟩⟩,⟨⟨⟨Z161,Z4131,Z161,Z161⟩,(R u21 Z1046 21),(R u101 Z1932 101),(R u64 (R u60 Z3275 60) 64)⟩,⟨Z478,Z1334,Z2256,Z3708⟩,⟨Z616,Z1544,Z2589,Z3931⟩,⟨Z883,Z1761,(R Z2803 u120 120),Z4034⟩⟩⟩,⟨⟨⟨⟨Z35,Z4060,Z35,Z35⟩,(R Z930 u81 81),Z1810,(R u121 Z2934 121)⟩,⟨⟨Z191,(R Z4163 u120 120),Z191,Z191⟩,(R u85 Z1110 85),(R u101 Z1997 101),Z3432⟩,⟨Z510,Z1421,Z2358,Z3821⟩,⟨Z720,Z1591,Z2648,Z3956⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4086,(R u65 Z71 65),(R u65 Z71 65)⟩,Z970,Z1850,(R u127 (R u121 Z3038 121) 127)⟩,⟨(R Z349 u69 69),(R u85 Z1171 85),(R Z2061 u120 120),Z3521⟩,⟨Z546,(R u85 Z1481 85),Z2379,Z3881⟩,⟨Z783,Z1646,(R u60 Z2665 60),Z3979⟩⟩,⟨⟨⟨Z139,Z4116,Z139,Z139⟩,(R Z1015 u28 28),(R u101 Z1895 101),(R Z3206 u128 128)⟩,⟨(R Z455 u105 105),(R u121 Z1271 121),Z2170,Z3620⟩,⟨(R (R Z588 u28 28) u44 44),Z1529,(R Z2537 u81 81),Z3916⟩,⟨Z816,Z1732,(R u101 (R u85 Z2746 85) 101),Z4018⟩⟩,⟨⟨⟨Z172,Z4136,Z172,Z172⟩,(R u85 Z1062 85),(R u101 Z1936 101),(R u64 (R u60 Z3282 60) 64)⟩,⟨Z491,Z1338,Z2264,Z3760⟩,⟨Z647,Z1550,Z2593,Z3935⟩,⟨Z899,Z1771,(R Z2830 u63 63),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4067,(R u1 Z43 1),(R u1 Z43 1)⟩,Z941,Z1814,(R u121 Z2939 121)⟩,⟨Z286,(R u21 Z1131 21),Z2018,Z3439⟩,⟨Z517,Z1426,Z2365,Z3854⟩,⟨Z756,(R u127 Z1597 127),(R u60 Z2652 60),Z3963⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4100,(R u1 Z92 1),(R u1 Z92 1)⟩,Z980,Z1866,(R u60 (R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59) 60)⟩,⟨Z400,Z1200,(R u57 (R u41 Z2076 41) 57),Z3564⟩,⟨Z551,(R u85 Z1490 85),(R Z2457 u44 44),Z3898⟩,⟨Z790,(R Z1656 u128 128),Z2677,Z3987⟩⟩,⟨⟨⟨Z150,(R Z4120 u120 120),Z150,Z150⟩,Z1034,(R u101 (R Z1904 u69 69) 101),(R u127 Z3252 127)⟩,⟨Z463,(R Z1282 u81 81),(R (R Z2218 u105 105) u111 111),Z3644⟩,⟨Z592,Z1536,(R (R Z2563 u49 49) u58 58),Z3922⟩,⟨Z820,Z1753,Z2770,Z4023⟩⟩,⟨⟨⟨Z176,Z4142,Z176,Z176⟩,Z1076,(R u101 Z1940 101),Z3318⟩,⟨Z497,(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2275 u124 124),Z3776⟩,⟨Z657,Z1565,(R (R Z2616 u49 49) u59 59),Z3941⟩,⟨Z906,Z1782,(R u127 Z2852 127),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4050,(R u65 Z19 65),(R u65 Z19 65)⟩,Z923,Z1797,(R u64 Z2873 64)⟩,⟨⟨Z181,Z4149,Z181,Z181⟩,(R u21 Z1085 21),(R u37 Z1961 37),Z3327⟩,⟨Z502,Z1384,(R (R Z2325 u105 105) u111 111),Z3786⟩,⟨(R Z669 u69 69),(R u127 Z1583 127),Z2639,Z3949⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4072,(R u65 Z64 65),(R u65 Z64 65)⟩,Z956,Z1834,(R u121 Z2978 121)⟩,⟨(R Z296 u69 69),(R u85 Z1158 85),Z2031,Z3491⟩,⟨Z522,(R Z1443 u124 124),Z2370,Z3862⟩,⟨(R Z774 u111 111),Z1634,(R u60 Z2658 60),Z3970⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4107,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z988 u81 81),(R u37 Z1873 37),(R u127 (R u121 Z3144 121) 127)⟩,⟨(R u1 Z408 1),Z1219,Z2158,Z3574⟩,⟨Z558,Z1511,(R (R Z2482 u111 111) u128 128),Z3906⟩,⟨Z807,(R u101 (R u65 Z1704 65) 101),(R (R Z2698 u120 120) u124 124),Z3999⟩⟩,⟨⟨⟨Z158,Z4127,Z158,Z158⟩,Z1039,(R u37 Z1910 37),(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩,⟨Z474,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2251,Z3663⟩,⟨Z613,Z1541,Z2583,Z3928⟩,⟨Z825,Z1758,Z2799,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4055,(R u65 Z27 65),(R u65 Z27 65)⟩,Z927,Z1801,(R u121 Z2930 121)⟩,⟨⟨Z187,(R Z4155 u120 120),Z187,Z187⟩,(R u85 Z1107 85),(R u101 Z1987 101),Z3341⟩,⟨Z506,Z1391,Z2346,Z3816⟩,⟨Z703,Z1587,Z2645,Z3953⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4077,(R u65 Z68 65),(R u65 Z68 65)⟩,Z967,(R Z1844 u44 44),(R u121 Z2982 121)⟩,⟨Z334,(R u85 Z1168 85),Z2052,Z3508⟩,⟨Z541,(R u21 Z1449 21),Z2374,Z3868⟩,⟨Z780,Z1640,(R u60 Z2662 60),Z3975⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4112,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1011 u28 28),(R u101 Z1891 101),(R (R Z3183 u58 58) u61 61)⟩,⟨(R u65 Z440 65),(R Z1231 u120 120),(R Z2166 u105 105),Z3602⟩,⟨Z563,Z1519,(R (R Z2486 u111 111) u128 128),Z3910⟩,⟨Z812,Z1726,(R u101 (R u85 Z2736 85) 101),(R Z4009 u120 120)⟩⟩,⟨⟨⟨Z162,Z4133,Z162,Z162⟩,(R u21 Z1049 21),(R u101 Z1933 101),(R u64 (R u60 Z3276 60) 64)⟩,⟨Z479,Z1335,Z2258,Z3713⟩,⟨Z617,Z1545,Z2590,Z3932⟩,⟨Z894,Z1762,Z2806,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4061 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z932 u81 81),Z1811,(R u121 Z2935 121)⟩,⟨Z247,(R u85 Z1111 85),(R u101 Z2000 101),Z3433⟩,⟨Z512,Z1422,Z2359,Z3823⟩,⟨Z723,(R u127 Z1592 127),(R u60 Z2649 60),(R Z3957 u120 120)⟩⟩,⟨⟨⟨Z87,Z4090,Z87,Z87⟩,Z971,Z1851,(R u121 Z3039 121)⟩,⟨(R Z350 u69 69),Z1180,(R u57 (R u41 Z2067 41) 57),Z3522⟩,⟨Z547,(R u85 Z1482 85),Z2380,Z3895⟩,⟨Z784,Z1653,Z2666,Z3981⟩⟩,⟨⟨⟨Z141,Z4117,Z141,Z141⟩,Z1028,(R u101 Z1896 101),(R Z3207 u128 128)⟩,⟨Z459,(R u121 Z1274 121),(R (R Z2195 u44 44) u59 59),Z3632⟩,⟨(R (R Z589 u28 28) u44 44),Z1530,Z2541,Z3918⟩,⟨Z817,(R Z1734 u33 33),Z2753,Z4019⟩⟩,⟨⟨⟨Z173,(R Z4137 u120 120),Z173,Z173⟩,(R u85 Z1066 85),(R u101 Z1937 101),(R u64 (R u60 Z3283 60) 64)⟩,⟨Z492,Z1339,Z2267,Z3762⟩,⟨Z648,Z1553,Z2594,(R Z3936 u120 120)⟩,⟨Z901,Z1773,(R u127 Z2849 127),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4068,(R u1 Z44 1),(R u1 Z44 1)⟩,Z944,Z1815,(R u121 Z2941 121)⟩,⟨Z287,(R u21 Z1140 21),Z2023,Z3445⟩,⟨Z518,Z1431,Z2366,Z3858⟩,⟨Z762,(R u127 Z1598 127),Z2653,Z3964⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4103,(R u1 Z102 1),(R u1 Z102 1)⟩,Z981,Z1867,(R u127 (R u121 Z3132 121) 127)⟩,⟨Z401,Z1201,(R u57 (R u41 Z2080 41) 57),Z3566⟩,⟨Z554,(R u85 Z1493 85),Z2472,Z3900⟩,⟨Z795,(R Z1657 u128 128),Z2683,Z3990⟩⟩,⟨⟨⟨Z154,Z4122,Z154,Z154⟩,Z1035,Z1905,(R u127 Z3255 127)⟩,⟨Z470,Z1288,(R (R Z2219 u105 105) u111 111),Z3651⟩,⟨Z597,Z1537,(R (R Z2565 u49 49) u58 58),Z3923⟩,⟨Z821,Z1754,Z2777,Z4024⟩⟩,⟨⟨⟨Z177,Z4143,Z177,Z177⟩,(R u21 Z1077 21),(R u101 Z1941 101),Z3319⟩,⟨Z498,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2276,Z3780⟩,⟨Z660,Z1570,(R (R Z2618 u49 49) u59 59),Z3943⟩,⟨Z908,Z1785,(R Z2855 u120 120),Z4044⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
