import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2743081 : Store4 := (node (node (node (node (node (node (lf 141838207991812) (lf 3408249) (lf 141838207991812) (lf 141838207991812)) (lf 123705863954589) (lf 1613893) (lf 136904835915977)) (node (node (lf 95118293082253) (lf 126455917625396) (lf 95118293082253) (lf 95118293082253)) (lf 7315267629) (lf 14027432077) (lf 8121147479)) (node (lf 12147925125) (lf 93091568025196665124454420) (lf 52232641470487) (lf 3416479)) (node (lf 17044376608787) (lf 68723570810925) (lf 16980353181) (lf 3195205))) (node (node (node (lf 13221568645) (lf 83572547584016) (lf 13221568645) (lf 13221568645)) (lf 123708011454609) (lf 118211393167559) (lf 7449927727)) (node (node (lf 1187857) (lf 138551351017536) (lf 1187857) (lf 1187857)) (lf 4228243495) (lf 16040730831) (lf 206716307161176)) (node (lf 47832446984199) (lf 11437512784544503578646) (lf 9076798001593970114710) (lf 3424537)) (node (lf 51131384569877) (lf 139101174472877) (lf 123710025097375) (lf 3293515))) (node (node (node (lf 13355786375) (lf 105563317338136) (lf 13355786375) (lf 13355786375)) (lf 12080947332) (lf 12101460473106039095304) (lf 958547)) (node (node (lf 12013707411) (lf 1835104) (lf 12013707411) (lf 12013707411)) (lf 3288719377) (lf 6510223433) (lf 68726792364093)) (node (lf 118208171532423) (lf 136902151184567) (lf 16846135515) (lf 3522857)) (node (lf 122606352326807) (lf 34638307647519) (lf 12986944727638820388896) (lf 3293535))) (node (node (node (lf 1677860873) (lf 138548935098396) (lf 1677860873) (lf 1677860873)) (lf 3288653861) (lf 181425459019852) (lf 2023603)) (node (lf 10182836931263069331474) (lf 3959857203) (lf 6107619411) (lf 141304224751809)) (node (lf 10330573011789929414664) (lf 12819325083) (lf 12839366271999406604316) (lf 3506487)) (node (lf 35736342749201) (lf 1441187619047702560) (lf 1603345245595533348) (lf 3457383)))) (node (node (node (node (lf 9798992004) (lf 3506553) (lf 9798992004) (lf 9798992004)) (lf 106113677910161) (lf 13758963909) (lf 1941613)) (node (node (lf 112711552966797) (lf 109963377180726) (lf 112711552966797) (lf 112711552966797)) (lf 11879686309) (lf 15906611405) (lf 7986667575)) (node (lf 30238247673875) (lf 103916265447573) (lf 103367511432038939215151126) (lf 3178761)) (node (lf 102815008792731) (lf 95509714830349899919622172) (lf 53332690034775) (lf 3293511))) (node (node (node (lf 13221666949) (lf 100065222246416) (lf 13221666949) (lf 13221666949)) (lf 1351717) (lf 118210990497927) (lf 16040706222)) (node (node (lf 7674566190327676371080) (lf 126457259802696) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819243183) (lf 16040845519) (lf 140754200477928)) (node (lf 100615582834835) (lf 105015777091735) (lf 66526426882121) (lf 3522845)) (node (lf 103914654638229) (lf 139100905971869) (lf 1008928926708973726) (lf 3244369))) (node (node (node (lf 11208417415) (lf 126454038577176) (lf 11208417415) (lf 11208417415)) (lf 3691307015) (lf 128107132035271) (lf 974931)) (node (node (lf 12013756563) (lf 2031736) (lf 12013756563) (lf 12013756563)) (lf 4362477613) (lf 101553310987325458780586000) (lf 14020088513050138345532)) (node (lf 7895918115861830975622) (lf 136901614280857) (lf 14967070875) (lf 3260715)) (node (lf 7010483411371519295630) (lf 106115691405471) (lf 1153045214564942032) (lf 3440993))) (node (node (node (lf 79791760533807327459983364) (lf 105563719991326) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 162730942447652) (lf 14631420108) (lf 1859795)) (node (lf 99516339626131) (lf 12282405043) (lf 1728659) (lf 141304157634752)) (node (lf 101715094462613) (lf 35738222026781) (lf 123709890977949) (lf 3326269)) (node (lf 35736342732825) (lf 141300197744829) (lf 13208400242012121219142) (lf 3309935)))) (node (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (lf 106113677893785) (lf 112163609419908) (lf 8389501005)) (node (node (lf 113809185431687) (lf 136351656640566) (lf 113809185431687) (lf 113809185431687)) (lf 11611185293) (lf 5436465223) (lf 16577781975)) (node (lf 47830836387863) (lf 846777897163571348) (lf 122609976631495) (lf 3178773)) (node (lf 981886983818403986) (lf 139101174472891) (lf 53332689936415) (lf 3424585))) (node (node (node (lf 2617319431) (lf 123154966773776) (lf 2617319431) (lf 2617319431)) (lf 434213) (lf 127007486173319) (lf 202317522370640)) (node (node (lf 7674638256168252833928) (lf 123159664394326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11745419407) (lf 1712209) (lf 140754200363192)) (node (lf 118208171548823) (lf 9076653869361651925142) (lf 53332287234073) (lf 3227943)) (node (lf 8117414157133615939732) (lf 9298023808194401632412) (lf 1843297) (lf 3490135))) (node (node (node (lf 1122313) (lf 86871887822876) (lf 1122313) (lf 1122313)) (lf 56628540137479) (lf 114912455598217) (lf 1007667)) (node (lf 15944596496403) (lf 532529) (lf 123709085556937) (lf 141304224768189)) (node (lf 18143619768341) (lf 1116994424628740248) (lf 1810525) (lf 3391797)) (node (lf 8191210140627843072142) (lf 105015911309471) (lf 1153045214564843680) (lf 3539297))) (node (node (node (lf 84122371432581) (lf 136350046027806) (lf 84122371432581) (lf 84122371432581)) (lf 483375) (lf 7315529805) (lf 8389599349)) (node (lf 99516339658901) (lf 12282388627) (lf 14161584277) (lf 3187075)) (node (lf 101715094446217) (lf 68723570860061) (lf 15101305037) (lf 3375425)) (node (lf 53330676293661) (lf 141300197728433) (lf 128108608413863) (lf 3441009)))) (node (node (node (node (lf 4630814725) (lf 3473789) (lf 4630814725) (lf 4630814725)) (lf 123708011454621) (lf 47833655336967) (lf 139104127393965)) (node (node (lf 113811198828687) (lf 117660629778496) (lf 113811198828687) (lf 113811198828687)) (lf 1433647) (lf 7449731143) (lf 1693419988264583256)) (node (lf 30238650327059) (lf 1499191) (lf 999917328870719638) (lf 3277079)) (node (lf 33537319477269) (lf 106115557138605) (lf 123710025195735) (lf 3162443))) (node (node (node (lf 4765048839) (lf 85772107743256) (lf 4765048839) (lf 4765048839)) (lf 99517413499013) (lf 1035945575865442438) (lf 202317387923504)) (node (node (lf 5570207763) (lf 1753174) (lf 5570207763) (lf 5570207763)) (lf 16040452239) (lf 53331750412305) (lf 16980598971)) (node (lf 100615985488019) (lf 106115288719541) (lf 8255152219) (lf 3408169)) (node (lf 1302559) (lf 35738356211759) (lf 12986944728738600517712) (lf 3490139))) (node (node (node (lf 4899020807) (lf 109961632350236) (lf 4899020807) (lf 4899020807)) (lf 127005338427527) (lf 1044945627757707400) (lf 111830139851395718072385586)) (node (lf 29139004497941) (lf 106114751766673) (lf 1008921229322191048) (lf 1153060609606779068)) (node (lf 48930482233365) (lf 4094124083) (lf 68725987057741) (lf 3522869)) (node (lf 53328528793629) (lf 35738356260897) (lf 1884387) (lf 3457381))) (node (node (node (lf 900799099506311300) (lf 105565196386356) (lf 900799099506311300) (lf 900799099506311300)) (lf 1532079) (lf 7315496973) (lf 8389566517)) (node (lf 12147957909) (lf 11363464594523139899412) (lf 14094467220) (lf 3260675)) (node (lf 828746454143238280) (lf 35738221912093) (lf 123709890863261) (lf 3506497)) (node (lf 53330676293649) (lf 9445602264933595545760) (lf 8781695141208057757862) (lf 3539313))))) (node (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (lf 88521357598865) (lf 5167980613) (lf 16644907238)) (node (node (lf 112710479126669) (lf 136351522422836) (lf 112710479126669) (lf 112710479126669)) (lf 4094009381) (lf 14832738501) (lf 8121147447)) (node (lf 6641530511650192507012) (lf 11363716799950764670996) (lf 52232641372183) (lf 3522821)) (node (lf 50029859676187) (lf 68723570810909) (lf 139103053652125) (lf 3227973))) (node (node (node (lf 11074117765) (lf 85771570872336) (lf 11074117765) (lf 11074117765)) (lf 7084274890716363292816) (lf 127007486189767) (lf 1648378493358686254)) (node (node (lf 82209907429036952849055752) (lf 1572928) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7449468967) (lf 14027448463) (lf 206716307144792)) (node (lf 84022336846697872777953286) (lf 11437512780695877238806) (lf 53332287348809) (lf 3473689)) (node (lf 85837127537679366701088780) (lf 139101174472861) (lf 122610245099679) (lf 3342667))) (node (node (node (lf 10134610055) (lf 109961363914776) (lf 10134610055) (lf 10134610055)) (lf 1368103) (lf 12101460473106039078920) (lf 958515)) (node (node (lf 14161191059) (lf 136354877866086) (lf 14161191059) (lf 14161191059)) (lf 401455) (lf 53331750363153) (lf 14020088513050675347548)) (node (lf 118209782210711) (lf 136901614297241) (lf 14832853147) (lf 3162411)) (node (lf 87421577519247) (lf 11732417495893935505438) (lf 141302345490653) (lf 3318163))) (node (node (node (lf 40133852274697) (lf 1277980) (lf 40133852274697) (lf 40133852274697)) (lf 2617548809) (lf 1695949) (lf 2056419)) (node (lf 10182836931262867980292) (lf 3557187603) (lf 5839151123) (lf 141304224555201)) (node (lf 10330573015638421454856) (lf 16845856923) (lf 12839492372788972978204) (lf 3522871)) (node (lf 53328528793617) (lf 1441187619047604256) (lf 1603345246266621988) (lf 3539303)))) (node (node (node (node (lf 1089541) (lf 3539321) (lf 1089541) (lf 1089541)) (lf 123705863954577) (lf 112713432342661) (lf 1024109)) (node (node (lf 918828891648401540) (lf 117659958689846) (lf 918828891648401540) (lf 918828891648401540)) (lf 12685025453) (lf 15906480269) (lf 16712130791)) (node (lf 47830433718291) (lf 101716973625493) (lf 103367511405016791359471638) (lf 3293453)) (node (lf 120407194837147) (lf 95509714816837451367415836) (lf 53332690034719) (lf 3342663))) (node (node (node (lf 13221798021) (lf 105562780467216) (lf 13221798021) (lf 13221798021)) (lf 3557138469) (lf 127007083520135) (lf 7449976881)) (node (node (lf 7674638247921714299016) (lf 136352864600136) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702671) (lf 14966972559) (lf 1153058410315186360)) (node (lf 118207768879251) (lf 101717107859607) (lf 48934106505241) (lf 3359007)) (node (lf 121506840682645) (lf 139100905906333) (lf 1008928926708908190) (lf 3293521))) (node (node (node (lf 13355901063) (lf 136349643374616) (lf 13355901063) (lf 13355901063)) (lf 6912663591) (lf 114912455614601) (lf 974899)) (node (node (lf 14161240211) (lf 2064508) (lf 14161240211) (lf 14161240211)) (lf 401453) (lf 123709085573321) (lf 114852565098911132447113276)) (node (lf 7896026202252887867526) (lf 136902151184537) (lf 14698569883) (lf 3309867)) (node (lf 8191075032088930599054) (lf 106115691372719) (lf 1013431976714698912) (lf 3473761))) (node (node (node (lf 84122371432583) (lf 109961766567966) (lf 84122371432583) (lf 84122371432583)) (lf 162730271342600) (lf 1679437) (lf 1859763)) (node (lf 10537312403) (lf 12550840499) (lf 14698602707) (lf 141304157438144)) (node (lf 88520954929289) (lf 68723839311931) (lf 16980353243) (lf 3211583)) (node (lf 53328528777241) (lf 106115691389105) (lf 13208400242012121219110) (lf 3342703)))) (node (node (node (node (lf 2483134469) (lf 3391869) (lf 2483134469) (lf 2483134469)) (lf 123705863938201) (lf 1630279) (lf 8389500973)) (node (node (lf 96217938927759) (lf 138550679928886) (lf 96217938927759) (lf 96217938927759)) (lf 15906218149) (lf 6376005711) (lf 16577781943)) (node (lf 30238247673863) (lf 828761849185206420) (lf 122609976533143) (lf 3277077)) (node (lf 981886983952621714) (lf 103916399665309) (lf 52232909938719) (lf 3457353))) (node (node (node (lf 4764803079) (lf 136349106503696) (lf 4764803079) (lf 4764803079)) (lf 303109) (lf 127008023044231) (lf 202317522370608)) (node (node (lf 1204243) (lf 126458199326806) (lf 1204243) (lf 1204243)) (lf 16040452263) (lf 53331750412361) (lf 8389615707)) (node (lf 100615582834823) (lf 9076626847213796245654) (lf 66526963769369) (lf 3309863)) (node (lf 8117414157133615939724) (lf 1564735) (lf 53332690051153) (lf 3539287))) (node (node (node (lf 13745036271623) (lf 98966515908636) (lf 13745036271623) (lf 13745036271623)) (lf 10847144912193109417990) (lf 128106595131529) (lf 811091)) (node (lf 29138736029715) (lf 401425) (lf 114912724066449) (lf 141304224522429)) (node (lf 13745439023113) (lf 1116998273120780440) (lf 68725987057755) (lf 3424565)) (node (lf 1318945) (lf 105015642808479) (lf 1153045214430625952) (lf 3375461))) (node (node (node (lf 110510650499205) (lf 138549069316126) (lf 110510650499205) (lf 110510650499205)) (lf 163831125229612) (lf 6241755205) (lf 991349)) (node (lf 10537345173) (lf 837769598330101906) (lf 14832672917) (lf 3195139)) (node (lf 6789122479188201341064) (lf 35738221977645) (lf 16980386013) (lf 3408193)) (node (lf 35736342700049) (lf 141300197728417) (lf 127008828350631) (lf 3457393)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3506557) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 106113677861009) (lf 56630687948871) (lf 15906472108)) (node (node (lf 927828394321764486) (lf 123158187999296) (lf 927828394321764486) (lf 927828394321764486)) (lf 3288719399) (lf 7449862223) (lf 206716307161204)) (node (lf 47832446984211) (lf 34638307581975) (lf 1108007568553951382) (lf 3326231)) (node (lf 51129505521685) (lf 106115557138589) (lf 123710025195679) (lf 3195211))) (node (node (node (lf 9597689991) (lf 86871619387416) (lf 9597689991) (lf 9597689991)) (lf 98967590576260) (lf 1646665) (lf 974965)) (node (node (lf 82814444134824463330082835) (lf 126458870415456) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8781505959783715618958) (lf 53331750395977) (lf 138555311210682)) (node (lf 118208171532435) (lf 101717107974297) (lf 104576584825608357357961242) (lf 3424553)) (node (lf 34636831121435) (lf 35738356211743) (lf 12986944728738600517664) (lf 3178845))) (node (node (node (lf 1677795333) (lf 117658213859356) (lf 1677795333) (lf 1677795333)) (lf 127005875298439) (lf 1044949476249747592) (lf 2056439)) (node (lf 29138736029701) (lf 105564995961004) (lf 941365585509941392) (lf 1139548160517701820)) (node (lf 48930482233353) (lf 8254890043) (lf 53332555702301) (lf 3359031)) (node (lf 18144022437905) (lf 35738221944865) (lf 7315431461) (lf 3539301))) (node (node (node (lf 900803497552822404) (lf 109963242962996) (lf 900803497552822404) (lf 900803497552822404)) (lf 12483674284) (lf 14027432133) (lf 958517)) (node (lf 99516339626117) (lf 11363716799950764785700) (lf 120960373522580) (lf 3293443)) (node (lf 828750302635278472) (lf 68723839311917) (lf 139103322218653) (lf 3522881)) (node (lf 88521357631641) (lf 9445602264933595480224) (lf 9076843046387410583718) (lf 3391859))))) (node (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (lf 106113677910169) (lf 4899512325) (lf 15638249672)) (node (node (lf 112711552868493) (lf 1474612) (lf 112711552868493) (lf 112711552868493)) (lf 7315234853) (lf 15906480325) (lf 7986798679)) (node (lf 1237015) (lf 103915996995749) (lf 103367511432038939215151174) (lf 3547567)) (node (lf 50029725442067) (lf 68723570745373) (lf 9298167940976811278492) (lf 3342661))) (node (node (node (lf 13221601413) (lf 86871082516496) (lf 13221601413) (lf 13221601413)) (lf 8265006124671624773784) (lf 113812943986823) (lf 131407143362735)) (node (node (lf 97316511015053) (lf 117661166649416) (lf 97316511015053) (lf 97316511015053)) (lf 7449600047) (lf 14966972615) (lf 141303956300009)) (node (lf 84023517438318590189256710) (lf 11437512784544503480342) (lf 66526963769431) (lf 3490073)) (node (lf 86322065875085) (lf 103915996946589) (lf 122609976598687) (lf 3178833))) (node (node (node (lf 11208351879) (lf 117657945423896) (lf 11208351879) (lf 11208351879)) (lf 3691372583) (lf 114912455614661) (lf 1007735)) (node (node (lf 10403111059) (lf 138553901154406) (lf 10403111059) (lf 10403111059)) (lf 35737416622097) (lf 5436416017) (lf 14020088513050675347516)) (node (lf 118209782145159) (lf 106115288703129) (lf 14967070931) (lf 3195179)) (node (lf 122606218076311) (lf 11732412989545260630046) (lf 141302345474257) (lf 3375457))) (node (node (node (lf 4899086345) (lf 98966650126366) (lf 4899086345) (lf 4899086345)) (lf 3288653833) (lf 1794253) (lf 2056403)) (node (lf 99516071190675) (lf 3959873587) (lf 1761491) (lf 141303956119745)) (node (lf 10330573015638421438472) (lf 1548349) (lf 15101305051) (lf 3178813)) (node (lf 53330676293663) (lf 1441187618913386528) (lf 1892455) (lf 3211631)))) (node (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (lf 123708011454623) (lf 13490495621) (lf 893005)) (node (node (lf 918828892453707908) (lf 123157516910646) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906250925) (lf 8707854109071898083468) (lf 16712130775)) (node (lf 17044108140551) (lf 103915996881045) (lf 103367511432038939215052822) (lf 3522833)) (node (lf 837756402579759250) (lf 106115557187765) (lf 53332690001999) (lf 3375433))) (node (node (node (lf 1105927) (lf 109960827043856) (lf 1105927) (lf 1105927)) (lf 368677) (lf 127008023109831) (lf 7449747505)) (node (node (lf 7674638256168252850316) (lf 138551887888456) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040468655) (lf 16040714383) (lf 140754200477880)) (node (lf 87421443301511) (lf 7010591510958326464662) (lf 66526426882073) (lf 3490079)) (node (lf 6936696433977169445004) (lf 7084401006900703232156) (lf 1008928926440472734) (lf 3359063))) (node (node (node (lf 13356032135) (lf 138548666662936) (lf 13356032135) (lf 13356032135)) (lf 6912532487) (lf 128106595147913) (lf 1007715)) (node (lf 7748434236364146507923) (lf 4362477613) (lf 114912858284177) (lf 14020088509751603462204)) (node (lf 7896026205551422750854) (lf 864792845495992472) (lf 16846119067) (lf 3326251)) (node (lf 8191210140627843104918) (lf 106115691372703) (lf 1153045214564941984) (lf 3490145))) (node (node (node (lf 110510650499207) (lf 117658348077086) (lf 110510650499207) (lf 110510650499207)) (lf 162730942447624) (lf 5436448837) (lf 1728691)) (node (lf 12147925139) (lf 12148170899) (lf 14430134419) (lf 141303889002688)) (node (lf 101715094462601) (lf 33539064504349) (lf 14832853149) (lf 3277119)) (node (lf 35736342732817) (lf 106115557171361) (lf 13208400238163494748198) (lf 3375473)))) (node (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (lf 106113677893777) (lf 47834058006599) (lf 8389501005)) (node (node (lf 113810124972175) (lf 1490998) (lf 113810124972175) (lf 113810124972175)) (lf 15906349229) (lf 7449747535) (lf 16577650871)) (node (lf 47830433718279) (lf 846776247694688404) (lf 135804653068439) (lf 3293461)) (node (lf 1286173) (lf 139100906021045) (lf 52232641437727) (lf 3490121))) (node (node (node (lf 2617434119) (lf 138548129792016) (lf 2617434119) (lf 2617434119)) (lf 3557138469) (lf 963883583378350214) (lf 1657385143260282928)) (node (node (lf 1543675923) (lf 136353804124246) (lf 1543675923) (lf 1543675923)) (lf 12819226767) (lf 5436465225) (lf 8389615675)) (node (lf 118207768879239) (lf 9076653869361651826838) (lf 66526426767385) (lf 3326247)) (node (lf 8117414155484147122316) (lf 35738356244535) (lf 53332690051105) (lf 3359067))) (node (node (node (lf 1677795335) (lf 100066027552796) (lf 1677795335) (lf 1677795335)) (lf 100617059360903) (lf 1044949476249747652) (lf 811059)) (node (lf 29139004465171) (lf 4362477585) (lf 123709085556881) (lf 1153060609606910172)) (node (lf 18143619768329) (lf 1116998273120764056) (lf 53332555816989) (lf 3473717)) (node (lf 18144022470681) (lf 864796144299262110) (lf 1859683) (lf 3391845))) (node (node (node (lf 110511187370117) (lf 1294366) (lf 110511187370117) (lf 110511187370117)) (lf 1433773) (lf 7315497029) (lf 8121131061)) (node (lf 99516071190661) (lf 1482805) (lf 14765670596) (lf 3227907)) (node (lf 720660063086346376) (lf 35738221977629) (lf 15101304989) (lf 3440961)) (node (lf 53328528744465) (lf 141300197695649) (lf 9076870068535266394310) (lf 3482023)))) (node (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (lf 123705863905425) (lf 56630687883271) (lf 1957999)) (node (node (lf 927837190414786694) (lf 126456722931776) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228259887) (lf 14027448519) (lf 1693419988264583256)) (node (lf 30238650327047) (lf 11437260579116744491030) (lf 1108003719927611542) (lf 3375385)) (node (lf 51129505521677) (lf 139101174472885) (lf 123710025162959) (lf 3244363))) (node (node (node (lf 10134560903) (lf 98966247473176) (lf 10134560903) (lf 10134560903)) (lf 12081004709) (lf 12101460473106039095364) (lf 1007733)) (node (node (lf 10134659219) (lf 136354475212896) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 6510223437) (lf 2072701)) (node (lf 118209782145171) (lf 136901614297269) (lf 14967087323) (lf 3457321)) (node (lf 52231030448159) (lf 35738356146207) (lf 12986944728738600452128) (lf 3277149))) (node (node (node (lf 40133852209157) (lf 123155772080156) (lf 40133852209157) (lf 40133852209157)) (lf 100067236438150) (lf 1044949476249731208) (lf 2023651)) (node (lf 29139004465157) (lf 1466419) (lf 1008921229322190992) (lf 1153060608667254972)) (node (lf 10330320810210796666888) (lf 12819341499) (lf 68725987057693) (lf 3408183)) (node (lf 35736342749209) (lf 11806208975238779502624) (lf 1603345246266867780) (lf 3359079))) (node (node (node (lf 9887797121270329483268) (lf 117659824472116) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288703013) (lf 14832771277) (lf 2023543)) (node (lf 10537312389) (lf 11363716799950764785684) (lf 14765555860) (lf 3326211)) (node (lf 828750302635262088) (lf 68723839311901) (lf 16980353229) (lf 3547567)) (node (lf 88521357631633) (lf 9445602264933327044768) (lf 9076870068535266164902) (lf 3252619))))) (node (node (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (lf 123705863954585) (lf 1459208065542299652) (lf 16644907208)) (node (node (lf 112710479093893) (lf 105565330604086) (lf 112710479093893) (lf 112710479093893)) (lf 7315365933) (lf 13758931085) (lf 7986798647)) (node (lf 17044108140563) (lf 103916265447589) (lf 103366625961301253300994070) (lf 3383707)) (node (lf 87421711769747) (lf 95507501207548606221221916) (lf 1826911) (lf 3227975))) (node (node (node (lf 11074183301) (lf 98965710602256) (lf 11074183301) (lf 11074183301)) (lf 8265006124671624773776) (lf 127008023060679) (lf 16040902830)) (node (node (lf 6493974569610265067656) (lf 123158724870216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702695) (lf 13893165199) (lf 141303956185273)) (node (lf 87421443301523) (lf 93696104730988573316399126) (lf 53332287348761) (lf 3522841)) (node (lf 103914386186381) (lf 139100905971885) (lf 1008928926708973774) (lf 3211601))) (node (node (node (lf 13355835527) (lf 123155503644696) (lf 13355835527) (lf 13355835527)) (lf 6912598055) (lf 128106595147973) (lf 974947)) (node (node (lf 12013723795) (lf 1884262) (lf 12013723795) (lf 12013723795)) (lf 4362477615) (lf 6510223377) (lf 14020088513050675216444)) (node (lf 6715326495144419672198) (lf 136902151184565) (lf 16846151899) (lf 3244331)) (node (lf 122606218076303) (lf 106115691405495) (lf 141302345474209) (lf 3408225))) (node (node (node (lf 4899151881) (lf 100066161770526) (lf 4899151881) (lf 4899151881)) (lf 3288637449) (lf 1794255) (lf 2056371)) (node (lf 10268876947) (lf 3691405331) (lf 1794259) (lf 141304157634784)) (node (lf 88520954929301) (lf 35738222026805) (lf 139103322218715) (lf 3277117)) (node (lf 18143888220177) (lf 106115691421857) (lf 61029808136231) (lf 3285391)))) (node (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (lf 88521223381137) (lf 13758931077) (lf 892973)) (node (node (lf 87420906365063) (lf 126456051843126) (lf 87420906365063) (lf 87420906365063)) (lf 12684992677) (lf 1695823) (lf 16712130743)) (node (lf 30238650343447) (lf 846777897163571364) (lf 103367511432038389123694614) (lf 3490067)) (node (lf 981886983952629915) (lf 106115557187741) (lf 53332690001951) (lf 3408201))) (node (node (node (lf 1543577607) (lf 117657408552976) (lf 1543577607) (lf 1543577607)) (lf 3557072901) (lf 118211393151111) (lf 7315529777)) (node (node (lf 7674638256168252850312) (lf 1638472) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819226791) (lf 8781650092566125265038) (lf 136905708339384)) (node (lf 100615985504407) (lf 9076653869361651925158) (lf 66526963769417) (lf 3211559)) (node (lf 8117288054694580748428) (lf 9298023808194401697964) (lf 1004422578034032798) (lf 3473751))) (node (node (node (lf 7305658333200028598407) (lf 1245208) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 56628540203047) (lf 128107132035269) (lf 1007699)) (node (lf 1220629) (lf 4362477585) (lf 123709085573265) (lf 141304224768221)) (node (lf 1253401) (lf 1116998273120780468) (lf 9224371956933029675162) (lf 3375413)) (node (lf 8191210140627843104910) (lf 106115691307167) (lf 9445746397716005126304) (lf 3514795))) (node (node (node (lf 110511187370119) (lf 123155906297886) (lf 110511187370119) (lf 110511187370119)) (lf 162730942431240) (lf 6241787981) (lf 1126035161941164210)) (node (lf 86321931657349) (lf 12550856883) (lf 14832787653) (lf 3162371)) (node (lf 101715631349909) (lf 68723570860085) (lf 139103053766813) (lf 3350935)) (node (lf 53328528777233) (lf 141300197728441) (lf 13208400242012120989734) (lf 3408241)))) (node (node (node (node (lf 4630683653) (lf 3441021) (lf 4630683653) (lf 4630683653)) (lf 123705863938193) (lf 56630687899719) (lf 8389500973)) (node (node (lf 96217938911367) (lf 109964048269376) (lf 96217938911367) (lf 96217938911367)) (lf 15906218125) (lf 6375989319) (lf 2039929)) (node (lf 47832447000599) (lf 846777897163456660) (lf 1108007568553951430) (lf 3211543)) (node (lf 33537319477275) (lf 139100906021021) (lf 12913153249393756454942) (lf 3539273))) (node (node (node (lf 4764917767) (lf 1179664) (lf 4764917767) (lf 4764917767)) (lf 3557072901) (lf 1035941177416278150) (lf 202317522141232)) (node (node (lf 1812111379) (lf 138552827412566) (lf 1812111379) (lf 1812111379)) (lf 16040583343) (lf 6510223439) (lf 16980599003)) (node (lf 118209782161559) (lf 9076653868811560468630) (lf 6376104027) (lf 3375401)) (node (lf 8117414157133615890572) (lf 35738356244511) (lf 53332555735073) (lf 3391835))) (node (node (node (lf 40133852209159) (lf 105563585773596) (lf 40133852209159) (lf 40133852209159)) (lf 127005875364007) (lf 936859236700815496) (lf 679987)) (node (lf 15944596496389) (lf 106114751783057) (lf 123709085524113) (lf 1153060609606910140)) (node (lf 18143619751945) (lf 4228358203) (lf 68725718605853) (lf 3506485)) (node (lf 35736342749213) (lf 1581121) (lf 843875) (lf 3424613))) (node (node (node (lf 110511187435657) (lf 100067638165556) (lf 110511187435657) (lf 110511187435657)) (lf 1532077) (lf 7315628109) (lf 1024117)) (node (lf 10268876933) (lf 33538661720085) (lf 14765670548) (lf 3252619)) (node (lf 828750302635278484) (lf 68723839311925) (lf 139103322218701) (lf 3473729)) (node (lf 53330676293657) (lf 7121298999747529801888) (lf 9076870068535266394278) (lf 3506545)))) (node (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (lf 123708011454617) (lf 12027736546106405347334) (lf 7449927759)) (node (node (lf 927837191354310790) (lf 136352327729216) (lf 927837191354310790) (lf 927837191354310790)) (lf 7449485359) (lf 14966989007) (lf 1693419988264583256)) (node (lf 47832447049751) (lf 11437512784544503578662) (lf 1108007568553853078) (lf 3408153)) (node (lf 51131384602653) (lf 106115557073053) (lf 123710025162911) (lf 3260747))) (node (node (node (lf 11208302727) (lf 100065759117336) (lf 11208302727) (lf 11208302727)) (lf 11544076420) (lf 12101460469257547055112) (lf 958563)) (node (node (lf 10403094675) (lf 138553498501216) (lf 10403094675) (lf 10403094675)) (lf 4362477615) (lf 53331750395921) (lf 68727732019261)) (node (lf 100615985488007) (lf 106115288719513) (lf 14832853203) (lf 3506473)) (node (lf 86441664369572614550798358) (lf 34638576148511) (lf 12986944728738332016672) (lf 3211615))) (node (node (node (lf 4899020805) (lf 136349911810076) (lf 4899020805) (lf 4899020805)) (lf 126455515504774) (lf 745549) (lf 2023635)) (node (lf 10182728842672787832836) (lf 3691421747) (lf 1728595) (lf 141304224751841)) (node (lf 10330573015638421454868) (lf 12685107355) (lf 68725718491165) (lf 3473719)) (node (lf 53328528793625) (lf 1441187619047702576) (lf 1603345246266867748) (lf 3424615))) (node (node (node (lf 86321394720901) (lf 123157382692916) (lf 86321394720901) (lf 86321394720901)) (lf 4094042157) (lf 15906513101) (lf 8121147495)) (node (lf 12147990677) (lf 11363716796102272647188) (lf 1761367) (lf 3350935)) (node (lf 1269787) (lf 33538661785629) (lf 14832738461) (lf 3178821)) (node (lf 106113677910173) (lf 9445602263833815416992) (lf 9076870067985174806694) (lf 3375481))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23360eb83bb07c1 0x233e20b85230a09 0xcb619686610669 0xcd639088050f91) (w 0x6b2468c2e90661 0x22469c28f0522 0x235e03788d580ea 0x1fbc3eac8150fa9)) (q (w 0x1434324850691b3 0x1c7438387ad0a0f 0x121c045450d82c6 0x163c29385068117) (w 0x23761a2831091b7 0x1e3446fc81f0f59 0x238640f875a8f1b 0x1f1c471c8151025))) (q (q (w 0x239e2dd86c311cb 0x23a602a805b0001 0x11a404680910155 0x6dc1af819291d7) (w 0x237c38e48ed835e 0xb3c41948ef8a12 0x195c28448f180d6 0x3ac00448f38c96)) (q (w 0x13d427b802911eb 0x23e633284f691ef 0xb7c19048fb8daa 0x2247fc11f11fb) (w 0x147a480c127025a 0x108428cc5190cbe 0x103427c451f8b3a 0x1994482c1011207)))) (q (q (q (w 0x242606c82fc920f 0xbbe17882ef0321 0x226a46dc11111b5 0x2282485c6e10dbe) (w 0x242e48588bf0dca 0x24361e483cf04f5 0x17a2487c20502f5 0x3e427b49118bae)) (q (w 0x21c4106889e9227 0x20543b94915917a 0x246637088a2922f 0x203c3cd491b9196) (w 0x247e40f87c4923b 0x2486300868b0d5d 0x1d4a491c5250b7d 0x246c4644753900a))) (q (q (w 0x1f843fa87ae924b 0x249e48f87ac8f5f 0x1f3c3e649298a0a 0x16fc496c7791257) (w 0x245e48b8750925f 0x1472498c6950661 0x167c28d4933884e 0x24de20484f4926b)) (q (w 0x214249cc4290a31 0x1c5c091493b8422 0x24f647087708e2f 0xc4249fc0f910a5) (w 0x102427e49418cc2 0x25163ad831e9287 0x1b6a4a3c2df05fd 0x252e2a889498c12))))) (q (q (q (q (w 0xbe6181864305f1 0x1fb2181c68d1171 0x22124a6c7dd103e 0x1f142df494f81f2) (w 0x1d2c3e187a092a3 0x1ab24a9c27308c2 0x1a3c35649558d1a 0x3b4176831092af)) (q (w 0x256e076800892b3 0x1a724aec4290011 0xe7436c495f8ce6 0x9cc37f874c92c3) (w 0x258e34686ae8e9b 0x25963a888151001 0x13da4b3c9470d3a 0x1a0c4b3496989ca))) (q (q (w 0x25ae32a85e092cf 0x9ea4b6c3a90db1 0x19d44b3496f8d72 0x24fe079893e92cf) (w 0x11a24b8c58109ed 0xf8a4b9c56d0afe 0x1bfc38d4975925a 0x25de144827a8e37)) (q (w 0x14724bcc8150ea1 0x19d434e497b8852 0x25fe48b83e492fb 0x260618a866d09f5) (w 0x260e10981fb10dd 0x200a4c2c6090db9 0x26263ba8987900a 0x84c0ba498b8d36)))) (q (q (q (w 0x263e40f87dc931b 0x19b419949918fa6 0x2fc0e449938cbe 0x265e16e8332932b) (w 0x11a23a5c74b04e5 0x266e29e89998906 0x26762e885d3094a 0x267e09a812b0011)) (q (w 0x3c610880f102f9 0x268609981290011 0x22524d1c5250a0d 0x1d4c40b49a59342) (w 0x15741c186c705fa 0x23da3a9c67901b2 0x201440b48f792e6 0x26a6080895a934f))) (q (q (w 0x8c4168897f05f1 0xc524d5c37512ff 0x11f41d8845d003e 0x2420484fd0afa) (w 0x19b427384e908d2 0xbb42a0866e935b 0x1034204800908d2 0x26a44d684f909ee)) (q (w 0x102407e84fc935b 0x13a423480090afe 0x22e24d7c8f709ce 0x26c629888af084e) (w 0x11a44d9c57f1285 0x11f427e49b589ce 0x11a446b840908ba 0x1baa4dbc4e709d2)))))) (q (q (q (q (q (w 0x13dc20484690ad6 0x224dbc9b709f2 0x26ee07b89b981ce 0x1dc0ba49b7936e) (w 0x26fe16883e4937b 0x26fa4e0c07702f5 0x271638089c38ee6 0x23dc20785410b09)) (q (w 0x13da2a0c4f909ee 0x266e4dd84f91336 0x271e13c85470d75 0x266e272899b0a35) (w 0x13940b48541133d 0x27164e288128a83 0xf5c4e4c5b10dd5 0xbcc367866e9397))) (q (q (w 0x266c0b4812b09ee 0x97413c89cd89ca 0x272c42783430692 0xb4413449cb809a) (w 0x1d443808739139f 0x272c35749d185f6 0xbcc2a0866e9397 0x4ac12e8279139a)) (q (w 0x21044cd83430692 0xd2c427454189ca 0x16c44e586af0a82 0x26c445c842d009a) (w 0x1aa434585f10be6 0x1ce22a0c5f10d16 0x27424cdc751102a 0xb541f249b18462)))) (q (q (q (w 0x2746077817c9397 0x19444e9c60b0d89 0x20143ba49d585f6 0x15242d349d78e76) (w 0x27660e881c9094a 0x17c40268423136d 0x276e29188ae936f 0x16c4354834b136e)) (q (w 0x17c434586af0a82 0x1a2c1a686ae93bb 0x7c44bf49df8be2 0x23dc07f89b493c3) (w 0x97413a8279135a 0x149c4ee884e935b 0xcf44d645418a82 0x224d6c6af068e))) (q (q (w 0x182c31c49b5817a 0x278e0f2883a93bb 0x2476230891d0fc9 0x13421a84e511ed) (w 0x1e46402879091ef 0x279e22089e58f92 0x19441049e98b7e 0x27ae3fe86f49043)) (q (w 0x19ba4f6c0010e8e 0xe9c13d49ef8d76 0x1cee402873a93e3 0x154427d49f38fe2) (w 0x27c61ca89f093eb 0x27ac3ce49f78622 0x1b1a4f5c4610002 0x247c3ad49f991ca))))) (q (q (q (q (w 0xeec2c783270b7e 0xb7c17d432783ca 0x27f63fe879c93f7 0xc4a4ffc64d0bbd) (w 0x15bc2a74a0185d2 0xb7c18f4a038316 0xe5c1d5827a940b 0xeae11885e0872f)) (q (w 0x9ea37ec6ff0df9 0xc4c18883d1051e 0x1ec237fc2e911a2 0x281e3b087b18f9e) (w 0x1702504c23104d1 0x24a42dd4a0b91ca 0x283648b83e09253 0x16ea507c4c10b81))) (q (q (w 0x17c43544a1193f2 0x1a2447f4a138d16 0x285616883e291ff 0x141c503ca070645) (w 0x1b1250bc11705be 0x1f3c3ca4a198c26 0x110450dc73f0f2b 0xb442608a1d84da)) (q (w 0x1aa2510c067143f 0x1c143934a238d16 0x2432512c1650e4f 0xffc1fe8a27873e) (w 0x4140b14a2983fe 0x28b626385be9457 0x28be37b86f50001 0x5924a2c7071289)))) (q (q (q (w 0xa9c1fd4a318e3e 0x1840b14a33855e 0x28de033843e946b 0xdac51cc74d0fd5) (w 0xba41874a3b86f6 0x1d063828740947b 0x11023b1c7050ec5 0x29060338a3f8982)) (q (w 0x1d62521c1890365 0x27b41394a458e0a 0x280619e8a0093db 0x9ca523c9e50b81) (w 0x193c36147478e8e 0x292e32685dc9493 0x9ea3cec79d08c1 0xe4c13d4a4d871a))) (q (q (w 0x1fd43f943a5874a 0x18e4527c7cb0fe7 0x199c18a4a518b82 0x1d4440a871e94a7) (w 0x282252bc16514ab 0x1f5439c4a5985a2 0x18e438287f894b7 0x9c18847058ef6)) (q (w 0x297e147831094bb 0x1c8c3c9c7f50f25 0x32606482f294c3 0x20b2531ca6102c9) (w 0x28f2532c4c1098e 0x298c51f4a67867a 0x1bd44744a6380ce 0xcf446846f58dee))))))) (q (q (q (q (q (q (w 0x7dc0f588568def 0x1bc4377800091d3 0x1bc63b983e48ddf 0x1c8c39ec7f50e79) (w 0x29ae0f585ba94d3 0xb7c503ca070a15 0x16ea536c689022e 0x44c0b14a6f8b0e)) (q (w 0x1c86402872094e3 0x29d60af8a738eea 0x29de34483bb0649 0xc76192864b0639) (w 0xc9644c83411115 0xbfa53cc11110cd 0x1740b24a7b94aa 0x29fe16f832294fb))) (q (q (w 0x285a540c1fd036d 0x3644bf4a178d12 0x108c4d7886306ea 0x22140fb8a21115e) (w 0x13412184131236 0x284c35e884f0a82 0x22bc21189ac9507 0x1a2c209891b1442)) (q (w 0x15042f985f10486 0x27da4d6c04d0d7a 0x2a0a4fbc25d05d2 0x26b64278a13135a) (w 0x288628586570645 0x2882541c6570a15 0x1eb6344875b0f5a 0x1aa435783470dd5)))) (q (q (q (w 0x26b42f885b10d16 0x2a1e5398162950b 0xcf43574a8987ca 0x2a3606d81649517) (w 0xc8a547c23104d5 0x6c2548c7070eb6 0x26bc21a4a93830e 0x20405649af809a)) (q (w 0x2a5e32886c6952b 0x1d444098a9985fa 0x109c47b48138e02 0x2a144ef48f7935e) (w 0x15c2ac89ea935f 0x57c0b185c101b6 0x170426088ae93bf 0x1c0445c87c7084e))) (q (q (w 0xbf4327875114da 0x104c06c83830ea6 0x1702380c67905be 0x45c26087ad123e) (w 0x10b421188b9115e 0x104c380886311ee 0x1c0642785410486 0x1c1c38e87c513bd)) (q (w 0x45c26084e30f5a 0x108c45c88af14da 0x218c47b848f085a 0x104c380855d0aa6) (w 0x1c0642785410486 0x20443a8c60b0d85 0x193c2da87ad0e0e 0x22e45368a17022e))))) (q (q (q (q (w 0x7ac43188f7085a 0xf5c48d86790e02 0x90c2098895135e 0x16fa380c84f0a82) (w 0x58a383c507124e 0x1eb6520875394c2 0x17c434583410d5d 0x26b44e447018e02)) (q (w 0x99c17c47018e02 0x23de0338a8e9023 0x3ac48fc1870199 0x26be27482f1135b) (w 0x284c54287011109 0x33c51287d08e03 0x1d5c54c49c98b76 0x22124efc6791036))) (q (q (w 0x1a2c3578a138692 0x170250bc7010be2 0x1c4054492d925a 0x29861a186ae944b) (w 0x29b638085f10d16 0x1d6c542c81f0e6d 0x9e44e686a88eb7 0xbd4357804d04ba)) (q (w 0x17cc2f8868b085a 0x27365368a170e02 0xc9a54cc3bb10e9 0x2bc1018875023e) (w 0x287c0288065106e 0x1a24260825d054e 0x22e444a88af05be 0x150420982431236)))) (q (q (q (w 0x12745368a170e02 0x1aa40268435094e 0xc9e2f8868b139a 0x26da4e6c18b0361) (w 0xc9c35786a90696 0x1c042d885f10d16 0x281e3448a06864f 0x2812193c3271195)) (q (w 0x283417d4a6d8776 0x19e41bb81e5141b 0x2a76272851a9537 0x1b12179c2f313dd) (w 0x2a6a4f7c6130702 0x2a6e16f83bb0462 0x1f3c26187cd0b81 0xf944db8779115e))) (q (q (w 0x218c41b855d059e 0xddc2d881fb0406 0x41450347cd9146 0x2a7e20988b913b2) (w 0x32428889c70cdd 0x9e409881c903a2 0xbcc23384348193 0x2a7c09384df136e)) (q (w 0x13412180c913b2 0xb7c17a85b10be6 0xabc1588279112a 0x3240e987cc8193) (w 0x9744518a9b10ea 0x1a2c1a1834b112a 0x1af43808541009a 0x17c434586af064e)))))) (q (q (q (q (q (w 0xbce03f8a248193 0x272193c35f075d 0xd24357409d8562 0x3260648a168a23) (w 0x1aa22a0c3991499 0x3262f8868b0192 0x17ce1f1893d0639 0x13f2355c33d0d55)) (q (w 0x15d443147018802 0x26de4f9826c8f9b 0xf924ecc74104d1 0x139427c4a1794ea) (w 0xdf40f483e4949b 0x2a6e32385dc94eb 0x2a7e1a1812f0661 0xbfc550c6550bbd))) (q (q (w 0x20143ac87d71547 0x1d6640e88170efa 0x592552c2b1013d 0x2a9e033826d14d2) (w 0x17a2554c06704d9 0xb5c2a045e98ca6 0xc3a555c3fd07f2 0xa3436b86670512)) (q (w 0x2abe37286ac955b 0x2ac613a827707a9 0x52600280030291 0xec2559c6e512a9) (w 0x167428b43b186ba 0xba452e8a66956b 0x13ac2cc851694bb 0x4f4276851c956f)))) (q (q (q (w 0x1844164ab98d2a 0xe7c13d4abb80ce 0x203c3c0439f871e 0x8fc18747818f4e) (w 0xcca3d3c27705d6 0xc5a55ec04b009a 0xa440db4abf8452 0x2b0e32985ec9583)) (q (w 0x1aba3c6c78d087d 0x20143f84ac58c02 0x1f7e3ef8633158f 0x17aa564c2af04bd) (w 0x2af456447df8fbe 0x4dc28e83330662 0x5f400f8312957b 0xf2c1cf4acb81ea))) (q (q (w 0x174a566c3fd07fe 0x2b462bb8acf89a2 0x1b5a3ebc8050fad 0x1fd43f048058c12) (w 0xc44147823e8fc3 0x173256ac31315a7 0x1f7256bc5990ad2 0x1d44e847dd950a)) (q (w 0x187420985fe93a3 0x17c41994a858486 0x41419945f18a3a 0x1fd43ec4ad98486) (w 0x5ec00e81768fb3 0x243415383fc8feb 0x243256dc3990a82 0x2b761fc83ff05b2))))) (q (q (q (q (w 0xb5c15dc0930575 0xe642a08adb121a 0x104c2fd4adb95ba 0x2b8612b832e95bf) (w 0x1a6436389a71005 0x142446f87fe934f 0xf1c13d4ae38d32 0x2b9e20085e095cb)) (q (w 0x25da574c1890361 0x1042fd49778552 0xc5c175897695d7 0x13e24bbc3ff0622) (w 0x10042214aed81f2 0x2bc6262844295df 0x174a579c4e515d9 0x1bf40004af588fe))) (q (q (w 0x2bde2cc85188dfb 0xcca57cc0650885 0xb4c41b4afb84b6 0x2bfe169882e95fb) (w 0xcca1aec35d07a9 0xabe17488d1055e 0x2b821eac5d70bd5 0xabc1ae4b018d26)) (q (w 0x297c189435d91a2 0x200e563880291a3 0x297e00280030299 0x20aa55fc365157d) (w 0x171c0be4ac7843a 0x1dee3be877a9607 0x6da582c2a70659 0x175c2f64b078046)))) (q (q (q (w 0xd72585c4171613 0xba418882af0dfe 0x2c2e3428b0a86bb 0x255a586c095095d) (w 0xb4c41a4b0f8dca 0xfc02280a69623 0x2c5629588aa9627 0x13da58bc049065d)) (q (w 0xe4413d4b198ae6 0x2c141fe4b1b8742 0x8427c4b058796 0x3dc58fc17d163b) (w 0x105c2824b218cbe 0x2c9609781769647 0xf8a593c6811191 0x1e0a594c69d1312))) (q (q (w 0xfe24fec46113fa 0x5324bbc39d12ee 0x8fa595c2e905da 0x2cbe0118b2d8522) (w 0x2a92045c0250115 0x11404e4aa5808a 0x27634786f6808b 0x251a355c68f0d55)) (q (w 0xd1407846f78cea 0x251e19e8a5c81e3 0xbca52ec68f153d 0xd1c58742f3841e) (w 0x233e34288ce953f 0x29021d5c67b0755 0x47c53b4a418a62 0x2ab61d38aac94ef)))))))) (q (q (q (q (q (q (q (w 0x2b723acc67b0eb1 0x82456d4add8412 0x1bfe15786fe95b7 0x237dc6fb0001) (w 0x1be400046f38de6 0x6e381801a8003 0x9ca05dc70f0175 0x1d1413946f98e86)) (q (w 0x9ce3a482728e07 0x1182387c79908c1 0x1e7c23047438f36 0x1d263d084608e8b) (w 0x14ea230c7a308c1 0x1edc29d47998f6a 0x14ee3dc853a8f37 0x1caa32cc7fb0cb1))) (q (q (w 0x207c3cc472b903e 0x1e6e40a879a8f33 0x1c9232cc8150cb1 0x1f3c39647258f9e) (w 0x2ee3e780ba8e5b 0x1ca229dc7cf0a75 0x1df438647298efa 0x6e3be801a8e1b)) (q (w 0x1c3a37cc80d0df1 0x203c379470f901a 0x1c0e40787028de7 0x1cc23a1c80f0e85) (w 0x1ff43c147318ffa 0x1e0e3fe87868efb 0x9ca000c7e70001 0x1f9c3a242738fce)))) (q (q (q (w 0x1c2e3e1870a8e8b 0x1e2238ac7c30e29 0x1f0c3d547878f86 0x1e7e3e187c08f13) (w 0x1d2237dc7c30df5 0x1dbc39a47498f86 0x1da63b787688e6b 0x2af23b7c67b1361)) (q (w 0xc47547a18d2a 0x1eae1188aa28f47 0xf723dac98b07c9 0x1ede1dd88ff127a) (w 0xbea3dcc2310bc5 0x223e0c23112d6 0x13f43e1c4e9081a 0x21823e7c57309ee))) (q (q (w 0x27b23f3c37506ee 0x8bc3fdc2e305c2 0x8fa3fec2f905fa 0xc4c468880d803e) (w 0x25e43ea87c0901f 0x2a8417d47c18cf6 0x205c52287d7102b 0x8c430586c5103a)) (q (w 0x47c190481f8cf2 0x19dc4e948eb8776 0x186c14a86d892d7 0x274e24286651363) (w 0x2a8e47d84f709fa 0x259417e4abd8ae6 0x2c3e16f869b12cb 0x1ed2598c98907c1))))) (q (q (q (q (w 0x2cc434d4b3386ea 0x138c20c8a2e966b 0x1d2259bc5090a0e 0x225259cc5950b26) (w 0x262c4664b3b8776 0x26c64d886d49317 0x244c59ec4e90011 0x13d424289b0967f)) (q (w 0x1ede1ba87b69683 0x18e25a1c9890d39 0x200e26286991006 0x131c13789f30c71) (w 0x177a4f9c2d300c2 0x19345a2c7550fb2 0x8c433d881f05f6 0xb645724b478c16))) (q (q (w 0x2b961ff83f905ae 0x2c6c16b83cb07f9 0x100427d4b4995ca 0x207c3288b469697) (w 0x2d1e2988a0e903f 0x41428e4b4d83ee 0xaa415a80a6969f 0x2d4e013830e96a3)) (q (w 0x9ec3d3c7a705d6 0xffc1fc8aad0552 0x1dfc203497792ee 0x17743878233155b) (w 0x156426084b70bbe 0x1b3431c864d0d66 0x1f5447187f312d6 0x19dc1f287730eee)))) (q (q (q (w 0x6da5aac2d10c16 0x2d6618b8b57965e 0x238c2ef864d0d85 0x110a5adc6770faa) (w 0x291c2214b5d8982 0x2d7e149861a948f 0x1b5c36c830f0912 0x25ba5b0c65b0cc2)) (q (w 0x25be36e86d9051a 0x2d8e123824d13d9 0x8fa4bbc39d12ed 0xc440138b658526) (w 0x1b7436c8667061e 0xc425b4c55116cf 0x9ea3d3c2eb0f4e 0x2c25b5c2d905ae))) (q (q (w 0x8a4597826f00a2 0x12dc25e846096db 0x2dc633386da96df 0x20404183150c36) (w 0x14725b9c1b7165e 0x35c0b24b758cca 0x2de612583d496ef 0x252e2e0894b0c71)) (q (w 0x15545bdc58b0b75 0x1dac1c583c516fb 0x1be43818b6f0eca 0x9b21e2c3570e9a) (w 0x280a5bfc1630636 0x280e35b85a309d6 0x3325c0c7270ff1 0x61c17684ed0276)))))) (q (q (q (q (q (w 0x2dac41440e981d2 0x1d043938b7e9707 0x2e1602a86fc96ff 0x4241904b8780b6) (w 0x9143a686fd05ca 0x9b4119822d0492 0xb9c1904b8984de 0x2e225c6c1091717)) (q (w 0xcc25c3cb8d170e 0xce40a18b89879a 0x201a5c7c69505d2 0x2b640af4b918e7a) (w 0x15444c24ad984d2 0x21d25c9c5c10c72 0x28f25cac895079a 0x122430d4b978672))) (q (q (w 0x195c19044898dae 0x2e6e35c86d89733 0xe2c3b3c2730ecd 0x2dcc14b808a8717) (w 0x3fc36d81b709f6 0x2cbc18a4b9d8b02 0x2e7e2c080ff036e 0x2e862c080ff16e5)) (q (w 0x7d45d1c863106e 0x216a5d2c1d303d6 0x2e725d0c82f1742 0x1c4a5cecb9f0cce) (w 0x3fc27b47138002 0x13945d3c581173f 0x225d5c8631753 0xbb428d8bad8282)))) (q (q (q (w 0xa2411f4baf8cc2 0x2ebc18a8b6d1763 0x154420685bb0b0e 0x1d0427284f709f2) (w 0x2db6404892b1016 0x115c24382d90119 0x23c21480a9015e 0x2db407681010012)) (q (w 0x15445bd8b6e975f 0x33c06884f70dfa 0x2ebc43a810f02be 0x1c9c2728837115e) (w 0x654404892b1016 0x15402d806700a2 0x2dfc5d7c4b100c2 0x10a44ad4bb39016))) (q (q (w 0x161c28b84f7120e 0x16fc457865b0d9e 0x19c5d9894b1726 0x1fcc5d584e516fe) (w 0x202c404892b100e 0x20dc5b688ae8d9f 0x131c26084b1120f 0x21d4087816296db)) (q (w 0x2ece4058727175e 0x2db40678baf02c9 0x2db640587271766 0x11825d7c05b0df9) (w 0x15542ad849b170e 0x2db431b85c10b7e 0x2eac3a087630d9e 0x202449588070fe6))))) (q (q (q (q (w 0x82441b46cf9016 0x178a5d9c4c716db 0x1dfc307822d080e 0x34437d86ef0e96) (w 0x43c1df83c102be 0x1545d988750ce6 0x202c3938b7f00b6 0x1a0c35088010faa)) (q (w 0x2ece25e84c10a66 0x8245b78b7d10e9 0x131c5d98837170e 0x24ac40587410ec6) (w 0x14cc34186a11012 0x44c0848bae96fb 0x1184067815f02ca 0x15542ad849b0622))) (q (q (w 0x17042df866707ea 0x2df431b894b1726 0x24ac3f98bab0d9e 0x202c40488070e4e) (w 0x44e29986830d42 0x17742ef8233080d 0x33c56c46cf8ce6 0xce451e83110452)) (q (w 0x1a8431d86a29297 0x1a54174894a8c77 0x1a8408988948d43 0x18ec40587270e82) (w 0x68a089c533174a 0x155403e818501a2 0x1545b7870b0df6 0xde43a6874b00b6)))) (q (q (q (w 0xf941da83b916fe 0x1ca43bd88a307c6 0x215a03ec4bd098e 0x7f454c418583fa) (w 0x228c41b886307c6 0x202c3bd807d1746 0x1f626385330c76 0x3b4080895d0a39)) (q (w 0xef443a89070286 0xf9434a8379078a 0x228c44a88af07c6 0x1dec35e82f51746) (w 0x131c26084b11016 0x201c3f98b9300fa 0x14cc31d88091256 0x20aa0d1cba509ca))) (q (q (w 0xac2084185830a 0x10a414c825e8d43 0x147419b83c5084e 0xba40a183b306f2) (w 0x22bc1f183e50d2a 0x89443188a3112a 0x130403e81a31752 0x16c40a786ed1726)) (q (w 0x1dec5d286bd05ea 0x1fcc40588091256 0x1394299863b100e 0x92c2f6407d8226) (w 0x57a0d1c5d70227 0x1f445c4225969e 0xf16212845680fb 0x11a2351c57d126d))))))) (q (q (q (q (q (q (w 0x1ca62d2870b8b46 0x1bea03ec07d1191 0x176c31c490781a2 0x19c260844304de) (w 0x1dec1f288a29297 0xd94299863b1016 0x1f41ce83a911d2 0x924191407d9192)) (q (w 0x1fc03980b09533 0x2df60f5886295b3 0x2c25c3c33907ed 0x1fc0398469099a) (w 0x2e8e19c83309727 0x17025c3c3cd170d 0x2cbc0584ba5897a 0x13945ce8b7c9753))) (q (q (w 0xb4c0e981eb1742 0x19c0b14b9d80fa 0x2eae0a188689743 0x170420080cf13e9) (w 0x19c260844302ca 0x24082893893eb 0x33c076810102be 0x15442c388af09ee)) (q (w 0x2ebe27285c10b7e 0x139428b8427118d 0x2ed65bc88af1767 0x13dc21380cf0449) (w 0x15444578b79118e 0x13945da85870b76 0x1a445bc88c6844b 0x1a0c5d7862d044a)))) (q (q (q (w 0x18b616888a2844b 0x2ed610a81ff1049 0x9c07681450011 0xce418783110a36) (w 0x139444a869505d2 0x100433985e2976f 0xce418784f50452 0x16ec2a8889505d2)) (q (w 0x2ebc3178bb70b0e 0x27d440087d50c5a 0x20243ca892b09ca 0x14cc31d880b0e4e) (w 0x1c9c27289f5044a 0x1e543ff898f1016 0x14cc31d88091256 0x89603e8b9d1172))) (q (q (w 0x1f4112839d0c59 0x8960a0893880fb 0x1f446449398012 0x27d630585dc80fb) (w 0xd6c37c8765070d 0xd6c3a68b6e973b 0x1b3436185c10d66 0x2ebe37383fe86b7)) (q (w 0x2ede05381c30359 0x9ce1e182730ed9 0x126c2df476d86ae 0x2ee65b784610c6e) (w 0x193435989fd0d9d 0x2eee06784f693fb 0x2e763668b9d0d85 0x139427b80ff10c5))))) (q (q (q (q (w 0x121c0128410977b 0x3fc0db84fb177f 0x2e742a88bbc9783 0xb0c165860b03d6) (w 0x232c17a867305a2 0x14cc31d880111c6 0x2f162728b9e9787 0xd6c2a8855d1779)) (q (w 0xb0c16588cb0c16 0x2f0c339880111c6 0x14cc31d88091256 0xd6c31785c0977b) (w 0x2ef603e8bbc86b7 0x244bdc14112f5 0x178c02d84069787 0xf8c1c34bc784de))) (q (q (w 0x8b43118271054a 0x1f9436785d7178e 0x1c3c3a187690efe 0x154c2ae85b71772) (w 0x12f44fe896b0d86 0x252c31c8633096e 0x238c3ea877b0c16 0x202449587951002)) (q (w 0x201c3f9880b0e82 0x1462138c5330c76 0x1ad436343878b4a 0x232a3b4c3710d9f) (w 0x19cc17a8bbd04e2 0x7ac5ce494b80fa 0x19b427b435b86b6 0x8540db8b2f062a)))) (q (q (q (w 0x157442d80ff0736 0x20bc44c835b0aa2 0xb4c16882c30596 0x22dc138860b05ea) (w 0x2024471892b1296 0x14cc339863b1002 0x1f6464807d05ea 0xc5c18a82e906a5)) (q (w 0xd6e02d826a84e3 0x1e924a5c0170bc5 0x109c28b47a58e1e 0x1bf43c249fd8d22) (w 0x2ef600b8bb9880e 0x2f1e17483390621 0xaea5e4cba710c5 0x4f400442bb87a6))) (q (q (w 0xa6c18e4bcb828a 0xa7418f4bcd853a 0x2f4613f86cc979f 0x1b0a367c36b0d9d) (w 0x18542368bd39496 0x38e38980e297ab 0x17b2389c22904e1 0xa6c1ea4bd7806e)) (q (w 0x1f6440343d5853e 0x175c34f85df17b3 0x2f1a5edc6730cfe 0xd45eb4bdd873a) (w 0x2f7e393880a97af 0x101a5f0c69f02c6 0x175c2ee4be388da 0x252e119894a97cb)))))) (q (q (q (q (q (w 0x2f9e19c839d1479 0x2fa623984770bc5 0x28bc3de80d10ac5 0x1b625f5c79d0e8a) (w 0x18ea5f6c3150cce 0x139427d4bef97be 0x2c2633f8b0897e3 0x1b125f9c0670881)) (q (w 0x1b125fac61704fe 0xba45d14a4b9496 0x2fde25984409747 0x225fcc0b501c5) (w 0x19c0b24bfb8056 0xdac1db83e097fb 0x185c4ff8bf497ff 0x29c602a8a7097eb))) (q (q (w 0x2f42600c01504d5 0x16c1374bd18502 0x98c1914c038466 0x3016080800884c7) (w 0x301e391873d04d9 0x9ba604cb9104dd 0x2022605c16514d2 0x303e2218c0d8f2a)) (q (w 0x1462608c1ff0325 0x262431d4c13820a 0x8a42f1498987ca 0x305e1de83e2982b) (w 0x161260cc10f0645 0x20d260dc4f90906 0x1d2a60ec8230b02 0x9c215fc2bf0592)))) (q (q (q (w 0x110a60fc0ff0752 0x308e2df8c2193ca 0x275e1f189d704d9 0x241417680ed15a9) (w 0x10a40a2851c984b 0x279c2e04c278d2a 0x29ce539816493cf 0x2de2614c6b90db5)) (q (w 0x1e4c2214b798d0e 0x19343654c2b8e46 0x296c13546cb8bbe 0x296e2eb824b0bc2) (w 0x30b61cd80ff178d 0x10424fec4e513f9 0x30be27b84f90906 0x8fa618c00501da))) (q (q (w 0x28f619e8a3d128e 0x28f2619ca6904d5 0x266427c4c359562 0x1d8c3f1499989ee) (w 0x25164a28736986f 0x13d427c85511391 0x104c5a749c989ca 0x104c08287ac969f)) (q (w 0x1a3427285170a36 0x29a653481628f5b 0x28ac1994c3984da 0x275c3ba82430e42) (w 0x10046114a2b87c6 0x19c45749c99392 0x1f445787ad1847 0x13042c389c88f5b))))) (q (q (q (q (w 0x1eb661188af0f5a 0x22ba4e4c49d09b1 0x15023d6c7ad0a62 0x2b7456d8aab056e) (w 0x12fc2e042b78412 0x2b6e2ae85ba897f 0x594611c3350b7d 0x30f6219851c9877)) (q (w 0x8404a849d0151 0x1044234851700fe 0x25a4241856d0e52 0x1a3427280ff09f2) (w 0x308661085b8987f 0x23a44348c3f1055 0x77c0fb81d3187f 0x2c44114c4183ea))) (q (q (w 0xe6c1f880250042 0x120c18b84111392 0x301427c896917f6 0x139461883470866) (w 0x30140a0885087e3 0xe6c18b49c981fe 0x10442c2802b180b 0x13e44b484830a7a)) (q (w 0xfc428b851d1392 0x13944b18c310c0a 0x310437083470d1a 0x7ac0e9807d0b62) (w 0xfc63d681f503be 0x74c4aa8347187d 0xfc40fa81df03ee 0x11a21f8c07d0f5a)))) (q (q (q (w 0x1a1c08947ad8842 0x1f544718bd28227 0x16c45e486ea9393 0x28ec3114bc989ca) (w 0x92c1228b55096e 0x1fcc18e86390c66 0xf8c3b8877711c2 0x43c1dd82d10c16)) (q (w 0x1dc447083209477 0x18e452785bc97a7 0x1bf45b78636949f 0x17f40c181810c3a) (w 0x231c2c38427037e 0x92c1248c031766 0x1cec3f9831d0486 0x1dd43bb872b11c2))) (q (q (w 0xeec16883e30ee2 0x1a3444a88a3021e 0x2f2443a86a7067a 0x24125d9c07d07e2) (w 0x1acc3614bc989ca 0x10842d28516987f 0x152420487ac9883 0x33427c8a9d0a3a)) (q (w 0x139417680ed0276 0x3116036845a9887 0x22623c33d1129 0x2f240044c498276) (w 0x13944bd868d1886 0xacc12e4c438d1a 0x2eca12ec5fb0bea 0x2ece03e83f11886))))))))) (q (q (q (q (q (q (q (q (w 0x13946138c250011 0x2ecc625c8951792 0x92c2f94c4d87e2 0x2314627c3bb0be7) (w 0x313c4634c5190e6 0x228c627c2d110ea 0x314e272851d020a 0x2462ac0ed09f1)) (q (w 0x314c62bc429088e 0x139434686af0c02 0x2ecc6268c431792 0xc425d9c3f100fa) (w 0x43c6284b5396a6 0x139462b4c4d90e6 0x28ec43a4c519792 0x310c45182d1189a))) (q (q (w 0x1ab419e8601112a 0xfc43468bb30d52 0xd944024a3b80fa 0x2ecc62386ac900b) (w 0x313a623c07d0d1a 0x2a72626c875021e 0x1c2c272897b1892 0x1a8c5e48c4d1882)) (q (w 0x28ec62388a309ca 0xfc45d986a90c02 0x22385c07d0d1a 0x1e9c35d4a3b89da) (w 0x1aee4e385470a82 0x1f438583471895 0x12c42de49c787e2 0x100427a84570aa2)))) (q (q (q (w 0x1d843ea892b0bba 0x21d416e8c190eba 0x1aec0a0803d0cde 0x145c28e80090b0e) (w 0x92c2eb86770c16 0x232c6288c250d0e 0x2f2427285d9118e 0x1abc30086ad0dc2)) (q (w 0x1c2c4e3868d068e 0x29a35dc07d07e2 0x310c43a470b8512 0x1f41f886bb03be) (w 0xfc61e98ae080fb 0x1aee07f83a50621 0xc5203ec07d1171 0x21b24e3cb2f0cda))) (q (q (w 0x1d6c135486d821e 0x2ece250862895c3 0x310e1ce8b610d59 0x314428b4c478dc2) (w 0xb1460b4c4989ca 0x100c30a85dc858b 0xeec1904c178cee 0x104c28b4c4b821e)) (q (w 0x313e2428410989b 0x1a1c1dc824f063d 0x31462c885be849f 0x314e08783bb0639) (w 0x1926324864f134d 0x1f2432289870d31 0x11a2508c5bb1422 0x10d262bc5710aca))))) (q (q (q (q (w 0x144e02584a50a26 0x16fa62cc92b1011 0x174262dc1f50986 0x317e2d08c5d8996) (w 0x27a630c6df0d59 0x129421c4c638086 0x1d407a817c98cb 0x31a63478c6098cf)) (q (w 0x8fa635c57309f9 0x1a4c57d4c6d8056 0x31be3f9863695f7 0x24d2638c041086d) (w 0xfc57549358262 0xccc01f817895d7 0x16ec493850898e7 0x31d662c85be924f))) (q (q (w 0x9541964c778d32 0x31de2608c7698f3 0x72263dc07102f9 0x1b843564c7d8126) (w 0x4dc4c9851c98ff 0x320e26386389903 0x10da642c06f0011 0x5ea643c51b094a)) (q (w 0x1ac1018c89825a 0x5dc01e817c9917 0x5f41f98316991b 0x8fa647c0210056) (w 0x282c3664c91881a 0x324e27384fa9417 0x233a2f7c94d0bdd 0x3242fb48cf9586)))) (q (q (q (w 0x163c2df494d8bea 0x139428e4ac383ca 0x325e64884fc992b 0xba43478b170139) (w 0xe3c5b58a28813b 0x42c08a86fc871f 0x1e742308b37162f 0x175c33b89f49933)) (q (w 0x1ebe3d785ec93eb 0x13d264dc42708a9 0xe3c56e4c9d8802 0x327e4688c6c871f) (w 0x32861048b6b07ed 0x1b72651cc970625 0x8845a44ca58ae6 0x329e14580a69693))) (q (q (w 0x6ba654c5d70bbd 0x249a0e0c1c1038a 0x154c2c481c589c2 0xdec5e883e49957) (w 0x17241fa85ca97a3 0x142a656c59d0996 0x2f6434c4caf822e 0x32ce47087fe9963)) (q (w 0x13da65ac377103d 0x170265bc4f50052 0xbb45fd4cb983d6 0x57a65dc3170622) (w 0x32fe0f58cbd81b2 0x13ea660c1f702bd 0x1c9c5d04cc39976 0x28b60f18a2c998b)))))) (q (q (q (q (q (w 0x13f2663c6710d31 0x1772664c0fd081a 0x5d2665c69b17b2 0x132c2e54ccd80e2) (w 0xb541f14ccf8b3a 0x334e1a7817699a3 0x33561af839b0321 0xc4465d866d15d9)) (q (w 0x3366102817699af 0x1a6a66dc6910a39 0x337e3ea8cdd9002 0x24ca670c3a30db9) (w 0xe8c36c49338d22 0x3396606863a99c7 0x1b6a66fccdf0bc1 0x27643ed4ce78b02))) (q (q (w 0x33a652287da93b3 0x129628d84a50a39 0x26f2675c68d0a35 0xd2418849bd8406) (w 0x33be1a3831099db 0x288a678c34b12a9 0x1ce41374cf38c02 0x13dc24184f899eb)) (q (w 0x306e60d84f699ef 0xf8267cc2f50699 0x12c28d4bd397a6 0x121430d4cfb8a2e) (w 0x10be217851899fb 0x7941f14cff8282 0x139467d4d018776 0x1cb43b04d038d1a)))) (q (q (q (w 0x43c62583bb037e 0x96425486288e5b 0x1482625c5fb0bea 0x12428e4d058282) (w 0x14c403389e89a0f 0xb7c33c82fc9a13 0x19b436983109a17 0x3e4686caed09fa)) (q (w 0x344627286a29a1f 0x1394689c0f312e1 0x345e33286d89a2b 0x33ea68cc60919cd) (w 0x1b7268dc65b0cca 0x87c2e64af595ea 0x167c1124d1d8dc6 0x347e17a834e844b))) (q (q (w 0x1a72690c2df05f9 0xf82691c7251012 0x244a692c3bb03ba 0x13b40664d2789ca) (w 0x34a609580e505da 0x24ca695c4e909ed 0x2d0c1f24d2d89ca 0x34be341869e9687)) (q (w 0x5d2698c135085d 0x16842e54d33820a 0x34de37189609a6b 0x11fc27a86650da9) (w 0x1d422b4d3988f6 0x34f610385ae9a77 0x1dd269fc37b1431 0xb4431b4d418f22))))) (q (q (q (q (w 0x35161a586b09a87 0x25a26a3c4ed1265 0x346c2a74d4981e6 0x3536211845a9a97) (w 0x1464037849f08ad 0x1bc0ba4d4f826a 0x354e2c785ba9aa3 0x146a6aac4370a2d)) (q (w 0x339421f4d5789d6 0x3566037817a99cb 0x4cc6394d5b8266 0x3576336833098e7) (w 0xc4a6afc57309e9 0xa40bc4d6181f2 0x1046404d638042 0x16aa640c695007e))) (q (q (w 0x1a3c5304d6588ca 0x359e34a8a9c94c3 0x8ea6b4c73104a5 0x23cc1914d6b8522) (w 0x146c2198a3a9adb 0x6ba51dc6910a32 0x18a22bcc5790106 0x1a4c1974d6f855a)) (q (w 0x11dc29b84609ae3 0x182c65885dc9ae7 0x13345864cb18ce6 0x11040aa85be961b) (w 0xcf407f83129aeb 0x7dc4f14d7785d2 0x9ec1cb8c2893c7 0x132c26884689853)))) (q (q (q (w 0x35e6479832089a3 0x237c47081170d12 0x35f629285ba9af7 0x26a65ec1d51979) (w 0xcfc1968043025e 0x1fec17e4045808a 0x197c07384f88137 0x130c0f185be8ff7)) (q (w 0x24de2b889369aff 0x1bec54cc1211531 0xa143664d818e96 0x238c4bc838105f6) (w 0x9d413c83ae850b 0x360e248841e875f 0x279a6c2cd2302bd 0xcf44ab4d878982))) (q (q (w 0x362630585de92af 0x20026c5cbdf02c9 0x75c1f04d8d96b6 0x364603081649b1f) (w 0x349a6c9cc8102f5 0x1f842f54d958ae6 0x19b41894d978ebe 0x1a7432085089b33)) (q (w 0x1c6e38d8b6e9b37 0x367630483650db5 0x9763538c4b04b9 0x26226cfc5510b71) (w 0xd244aa4da185a2 0x36961a486ac9b47 0x369e35786611ac1 0x30926d4c4c30b81))))))) (q (q (q (q (q (q (w 0x79c0b24c2589d2 0x36b60ef8d529b57 0x26126d7c5250d39 0xa5c30d498586ca) (w 0xd0c634448b8916 0x36c633284fa98d3 0x31fa6d9c0cf0e01 0x127c2e94db58682)) (q (w 0x36e635b89b09b6f 0x31fa6ddc13f03a1 0x4ac6a34c7f8696 0x36f62c089689a8f) (w 0x2c6257ac57715e9 0x2efc27e4dbf89ca 0x27619e809c977f 0x2532675c4e519d5))) (q (q (w 0x1a4c1f8494d8d16 0x37063398d2e87e3 0x15e269cc47d1a71 0xd246d34579842e) (w 0x23ae34488ea9b4f 0x1eda3dcc67b0f71 0x14c462d47b783ae 0xb160f082c498b7)) (q (w 0x2c3a657c689195d 0x19043244b0f8d06 0x323e0148c8e8c93 0x1cb25a4c6e31691) (w 0x19d4599472d83ba 0x262e341898a9667 0x17c23d5c67b0f55 0x19dc52545f18d26)))) (q (q (q (w 0x2f5633b8bd49497 0x31da5fac27d17e9 0x1a246b64c778a5e 0x28463388a109adb) (w 0x16b2651c8d11945 0x17f22d4c5a908ce 0x30c22d6c5f90cba 0x19d458745f989d2)) (q (w 0x19761a28c8e8bfb 0x2fd2587c46f17a9 0x8c44b34bd58cee 0x30c62eb83aa97eb) (w 0x13ea483c0d7120d 0x1b74332829318da 0x3fc1d4896d17da 0x2084421496d8b02))) (q (q (w 0x2eac44348219576 0x323e24581b69757 0x25944be4dc38dba 0x2f5c4f649658cea) (w 0xbec14e8357016a 0x2814191826905fe 0xb7c3b18741148a 0xbea6e2c24b0d0e)) (q (w 0x29146e2826904fe 0x371612582df0e82 0xf54152894504d1 0xf565bc824b0d0e) (w 0x5c5eb80b50df5 0x238417f85e10646 0x1ce439b89790faa 0x1a1c2eb82df0cf6))))) (q (q (q (q (w 0xbfa4a2c24b0462 0xb7c5228dc5001a 0x1f6c31585de97af 0x9ac134862b97ae) (w 0x92c33d874b128a 0x8c416f83d50bae 0x19ec31543d596f2 0x92c135826916f2)) (q (w 0x8dc17f462b8bae 0x93402a826a928b 0x371e24286dc9b8b 0x19845768c9f1ac1) (w 0xd2407c86ad0cbe 0x238446f8d6c993f 0x372e26b85d29b93 0x3736271810b0a15))) (q (q (w 0x373e34284170a56 0x19ec17f8ce90bc1 0xd5c1ac831e9ba3 0x374e67b86a086b3) (w 0x3756260860b1415 0x141421e84df1695 0x20243ca87ff11be 0x376608b81609baf)) (q (w 0x5940b180b51779 0x377608585089bb7 0x2d1c6efcb5b0f8d 0x31642e04de18c16) (w 0x1efc2cb4de38d32 0x105c28547438e86 0x18342ee47bf8d0a 0x379632986410806)))) (q (q (q (w 0x379e08d82e70645 0x31ea6f4c2a30c45 0x2b4c6b04c7b81ea 0x87c0be4ad381f2) (w 0x37b62618de29bd7 0x37be43a858f1171 0x28426f8c6831129 0x1a0c4454a118aba)) (q (w 0x157441a4df38d02 0x303c34c4df59046 0x224434488b4981f 0x27fc4b54df39be6) (w 0x2b8a6fcc60b1bef 0x7bc4284ae38a4a 0x78c4114dfb904a 0x17320f1cdfb03b2))) (q (q (w 0x15ec36d4db79b6e 0xa6c15186369bf7 0x37fe3ea87aa9bfb 0x1462700c6eb0d59) (w 0x254a701c03d0082 0x17842ef84750c1e 0x1a442138ab69c0b 0x4442c98508956f)) (q (w 0x38263c5841e9c0f 0x382e26a84cf08d1 0x38362df846f0b75 0x1ef2707c4b312a5) (w 0x14f42d547458e8a 0x38461a189208f7b 0x18da384c6ef0e11 0x1a2c4634e138982)))))) (q (q (q (q (q (w 0xf941da82be9c2b 0x105421e4e1787c2 0x7c456d4e198966 0xc8c32a85ea95b7) (w 0x202c3ff8763131e 0x371e2418dc69c37 0x231a70ec23105fd 0x87c2e94e1f8cfe)) (q (w 0xa5c14a81b69c43 0x32c2a58190852b 0x64609b8d668197 0x152e38787bb0ac1) (w 0x1c5a2b0c34518cd 0x9e41d647178de6 0x16243ce427984ea 0x24f446647bb8b1a))) (q (q (w 0x13f2466c3bb0642 0x115a6b3c40d01ee 0x388e20684fd003a 0xb7c34481170641) (w 0x389e26085b89c4b 0x335a714c23104dd 0x13e266bc0f9191a 0x1e0c20f4e2b98da)) (q (w 0x10cc6824e2d8f3a 0x38be3308b529a0b 0x2e4634f8b9104d9 0x58a718c24b1409) (w 0x1e942644e3383b6 0x340c2728d548f4b 0x184c4a94d558d1a 0x38de125826c9c6b)))) (q (q (q (w 0x2b4a4ecc9d90bbd 0x3dc0be4e39920a 0x9bc4cd82fa9c77 0x19ec11882df1c7b) (w 0x372608b8dc89c7f 0x3822720c06715dd 0x195c6574e098dfa 0x5fc0e64e438646)) (q (w 0x33c2fe4e458b0e 0x392608d85089c8f 0x392e03b821b02f9 0x393609580e702f1) (w 0x226d7c6711b5d 0x2b4a05fc029017e 0x32ba569c2e90676 0x202c3b181171732))) (q (q (w 0x357a5ccc7ff11be 0x139465b4e4f89ca 0x13ea729c5731ca3 0xa1c2ef4e5595ce) (w 0xb8c5b14e578506 0x19c4eb4e5985c2 0x41419b49d783ee 0x105c4674e5b8766)) (q (w 0x1a63848068919f 0x13f2384c1f707c5 0x19cc34d4e5d81fe 0x3986330830e9cbf) (w 0x341a731c06704dd 0x263c467404d809a 0x18844a948cf91be 0x399617b83e49a0f))))) (q (q (q (q (w 0x8c4654899107a9 0x182c40f838106de 0x35d428349918cf2 0x35d629384c1082e) (w 0x13d2399c6fb0e65 0x3cc0bb4e678822 0x183c30689529cd3 0x29ce53983e49cd7)) (q (w 0xbea736c06b02f5 0x10da737c2310cf6 0x8c46c44047808e 0x16e26c4c6790bae) (w 0x30342204e718aa6 0xb8417d4c0d8d3a 0x2fe600b8bf89ce7 0x17b25eacbd513d9))) (q (q (w 0xb241374e7596c6 0x4e44d64e77845a 0x2c224d6c4e905e2 0x1702584c24d083a) (w 0x39e625d844308e6 0x110a73dc243065d 0x135c2e54e7d80ce 0x1d1c1248a2e9cff)) (q (w 0x3a0e16883de9d03 0x3a1635985370d85 0x2dba743c8f305fd 0x3a262dd85bf0aa6) (w 0x3a2e35a836f0d89 0xb361bd82cd07bd 0x1d2a535c55d14d5 0xc47214e8d858e)))) (q (q (q (w 0x18c2721c1170066 0x238c30886c308de 0x3a3e40387f31002 0x1ff2748c02102f9) (w 0x13f2749c2f90456 0x15ec6704e958042 0x203c0b94e978dc6 0x3a6e1678b329d33)) (q (w 0x23aa74ec1f11665 0x3a7e2c7811f11e6 0x28ba25fc559097d 0xa942f54ea18242) (w 0x2cc431d45eb8542 0x3a8e07b81789663 0xf7c502826105f5 0x3a963bd8763148a))) (q (q (w 0x397a753c2490df5 0x12e44a94ea98d06 0x175c5eb826a9d57 0x8447344bd78462) (w 0x33460fc8cd09cd3 0x3ab602a811502c1 0x107c019803904d9 0x126c24986369d5f)) (q (w 0x3ac60cc83de8937 0x94a105c20b0ba5 0x3ace135826f0536 0x9aa75ac06104dd) (w 0x1b8c5b34eb78072 0x1ad43624eb9873a 0x3aee0c481c88d6b 0xbe275ecb6314b1)))))))) (q (q (q (q (q (q (q (w 0xe2275fc23106ea 0x8d417c47678ece 0xe6c5ac4ec186e6 0x3b0e168826e96b3) (w 0x1d1a762c5e50c05 0x96c2fd4ec79ad2 0xf1c1e5827a9d93 0x3052765c331078f)) (q (w 0x2fb636e8bed0c12 0x9ba600c00d1801 0x209200ac00d002a 0x18c2766c207043a) (w 0x13a767c4910932 0x9fc1344ed1811e 0x9b415186349da7 0xe8c443426d8586))) (q (q (w 0xcfc0bb463590aa 0x1d1a76bc21f1dab 0x39ca76cc2cb0586 0xef43a34e7386de) (w 0x1cd412943b7876e 0x1cd620a841708c2 0x225276dc6510d85 0xc5a5eec88517ba)) (q (w 0x2f744654edd868a 0x3b7e35b846897bb 0x3ada770c20710a1 0xbc1354eb78066) (w 0x3ade75b850b006a 0x18e2771c58f10e5 0x8c6b54ee588ea 0x2dbc77284609ad7)))) (q (q (q (w 0x228c37188c09dcb 0x8ac1bf82f89dcf 0x3bae09980089dd3 0x107a5c5c11b1715) (w 0x66c1f04eed8496 0xb9476c4eef8342 0x18e414f86229de3 0x4bc0b9429f8c62)) (q (w 0x3bce42788951bde 0x3bd619c8345107d 0x5dc093c1270011 0x218c1cd8bc69def) (w 0x87c42e4ef9912a 0x4fc1964efb8422 0x3bfe16886389dfb 0x1b32780c3b90e95))) (q (q (w 0x208a55fcb5b157e 0x6160c2820903fe 0x1a6440088e3157d 0xe6c4314abf8c16) (w 0x24ee102893a9e07 0x1d2a782c65105f5 0x1b1a783c36706e6 0x10642854f099e0a)) (q (w 0x3b8442e4f0b8242 0x80c41149839306 0x83c4124ee183f6 0x178a770cee110a2) (w 0x24c0534f0d8c16 0x2040c4827a8127 0x3c3e1cb81b70362 0x3612788c20d10cd))))) (q (q (q (q (w 0x9ea789c11103aa 0x224a1e8c3d307a2 0x8d417d4eeb9dd6 0x281278bc3731e2b) (w 0x37a63118de90772 0x18da78cc4d508d1 0xb1c5944f1b8c42 0x2ba413d4f1d8772)) (q (w 0x3c444464ae9872e 0x4e409f80089e23 0x142c017843e8273 0x1e543ff88df0832) (w 0x1684234443f9012 0x5da790c59b1e3f 0xd72791c12f040e 0x3c9617488d11d96))) (q (q (w 0x32ba6d4c1f91b51 0x45c0af47af8f5e 0x3ca651787ba9e4f 0x11fc2e98d3d0b91) (w 0x26c436a846308ca 0x12dc20d87069a7b 0x77c4934f2b8b1a 0x38d63088e349e5b)) (q (w 0xffa797c1f5106d 0x163c7964f31851e 0x18e424a86329e5b 0xb1e16383e29e67) (w 0x58a3c6c78d195d 0x1e4c2204c2b9856 0x159c2bb8468995f 0x117424e84388aef)))) (q (q (q (w 0x10644f5443988b2 0x3cde52a815e9e6b 0x115a79cc2430645 0xa843b64f3b894e) (w 0x170279fc3231e7b 0x29ca7a0c1f5098e 0xb560f9806305aa 0x57a7a1c3d3066d)) (q (w 0x1a244474f4583ba 0x106c4f54f478d0a 0x1af449249eb883a 0x10d621a85fe9e93) (w 0x1d9a780c3b51e01 0x3d123b3c3570506 0x263c3154f458222 0xaa6154896e9e97))) (q (q (w 0x18243dc4f4d87f2 0x3d345664f4f8dba 0x2bc60328af09e9b 0x3d2a57cc4c315f1) (w 0x177c3ed87d30e82 0x186a3e9c5d70462 0x28bc76c4f4b95a2 0x3d4e3f98e129ea3)) (q (w 0x25ba51ac1f51469 0xb5c16c86b90912 0x3642244c3fb16d6 0x1cc476c4d9183ea) (w 0x2daa398ceb304de 0x82457283fd0722 0x3ba43fe4391879a 0xbe23feca4507fb)))))) (q (q (q (q (q (w 0x26143d54ee9948a 0x2cbc529498585f2 0x3d5e25b8bea9eab 0x2c127acc1050a11) (w 0x2a27adc205025e 0x166c1774f5d812a 0xc8a177c1d10392 0x365e321863f1b2e)) (q (w 0x3c4608b81111e21 0xff27afca5505f1 0x15bc36d4f618532 0xb8473a4f638d6e) (w 0x4bc0ba4e7585c6 0x3d9e67988ae9ecb 0x3da634783430d59 0x17227b5c7ef0c65))) (q (q (w 0x11a27b6c4cb0b42 0x6cc053818b012a 0x7f430d8081051a 0x2a415582da851b) (w 0x134c04186190162 0x3d72146c1fd051a 0x2ecc13d86290102 0x134c23442ab83fa)) (q (w 0xae41568625015e 0x198c35c894d0556 0x7f41468f630db6 0x12e42df428d8c02) (w 0xd0c097817a8557 0x1840f98c0a85b7 0x186637d8f068973 0x91452c875b1409)))) (q (q (q (w 0xd0c5924a058772 0x3d7602a8162964b 0x3dbe2e68ad11e41 0x5ea2bbcc5f0aee) (w 0x7dc5314f719342 0x3dce170895294c7 0x2c8a7bac47f1361 0x3dd436a4b238d0a)) (q (w 0x3d0e12b8f429eeb 0x29ce03381e914e5 0x1c727bbc8d91dfd 0x286c5ae4f799af6) (w 0x3dee00680151437 0x35a61de8d69076d 0x35a2683c61f1a0d 0x296413783730062))) (q (q (w 0x1dec3a083e507c6 0xf926b4c23105a2 0x7a44bf492f925e 0x3d0e3498f429efb) (w 0x26404b82b90869 0x10d63468c608573 0x34ba6f3c6891bcd 0x1a245c54d2f8cea)) (q (w 0x348633a8d209717 0x1a6a6d6c5271b59 0x13847034f7f8ce2 0x3e0633d89449c0f) (w 0x38627c1c52d1bb1 0x1a1c7184e198a46 0x27be33c89ee9c63 0x3c3278bc67b1e2d))))) (q (q (q (q (w 0x19dc3a84f0d8cee 0x3c2e3448f0a8ea3 0x233a142c6790509 0x1a245cc48cf8d0a) (w 0x365e3438d969733 0x2b8a15cc2b10571 0x19c44d34ae38d02 0x390e3448e42934f)) (q (w 0x18aa796c5271e59 0x106439a462b8462 0x2afe3398abe8e6b 0x360264cc52b1931) (w 0xc5b24d818d12 0x199c36d866d1986 0x3fc18b85810622 0x197c5a04b658752))) (q (q (w 0x1ab432d85730daa 0x1a046d74cc38dbe 0x1f4e33d87d29b5f 0x3752796c1111e59) (w 0x1b7c6794dd58cee 0x3e1e1a489209f0b 0x9a26ecc0671bb1 0x81c62f4f898e76)) (q (w 0x1adc2b38d3c9f17 0x263c39e862a9f1b 0x1a3c1a08c609f1f 0x196c33383369f23) (w 0x17b661b85ec9f27 0xed41dc837912a5 0x3e5e0f4815e9f2b 0x188a548ca910e39)))) (q (q (q (w 0x7dc41c4a399472 0x19545034f9983e2 0x1ebe08b86890f5e 0x281452c8ea71e0d) (w 0x2dce1d48b72940b 0x1e9a753ceb107c5 0x286c13747a7872a 0x360c3dd89289437)) (q (w 0x24a651786fd0f16 0x173a758c2010b9d 0x3d546fd44cf899e 0xea42bd8c8f036e) (w 0xba40978e989eab 0xd144bb4e998676 0x3e7672181629f37 0x1dd447088df0e42))) (q (q (w 0x186c6144f9f8ee2 0x30a62658d348c37 0x9ea5efcbdf02bd 0x218a5cdc9f11736) (w 0x198c36c4d3583d2 0x25e43ea89849f43 0x1aa446449858462 0x23bc0af4fa38d26)) (q (w 0x1ecc4bc8e8691df 0x3d140888d690e3e 0x16041468def10ea 0xdd4028883710c6) (w 0x8c460584b906ca 0x13fc168897f0cf6 0xa360fb83d70bca 0xb8c0858f3705fd))))))) (q (q (q (q (q (q (w 0x138c08588ee8f67 0x247e274891e91df 0x1bb26ffc9791bfd 0x22142d883d7051a) (w 0x8c4605428d9f46 0x3a1e45782d100ce 0x18746374fa383ee 0x59412185ad0e46)) (q (w 0x19c2608aa70826 0x3e8c43d82d114c6 0x2322146c1f7051a 0x3daa637c8c11f0a) (w 0x1b7c3544f6b9bfe 0x1a4c46488c11f47 0x1804743428d851a 0x221446481f71f4b))) (q (q (w 0x3b7e76f89b09f4f 0x15cc2e98db71a72 0x74c46086df1f53 0x181a743c6011d0e) (w 0x22147d38e8718de 0xc4129428d851a 0xdcc15087030e5e 0x25fc1f1825386ce)) (q (w 0xa344274c6f85a2 0x199464e428d912a 0x288c36f88c0993b 0x56c6374a238a4e) (w 0x1dcc39c8a5904de 0x15cc1688231130a 0x288c30088a70dbe 0x2324293852b0bca)))) (q (q (q (w 0x3e1443d415b851a 0x14ac0ad888310fe 0x56e427828d0a4e 0xa3607584e912e1) (w 0x4fc511c06d1da1 0x1aa2637c25b0856 0x56c34586011232 0x16fc2c487349d0f)) (q (w 0x1f443068a8f1482 0xb0c6ff873d0f26 0x302c38f87230e4e 0x19c260823102ca) (w 0x2d1a768c527112e 0x1c9c4c287d10aa2 0x3e9e03381650e3e 0x3acc08584050e65))) (q (q (w 0x1e3c756816116ba 0x19c293871f0e72 0x16047d5c9850e67 0x3eb644488550462) (w 0x1b842938fa7115d 0x32741d54ed19da2 0x18241b2865519ce 0x1f546ff82f905fe)) (q (w 0x8c42c0873312f2 0xeae44b88e90cf6 0x1cce43583911059 0x160460e839110a1) (w 0x8c43998fab0d7a 0x1b847d686e10682 0x77c0fa81eb0756 0x179474388851da2))))) (q (q (q (q (w 0x101473e43ab82b6 0x1cbc2e986f30962 0x58475981d30216 0x1ce43c78ead02ca) (w 0x19c11889850e3e 0x226c44b85730a56 0x1ab2397c6bd1216 0x261451847338682)) (q (w 0x22242b9852b00ce 0x21ba60ec733111a 0x79c0ea88310722 0x16041d18f4c9063) (w 0xd04661883110ba 0x3ea4446483183a6 0x1cbc60e81d31062 0x21fa397c6bd1216))) (q (q (w 0x20c643b88791f22 0xeac4858cf30e5e 0x1a2c0ad85e50d7a 0x1cbe19a815e8757) (w 0x30762c781110b7e 0x210264ec58119c1 0x1a2c1d5883f1b6a 0x130461d415b82b6)) (q (w 0x9c27e43ab80ce 0x56e0ad88c89877 0x44441989151b95 0x5940af88ab00c2) (w 0x21c25fec8bd17fa 0x22f437189151ede 0x8846e54915913e 0x4440ae80611066)))) (q (q (q (w 0x2ff429588ab122a 0x227c45e86e30ae6 0xfec16b896e922b 0x24544c2871e97fb) (w 0x19d44088b42922b 0x20464be880b148a 0x2fbe0338bef02c9 0x140628084bd1251)) (q (w 0x16ec2e0805b0216 0x24ac756816502be 0x18ec40588090e4e 0x14945f786810bca) (w 0x33864c288009253 0x3ace43c8e878c76 0x141427086fd16dd 0x3b462df84b71c12))) (q (q (w 0x3a1e44285251d0d 0x1c9446f88091b35 0x163c088815f0e3a 0x3a1a6cdc5250d02) (w 0x24a60ad89290aa2 0xd9431a8f611635 0x18ec2c08ce09d0f 0x7dc292887911d2)) (q (w 0x3d362c0886299c3 0x3a4a7b0cbfd106d 0x2c6c42982990cea 0x3ab47b083650746) (w 0x18ec4058727148a 0x3d3443a8525079a 0x7d40ef81d319c2 0x18d456e485383d6)))))) (q (q (q (q (q (w 0x221c1a888671052 0x77c0fa81eb10a6 0x56c34b892903ee 0x214e65b80088c6b) (w 0x1702494c5b10dd9 0x2212280c5bb0a02 0x1f544058a450f56 0x3386292863b1002)) (q (w 0x1a0451787bb1da1 0x24ac67084770a4a 0x18ec3ff88df1012 0x42c28085e50a4a) (w 0x3ab40b2815f00b6 0x202c40487271256 0x1a042f28bef0c76 0x282223bc15b0a4a))) (q (q (w 0x3c1c15f8b290542 0x21dc33a881106ce 0x24a634b89288a03 0x8c439882e105fd) (w 0x29143a086750bca 0x149431d880b19c3 0x96c2158a229d27 0x3a4e74988849447)) (q (w 0x3a4a768c2dd066d 0x202c3938ead02aa 0x56c23b85250c76 0x18343dd88f29d27) (w 0x28bc1188dff05fe 0x237c4058a451002 0x149433a863b0ffe 0x2ec72285089e9b)))) (q (q (q (w 0x20247a684e305c6 0x149431d87ff11be 0x1fc0044e458d02 0x4fc0bf81b3106e) (w 0x2cc27182e30176 0x16044428f4d1c8a 0xe8c749816100b6 0x3ab440481f503a6)) (q (w 0x149431d880b0e4e 0x18d423b8929079a 0x77c5be887502b6 0x3b4205dc89508ee) (w 0x2c6c17e83c704ae 0x5fe34983650742 0x1c5a0d9c57d08d1 0x2ec42744779d6e))) (q (q (w 0x15cc26b820a8177 0x230443a88af106e 0x21741ba88108417 0x18d62b985811136) (w 0x199c19883b31429 0x20441b286930db2 0x4141aa86351d66 0x202c39381650ef6)) (q (w 0x1a5c34086750d3a 0x3f400446358a5a 0x288c3e789af1137 0x21d4457883710c6) (w 0x3b9c40883750dda 0xbe2408c6810d2e 0x18440849298462 0x594088810517de))))) (q (q (q (q (w 0x19d434e880b0e4e 0x2ec31a852d0d02 0x140231ac88502b6 0x18d4443805b0df6) (w 0x5940af802f0216 0x18ec40587410e4e 0x14060ad86810a5a 0x38a231ac6970dd9)) (q (w 0x202c3a0881185a2 0x554296863b1146 0x26be442815b0a02 0x6da4cbc243132d) (w 0x382250ac07f01fa 0xb8c479850b092e 0x19d4722ce1d0cae 0x3ab43ff88df148a))) (q (q (w 0x26bc0b0805b00ce 0x1a0431d880b0e4e 0x3a4e0ad852d0bca 0x3c8428484df0d45) (w 0x135c43285cb0b0e 0x21ec4138f450ae6 0x184749887910fe 0x2ec4d7816100ce)) (q (w 0x1ffc46f880b0e4e 0x56c340852d0c76 0x1782280c50103a6 0xbfc3068655080e) (w 0x202c52282311bfe 0x2c5c3c288010faa 0x1c9c0b28bef00b6 0x19d4296863b1016)))) (q (q (q (w 0x338443f49af90fe 0x25bc12b8f9299c3 0x33824b7c3fb0db2 0x1c9c75689af02aa) (w 0x2ec296863b1016 0x16c722415582b6 0x17944d7c16100ce 0x21fc33a81551d5a)) (q (w 0x237c4058a450e4e 0x1a04296863b0ffe 0x25ba0aac15b0176 0x18246ff487f82fe) (w 0x21fc1e58b1b194a 0x19d43718573020a 0x1a042f28675135e 0xae243fc52d1d5a))) (q (q (w 0x3d0c33582ef0aee 0xf344b783a31636 0x13fc082811110ca 0xbbe37185730d26) (w 0x18443d8dcb104d 0x21fc177816100ce 0x200437185730a5a 0x237c4058a450e4e)) (q (w 0xbbe296863b0ffe 0x57c08880611049 0x74c106822102ca 0x202c393815505de) (w 0x14040ad852d0c76 0xbbe1eb8e8682ab 0xaa61fc82a907fd 0xaa40e98f1102bd)))))))))) (q (q (q (q (q (q (w 0x19d42b986e305de 0x21dc1a8888d1d5a 0x1c9c522850102aa 0x1a5c296863b1016) (w 0x2ee42780bb02b6 0x6ca0aac6810d35 0x1a8c234415b8ad6 0x2a32280c6650d6e)) (q (w 0x32bc39145778e4e 0x1b6c0128db0904f 0x80407e8c8f036e 0x396c1f048658ae6) (w 0xf8a43bc1e91f2e 0xecc1b483791d1a 0x7a43bd833710ee 0x21de3938f97020a))) (q (q (w 0x21fe1b483790e95 0xdb61b6837f0e95 0x2cdc2708de50f39 0x11ec208437f8a12) (w 0xb7c131896692df 0x221429681170d12 0x202c3b187271f06 0x98e05d852d0c76)) (q (w 0xf924d7c0eb1525 0x9f61b982f904fa 0x25e4546c67b1c39 0x2cde3458c609527) (w 0x1aba657cac5114d 0x23040fb868b1f4a 0xc641a688c9166e 0x32ba670c2630176)))) (q (q (q (w 0x32be34585270a56 0x3764549ca930e3d 0x2b1444b4de585be 0x2cdc6578ce11bca) (w 0xc641a688c90d16 0x232259bc2630176 0xb7c549426384c6 0x37644574caf8176)) (q (w 0x3e1405d8caf19c3 0x14ac4574caf84c6 0x32be1318f85195e 0x229a6f2cde50175) (w 0xa5c0534e1d99e6 0x24486808f052f 0x26bc5fe8a1507d6 0xe8c2c0838f193a))) (q (q (w 0x33cc55d885910d6 0x7ac0ef80510dc2 0xe3e0b0815f03a6 0xe3a55dc6e11ecd) (w 0x45c6f28e1d1526 0x98c37080bb05be 0x387205dccaf166e 0x32bc05d85270a56)) (q (w 0x221459b82630dc2 0xc8c01c89a28177 0x213a131c6890242 0x274c47d40bb8176) (w 0xe3e2c0897109fa 0x1f0247dc52d1629 0x1c0422149a386ca 0x100c79a47018962))))) (q (q (q (q (w 0x36c2221c4430882 0x6dc0448dfb0822 0xe5c5748865191e 0x106428643978402) (w 0xfc41cb405780ae 0xaa21cbc9710cda 0xf1c5fe48658432 0xe8c0db82950116)) (q (w 0x18ec2608c748117 0x274e08a8f5c852b 0x2c6412d813f1325 0x36c21cbc3970f9e) (w 0x86474b86d90116 0x22e2c083a30dc6 0x2192549c22b1b01 0x3c3a432c3a30dc6))) (q (q (w 0xe8c2c083f705ae 0x1b7c55e4ae98412 0x2cde732826e962b 0x1c8c392873d0ef2) (w 0x2b7c2854bfd82c6 0x2ff61688bfc95bf 0x117427b842b0f85 0x223e1c60108b6)) (q (w 0x19a42748c7595d6 0x1f0c27b84fd0042 0x223e1c68b0c02 0x19a427484451d92) (w 0x13f427b87c3081a 0x21d2222c6010d16 0x22521cbc581072e 0x22e43188c10116)))) (q (q (q (w 0x2192549c2df1525 0x218c2c088c106a2 0xe5c0ee8d68995f 0x228c4be880b06aa) (w 0x179444a88c9164e 0x218c46080bb019e 0x1f021cbc0bb01b2 0x13f43a08401140a)) (q (w 0x228c4be880b1002 0x281634485811192 0x390c37d8f071c2d 0x36c50283969ad3) (w 0x33c06c886301a6 0xc6465743978176 0x33c1cb808b8116 0xa7a1cbc0bb01b2))) (q (q (w 0x14245a387e51ae6 0x54c0ab86f30dfa 0x10045ae8e19087e 0x13044b884fd09be) (w 0x160406980db019e 0x24ac3ca87ff11be 0x25f440387f31012 0x199c1218d7082a7)) (q (w 0xbdc1d986d904d2 0xb444c4870906ca 0x16c437688c906aa 0x1dec2c088a303ee) (w 0x218c4be880b0e82 0x2ec4648b2701b2 0xee46b44355872e 0x225408b8e2502c6)))))) (q (q (q (w 0x36c45181f706aa 0x1dec1cb80bb01a6 0x237c40587270ec6 0x2c9c464897d0ffe) (w 0x95c31282ba86ab 0x20c787846916d6 0x21d441b818b0312 0x77c0fa81b1036e)) (q (w 0x25c20d8c3a303a6 0x7fc6478ce70cca 0x38b215dc3a30b02 0x38340b18033096e) (w 0x44470388db0b7e 0x6c415d88751bde 0x6c62c085e509fe 0x28d41a88ae9106d))) (q (q (w 0x389408b83b30e4e 0xaee4058763112a 0x98c2df84b71c11 0x21d46f781df11b6) (w 0x6c444a82df0576 0x237c495815306aa 0x1ffc40487630e4e 0x2c9c431897d1016)) (w 0x33c2f284ff1192 0x2ec06980db01b2 0x153872e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289377796),(10,162730942308357),(13,130868728892618215167950853),(34,62266801009150399167463567),(35,1035941177416278159),(38,1108003719927357575),(43,232759326963745262715002863623),(52,21761550277852453192908804),(62,99512312578073),(69,626472620400472470065418862620),(73,53199193144132843315757192),(77,6247269378149671555080554283057156),(78,1121500773102297223),(93,9335092931777203462164),(95,108312298430598),(100,1121523314164293729),(101,116010960257179),(113,1918587496001439842308),(116,968373436358566035),(120,869294244422164616),(137,1612345298024710199),(147,716156463525970052),(156,100615985488004),(164,963857191877664901),(169,5132063717805465761081902529683481),(170,206716307144791),(173,16980353230),(191,51180409859335620773749424401620049940),(194,725166955476254736),(200,122060220588185),(209,1612353544697462839),(217,139103053758670),(224,67405731727066671241920652),(226,2393564522011669845528404686012438),(241,711654512695975969),(261,9445872429226405380112),(274,1013428127148531847),(295,11437445232199360462895),(297,252559415383350816358554460169),(302,5213195836635504738329216022945974),(310,13578136763118928650248),(312,74960485212607560054669460),(313,2361467000100271521822),(316,864795044384989340),(318,96725429056282854917668884),(322,15385147558008279416877),(326,16979828883),(330,4464548966684519112736),(331,71635348845291430560776328),(335,13578452015094321250382),(340,77380587498735597725876384),(341,106389051217824415813468177),(343,9076626847213997645974),(347,9445602261634590695569),(348,609136323133382041685091147919),(351,222105711362097),(354,1441187618040832017),(355,1441187619047596064),(358,1441220604597878829),(362,26599061548923566243872785),(365,9187302795410767290504),(375,51180409765250968603684697892358094854),(377,7674552683927042113669),(380,1387141674136010772),(385,16712130646),(398,1396149973036613654),(402,9187442420738211446838),(403,9298023808193998979227),(406,855785096552431766),(410,2892057),(428,11437512783995016241190),(429,1333086382838718469),(430,74356022284786947610296468),(438,1819487788119474205),(447,59157582688695467490633905830528991236),(451,968387732626989206),(453,37478951172067865758367772),(455,140754468184212),(456,77380587377133459648798865),(463,106115557081245),(466,103915996954781),(469,29319919509897516413034516),(471,1135012671898681519),(472,9298023809294114586780),(475,1783461190794838047),(482,7674777890300112208007),(483,106115691372716),(488,105015642783903),(490,13208332659427186745388),(504,8523224525002509770911),(510,762606125262411078500037591046),(535,999917328668999815),(538,1139547610023649464),(540,70126184003803232857030790),(545,54500173461949623442028163988751187972),(546,9187519001181048725652),(560,224306412503116),(571,31242898168865332868237973420894652828585891610628),(580,77380587377136758519234705),(581,1941645),(589,202316515500080),(594,1108003719927685270),(604,26598766324443999086215185),(607,106390084249003342296252433),(615,77379554490089513927573649),(616,123709689569481),(640,139105066926281),(643,12617996333166656798742),(646,232759326963731751916120752136),(648,1121531562716209305),(649,122608969900183),(652,122060220711062),(655,1013428127551529110),(669,129661795582611912733114394),(672,106115557138606),(677,3542193746400837730332),(688,7416460411875863240837),(699,130869466838948955157495813),(700,8301958157414907936913),(724,123160269340830),(726,1071984270166769830),(756,13208400242012121096262),(757,13208400238163494690863),(758,11474406295234796896294),(759,13614228611633731125286),(760,576949881706115761722038304918),(761,31132238211059700178616342),(764,13423255699),(766,544968543952085012),(780,19647295310230786880356356),(781,9335043405376919011485),(789,1612451401232212021),(790,1572913),(794,141302278127737),(797,25233924184),(804,4612231004565740871740),(812,126035018231867610875183154),(814,9482513769128321556613),(848,112163609419941),(849,139102315454665),(853,1153058409375260853),(858,14020088509751603200059),(861,828761849185288349),(869,940942028867043206283848548388),(871,14020088509750529499195),(887,213856219611140),(888,1873533183140954144),(889,216055242866692),(890,218254735982601),(891,11363739315200122454036),(892,213858904293420),(893,222652312633348),(894,224851335888900),(895,74355727132377067642077332),(896,99140034717125716415684616),(897,216057927548972),(898,176478864670768),(899,240188780625143531241661005846),(900,11806353092076257017881),(901,52292129844532700460974216),(902,3547409),(903,213861052039244),(905,74960485212607559249330213),(906,3318037),(907,16321605477540953080250372),(909,153388382371921),(912,3449113),(914,3514649),(915,3547417),(916,122609976574111),(917,3383583),(918,292182261426435143713417281561),(919,13023797650400015990804),(920,89464274048512063294210054),(921,1153058410314866871),(922,222855504012178968679329153063),(925,3449129),(926,3481897),(928,3547433),(929,3542202753600092471326),(930,191870819483724),(931,217707194990636),(932,222657145061452),(933,222105241501740),(934,224854020571180),(936,208915598884956),(937,12138353934861957513224),(940,1715930835213123604),(941,2548009),(945,3547447),(947,37479061875055253954797596),(948,14020088509750529450013),(950,2361467001749538963486),(951,292766964685094950),(957,3547457),(958,3252549),(960,2761029),(961,3252551),(963,3318087),(964,3318097),(966,1785067471473855495499211239268360),(968,3449161),(969,3481929),(970,3514697),(972,124826092304153396034289690),(973,126035018123768025208995866),(974,217709342736460),(975,3318111),(976,69521167673649961752739993),(977,4422080338314117699579800034803847),(978,29017540449518823783596048),(979,139100771778741),(981,1603450799382765588),(982,981902929958609095),(983,255042247670922660952567758873),(984,3514711),(985,2352977417766600089743441606639635),(986,36574359997397222918848544),(987,26296534901074886576562205),(988,195720318058549),(989,1783478785128718412),(990,1008928926910234782),(991,103366958002694580072947734),(992,229252738285621),(993,9187519001181518635156),(998,15101304860),(999,1139534414272954502),(1001,59380540563509),(1002,3416421),(1003,3449189),(1004,3481957),(1006,2941225),(1007,35667370448773167937093670),(1008,3481959),(1011,1134992872366907445),(1017,3481969),(1018,828750302635278469),(1021,135802840621203),(1022,1072091135083756147224818647046),(1025,299617157098871720330024845329),(1026,1153060609605869629),(1030,11544076425),(1031,828761849185075337),(1032,162732083421192),(1033,126035128903311657187844116),(1034,107605761662528336062488612),(1039,8389099573),(1040,109961364504585),(1043,10367466530177341243400),(1048,76473745379874716437102644),(1065,120960373112966),(1074,9335065932172424052893),(1078,7895918079571503816727),(1083,589436190510778459326159524035976723898388),(1087,1819489987679600669),(1101,86321663197318),(1126,292173496529775496914805170198),(1127,124825391341390493196558374),(1128,828761849185280148),(1129,6383316631413488566420),(1130,905307647540011142),(1131,110511187443849),(1132,3023205),(1133,12618009843414641926169),(1134,7121289988699581522068),(1135,3383639),(1136,3383607),(1137,3416445),(1138,3121505),(1139,2535603292888878138225496202870816),(1140,864776896871931929),(1141,11437373174605322534943),(1142,544759509646406076895413289100),(1143,292182262275129476396125159443),(1144,74959046136860937992806449),(1145,12617996333166656643094),(1146,86321663099012),(1147,1333105625433161753),(1148,16846127252),(1149,1117002664724062233),(1150,11437512784544503603222),(1151,11437373172956055117855),(1152,87421443301508),(1153,115462211010693),(1154,115462211281029),(1155,1823973793681547270),(1156,93091568025196665124397081),(1157,1157562001754161216),(1158,106115691282591),(1159,7121271962204766388360),(1160,1612353545167495238),(1161,120960373399705),(1162,2854839792377774048421419159696743902971371540),(1163,2629941),(1164,141304224751680),(1165,141303955292224),(1166,201766424133708),(1167,6567757048903082606739),(1168,136904701452472),(1169,106389936675054051826204704),(1170,141295566651456),(1171,2393564522011669832017055712542742),(1172,169328817643540),(1173,3514721),(1174,11843246595068828188704),(1175,240188780625111997797261246496),(1176,7932955736791659724950),(1177,1040449725517078678),(1178,9076811512392851906713),(1179,123709152665801),(1180,8191322753158515671172),(1181,869283249036443676),(1182,2629943),(1183,84122639171612),(1184,1112492474403037332),(1185,120960038019220),(1186,11363716796102272516101),(1187,1121499673590669445),(1188,1139548159443697773),(1189,1603345246266236933),(1190,9187550532977523703905),(1191,10268876852),(1192,15200554017583478210592),(1193,3320765255823988736044),(1194,140754200223928),(1195,140754199961781),(1196,103366442524819),(1197,99515802632324),(1198,968384434159108228),(1199,206716307161176),(1200,9445872513898734166197),(1201,136904768676024),(1202,36574359871293684103659540),(1203,4464508412845046923284),(1204,14765711508),(1205,208915598884924),(1206,140754468380829),(1207,114912388489348),(1208,139102315061396),(1209,14832746653),(1210,1589806406750830624),(1211,9445872482560236757152),(1212,3416373),(1213,9076766473647195152519),(1214,1693419988264353845),(1215,292766964684947476),(1216,8117450201325408387220),(1217,725163659088871452),(1218,15385737618081358192660),(1219,3449209),(1220,4464508418343074922528),(1221,36574285980734597969993757),(1222,8301741982433502462088),(1223,3383655),(1224,68726389399605),(1225,950360688727212182),(1226,57429880105953286979477646),(1227,9076626847211916255271),(1228,119860861976724),(1229,2531625),(1230,9445746390018014355616),(1231,118207768879236),(1232,100615582834820),(1233,229260858523701),(1234,84122774044726),(1235,37783433413511579112767548),(1236,12147925126),(1237,292763114984939540),(1238,100615985537171),(1239,8117414157133750182035),(1240,1153060609606779084),(1241,112713432014996),(1242,83023128215684),(1243,202863116861448),(1244,84122639843460),(1245,10268876934),(1246,7416307274094698725521),(1247,175926223011872),(1248,7416419867933875028113),(1249,228702781145120),(1250,209461327659040),(1251,950362887616102541),(1252,15385147571206110281796),(1253,1441187618913255441),(1254,66499000599473590939918484),(1255,162732083298340),(1256,7416419867934143488133),(1257,10330573045875461005319),(1258,114859316620752905803571236),(1259,29319144643057582942240793),(1260,4280131067739663286308),(1261,109957673066583),(1262,202318528774192),(1263,15790975927630359339028),(1264,3578961117264337936404),(1265,711652310518341665),(1266,2892105),(1267,240188176162202194881391362056),(1268,240188780625112002195978715144),(1269,31133160660864922755940356),(1270,2140029502323630850052),(1271,1711436586065240109),(1272,139100905971886),(1273,486442088486084625),(1274,195721459195972),(1275,76471347307691621689229446),(1276,13023964333070359429180),(1277,11363716799950899028004),(1278,127008492937417),(1279,1603349095094517796),(1280,1121496924677243028),(1281,1139531116677685405),(1283,217903744076384856869003640854),(1284,162731278073894),(1285,2535588435190149223542019976560672),(1286,287221736446443471758726299680),(1287,12986944727638820331552),(1288,309521583406480148304480174109),(1289,136901614051380),(1290,8117414157133615865989),(1291,217897094172621145327458762772),(1292,14020088513050674954285),(1293,29319698081411889782620168),(1294,26599319839374894298349576),(1295,29319698081412990435115016),(1296,6937351642939786918200585111257110),(1297,69822882498108619129757831),(1298,62870046267194771252543621),(1299,869299744127836317),(1300,9445602261634255151261),(1301,334868425006228191834045071736448850534408),(1302,12986944728738331615249),(1303,218254266122244),(1304,15348087403687419478024),(1305,9445602263833211363488),(1306,10330613578821393367057),(1307,12101460469257547055129),(1308,4095636594410358423596),(1309,1040453574142902404),(1310,1121499673590669484),(1311,12101501009900731940872),(1312,1477234008990990361),(1313,66497856896837421320347788),(1314,3547445),(1315,240188176162202194881257144328),(1316,14020088509751603462227),(1317,14021128846213328175164),(1318,14430011540),(1319,32644576221334235246886944),(1320,32644576212324836968890400),(1321,1130506872711053460),(1322,2531609),(1323,11400484171913575432200),(1324,162732083421222),(1325,4280108533249321762824),(1326,9187334333253817720985),(1327,963870386419851397),(1328,136904768413849),(1329,29319698081412990435008532),(1330,109960827248721),(1331,1121499673590669476),(1332,10957762314144546209800),(1333,106390084249006641569308697),(1334,93696104744499372399837215),(1335,12987512183940916641824),(1336,10330573028283274960903),(1337,217899512208781867314793619476),(1338,11806479192864883712025),(1339,11437373174605322436639),(1340,6715326459403781218327),(1341,10367592616121956859924),(1342,84628054328761381772492805),(1343,11437512780696078565398),(1344,66497856770734981748236428),(1345,103367511405016790554009622),(1346,9076838540031285583911),(1347,11843206029682604687368),(1348,217897094172621145327458762760),(1349,1121531562716225717),(1350,169328347856916),(1351,162731277991944),(1352,10367601624420723245078),(1353,6287762396230307252567782931447812),(1354,62870636653085369849487502),(1355,14020088509750529458227),(1356,11437512798288398925831),(1357,1603346896071262276),(1358,135254830145686),(1359,1121520015226888373),(1360,1603345246266482724),(1361,140754468700308),(1362,113260906135695),(1363,26599061472350278420471828),(1364,1333105625097617433),(1365,77378373754333815486283921),(1366,1747438441694011396),(1367,1121531562246545592),(1368,105565935476894),(1369,1121520016703365304),(1370,9076811512392852299974),(1371,1040455223679312073),(1372,118210789040275),(1373,1139547610426122312),(1374,140754468741268),(1375,455616643811156765432854839384),(1376,66497856833789775383339156),(1377,106389051190802268360810527),(1378,1121531562649264312),(1379,8301899612818707578896),(1380,126456656355462),(1381,6789217068524942598277),(1382,77378373727311667630702749),(1383,9445746396615486808224),(1384,9445872500153832251552),(1385,100617461899396),(1386,828761849185075332),(1387,9445746396066401747101),(1388,62871559003799854209179781),(1389,106390084249006641569603613),(1390,9445602263833815277713),(1391,465547156414805228836759297808688550133782),(1392,170976608550920),(1393,36574286124868479891423254),(1394,77378373745326616365760657),(1395,1603389777024663588),(1397,9076843046387410083975),(1398,115461875736729),(1399,12101951369863938777096),(1400,1477229061188648977),(1401,118210654806169),(1402,9445872500153832145056),(1403,1013430327111630998),(1404,12101501009900731924497),(1405,8523224525002509566087),(1406,1179697),(1407,117657408553009),(1408,8523251547150365376687),(1409,77681785940469776760602760),(1410,77378373727311667563593878),(1411,66497856797758229383905413),(1412,1612355193965043719),(1413,1612345297286537254),(1414,71939277553794800009076881),(1415,1711563579859804237),(1416,138548129792049),(1417,6494006103054195196039),(1418,139104932864148),(1419,1842020078028251140),(1420,139103322128532),(1421,139101174472878),(1422,115458654150789),(1423,7748461261260646940805),(1424,1112490273768939653),(1425,103366958029716727928602697),(1426,9187302795410767290516),(1427,16643973207),(1428,299617157098781635692355518496),(1429,7896021713497137275014),(1430,11074117764),(1431,1351821),(1432,4464508418343209238560),(1433,36574359767707044047749149),(1434,36574359997397223053164576),(1435,792371088051610305247286829064),(1436,1824010081726464031),(1437,100059920719903),(1438,14161068164),(1439,990891434092576900),(1440,9445872513899875238098),(1441,299617157098781635692221300768),(1442,1391676063780454436),(1443,12986944727637813362713),(1444,9335065917328413089937),(1445,120960373129285),(1446,12986944727637813633049),(1447,1108003719926571031),(1448,7047444454062500708488),(1449,846777897163571333),(1450,563003284097826848),(1451,8117414159882596360340),(1452,66498041350778904472952980),(1453,1878069771338743844),(1454,12101501009900731924488),(1455,15906472101),(1456,9445872512247319167157),(1457,3800290512154428325892),(1458,139100570427549),(1459,9445872497403912192181),(1460,9445872479811457687645),(1461,106115355779217),(1462,106113677910032),(1463,224306882363473),(1464,1139540462862303411),(1465,76472675473257231524462737),(1466,1130538760830238870),(1467,84628054144112147782762501),(1468,196819964190775),(1469,106389051208818866430148639),(1470,85768416796697),(1471,1072082672713708317561820749832),(1472,3023129),(1473,7121280982050014674960),(1474,1841985992697913348),(1475,58337607596435821894566047),(1476,74356059178275094828146838),(1477,1396163717401862163),(1478,11437512784544503373843),(1479,968380035039142047),(1480,36574359997409866497179656),(1481,539803519761609985081052635269),(1482,106115690315806),(1483,869298094457921700),(1484,113944505517487427246546969),(1485,9445872497403442348204),(1486,63140865388218693927560816063139905564),(1487,120960373399709),(1488,10330573038178879610902),(1489,9076667383459068944534),(1490,12986944727638820364320),(1491,139102315258013),(1492,7674638258918038577288),(1493,7932964725840985636894),(1494,968361341193699460),(1495,623996741465658408674394505376),(1496,11879620740),(1497,16040730798),(1498,869283249304879120),(1499,31240428001224638872843214172353298568),(1500,2804229396311381688324),(1501,14765670421),(1502,2804229396311583113222),(1503,120959702040717),(1504,66498668612138854335643805),(1505,74356870952117822689525892),(1506,120960708944029),(1507,869298094457921684),(1508,118210990350469),(1509,118209782145156),(1510,1396146124343336982),(1511,93696104699460627078701094),(1512,940931148534666665823371108384),(1513,292173496603584993957834391574),(1514,7708197100476677857827067399290884),(1515,1072164283802989793195147567142),(1516,3088741),(1517,544994935452663844),(1518,869276100264902708),(1519,13909241365938074468372),(1520,299617157098781617547930419208),(1521,1459210814321369092),(1522,1603345246266908740),(1523,1139516820879220900),(1524,1603345245260062756),(1525,2515249074903823188992562502352900),(1526,7221171720672784290419942993330244),(1527,4464508422739242197012),(1528,120960709066900),(1529,12101460473106039095321),(1530,544983937114873876),(1531,99135496273110094796341256),(1532,2545884884747247853574),(1533,108312969494662),(1534,217897093914294666852995080200),(1535,11806479192865621934111),(1536,162730271219717),(1537,162730942341125),(1538,7121271974300132548756),(1539,154484605239304),(1540,207261163356168),(1541,26598139081100098409758728),(1542,299617157098781643939431104520),(1543,299617157098781643939431088136),(1544,65893578449967793822720146),(1545,122060220710935),(1546,1603372184838701124),(1547,1603350193397932105),(1548,93696104699460626340372505),(1549,9298167939327006572692),(1550,240186967199489069562191880212),(1551,76473708540476500502356120),(1552,240188780772721987431166410760),(1553,10367507070271575687200),(1554,110513268105363),(1555,968389382095954055),(1556,8302025738900263403679),(1557,217901628124150118095859662856),(1558,106115154485405),(1559,115462143901828),(1560,195719982514229),(1561,154483934134280),(1562,75262716681025865796460702),(1563,2941239),(1564,26598139090107297664516104),(1565,120959433744517),(1566,9076838533990616055943),(1567,14020088509751603462235),(1568,9076766473647598149791),(1569,9445872513347166339253),(1570,8560226109437932347527),(1571,1139547607875911861),(1572,9076847545038497456309),(1573,74357498236005669179801735),(1574,1108007568553951303),(1575,130305551278212),(1576,106389051190798420002734111),(1577,11437274089914821238809),(1578,115461875736723),(1579,15101305038),(1580,3088737),(1581,12986944728737324933137),(1582,9445746397715132653728),(1583,9445746389468392456351),(1584,1139547611433017528),(1585,927837191354376335),(1586,1035950524204638342),(1587,7416419879479216906373),(1588,1139547610023387289),(1589,139103322013844),(1590,13221855397),(1591,8523301086194899755143),(1592,1035941177416278153),(1593,74355727132375417971966087),(1594,74357498236005664011919492),(1595,36574359997414817386799136),(1596,7010591510958125006983),(1597,6789217058628868120709),(1598,57430433512784046031290513),(1599,1139547611432755353),(1600,7932928714642126086279),(1601,1657384043010195473),(1602,905307647540011140),(1603,609136020496080754009288392838),(1604,6789122482486937452679),(1605,828749752879423623),(1606,828750302635262087),(1607,8744747586221180690580),(1608,110514140446885),(1609,120960977502356),(1610,135254360244374),(1611,990902430484177044),(1612,56826890376898315890425389822840610820),(1613,8560329699926614810820),(1614,1153060608667033757),(1615,140754199945369),(1616,58337681405932864185557137),(1617,8117472717124522098836),(1618,1153060608667295932),(1619,57128128270896396512624776),(1620,1603345246266908708),(1621,309520676712101926535528972310),(1622,68010194889103056108527801),(1624,4612231018860063162436),(1625,3088695),(1626,8389140533),(1627,14765670533),(1628,106389051208817216625811481),(1629,7268863942938726662278),(1630,84628054238688839737745430),(1631,84628386437720248095547414),(1632,84628386437726844896854036),(1633,139104932864184),(1634,15975276724734002405398),(1635,1693422187489181784),(1636,120959769223301),(1637,4464643554372664180804),(1638,5903647236803349586053),(1639,8302025743298712903840),(1640,1441205211435089937),(1641,614076294640315697284754096276),(1642,8043649714781443809426),(1643,846777897163423897),(1644,7121271962204766388372),(1645,1040449725517054102),(1646,228706539716724),(1647,4464643554371992846372),(1648,84632186467018125705682964),(1649,9445872513898734166173),(1650,4464508422741792686088),(1651,1139548160517439645),(1652,2924853),(1653,136904097587350),(1654,9187325324955051303060),(1655,9187347846801680384148),(1656,1153058408234492057),(1657,140754200355017),(1658,228701640097800),(1659,14094540948),(1660,864792845495762997),(1661,1108007568553951367),(1662,15906414764),(1663,999917328669073543),(1664,11806353092075787255839),(1665,136904097587335),(1666,74357461301979076927676551),(1667,4095641104608263618604),(1668,29319919473868721944264729),(1669,11363757332347545362452),(1670,77682818845547915690320020),(1671,9482765972356923302041),(1672,139102650998985),(1673,139102315061401),(1674,139102650605721),(1675,1153060607593439420),(1676,1139548157295960173),(1677,138003609215111),(1678,9335065933273747693721),(1679,1116998273120780341),(1680,11363739317949035880468),(1681,1265578023664386136),(1682,11806208974138932191257),(1683,120960708944025),(1684,968373436022988947),(1685,14765162643),(1686,127008023060630),(1687,1693419986250817589),(1688,999917328669024391),(1689,720660062952030231),(1690,85766269313049),(1691,9335178524913699397813),(1692,140754468610253),(1693,7674750867053080682629),(1694,77380587633861180880765081),(1695,14020088513050674995245),(1696,2695489),(1697,202317522141249),(1698,1153058409375342745),(1699,1040449724912705683),(1700,120960708747417),(1701,67103500542410881387151495),(1702,8560329696078257004680),(1703,64987400661665223802036359),(1704,7416311777694326096007),(1705,106389051208817217095598111),(1706,9187514498681872695496),(1707,1108007568822427798),(1708,7416419867933875028103),(1709,7416419880578728534151),(1710,9076748448252428738710),(1711,139103322128580),(1712,828761849185206425),(1713,887310291930628229),(1714,1008928925903593630),(1715,120959769190533),(1717,12080947341),(1718,846844682090604492249092112406),(1719,16040706225),(1722,7140255030607976863917086687698969),(1723,1121496924677243037),(1724,6937351642940008283642415571984406),(1725,124825059259460919809728537),(1726,106389936675054052161806368),(1727,106389051217824415410806801),(1729,12027736547755672788998),(1730,299617157098781617547930419220),(1731,29319845722921224125022216),(1732,195721459195957),(1733,13909241365938074451976),(1734,1697925786243924004),(1735,11806208975238779363357),(1736,10330613578821393350673),(1737,64986552030352146263359623),(1738,1139534415212748953),(1739,4317033565835585962006),(1740,950360688592978068),(1741,36573585103523594035732500),(1742,1139548159443050557),(1743,12987503176741796118608),(1744,544983937786019872),(1745,1153058408234393753),(1746,1153058410314768537),(1747,1121523862712123545),(1748,106389051208817216156344337),(1749,84628054130599149541924872),(1750,12986944727638752878617),(1751,1693422187489009751),(1753,14764515349),(1754,1139547611432755383),(1755,1153045214430617760),(1756,1153060607593504972),(1757,67102393575606632236302471),(1758,139102650605716),(1759,139103322169492),(1760,206716306915383),(1761,77380587498732847067537556),(1762,1333122116966621191),(1763,1153060606586691772),(1764,124825059259460919339827225),(1765,9445746396615218036881),(1766,103367511405016790553796627),(1767,12618036865012607426579),(1768,3615868112362147184660),(1769,945865886132379796),(1770,37782510945687010491727904),(1771,62644331797942882286620619500518187078),(1772,84628054391834318557356052),(1773,5679292589441629160224149253193734),(1774,846786653651262990050518048787),(1775,1589839395187032100),(1776,37782510945678761671262233),(1777,299617157098822182934153920544),(1779,1396163716931960851),(1780,7424129473428275626161102909792309),(1781,8301904129062719357064),(1782,2454463750953551322596588447334417),(1783,117658348167263),(1784,12214804599),(1785,136353804632183),(1786,9297861653862831333392),(1787,114861087508183985141809188),(1788,14021128846213864980516),(1790,202315508604967),(1791,229255422582804),(1792,9298280544711793443000),(1793,122060220211335),(1794,881448370435926785272624562212),(1795,103367511418528140332621849),(1796,30830486416546749686530052),(1797,123709689569425),(1798,12986944728738331992096),(1799,240187571441019956135555612716),(1800,1121523314298642585),(1801,1657385142522028080),(1802,16712130662),(1803,14906410399176231149600),(1804,12101501009351378804804),(1805,113945612425732782721122326),(1807,15436030071),(1808,9445746396615688069273),(1809,990906280721301637),(1810,11437373172956055117849),(1811,12986944728738600517705),(1812,162731278073864),(1813,115460264992916),(1815,1112492474403037317),(1816,1396172513494884405),(1817,84628054139606348930883592),(1818,4612176960270029504558),(1819,1333122118241878024),(1820,7748537835650331066521),(1821,828750302635163781),(1822,35061062616831362475524104),(1823,270246217769156616),(1824,12101951369863938777113),(1825,846844681869239042170750574599),(1827,671102868958666805),(1828,846786653651262990050518294547),(1829,7416460413524660879505),(1830,968375085223272584),(1831,139103322169540),(1832,14765711493),(1833,139103322169477),(1834,107602515458931722145251364),(1835,1603345245595476013),(1836,3800267998004917886980),(1838,120959433875613),(1839,25233924214),(1840,1112492474403037348),(1841,1333105625097601049),(1843,990907380434272388),(1844,869295893689606294),(1845,490941842641600558),(1846,6789122479188201316487),(1847,169328817643570),(1848,106390084249006641771118672),(1849,11363757363134139375652),(1850,7261394823090025093714254871494660),(1851,162732083355656),(1852,871608923153180822524267855880),(1853,9076653869361651925031),(1854,12101460473106039078937),(1855,8302034753246343725201),(1856,17531453733450005816164356),(1857,175926223028284),(1858,14020088509751603486811),(1860,123323420671523353388580896),(1861,14020088509751603191861),(1863,13909408048608418054221),(1864,7268845915344198598789),(1866,120956212289669),(1867,1139540463197888669),(1868,6752323570481851736212),(1869,36574359767707042973982737),(1870,36574359911828829529047069),(1871,846844682201284956692020650015),(1872,14647106637931078631428),(1873,828746454143139973),(1874,8782575547291691768124030245576754),(1875,11806208975237974040597),(1876,25233924151),(1877,240187571441019947888413081617),(1878,10330573045874991202311),(1879,98538375230493961570803760),(1880,77379554490089513994674333),(1882,1333091880396857361),(1883,846840451735679556586851041287),(1884,9335065932172424052917),(1885,57430876234641815261855886),(1886,732891635495138166942170497028),(1887,1387144422915022868),(1888,1387144422915153940),(1889,162732083281928),(1890,16644907111),(1891,30829748465705265861550086),(1892,74357498236005667501957255),(1893,74356059178275094828253334),(1894,1013398437112299536),(1895,202317387915335),(1897,1333099027826524196),(1898,7121267459154894831764),(1899,8301904128512963559572),(1900,26575585329),(1901,14020088509751603462195),(1902,7121289988698641997972),(1903,1153060607593398476),(1904,725163654659670032),(1905,9297870650066969813079),(1906,123324010841229073163264048),(1907,141304223498304),(1908,1950091627557322772),(1909,76167972019532010070442038),(1910,98530332314965985953374214),(1911,11806335077677747380245),(1912,217706993705009),(1913,4340891265478408124039741680566296),(1914,869296445055221784),(1915,55616491376532992417644676),(1916,869294243817373724),(1917,869283249036984348),(1918,7010591510957521100935),(1919,202317387923521),(1920,1819489987813892140),(1921,106115557138460),(1922,11363748355934951743524),(1923,1819489987679658030),(1924,940927521757207821935511511076),(1925,103366404595866019775832071),(1926,195721458909220),(1928,58337386136381010359820311),(1929,2454463750953219258653924504313876),(1930,11363716799950764785709),(1931,1387144422915194925),(1932,1013429776953229457),(1933,1657381293090275375),(1934,299617157098781635691885748256),(1935,1013432526336262303),(1937,8301863596116719902868),(1938,9076626847213997441172),(1939,84628054391824421409202196),(1940,29319956398883712532529156),(1941,31133418919791602167971862),(1942,35666890761360860283920409),(1943,79171347030041),(1944,77378373727307819138719904),(1945,202317387915312),(1947,11400484171913575448596),(1948,11437733491712570310678),(1949,7674777890300112265352),(1950,2361467001749404704798),(1951,51509978319474088833070657420919029782),(1952,12986944727638819938321),(1953,8523220018653901873302),(1954,84628054391829918900232212),(1955,126456051982423),(1956,141304223694912),(1957,77380587575314384449536160),(1959,107603843818199400460091445),(1960,261235717630377988),(1961,1914090321282146352),(1962,9335065910729732497556),(1963,20605001558681801368777019863320281092),(1964,103368729025237493704482898),(1965,77378373727311667563585689),(1967,1265544484197007380),(1969,1139540462795194525),(1970,6752228994339518447752),(1971,140754200354888),(1972,140754199961753),(1973,495455336195817492),(1974,9445746396615621025951),(1976,6789226065828122787972),(1977,27203708975707367282163756),(1978,1153060609606779089),(1979,196270073970753),(1980,84930507212178157044424729),(1981,29319698081411889782497285),(1982,2398346974698888437780),(1983,206716575621238),(1984,1387137825643855877),(1985,84629271876933285769805832),(1986,1139547610426384585),(1987,1121523314298626201),(1988,231450419183652),(1989,9445746389468392448153),(1990,9445872500154771882137),(1991,1914256897696260149),(1992,1139547610023469239),(1993,1130507972356915350),(1994,222852783929048802569090424861),(1995,84628054292730935486103572),(1996,702645111263600673),(1997,9445872482560035258521),(1998,56830785060055307162294835659067801607),(1999,794784104799226842725912592391),(2000,1153060608063275196),(2001,1139547611433074913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743081,get4 s2743081 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743081 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ff20d8c2a10c31 0x45c53c426380ce 0x38340198f568577 0x381c6d681630b7e) (w 0x77c2c7835591b6 0x77c1aa43978222 0x13fc6f788750222 0x54c29688c886ab)) (q (w 0x1dec3a08b3682a7 0x290428185be887f 0x98c21f87970fa2 0x19c26081f705a2) (w 0x7fc1a082a884c7 0x98c48d88a30746 0x22bc58a88c10d7a 0x3644318581088a))) (q (q (w 0x281605d8153019e 0x29e62df8cc50fa1 0x77c08884ff1bde 0x22bc50284c110ea) (w 0x54c58a88c1088a 0x3644318581019e 0x7fc6e144458176 0x1af448d88a30746)) (q (w 0x2b144574a058b02 0x28141eb8263069a 0x54c58a88c10d16 0x2ec06c8863019e) (w 0x24ac1aa4a05888a 0x18e21aac7250f62 0x15c3048a2f1db2 0x228c55d8c9d0982)))) (q (q (q (w 0x389447583bf1236 0x77c1aa87610fee 0xb7c5028def10ea 0x111444a8689022e) (w 0x1af427f88c110c6 0x2c5406980db01b2 0x15e05d80cf02a6 0x15c2938b151181)) (q (w 0x15e05d80cf02a6 0x8405440bb910a 0x13842844153804a 0x1bbc38880de86ab) (w 0x11162718e4881bf 0x213a388c0171ef5 0xb4474e40bb8176 0x1304168892e8ec3))) (q (q (w 0x1fde2008d5e8f63 0xa941fe802d0011 0x12c41688d4307be 0x39c06785870b96) (w 0x19d41ba857301ee 0x8bc38b492f83a6 0x24bc47985050832 0x1dec18c814f03ae)) (q (w 0x201c3f987ff11be 0xbf4171865705f2 0x19d434e880b148a 0x2cca38bc375019e) (w 0x232438b892f85a2 0x1c5e0798863164e 0x1a744058a451251 0x20ca494c3750cea))))) (q (q (q (q (w 0x75c0f688711446 0x268400488ab12fe 0x1c5c43183751252 0x39c07b80f31182) (w 0x1c5e59380bb019e 0x11a451284ab0b95 0x13f420780251c16 0x2baa419c4f709ce)) (q (w 0x4cc0ba8a058c0e 0x23b2511c43b0d26 0x289601280211eca 0x28943348a231679) (w 0x13a427388630426 0x28962b984fd09ee 0x5d4082832b15bd 0x24ba55dc69302fa))) (q (q (w 0x181c55d492f83a6 0x24bc51180090042 0x19d434e87ff11be 0x13a426f84fd164e) (w 0x2894464843b0cd2 0x2ec460857309ee 0x12b42344a258e2e 0x2aee12d85ff009e)) (q (w 0x24037842b0812 0x2042562c69310b2 0x2b14109817500a2 0x139c274866918d6) (w 0x263442c4ac59632 0x15cc5628d670042 0x359c457498d98d6 0x2634562c1330012)))) (q (q (q (w 0x19d434e880b0e82 0x2c642748573164e 0x2b7e38b80bb144a 0x84c3e781331aa1) (w 0x2ec56f885f1156 0x3a9a56fca250e2e 0x96c19b83b305a2 0x19b434980091252)) (q (w 0x1a74405877b09d2 0x24bc0ba49298cea 0x2ec56289290042 0x13a46358573164e) (w 0x12b402749299632 0x1bc0998aba809f 0x22ac3e7842b0812 0x19a42738adf1252))) (q (q (w 0x1c5c3498b1918d6 0x12b646080bb144a 0xcfc5828b1b0551 0x5fc15447178dc6) (w 0x5fe77388a3067e 0x13e218804f0bfd 0x202c52280cf02fd 0x24a62b986750d3a)) (q (w 0x20ac4c987f715e1 0x24a410e821f02de 0x2412d88090f2a 0x39c07b86750d3a) (w 0x227c10f87168fef 0x2ea38bc5730fee 0x5fe33a857302fe 0x5bc19982dd1519)))))) (q (q (q (q (q (w 0x2914004825b02fe 0x1a4c33a869d1016 0x2ec07380f7019e 0x1fde19f817a82ff) (w 0x227c004806f043e 0x268438b817f1156 0x12b459380e701ee 0x2b1c511417f8176)) (q (w 0x1a4c639833f15e2 0x874578882a8e2f 0x846b18175067e 0x19a433687170012) (w 0x31ac2008b1909d2 0x102402784688e2f 0x31cc19f889700de 0x225a027c69304b6))) (q (q (w 0x246b38d63067e 0x20243ca8717009e 0x31ac2b986750d3a 0x139c27486690cda) (w 0x3b5c44f404f9632 0x3474451404f809e 0xcfc74847178b0e 0x25f444f89a1043e)) (q (w 0x1c5c28488df0ffe 0x31ac26f804f020a 0x2ec2b9817f1632 0x221446084ad164e) (w 0x5fe1ba8d20809f 0x219a256c08f0151 0x260a0bfc85102fe 0x24a60e98ecd1d36)))) (q (q (q (w 0x260e1eb804f069d 0x288e59d88ff1129 0x215441481ed1665 0x34841ba8862944b) (w 0x5fc64582d1144a 0x1d8c52280091446 0x3cc464897d1016 0x2c9c06780e701ee)) (q (w 0x1d8c5118874944b 0x21c255dc97d1016 0x2442f88f10f6e 0x81c1098abb1122) (w 0x5dc0bc84e91ac6 0x260c5128b1918d6 0x1ede05d804f164e 0x23c669c8f8d08d1))) (q (q (w 0xd3c37185d31b6e 0x2ec2b984ff02de 0x289637182a89307 0x228a177c88705de) (w 0x34841b28ee70552 0x202c522867505de 0x228a154c02d12fa 0x2415482ef843e)) (q (w 0x15cc0278b271306 0x3dc07380cf0f6e 0x22154c8c90176 0x13a463581750042) (w 0x1bc50249839632 0x19a432f81751306 0x1edc15482ef1632 0x5fa154c8850176))))) (q (q (q (q (w 0x202c3b18a451446 0xdd4466417f92fa 0x224442f887105be 0x3cc004812d02fe) (w 0x2c9c06780e701ee 0xd3c0be412d820a 0x5fe1eb80090042 0x5fa177c97d1191)) (q (w 0x31ac27f814d040e 0x2ec0968b1909d2 0x11ec2508468829b 0x172c511892882ff) (w 0x1d8c46f85090b0e 0x23244be880b0ffe 0x12c02485ff02fe 0x137c33484e7029a))) (q (q (w 0x4b458c8c6b0cbe 0x2ec2b9804f164e 0x228a024c2a9020a 0x23cc17e8365144a) (w 0x202c3ff8a4511be 0x1c5c464867512fa 0x2c9c067816702d2 0xbba025c1050ae6)) (q (w 0x1c5c28488df0ffe 0x1240258b1909be 0x41405d8573164e 0x12646088850552) (w 0x2d2a025c2311029 0x26143e0804f819e 0x1f046d982f8825b 0x35406e86fa829b)))) (q (q (q (w 0x5a62088d5e82cf 0x174c69e8d390cca 0x1b7c7c280f702de 0xaa658a8cc30ae6) (w 0x33c137899b05f1 0xbbe0bd817700a2 0x13fc02482a91181 0x59c1b640498176)) (q (w 0x3cc2c08dc282cf 0x1c5e16f8e6e86db 0x1ede427834b1145 0x38e21eac98f07a9) (w 0x2ef240ac65f0cc2 0x13d2438c2f905c6 0x260e2b588cd89ce 0xb7c1258a9102bd))) (q (q (w 0x1f84315499b822e 0xbf2315c75f0e7a 0x137c5dd46418c82 0x1f86479850905fa) (w 0x361406c811507f9 0x1a7c4058a4501b2 0x3644cd4a058cea 0x3640f5899a9447)) (q (w 0xa640f58a049337 0xd941d18b1b10c6 0x13e02787b8940b 0x289626f86531ca9) (w 0x1ffc3b188df1af1 0x2a46340869f1016 0x2aee6cb8e1b0d3d 0x3a7a562c2051f35))))))) (q (q (q (q (q (q (w 0x313a563c8e111be 0x2dc3964adf800a 0x313c27a40b785ce 0x2a32396c6d5196e) (w 0x2ba606c81eb1e6e 0x39ba413c82702c9 0x201616f87d3100a 0x1f7658587dd151d)) (q (w 0x364599cf5f02c9 0x16046714b3786ea 0x196c32f872c9777 0x1d4e3a984408e5b) (w 0x281c19186530bd9 0x281e79c85fa8bdb 0x1ebe3d786570bd9 0xff25fec3471885))) (q (q (w 0x202c3938a451d5a 0x310e20087b887fb 0x13d2657c529114d 0x33a417c4cc58cca) (w 0x34761258b0a99c7 0x2f9c19c8b53047d 0x23725f3c39d05d2 0x2d2c5f648dd81f2)) (q (w 0x2d2e4b08665073a 0x35825f6c52d1e25 0xcec5698c6b0056 0x178269ec0f905d2) (w 0x34826a8c233080a 0x14a44214d2181b2 0x32dc0b44d698a5a 0x45c3a941698ae6)))) (q (q (q (w 0x1ebe08b87ae9ae3 0x105c3d74d738496 0x23c42e94d798496 0x22a478c573043e) (w 0xbd44c280cf01b2 0x25f2045c84f0ae6 0xa6406c867507fa 0xd9458d8863110a)) (q (w 0x15cc36c8bbb1a6e 0x36da1fec52d0d02 0x10c42ff4d81843e 0x172212cc62504b2) (w 0x2f408144318996 0x15cc6c088f08bff 0xfec6b785f691e3 0x35be19c8eb88bef))) (q (q (w 0x3762608cc110369 0x1a146b94a7b94f6 0x92c31583229ae7 0x1cce34787329b2f) (w 0x5a26d8c58110b9 0xfb42e94de58cca 0x37ee36c8f7507db 0x13d469c83ed1b8d)) (q (w 0x15cc6fd866502d2 0x313c3328d5e87db 0x4046fdcca50db2 0x1f4c43d4e1b8612) (w 0x386e2b98e1a9c3b 0x15cc7ba8d391bc9 0xeec7bc8f449bcb 0xb4c0308cf49c5b))))) (q (q (q (q (w 0x38e64c2823119eb 0x1f8c722ca451009 0x195c3df4e499a3a 0x14ac3448d789cb7) (w 0x399652a8dd89af3 0x2f5e3a0824b17ad 0xafa657c525195d 0x17c00d4e878e92)) (q (w 0x1e745178233080a 0x66c2aa84150832 0x16e46eb855b033a 0x676404892b1016) (w 0x17026ebc87f1c2d 0xee41634e8d8ab6 0x3a62749cdd7058f 0x321274cc0f90406))) (q (q (w 0x3a7627b817509d2 0x16ec5de85511e9d 0x2ef44d14e9f9c1a 0x2b8c75b80b51d3e) (w 0x15444c280cf144a 0x202c3a08e0d0b76 0x1ffc46f88010faa 0x19cc34c88091256)) (q (w 0x3a7205ac2310d02 0x359c48089a39ace 0x2ef60f28d52944b 0x3a7615f887f0f69) (w 0x202c52283650095 0x149431d88010faa 0x3a7e33988850c12 0x1b54332812d1109)))) (q (q (q (w 0x18ec40083651d3e 0x35c5f5412d8a4a 0x45c538815f1d3f 0x3ace1ce88a29d4f) (w 0xa647024ed1825a 0x39bc58d865505c2 0x19cc1b288850462 0x29142c685891146)) (q (w 0x18ec40087d51016 0x37423b4e058a4a 0x195c16f82e311e6 0x8c473781d905f2) (w 0x2214502886308ef 0x29143a083650d02 0x18ec3ff88df1016 0x23a423b4a058a4a))) (q (q (w 0x16ec502887910ae 0x1d041b286811c0a 0x1ffc46f880b148a 0x149431d88091256) (w 0x3b442a885811d66 0xfae1f580ae88ef 0x122456e809500ee 0x1f540278984940b)) (q (w 0x38160f58f26809f 0x225470288dd109d 0x2d9c43180cf0672 0x13c442896d1696) (w 0x202c40087270faa 0x199433386730d32 0x1a0436e86d90c12 0x28144274eb38a4a)))))) (q (q (q (q (q (w 0x7ac41b88af10ea 0x11a426384c103b2 0x16e40e984b110c6 0x13045f14a058b76) (w 0x252c23687bb0efa 0x3b463ea8dff0f72 0x9bc244805107d5 0x18bc56e80950412)) (q (w 0x8c42638ed1106e 0x12c423488851bde 0x2004405874109fe 0x19cc34085250d32) (w 0x2fd40cc8e6e87d7 0x20dc2448b9505be 0x74c431888503de 0x202c52283eb1bc6))) (q (q (w 0x1a0429286730d32 0x20244958a050b1e 0x149434086730d32 0x15f42b585810aa2) (w 0x2df442743eb9d66 0x16ec0e98977068a 0x28ba502c5810aa2 0x2e2c5388e0501ae)) (q (w 0x12f41d98b950f76 0x20dc2e082090912 0x2b144278f4103d6 0x154427f88631bde) (w 0x202c39387630b02 0x20244958a050b1e 0x149475983eb0c76 0x16ec76885c087d7)))) (q (q (q (w 0x29140258dff0332 0x24ac40087d51016 0x149433986991012 0xfac45144898d02) (w 0x14946d043eb88ee 0x28161f5847786ca 0x4b4562c96d10c5 0x4b61f58a0503e2)) (q (w 0x160423b81f110c5 0x21fa096c3eb025a 0x25b443185550e92 0x18cc15280b5110a) (w 0x154425b86dd0c12 0x35f44918e0d052a 0x201c3f988091256 0x1dec16883e31312))) (q (q (w 0x2d6292863b1016 0x1d244428e9d1589 0x12f41528673009e 0x18243328eff0c66) (w 0x13e16886dd0db2 0x213c0678b171f2d 0x22543338e99062a 0x182436b8def106e)) (q (w 0x9a431982290466 0x254c78082a1054a 0x1c9c27f8b6f0e92 0x131c168880b0e82) (w 0x12f43408761110a 0x201c3f9858d0b12 0xd5c1bc85250c76 0x15442c085c110c6))))) (q (q (q (q (w 0x2d42c68589009e 0xb444c483e306ae 0x202c3bd88010d02 0x201c3f988091256) (w 0x213a027c5250c76 0x7dc0f8886306da 0xfac096804f03a6 0x2d619f8f5a809f)) (q (w 0x4b6451894f17b9 0x8ce57e8c83106d 0x1a046cd80d7072d 0x137c7ac436d8a4a) (w 0xfae66286d8872f 0x230223bc25908d1 0x33c6ec404f809e 0x339c3328d128daf))) (q (q (w 0x16040798211191e 0x294c67347618746 0xfd40db8c8f165e 0x3a321facb6501fe) (w 0x3745f14923897a 0x24ac6cf819c940b 0x137c482419d9012 0x294e082890115c6)) (q (w 0x271e5e089c7036d 0x2fa42b1c7450ac5 0x1f0450282f88e8b 0x323459f4a058462) (w 0x2b16442894f068a 0x2fd444a89a50fed 0x1df45628a050342 0x1e746b380770436)))) (q (q (q (w 0x291440088af106e 0x1fde2a8863b1016 0xe5e27b83971345 0x1fda502c34519ad) (w 0x383414a84b7098e 0x24ac2df85bb0aaa 0x1bb4292863b1012 0x1fde2d8804f0d2e)) (q (w 0x2b160cf819b05f1 0x8c473788710f81 0x48c3cc871a90e3 0x194432b82e311e6) (w 0x6640cb8a8d17ea 0x2824137803110e2 0x122425e84c10c5e 0x1d041188ac50b72))) (q (q (w 0x237c400880b148a 0x18ec404892b0ffe 0x672091c1d90a4a 0x237c096894f088a) (w 0x149434086bd0ffe 0x22bc4a78396832f 0x1ffc46f8681032e 0x53c3fb812303a6)) (q (w 0x202449585b90aa2 0x28120cbc5250c76 0x5d20cec885073a 0x225c03b80f914a6) (w 0x674415886910f2 0x19cc09181970982 0x7640f781d3029e 0x9dc65041238fee)))))))) (q (q (q (q (q (q (q (w 0xa643078f72832f 0xd9458d804b1cde 0x90c15e8a088097 0xcfc097832d07ee) (w 0xe5e1028895172a 0x35406e8a99145d 0xfde3408bf505be 0x12e6f7804b072d)) (q (w 0x1bb21cbc2e11cdd 0x13fc3ce83f70096 0x1d043b185b10d2e 0x20043ea880b148a) (w 0x16242c685250c76 0x672025c6730b1e 0x1bb427f8def040a 0x16c434b89230096))) (q (q (w 0x149431d88091256 0x12c3068488833b 0x16c4027819d0b6a 0x2403581728097) (w 0x24341908239020a 0xb741768ca10766 0xd1446e87a7062e 0x22140968837073a)) (q (w 0x13fc35e8def129e 0x74c0f7804b0dda 0x1d8c3408697033a 0x48c292863b1016) (w 0x218a025c5b1009e 0x323c67341238ec2 0x1a5c09186ec825b 0x12e02585b1009e)))) (q (q (q (w 0x2dba091c5810259 0x5940088555162e 0x30c42dd85bf1b0a 0x213c46381eb01b2) (w 0x2024495880b0e4e 0x20043ea86730d02 0x2c5a096c5250c76 0x2ec096419d80b6)) (q (w 0xce40cb412d85ea 0x20dc44a8b9517ce 0x155425b84c71d4e 0x38342dd85bf10ea) (w 0x22140f5836d073a 0x65e29286bd109e 0xdb625e855b0b71 0x1ffc46f812d032d))) (q (q (w 0x2024495880b0e4e 0x2faa096c5250c76 0x2c5c6c2816300aa 0x16c5bb41978d02) (w 0x12dc5b7819707ef 0x7ac2dd85bf0aaa 0xdb4339812d1082 0x24ac35e880b0e4e)) (q (w 0x4b6292863b1012 0x36140b180d11709 0x248c23083f7162e 0x1c9c340884f03d6) (w 0x18ec404892b1016 0x16342c486730a4a 0xb5c30d412d825a 0x12b405780830102))))) (q (q (q (q (w 0x22bc004806d011e 0x12c426089af142a 0x16e443a81d3106e 0x16046d685bb1e82) (w 0x106c48841978746 0x3fc5b9436d8c3e 0xdb446380bb0913 0x16fc0e981f5106e)) (q (w 0xdb62c0884f096e 0x8cc0e984891109 0x1d143068e0d0462 0x218c2c086bd0ac6) (w 0x90c1ad86ee8913 0x339c1c48f930eca 0x21c4304860f05c2 0x175c6ba8bdb0cb2))) (q (q (w 0x2ec44288c70462 0x42c44a8b95185a 0x142401b8105022e 0x138429c8e070a0a) (w 0x65c1b6848908be 0x1af4431884f0746 0x1f544058a450e82 0x24ac3ca898f1002)) (q (w 0x4b440387f31012 0x18ec3ff88df0096 0xde33986810a4a 0x65e1d1858107e9) (w 0x13c34b80370dd9 0x23c6dd40378b62 0x3d0441b8a150012 0x2f5c3a28895172a)))) (q (q (q (w 0x2ec44288c70462 0x16041d18197135e 0x37bc431884f03fe 0x16342c384ff0d7a) (w 0x19cc376858f0b12 0x20043ea880b0d2e 0x202449587ff131e 0x12c09685250c76)) (q (w 0xde2d8804f006e 0xf5c2d88635009d 0x3c1c1cb4037806e 0x3bfc52c8dfd1cd6) (w 0x4b61eb86ec8097 0x8a41188c1f1109 0xde416483e4832f 0x134c266846886b7))) (q (q (w 0x16242aa8d7c86db 0xe5e0388b3c8713 0x21d21fac55b17d5 0x2dba244c86303b2) (w 0x14e62df85bb0aaa 0xdfa2dac7491d25 0x46c750437f882a 0x18d662c863a8c37)) (q (w 0x19662098503140d 0x16d2376c4cd1a99 0x34c37e46ef9246 0x10044c0471b81b6) (w 0x18245ed85dd0452 0x1d162eb86730db6 0x210c41f8d1d1091 0x1d9620b8a368ec3)))))) (q (q (q (q (q (w 0x358468788d11921 0x1e66174833b01f2 0x1d1411486651ca9 0x175c339869704e2) (w 0x1d1637d887e84e3 0x4b401b8ee7009d 0x213a027c697009e 0x22123d3c4ff11e2)) (q (w 0x13fc45188f10116 0x1a6c40080370d2e 0x3b9c02786810ce6 0x35e4457408b806e) (w 0x1d8441fc8950fef 0x263c1ce8b670672 0x244c6b4863b0ffe 0x13c2b98d370cca))) (q (q (w 0x1b5c44747618116 0x2d9c19c86731696 0x1f544058727073a 0x22a46b4863b1002) (w 0x34dc33289131092 0x22c3b0804f0ae6 0x1b5e01b8ee71146 0x1ed23b0c0f91579)) (q (w 0x2d8c1b4884985a2 0x19cc5858e77080a 0x373c3b2886303d2 0x202c3a0868100ce) (w 0x1e543ff898f11be 0x2a323b2c63b1012 0x183c6358e59019e 0x30c46a88ca90802)))) (q (q (q (w 0x221452c85d70462 0x1f544058a450e82 0x1a04339869b1002 0x65e0cb826e90ff) (w 0x22bc027887f0dad 0x19c0cb876490ff 0x347444a8d3d109e 0x202c3a083d70d2e)) (q (w 0x263c36b887f05a2 0x13c294863b0ffe 0x21e20cbc8c7115e 0x26143d388410ec2) (w 0x33c339869b1002 0x3b9c2b98681157a 0x253c55e46d7806e 0x1a6c4008985109e))) (q (q (w 0x2af406786810ce6 0x11723b2c04f0ae6 0x1004028898309a2 0x1e9e1188c3104de) (w 0x2cec43fca2510e9 0xd941f283df03a6 0x10045f286090db6 0x3e44898c6b0cca)) (q (w 0x213c16885730f32 0x1d043ea87a7110a 0x1a6c40588010ef6 0x13c0cb86810ce6) (w 0x13c36b876505a2 0x11a236bc6970c06 0x371c3b2c8751eda 0xe745f686b707d6))))) (q (q (q (q (w 0x1a04451886307fa 0x2614442896d0ae6 0x18ec40085730ce6 0x14b40cb8abd019e) (w 0xdc773804f0dae 0xea469a83e487fb 0x17ac4f6479986ca 0xf8c085836906f2)) (q (w 0x218c0f48f9707ca 0x1e6413880cf01fe 0x1c9c3bd814f0d02 0x263c40087d51016) (w 0xf5c296863b0ffe 0x300c3d388850bae 0x202c3a085731612 0x1ffc4c788010faa))) (q (q (w 0x180c36b852d0c76 0xb4402781970d2e 0x253c427419787fa 0xff609f833684e3) (w 0x36120cbc197118d 0xdd46c745eb81b2 0x1b5e2718ddc8c07 0x7a47cb89071bad)) (q (w 0x237610b8e7e8f4f 0x58a478cf9d0f4d 0x2606088891183aa 0xe2a503c2d31d69) (w 0x2ca41ef8e5703ae 0xeec32a82e5048a 0x1d8c3bd88eb14ee 0x1a6c40087d51016)))) (q (q (q (w 0xc521c5c6730d02 0x18243368401182a 0x3e436d891309fa 0xdfe1bf8506944b) (w 0x23ac067892910fd 0x22bc11882df0dee 0x202c5228763110a 0x14a433986810d36)) (q (w 0x2ec2b980370092 0x141e045804f032e 0x1260cb80370091 0x15cc4c6892f1345) (w 0x3cc75f886290ff 0x359c4d2887f019e 0x15cc4428895115e 0x1a6c4058a450e82))) (q (q (w 0x36743dc487f8ce6 0x14a443f49298f82 0x1a0404585070092 0x12602781970176) (w 0x12401b8ee70ec1 0x144c625408b809e 0xecc0e78b3f0392 0xf7c06582b91066)) (q (w 0xd941ca89f1106e 0x81c5128af11eaa 0x21d43bd87d50f2a 0xe2c40588011012) (w 0x19cc16885290c76 0x65c27f86bd115e 0x19a4332865f05ea 0x31ac20085731226))))))) (q (q (q (q (q (q (w 0x1a5c303808b01f2 0x34f444a804f0092 0xc52045c04f0092 0xae636d80cb96be) (w 0xae43e7847713e1 0x139c045838b8812 0x197c332866d0cd2 0x65c07c891318d6)) (q (w 0x22e02780490ae6 0x2fba1cac6731695 0xe54451447783d2 0x1242b980371dce) (w 0x18ec40087d5009e 0x9c21cac08b1ad2 0x17da283c0cf19c2 0x9665198259079e))) (q (q (w 0x202c39382f50a0d 0x1240458d690c76 0x3b9c55e4395872a 0x2e6a1e7c04f006e) (w 0x2e0c12c808f052e 0x74c0f388671052 0x19c5f7898115d6 0x3bd444488550012)) (q (w 0x3e8432d86b90672 0xe7469b8eb90dba 0x228c34b86070dc6 0x33c076810101fe) (w 0x15cc0cb8395079e 0x18ec40587270092 0x966027808b1ad2 0x26fa14bc08b109d)))) (q (q (q (w 0x1c4c137439583d2 0x22bc16880670f32 0x241c53e86fa879f 0x218c23b88ae8a0f) (w 0x21da23bcd69109e 0x3fc23b451384b6 0xf5c1e74477819e 0x1dec024869708ee)) (q (w 0x35a431d880b0e82 0x96614b82590116 0xa5e5688db71dbd 0x59408880610415) (w 0x33c14b81d302be 0x15cc01b8ee7157a 0x1c9c296804f0876 0x213c296863b1016))) (q (q (w 0xe2a01bc2590116 0x1994336866909ce 0x15cc58c8c6b0cbe 0xa5e12d83fc8417) (w 0x14b408b8f9710c5 0xba428980088717 0x42c37d88950d26 0x3ab40f48f9707ee)) (q (w 0x404076819710c6 0x14b439380cf01fe 0x82c06780ff0716 0x14b431d880b0e4e) (w 0x22c0248197109e 0xde01b804f04b2 0x12646187d31105 0x13e4558d45112d))))) (q (q (q (q (w 0x351444e87d310f1 0x12601b80491232 0x2a34737829d02cd 0x291402c8e311412) (w 0x1f7442f87630e82 0x92c16f8c9d0fc6 0x230c441889f1a3a 0x196c7244059806e)) (q (w 0x3514354889d10f2 0x13e01b804f00b2 0x16645e85231155 0x3d240248609009d) (w 0xdc4644049806e 0x3da46a28886809f 0xdc7a480491192 0x22e3e988c68093))) (q (q (w 0x29620b3ce1d1151 0x347412587e30e82 0x1244578885118e 0x65e7bb8ca88093) (w 0x25e439d87f30095 0x1dcc3ba87770e92 0x1ec41f2858d0b12 0x2252025c2d10982)) (q (w 0x1814024804f14c2 0x231c6bc884e8093 0x266c64e88588417 0x59c42186090a4e) (w 0x82c45488a7112e 0x1a2401b8f490092 0x20f46bc887a82cf 0x59e02481671102)))) (q (q (q (w 0x82e1a086050d61 0x225435883411145 0xdc7a4804f0c0a 0x13044f4416782ce) (w 0x98e1318a6284b3 0x231c2918417109e 0x12602481671182 0x22ba0b3c52304c5)) (q (w 0x2322024c8850092 0x1cb435442638dbe 0x18141318573009e 0x126024803704c7) (w 0x1cb41c5c6051f45 0x327c42743cf8dbe 0x16241fa43fd8092 0x27a44f387110b1a))) (q (q (w 0x287c2608a63049a 0x223442a81f705a2 0x14ac0338d73110e 0x13c5fe86ab07fa) (w 0x12435e896d0c0a 0x4b47a443fd882e 0x13da096c03707fa 0x144432f89410da6)) (q (w 0xfd223bc0f90692 0x287c06b89e7049a 0x162443184c114c6 0x7dc03386bd0b1a) (w 0x2d9412c84170a56 0x19c0fb8895067a 0x230420b852b1ae6 0x18140968477109e)))))) (q (q (q (q (q (w 0x12401b83fd1e92 0x4b63bc85b48093 0x98c4578049118d 0x176c1374049806e) (w 0x13041688b5d1dfe 0x9363f987930e7a 0x96608b81630e46 0x22540fb80670a46)) (q (w 0x2d1c1b28b6884c7 0x7dc3bb87cb07ca 0x98c19e82d1049a 0x2ec427852300ce) (w 0x2304024804f115e 0xf9448b8e6e84c7 0xff60f8837507eb 0xff443180f3071d))) (q (q (w 0x221444a82df05a2 0x98c64f8f691182 0x149c4214263809e 0x374c576438f8a46) (w 0x3e418b8ced0cda 0x19b46368d608a27 0xe9c369891309fa 0x256a289c0f90a26)) (q (w 0x95c4f889f7128e 0xcf4174809d065e 0x225212bc0bb0d16 0xae212cc52304b2) (w 0x19943368ce7090a 0x3fc1d48ba709fa 0x19c12c42b98b02 0xecc12b88af109e)))) (q (q (q (w 0x96212bcf990092 0x22bc42780671f32 0xb440338a2a84b3 0x22bc2918f99109e) (w 0x95c12c82e9067a 0x12434580bb0572 0x10f45428e1284af 0x1ce43c787ef1412)) (q (w 0x1f5449442598982 0x100444282d104b2 0x344c27e86650cd2 0x1a2c2c080f30572) (w 0x1f0437842598a46 0x144a242c375087b 0x100c02545138692 0x7c44428375090a))) (q (q (w 0x964291886305a2 0x230412b85130092 0x12e457804f04c6 0x95e0258919009d) (w 0x12c05d8bfd1145 0x95e024804f04ae 0x1a2c12b8c7f1145 0x12e0258049009e)) (q (w 0x2ea12bcc7f0175 0x330c58a8e1b0552 0x12c02484ff0dbe 0x1d4751404f809e) (w 0x98e272851684b3 0x1cca154cd8b0d3d 0xd045c444858dca 0x181e00782688bef))))) (q (q (q (q (w 0x232a355c2451d01 0x1bc650986b1996a 0x37521fec2d107f9 0x182c31947138aba) (w 0x159c35b8f748e5b 0x1bf22b3c5670b92 0x41e2308107021a 0x3a6a086c10502c1)) (q (w 0x16642b346b783da 0x1d8645c86e30acf 0x23223ccccc31191 0x1d8401b87990682) (w 0x1ec619c89768ec3 0x1f3e41880371105 0x1b6436a83a11e95 0x2ec37185730092))) (q (q (w 0x140236cc6e30f62 0x2ec2b980491b6e 0x12637186d90f62 0x1b8c3e780d91229) (w 0x86442f85730632 0x74c42585b107ae 0x35bc7c880370092 0x15cc75c40498ae6)) (q (w 0x34b462745018672 0xe8412f8e4f194a 0x4f4765833304ea 0x1c00286e30d2a) (w 0x261467a425f85e2 0x219442d83a181b2 0x211441782310ae6 0x124371825f10fa)))) (q (q (q (w 0x145a12fcb490a02 0x40c58c46d98842 0xe823d8c4e51ca6 0x2114417885b0462) (w 0x15cc43287b110fa 0x1243718b4904be 0x2ae4004425f8a02 0xfb46888c270f5a)) (q (w 0x1d8437184e51ca6 0xa6c13743a19172 0x14061188067151e 0x12602483a104bd) (w 0x2a3212fc59d0861 0x25f43258647168a 0x1b621d0cdff1002 0x75443544318b3a))) (q (q (w 0x1c9c0b0806710b2 0x191e34f8d851016 0x38ca36cc59d18b9 0x36dc23447cf80c2) (w 0x1d843718ad10ae6 0x16ba3e9c049043e 0x2c6c05a8b05026e 0x36dc2e984db15ea)) (q (w 0x87c3b086e30b9a 0x12419f8b490fa6 0x34e426d40498ae6 0x17346db85991e32) (w 0x87c37185731c42 0x2b4436c8468816b 0x1b8c10f8567016a 0x16be32d8b74816b))))))))) (q (q (q (q (q (q (q (q (w 0x1db236cc6431db5 0x1b323b0c37d070a 0x16aa31ec6c90c7a 0x151628c851d0a8a) (w 0x57a2d5c3831a41 0x1eba364c163001a 0x9463448251083a 0x13f427c853f0b09)) (q (w 0x14fe1e68930883b 0x33da3d7c3811e29 0x154c23047d38cda 0xbc409e80cc8fbb) (w 0x32cc5e640cd89da 0x1f8e3418b290d3a 0x58c172803113d9 0x1f8c190831d0d92))) (q (q (w 0x202c3b18b8d0e4e 0x1a6a3f1c6830d3a 0x19cc4c387d71536 0x1f543228cdc8faf) (w 0x205c3398a4b0d8a 0x17bc70946458fae 0x163c46787c48bdf 0x341c31847d79586)) (q (w 0x20be0f989ca902f 0x8b4654828104d1 0x20043ea880b0e82 0x20c61bb83de8503) (w 0x105c26085230e0d 0x14bc0f28b309067 0x13f42a8863c907b 0x31322edc4010bb6)))) (q (q (q (w 0x127421b48438b0e 0x212e2b88ace886f 0x16e242fc3650c91 0x105c0b345918b22) (w 0x21de1c1881e90cb 0x33c0ab8aef17e1 0x21ee2a98c3e90f3 0x3e0243fcbdf0c75)) (q (w 0x19ec4bc87d51542 0xb446054237846e 0x1a3c6da488183ee 0x1d3c7c787549107) (w 0xc8449e8708913b 0x233e2ba84fc9157 0x40c2e981a91bf5 0x24562b98abd1bca))) (q (q (w 0x173248bc5350c75 0xdf41ca49198aca 0x24a629a8bee872b 0xcda497c5751789) (w 0x24c634a8143079a 0x256e70b837b1e01 0x17ec2fa82b30c51 0xb8437a8ed88567)) (q (w 0x2a34504826b05c6 0x150467745f58462 0x15d427a45fb85d2 0x1bd616986388c53) (w 0x19d430582310741 0xe0411a8f048743 0x2b024b6c67b13de 0x16242dc4977851e))))) (q (q (q (q (w 0x182c31e498d8982 0x27b62ce8cfa9347 0x5924f7c59919f5 0x331a4fbc16317f2) (w 0x3dc27c4a1f8d06 0x28ae07c8310944b 0x28ce5c58e2501c5 0x12b251bce5d1109)) (q (w 0x238c31e44ad80da 0x26fc3058a538ee6 0x15d4431837d03d2 0x18f253ec84f0aa2) (w 0x27161be81e9138a 0x13e2119ce4b0465 0xc5c350ccf70d42 0x238c54b8e6e950b))) (q (q (w 0x7e44e54a9792f2 0x25e44718f089397 0xb3c0f083e49537 0x15741c18a969543) (w 0x2b066d788010cea 0x384405d86011515 0x1a243428895118e 0x2b1601b88c90cfa)) (q (w 0x285c455858d1f29 0x149c06882e711de 0x35b2455c11703ee 0x300c2da86ab0b1a) (w 0x238446f873d0ef2 0x1c8c392836906f2 0x149c0af8a170e3a 0xda608b82d103ee)))) (q (q (q (w 0x19a4273817f1299 0x33c27b84fd0f86 0x156c44a88ab06d2 0xb44431833d0aaa) (w 0x213c48d82b90d5e 0x1a2c7c38cf30c02 0x2b1401b88c90aa2 0xda646585b10096)) (q (w 0x199e33386d10621 0x240402185a9095d 0x11a43138179133e 0x113c22384530ad6) (w 0x1b6c65d87d31f0e 0xe9c14988d10a26 0x3434636802b04ea 0x330c64f866708ee))) (q (q (w 0x236411942938692 0x2304375860b1e1a 0x2bb454285c70802 0x335c515866d1226) (w 0xa4c46583490452 0x171c3754233993e 0xd2456a8acb07e6 0x8cc1828c9f0526)) (q (w 0xa4c63684fc8527 0x22144a78233051e 0x4242838dd68467 0x37842ae88628213) (w 0xa4e45189250736 0xf5c2d886bd0dd5 0x12c3698c96874f 0xe9c1494447851e)))))) (q (q (q (q (q (w 0x16c403e84471196 0x2484457830d0452 0x1dca149c3071192 0x26fc305855116b6) (w 0x1b9446588a309fa 0x8a414988c1162a 0x8fc015830d06ca 0x1a2c35688c9051e)) (q (w 0xa4e42788c9060e 0x7a463688cf10c5 0x228a1d3c6e51146 0x111e0fb81eb1e06) (w 0x111c46083a70d59 0x213c464868b0526 0xa4e1868307051e 0x11de356865f1c55))) (q (q (w 0xa3c22388c1074e 0x328a1d3c30d060e 0x9bc03388af14fa 0x26fc16887750e76) (w 0x232c23b86e51146 0x111e42782291986 0xac404b832f0295 0x118c2d381cf039a)) (q (w 0xfcc1cd8cd5083a 0x21d4375854107d2 0x1b4c45c86851e5a 0x139427484e70aa2) (w 0x13e427e865f09be 0x111c63688c1109e 0xc34182884f074e 0x231c1b2828f060e)))) (q (q (q (w 0xc3423b88c90526 0x25e464828f060e 0xcca0a5cc331c09 0x29a413741cd8272) (w 0x163420a850c8527 0xc162ac85c08563 0x1bec74943a78976 0x2dc53886c901c6)) (q (w 0x35ec71687710e3a 0x43c29386890b1e 0x8cc4278b3b00fa 0xcf444a83471146) (w 0x256c38440b7910a 0x12dc25e87730e92 0xfa63058a5116b6 0x154441b8a8110c5))) (q (q (w 0x2d541f489f306fa 0xb441148b2f0c16 0x228c46581171956 0xcf444a8689068e) (w 0xfa6185807d0a4e 0x248c2c4858d0b69 0x1c9c3bc87d10b76 0x248c3dd441d8e4a)) (q (w 0x3a4c3bc892b0b76 0x3e5c0688907145e 0xa4c02a805b083a 0xb4415c836910c6) (w 0x1af408b85270452 0x57c37780e286d3 0x24ac3bb8de70b12 0x1cf44708dc90e4a))))) (q (q (q (q (w 0x9a402d87370e7e 0xb4479582510526 0x107612581170a4e 0x1f41f48369118e) (w 0x228c44a80b710ea 0x213c1148347067a 0x3bc205bc8850466 0xc8c6f38269145e)) (q (w 0x52c470873d00b6 0x57c431871d0e46 0x1a2408b80cf01fe 0x52e29382510496) (w 0x100449287d51e19 0xc8c27c841d0eba 0xc4435682dd0cda 0x45c125814b1282))) (q (q (w 0x52e46488850d12 0x15442ae8a3710c5 0x30ac6f0840106d3 0x12c03384c11196) (w 0x52c4638921115e 0x16c44648527022e 0x15746ef8dac8297 0x228c4928b950c16)) (q (w 0x1dd41218f8887d3 0xb445588709039a 0x1a3c51e83e907ae 0x232444a894705d2) (w 0x3fc04e88630766 0x251c4ab83110012 0x1f40a5889505d2 0x2dc4ac884f0452)))) (q (q (q (w 0x23244428233012e 0x113c2298ba8816f 0xbac54284f916d6 0x250418886af0cda) (w 0x218c41b834701fe 0x7dc0f581f51146 0x25c42780b703a6 0x2de46488850466)) (q (w 0x1ab41ff8e2f1761 0x2d5a0a5c3470dca 0x7a4431857501fe 0x74c0a588a30623) (w 0xc460e9831087d3 0x182c2eb82d313b1 0x92c11088370cee 0x22544658e150296))) (q (q (w 0x1b9454f8cc30d5a 0x27620a5c229068e 0x19dc30583ff8bae 0x385444a824b05a2) (w 0x330c46586ad12ae 0xffe12583fe883b 0x111e033852b0525 0x19dc30583ff118d)) (q (w 0x45c22388af1242 0x90c0e68c34889f 0xf8c3ba873b04d2 0x251c004809d0766) (w 0x11a20e6c8a305d2 0x10c462489370b32 0x1ddc4df447789ca 0x141e431873d06fa))))))) (q (q (q (q (q (q (w 0x2a1403380ff04de 0x22e42728477115e 0xb440e68895089e 0x330c465841d0d4a) (w 0x111a0e6c8a312b2 0x139445c811705a2 0x1076114843b0d42 0x232c33b860b07fd)) (q (w 0x33cc4638abd05a2 0x1a9c44a841d115e 0x8a40e6833d0616 0x7360a588a307d2) (w 0x13dc20eca7d1195 0x218a223c65f1632 0x15442ba844f938a 0x1f0c27384d088ef))) (q (q (w 0x231c23b850d89ee 0xb4433b860b07fe 0x22542238fa31196 0x213c114833d0616) (w 0xb44283826887ff 0x250444a824b01fe 0x1abc465868f1c2a 0xfa411483ff1986)) (q (w 0x213c0e6814b1146 0x38546bc889487ff 0x258c35788b90d1e 0xc0c6bc8e14888f) (w 0x8042ba89c68a0f 0x2cec1be887510c6 0x1cf43bb83e3137e 0x3e8c46582d104de)))) (q (q (q (w 0xcf418588950a0e 0xffc4578067088e 0xfa40a588a3039a 0x213c04b80b71182) (w 0x232411488850466 0xe0c7328300812f 0x13f42ba886301b2 0x232c33c82410056)) (q (w 0x139445c852b157a 0x10ec17a82290d42 0xddc71e40b785be 0x228c46582d10cf2) (w 0x9020a5c6e50dbe 0x52c05b81cd804e 0x19c17a822905be 0x8ce17a81cc816f))) (q (q (w 0x22e42e585870fc1 0x5644b4870103a6 0xbe42a889bf02a2 0x2a6c46f87950eee) (w 0x1cdc39f873d12f2 0xb441bb826f0e72 0x228c46586430c96 0x19c37286df0296)) (q (w 0x54601582408297 0x218c180c1e9166d 0x14ac0a884fd0aea 0x1a8445184e51172) (w 0x2254119814b0e66 0x8a421d8067016e 0x54427e40b785ea 0x15cc20e414b839a))))) (q (q (q (q (w 0x317a119c2f50296 0x92c60c8875041a 0x225446382df0d0e 0x1d3c3998cf311c2) (w 0xe0c45182f90dca 0x218c46580d90466 0x15942ba857308d2 0x2dc457814b0ae2)) (q (w 0x2de42782f50452 0x268a119c991118d 0xe0c17c8a45103a 0x8545c9430b81b2) (w 0x9044f98289106e 0xbd4114860b047a 0x15fc05b88c1109e 0x8a418588630ada))) (q (q (w 0x266a185c551109e 0x30621f4c6870a4e 0x139462088750c56 0x92c1f488b90606) (w 0x225446382df0d0e 0x1ccc679886308d2 0x246c2c0856b0afa 0x213c451830b1196)) (q (w 0x26aa185c0b71182 0x36405b88c103ee 0x29fa1f4c84f10c6 0x2a6c4e143ff8496) (w 0x1604465867906ee 0x8a418581f707d2 0x154405b88c1109e 0x7360e686a08617)))) (q (q (q (w 0xddc54d43e985ea 0x218c2c088cb0cf2 0x13941f443018602 0xc021f4c8c90616) (w 0x182c5ad43018aa2 0xc044518733124a 0x14c403385510452 0x2304427830b115e)) (q (w 0x1cd2180c8c9016e 0x16e414d85890806 0x28fc135826f16ba 0x1e3c3e383190982) (w 0xfa445c83010e72 0x14c403385510452 0x2304427830b115e 0x110a180c8c9016e))) (q (q (w 0x34c06d84150b12 0x1f1c6ec8a3f0b72 0x14c4033871f0f1e 0x2b8419143e98982) (w 0xdbc06980db0d56 0x25e454d828505fe 0x2ec465867907d2 0x1a2408b8d79118e)) (q (w 0x22bc03382f50452 0x732142c2df109e 0x225414288b909ca 0xbd42a8830b0602) (w 0x2de46480b71182 0x30ea0e6c2df14f5 0x2dc0a542858056 0x12c35840b785ea)))))) (q (q (q (q (q (w 0x2c425180a68097 0x29540b1414b842a 0xe7a180c11713f6 0x3dc120430b85ae) (w 0x31fc32f815109f2 0x8ec1448f3087d3 0x1b9410f86ad1642 0xbd4120441d8696)) (q (w 0x131c3058a4e888f 0x86c6f7883715fa 0x154427281d3040a 0xac14284f902fa) (w 0x230422380f7003e 0xd2c1f488cb083a 0x148c03443e985ea 0x21d41138bbd0142))) (q (q (w 0x350a034c5b11146 0x1a2412584c71bd2 0x4bc1018895106e 0xc437987e500d2) (w 0xbe4134826f01aa 0x25e439d87f31256 0x1dd43bb877911c2 0x123c4df87710ee6)) (q (w 0x15f4431846906ea 0x53c16886eb0b02 0x154400585b11146 0x139c35688b903a6) (w 0x5f40bc865f09ca 0x7c015828509f2 0xbd4120822901ee 0x168c6ab406987d2)))) (q (q (q (w 0x19e41bb8a0c8143 0x130c49689ca844f 0x80c431883706ea 0x231a20ec1d303f6) (w 0x237c28587bf0cb2 0x283a251c68911c2 0xb7c49384a30f8a 0x1baa251c5230d12)) (q (w 0x228c0f888630b02 0x107469945078b62 0x137220ec5230946 0x1174211836d08fa) (w 0x107445784590872 0x16c445186a70a0e 0x15440018343112a 0x139c33484df0cbe))) (q (q (w 0x3dc27c84e51172 0x227440288ca883b 0x10e67b38cb5118e 0x107421c843b0095) (w 0x19941a188950b62 0x3dc27c84e51172 0x180c431404b9146 0x238446587710b02)) (q (w 0x79459d88eb044e 0x139445c804b10ea 0x7c015828509f2 0x225416f844701ee) (w 0x228c11480690686 0xa14223404b87d2 0x1a602588c10ae6 0x7c113c6f102f9))))) (q (q (q (q (w 0x21d4103844701ee 0x27ec3a788e111d6 0x1a4465867906ee 0xfa4451822905be) (w 0xa1220ec04b1182 0x10e607b801f1606 0x81c27a8ab11ab9 0x8ec4d282ef0b8e)) (q (w 0x5441bb82d10872 0x1a3c7b483431196 0xbd4114889518d2 0x12c46083e91146) (w 0x1dcc168883082a3 0x27ec43a89791676 0x19e41bb84e5126a 0x107446588b90606))) (q (q (w 0x23040a8831900d2 0x2dc1f488a30096 0x20ca025c8c90452 0x12cc38340698b1e) (w 0x20644ea40b78b1a 0x32a43ed87d9148a 0x38120a8c6790c16 0x1df420342ef8a4e)) (q (w 0x107609d8bac87d3 0xac251c02709f1 0x25a289c4e50a0f 0x37e4465404b8096) (w 0x6446f8869a812f 0x55445c45a98b3a 0x2a6c23488010b52 0xa142a885650ae2)))) (q (q (q (w 0x51a0aac6750452 0x107405e8695007a 0x134428f843108ae 0x24dc2b287ad08d2) (w 0x30f470f45a989ca 0x267c28f46038cfa 0x24dc2d4856508d2 0x29a454745a989ca)) (q (w 0x52c234464380ce 0x90232cc57f0ada 0x139427f807d0a0e 0x213c283899e8ccf) (w 0x2ad2333c4e50cce 0xa12352c691085a 0x14d432346a798ae 0x33dc5e288af019e))) (q (q (w 0x4142728571126e 0x2adc2b28e668c8f 0x213c6f8864708d2 0x267c20e8bcb0482) (w 0x199c46086a50d4e 0x22333c67309ca 0x2f1405e818d1a96 0x13942cc856509ee)) (q (w 0x2ac41b46a7883a 0x1344701804300c2 0x1004208800914b6 0x139427b84f5017a) (w 0x2f2c44a899f109e 0x22ba368c4690b3a 0x36142d486ef8a6a 0x2c22d4c0cf09e6)))))))) (q (q (q (q (q (w 0x14403088370442 0x10044a08a5b06a6 0x30bc27c843109a2 0x15d443181d50b52) (w 0x191c35384690da2 0x225413b8289051e 0x90411f884f10ea 0x8a44cf841d1796)) (q (w 0x2cbc33984e50d2e 0x199c70f88c7020a 0x213a283c4e50a0e 0x144c4cf824100fa) (w 0x141e27f85071182 0x24cc46385d719bd 0x2b4c61784011be2 0x1f4138884f15e6))) (q (q (w 0x13fc114824105ea 0x12c283867309ca 0x139425145138a26 0x242ce842e8947) (w 0x15c42b280ed08d2 0x128c12084f509f2 0x19c52d442f89ca 0x231c34a88af112a)) (q (w 0x146451d851b0852 0x19c29a82a88947 0x11a40ea8937115e 0x16742cf859910ea) (w 0x218c00486030946 0x33c13880ff01da 0x100433984e50452 0x10bc015824105ea)))) (q (q (q (w 0x12c28385131182 0x159428f84688947 0x128c27b8cf7185e 0x144c460842f0056) (w 0x10be272804b0a0e 0x32a2251c5d71ba1 0x232c305869b17b2 0x1a0411488c70ce6)) (q (w 0x12c21788b9006e 0x4e42a08b528a0f 0xfc619c82e907e2 0x5245f680cf15a9) (w 0x1a0428383f110ea 0x53c01b88cb0ce2 0x30b4431833905d2 0xfc6025842f1172))) (q (q (w 0x218c41b8185176d 0x4145f085eb00c2 0x55e0ab83a0830b 0x23040538a35106d) (w 0x6dc0d685750386 0x55c0b080d910c6 0x8f4144818503a6 0x202c39381050ce2)) (q (w 0x6b20abc88512fa 0xbe2062c0bd018a 0x5220c2c0d90706 0x53c011802702ae) (w 0x58401b88cb00a2 0x25f44058727020a 0x22e4340852d110a 0x29c0a58c628387))))) (q (q (q (q (w 0x8ec13a82890522 0x4e443a81db106e 0x5840e980510386 0x4141eb86711b0a) (w 0x29140c288630e4e 0x1a04296897d1016 0x22e401b88cb110a 0x12443ce40a78452)) (q (w 0x12fc46d8a2f0b7e 0x230441b80531bde 0x74c10c821517c2 0x14b443a8e070ce2) (w 0x64a029c8b90d02 0x234c06281b70a86 0x8ec13b829100a6 0x1ffc46f81050272))) (q (q (w 0x61443188091256 0x14b44be880b148a 0x22e401b88cb0d02 0x36c06980cf0452) (w 0x55a029c885014e 0x14c0a48023003e 0x232c34080a7019e 0x22e4296814f006e)) (q (w 0xa3c11e405387ae 0x12c1f88053014f 0x4443e74053885e 0x7fc10a8875106e) (w 0x16ec0548f2e818b 0x2640e88587093e 0x36b443a818904f6 0x15d42bf88c108d2)))) (q (q (q (w 0x6b40db85430aa2 0xf1c11d801f004e 0x1b9c1fd41399ad6 0x15d44608dad172a) (w 0x24ac34b81b70aa2 0x61443180c51012 0x8a401b88cb148a 0x1a044be880b0e4e)) (q (w 0x169a0a4c2890a5a 0x2b42a4849f1c16 0x2e5404781d10392 0x135c457414b90ea) (w 0x14403388c10162 0x44447981611bde 0x281c41b814b0372 0x9c07582ff0012))) (q (w 0x4e41448149019e 0x218c6b580a7018a 0x291446f892b030a 0x1ffc40487270e82) (w 0x8a4442897d1016 0xdc46586710d02 0x9e18c88b90a5a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289377796),(10,162730942308357),(13,130868728892618215167950853),(19,529896674237258233144903933977),(27,16979533911),(34,62266801009150399167463567),(35,1035941177416278159),(36,139103321989303),(37,1351800),(38,1108003719927357575),(39,16980181079),(41,869295344470646809),(43,76473081297118850762317849),(44,9150593976835685163095),(52,31133418915280302805082134),(62,99512312578073),(69,126451085402165),(73,53199193144132843315757192),(75,14021128916032853344292),(77,6247269378149671555080554283057156),(78,1121500773102297223),(80,1108005919286091926),(90,1139534415212847257),(91,240186967199484588505170182166),(93,1139537711398584407),(95,108312298430598),(100,1121523314164293729),(101,8744675528628552220820),(102,968374535534575763),(111,1033125766064871882756),(113,1918587496001439842308),(116,968373436358566035),(120,869294244422164616),(131,27203708975695270909239300),(132,3568500362638839884208764611430610035770843142),(134,10330856773201271357448),(137,1612345298024710199),(145,9335178504568707457172),(147,716156463525970052),(150,1059703877337261229278270586909),(166,15385971787109302181924),(168,563006582297108516),(169,7674732831760427630725),(170,557122891513782961191223001141),(173,16980353230),(179,29319661187924843016134681),(180,1139534414877393096),(191,131406270963909),(200,122060220588185),(203,4280131070490590060580),(206,1842020078028251145),(209,1612353544697462839),(216,160951247939499855360888455172),(217,139103053758670),(224,67405731727066671241920652),(226,2393564522011669845528404686012438),(230,2352977417767338045086328519073812),(241,711654512695975969),(261,9445854488503766229175),(274,1013428127148531847),(275,76171513834930408315224129),(281,126452226252853),(283,1878060421798330373),(294,15680169360200384913416),(295,11437445232199360462895),(296,3800425643783823237127),(297,252559415383350816358554460169),(299,76473745677186517536505943),(300,905324690440110213),(302,5213195836635504738329216022945974),(303,9445746396616157946057),(305,135254830145734),(310,13578136763118928650248),(312,9999646744),(313,2361467000100271521822),(316,864795044384989340),(318,96725429056282854917668884),(320,1697920838105669670),(322,14765301893),(326,16979828883),(329,26598139081100098409775112),(330,4464548966684519112736),(331,74357461157846294518292615),(335,13578452015094321250382),(340,299617157098781617547930402824),(341,106389051217824415813468177),(343,9076626847213997645974),(344,1967611635298177749013462941614088),(345,9076843046387410649286),(347,9445602261634590695569),(348,16980025501),(349,819741999438700567),(351,222105711362097),(354,1441187618040832017),(355,1441187618577834016),(358,1441220604597878829),(362,26599061548923566243872785),(365,9187302795410767290504),(375,84628386433217747979804692),(377,7674552683927042113669),(384,19275591006346104256433455683904675848),(385,16712130646),(386,106390084249003342497947680),(389,869298643810885777),(392,68009014144336852494327833),(398,1396149973036613654),(402,9187442420738211446838),(403,9298023808193998979227),(406,855785096552431766),(410,2892057),(426,103367511432040588549742614),(428,11437512783995016241190),(429,1441187617906622493),(430,74356022284786947610296468),(436,882774252951674932),(438,119860794826897),(447,7221384605553645933915271371866116),(451,968387732626989206),(452,106389936675052402558369821),(453,9335174032859615469768),(455,900803494868099159),(456,77380587377133459648798865),(458,1441220604597608473),(459,950343643746607238),(463,106115557081245),(464,563016479780806676),(466,103915996954781),(467,106390084249003342296588320),(469,29319919509897516413034516),(471,1135012671898681519),(472,9298023809294114586780),(475,1783461190794838047),(482,7674777890300112208007),(483,106115691372716),(487,9335174024063186862280),(488,105015642783903),(490,15237474507535237423148),(500,1787970838340345860),(501,1153060607593316540),(502,9445872500153496641721),(506,2398346974700297912352),(507,10330573015638689914885),(510,436884901540020253),(511,11437512807084491972630),(526,118208171532420),(535,1761445),(536,9076811512392852299977),(538,1139547610023649464),(539,1035942826683719814),(540,9482639864969011863685),(542,2509049960989184098336),(543,130868618288730361081012232),(545,54500173461949623442028163988751187972),(546,103367511432038939214929939),(547,11074043957),(551,5755947160330603864089),(560,224306412503116),(571,8302030197413672132633),(578,136904298733751),(580,86871888371745),(581,1941645),(589,202316515500080),(593,3800335553099242700820),(594,1108003719927685270),(598,62871558931741709610090631),(604,26598766324443999086215185),(607,106390084249003342296252433),(615,77379554490089513927573649),(616,123709689569481),(640,1333105625433235481),(646,9187519003931103010964),(648,1121531562716209305),(652,122060220711062),(655,1013428127551529110),(668,123323420545420914151653405),(669,129661795582611912733114394),(671,64986884076261718724173974),(672,106115557138606),(674,74357203016031898994720918),(677,3542193746400837730332),(688,7416460411875863240837),(689,4575211414528572620828),(691,1153060607929049303),(699,130869466838948955157495813),(700,8301958157414907936913),(712,106389051208817216626221087),(725,93091900341310668878880793),(726,1071984270166769830),(727,138003139313814),(730,792308828851619089900059754525),(749,14020192097488217800741),(756,13208400242012121096262),(758,2393579375478567978635286018310166),(759,292187098531855315663392735270),(760,576949881706115761722038304918),(761,31132238211059700178616342),(762,11364527444034393939988),(763,75264708938390276567982230),(764,13423255699),(765,9187347844052901281940),(766,544968543952085012),(767,6641530511650326749316),(769,7933045790089287770231),(771,1333091880530944005),(780,19647295310230786880356356),(781,1787976884513071108),(788,123709152592029),(789,170980970782773),(790,1572913),(794,23690420312),(797,25233924184),(798,1711436585126035516),(800,11363568181163061559316),(801,26599061494868276557324310),(802,563016481123106876),(804,4612231004565740871740),(812,66800272769640569601360008),(814,9482513769128321556613),(848,115462144041108),(849,139102315454665),(850,1040455223410835663),(853,2140070034721686568964),(856,16911966261),(858,14020088509751603200059),(859,4464643526331426119697),(861,828761849185288349),(868,10330573015638421454853),(869,940942028867043206283848548388),(871,14020088509750529499195),(875,103367511432038939214684179),(876,1711436585126035507),(886,8560329695528098078856),(887,109959283679257),(888,1135044007711416385),(890,202317387923473),(891,11363739315200122454036),(892,213858904293420),(893,222652312633348),(894,224851335888900),(895,74355727132377067642077332),(897,216057927548972),(898,176478864670768),(900,11806353092076257017881),(901,52292129844532700460974216),(902,3547409),(903,213861052039244),(904,3579064707202257428485),(905,37782510927664364772392989),(906,3318037),(907,169328817659957),(909,1842001386330562566),(912,3449113),(914,3514649),(915,3547417),(916,122609976574111),(917,3383583),(918,202318529019952),(919,13023797650400015990804),(920,89464274048512063294210054),(922,222855504012178968679329153063),(925,3449129),(926,3481897),(928,3547433),(929,3542202753600092471326),(930,19647295278696243639926788),(931,217707194990636),(932,222657145061452),(933,222105241501740),(934,224854020571180),(936,208915598884956),(937,217901628124159125295114403848),(940,1715930835213123604),(941,2548009),(944,4611969778742104145949),(945,3547447),(946,77379554481081214960214046),(947,37479061875055253954797596),(948,14020088509750529450013),(950,2361467001749538963486),(951,292766964685094950),(957,3547457),(958,3252549),(960,2761029),(961,3252551),(963,3318087),(964,3318097),(966,1785067471473855495499211239268360),(968,3449161),(969,3481929),(970,3514697),(972,139103321915512),(973,126035018123768025208995866),(974,217709342736460),(975,3318111),(976,69521167673649961752739993),(977,4422080338314117699579800034803847),(978,29017540449518823783596048),(979,53174799123982751372015683383414931462),(981,1603450799382765588),(982,981902929958609095),(983,11363757363133736697901),(984,76472860093831350999777426),(985,2352977417766600089743441606639635),(986,36574359997397222918848544),(987,136901613322264),(988,195720318058549),(989,1783478785128718412),(990,1008928926910234782),(992,229252738285621),(993,9187519001181518635156),(998,15101304860),(999,10330573015088665640977),(1002,3416421),(1003,2089328376143321542758671344517151),(1004,3481957),(1006,15053106167432971141196),(1007,35667370448773167937093670),(1009,20106926413657970417878913085117505558),(1011,1134992872366907445),(1017,3481969),(1018,828750302635278469),(1019,900776556161851417),(1021,135802840621203),(1022,1072091135083756147224818647046),(1025,299617157098871720330024845329),(1030,11544076425),(1031,828761849185075337),(1032,162732083421192),(1033,126035128903311657187844116),(1034,1112499621228617881),(1035,911156513711604124449669333036),(1039,8389099573),(1040,109961364504585),(1043,217901628124159125295114387464),(1047,1441187618913198097),(1049,31133418946813199529541654),(1054,36573585040491343275065375),(1055,900819987945152537),(1057,1108003719926767687),(1060,4464643554369778188320),(1061,1153045213423935648),(1065,120960373112966),(1071,6973432276342260039763),(1074,31133418915280305019854873),(1078,7895918079571503816727),(1080,126041880231487654672637958),(1083,8389042205),(1084,6653175108598043257947049636864021),(1085,14020088509751603503195),(1087,4464508400198784040980),(1088,29319698045365499033976840),(1089,139104932602039),(1101,86321663197318),(1126,14765744324),(1127,123708212748436),(1128,828761849185280148),(1130,905307647540011142),(1131,110511187443849),(1132,3023205),(1133,12618009843414641926169),(1134,8302034753246343700625),(1135,3383639),(1136,3383607),(1137,3416445),(1138,3121505),(1139,2535603292888878138225496202870816),(1140,864776896871931929),(1141,11437373174605322534943),(1142,544759509646406076895413289100),(1144,31243166039176474523190042099626890989688601124886),(1145,12617996333166656643094),(1146,86321663099012),(1147,1333105625433161753),(1148,16846127252),(1149,1117002664724062233),(1150,11437512784544503603222),(1151,11437373172956055117855),(1152,87421443301508),(1153,115462211010693),(1154,115462211281029),(1155,1823973793681547270),(1156,93091568025196665124397081),(1157,1157562001754161216),(1158,106115691282591),(1159,7121271962204766388360),(1160,84628054139608548155506696),(1161,120960373399705),(1162,633901772974140978104672338052),(1163,206716306792473),(1164,1153045214564933792),(1165,141303955292224),(1166,201766424133708),(1167,6567757048903082606739),(1168,136904701452472),(1169,12986944725439058542621),(1170,141295566651456),(1172,544975689233932308),(1173,3514721),(1175,123709488013469),(1176,7932969247040450379935),(1179,123709152665801),(1180,8191322753158515671172),(1181,869283249036443676),(1182,2629943),(1183,84122639171612),(1184,1112492474403037332),(1185,120960038019220),(1186,11363716796102272516101),(1187,1121499673590669445),(1188,1139548159443697773),(1189,1603345246266236933),(1190,9187550532977523703905),(1191,10268876852),(1192,15200554017583478210592),(1193,3320765255823988736044),(1194,140754200223928),(1195,140754199961781),(1198,968384434159108228),(1199,206716307161176),(1200,9445872513898734166197),(1201,136904768676024),(1202,36574359871293684103659540),(1203,4464508412845046923284),(1204,14765711508),(1205,208915598884924),(1206,1711537191580508205),(1207,114912388489348),(1208,139102315061396),(1209,14832746653),(1210,1589806406750830624),(1211,8117346605888185802900),(1212,3416373),(1213,9076766473647195152519),(1214,1693419988264353845),(1215,292766964684947476),(1216,84628054391811227068342280),(1217,16980336836),(1218,15385737618081358192660),(1219,3449209),(1220,4464508418343074922528),(1221,36574285980734597969993757),(1222,106389051208818866430599241),(1223,3383655),(1225,950360688727212182),(1226,57429880105953286979477646),(1227,9076626847211916255271),(1228,119860861976724),(1230,9445746390018014355616),(1231,118207768879236),(1232,100615582834820),(1234,84122774044726),(1235,37783433413511579112767548),(1236,12147925126),(1237,292763114984939540),(1238,100615985537171),(1239,8117414157133750182035),(1240,1153060609606779084),(1241,112713432014996),(1242,83023128215684),(1243,202863116861448),(1244,84122639843460),(1245,10268876934),(1246,7416307274094698725521),(1247,175926223011872),(1248,7416419867933875028113),(1250,4612172457769041109017),(1251,66498299623210334916157588),(1252,15385147571206110281796),(1253,1441205211435073553),(1254,66499000599473590939918484),(1255,162732083298340),(1256,7416419867934143488133),(1257,10330573045875461005319),(1259,29319144643057582942240793),(1261,109957673066583),(1262,202318528774192),(1263,15790975927630359339028),(1264,3578961117264337936404),(1265,711652310518341665),(1266,2892105),(1267,240188176162202194881391362056),(1268,240188780625112002195978715144),(1269,31133160660864922755940356),(1270,9076811512392852299911),(1271,9076811514592211124359),(1272,139100905971886),(1273,486442088486084625),(1274,195721459195972),(1275,5679292587325270939500214579429382),(1276,13023964333070359429180),(1277,11363716799950899028004),(1278,127008492937417),(1279,1603349095094517796),(1280,1121496924677243028),(1281,1139531116677685405),(1282,869298094323531929),(1283,162730137034769),(1284,162731278073894),(1285,2535588435190149223542019976560672),(1288,309521583406480148304480174109),(1289,136901614051380),(1290,8117414157133615865989),(1291,217897094172621145327458762772),(1292,14020088513050674954285),(1293,29319698081411889782620168),(1294,26599319839374894298349576),(1295,1693422187488935991),(1296,6937351642939786918200585111257110),(1297,2393579375478567911080190888091673),(1298,115461875507333),(1299,869299744127836317),(1300,9445602261634255151261),(1302,12986944728738331615249),(1303,218254266122244),(1304,15348087403687419478024),(1305,6287762397439232959580875475959812),(1306,10330613578821393367057),(1307,120959433678900),(1308,4095636594410358423596),(1309,1040453574142902404),(1310,1121499673590669484),(1311,12101501009900731940872),(1312,1477234008990990361),(1313,66497856896837421320347788),(1314,3547445),(1315,240188176162202194881257144328),(1316,14020088509751603462227),(1317,14021128846213328175164),(1318,14430011540),(1320,32644576212324836968890400),(1321,1445724207111176252),(1322,2531609),(1323,11400484171913575432200),(1324,162732083421222),(1326,9187334333253817720985),(1327,963870386419851397),(1328,136904768413849),(1329,29319698081412990435008532),(1330,109960827248721),(1331,1121499673590669476),(1333,106390084249006641569308697),(1334,93696104744499372399837215),(1335,12987512183940916641824),(1336,10330573028283274960903),(1337,217899512208781867314793619476),(1338,11806479192864883712025),(1339,11437373174605322436639),(1340,240188780625112002193428520982),(1343,11437512780696078565398),(1345,103367511405016790554009622),(1347,11843206029682604687368),(1348,217897094172621145327458762760),(1349,1121531562716225717),(1350,169328347856916),(1351,162731277991944),(1352,299616551824215101229175857174),(1353,6287762396230307252567782931447812),(1354,62870636653085369849487502),(1355,15385147571205036277813),(1356,11437512798288398925831),(1357,126035128903311657187844132),(1358,135254830145686),(1359,1121520015226888373),(1360,1441187618913247249),(1361,140754468700308),(1362,113260906135695),(1363,26599061472350278420471828),(1364,1333105625097617433),(1365,77378373754333815486283921),(1366,1747438441694011396),(1367,1121531562246545592),(1368,105565935476894),(1369,1121520016703365304),(1371,1040455223679312073),(1372,118210789040275),(1373,299617156877488273446165331990),(1374,140754468741268),(1375,455616643811156765432854839384),(1376,4612231007314452586525),(1377,106389051190802268360810527),(1379,124825169939925362268364831),(1380,126456656355462),(1381,6789217068524942598277),(1382,77378373727311667630702749),(1384,9445872500153832251552),(1386,828761849185075332),(1387,9445746396066401747101),(1388,62871559003799854209179781),(1389,106390084249006641569603613),(1391,130305551278227),(1394,77378373745326616365760657),(1395,1603389777024663588),(1396,29319697991330000355401750),(1397,9076843046387410083975),(1398,115461875736729),(1401,118210654806169),(1403,1013430327111630998),(1404,12101501009900731924497),(1405,8523224525002509566087),(1406,1179697),(1407,117657408553009),(1408,8523251547150365376687),(1411,66497856797758229383905413),(1414,71939277553794800009076881),(1415,1711563579859804237),(1416,138548129792049),(1417,6494006103054195196039),(1418,139104932864148),(1419,1842020078028251140),(1420,139103322128532),(1422,115458654150789),(1423,7748461261260646940805),(1425,103366958029716727928602697),(1426,9187302795410767290516),(1427,16643973207),(1428,299617157098781635692355518496),(1429,7896021713497137275014),(1430,11074117764),(1431,1351821),(1432,4464508418343209238560),(1433,217895582757038166813528195080),(1434,36574359997397223053164576),(1436,1824010081726464031),(1438,14161068164),(1439,990891434092576900),(1440,9445872513899875238098),(1441,299617157098781635692221300768),(1443,12986944727637813362713),(1446,12986944727637813633049),(1447,1108003719926571031),(1448,7047444454062500708488),(1451,8117414159882596360340),(1452,66498041350778904472952980),(1453,1878069771338743844),(1454,12101501009900731924488),(1456,9445872512247319167157),(1458,139100570427549),(1461,106115355779217),(1462,106113677910032),(1463,224306882363473),(1464,1139540462862303411),(1468,196819964190775),(1469,106389051208818866430148639),(1471,1072082672713708317561820749832),(1472,3023129),(1475,58337607596435821894566047),(1477,1396163717401862163),(1478,11437512784544503373843),(1479,968380035039142047),(1480,36574359997409866497179656),(1482,106115690315806),(1483,869298094457921700),(1484,113944505517487427246546969),(1486,63140865388218693927560816063139905564),(1487,120960373399709),(1488,10330573038178879610902),(1489,9076667383459068944534),(1490,12986944727638820364320),(1493,7932964725840985636894),(1495,623996741465658408674394505376),(1497,16040730798),(1498,869283249304879120),(1500,2804229396311381688324),(1501,1153060609606557853),(1502,106389051208817217095868447),(1503,120959702040717),(1504,66498668612138854335643805),(1505,74356870952117822689525892),(1507,869298094457921684),(1508,118210990350469),(1509,118209782145156),(1510,1396146124343336982),(1511,93696104699460627078701094),(1512,940931148534666665823371108384),(1513,292173496603584993957834391574),(1514,7708197100476677857827067399290884),(1515,15976492720277657411637),(1520,299617157098781617547930419208),(1521,1459210814321369092),(1524,1603345245260062756),(1526,299617157098777113398815694868),(1528,120960709066900),(1529,12101460473106039095321),(1530,544983937114873876),(1531,99135496273110094796341256),(1533,108312969494662),(1534,1153060609539449013),(1535,11806479192865621934111),(1536,162730271219717),(1537,162730942341125),(1538,7121271974300132548756),(1539,154484605239304),(1540,207261163356168),(1541,26598139081100098409758728),(1542,299617157098781643939431104520),(1543,299617157098781643939431088136),(1544,36558191927280464109599749622318907532),(1545,122060220710935),(1547,1603350193397932105),(1549,9298167939327006572692),(1550,240186967199489069562191880212),(1552,240188780772721987431166410760),(1553,10367507070271575687200),(1554,110513268105363),(1555,968389382095954055),(1556,8302025738900263403679),(1557,217901628124150118095859662856),(1558,106115154485405),(1559,115462143901828),(1560,195719982514229),(1563,2941239),(1564,26598139090107297664516104),(1568,9076766473647598149791),(1569,195726291075125),(1570,8560226109437932347527),(1571,1139547607875911861),(1575,130305551278212),(1576,106389051190798420002734111),(1577,11437274089914821238809),(1578,115461875736723),(1579,15101305038),(1580,3088737),(1581,12986944728737324933137),(1584,1139547611433017528),(1586,1035950524204638342),(1587,7416419879479216906373),(1588,1139547610023387289),(1590,13221855397),(1591,8523301086194899755143),(1592,1035941177416278153),(1593,74355727132375417971966087),(1594,74357498236005664011919492),(1595,36574359997414817386799136),(1596,7010591510958125006983),(1597,6789217058628868120709),(1598,57430433512784046031290513),(1599,1139547611432755353),(1600,7932928714642126086279),(1601,1657384043010195473),(1602,905307647540011140),(1603,609136020496080754009288392838),(1604,6789122482486937452679),(1605,828749752879423623),(1606,828750302635262087),(1608,110514140446885),(1609,120960977502356),(1610,135254360244374),(1611,990902430484177044),(1612,56826890376898315890425389822840610820),(1613,8560329699926614810820),(1614,1153060608667033757),(1615,140754199945369),(1619,57128128270896396512624776),(1620,1603345246266908708),(1621,309520676712101926535528972310),(1622,68010194889103056108527801),(1623,1008916275814670423),(1624,4612231018860063162436),(1626,8389140533),(1627,14765670533),(1628,106389051208817216625811481),(1629,7268863942938726662278),(1630,84628054238688839737745430),(1631,84628386437720248095547414),(1632,84628386437726844896854036),(1633,139104932864184),(1636,120959769223301),(1637,4464643554372664180804),(1638,5903647236803349586053),(1639,8302025743298712903840),(1640,1441205211435089937),(1641,614076294640315697284754096276),(1644,7121271962204766388372),(1645,1040449725517054102),(1649,1607818055877165076),(1650,4464508422741792686088),(1651,1139548160517439645),(1652,2924853),(1653,136904097587350),(1656,1153058408234492057),(1657,140754200355017),(1659,14094540948),(1660,864792845495762997),(1662,15906414764),(1663,999917328669073543),(1664,11806353092075787255839),(1665,136904097587335),(1666,74357461301979076927676551),(1667,4095641104608263618604),(1668,29319919473868721944264729),(1669,11363757332347545362452),(1672,139102650998985),(1673,139102315061401),(1674,139102650605721),(1675,1153060607593439420),(1676,1139548157295960173),(1677,138003609215111),(1679,1116998273120780341),(1681,1265578023664386136),(1682,11806208974138932191257),(1683,120960708944025),(1684,968373436022988947),(1685,14765162643),(1686,127008023060630),(1687,1693419986250817589),(1688,999917328669024391),(1690,85766269313049),(1692,140754468610253),(1693,7674750867053080682629),(1695,14020088513050674995245),(1696,2695489),(1697,202317522141249),(1698,1153058409375342745),(1699,1040449724912705683),(1700,120960708747417),(1703,64987400661665223802036359),(1705,106389051208817217095598111),(1706,9187514498681872695496),(1707,1108007568822427798),(1708,7416419867933875028103),(1709,7416419880578728534151),(1711,139103322128580),(1712,828761849185206425),(1713,887310291930628229),(1714,1008928925903593630),(1715,120959769190533),(1716,900803496478711895),(1717,12080947341),(1720,1785067470869392585684748282830856),(1721,3800425643784830115865),(1723,1121496924677243037),(1724,463918595274367001),(1725,124825059259460919809728537),(1727,106389051217824415410806801),(1728,9445746396615620960409),(1729,12027736547755672788998),(1730,299617157098781617547930419220),(1731,29319845722921224125022216),(1732,195721459195957),(1733,13909241365938074451976),(1734,1697925786243924004),(1736,10330613578821393350673),(1737,64986552030352146263359623),(1738,1139534415212748953),(1739,4353895502397200285718),(1740,950360688592978068),(1745,1153058408234393753),(1746,1153058410314768537),(1747,1121523862712123545),(1748,106389051208817216156344337),(1749,84628054130599149541924872),(1750,12986944727638752878617),(1751,1693422187489009751),(1752,1139533865858891804),(1753,14764515349),(1755,1153045214430617760),(1756,1153060607593504972),(1758,139102650605716),(1759,139103322169492),(1760,206716306915383),(1761,77380587498732847067537556),(1762,1333122116966621191),(1763,1153060606586691772),(1764,124825059259460919339827225),(1765,9445746396615218036881),(1766,103367511405016790553796627),(1768,3615868112362147184660),(1770,37782510945687010491727904),(1772,84628054391834318557356052),(1773,5679292589441629160224149253193734),(1777,299617157098822182934153920544),(1778,1153060607928967368),(1779,1396163716931960851),(1781,8301904129062719357064),(1782,2454463750953551322596588447334417),(1783,117658348167263),(1784,12214804599),(1785,136353804632183),(1786,9297861653862831333392),(1787,114861087508183985141809188),(1788,14021128846213864980516),(1790,202315508604967),(1791,229255422582804),(1792,9298280544711793443000),(1793,122060220211335),(1795,103367511418528140332621849),(1796,30830486416546749686530052),(1797,123709689569425),(1798,12986944728738331992096),(1799,240187571441019956135555612716),(1803,14906410399176231149600),(1804,12101501009351378804804),(1809,990906280721301637),(1811,12986944728738600517705),(1812,162731278073864),(1816,1396172513494884405),(1818,4612176960270029504558),(1819,1333122118241878024),(1820,77380587498658620971843601),(1821,828750302635163781),(1823,270246217769156616),(1824,12101951369863938777113),(1825,846844681869239042170750574599),(1826,130875665845797499043242037),(1827,671102868958666805),(1830,968375085223272584),(1831,139103322169540),(1832,14765711493),(1833,139103322169477),(1837,103366958002694579468787734),(1839,25233924214),(1840,1112492474403037348),(1841,1333105625097601049),(1844,869295893689606294),(1846,6789122479188201316487),(1847,169328817643570),(1848,106390084249006641771118672),(1849,11363757363134139375652),(1850,7261394823090025093714254871494660),(1851,162732083355656),(1852,871608923153180822524267855880),(1853,9076653869361651925031),(1854,12101460473106039078937),(1857,175926223028284),(1858,14020088509751603486811),(1859,3320765255824458596401),(1860,123323420671523353388580896),(1861,14020088509751603191861),(1863,13909408048608418054221),(1864,7268845915344198598789),(1865,14906410399175895416861),(1866,120956212289669),(1867,1139540463197888669),(1871,2515249074903823188994761794166790),(1874,8782575547291691768124030245576754),(1876,25233924151),(1877,240187571441019947888413081617),(1879,98538375230493961570803760),(1880,77379554490089513994674333),(1883,846840451735679556586851041287),(1885,57430876234641815261855886),(1886,732891635495138166942170497028),(1888,1387144422915153940),(1889,162732083281928),(1890,16644907111),(1891,30829748465705265861550086),(1892,74357498236005667501957255),(1893,74356059178275094828253334),(1894,1013398437112299536),(1895,202317387915335),(1897,1333099027826524196),(1898,7121267459154894831764),(1900,26575585329),(1902,7121289988698641997972),(1904,725163654659670032),(1905,9297870650066969813079),(1906,123324010841229073163264048),(1908,1950091627557322772),(1909,76167972019532010070442038),(1910,98530332314965985953374214),(1911,11806335077677747380245),(1913,4340891265478408124039741680566296),(1915,55616491376532992417644676),(1916,869294243817373724),(1917,869283249036984348),(1918,7010591510957521100935),(1919,202317387923521),(1920,1819489987813892140),(1923,1819489987679658030),(1925,103366404595866019775832071),(1926,195721458909220),(1928,58337386136381010359820311),(1931,1387144422915194925),(1933,1657381293090275375),(1934,299617157098781635691885748256),(1935,1013432526336262303),(1937,8301863596116719902868),(1938,9076626847213997441172),(1940,29319956398883712532529156),(1941,31133418919791602167971862),(1942,35666890761360860283920409),(1945,202317387915312),(1949,7674777890300112265352),(1950,2361467001749404704798),(1951,51509978319474088833070657420919029782),(1953,8523220018653901873302),(1955,126456051982423),(1960,261235717630377988),(1961,1914090321282146352),(1969,1139540462795194525),(1972,140754199961753),(1973,495455336195817492),(1976,6789226065828122787972),(1982,2398346974698888437780),(1983,206716575621238),(1985,84629271876933285769805832),(1986,1139547610426384585),(1989,9445746389468392448153),(1995,84628054292730935486103572),(1996,702645111263600673),(1999,794784104799226842725912592391),(2001,1139547611433074913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743081 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x197c053cc9109f1 0x22bc0678f2511a2 0x26040ea806702be 0xce4174852d0222) (w 0x29a062cc2d10c6 0x2e1c457828f061a 0x9a413582bd00ce 0x1a7c121880b0e82)) (q (w 0x2e545d1832d0cbe 0x19c4340822910ea 0x22e429680371196 0x29e01383390632) (w 0x1a040538d230189 0x14b401b88cb0ce2 0x2db2053c0271172 0x2fb4154887500c2))) (q (q (w 0x3160e9852d0d02 0x21d446085511b59 0x3244104822109f6 0x19c03088af106e) (w 0xf9c196824304d6 0x3c945e388d10cbe 0x1d0449580c5019e 0x29c34f880b1012)) (q (w 0x232c33886810452 0xba445c852d006e 0x9c61688630672 0x9e217804b00a6) (w 0x1aaa029c4e918a9 0x1ebc06980db06de 0x291419186f713f6 0x29e16f86710ec6)))) (q (q (q (w 0x2214053880b143d 0xdc46586810452 0x232a053c1170a5a 0x18f2062c037143e) (w 0x271a09cc1990336 0x6645ad88630aa2 0x74c04b860b06ca 0x19c6ec8be1019e)) (q (w 0x19c43408229115e 0x202c39381171196 0x31440088e30faa 0x9c44a852d014e) (w 0x12c21788b9006e 0xe6c0e98b56812f 0x15443058b9c8293 0xf5c46588630292))) (q (q (w 0x1da43a5414b85ea 0x9240a589070336 0x9ac0678bcd0596 0x1a045f08f8304de) (w 0x1d8c08b88cb0ce2 0xdc40088e30e4e 0x29c062880b0e82 0x28ba0a5c2290a5a)) (q (w 0x55e1328ed91bce 0x6161c286130c79 0x1aac3b583c31719 0x9a412281850e06) (w 0x16c02a876902ae 0x55c0cf8df882af 0x232c338868103aa 0x3fc0a44185806e))))) (q (q (q (q (w 0x25459780a88293 0x11a446081df10ea 0x15b42ba857f06da 0x74c0c288630292) (w 0x238c3ea876307ae 0x1d0450388371002 0x14b405380c51016 0x5260a580510452)) (q (w 0x18dc30887bb0991 0x1fa43d486230c66 0x125c75787870f06 0xa84285824b04ca) (w 0x28cc36b84e31bce 0x16c02a811701c6 0x194c57384f8830b 0x3b14704419389be))) (q (q (w 0x142c209849708b6 0x10ec26b81930a12 0x15746d681568327 0x61406881931182) (w 0x16c0a48d85019e 0x10ec0a5805100aa 0x1fcc5038837012e 0x1f5447188df1256)) (q (w 0x202440387630e82 0x31440588010ffe 0x225408b80a705ea 0x1a5c11483d7004e) (w 0xdc46586710d02 0x12c21788b90a5a 0x23041888884804f 0x1c241f1836506ee)))) (q (q (q (w 0xa8437c409787be 0x178c20380970efe 0x300c5f48e6304d2 0x202c3a0877b0d86) (w 0x1a7440088e30faa 0x8a41b5837b0ce2 0x228c01b852d1196 0x10bc45c8681004e)) (q (w 0x20043ea89ff0096 0x232c11486710d3a 0x22e434080370a5a 0x177a04bc04b085e) (w 0x25c362864d0452 0x1a7440088e30faa 0xdc29688cb0ce2 0x12c21788b90d02))) (q (q (w 0x29e2ba8c96812f 0x22e401b860b1195 0x25e025842f012e 0x9e04b80270c59) (w 0x25e338855d1bd9 0x19c4340837d1091 0x10bc45c80371196 0x2cfc12040c58096)) (q (w 0x202c3a08ec28293 0x1dc45785290d3a 0x232c33886810452 0x52e02888b9006e) (w 0xb3c0abcc090d35 0x52c41b818580a2 0x232c33886810452 0x21d20a5c8b9006e)))))) (q (q (q (q (q (w 0x84c4bb4193958e 0x22bc4608575014e 0x29e07985290a4a 0x26841a7830716ad) (w 0xf5c2ba817d02ea 0x24040c9419b81e6 0x66c4608175134a 0x66e07988b90327)) (q (w 0xb141bd85531d55 0x2ffc5de8ac31c1a 0x21d46f788371542 0x84c0fd820f1182) (w 0x324c476419f9172 0x70e0dc8bbd0aa2 0x9ec15e8093106d 0xd941478b431396))) (q (q (w 0x1dec0d781b706be 0x20da049c69d1016 0x2644a980a9097e 0xddc54b40998532) (w 0x22120e8c239110a 0x6b41b283931536 0x2640e8827b0312 0x11a42c4858d0962)) (q (w 0x16ec5e886cf0b82 0x24c2a8857f0ada 0x1dec11481c310ea 0x24ac40088e31016) (w 0x232c338869d1012 0xac00280370d02 0x15d4142402b8046 0x67c0cd802b1182)))) (q (q (q (w 0x1ffc404877b1256 0x52c053869d1016 0x1a5c062886301e6 0x213c46586710d02) (w 0x10bc45c8037004e 0xd946fc402b8096 0x232c3388229036e 0x24e01180f303a6)) (q (w 0x3bfc6fe85891c69 0xb4425882690b72 0x20dc43a80950152 0x11a40fc81e5091e) (w 0x15fc2b686cf1182 0x8c04985510aea 0x1d040e98229003e 0x200447187d51016))) (q (q (w 0x201c3f988091256 0x232c33880a70d3a 0x64a049c0370d02 0x1ffc07981d30d2e) (w 0x232c33880a70d3a 0x22e404980370d02 0x11d423c801a8133 0x1c543a486fb01c2)) (q (w 0xafc3598eb7091e 0x18f44d3864908d2 0x15fc2b686cf1536 0x238c0ca80270aa2) (w 0xf6c3ff88df1002 0x1a74405874104de 0xdc34088cb0ce2 0x8a4025842f1172))))) (q (q (q (q (w 0x2405981490056 0x1440c2883700d6 0x8a405380930132 0x213c46586710d02) (w 0x10bc45c8037004e 0x55a00dc02b0096 0x1a04114805105a2 0x24e01b88cb0ce2)) (q (w 0x2a414480230119 0x11a47058095015e 0x1c2a011c5710aca 0x246b5823b011e) (w 0x24040ba80e701f2 0x23040498023050a 0x75c0f8883710ea 0x12c00d886303da))) (q (q (w 0x9c427842f1172 0x6da00dc02b03a6 0xc82011c1af064e 0x7642dd402b9e7e) (w 0x5da049c8630aba 0x228c2238885068a 0x26600d8027109e 0x1db204bc1ef012d)) (q (w 0x379c5c5858f048a 0x1ebc54c80df088a 0x1d8c52288df05f6 0x1ffc560896705be) (w 0x36bc44288951016 0x7c0b98345067e 0x1a0411480990016 0x228c013884f0ce2)))) (q (q (q (w 0x149401b88cb0036 0x10bc45c804b1182 0x3cc56088628133 0x22e401b88cb04e2) (w 0x9c427804b085e 0xc8c0dc8f3c814f 0x27ec52f87af0642 0x316082831905be)) (q (w 0x31444a833f02f9 0x1a041148447003e 0x228c013884f0ce2 0x29143b180a70036) (w 0xdc4658daf1016 0x316025842f1172 0x2f1c2ae885f0a11 0x1a0444a8ef91de6))) (q (q (w 0x213c1a288b90a4a 0xd142ae8abe81c3 0xe6c37383f88293 0x24340a488630297) (w 0x8e4070831914be 0x232c3408697003e 0x22e44608525006e 0x3864278345020a)) (q (w 0xecc04983450295 0x21d46f788f30642 0x22140708901134a 0x1d8c46f892b018a) (w 0x36bc40587ff1012 0x9c42786810d2e 0xdc465801b1146 0x10bc45c804b0a4a))))))) (q (q (q (q (q (q (w 0x23040538099020a 0x1f244c38dae8127 0x218c6f7855d0b76 0x24c0e98211040a) (w 0xdc46588c10a4a 0x213c025842f1172 0x24e00d88a3004e 0x28146f5828f1019)) (q (w 0x87c4428271068a 0x213c00d88a30126 0xe0c0aa401b804e 0x111c142857510c6) (w 0x6c45c80371196 0x10bc013884f0126 0x7b41f2401b8096 0xcfc6c9402786fa))) (q (q (w 0x24e11884a28097 0x2aa04cc6e307d9 0xa2c003809f00f6 0xeb43d882790446) (w 0x1b744ce86b90352 0x313c58c85730daa 0x121c23d84631ca6 0x167c28e8e4f02d2)) (q (w 0x2641a686950a36 0x16646ab407b89ca 0x2ae2988ba0814f 0x2892062c1eb1a11) (w 0x3cc43140e1881a 0x52e2b684f68293 0xdd44318d131195 0x3cc467415586ee)))) (q (q (q (w 0x6161a1817682e7 0x62627480ed09ed 0x232a0c9c3bb11fd 0x171c748419b9986) (w 0x2cf20cfccb709f2 0x32340be84f70042 0x6a6109857502e6 0x114c06386a11ac1)) (q (w 0x5dc646817d0012 0x31e27b8aed0b8e 0x323463685c709f9 0x13a400488d11ac2) (w 0x67a063c0c70cda 0x31e06384391b32 0x67e23184670b09 0x5d20d6c3350155))) (q (q (w 0x3cec17941c381de 0xc8a0e8c075099a 0x1eb428e41db8db2 0x344454e85a30473) (w 0x28ea11dc14309ca 0xc081423d883a 0x245407585fe8483 0x1b7c729807b157a)) (q (w 0x50c54e407b886a 0x27e42dc42798d2a 0x28d42638c2284f7 0x247414f428983ea) (w 0xa4617286aa851f 0xa6634781430bed 0x2b92150c2cb0c71 0x25a154cacd0616))))) (q (q (q (q (w 0x151c33740978a5e 0x30605e80c10a36 0xb160a186950a41 0xc8a179c6350b81) (w 0x1a4413142f98d56 0x98e3468262860f 0x19c4e989f71cf9 0xc3624e82628617)) (q (w 0x26f2188c41109f9 0x1bc22b43278262 0xd3e2318d64866b 0x21e20580870919) (w 0xcca1d6c43319b5 0xece34a82f1027a 0x3a521e1c0f71639 0x161c4f443db81ee))) (q (q (w 0xf7e28e851b0826 0x146a1f3c58b12a5 0x3f447a43ed8d22 0x340c4da8cea87e3) (w 0xa0e14185e287f3 0x153a120c0070481 0xf8a05fc4f5017e 0x23c056440b84fe)) (q (w 0x2dac1cf8a42885f 0xfe44b4443385ae 0x314221ac4e5196e 0x238c52544398966) (w 0x2f2c69644478faa 0x4c44874467881a 0x14742268c7088eb 0x134c256444d894a)))) (q (q (q (w 0x2dac1e48eba88f3 0x2c9c45c43c983fa 0x211406c885a890f 0x19dc43d448d90fa) (w 0x101e0088406893b 0x372a251c529181d 0x3b22256c2170aea 0x3392269c6930856)) (q (w 0x26fa283c53500ce 0x14d44524513950e 0x146e47d88b51ad2 0x2bea14bc693052d) (w 0xb3c01345218266 0xa742388952804f 0x1b3c1f283e10d9a 0xc4510447197a2))) (q (q (w 0x202c3b186890066 0x36aa2a4c7ff11be 0x274c51745a381b2 0x195c78545a787ee) (w 0x16fc2a98e0e8b53 0x1f22f5ce0d0b76 0x1a5c243462389fe 0x1666578058890f)) (q (w 0x9e2316c6e119e1 0x53c28d42798b3e 0x111634484448a37 0x17da31ac6791d15) (w 0x50c29f45f78d1e 0x13ae27589ee8a7f 0x1eba31bc6891531 0x4cc02546478cf2)))))) (q (q (q (q (q (w 0x4ce30184868097 0x2da186c49f0619 0x85421940b7882a 0x121e2988a628867) (w 0x307225cc2cf0971 0x1a045f6460383be 0x199e06987b28c93 0x3c72337c6871575)) (q (w 0x14ac3c646938d06 0xac629882b08d3f 0xeaa350c677152d 0x1a142f643ab8a62) (w 0x1a9e29187d68bdb 0x21c235cc53114f1 0x56443c46c592f2 0xc2e295830a82b3))) (q (q (w 0x1b362b4859b1d61 0x11a2368c37b0fc5 0x30c446346dd8316 0x1acc29b86c68de7) (w 0x18945d984548d8f 0x1896300894d0846 0xcbe19c83c7065d 0x24221e3cbcf04d1)) (q (w 0x11e237cc6790706 0x3ac69544798106 0x1c0e34a888e8e03 0x2d32383c44501c5) (w 0x22120d6c1f7035a 0x166c48c470b9b4a 0x1cce2cf84348e2b 0x174a2fbc5f710e5)))) (q (q (q (w 0x1d40e1476982de 0x1840f98c388387 0x2aa43ad831c8ed7 0x1dfe27384688eb7) (w 0x174a3c6c52b0399 0x4442fb47a98aea 0x15d466445f7820a 0x14362ba850c8f5f)) (q (w 0x153a3d8c7010011 0x29722b4c18b0ad2 0xf3452e47b385e2 0x1f264e88eea8f7f) (w 0x1f4e1e1866d1595 0x222a4c02f0a91 0x77c43f47d780d6 0x1f963dd85388fc3))) (q (q (w 0x1fa60718a2f0dfa 0x201627385651225 0x3662406c3bb1079 0x7e07c83c3003e) (w 0x339a418c1351ab1 0x26cc332866d0196 0x3fc2c083a909ee 0x19cc2eb8cca8197)) (q (w 0x162e2c5879c907b 0x6760af819d02c9 0xdec30b8a5307c9 0x2dbc18246178592) (w 0x3a242c6858908c2 0x86c4e043058a4e 0x1c3e3878aac8f3b 0x31122eec8d90bb9))))) (q (q (q (q (w 0x180464d48498856 0x21c6767850490bf 0x19dc2018b0f0945 0x10545fb44a38d02) (w 0xdac1728bd290f3 0x21f608b8f9e90f7 0x238446f8a830641 0x103c27e489d8d12)) (q (w 0x13941fc8c2e9157 0x7c41be871287f3 0x233e3458e008e27 0x234e259841513d1) (w 0x1304476c55d1971 0x3be0778ccc91df 0x27aa238c4710b81 0x236c08886d70d92))) (q (q (w 0xa82479c58f03be 0x77436842a18c26 0x11a368cd25021e 0x12040464047894e) (w 0x9d416b8b51015e 0x1d8c3a083c6811b 0x150444242d7848a 0xe761ce8884878f)) (q (w 0x202c3bd86710da1 0x2bdc2344481943e 0x13ac4f68468894f 0x16a62d4863689d7) (w 0x1b460ef858f0d71 0xe7a47dc56d1399 0x69e0fe81a718fa 0x23fe34085290d31)))) (q (q (q (w 0x1ee2484c3ad0011 0x4d41d6490d8c16 0x5ae0b587d2921f 0x3582148c2e70521) (w 0x3222173c2e90676 0x49e09387d380de 0x244e56a80e50011 0x1b0a481c0fd1205)) (q (w 0x29542d146c38eb2 0x1a1c6cb47598df2 0xe0c2fe491585be 0x15a62cd85689233) (w 0x15443608c4309f9 0x109c19a8008923b 0x32140ba43359a8e 0x15c44a149278386))) (q (q (w 0x3ca2499c0f9125b 0x32ec526493581a2 0xcc4798e089287 0x236c2df8e0d0922) (w 0x237c340858f1956 0x58c404892b0ffe 0x202c39385330d92 0x13b43d0403383be)) (q (w 0x1fd400482f11a8e 0xb12248c1371062 0xce444242c58b4a 0x10842ce84ae8673) (w 0xfc01e832c895f 0x2ae405387ac8f43 0x2212418c695027a 0x2b7c60848db985a)))))))) (q (q (q (q (q (q (q (w 0x19942a6836309f6 0xa1400441b5836a 0x6c5cb43638312 0x7600e80088a9b) (w 0x22c2459c0371165 0x1a5411d48f3806e 0x28544d780088477 0x8dc3c78b5c92b3)) (q (w 0x17602e840501b6 0x1c8c3f887910615 0x1304389824d1dfe 0x182c03e81f70a62) (w 0x247211bc2f500ce 0x1f545ad8dff019e 0xe4520430b8462 0x1ce43c78a8f0e62))) (q (q (w 0xc2c202c23100ce 0x1ec248ec36f0e27 0x3fc28647b19992 0x1acc2c488e68a1b) (w 0x13944dc8c2e91cf 0x358c07b8a4c92b7 0x139449083ad12b6 0x5060a083ac92b7)) (q (w 0xe141b882c312a5 0x239c5288403082a 0x7ac5238d871416 0x14c403384c10aba) (w 0x31a1c2c6770c16 0x1abc42780c781f2 0x225419e89570d16 0x6a607981a881f3)))) (q (q (q (w 0x210440f838310ae 0x21024bbc6ad0dca 0x25dc4c8c3430682 0x1a2c07c8885196a) (w 0x2bec00440f9912a 0xba407a80e51342 0x25de1bd874c81eb 0x21224cdc0651c51)) (q (w 0x390427e499d89ae 0x13143ba80cf0f22 0x267216ac82f05aa 0x1cc403388970c02) (w 0x20ac50a8009005a 0xdbc1858739140e 0x182c2f2881f06ca 0x32d42ba87010462))) (q (q (w 0x36cc3dc44c581f2 0x281c39c87d51bfe 0x15d426282171056 0x3e4118860b196a) (w 0x3e41a08aae81f3 0x2b5207cc8950d16 0x35dc2ba80ff050a 0x3e444282e9067a)) (q (w 0x2a7c45140f9912a 0xec451e4217912a 0x27457d813f1562 0x280204ec2e9067a) (w 0x27400481010036 0xcf449086bd0bf2 0x225407c821707ae 0x21dc65a8856813b))))) (q (q (q (q (w 0x221407c8895090a 0x31a403d409d813a 0x3e636f89571f0a 0x261416887391cc5) (w 0xc944228231114a 0x255c067888501f2 0x330c58a8573009e 0x232c6348f850dbe)) (q (w 0x53204ec895013a 0x1a8207cc23112f2 0x2c0207cc0f90aa2 0x2c7c617414d8796) (w 0x85e336821101e6 0x256a142cbcb1211 0xa121d8c895026e 0xf2e2c0828d196e))) (q (q (w 0x2f2c14282f10be1 0x17c633484d2898b 0xa4c28187cb0b7d 0x13040338167049a) (w 0x22dc45682310a4e 0x59e65a81f705a2 0x18e41b286651a31 0x1fe42c089bf09f6)) (q (w 0x33c24687770802 0x22041268a1b087e 0x8c4260853100ce 0x7dc0b380bb114a) (w 0x24720b3c88505a2 0x15c450881f0c16 0x17940b38897064a 0xcf444283410686)))) (q (q (q (w 0x2ec4264503912a 0x1e464c88845196a 0xcf444283430a06 0x21e42214503912a) (w 0x15414944438a46 0x1f0a48ecb170dfa 0x16ec2df85510962 0x2fa446c829e92b7)) (q (w 0x2dbc23085c10c1a 0x17944ad85890b1a 0x6c452c44618fd6 0x1d044df83e313a6) (w 0x11843e8877b0e4e 0x7dc1688527123a 0x19ec06980db019e 0x13da0d8c8850462))) (q (q (w 0x12342c087b10be2 0xd0c65a81b1116e 0xcf444280cf0c02 0x12c430188728363) (w 0x1186293884918de 0x15b42bf86ed08d1 0x14423087b10be3 0x12e444087e7106a)) (q (w 0x7dc300823112fe 0xcf41a1888500ae 0x67418244618a4e 0x221465a84608973) (w 0x18247b54461867a 0x16b4331861d0db6 0x1ec412d842b09a6 0xd941ba885b0b02)))))) (q (q (q (q (q (w 0x118465a897f116e 0x221416881f70362 0x140c3008895067a 0x118629384b88363) (w 0xc9402b86eb19e5 0xd041a1809d0362 0x140c44a833d110a 0xcf444283430f22)) (q (w 0x94c13741b1912a 0x1ce44df83e314b2 0x94e16882310ee6 0x354192cdbd1071) (w 0x37419240d5819e 0x100452640dd819e 0xc92269c0cf0973 0xc9665a884d06ea))) (q (q (w 0x179412984d30f82 0x264419e88850362 0x134e06788950686 0x213406e80d501bd) (w 0xcf444281b1196a 0xd0c4c884d303e2 0xc413740d5912a 0xc943e0873914b2)) (q (w 0x12e406a82d10462 0xcf444281b1019e 0x35644a89910686 0x3767cc89ab1071) (w 0x374192c4e50795 0x264465a884d01aa 0x225419e88850686 0x12a42d640d58362)))) (q (q (q (w 0x147428b832b08d2 0x7dc4d5888481bb 0x18040d688588657 0x10b425280dd020a) (w 0x13d42a8857d02b6 0x19542f084011306 0x94c4bc87d5151a 0x1794195867b0462)) (q (w 0x139419e88850d16 0x3540fb88950362 0x37406c886281bb 0x35444a833d110a) (w 0x228c44a81b1064a 0x22b206ec8950682 0x2d3c6c34253996a 0x94c2988067035a))) (q (q (w 0xdbc20241ad83ee 0x8c440f860b16b6 0x6b60d688971142 0x41435c88430ea5) (w 0xc96033853107be 0x94e0fb82530982 0x157414280eb10ad 0x15444508969196e)) (q (w 0x139467981ad04a6 0xcf4442868b0bca 0x27437580d50362 0x35644a834101ba) (w 0xcb433680c90a39 0x2412d89928193 0x3541d840dd850a 0x13143de8cb6835b))))) (q (q (q (q (w 0x13944b18ceb094a 0x27444a81b18d16 0x213a129c0d50372 0x94e44a8253026e) (w 0x2e3c1ae8afb1351 0xba4345883b0286 0xabc2fd835c850b 0x1a2c142813701ea)) (q (w 0x32dc25281b281eb 0x32d442681b389ca 0x35407a88851082 0x1a2c44a81430142) (w 0x3d612981ad1076 0x1a2c14c83cd0191 0x13b426240c98286 0x1abc07a80dd81ba))) (q (q (w 0x20ec0a1868b0192 0x6b406a889504a6 0x6b652b8a8c81eb 0x27444a80c90361) (w 0x6cc06e40c981aa 0x255206ec68b0d5e 0x1f444241b38dd6 0x28406e81b284a7)) (q (w 0x27444a868b0362 0xa4a064c0c901aa 0x19c29881f705a2 0x77c272832481bb) (w 0x8c406e8bab0363 0x221445784c1020a 0x32407a868b0c46 0x150206ec0d51242)))) (q (q (q (w 0x6ce1748947029a 0x22b443984c10361 0xa6c01c8ec68363 0x19c3a986430526) (w 0xa1611884c10a62 0xc340a984ab04c5 0x8544b98a4d085a 0x20b42728cb701fa)) (q (w 0x4142f2828510b2 0xe04118860b13e6 0x6c440f838306de 0x3d40a189211106) (w 0x3740d988850d16 0x225406a80c91796 0x77c389886a82a7 0x182c40f836f02a6))) (q (q (w 0x221444181b10bca 0x24845e580dd0366 0x3d444a80c90286 0x1b42064c68b01aa) (w 0x179438940dd8222 0x3d640f836f0c16 0x54e41a89250551 0x14c422185890512)) (q (w 0x7fc06980db00ce 0x21cc45080d910c2 0x54a0d8c4c101ba 0x6c43cb8727146a) (w 0x14c406c886103fe 0x130406e88731142 0x17d416e8e7a82a7 0x1c8c4bc873d05fe))))))) (q (q (q (q (q (q (w 0xf340a981610e3e 0x15c06e88a110e6 0x19ec118814f05ea 0x54e03385310982) (w 0x290417080390e61 0x1cf43c982ff0bea 0x58438f872312f2 0x19c298867b0462)) (q (w 0x370c24581b48073 0xe8c2c08bbb193a 0xe4067848d0363 0x54c44c88b70dc2) (w 0x225434585e50d2e 0x53c0b380f501aa 0x6c201cc2f50192 0x226445b848d0dc2))) (q (q (w 0x15c4654153819e 0x54e0a782f502a6 0x90c3aa873d151d 0xf3416e832d151a) (w 0x37445088730bee 0x19c0a782f500ae 0xe40a988b9020a 0x3d426080d5112a)) (q (w 0xbd4064814f02ce 0x13c45c4039915e 0x35406488cf00af 0x1c400440dd813a) (w 0x6140be8c8d0252 0x18e207ac0f3041e 0x216c3f780f515fe 0x182c40f83830616)))) (q (q (q (w 0x54e4228c7f116e 0x35fc41b80f510c5 0xe0c305830b0f8e 0x163c291884f103e) (w 0x59e34584c102a6 0x59c42689251ed1 0x218a0b3c3d70d2e 0xe0c42787bf042e)) (q (w 0x96c00441b1903e 0x8143d987f5065a 0xf340d8884d025e 0x54c027816710ea) (w 0x54e45784c10d16 0x2d6c3f986f51be9 0x37bc2df87c70f96 0x74c102821b0422))) (q (q (w 0xf3477e41678c16 0x32401c81528363 0x248406e889501aa 0x15042a6403981aa) (w 0x232a06ec2e9029a 0x37445188af046e 0x3764278921009e 0x148448981b3119d)) (q (w 0x248402780dd05d2 0x32401c88851172 0xe604e889501aa 0x19dc3ea88e31bed) (w 0x27446040c98c16 0x3647be40398072 0x80c16d409d86ea 0xe940db40d580ee))))) (q (q (q (q (w 0x53629188d281bb 0x1044d481710699 0x5c6168872c82a7 0xf5c3ec8f0d1249) (w 0x8c4546834d0eaa 0x100406780e705be 0x62427a84f7110a 0x6ce27483190d2e)) (q (w 0xe0c41b85f110c5 0x207c460823113e6 0x1edc49288850c16 0x1a5c1eb83470dca) (w 0x1a2c30086af19e6 0x20dc4e588c0836b 0x24040ba89bd040e 0x23843b9819310ea))) (q (q (w 0xbec45c874f12f2 0x8c40aa8d4701ce 0x22141a682df0cf6 0x228c27480050632) (w 0x1841678a88800b 0x11a42b286ea8327 0x1baa10bc45b0846 0x1b4c10b825b8b8a)) (q (w 0xbb4076831519ee 0x6cc27481b5000a 0x1a2c30086af0036 0x113a002c03919e6) (w 0x33cc375860b0a1a 0x144442788cb1146 0x154410bc68b0c02 0x1abc0d986d307de)))) (q (q (q (w 0x33cc01c868b0c02 0xa1465a8884850b 0xfbc36988a31196 0x1a2c30086af0366) (w 0xc52142c03919e6 0x38fa144c2ed01da 0x55403b8837059e 0x1abc18c88a3069a)) (q (w 0x144274868b0c02 0xa141448885000a 0x374214cc0390036 0x36c20086c30c9a) (w 0x9ac07586ab09f2 0xdbc1c1873910c6 0x182c40f8b5b0702 0xa641eb87b7124a))) (q (q (w 0x221416f867b0462 0x1402882850512 0x2cc27481b30aa2 0x1abc67980390d2e) (w 0x1600d868b0c02 0x1ce039806d0011 0x175427b80cf1ba1 0xdb420082b309ce)) (q (w 0x10ac4248459099a 0x218c03981b50f62 0x8c44f98383106e 0x182c460881f05be) (w 0x1b943db8925110a 0xe434b83d7068e 0x1a2c30086af19e6 0x8c46e840b3800a)))))) (q (q (q (q (q (w 0x2e0477f41b385be 0x1b6c431860905de 0x9c418482b900fa 0x13dc06781b3110a) (w 0x1bac33185d50ad6 0x100415984e71182 0x12c4266836d09ae 0xe4215884908b2)) (q (w 0x1a2c30086af19e6 0x1baa0dac0b31146 0x11741b684d71306 0x18040da8009081a) (w 0x6d6059800519e6 0x359c27e81010699 0x11f42e284dc84d7 0x10ac211800904d6))) (q (q (w 0xff2142c45d08b2 0xc54442829985be 0x5fc431894d0cd6 0x96c2b585810da6) (w 0x6c2e284f31182 0x24215845b1146 0x2cc0da8285081a 0xc64679868b0d5e)) (q (w 0x5fe30080050072 0x45c03085271871 0x13dc06781b304e2 0x22e433485d50486) (w 0x12844fe894d0b5a 0x100416784dd093e 0x24215845b0812 0x1a2c3578285081a)))) (q (q (q (w 0x1401c831919e6 0x23040fc817f0c02 0x2cc45181b5106e 0x17542ee8efe82ff) (w 0x232c15986770c16 0x12c40bf8f850996 0x1034004842b08b6 0xc640da82850802)) (q (w 0x1a2c30086af0072 0x2cc451800519e6 0x171446684d082ff 0x9ac3348c74836b) (w 0x1abc01c831909ea 0x7212dc68b0c02 0x19a42d684f9007e 0x11f426e86250942))) (q (q (w 0x11440da88c104b6 0x1cc3008cf30896 0xfe059800502fe 0xd9446085270325) (w 0x45c0f983150ae2 0x139c427834d08d2 0x2427c80750cda 0x22e4215842302a6)) (q (w 0xc6412d885f08aa 0x1804357801b0072 0x20dc05988a30d16 0xfc002817f00e6) (w 0xc54369821682a7 0x33cc00d855109e6 0x19ac3578319069a 0x2cc345860115d6))))) (q (q (q (q (w 0x54c206800900de 0x64e01c817f000a 0x1b6c46086091905 0x1de453a88cb1f0a) (w 0x218c39187250fe6 0x33c18480ff02ba 0x22e408b81930f86 0xd343318d2d03e6)) (q (w 0x1bc575803d109e 0xfc0a9840d0012 0x1440398837059e 0x1405988a302fe) (w 0xc6434586010d5e 0x19c5ae40058072 0x230400288af0a62 0x2ce3918793007f))) (q (q (w 0x23a4033853102ca 0x22bc17a80ff04e2 0x54e06788c1000a 0x19c29881f70359) (w 0xb7c4518005115e 0xe20bfc039110a 0x213c07988630532 0x23040a9888502fe)) (q (w 0x54e20088a3019e 0x2a2447082610645 0x19e41bb871d0602 0x7dc08b88cb02c6) (w 0x1a2442780bb00ce 0x5fe44282df0a46 0xfd20c9c9791cdd 0xddc01c82df05a2)))) (q (q (q (w 0x5d407787d6835b 0x8c04a8ca681df 0x2854207802508d2 0x20dc077890102da) (w 0x7940fc886310ea 0x233c0d681d303e2 0x139c27488851196 0x25a445c817f09ee)) (q (w 0x1445788a31182 0x22e402781530072 0x3be002815312d2 0x6b61a48d9909ed) (w 0x58a0dac58906a9 0x19c0fb81170166 0x148c07781ad109e 0x23040a989691172))) (q (q (w 0x14457801b0072 0x172a059c8a30802 0x74c70585d304ba 0xb545448413106e) (w 0x19c08b83650d3e 0x3664427852b062a 0x19b426f866909ce 0x25a427b81ad1172)) (q (w 0x6c01c83190d16 0x3be1688005115e 0x1de40278a751195 0xe42958dd90e4a) (w 0x54e00288af05a2 0x300c1ee81810e89 0x1cac39e8779037e 0x1c743918725048a))))))))) (q (q (q (q (q (q (q (q (w 0x4141dd815d0eb6 0x1ccc1d6858710ea 0x7a40a988b9086a 0x244318067005a) (w 0x13c401480ff04e2 0x62416880ef019e 0x14457803905ea 0xa605988a30802)) (q (w 0x330c36f876900f5 0x11a423d8cb51196 0x1421a86a50b32 0xa444280b31146) (w 0x13c35840b389e2 0x2cc0a9c8b901df 0xa444288a3000a 0x2cc4b481528167))) (q (q (w 0x144518029110a 0x398c7398f508053 0x1d8c3a08a450c6e 0x1e343ed80d301b6) (w 0x182c16f82310f72 0x1edc46588850cf2 0x1b94356804f068e 0x22bc1eb80390d16)) (q (w 0xc2c3c740b3800a 0x1edc305881f1cfa 0x14457868b0d5a 0x1d343f5829e82a7) (w 0x1fbc16b8e190303 0xe041b787db0f1e 0x182c40f8f0d0616 0xb7c26086890462)))) (q (q (q (w 0x22bc01c85e51196 0x1a2c17a8257000a 0x2d620dfc0b31182 0x30ac43181d301fe) (w 0x148c0338117070a 0x9c40d642178982 0x311c4658217109e 0xe40df8885068e)) (q (w 0x230400288af0036 0xd1c60240b38166 0xa420080b2835b 0x1ec29888c08167) (w 0x3c3431788cb1cfa 0x1e4c3ec8e290bc6 0xb7c54687550e7a 0x2214033867b0462))) (q (q (w 0x1ab467883470f6e 0x1445780390d16 0x33a4786421787ae 0x213a12bc231151a) (w 0x39c2098863018a 0x1074004851d0e02 0x1304208834f0282 0x161c10b86e51182)) (q (w 0x25a421a8cb7019e 0xa405988b909ca 0x100400288af0d16 0x221416f82568053) (w 0x2ca062c07d0167 0x2304062884f0cba 0x1a5c1eb86e5124a 0x13cc61784010072))))) (q (q (q (q (w 0x2ce002802909de 0x21d42de83bb12e9 0x7c413181310b0e 0x2664431842d094a) (w 0x1304375856b0b02 0x14457868b0b62 0xa427984ef0aa2 0x31645182d10072)) (q (w 0x159412bc6a51331 0x213c474832484b7 0x2304260868b018a 0x96c3758581115e) (w 0xa400284ef09e6 0x2ce27f80b3018b 0x97630586771391 0x1f32135c52b1bb1))) (q (q (w 0x232c45186eb06fa 0xa6e32e8884850b 0x89a14fc401037e 0xa7c45186eb0b8e) (w 0x97438f826b109e 0x2cc45c804f1196 0x22bc01c8c2f0042 0x13bc2a88401000a)) (q (w 0xfa059c02909e6 0x1e3c4278a750f9a 0x221412e83490ee6 0x154420082d1196a) (w 0x6fc45c403f8052 0x10041a38217110a 0x85e059868b0d5a 0xc9442782990e15)))) (q (q (q (w 0x218c45c84c103e2 0x2c542c0804f1182 0x89e451803f1196 0x1a2c05986ad042e) (w 0x13bc00288af0072 0x232a059c02909e6 0x31401f88b9009e 0x213a01fc8a3000a)) (q (w 0x31c3b9886314ea 0x1bac442825d0aea 0x22e402780ef1196 0xfc35782d1018a) (w 0x1544200868b1146 0x213a01fc0050052 0x2c40e9821b168e 0x2bf432c819f09b2))) (q (q (w 0x1f1c3f78639057a 0x230412e860b0982 0xf5c37086e5124a 0x30bc0108025007e) (w 0x100400288af0d2e 0x120c27984ef0aa2 0x89c01c403f8052 0x13cc2778005115e)) (q (w 0xa401f868b0d5a 0x13042988152818b 0x96c2c088c11196 0x6fc06c88b910c6) (w 0xf5c1a387b7110a 0x2cc01f86ad018a 0x100401484ef09e6 0xa600288af0d16)))))) (q (q (q (q (q (w 0x1ce43f785010301 0x207c5ad838106de 0xd1c3db88850462 0x123c356860b07ae) (w 0x230446584690982 0x15d42c0856d0afe 0x14457868b0bca 0xe0c365403f8aa2)) (q (w 0x2ba2059c67b0c16 0x23042528531020a 0x15ac2b9857d08d2 0x207427280b31196) (w 0x1d5452288b90fb2 0x8c406c8a8d0f1a 0x1edc44282df0cf6 0xfc43186ad068e))) (q (q (w 0xf5c01c868b0aa2 0x13d201fc005115e 0x8c43c640b389ca 0xd1c3db80cf110a) (w 0xe434586ad09fa 0x232c33b83d7115e 0x1405988b9009e 0x3fc0d640c58052)) (q (w 0xfe01f80c4818f 0x3c0415f824513ad 0x1b3c73c874912a6 0x1f4433b86171956) (w 0x1c9c46588e30f26 0x2ac027871f0e46 0x7dc05b868900ce 0x29ca05bc8af022e)))) (q (q (q (w 0x28dc067886306fa 0x8dc460847709fa 0x327c305884f0a56 0x3bc02788851196) (w 0xa400288af05a2 0x13aa062c03f1146 0x40446080090ae2 0x53c1a6807d00a6)) (q (w 0x14e45c84e50632 0x3dc03ec99f1211 0x14c427815381ce 0x139452689550166) (w 0x1a2c01f80c51172 0x54a01fc0290072 0x1cbc2dd405389ca 0x504082887503be))) (q (q (w 0x154406784e5075a 0x170c46085310b0e 0x14457803f0166 0xa45268053109e) (w 0x1f4452286f8818b 0x7ac2be85bb1196 0x129443182df08d2 0x17e405e80eb110a)) (q (w 0x230429880c50012 0xfe42c3853d0b86 0x1445780390d16 0x2cc2a884e5007e) (w 0xa45268053109e 0xe0c49589de818b 0x14c40f588cb0b76 0x170c23488c10afa))))) (q (q (q (q (w 0x129467585870a7a 0x2ba20a0c55109ca 0x50408282df0a62 0x221407e88630072) (w 0x14c42780c50202 0xa40598a4d019e 0x1a2c00288af007e 0x23043528c5680a7)) (q (w 0xa427280b300a6 0x14ac08b8f9680a7 0x3140778270818b 0x218c31e881d0e4e) (w 0x18a42a88285019e 0x22bc01c84f509f2 0x228c02988b9000a 0x1b7c465860b0dca))) (q (q (w 0x2212062c029007e 0x143788d6101de 0x1b7c02988b90036 0x19b401f86e51146) (w 0x19c28940c5818a 0x1b7c46581e906fa 0x45c00288af0a56 0x31442780531172)) (q (w 0xfc37288a30072 0x15d40778a36818b 0x1b9445180c510c6 0x22e401f8029000a) (w 0xbd41b440c580a6 0x13c0bf80b71196 0x230429180290072 0x22bc02988b9018a)))) (q (q (q (w 0xbe205bc14f000a 0xdbc0e6875d01a6 0x8c402e830b0702 0x31c44282df103e) (w 0x19dc305838510c6 0x45c05b88a3124a 0x1a2401f801b0d2e 0x31446085230072)) (q (w 0x1445780531172 0x32341cb817c8073 0x18e40798afd09f2 0xc2c1c187ef10c6) (w 0x182c118881f02ce 0x3664576405d9196 0x130402e8885129e 0x148c00d88a30f6e))) (q (q (w 0x1baa02ec84f1172 0x22e4027805d07ae 0xfc02980c51182 0xe400288af0052) (w 0x11a44b988aa800b 0xe61da887a8053 0xfe2a986b304f5 0x14e6de828d1135)) (q (w 0x17619082910639 0x174a05bc2df1d49 0x1f2062c5731bca 0x250c442407d81ce) (w 0x5060988386818f 0x3220a5c4e70295 0x238c30584470bb6 0x322c63d8ef682a7))))))) (q (q (q (q (q (q (w 0x45c43641678406 0x6b61a7841082ff 0x1d0a0dfc58704c5 0x1fc26d41cd9d0a) (w 0x71203fc6dd035e 0x57a0e2c5890aaa 0x85e3b8871d1dde 0x89e2b7858308d1)) (q (w 0x8de3dc846d0c71 0x18cc31c846f1a0d 0x976417882884b7 0x332213dc24b139d) (w 0xe6c44242858b02 0xa461a38884851b 0xa7e34684e50861 0x2212159c4651b71))) (q (q (w 0x14f46aa42bf993e 0x15ac159419f833e 0xb5e39785c085ab 0x26ca170c13119b1) (w 0x44401942f981e6 0x1a0429286d71b5e 0xce6d787ff11be 0x15fc0418b1312b1)) (q (w 0xc3621081408603 0x353a09dc13b0a31 0x163c01943218842 0xcae36385968067) (w 0x1202196c92f1109 0x3fc44243478776 0xd3633c88128693 0x22121aac2031999)))) (q (q (q (w 0xd0c63942ed85da 0x37607f80dc86bb 0x9f207fc3451109 0x34b213ec1e901b2) (w 0xc3c4424345826a 0xc4e1898884861f 0x221219ec33d1109 0xe644424369871a)) (q (w 0xc5618a8884870b 0x40a18bc3171109 0x3ec442410385ea 0x396072888481f7) (w 0x2212076c0ed1109 0x40444243098612 0xcee19d88848203 0x2212174c2e91109))) (q (q (w 0xe4c44242eb85d6 0xd4617a8350870f 0x22121c6c3a91109 0x299c44240f181e2) (w 0xe5e37f88848727 0x22121ccca011109 0x2344442439b95e6 0xea64f88884874b)) (q (w 0x2212157c2af1109 0x3a444243ad9556 0xec65b0888481d3 0x22121e5cb2b1109) (w 0x2e5c44243dd901e 0xfbe5e0888487bf 0x22121facc251109 0x1aec44243f9920a))))) (q (q (q (q (w 0xade15b888487fb 0x2212202cc671109 0x2584442440f9976 0x10ae69488848847) (w 0x2212221cda31109 0x358444244479b2a 0xebe17a83ae8897 0x2212227cbc91109)) (q (w 0x35dc44244519a4e 0x11666d3888488ab 0x221222dc5611109 0x2afc442445d9cc2) (w 0x11b64a0888488cb 0x221223bcb651109 0x2054442448197fa 0x12364ab88848917))) (q (q (w 0x17fa05dc2f50175 0xae4442448f85ea 0x128676e88848573 0x8a0c4c1891109) (w 0xbd403d402385ea 0x90617a824080f7 0x2212254c8051109 0x3664442432f865e)) (q (w 0x32e06588848957 0x221200fc01f1109 0x2a2c44242e785ce 0xbd617a8cd28973) (w 0x2212144c2891109 0xd8c442416b82d6 0x1316499888486c7 0x22120b3c1671109)))) (q (q (q (w 0x37444244cb973e 0xefc1e0874a81bb 0x437d8719024a 0x49603185a28003) (w 0x1cda269c1d51251 0x36c4a244d787aa 0x136e16885f289b3 0xa9424a8b0f12a5)) (q (w 0x125630581711dfe 0xc5226ec3bb07c5 0x314a175c2eb070e 0x150c0c74387927a) (w 0x139e1b5897689bf 0xcd62138d3b0669 0x5461c0823502a1 0x116a11accc911e9))) (q (q (w 0x139449b445b843e 0x1394613885289db 0x13bc276883089df 0x13c6728800889df) (w 0x231a281cab7118d 0x11a2286c4e50d4a 0x139449b850d0a06 0x147c05f84688a07)) (q (w 0x139432d8cb7091e 0x182c41e40bf89da 0x29c11c450d9196 0x129a0a3c4eb028e) (w 0x232211cc4290a3e 0xc3a253c4010a1a 0x1b6c253430f8036 0x63413b835f19fa)))))) (q (q (q (q (q (w 0x32b41f9830e831b 0x9d415687a30446 0x97c66784af0c4e 0x6342a7846909a2) (w 0x8e428a803d0086 0x32dc27a81030012 0x196c330867d0d1a 0x179427784e5028e)) (q (w 0x355a021c4ed0a06 0x147c2348599017e 0x13b40038189017a 0x10c11284f0817f) (w 0x13ac0044043817e 0x2409a8238817f 0x51e2768d6701ce 0x1b6c443836504b9))) (q (q (w 0x27d430488931d2e 0x252441e418d907a 0x6342fe83650a1a 0x202c400877b0faa) (w 0x33c46486750d36 0x213c28a88dd0cb6 0x13d420084ed0472 0xcb433e868d09ca)) (q (w 0x13bc28181470086 0x10c0758cc90012 0x332407580bf028e 0x13b427281470086) (w 0x231a021c4e509ee 0x2f433e84f9094e 0xa7c28f86a50862 0x15942b984e508d2)))) (q (q (q (w 0x720a3c0430ae2 0x7627984571c06 0x231c27284a709f1 0x1a94218867d003a) (w 0x13443d6829f0b3a 0x15942b984e508d2 0x760a380430ae2 0x1014093894f02ed)) (q (w 0xc4a021c0ff040a 0x47419141278cc2 0x27444d041478492 0x48c33283ee831b) (w 0xe341a485810196 0x284c093870a8197 0x88e2748c2e8247 0x247a112c6050d5d))) (q (q (w 0x11f42c2423985da 0x97e1618f1a84bb 0x9d61c1855d0699 0x97213bc4cd0789) (w 0x146422b815b0a7a 0x1bc09a84290642 0xa7e6c5897c84bb 0x5fe15d817f1115)) (q (w 0x57213bc06d04ed 0x57608b824b180e 0x1c842d380d10339 0x6744e9871a855b) (w 0x263c2f48504833b 0x163430f841b11be 0x18445248f2c861f 0x149c70688e50ab2))))) (q (q (q (q (w 0x85450a43218b1e 0x12e21a6c5810746 0x102c598435f8d1e 0xa0e1438282871b) (w 0x142408915118d 0x22e408b80371192 0x11a2143c01d0dc6 0x2b442b98d8105aa)) (q (w 0x1b8c143884f043e 0x5a433289b0850f 0x1b8c2b98463050e 0xf162d084ce82d3) (w 0xd9442786ef12c9 0x159c06784691b8e 0x1b8c72784e51632 0x1a0c0b482df050e))) (q (q (w 0x1e620b4c0371172 0x5a614381690132 0x3121f7c6050d51 0xa1c3718169043e) (w 0x5a61438056818b 0x394c6e38189017d 0x196c33281691c9e 0xe7437185730846)) (q (w 0x141e740bf818a 0x10ec2b9804f116a 0x31601b88b8809f 0x18345dc404f809e) (w 0x462f085df0022 0x5a62f5843907cd 0x62606d805b1665 0x5942f38f530e45)))) (q (q (q (w 0xb440338487154e 0x1dec238428783ee 0x24ac40088e31016 0x10a464a43cf9012) (w 0xfd41fc8009133e 0xf9e27280ff0916 0x30bc1e18deb1181 0xf9c272894f01fe)) (q (w 0x137c21543e79172 0x103c004828d06d2 0x3fc170839b08a2 0xe742c242e1929e) (w 0x380c64a853d08da 0x5e4734821f0082 0x253c07f8135191a 0xda6228839b0906))) (q (q (w 0x102e3058d8d1efd 0xb82207c28d062d 0x108e07f8369003e 0x22bc41b809710c5) (w 0x844214c21b012f 0x108e21188b88857 0x22e2218c94f02f1 0x22e409a82e1089e)) (q (w 0x10c621180ff0862 0x306c29e81911129 0x16c422884e501e2 0x10a40be44638d7a) (w 0x118c34180ff01e2 0x22e42118431129e 0xda406340f187ce 0x232c1ce80ff129e)))))))) (q (q (q (q (q (q (w 0x44a063c8b901e2 0xda417040f1986e 0x31e06388c88227 0x44c221829b0735) (w 0x39b2063c8b9018e 0x6c25041138436 0x116c1fa80088537 0xb8607f821f191a)) (q (w 0x3fc1b4c01b0895 0x323406384ff0796 0x59c10f80ff02ee 0x323403c439b81fe) (w 0x87c07f8deb003e 0x19ba170c2e10736 0x14946f1439b8496 0x131c0f788c90ce2))) (q (q (w 0x157406384ff1be6 0x218c41b839d1196 0xb84460828d057e 0xafc02c43e78536) (w 0x232202cc17d00ee 0xafc43184891422 0xe74465828d06ca 0x13fc07f82b71bde)) (q (w 0x86c4608059018e 0xa6c06380ff07ce 0xf2c1b4405985c2 0xfcc07f8c8d02ee) (w 0xa6c02c80c709fe 0x5f400f8078818f 0x3fc0218167191a 0x164063829b07e6)))) (q (q (q (w 0x7c00d82e6803f 0x10e10287d2803f 0x287200fc94f003d 0x1b9446040598496) (w 0x4c42268474818f 0x3fe346834b000a 0x1b520b3c62d1195 0x59c02b429b9682)) (q (w 0x3da444a40579196 0x1f4215bc8cb0dc2 0x78c25885bd1c8a 0x109413b8def08ae) (w 0x1fec004806f0086 0x11a40708d13003e 0xa6c2a882d50d46 0x59c63f865b0cbe))) (q (q (w 0x1b841a58057056e 0x1f5437940439196 0x5e408283230eba 0x10c20084f308a6) (w 0xa6c6a2867d000a 0xb7c63f865b0cbe 0x15c15b824b003e 0x230446586e10696)) (q (w 0x14463834b0336 0x15e0678d0a8087 0xd2c108818d1cd1 0x139407f896282cf) (w 0x15c0bb40ff8696 0x21d443182050706 0xc8c082811f1cd2 0x10c00f82df0496))))) (q (q (q (q (w 0xd2c00288c70d0a 0x2202bc7550ebe 0x1ecc3fa818d8f42 0x2e54102812f05b6) (w 0x66e1a5889510ea 0x16fc41b80f50911 0x66c0dc858f145a 0x3da406384c10a46)) (q (w 0x18f20cdc34b112a 0x59c43183830aba 0x66c7b488af018e 0x1f2c3058057112a) (w 0x15e021801f1032 0x231c00f8d890085 0x15e02b87d9000a 0x139422683c3133d))) (q (q (w 0x16f413a87c682cf 0x161c0678a650aba 0x5e44ae88630912 0x32547348ceb0226) (w 0x10c00f899f0012 0x393467880c701fe 0x14181896302ce 0x31e02b88b90696)) (q (w 0x33dc108819f0b09 0x3dc0708cb702fa 0x139455980430d7a 0x22e4181896302ce) (w 0x31c002834b00ae 0x161c63b88ae8087 0x4cc33a8191184e 0x7c46488951182)))) (q (q (q (w 0x74c10f81350086 0x3934004813502f6 0x31e6bf882280af 0x38636a83f30db5) (w 0x38207bc0431191 0x25c46540ff989e 0x3fe34180ff012f 0x23020b3c919117d)) (q (w 0x39a468d821f01fe 0x3dc09a817b0226 0x6b207fc4f500ae 0x4d40bd821f08ea) (w 0x23020cdc0ff09ea 0x67e09a817b043e 0x299434d8c590b79 0x1a0c0bd81d30226))) (q (q (w 0x67c2c3801f0cea 0x3dc0cd81350aa2 0x1a0c04b419b80ae 0x25c0b38efa812f) (w 0x66c69880ff02b6 0x39a402b801f01ee 0x33c0bd821f0226 0x38204bc13502f2)) (q (w 0x24c304840104ba 0x39a416f88c70116 0x16bc00f80cf043e 0x5ec0bc8e4d12ba) (w 0xe0c4654093826a 0x39a443180930bfa 0x4d40bc801f019e 0x10c48780971192)))))) (q (q (q (q (w 0x351c004409380ae 0x9f414e809a812f 0xbc3bd8a4507c2 0xa7c6c28b431016) (w 0x3641ba86750d3a 0x21bc0ee8846805f 0x38609b814313c6 0x3de0f881e510a1)) (q (w 0x240f680711049 0x1c441140ff90a2 0x3fc0eb81e10012 0x5dc646817d0252) (w 0x3fe19d894f03a6 0xcec07f894f1e45 0xcec17483dc81ff 0x74c0be80ff01e6))) (q (q (w 0x3fe19d80ff01e6 0x21d407f81e51181 0x3fc4604113825e 0x59e0f8893e81ff) (w 0x3fc0b3833b02ed 0x213c07fc11303a6 0x59e43a81dd0227 0xf4c5fd813f18f1)) (q (w 0xff44d684fb024e 0x197c17485750692 0x4fc1b1419b82ce 0x15d41a48313072e) (w 0x4fe0cd816705d2 0x4fc42781f71181 0x3fc4278d3501fe 0x3fc69a884e827f)))) (q (q (q (w 0x3fc0e980ca81ff 0x73c19481ca8197 0xf4404480dc8337 0x27d4463408987a6) (w 0x18ec40087d51196 0x197c27d84011192 0x3d0c05682a7066e 0x22406e81c1038e)) (q (w 0x1b3423480830af2 0xf141a482e90b9e 0xcb428d81d30aea 0x1ba407f84ad0226) (w 0x4fc19e83d70196 0x166c047819a8113 0x1fc23480090316 0x12b41e2808909aa))) (q (w 0x74c2ba8349135a 0x4fc19e86e901fe 0x7cc41b83d70196 0x44c0fb88c10226) (w 0x7f82ce 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1744443222983347055652775141621764),(2,2040039),(8,881448370435845697386903052294),(10,162730942308357),(13,165),(14,15101255881),(15,12953264180),(17,5111711971772292256281481385705525),(19,1441220604597608465),(20,981897979001733253),(21,6287839150326353045505053701685270),(23,2454463742489889818002292067213316),(25,37783396411919996863897625),(27,16979533911),(28,37783285587324972227100694),(31,309520072249205631669158674492),(33,16711688345),(34,62266801009150399167463567),(35,126457260597391),(36,139103321989303),(37,7932969247039242313863),(38,1108003719927357575),(39,139103322161225),(41,139102650605702),(43,532377692619515245143385997366),(44,255042247412627711523987783688),(46,93696104730988572913614852),(52,31133418915280302805082134),(57,110510717673609),(61,76473745582602129738235957),(62,8523364151432687296644),(63,100609676443681),(67,71334740861516989435453573),(69,126451085402165),(70,3914977999496187675971710406951044),(73,532377692619515245143386022020),(75,8523364146484884848772),(76,1139534414206214329),(77,6247269378149671555080554283057156),(78,35737684910105),(80,1108005919286091926),(83,1108009218089869462),(85,10330613570575525945366),(89,14765711556),(90,1139534415212847257),(91,1072091741612755342788577910837),(93,1139537709519003701),(95,139103321989175),(96,74357276821027540949966995),(98,16980295801),(99,7139794461302553625738899305521180),(100,229256563490852),(102,968374535534575763),(106,9187383872848443678865),(111,1033125766064871882756),(112,8265109719557211693089),(113,1918587496001439842308),(114,84122639949876),(116,968361341596360756),(118,10000425012),(119,109957001781301),(120,1400676115538296887),(122,9187307311654644162705),(123,711654509541597217),(124,229256563490869),(125,86321663090740),(128,10000310324),(129,5756068780064155664437),(131,27203708975695270909239300),(132,3568500362638839884208764611430610035770843142),(134,10330856773201271357448),(145,9445854452216728027188),(146,84628054328772926913060881),(147,1112490274037334068),(150,1059703877337261229278270586909),(153,945838394180575351),(156,14020088505348523270165),(157,999917328065093779),(160,968387732626989209),(163,11437512780695877181447),(164,10268876828),(165,14698127508),(166,29319919505397218072068104),(168,68726389383213),(169,229258107527228),(170,945840038749904949),(171,4464643554368637141000),(172,812155164623748544738120376341),(173,16980353230),(174,255041944258722993297797840904),(180,479138343779727127840355885847298164654111),(181,6789090952890425581620),(184,202318529019969),(185,123708212748441),(191,963870386418819095),(192,911156513674665599205256839212),(194,9187302795410364612756),(196,26598581879521260597354501),(198,7010591510956178743428),(200,122060220588185),(201,229252201357362),(203,4280131070490590060580),(206,123622995628641709984055321),(209,1612353544697462839),(211,477902286114173899521553211533),(212,123707407442073),(216,7121271975399778410631),(217,441390150569074708),(218,103367511445551387431854102),(223,136903627685983),(225,7416311779893550694533),(226,292183169080179185646930468886),(230,7707625169460289804110643864371230),(232,62569327638966539927036037),(237,7708083209995277477868291091644438),(261,9445854488503766229175),(267,8356583040150561682889593881567254),(273,109961096093828),(274,1121531562582147256),(275,139103053660317),(281,126452226252853),(282,990902429477412998),(283,13578406979096369602608),(284,5866771763054439981108),(285,1139528916715102367),(286,1040453574142976132),(288,702645114753835061),(294,15680169360200384913416),(295,11437445232199360462895),(296,3800425643783823237127),(297,53332085735449),(299,8523409191831168762004),(300,905324690440110213),(301,911156513711617640744901541932),(303,202317052379183),(305,136904097587398),(309,10330568534580795744276),(310,13578136763118928650248),(312,9999646744),(313,2361467000100271521822),(314,15385147560757058314260),(315,932355636938809479),(316,123709488029855),(317,1333122118913024036),(320,1697920838105669670),(321,1603345243582210093),(322,139101711081605),(323,31133418919783904646995988),(324,103365100068916),(326,106115556941876),(327,111225160360682450720505932),(328,136902151184436),(329,26598139081100098409775112),(330,4464548966684519112736),(331,8523251546600273862791),(332,436884901674262557),(335,299617156065606323433237544968),(336,202318528774189),(340,77378373727311666556936337),(341,106389051217824415813468177),(342,1042469140390456946421672419353),(343,9076626847213594787892),(344,240186664672854735527751106568),(345,140754468700379),(348,16979828788),(349,819741999438700567),(354,7933045821429597528223),(355,1441187618577834016),(358,1441220604597878829),(362,17181941979),(363,240188176162202172338383011860),(371,100616321048628),(372,12282388532),(373,842263300809064500),(374,12013690932),(375,84628386433217747979804692),(377,4464548965585007542304),(378,614076294640225621443714646069),(380,112713432015001),(384,507612242114533903334986981521),(385,16712130646),(386,123323420671523352918360089),(387,127008492937414),(388,103916265185332),(389,1878069771338489909),(390,968387732828315801),(391,124825944770735951581995087),(392,990904081630527620),(393,828760198978109492),(394,846774597487591476),(395,846777896022474804),(398,1396149973036613654),(400,2535593389368157981768329250201625),(402,609131486839280785675740512281),(403,7933005262641651941521),(405,7708182245198346467272443466055710),(406,123709487816756),(407,74356059173768746019110964),(410,8523364150336397279385),(412,106115288719412),(414,136901614297140),(418,1040449724912705671),(419,37783396371375504448806937),(420,10537312308),(422,1139516819134095493),(423,123160269267102),(424,1116994424628510773),(426,5866753748655930482821),(428,11437512783995016241190),(429,1441187617906622493),(430,75264708893351529837396103),(431,136904768413748),(438,119860794826897),(447,7221384605553645933915271371866116),(450,106115557072948),(451,11843102459536431374361),(452,106389936675052402558369821),(453,9335174032859615469768),(454,96718530077588677185609760),(455,900803494868099159),(456,77380587377133459648798865),(457,1121499673590530100),(458,1441220604597608473),(460,1121496923536261172),(461,4464607518427477106710),(462,139101174472756),(463,106115557081245),(464,563016479780806676),(466,828760199582089268),(467,106390084249003342296588320),(468,139100905914420),(469,3579091728798947942420),(470,77378373754333814076874804),(471,1135012671898640437),(472,9445872512247319167028),(473,968375087236694163),(475,1783461190794838047),(483,106115557081140),(484,58337201659966613343051918),(487,513166580857209044413112824373026184724512),(490,15237474507535237423148),(493,120956547833989),(495,869298094457782324),(500,1787970838340345860),(501,1153060607593316540),(502,1040453574143393942),(503,1153058410315169992),(504,10537312390),(507,10330573015638689914885),(508,115462210887732),(511,11437512807084491972630),(514,7416419867933874888756),(515,1459208065542299657),(517,563016481794392100),(519,7121271964953813876788),(526,118208171532420),(533,495234352325489227022390444129),(535,62870636594538024132509831),(537,66498041319241612252029068),(538,136904097628375),(539,1035942826683719814),(540,106389051190797869844267039),(542,2509049960989184098336),(543,130868618288730361081012232),(546,12617996333166656675859),(547,1139534415212519476),(551,118210989957172),(552,120960708714548),(554,1121496923536334900),(556,1121523861571182644),(558,1112492474402897972),(560,871594417076403652993359224852),(562,455606669324576701302002352180),(563,1040449724913066167),(571,139100570230836),(572,61964864567030738534408327),(578,136904298733751),(580,86871888371745),(582,140754199961652),(583,5756068781163868618805),(584,7933005276387560652953),(586,7708226880855558838062410000449580),(589,202316515500080),(590,1711436585126076507),(593,940942028867065712736106782728),(594,1108003719927685270),(596,123709756219444),(597,950360687451996212),(598,1153045213155139729),(607,106390084249003342296252433),(610,1013422629590343732),(613,120960373202996),(616,123709689569481),(617,4464440845654886129684),(619,10957829882434621448236),(620,11363716796102272557061),(621,3800322047248498425878),(622,11806208971389683367967),(627,1842040971433844782),(640,1333105625433235481),(643,544975691784421401),(652,122060220711062),(668,123323420545420914151653405),(669,129661795582611912733114394),(671,7932969247590541836447),(674,74357203016031898994720918),(676,13909241396176657391623),(677,3542193746400837730332),(689,4575211414528572620828),(692,9224385467181551575197),(699,130869466838948955157495813),(709,14610258207773857251359),(712,106389051208817216626221087),(723,983009019246983750046728790034),(724,103374594954741095223189511),(725,93091900341310668878880793),(727,138003139313814),(730,792308828851619089900059754525),(758,255042247670868609510366560278),(759,292187098531855315663392735270),(761,31132238211059700178616342),(766,544968543952085012),(771,1333091880530944005),(780,19647295310230786880356356),(781,1787976884513071108),(789,170980970782773),(794,1711436585125765173),(797,25233924184),(798,1711436585126035516),(800,11363568181163061559316),(802,563016481123106876),(803,1387177408264028205),(804,36574286079797845108662292),(819,287228688692211925017509961747),(841,36574286084320138178715680),(848,1878069770264739893),(850,1040455223410835663),(851,255044967754007788318894637087),(853,2140070034721686568964),(858,14020088509751603200059),(859,4464643526331426119697),(866,15384926870631891771398),(867,14020088509750731038780),(868,10330573015638421454853),(876,1711436585126035507),(891,11363739315200122454036),(893,222652312633348),(894,224851335888900),(896,14765236371),(897,1112515566226948150),(898,176478864670768),(899,56826403584211639903837200118647406596),(900,11806353092076257017881),(901,1153058410314539060),(902,3547409),(903,3320765255824928448516),(904,3579064707202257428485),(906,1153045214363123871),(907,169328817659957),(909,1842001386330562566),(914,3514649),(915,3547417),(916,122609976574111),(918,202318529019952),(922,222855504012178968679329153063),(925,3449129),(926,3481897),(928,3547433),(929,3542202753600092471326),(931,217707194990636),(932,222657145061452),(933,222105241501740),(934,224854020571180),(936,208915598884956),(937,217901628124159125295114403848),(940,309511608144956658305802051592),(944,4611969778742104145949),(945,3547447),(946,77379554481081214960214046),(947,37479061875055253954797596),(949,26598766324445098597859345),(950,2361467001749538963486),(951,292766964685094950),(957,3547457),(958,3252549),(959,14161658060),(960,2761029),(961,3252551),(963,3318087),(964,3318097),(969,3481929),(970,3514697),(973,126035018123768025208995866),(974,7416460413524660895889),(975,3318111),(978,29017540449518823783596048),(979,53174799123982751372015683383414931462),(980,1153045213624926365),(981,1603450799382765588),(982,981902929958609095),(983,123708548292741),(984,120959769223302),(986,36574359997397222918848544),(989,1783478785128718412),(990,1008928926910234782),(996,41874759087165481264996435036919005238),(999,10330573015088665640977),(1001,7416419867934277705863),(1002,3416421),(1004,3481957),(1006,15053106167432971141196),(1007,35667370448773167937093670),(1008,36573585108026643504611348),(1009,20106926413657970417878913085117505558),(1010,8276203673190046744950466723184669),(1012,479133691299197718321082237588080370434052),(1017,3481969),(1018,828750302635278469),(1019,900776556161851417),(1022,1072091135083756147224818647046),(1025,299617157098871720330024845329),(1030,36573585040491343140806687),(1032,162732083421192),(1035,911156513711604124449669333036),(1039,8389099573),(1040,109961364504585),(1043,217901628124159125295114387464),(1049,31133418946813199529541654),(1054,545000433346469956),(1055,900819987945152537),(1061,1153045213423935648),(1074,31133418915280305019854873),(1080,7464773520797982514858850714796111),(1083,8389042205),(1084,99135496273114493245530120),(1086,97019544042874370449940487),(1087,4464508400198784040980),(1089,139104932602039),(1102,124824837894019089818902550),(1113,1139537163924217958),(1130,905307647540011142),(1131,110511187443849),(1133,106115154288692),(1135,3383639),(1136,3383607),(1137,3416445),(1139,2535588435190149223543669781094432),(1141,11437373174605322534943),(1142,106390084249003342497554457),(1143,106390084249003342027792409),(1144,31243166039176474523190042099626890989688601124886),(1145,1139533865389334624),(1147,1333105625433161753),(1148,16846127252),(1149,8080520668986331078804),(1150,11437512784544503603222),(1151,1693419988130127945),(1152,87421443301508),(1153,115462211084421),(1155,1823973793681547270),(1157,1157562001754161216),(1158,195721458909237),(1159,1040449725516685447),(1160,84628054139608548155506696),(1162,56628540252182),(1163,206716306792473),(1165,141303955292224),(1169,12986944725439058542621),(1171,60754426100887967289737362),(1172,544975689233932308),(1173,3514721),(1174,123708817088660),(1176,7932969247040450379935),(1178,1967628966458616865710637108477956),(1179,123709152665801),(1180,8191322753158515671172),(1181,869283249036443676),(1189,1603345246266236933),(1191,10268876852),(1192,15200554017583478210592),(1193,3320765255823988736044),(1196,66497856775239681491214470),(1198,968384434159108228),(1199,206716307161176),(1203,4464508412845046923284),(1204,14765711508),(1205,208915598884924),(1206,1711537191580508205),(1207,114912388489348),(1208,139102315061396),(1209,14832746653),(1212,3416373),(1213,9076766473647195152519),(1214,1693419988264353845),(1215,292766964684947476),(1216,84628054391811227068342280),(1217,16980336836),(1218,15385737618081358192660),(1219,3449209),(1220,4464508418343074922528),(1221,36574285980734597969993757),(1222,106389051208818866430599241),(1223,3383655),(1226,57429880105953286979477646),(1227,9076626847211916255271),(1228,119860861976724),(1229,1333105625433243665),(1231,118207768879236),(1232,100615582834820),(1238,100615985537171),(1239,8117414157133750182035),(1241,112713432014996),(1243,202863116861448),(1245,10268876934),(1247,175926223011872),(1250,4612172457769041109017),(1253,1441205211435073553),(1257,10330573045875461005319),(1261,109957673066583),(1262,202318528774192),(1264,3578961117264337936404),(1266,2892105),(1267,240188176162202194881391362056),(1268,240188780625112002195978715144),(1269,31133160660864922755940356),(1277,11363716799950899028004),(1278,127008492937417),(1281,1139531116677685405),(1283,162730137034769),(1284,162731278073894),(1289,136901614051380),(1291,217897094172621145327458762772),(1292,14020088513050674954285),(1295,1693422187488935991),(1297,2393579375478567911080190888091673),(1299,869299744127836317),(1300,9445602261634255151261),(1303,218254266122244),(1304,15348087403687419478024),(1305,6287762397439232959580875475959812),(1306,10330613578821393367057),(1308,4095636594410358423596),(1311,12101501009900731940872),(1312,1477234008990990361),(1314,3547445),(1318,14430011540),(1324,162732083421222),(1328,136904768413849),(1330,109960827248721),(1333,106390084249006641569308697),(1334,93696104744499372399837215),(1335,12987512183940916641824),(1336,10330573028283274960903),(1339,11437373174605322436639),(1343,11437512780696078565398),(1350,169328347856916),(1351,162731277991944),(1352,299616551824215101229175857174),(1353,6287762396230307252567782931447812),(1354,62870636653085369849487502),(1361,140754468700308),(1362,113260906135695),(1367,1121531562246545592),(1371,1040455223679312073),(1372,118210789040275),(1380,126456656355462),(1387,9445746396066401747101),(1388,62871559003799854209179781),(1389,106390084249006641569603613),(1404,12101501009900731924497),(1406,1179697),(1411,66497856797758229383905413),(1414,71939277553794800009076881),(1415,1711563579859804237),(1416,138548129792049),(1418,139104932864148),(1419,1842020078028251140),(1420,139103322128532),(1425,103366958029716727928602697),(1426,9187302795410767290516),(1427,16643973207),(1428,299617157098781635692355518496),(1430,11074117764),(1433,217895582757038166813528195080),(1434,36574359997397223053164576),(1436,1824010081726464031),(1441,299617157098781635692221300768),(1443,12986944727637813362713),(1446,12986944727637813633049),(1453,1878069771338743844),(1454,12101501009900731924488),(1461,106115355779217),(1463,224306882363473),(1464,1139540462862303411),(1468,196819964190775),(1469,106389051208818866430148639),(1471,1072082672713708317561820749832),(1480,36574359997409866497179656),(1482,106115690315806),(1484,113944505517487427246546969),(1490,12986944727638820364320),(1493,7932964725840985636894),(1495,623996741465658408674394505376),(1498,869283249304879120),(1503,120959702040717),(1505,74356870952117822689525892),(1514,7708197100476677857827067399290884),(1515,15976492720277657411637),(1520,299617157098781617547930419208),(1521,1459210814321369092),(1524,1603345245260062756),(1528,120960709066900),(1529,12101460473106039095321),(1530,544983937114873876),(1536,162730271219717),(1541,26598139081100098409758728),(1542,299617157098781643939431104520),(1545,122060220710935),(1547,1603350193397932105),(1552,240188780772721987431166410760),(1555,968389382095954055),(1556,8302025738900263403679),(1559,115462143901828),(1560,195719982514229),(1568,9076766473647598149791),(1581,12986944728737324933137),(1584,1139547611433017528),(1586,1035950524204638342),(1600,7932928714642126086279),(1603,609136020496080754009288392838),(1606,828750302635262087),(1610,135254360244374),(1612,56826890376898315890425389822840610820),(1620,1603345246266908708),(1621,309520676712101926535528972310),(1624,4612231018860063162436),(1626,8389140533),(1627,14765670533),(1630,84628054238688839737745430),(1631,84628386437720248095547414),(1632,84628386437726844896854036),(1633,139104932864184),(1636,120959769223301),(1640,1441205211435089937),(1649,1607818055877165076),(1653,136904097587350),(1660,864792845495762997),(1663,999917328669073543),(1664,11806353092075787255839),(1666,74357461301979076927676551),(1669,11363757332347545362452),(1672,139102650998985),(1673,139102315061401),(1674,139102650605721),(1675,1153060607593439420),(1679,1116998273120780341),(1686,127008023060630),(1687,1693419986250817589),(1692,140754468610253),(1695,14020088513050674995245),(1696,2695489),(1697,202317522141249),(1699,1040449724912705683),(1700,120960708747417),(1705,106389051208817217095598111),(1709,7416419880578728534151),(1711,139103322128580),(1715,120959769190533),(1720,1785067470869392585684748282830856),(1721,3800425643784830115865),(1724,463918595274367001),(1725,124825059259460919809728537),(1729,12027736547755672788998),(1732,195721459195957),(1736,10330613578821393350673),(1748,106389051208817216156344337),(1751,1693422187489009751),(1752,1139533865858891804),(1755,1153045214430617760),(1758,139102650605716),(1759,139103322169492),(1760,206716306915383),(1762,1333122116966621191),(1764,124825059259460919339827225),(1766,103367511405016790553796627),(1770,37782510945687010491727904),(1773,5679292589441629160224149253193734),(1779,1396163716931960851),(1783,117658348167263),(1784,12214804599),(1785,136353804632183),(1790,202315508604967),(1795,103367511418528140332621849),(1797,123709689569425),(1803,14906410399176231149600),(1809,990906280721301637),(1811,12986944728738600517705),(1812,162731278073864),(1816,1396172513494884405),(1818,4612176960270029504558),(1819,1333122118241878024),(1820,77380587498658620971843601),(1821,828750302635163781),(1825,846844681869239042170750574599),(1827,671102868958666805),(1831,139103322169540),(1837,103366958002694579468787734),(1839,25233924214),(1844,869295893689606294),(1847,169328817643570),(1848,106390084249006641771118672),(1849,11363757363134139375652),(1850,7261394823090025093714254871494660),(1851,162732083355656),(1852,871608923153180822524267855880),(1857,175926223028284),(1858,14020088509751603486811),(1859,3320765255824458596401),(1863,13909408048608418054221),(1865,14906410399175895416861),(1871,2515249074903823188994761794166790),(1876,25233924151),(1883,846840451735679556586851041287),(1886,732891635495138166942170497028),(1888,1387144422915153940),(1891,30829748465705265861550086),(1893,74356059178275094828253334),(1894,1013398437112299536),(1895,202317387915335),(1897,1333099027826524196),(1898,7121267459154894831764),(1900,26575585329),(1904,725163654659670032),(1905,9297870650066969813079),(1906,123324010841229073163264048),(1908,1950091627557322772),(1910,98530332314965985953374214),(1919,202317387923521),(1920,1819489987813892140),(1923,1819489987679658030),(1926,195721458909220),(1928,58337386136381010359820311),(1931,1387144422915194925),(1935,1013432526336262303),(1941,31133418919791602167971862),(1945,202317387915312),(1950,2361467001749404704798),(1953,8523220018653901873302),(1955,126456051982423),(1960,261235717630377988),(1969,1139540462795194525),(1976,6789226065828122787972),(1983,206716575621238),(1985,84629271876933285769805832),(1989,9445746389468392448153),(2001,1139547611433074913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743081 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226460801d115d 0x222a065c5330a6a 0x1b2464c40dd806e 0x77c088858f1c0e) (w 0x1446340ff8a4e 0x4fe2d28cfe8227 0x11e20b3c68311f9 0x3f4014418b83fa)) (q (w 0x3f60b6816a8053 0x29fa0b5c6791ce5 0x14bc14a416d8d06 0x67e10a82a88337) (w 0xcba0d6c52310f1 0x14d45f941b985d2 0x71e33f883c8383 0xd7207ac34301e9))) (q (q (w 0x77426e41cb8d1e 0x30606180c0839f 0x5320f0c1fd12b1 0xad4046414d8b1a) (w 0x69e51381a6811b 0xa1a0f1c685061d 0x19ec5eb41ed8a62 0x8562a988e683e7)) (q (w 0xc820fec1fd0601 0x8bc549425d83be 0x1ee00e807a84fb 0x8da143c5330fc1) (w 0xc2c07c42378c1a 0xf8413f87e2852b 0x2dea13fc6831652 0x130c606429b8aa6)))) (q (q (q (w 0xd45ea42a78ce2 0x23dc2808e2902d6 0x10e201ac0670462 0x149c01980ff03be) (w 0x237c40587270d02 0x36bc404892b0ffe 0x1b1432b8eb68067 0x1b1c1e740ff85f6)) (q (w 0x1704249880111c6 0x2622154c8091256 0x3c77442b583ee 0x25f4017829f1016) (w 0x8d2017c0d906ea 0x13942c08971184e 0xa7e219842e846b 0xee058803b0159))) (q (q (w 0x2c64d6829f0011 0x3b5215bc349081d 0x3dc2094c12901ce 0x844d0418d831a) (w 0x5cc0798e6902fa 0xa5215fc33f043e 0xb8c17f42db8c16 0xb6c40042e181a6)) (q (w 0xbee339869b05c7 0x9f20d9c5d70365 0x72c004427d876a 0x9ea0e5c66d09d2) (w 0xc7c6f3824f04fa 0x1d3c3aa88e10e7a 0x93e12582df0d0e 0x96a13ecc871929))))) (q (q (q (q (w 0x271435a86b3045a 0x19dc305896b0192 0x1fcc3b988e305a2 0xdf40f489bf0eee) (w 0x6fe20981be845b 0xcfc0018c810125 0xf6c208409389ca 0xc061a787bd09fa)) (q (w 0x1862078c0f11c61 0x38ec7b8430b8232 0x9f6272827c861f 0xf601e80411929) (w 0x4f41d98ac90661 0x11bc3a1404185e2 0xc863028a60863f 0xb0c39682a31411))) (q (q (w 0x6400b86f68547 0x6651c8e8e802f 0xca628584970a11 0x38da0c0c2a10301) (w 0x12444a432f859e 0x1c5478f4331817e 0x17342b284d08677 0x43c13f434b8ba2)) (q (w 0x12cc2c8427f8776 0xbe0f4802e86bb 0x11a20eec1dd04fd 0xec05780830122) (w 0x3c00689668123 0x205a006c01716ba 0x3e2a985590d82 0xe2200bc1e717c1)))) (q (q (q (w 0x7ac49140af83e2 0x12dc2c685be84ff 0x7c405789230b6a 0x21340ee8872815f) (w 0xb0c13443639142 0x2da134cf3d0eda 0xeec12281670616 0xb7c3b1814714da)) (q (w 0x2c1c18a40b78d06 0xaf45d740fb81f6 0xd5609883548617 0x5a21b4c4991a85) (w 0x15645d24169874e 0x8bc60086f68713 0xffc12581190002 0x51c52287411c62))) (q (q (w 0x63b182df0d06 0x6320a3c2d1039d 0x674182418d8fea 0xdbc2c4803e833b) (w 0x13046fe8ec70e6a 0xa8447b8419082e 0x9b40c0403f8982 0x105c01f86110c6a)) (q (w 0x13040338a41035a 0xa940b8403f91c6 0x7dc15a830509ce 0x202c3bd82d10e12) (w 0x201c3f988091256 0x97401941718c76 0x9ca019c6710d02 0x6b618e832305ca)))))) (q (q (q (q (q (w 0x164c51c8e350c65 0xb94122824b092e 0x29dc166889d1522 0x19c41dd811f11d6) (w 0x202c3b1877b0ffe 0x1a047bf88070fe6 0xc7c284425d85a2 0x1acc77f8f330c7a)) (q (w 0xdec69f86130c9e 0x181c5c8426d85a2 0xa86340831b0c36 0x1252152c49b0655) (w 0x200447187d51c0e 0x201c3f987ff11be 0xdac1bd82d107c6 0x3dfc405877b137e))) (q (q (w 0x547c142b58d02 0x19c5bf401580b6 0x126c152841f07b2 0x92435584451b9a) (w 0x1e1c1da82d10496 0x45c1368f010f3e 0x2e442a486fa854b 0x1d8c78082a51bce)) (q (w 0x45c3bd81dd04da 0x1ffc46f88070fe6 0x54338880111c6 0x202c393874105a2) (w 0x5402e86811efe 0x19c416881dd04da 0x1d0439387630ef6 0x237c40088e31016)))) (q (q (q (w 0x3dfc40387f30ffe 0x107a136c1170d02 0x1322152cd8306d2 0x6459c431b961e) (w 0x1e2c152850f0b2a 0x92c12484e70e96 0x29dc3288657048a 0x202c3b1811f11d6)) (q (w 0x201c3f987ff11be 0xb7c323401986d6 0xb241bd8b42854b 0x3fe11880fe8593) (w 0x6d43a4858d0555 0xee478087470542 0x272c66884bf06d6 0x202c3a0877b059e))) (q (q (w 0x202449587ff11be 0x7e434182c90c76 0x10e41d381068543 0xa6c40587270156) (w 0x41e404892b03be 0x77c40580670aee 0x2b6c2ae82a88537 0x7c4404892b06fa)) (q (w 0xaae29988c08553 0x24a2084c1090f4d 0x2442164c067087e 0xa94000431f821e) (w 0x215c0ec88688657 0x10400440f781ee 0x1d9c17f41d98d2a 0x139403e42ff85fa))))) (q (q (q (q (w 0x11a42ec80c080fb 0x9f42528d110183 0x139424782410206 0x8c46718c3086d3) (w 0x5260a4884e86d7 0xdcc1b387411d79 0xb44618843d0fb6 0xe5e08988c886e7)) (q (w 0xe9e2a880cf12d1 0x309c1e1c1b31129 0x10040a481ed115e 0x1394059896907e2) (w 0x27821e2c551032a 0xe9c1e2886306ea 0x1ec46043c5872e 0x1ee1e285511a92))) (q (q (w 0xddc002836b118d 0x25a406780b30802 0x1ee2a8807b1196 0x1a3400280070081) (w 0x129420480c0800f 0x904247810304fa 0x13940598969196e 0x1544060c68d000a)) (q (w 0x1004067836a84fb 0x231c1ba80b312d2 0x154403d800510c6 0x77c1d5407b9192) (w 0x11c21b80a886d7 0x22bc1b58874808f 0x1341a08c270362 0xf0c463404d8d1a)))) (q (q (q (w 0x33c004804d0153 0x30438085870802 0x10d40598969196e 0x228c002855109ca) (w 0x136460807b109e 0x13d465b846706d1 0xda634a84e512d2 0x6ba026c04d1191)) (q (w 0x3ac0c389af034e 0x1a4468240eb83fe 0x69e13e88c8830f 0x2ca0d7c0050415) (w 0x174c56b846908f6 0x1b940d382191b6e 0x228c02685511192 0x6cc448404d80f6))) (q (q (w 0x100400488c30126 0x13d406780e700fa 0x154427284f7196e 0x1f603d889f009a) (w 0x1f4021807b1145 0x127440b404d809a 0xdbc1c0874680f7 0x2ce23f8b7080fb)) (q (w 0x29404a89730865 0xb7c54640958792 0x47408c8a2e814b 0xb0c12389b681cf) (w 0x305c03d411984be 0xe043ea88e30fe6 0x37543e387cb06de 0x175c2608531168e))))))) (q (q (q (q (q (q (w 0x6fc2dc407b8c16 0x1c9c3c987d11482 0x47626085310e46 0x161c52089e50b71) (w 0x1a3464a8ceb0826 0x47408684c10a62 0x20da086c0670a62 0x30842c38263008e)) (q (w 0x100401080250006 0x74c0fa84f9185e 0x13940868325019e 0x14c4002868d0982) (w 0x2324026884f00ce 0x32d44514003915e 0x23047d186e51196 0xc34686050d52))) (q (q (w 0x33e2001c8c9000a 0x228a010c319017e 0x5543b740258086 0x139416f81130496) (w 0x11c1908894808f 0x23240018025000a 0x14c0ad80c08007 0x1394346897b1882)) (q (w 0x21d40878914808f 0x213c46580470226 0x8ca023c0031192 0x11c464804d800a) (w 0x228c4418894808f 0x21dc43140539196 0xd0461381d91206 0x1427288a3112a)))) (q (q (q (w 0xc464804700a6 0x1dbc1ac84d6808f 0x92c343860f14b2 0x231c029c08b0c56) (w 0x218a045c00505be 0x32d404e88cb046a 0x11c045884f112a 0xf52023c8c90006)) (q (w 0x14a045c73706ce 0x27644a805385be 0x7ec43140bf800a 0x8ec6c488ca8183) (w 0xdd41f287730faa 0xd0c24881d30182 0x9408982d1017e 0x39bc4cb8a58817f))) (q (q (w 0x1dcc3ba89790e76 0x5e2060c2d107ca 0x16bc46b86db0356 0x21c4ae410d8842) (w 0x151411384690892 0x65c3048f63021a 0x83c5308837098e 0x232c43182310cf6)) (q (w 0x3041b2837706ea 0xd0c248800703a6 0x16c405f8895026e 0x1408980530d1a) (w 0x2740894007804a 0x23240238005004a 0x232c63088c0810f 0x12440e980c106ee))))) (q (q (q (q (w 0x1c04381370686 0xc02380250d1a 0x1fbc15140039192 0x12dc4a840078e72) (w 0x1c141f2402583c6 0x8ac4c78e74808f 0x2ccc38e8655045e 0x19c0f381250eb2)) (q (w 0xbf2043c38301b2 0x1c744bc88df1cb6 0x17b204ec1610e3e 0x27a205fc2df0496) (w 0x7e403284c3082e 0x43620681d08183 0x296413780310d89 0x1f5439d87f3046e))) (q (q (w 0x26fc3b987750eee 0x8c416881f106ea 0x16620b80588063 0x20454a803b013d) (w 0x6dc01183af0516 0x1144ca818c8047 0x4bc19f83cd1daa 0x21d415d80688077)) (q (w 0x1442788c7115e 0x232400188b91182 0x21d40888832808b 0x27e43288a28103) (w 0x35c2087c0d903d9 0x22545328063082e 0x213c46388af106e 0x1444180450412)))) (q (q (q (w 0xc45c838f03a6 0x43c45140459192 0x11442788c7115e 0x2304464800510c6) (w 0x232c2ae807a808b 0x218c42788c7115e 0x2112031c8c9000a 0x1ee1c788a50a62)) (q (w 0x74c02280631181 0x228c14c88c0808b 0x26fa087c8c90086 0x19451f811d9a82) (w 0x231c20b81d3106e 0x10c4518375115e 0x1445c88c110c6 0x49646480450006))) (q (q (w 0x2c8c06782dd0c81 0x291446f81790666 0x1f443e280510486 0x16fc4f486a7020a) (w 0x80c6f788751066 0x22543478343024a 0x105c2608375021e 0x74c46388af1146)) (q (w 0x1446088630086 0xc02288b91192 0xc45c88c113b6 0x231c41f884e808b) (w 0x232400188b9000a 0xe444108826821f 0x2066f78080824b 0x27c37083410249)))))) (q (q (q (q (q (w 0x105c260810f0102 0x231c45780d903d6 0x1403d8863109e 0x230446480031172) (w 0x7ac427406380c6 0x18e460886300c6 0x1ee02182991145 0xc3c028811d0881)) (q (w 0xdd403d88950686 0x231c45184170982 0x232400288630086 0x22bc00188b90a46) (w 0x218c02188a303e2 0x11403188c11192 0x19c13a8a30808b 0x22e2031c1eb01b2))) (q (q (w 0x149c511407b8006 0x225400288c71e8e 0x10c02988a28103 0x231c44a8081109e) (w 0x8bc0c44081800a 0x228c021884e813f 0x1ec04088c8821f 0x213402188a08103)) (q (w 0x7ac0f8810e8087 0x232a040c8c90102 0x47646488a31106 0x42c58b8a2f0fc9) (w 0x24ac2938923022a 0xb444df8a170ef2 0xdd4293809f01b2 0x27e464810f023a)))) (q (q (q (w 0xc604f843b0061 0x3dc42080d51055 0x7c40f780431106 0x2324040803103d6) (w 0x218c43b807b008a 0x26467c40319182 0xc44658cc3029e 0x9ac45440439192)) (q (w 0x1d5c470872507fe 0x11608b8d0b0e9e 0x17442e985710675 0x5fc41487151c16) (w 0x1b9404e80871e22 0x221c2958067082e 0xc0228889111e 0x1ec7a380d90b62))) (q (q (w 0xe0c33c88c9000a 0xfba021c0310086 0x1a3c2d880051216 0x228c37281ae808b) (w 0x10e01880431192 0x10c040c10f1191 0x11c0eb88748087 0x11a42a386d50c12)) (q (w 0x36dc2588d390676 0x33e40b785d30b9a 0xf5c2b98cc3162a 0x232c16886df06ea) (w 0x10c0188cb51192 0x141c588ca808f 0x11c65a88c90d1e 0x2a2021c0430062))))) (q (q (q (q (w 0x1244514047800a 0x30c6af8401008e 0x9046328e230206 0x13442e985c902de) (w 0x330c58a80cf05aa 0x1b7c00180050ae6 0x11e01888c91196 0x13442e981d312fd)) (q (w 0x15cc58a82d5019e 0x232c01888c90dbe 0x21dc021804706ea 0x10e3be84068063) (w 0x11a2018c03110c5 0x2a2023c98304ee 0xfac5518401019e 0xe8c2c086e11106))) (q (q (w 0x232c4648031000a 0x11ac02340499146 0xdcc3c28401080e 0x18402d88370dfa) (w 0x19ec11886670526 0x21940fb852705a2 0x160445787b1005a 0xdca043c11310ca)) (q (w 0x36c38d87f91dca 0x7dc1688c0b087e 0x1fbc772409d8462 0x4458b83730faa) (w 0x16242c6809d00b6 0x21940fb852705a2 0x175c33d81150216 0x1c946ed40118462)))) (q (q (q (w 0x36c39f845f06e6 0xb44605826f013a 0x11a04ec23103ee 0x20dc1b9818b0802) (w 0x9404e806100b6 0x7dc29388750022 0x44408a810b10ca 0x219404388af0f62)) (q (w 0x22e401885810226 0x232c02488c90006 0x7ec59240119182 0x11e0e58d12804b) (w 0x2252029c00500a5 0x6544278149008e 0xc4457828500a6 0x23240248011072e))) (q (q (w 0x26c31f80f0808f 0x1bec7608f071e02 0x17bc02f862101be 0x48402c811b049e) (w 0x105c34282d10496 0x3ba029c5230982 0xc45c80470876 0x9443940478092)) (q (w 0x3d441a81f900d2 0x105c07980bf1126 0x1662918005118a 0x20d40fd8ee30181) (w 0x14c44980f5030a 0x6542918059020a 0x21340798005118a 0x13dc66481ca80a7)))))))) (q (q (q (q (q (q (q (w 0x10c1db405981e6 0x1f54668826f1862 0x1f443e3877b0e82 0x94439858f0b7a) (w 0x183430780590aa2 0x20d40fc84c7032e 0xb4400188b901ea 0x23240798005118a)) (q (w 0x96118867b115a 0x9ec7378f170115 0x9444982df049e 0x231442680530462) (w 0x1400888c1008e 0xc46488b90062 0x26444340038092 0x464658cc3008a))) (q (q (w 0x174c50382191055 0x8c44c284d10e72 0x8400884ad05aa 0x53c36f80310af6) (w 0x232c58a80cf1986 0x20da008c8c90006 0x3e8c30284ad1c72 0x441eb8cf90d1e)) (q (w 0x53c36f80050af6 0x232c58a80cf1986 0x4646480310006 0x232c58a80f3109d) (w 0xc446480030022 0x1c7c3e3819c8007 0x1bea008c2db0a4e 0x1d2c17086d909b2)))) (q (q (q (w 0x1c52288191b8a 0x1f6c3ec836f0e72 0x362440f82db02a2 0x1e33c860b0462) (w 0xdbc3f785b7001d 0x207c16d8151000e 0xc03d80110226 0x32d404088c11192)) (q (w 0x1fdc46340078006 0x228c2428894801f 0x232402680028023 0x32d446480070022) (w 0xbdc31e40038006 0x149c460400796b6 0x8611180088023 0x562012c52f1181))) (q (q (w 0x50c28c40318b02 0xb740ac82fc8087 0xfec1b2839f1e86 0x161c7138551012a) (w 0x291433a81430086 0x104c260892b1016 0x18ec40487951482 0xf340e98003004a)) (q (w 0x14dc24b8562808b 0x66c5a38e7901b2 0x2904033892b1252 0xc31d88090f2a) (w 0x1e540188bf4808f 0x218c001863b1012 0xdc45c804703d6 0xc44a84c11196))))) (q (q (q (q (w 0x28a415e8e288093 0x41c373886310ea 0x3402486bd0b56 0x1d0434b889506a2) (w 0x20243ca880b148a 0xc012863b00ce 0x11fc14f400d9146 0x11a414b808316e2)) (q (w 0x280c2d2858103c2 0x21d441b80430746 0x7d445c8863172a 0xdc0e981eb03be) (w 0x290420988cb008e 0x9431d88090f2a 0x12618c88c70006 0x16fc62d8045106d))) (q (q (w 0x130449580430b0e 0x20243ca8a410826 0x10e00180250c76 0x21d4021803f1171) (w 0x18c14d86e710c6 0x3418c80490d7a 0x19d434b88c71146 0x1e5440587411002)) (q (w 0x18ec40387f31012 0xb22006c003004a 0x202c00681f705a2 0x3600180250c76) (w 0x19d416f82ff1c61 0x2cc498403f8006 0x11a40d281fd0162 0x22545ca82c50392)))) (q (q (q (w 0x2fc404a808f007e 0x1394018841d0012 0x280c1a68581135e 0x218c43a88370746) (w 0x7d445188b91196 0x74c0fb81eb03be 0x202c5228763008e 0x105c20984c10232)) (q (w 0x19c5ae84011482 0xc31d88090f2a 0x18ec40087d51b12 0x2304001800d004a) (w 0x22cc462400d909e 0x218401b885a8063 0x10e0de8742807f 0x11620a84b50381))) (q (q (w 0x1c0a023c5531319 0x104c64a40498d22 0x10040b08507020a 0x14d46df8e4f019e) (w 0x231c45c869100ce 0x14d431d880b0e4e 0x1364658003001a 0xc29a82e30c75)) (q (w 0x33c6df404d809a 0xcc440888a280a7 0x202c3a0800d1196 0x19c00185350c76) (w 0x20043ea8d89001b 0x13400185350c76 0x16601b88ca809b 0x3400185350741)))))) (q (q (q (q (q (w 0x1e471800680b7 0x152c20a84b50881 0x14dc1bf405f8946 0xdbc5ad895300c7) (w 0x14044b680350946 0x11440f82310c16 0x202c522874100ce 0x237c40088e30faa)) (q (w 0x18ec40487950ffe 0x34c06d86810a6a 0x16c026800d0006 0xbe0178002801b) (w 0x224a006c00d109d 0xbc4765403581ba 0x218a026c695027a 0x230202dc8b91b7a))) (q (q (w 0x22e2034c8cb0662 0x3444394407b8196 0x16ea040c86f13fa 0x740404083874e) (w 0x161c041815e8103 0x20e69689fd020a 0x391a043c00d115d 0x7ac0ef805b0056)) (q (w 0xb7c6968083020a 0x202c39387630d06 0x1ec69788091256 0x228c034800309fe) (w 0x34b4481841c8117 0x774431887509ca 0x202c3bd808b005e 0x231c043807b1a5e)))) (q (q (q (w 0xc34184ff0cea 0x56c2d28850805f 0x13944fe896912e2 0x33c06c805a810f) (w 0xbc115807b12ce 0x2f0a017c00309fe 0x20a442a8867069a 0xfc4428408b89ca)) (q (w 0x2f4045823b028a 0x32fc0ef80871756 0x34b40828083146a 0x32f46d884f48107) (w 0x20c446808108ce 0x1394696801d020a 0x202c40487271256 0x13fc03d88af0c76))) (q (q (w 0x33c43f40818006 0x119c27c810501c2 0x1ec2728d2d003a 0x2254040800309fe) (w 0x12400688c7115e 0x28a017c8cb005e 0x1840fa82d3098e 0xc405d88b88093)) (q (w 0xbe4658003005e 0xda408284a502b5 0xc2998195197e 0x202a018c69509ca) (w 0x25f43ff898f03e6 0x206001867f0a66 0x309c43183f100b5 0x139445788950062))))) (q (q (q (q (w 0x14cc4be880b0e4e 0x20400180370cfe 0xdc45c800d005e 0x1a4451402f8006) (w 0xc04480c48063 0xcea017c00d005e 0x24202dc34b1096 0x2dac56c800900da)) (q (w 0xbc465406d86da 0x2062ac87dc805f 0x11a202dc20d00b5 0x30a447c877f0ad2) (w 0x222a041c575125a 0x8040414087803a 0x22e00e88b88107 0x246006808f915e))) (q (q (w 0x1c06d847307d1 0x182c1d08f0d00fa 0x1d0440f82310546 0x1fcc40087d51016) (w 0xaac001863b100e 0xbc001800d0122 0x1a04171869c800f 0xc00386750a5a)) (q (w 0x2fa407f4007805e 0x202c52287410d42 0x1ffc46f88010faa 0x8c433a86810d3a) (w 0x4ec004400d8006 0x10343d685a5027e 0x25a427c856b02b6 0x1c427402f89ca)))) (q (q (q (w 0x2462c48e70800f 0xfb204ac20305e9 0x163c063409989ca 0x1c49d82110436) (w 0x225204dc0030a4a 0x1c0bc80cf014a 0x202c52286971a3e 0xc33a8df10d36)) (q (w 0x115c24f87bc813b 0x109c4fe840d1ace 0x28e05b8874813f 0x2400588951146) (w 0x27409581350262 0x37c434d880b000e 0x20da04ec0030cea 0x231c44a88a3065e))) (q (q (w 0x1d403780091a8e 0x1c04e805100ee 0x37c434d880b0e82 0x25204ec0030cea) (w 0x33c43a88370262 0x5542fe880d1396 0x225445188af09ca 0x202c3bd8697000e)) (q (w 0xc33a8df10d36 0x13da04ac8c1013a 0x13940c884a50f7a 0x27600381370d2a) (w 0x274054c0f3000d 0x202c1de87fc8163 0x4cc016869b166a 0xc33a84e51376))))))) (q (q (q (q (q (q (w 0xdd40678007026e 0x79404e80b110c6 0x266204ec8c110ea 0x4dc34a84e5094a) (w 0x228c04e80a1000e 0x25434a8007026e 0x202c14e87fc813b 0xb434d8b350f6a)) (q (w 0x19d427289bb0266 0x33c00381370006 0x218c0f8802d86ea 0x228c460809d0152) (w 0x28c44a4095812a 0x4ac09880090016 0x1a6c0bb8c8d1016 0x19d434b8df11a3e))) (q (q (w 0x1c04a82130006 0x25bc0118078813b 0xf42528bbf07b6 0x742ba81731632) (w 0x1c109817509ca 0x25404e81370d2a 0x25404e8279000e 0xa011c00701e6)) (q (w 0x192c0c9403d8d6e 0xdd4013803d0ee6 0x1ce4547403d90c6 0xd8419b80f90486) (w 0x2417880cd031e 0x5d4028806b00e2 0x87409b8695014e 0xf441b802d000e)))) (q (q (q (w 0x19d44c5889503ae 0xc43a886306ea 0x232c0168dbe807b 0x262c0eb8895007a) (w 0x19d443a886306ea 0xb601180950006 0x347c44a8e4702ed 0x9e40018697000e)) (q (w 0x4c4103886306ea 0x1c04a8023005a 0x351c02040239146 0x1a5400380750012) (w 0xf603a8096805b 0x92c1158ed313f5 0x53c43a88950002 0x29143a084ff000e))) (q (q (w 0x19d46f8869b1016 0x22000c8c70006 0x351c1a2803d013e 0x2252000c0070002) (w 0x232c43a88c70656 0x202c52284ff029e 0xc33a8df10d36 0x8c0038001016a)) (q (w 0xcd4200890c807b 0xf455b84d10062 0x20043ea80010b62 0xc33a8df10d36) (w 0x6003802307ae 0x24c12c802d00ad 0x8c19f831909ca 0x60008007026e))))) (q (q (q (q (w 0x2252016cd11005d 0x263c40588c703e6 0x37c433a869b0ffe 0x4c4696802f8006) (w 0xea01ec0070002 0xc3401e833f0f3a 0x1c0008131040a 0xc040ba40018046)) (q (w 0x26ec34884a50132 0x29ba01dc4e5121e 0x10b40a083070912 0x345427b855102b6) (w 0x445788cb0a5e 0x37c434d88091256 0x243c4dd80030cea 0xf6003802f09ca))) (q (q (w 0x8c001842b000d 0xd744a940518002 0x1afc36086150f36 0xa540de81bb0172) (w 0x1aac0b48717014a 0x5b400583c1077e 0xec082899f02ce 0x22bc43a852f00a2)) (q (w 0x24ac40087630002 0x16c4003802f1012 0x202c522803d054a 0xc33a8df10d36) (w 0x2407580788077 0x1c5a014c02912e6 0x5d401488630706 0x4c410280a1094a)))) (q (q (q (w 0x4011803d0076 0x37c434d880b148a 0x26ec34880030cea 0x1c01784e5121e) (w 0xa403480228053 0xa417d80028053 0xa644a80031be2 0x26ec18883db02f1)) (q (w 0x24c252834f0f7a 0x1a5419f84e50322 0x8c00385b1026e 0x632017c0290002) (w 0x8141e6853f05e2 0xbe01788c08077 0x2a9423480850159 0x1341d9842d05b2))) (q (q (w 0x247058ab90082 0x1fd40bd804b00f2 0x4017821f014e 0x4dc34a8023067e) (w 0x4dc01d80070052 0x8c0038029067e 0x406288ca8003 0x37cc17d80238006)) (q (w 0xa600180010d2e 0x67a017c0011171 0x32d4011403b8dce 0x3b5409487c8807b) (w 0x2284456833f0422 0x1cd2020c0f30632 0x38a454782a70582 0x130c03284030122)))))) (q (q (q (q (q (w 0xa418c882b15f2 0x24ac3ca880b0e82 0x1a0434d85251012 0x12e0018675005e) (w 0x252c03e855907d1 0xa8c786840b0f56 0x1043058231103e 0x29143a08029000e)) (q (w 0xdc40387f31016 0x1a0434d88010faa 0x1060018675005e 0x20d2025c04b1141) (w 0xc2a026cb111336 0x13440f89dd06ca 0x1a5c025833f0136 0x24ac40587410052))) (q (q (w 0x1a6c40387f31012 0xc33a802f0d02 0x12e00388c10982 0x1a5c450833f0075) (w 0xee00380030052 0x604329858d10e1 0xa8c6c4816b0bbe 0x29143a082310c16)) (q (w 0x237c40087d51016 0x1a6c40387f30ffe 0xbc29286750d02 0xec026c4c10006) (w 0xf401b80410096 0xee001802f1182 0x4a41878d5b11a9 0x354c49d4041867e)))) (q (q (q (w 0xa54360804103a6 0x20040148859001a 0x1a0434d88091256 0x1c46085250cea) (w 0xc000803f005e 0x13401e803b10ae 0x4460803b007e 0x1a0417d400d8006)) (q (w 0xa400382bf1142 0xbc01b803d001a 0xb6c01f40078006 0x1a6c4008001000e) (w 0xc33a802f0d02 0x8c1c180f88003 0x1a0434d88010002 0x60018675005e))) (q (q (w 0xb5c392855b0259 0xe0fb811705de 0x3a0a003c0010471 0x1dec1dd82cd0032) (w 0x14a412e400d9016 0xbb407683128033 0x1d242738e168047 0x38c2718329060a)) (q (w 0xe245f086c91c86 0x7dc1548cc10d26 0x1c9c3b1877b0ce2 0x6d4404892b1016) (w 0x1a0c50f87ff11be 0x8a014c001022e 0xd2404140238002 0x443a88631182))))) (q (q (q (q (w 0x37341948eec805f 0x1e0c51784e31bce 0x1b24383403b822e 0x77c2c7828714e2) (w 0xf6000852d022e 0x38d44f5855f0db1 0x106c0ea8e0707ee 0x1d8450c81ac8083)) (q (w 0x188432882e50082 0xe6c6f3831d0646 0x1a0c338824b1ae6 0x202c3938763022e) (w 0x1ffc46f880111c6 0x1fa2020c52d143e 0x12fc4e9810b0026 0x28d40248a071b22))) (q (q (w 0x1182009c00103ea 0x9fc1fb89d3126a 0x1c2a024c1eb14d6 0x12e000884f0dd6) (w 0x136000832d1181 0x14600085750995 0x26fc2dd837b04b5 0x37243b887c50fda)) (q (w 0xee471a82d10496 0x7dc08b8f2b09b6 0x2c5c04040578a4e 0x5344f387110ea6) (w 0x19c20b81ed0982 0x1960fb852705a2 0x3cc0fd80e9124d 0x422034c0010262)))) (q (q (q (w 0xc4a035c77b0e4e 0x414840718002 0x1e6000833880eb 0xc5203ec0010709) (w 0x418b40818002 0x2460008348810b 0x3b2049c00101c9 0x418440958002)) (q (w 0x2660008100812f 0xe7204dc00105d1 0x41c9409d8002 0x2860008398813f) (w 0xe92051c001078d 0x41d440a58002 0x2a600082ae814f 0xec2056c0010759))) (q (q (w 0x41ef40b18002 0x2d600083f88167 0x94a05bc00101c5 0x420240b98002) (w 0x2f6000844e8177 0x115205fc00108a1 0x422c40c18002 0x31e000845c8187)) (q (w 0x9c2065c00108c9 0x419640cd8002 0x356000848c81a7 0x6e206cc0010571) (w 0x425540db8002 0x37e00082e681bb 0xa22070c00106bd 0x407e40e38002))))))))) (q (q (q (q (q (q (q (w 0x3a600084c481cb 0x11da075c00111b5 0x422340ed8002 0x3c600084a881df) (w 0x284a079c0010679 0x44a740f58002 0x3e6000828c81ef 0xbaa07ec0010245)) (q (w 0x409340ff8002 0x7e000801e8203 0xada03fc00100fd 0x407d41038002) (w 0x2404981768003 0x24e3e980bb1202 0x17205dc2290101 0xb0c3a5405d81ce))) (q (q (w 0x75c1f140e78596 0xe1c0a340fb8776 0x1ca405e8938820f 0xb60168d11012a) (w 0x25604a80990011 0x8fa04cc1050151 0x29633680dd014a 0x2242054cd6709ee)) (q (w 0x23ec0364035806a 0x29c4364803a80db 0x3c412b403b822e 0x20a05ec4e501ee) (w 0x15944cc40838122 0x8f43528095196e 0x376272859f030e 0x24c0bb80e50041)))) (q (q (q (w 0x3dc103817d191a 0x459680808043 0x142000c091036e 0x15d410c80010cda) (w 0x1ec0ee400181f2 0xd2040c89510ea 0x13fc01b852d06c6 0x2060a783d70102)) (q (w 0x16d448384bd0005 0x24e29381f71d26 0x39608b8d7b042d 0x1d8c39388df11e1) (w 0x45c3e887c50ef6 0x41643e8e9e81ef 0x3a1c2da8379142e 0x16fc29c84b70e9a))) (q (q (w 0x3941dc83b501ee 0x149c3448117038a 0xa072c55b03ee 0x16cc2c685b5020a) (w 0x45c0e2855b01ca 0xe0fb85270d12 0x1f1407b83b91af5 0x39629381f70b76)) (q (w 0x212061c01b0185 0x54c65483650452 0x206a082c60b0faa 0x60c2c987510a76) (w 0xaa084c4e10d66 0x191465882830caa 0x17a015c60b0ce6 0xdc435a405f80c6))))) (q (q (q (q (w 0x4262ab810880c7 0x1dc00480071049 0x2440e1817500de 0x11a2003c1951dc2) (w 0x47c2f94009821a 0x2c3c3dd406f8776 0x24ac2d38a6b11da 0x34439387d511c6)) (q (w 0x202c40088091196 0x45c6e0803710fe 0x1daa03bc1eb0172 0x1840ae410d859e) (w 0x17425d858a821f 0xd741c682f30b76 0xd5443a83bb03ca 0x15440058da9106e))) (q (q (w 0x10ec27280bf185e 0x24ac40587630ef6 0x254a005c95f1012 0x1f4473b8e79058e) (w 0x1c9c39e87930ef2 0xe465587230e4a 0x19c08b80ab0562 0xe60fb80b90a62)) (q (w 0x213a02ecd790171 0x228a055c01b01be 0x20da00fc84f003e 0xc9c43188cb004e) (w 0x9e4278069005a 0xbe441b80091201 0x218c15080070296 0x149401b80af1196)))) (q (q (q (w 0x213c06680271172 0x24ac405877b0ce6 0x1e43a8ea91012 0x2e4296802900b1) (w 0x202c3bd8d01000e 0x12a003c2d11d52 0x21408080fd0da6 0x213c06680f50152)) (q (w 0xab43ba40098036 0x24c13f87bb16de 0x71407b80e50b82 0x232c06c88630006) (w 0xee41288f2b0d0e 0x1446381f709b6 0x11a2001c0b9022e 0x26cc30e8587161a))) (q (q (w 0x1f7c02b80910296 0x8b43058cab10c6 0xed441b84130006 0x136c08688751ae6) (w 0x7dc08b81070022 0x92c34380090172 0x232400288c70bae 0x22bc4608895000e)) (q (w 0x2ac001c2d107ae 0x1ba47c58874800f 0x16401b800d08d2 0x19cc72f80f101d2) (w 0x2ac44a884f1172 0x22434b83d7115e 0x2ac6f880070b62 0x21d43b980fa8013)))))) (q (q (q (q (q (w 0x8433b810510c6 0x3d446588c70352 0x3344648b15000a 0xb440558895109e) (w 0x162003c0070012 0x285a004c0b902e2 0xd9406780a70132 0x35404f80a10dd6)) (q (w 0x24464868f01e6 0xc05c81f70022 0xb441eb801b1182 0x14b401d4003800e) (w 0xb1c1ab87471172 0x7a41ad87b507c6 0x237c0408083007e 0x1ffc3bd87630e4e))) (q (q (w 0x37cc3398e5f1016 0xb44464801d006a 0x24dc0378764801b 0x345c0e98895118e) (w 0xacc26880970ba6 0x15cc66186df162a 0x3400288cb1172 0x3645782d1003a)) (q (w 0x232400180590115 0x232c0798cc28043 0x9c01088ae804f 0x360018007001a) (w 0x225445c852d04d9 0x21c0e7802e8043 0x2252013c5b105a2 0xe54013852d04da)))) (q (q (q (w 0x16c47bf880b0ef6 0x340038df31192 0x21d2013c003003a 0x92c43181070106) (w 0x1444a88c7045a 0x340018007004e 0xdf40418862804f 0x14b415a87b510ea)) (q (w 0x22e44648b270cee 0xc003801d05a2 0xe013807f001a 0x6c11680c110c5) (w 0x9c0018005118e 0xe457800d000e 0x1a0c012800b0189 0x213c06688951192))) (q (q (w 0x1e46588c10006 0x1430280c3109d 0xc21d80070017 0x23242988008800f) (w 0x17446340099182 0x2400288c1112a 0x2ac003c003000e 0x7605c88c0801b)) (q (w 0x42c38881a1016d 0x274c0b18165169a 0x1ddc39187cb137e 0x14ac03382d1049a) (w 0x23cc45e40258006 0x7427f8025117e 0x1a3c0798224804b 0x1fc0068025000a))))) (q (q (q (q (w 0x1e001843b000e 0x261c44a8ea91191 0x130416889dd0fe2 0x2ac00180071182) (w 0x36001843b0016 0x2600680090005 0x3d1c01c8065111d 0x13442e40258172)) (q (w 0x22ec6bc822d1162 0x3840028025111a 0x3400480050c0a 0x1e001843b000e) (w 0x13fc42780ef1171 0x231a004c8cb009e 0x293405e8401038e 0x213c06688c91172))) (q (q (w 0xc00380090c16 0x382c3d48862801b 0x54c41b8ecd06fa 0x14a400c88011006) (w 0x182c33b80f111fe 0x33444a88c90dd2 0x1af416883d7109e 0x37cc00180070012)) (q (w 0x1aa004c00d09fe 0x202c124824503d2 0x37c43398b9110c6 0x232403d80ed122e) (w 0x19c16888cb112a 0x361eb814f06a6 0x3427f804f1195 0x92c06e88c6801b)))) (q (q (q (w 0xd1c6f88b9110ea 0x225446488b900f6 0x3403382d10cee 0x13fc01088c88033) (w 0xc004800d0032 0x2ac004c0070b62 0x22e40298928801b 0x6603f88cb1192)) (q (w 0x33c431837d02a5 0x245c49480d31002 0xc00c88c91172 0x34004807f000e) (w 0x33c1b280ba8033 0x19cc49487b502ae 0xb4446480670d02 0x3400c807f0136))) (q (q (w 0x2a004c0030012 0x2e00480030876 0x361818fa31195 0x231c026822d10c5) (w 0x181400685b11172 0x1c001843b000a 0x2252003c00b0012 0x14302800f01c2)) (q (w 0x240058007001b 0x18c2001c0030876 0x39c51c87890636 0x1e30582c305a6) (w 0x72004c003003d 0x2324005c00900b2 0x6600e8008801f 0x2ed407f80e300d9))))))) (q (q (q (q (q (q (w 0x21d441b809101f2 0x1dc019801310c6 0xc00d88c11146 0x202c38687410e4e) (w 0x4434c88091256 0x7427f8df30ce6 0x12f438740138012 0x182c4ee8f33002a)) (q (w 0x9a44a58a328043 0x9941308f830192 0xb2c16181ad0492 0x1d8c001802b0042) (w 0x1fcc40087d50e82 0x45c0da860b100e 0x237c4058727007a 0x8633986990ffe))) (q (q (w 0x3ccc31c8b0f0f49 0x18400b40258c16 0xec76c8024802f 0x1c9c3b181d50212) (w 0x1ffc46f87d51016 0x238c03188070fe6 0x5c30586991002 0x2e62013c673022e)) (q (w 0xb0c00382731d9e 0x238c3ea80030596 0x182c40387f31002 0x13243c08be2800f) (w 0x3ccc31c8015161e 0x5c013802b000e 0x4e009800e800f 0x4c45380490041)))) (q (q (q (w 0x2024495880b0e4e 0x3c33980110d32 0x2400e84ff1be6 0x99c4ee4013912a) (w 0x1bf45ad87f316de 0x12406887c70f96 0x58c4e986c902be 0x182c0f582150aba)) (q (w 0x4c46440158cee 0x5e00188a28027 0x5c010c0eb10c5 0x202c39380090092) (w 0x19cc34c88091256 0x4c00788c10d02 0x232400480190022 0x182c251828e801f))) (q (q (w 0x11c2608a41082e 0x238c3ea852b00ce 0x201c3f9892b1002 0x245c4048795008a) (w 0x10c51940138012 0x54c1bf81991d0a 0x3e0c5f080cf1296 0x182c25181170b52)) (q (w 0x1140058013111a 0x1f5447188df0f2a 0x202433987630e4e 0x245c40588010ffe) (w 0x13fc6f9852b00ce 0x2324004800f003a 0x23bc01088a28027 0x24ac29a80130006))))) (q (q (q (q (w 0x3c48b88090016 0x2e46488c10012 0x2c2d880030061 0x4e047800a801f) (w 0xa042098c130359 0x92c5bc81a30c42 0x22e42cf80dd118e 0x202c3b1800b0006)) (q (w 0xc7c43a87ff131e 0x1c9c00980670a6a 0x1a0c4318f7f1016 0xc45188950002) (w 0x3c338800b0012 0x9e0008862803b 0x29402840299146 0xd4c42b80910f5e))) (q (q (w 0x53c0018027112e 0x1a013c0090016 0xc44a81170082 0x1c9c3b1800b0b62) (w 0x1fcc3ea880b0e82 0x238c0138063100e 0x2429686991002 0x182c00e86810ce2)) (q (w 0x17c0654007801e 0x45c13580911296 0x53c443835310ae 0x1f5440587270b62) (w 0x1ffc46f880111c6 0x14b434c88090f2a 0x19c00e86810ce2 0x2c3058009000e)))) (q (q (q (w 0x732013c00f0006 0x252c519837f037a 0x45c2d4826b17c2 0x128c013800110aa) (w 0x1d8c00585b10c16 0x238c3ea880b0e4e 0x19c3ff88df1002 0x20243ca8007008a)) (q (w 0x19c4004852d0d32 0x600e8681001e 0x45c135813917c1 0x19c340852d0ce2) (w 0x1c000860b112a 0x202c400872711c6 0x7429686810d32 0x6004800f0ce2))) (q (q (w 0x3d42003c5b10061 0x9406b80d100aa 0x42432487cf1302 0x1f5440587270222) (w 0x238c03188070fe6 0x19c429686991002 0x6c2007c60b0d02 0x21d4051809504aa)) (q (w 0x3c00ec0b300e2 0x8403c809b0036 0x16c40038013002e 0xc004800b0002) (w 0x33c2698874800f 0x6c45c807104f2 0x228c01080790136 0x2c0018009000e)))))) (q (q (q (q (w 0xa4005400f8002 0x6c00e400b8006 0x260400b80790136 0x202c393800f0016) (w 0x1c03389170a6a 0x646480090002 0x1d41818aaf0031 0x76a003c001002e)) (q (w 0x1c7c38e88e311c2 0x26305855d002a 0x232c356809d0161 0x403a80031236) (w 0x225412581170012 0xc00f80111182 0x1c00288c70d0a 0x1d400d810310c6))) (q (q (w 0x36a004c001002e 0x1f4051809504aa 0x24347809f0142 0x2600b80010036) (w 0x231c57e810f106d 0x33c2428895000a 0x6c03a86ad0202 0x1b9402d887503aa)) (q (w 0x1c000800d002e 0xc0048029003e 0x1cc04680ac800b 0x2d405180050442) (w 0x34356865f018e 0x2408180230dca 0x5c03a801b003e 0x380010006)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h42 h52 h56 h63 h64 h108 h114 h122 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u106 := (R (R (R Z4123 u42 42) u63 63) u127 127)
  have u50 := (R (R (R Z4147 u63 63) u114 114) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have good : Claims4 f s2743081 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3859,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z807,Z1712,Z2681⟩,⟨⟨Z287,Z4043,Z287,Z287⟩,(R u21 Z1080 21),(R u101 Z1935 101),(R u57 Z3002 57)⟩,⟨(R u106 Z505 106),Z1313,Z2183,Z3331⟩,⟨Z619,Z1518,(R u106 Z2374 106),Z3633⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3895,(R u65 Z65 65),(R u65 Z65 65)⟩,Z823,Z1796,(R u56 Z2813 56)⟩,⟨⟨Z353,Z4077,Z353,Z353⟩,(R u21 Z1140 21),(R u101 Z1987 101),(R (R (R Z3077 u28 28) u52 52) u64 64)⟩,⟨Z532,(R Z1364 u28 28),Z2222,Z3434⟩,⟨Z690,Z1541,Z2417,Z3668⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3925,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R Z933 u81 81) u84 84) u114 114),(R Z1843 u52 52),(R u57 Z2917 57)⟩,⟨⟨(R u65 Z440 65),(R (R Z4140 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u20 Z1188 20),(R u56 Z2028 56),Z3178⟩,⟨Z556,Z1427,(R u101 Z2310 101),Z3515⟩,⟨Z757,Z1570,(R Z2461 u64 64),Z3755⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3959,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u20 Z990 20),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2938 121)⟩,⟨(R Z482 u42 42),(R u57 Z1242 57),(R u57 Z2076 57),Z3303⟩,⟨(R Z589 u28 28),(R u85 Z1487 85),(R Z2351 u42 42),Z3578⟩,⟨Z785,(R (R Z1629 u28 28) u64 64),(R (R u50 Z2565 50) u52 52),Z3789⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3863,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z811,(R u106 Z1749 106),Z2753⟩,⟨⟨Z293,Z4053,Z293,Z293⟩,(R u85 Z1103 85),(R u101 Z1939 101),(R u57 Z3015 57)⟩,⟨Z515,Z1326,Z2193,Z3351⟩,⟨Z647,Z1524,Z2383,Z3649⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3902,(R u65 Z70 65),(R u65 Z70 65)⟩,Z883,Z1800,(R (R (R Z2856 u117 117) u120 120) u127 127)⟩,⟨⟨Z401,Z4107,Z401,Z401⟩,(R u85 Z1157 85),(R u101 Z1998 101),(R (R Z3099 u108 108) u122 122)⟩,⟨Z541,Z1373,Z2231,Z3458⟩,⟨Z709,Z1545,(R Z2431 u127 127),Z3691⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3933,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u20 Z944 20),Z1850,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z449 65),(R (R Z4166 u63 63) u127 127),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u20 Z1193 20),Z2033,(R Z3182 u64 64)⟩,⟨Z560,Z1436,(R u101 Z2317 101),Z3522⟩,⟨Z771,Z1582,(R Z2482 u108 108),Z3760⟩⟩,⟨⟨⟨Z163,Z3966,Z163,Z163⟩,(R (R (R u20 Z1011 20) u28 28) u52 52),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2942 121)⟩,⟨Z491,(R u121 Z1265 121),(R u121 (R u106 Z2100 106) 121),(R (R Z3312 u120 120) u127 127)⟩,⟨Z594,Z1503,Z2359,Z3604⟩,⟨Z789,Z1636,(R Z2615 u52 52),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,Z815,(R (R Z1761 u97 97) u114 114),(R u56 Z2767 56)⟩,⟨⟨Z333,Z4062,Z333,Z333⟩,(R u85 Z1108 85),(R u37 Z1959 37),(R u121 Z3039 121)⟩,⟨Z519,(R Z1337 u122 122),Z2207,Z3412⟩,⟨(R Z669 u69 69),Z1530,Z2391,Z3654⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3909,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u50 (R u20 Z898 20) 50),Z1810,(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z405,Z4124,Z405,Z405⟩,(R u85 Z1167 85),Z2011,(R (R Z3104 u108 108) u122 122)⟩,⟨Z545,Z1390,Z2241,Z3501⟩,⟨Z720,Z1550,Z2435,Z3722⟩⟩,⟨⟨⟨Z141,Z3940,Z141,Z141⟩,Z956,Z1857,(R u57 Z2925 57)⟩,⟨Z460,(R u56 (R u20 Z1200 20) 56),Z2048,Z3188⟩,⟨Z566,(R Z1444 u84 84),Z2329,Z3564⟩,⟨Z775,Z1591,(R Z2486 u108 108),Z3764⟩⟩,⟨⟨⟨Z178,Z3978,Z178,Z178⟩,(R u21 Z1050 21),(R u37 Z1908 37),(R u57 Z2947 57)⟩,⟨Z497,(R u121 Z1277 121),(R u106 Z2152 106),Z3318⟩,⟨Z605,Z1510,(R u106 Z2366 106),Z3614⟩,⟨Z793,Z1647,Z2630,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3877,(R u1 Z45 1),(R u1 Z45 1)⟩,Z819,Z1774,Z2799⟩,⟨⟨Z346,Z4069,Z346,Z346⟩,Z1129,(R u37 Z1970 37),(R (R Z3073 u52 52) u64 64)⟩,⟨Z524,Z1341,(R Z2218 u108 108),Z3427⟩,⟨Z683,Z1537,Z2409,Z3661⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3918,(R u1 Z104 1),(R u1 Z104 1)⟩,Z926,(R Z1817 u97 97),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u1 Z415 1),(R (R Z4132 u63 63) u127 127),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1171 85),Z2020,(R u121 Z3138 121)⟩,⟨Z550,Z1421,(R u37 Z2284 37),Z3509⟩,⟨Z724,Z1558,(R Z2456 u64 64),Z3739⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3949,(R u20 Z151 20),(R u20 Z151 20)⟩,Z981,(R Z1868 u108 108),(R u57 Z2929 57)⟩,⟨Z471,Z1222,(R Z2058 u120 120),(R Z3207 u122 122)⟩,⟨Z578,(R u21 Z1452 21),Z2343,Z3570⟩,⟨Z781,Z1609,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3780⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4035,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u85 Z1066 85),(R u37 Z1915 37),(R u57 Z2953 57)⟩,⟨(R u106 Z501 106),(R Z1309 u28 28),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3323⟩,⟨(R Z615 u108 108),Z1514,Z2370,Z3618⟩,⟨Z797,Z1655,Z2643,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,Z808,(R u50 Z1724 50),(R (R (R Z2695 u84 84) u114 114) u120 120)⟩,⟨⟨Z288,Z4047,Z288,Z288⟩,(R u21 Z1081 21),(R u101 Z1936 101),(R u57 Z3003 57)⟩,⟨Z506,(R Z1314 u28 28),Z2188,Z3338⟩,⟨Z622,Z1519,Z2375,Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3896,(R u65 Z67 65),(R u65 Z67 65)⟩,Z824,Z1797,(R (R Z2832 u53 53) u63 63)⟩,⟨⟨Z379,(R (R Z4078 u63 63) u127 127),Z379,Z379⟩,(R u21 Z1142 21),(R u101 Z1988 101),(R (R (R Z3078 u28 28) u52 52) u64 64)⟩,⟨Z533,(R Z1365 u28 28),Z2228,Z3436⟩,⟨Z693,Z1542,Z2421,Z3670⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3928,(R u65 Z125 65),(R u65 Z125 65)⟩,Z936,(R Z1844 u52 52),(R u57 Z2918 57)⟩,⟨⟨(R u65 Z441 65),Z4151,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u56 (R u20 Z1189 20) 56),Z2029,(R Z3179 u64 64)⟩,⟨Z557,Z1430,(R u101 Z2311 101),Z3517⟩,⟨Z761,(R Z1577 u63 63),Z2464,Z3756⟩⟩,⟨⟨⟨Z159,(R (R Z3960 u63 63) u127 127),Z159,Z159⟩,(R u20 Z992 20),(R u101 Z1889 101),(R u121 Z2939 121)⟩,⟨(R Z484 u42 42),(R u57 Z1245 57),(R u57 Z2080 57),Z3306⟩,⟨(R Z590 u28 28),(R u85 Z1493 85),(R Z2354 u42 42),Z3579⟩,⟨Z786,(R (R Z1631 u28 28) u64 64),(R (R u50 Z2567 50) u52 52),Z3792⟩⟩⟩,⟨⟨⟨⟨Z35,Z3864,Z35,Z35⟩,Z812,Z1751,(R u56 (R u50 Z2764 50) 56)⟩,⟨⟨(R Z296 u69 69),Z4055,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1104 85),(R u101 Z1941 101),(R u121 Z3027 121)⟩,⟨Z516,Z1328,Z2194,Z3378⟩,⟨Z648,Z1525,Z2386,Z3651⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3903,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u20 Z894 20),Z1801,(R u56 Z2863 56)⟩,⟨⟨Z402,Z4111,Z402,Z402⟩,(R u85 Z1158 85),(R u101 Z1999 101),(R Z3100 u122 122)⟩,⟨Z542,Z1375,Z2232,Z3460⟩,⟨Z710,Z1546,(R Z2432 u127 127),Z3694⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3937,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u20 Z945 20),Z1851,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z450 65),(R (R Z4167 u63 63) u127 127),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u56 (R u20 Z1195 20) 56),Z2042,Z3183⟩,⟨Z562,Z1439,(R u101 Z2320 101),Z3524⟩,⟨Z772,Z1584,(R Z2483 u108 108),Z3761⟩⟩,⟨⟨⟨Z172,Z3969,Z172,Z172⟩,(R (R (R u20 Z1013 20) u28 28) u52 52),Z1905,(R u121 Z2943 121)⟩,⟨(R u106 Z492 106),(R u121 Z1268 121),(R u121 Z2102 121),(R (R Z3314 u120 120) u127 127)⟩,⟨Z596,Z1504,(R u106 Z2361 106),Z3608⟩,⟨Z790,Z1637,(R Z2616 u52 52),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3874,(R u1 Z41 1),(R u1 Z41 1)⟩,Z816,Z1765,(R u56 Z2768 56)⟩,⟨⟨Z334,Z4063,Z334,Z334⟩,(R u85 Z1109 85),(R u37 Z1960 37),(R u121 Z3040 121)⟩,⟨Z520,(R Z1338 u122 122),Z2214,Z3417⟩,⟨(R Z670 u69 69),Z1532,Z2395,Z3656⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3915,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u50 (R u20 Z899 20) 50),Z1811,(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z406,Z4126,Z406,Z406⟩,(R u85 Z1168 85),Z2016,(R u57 Z3111 57)⟩,⟨Z546,Z1391,Z2242,Z3505⟩,⟨Z721,Z1553,Z2437,Z3724⟩⟩,⟨⟨⟨Z146,Z3944,Z146,Z146⟩,(R Z962 u17 17),Z1860,(R u57 Z2926 57)⟩,⟨Z462,(R u56 (R u20 Z1201 20) 56),Z2050,Z3200⟩,⟨Z567,(R Z1445 u84 84),Z2332,Z3566⟩,⟨Z777,Z1596,(R Z2487 u108 108),Z3775⟩⟩,⟨⟨⟨Z180,Z3979,Z180,Z180⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1910 37),(R u57 (R u50 Z2948 50) 57)⟩,⟨(R u106 Z498 106),(R Z1282 u81 81),(R u106 Z2161 106),Z3319⟩,⟨Z612,Z1511,(R u106 Z2367 106),Z3615⟩,⟨Z794,Z1648,Z2636,Z3829⟩⟩⟩,⟨⟨⟨⟨Z61,Z3878,Z61,Z61⟩,Z820,Z1782,(R (R (R Z2802 u114 114) u117 117) u120 120)⟩,⟨⟨(R Z348 u69 69),Z4070,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1130 21),(R u37 Z1972 37),(R (R (R Z3074 u28 28) u52 52) u64 64)⟩,⟨Z528,Z1358,(R Z2219 u108 108),Z3430⟩,⟨Z684,Z1538,Z2412,Z3663⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3919,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z930 u81 81) u84 84),Z1818,(R u57 Z2914 57)⟩,⟨⟨Z429,Z4134,Z429,Z429⟩,Z1180,Z2022,(R (R Z3155 u117 117) u127 127)⟩,⟨Z551,Z1423,Z2299,Z3510⟩,⟨Z727,Z1559,(R Z2458 u64 64),Z3742⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3951,(R u20 Z155 20),(R u20 Z155 20)⟩,Z982,(R Z1869 u108 108),(R u121 Z2935 121)⟩,⟨Z473,(R (R Z1230 u84 84) u120 120),(R Z2060 u120 120),(R Z3209 u122 122)⟩,⟨Z583,(R u21 Z1456 21),Z2344,Z3572⟩,⟨Z782,Z1620,(R u50 Z2560 50),Z3783⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4038,(R Z191 u84 84),(R Z191 u84 84)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1932 101),(R u57 (R u50 Z2955 50) 57)⟩,⟨Z502,(R Z1310 u28 28),(R (R u106 Z2168 106) u122 122),Z3325⟩,⟨(R Z616 u108 108),Z1515,Z2371,Z3619⟩,⟨Z804,Z1656,Z2644,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,Z809,(R u50 Z1728 50),(R (R (R Z2696 u84 84) u114 114) u120 120)⟩,⟨⟨Z289,(R (R Z4049 u63 63) u127 127),Z289,Z289⟩,(R u21 Z1083 21),(R u101 Z1937 101),(R u57 Z3013 57)⟩,⟨Z512,Z1319,Z2191,Z3339⟩,⟨Z625,Z1520,Z2379,Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3897,(R u65 Z68 65),(R u65 Z68 65)⟩,Z826,Z1798,Z2851⟩,⟨⟨Z382,Z4104,Z382,Z382⟩,(R u21 Z1144 21),(R u101 Z1995 101),Z3083⟩,⟨Z534,(R Z1366 u28 28),Z2229,Z3437⟩,⟨Z702,Z1543,Z2426,Z3689⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3930,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u20 Z941 20),Z1845,(R u57 Z2919 57)⟩,⟨⟨(R u65 Z443 65),Z4152,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1190,(R u56 Z2030 56),(R Z3180 u64 64)⟩,⟨Z558,Z1432,(R u101 Z2313 101),Z3519⟩,⟨Z763,(R Z1579 u63 63),Z2475,Z3758⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3964,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u20 Z995 20),(R u101 Z1891 101),(R u121 Z2940 121)⟩,⟨Z488,(R u57 Z1248 57),(R u121 (R u106 Z2093 106) 121),Z3309⟩,⟨(R Z591 u28 28),Z1500,(R u106 Z2356 106),Z3598⟩,⟨Z787,(R (R Z1632 u28 28) u64 64),Z2594,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,Z813,(R u106 Z1753 106),(R u56 (R u50 Z2765 50) 56)⟩,⟨⟨(R Z298 u69 69),Z4056,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1106 85),Z1957,(R u121 Z3028 121)⟩,⟨Z517,Z1331,Z2195,Z3399⟩,⟨(R Z665 u69 69),Z1527,Z2387,Z3652⟩⟩,⟨⟨⟨Z88,Z3906,Z88,Z88⟩,(R u50 (R u20 Z896 20) 50),Z1808,(R u56 Z2869 56)⟩,⟨⟨Z403,Z4112,Z403,Z403⟩,(R u85 Z1159 85),(R u101 Z2000 101),(R (R Z3101 u108 108) u122 122)⟩,⟨Z543,Z1388,Z2233,Z3465⟩,⟨Z718,Z1547,(R Z2433 u127 127),Z3716⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3938,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u20 Z946 20),Z1854,(R u57 Z2923 57)⟩,⟨Z455,(R u56 Z1197 56),Z2044,(R Z3184 u64 64)⟩,⟨Z564,(R Z1441 u84 84),(R u101 Z2322 101),Z3525⟩,⟨Z773,Z1585,(R Z2484 u108 108),Z3762⟩⟩,⟨⟨⟨Z174,Z3971,Z174,Z174⟩,(R (R (R u20 Z1014 20) u28 28) u52 52),(R u37 Z1906 37),(R u121 Z2944 121)⟩,⟨(R u106 Z495 106),(R u121 Z1271 121),(R u121 Z2106 121),(R (R Z3315 u120 120) u127 127)⟩,⟨Z599,Z1506,(R u106 Z2362 106),Z3610⟩,⟨Z791,Z1644,(R Z2618 u52 52),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,Z817,Z1770,(R u50 Z2770 50)⟩,⟨⟨Z335,(R (R Z4064 u63 63) u127 127),Z335,Z335⟩,(R u85 Z1111 85),(R u37 Z1961 37),(R u121 Z3041 121)⟩,⟨Z521,(R Z1339 u122 122),Z2215,Z3418⟩,⟨Z671,Z1533,Z2400,Z3658⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3916,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u50 Z901 50),(R Z1813 u97 97),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R u1 Z408 1),Z4130,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1169 85),(R u56 Z2017 56),(R u57 Z3112 57)⟩,⟨Z547,Z1392,Z2243,Z3506⟩,⟨Z722,Z1554,Z2439,Z3733⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3945,(R u20 Z149 20),(R u20 Z149 20)⟩,Z979,(R Z1865 u108 108),(R u57 Z2927 57)⟩,⟨Z465,(R u56 Z1202 56),Z2052,(R Z3205 u122 122)⟩,⟨Z570,(R Z1446 u84 84),Z2333,Z3568⟩,⟨Z778,(R Z1603 u127 127),Z2488,Z3776⟩⟩,⟨⟨⟨Z182,(R (R Z3980 u63 63) u127 127),Z182,Z182⟩,(R u85 Z1060 85),(R u37 Z1911 37),(R u57 Z2950 57)⟩,⟨Z499,Z1288,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3321⟩,⟨(R Z613 u108 108),Z1512,(R u106 Z2368 106),Z3616⟩,⟨Z795,Z1651,Z2641,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,Z821,Z1785,Z2806⟩,⟨⟨(R Z349 u69 69),Z4072,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1131 21),(R u101 Z1985 101),(R (R Z3075 u28 28) u64 64)⟩,⟨Z529,(R Z1362 u28 28),(R Z2220 u108 108),Z3432⟩,⟨Z686,Z1539,Z2413,Z3665⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3923,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R (R Z931 u81 81) u84 84) u114 114),(R Z1839 u52 52),(R u57 Z2915 57)⟩,⟨⟨(R u65 Z434 65),Z4138,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1182,(R u56 Z2025 56),Z3158⟩,⟨Z554,Z1424,(R u101 Z2304 101),Z3512⟩,⟨Z734,Z1561,(R Z2459 u64 64),Z3746⟩⟩,⟨⟨⟨Z156,Z3952,Z156,Z156⟩,(R (R Z983 u81 81) u84 84),(R Z1870 u108 108),(R u121 Z2936 121)⟩,⟨Z476,Z1235,(R Z2061 u120 120),(R Z3210 u122 122)⟩,⟨(R Z586 u28 28),(R u85 Z1475 85),Z2345,Z3574⟩,⟨Z783,(R Z1627 u28 28),(R (R u50 Z2562 50) u52 52),Z3784⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4040,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1077 21),(R u101 Z1933 101),Z2999⟩,⟨(R u106 Z503 106),(R Z1311 u28 28),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3327⟩,⟨(R Z617 u108 108),Z1516,(R u106 Z2372 106),Z3620⟩,⟨Z805,Z1657,Z2645,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,Z810,(R (R Z1734 u33 33) u42 42),(R (R (R Z2699 u84 84) u114 114) u120 120)⟩,⟨⟨Z291,Z4050,Z291,Z291⟩,(R u21 Z1085 21),(R u101 Z1938 101),(R u57 Z3014 57)⟩,⟨Z513,Z1325,Z2192,Z3341⟩,⟨Z645,Z1521,Z2382,Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3901,(R u65 Z69 65),(R u65 Z69 65)⟩,Z827,Z1799,(R (R (R Z2854 u117 117) u120 120) u127 127)⟩,⟨⟨Z400,Z4105,Z400,Z400⟩,(R u85 Z1156 85),(R u101 Z1997 101),Z3096⟩,⟨Z539,Z1367,Z2230,Z3439⟩,⟨Z705,Z1544,(R Z2429 u127 127),Z3690⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3931,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u20 Z943 20),Z1847,(R u57 Z2920 57)⟩,⟨⟨(R u65 Z446 65),(R (R Z4153 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u56 Z1191 56),(R u56 Z2031 56),(R Z3181 u64 64)⟩,⟨Z559,Z1433,(R u101 Z2316 101),Z3521⟩,⟨Z765,Z1580,Z2477,Z3759⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3965,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u20 Z1001 20),(R u101 Z1895 101),(R u121 Z2941 121)⟩,⟨(R u106 Z489 106),(R u57 Z1251 57),(R u121 (R u106 Z2096 106) 121),(R (R Z3311 u120 120) u127 127)⟩,⟨Z592,Z1501,Z2358,Z3602⟩,⟨Z788,Z1635,Z2613,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,Z814,(R u106 Z1756 106),(R u56 (R u50 Z2766 50) 56)⟩,⟨⟨Z331,Z4058,Z331,Z331⟩,(R u85 Z1107 85),Z1958,(R u121 Z3029 121)⟩,⟨Z518,(R Z1336 u122 122),Z2196,Z3408⟩,⟨(R Z668 u69 69),Z1529,Z2389,Z3653⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3908,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u20 Z897 20),Z1809,(R u56 Z2875 56)⟩,⟨⟨Z404,(R (R Z4113 u63 63) u127 127),Z404,Z404⟩,(R u85 Z1166 85),Z2009,(R (R Z3102 u108 108) u122 122)⟩,⟨Z544,Z1389,Z2240,Z3500⟩,⟨Z719,Z1548,(R Z2434 u127 127),Z3721⟩⟩,⟨⟨⟨Z139,(R (R Z3939 u63 63) u127 127),Z139,Z139⟩,Z954,Z1856,(R u57 Z2924 57)⟩,⟨Z459,(R u20 Z1199 20),Z2046,Z3187⟩,⟨Z565,(R Z1442 u84 84),Z2325,Z3563⟩,⟨Z774,Z1587,Z2485,Z3763⟩⟩,⟨⟨⟨Z176,Z3972,Z176,Z176⟩,(R (R (R u20 Z1015 20) u28 28) u52 52),(R u37 Z1907 37),(R (R u121 Z2945 121) u122 122)⟩,⟨Z496,(R u121 Z1274 121),(R u106 Z2148 106),Z3317⟩,⟨Z603,Z1507,Z2365,Z3613⟩,⟨Z792,Z1645,(R Z2619 u52 52),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3876,(R u1 Z44 1),(R u1 Z44 1)⟩,Z818,Z1773,(R u50 Z2771 50)⟩,⟨⟨Z343,Z4067,Z343,Z343⟩,(R u85 Z1112 85),(R u37 Z1969 37),Z3052⟩,⟨Z522,(R Z1340 u122 122),(R Z2217 u108 108),Z3424⟩,⟨Z674,Z1536,(R Z2406 u63 63),Z3660⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3917 u63 63) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u50 Z903 50),(R Z1814 u97 97),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4131,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1170 85),(R u56 Z2019 56),(R u121 Z3137 121)⟩,⟨Z548,Z1393,(R u37 Z2278 37),Z3508⟩,⟨Z723,Z1556,Z2450,Z3735⟩⟩,⟨⟨⟨Z150,Z3946,Z150,Z150⟩,Z980,(R Z1866 u108 108),(R u57 Z2928 57)⟩,⟨Z470,Z1216,Z2055,(R Z3206 u122 122)⟩,⟨Z576,(R u21 Z1449 21),Z2339,Z3569⟩,⟨Z780,Z1606,(R u57 (R u50 Z2490 50) 57),Z3778⟩⟩,⟨⟨⟨Z185,Z4034,Z185,Z185⟩,(R u85 Z1062 85),(R u37 Z1913 37),(R u57 (R u50 Z2951 50) 57)⟩,⟨(R u106 Z500 106),Z1305,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3322⟩,⟨(R Z614 u108 108),Z1513,Z2369,Z3617⟩,⟨Z796,Z1653,Z2642,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,Z822,(R Z1788 u33 33),(R u56 Z2812 56)⟩,⟨⟨(R Z352 u69 69),Z4076,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1133 21),(R u101 Z1986 101),(R (R Z3076 u28 28) u52 52)⟩,⟨Z531,(R Z1363 u28 28),(R Z2221 u108 108),Z3433⟩,⟨Z687,Z1540,Z2415,Z3666⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3924,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R Z932 u81 81) u84 84) u114 114),(R Z1842 u52 52),(R u57 Z2916 57)⟩,⟨⟨(R u65 Z437 65),Z4139,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u20 Z1187 20),Z2026,Z3167⟩,⟨Z555,Z1426,(R u101 Z2307 101),Z3514⟩,⟨Z747,Z1565,(R Z2460 u64 64),Z3752⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3958,(R u20 Z157 20),(R u20 Z157 20)⟩,(R (R Z985 u81 81) u84 84),(R u37 Z1875 37),(R u121 Z2937 121)⟩,⟨(R Z481 u42 42),(R u57 Z1239 57),Z2064,Z3302⟩,⟨(R Z588 u28 28),(R u85 Z1481 85),Z2349,Z3577⟩,⟨Z784,(R (R Z1628 u28 28) u64 64),(R (R u50 Z2563 50) u52 52),Z3787⟩⟩,⟨⟨⟨Z284,Z4041,Z284,Z284⟩,(R u21 Z1078 21),(R u101 Z1934 101),(R u57 Z3001 57)⟩,⟨(R u106 Z504 106),(R Z1312 u28 28),Z2170,Z3328⟩,⟨Z618,Z1517,(R u106 Z2373 106),Z3632⟩,⟨Z806,Z1658,Z2646,Z3858⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
