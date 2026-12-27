import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2695797 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326221) (lf 57349) (lf 57349)) (node (lf 106113677910173) (lf 14362894422) (lf 106113677910173) (lf 106113677910173)) (lf 16845873339) (lf 68725987057741)) (node (node (lf 9731907717) (lf 3522871) (lf 9731907717) (lf 9731907717)) (lf 6715398561535624495238) (lf 106115691307167) (lf 127008828350631)) (node (node (lf 29138736029715) (lf 3342701) (lf 29138736029715) (lf 29138736029715)) (lf 91277957943850287122137102) (lf 1630345) (lf 141303419363565)) (node (node (lf 10404368998033204142098) (lf 16644276252) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363464594523139899412) (lf 123709085556881) (lf 1711436586065690684))) (node (node (node (lf 2483101701) (lf 3490073) (lf 2483101701) (lf 2483101701)) (node (lf 1351843) (lf 123159664394326) (lf 1351843) (lf 1351843)) (lf 35738221912093) (lf 139103053717661)) (node (node (lf 112710479126669) (lf 3260741) (lf 112710479126669) (lf 112710479126669)) (lf 101716705222821) (lf 141300197744825) (lf 876643)) (node (node (lf 99516071190661) (lf 3375485) (lf 99516071190661) (lf 99516071190661)) (lf 26941055115281) (lf 1053962173398220994) (lf 2023669)) (node (node (lf 88521223397525) (lf 15033172003) (lf 88521223397525) (lf 88521223397525)) (lf 34638307581975) (lf 8043744303020015894674) (lf 9445872513899808129212))) (node (node (node (lf 7231862348606289805445) (lf 3309861) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119098552453) (lf 15772450916) (lf 95119098552453) (lf 95119098552453)) (lf 106115557138605) (lf 712735)) (node (node (lf 113810124955783) (lf 3391829) (lf 113810124955783) (lf 113810124955783)) (lf 1532079) (lf 581699) (lf 132507057823949)) (node (node (lf 47832447000599) (lf 105562780467216) (lf 47832447000599) (lf 47832447000599)) (lf 97318390276241) (lf 15906611405) (lf 16980582645)) (node (node (lf 4228128799) (lf 131952670539816) (lf 4228128799) (lf 4228128799)) (lf 9076653869361651925142) (lf 14430134423) (lf 141303419248833))) (node (node (node (lf 13355901063) (lf 3408175) (lf 13355901063) (lf 13355901063)) (lf 56628540153895) (lf 4362592315) (lf 59930162274341)) (node (node (lf 1204243) (lf 3473761) (lf 1204243) (lf 1204243)) (lf 15906250925) (lf 8412670172895966150788) (lf 7449927759)) (node (node (lf 118208171532423) (lf 116558433779736) (lf 118208171532423) (lf 118208171532423)) (lf 3557187603) (lf 62128917192783) (lf 17249018103)) (node (node (lf 35736342749209) (lf 125356540198966) (lf 35736342749209) (lf 35736342749209)) (lf 136901614280873) (lf 2039961) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3440913) (lf 1106053) (lf 1106053)) (node (lf 106113677910161) (lf 15436636262) (lf 106113677910161) (lf 106113677910161)) (lf 16845856923) (lf 51132995575837)) (node (node (lf 11342585993) (lf 3309885) (lf 11342585993) (lf 11342585993)) (lf 22542605918217) (lf 864796144299262110) (lf 1071983720075411622)) (node (node (lf 29139004497941) (lf 3375473) (lf 29139004497941) (lf 29139004497941)) (lf 16040468655) (lf 114362498449544) (lf 141303419347121)) (node (node (lf 102815008792731) (lf 105563719991326) (lf 102815008792731) (lf 102815008792731)) (lf 99517816152213) (lf 16174948497) (lf 1711436585126035516))) (node (node (node (lf 4630814725) (lf 3277083) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 15772336214) (lf 1351717) (lf 1351717)) (lf 68723570810925) (lf 9298167940976811344028)) (node (node (lf 112711552966797) (lf 3227975) (lf 112711552966797) (lf 112711552966797)) (lf 828755251310133384) (lf 106115557171361) (lf 2056427)) (node (node (lf 117110136283269) (lf 3506557) (lf 117110136283269) (lf 117110136283269)) (lf 35737416572945) (lf 7315529805) (lf 2007219)) (node (node (lf 121506572230797) (lf 16107462768) (lf 121506572230797) (lf 121506572230797)) (lf 1396149973036613654) (lf 1531274456545771540) (lf 1007679))) (node (node (node (lf 4764803079) (lf 3408169) (lf 4764803079) (lf 4764803079)) (node (lf 125905424130181) (lf 138553901154406) (lf 125905424130181) (lf 125905424130181)) (lf 139101174472877) (lf 6510223393)) (node (node (lf 44531361882121) (lf 3539285) (lf 44531361882121) (lf 44531361882121)) (lf 1417261) (lf 1630403) (lf 132507057627309)) (node (node (lf 84023517438318590189256710) (lf 123154966773776) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132503030833297) (lf 1695823) (lf 16980549861)) (node (node (lf 105014032031887) (lf 117659824472116) (lf 105014032031887) (lf 105014032031887)) (lf 106115288719541) (lf 16711868629) (lf 1157563658807279808))) (node (node (node (lf 13745036271623) (lf 3309873) (lf 13745036271623) (lf 13745036271623)) (lf 56628540137479) (lf 35738356146207) (lf 1099008066820260036)) (node (node (lf 10134659219) (lf 3228003) (lf 10134659219) (lf 10134659219)) (lf 12684992653) (lf 14430101703) (lf 132507192058031)) (node (node (lf 7896026202252887867526) (lf 126454038577176) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12550840499) (lf 12396716473473078771788) (lf 2056315)) (node (node (lf 18143888220177) (lf 13087801408) (lf 18143888220177) (lf 18143888220177)) (lf 9150418326558640242840) (lf 745555) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3522835) (lf 1204359) (lf 1204359)) (node (lf 106113677893777) (lf 16913031292) (lf 106113677893777) (lf 106113677893777)) (lf 35738222026781) (lf 105181121517887267174711324)) (node (node (lf 24740957921293) (lf 3440961) (lf 24740957921293) (lf 24740957921293)) (lf 2751782921) (lf 11806208975238779502624) (lf 6913040425)) (node (node (lf 46732801155093) (lf 3539313) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 1679555) (lf 1153054011731607728)) (node (node (lf 102815008776339) (lf 125354929586206) (lf 102815008776339) (lf 102815008776339)) (lf 9002857885867424759972) (lf 6107603027) (lf 139105067180253))) (node (node (node (lf 11074084997) (lf 3391773) (lf 11074084997) (lf 11074084997)) (node (lf 55528894308389) (lf 125359358771296) (lf 55528894308389) (lf 55528894308389)) (lf 95509714830349899919622172) (lf 6510272543)) (node (node (lf 9961593105864873607183) (lf 3195211) (lf 9961593105864873607183) (lf 9961593105864873607183)) (lf 483373) (lf 141300197695665) (lf 62129722662957)) (node (node (lf 17044108140563) (lf 3408255) (lf 17044108140563) (lf 17044108140563)) (lf 91882494582086001678942224) (lf 5167947789) (lf 2023603)) (node (node (lf 121506572181645) (lf 98967321215016) (lf 121506572181645) (lf 121506572181645)) (lf 105015777091735) (lf 14295916741) (lf 141304224751841))) (node (node (node (lf 79187223900077411688054791) (lf 3522857) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 125906229436549) (lf 16644964464) (lf 125906229436549) (lf 125906229436549)) (lf 139100905971869) (lf 1859683)) (node (node (lf 82209907429036952849072136) (lf 3473751) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4094009381) (lf 55531042086981) (lf 139104127393965)) (node (node (lf 87421443301511) (lf 85772107743256) (lf 87421443301511) (lf 87421443301511)) (lf 132504104607889) (lf 647183) (lf 16443547829)) (node (node (lf 855771900802187414) (lf 15772057652) (lf 855771900802187414) (lf 855771900802187414)) (lf 106115288719529) (lf 1761433) (lf 3195139))) (node (node (node (lf 22541666230281) (lf 3473717) (lf 22541666230281) (lf 22541666230281)) (lf 127005338443943) (lf 4228341815) (lf 9003074083391570215076)) (node (node (lf 10403111059) (lf 3424613) (lf 10403111059) (lf 10403111059)) (lf 1433647) (lf 14430036103) (lf 1080995317913796782)) (node (node (lf 10330320810210796666888) (lf 16644243480) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12550824083) (lf 14027448465) (lf 1007675)) (node (node (lf 53328528777233) (lf 125357211287616) (lf 53328528777233) (lf 53328528777233)) (lf 4228358203) (lf 1126020867820241050) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 3375385) (lf 1597587) (lf 1597587)) (node (lf 8264866511433774596240) (lf 15772319828) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723570860061) (lf 139103322218709)) (node (node (lf 9887797121271134814221) (lf 3547567) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 97318121824421) (lf 1441187619047604256) (lf 197918938923048)) (node (node (lf 99516071190675) (lf 3252619) (lf 99516071190675) (lf 99516071190675)) (lf 35737416622121) (lf 1794255) (lf 811091)) (node (node (lf 51131384569869) (lf 12886237248) (lf 51131384569869) (lf 51131384569869)) (lf 9002857885867424645268) (lf 14295916691) (lf 139104127525053))) (node (node (node (lf 13221601413) (lf 3211553) (lf 13221601413) (lf 13221601413)) (node (lf 55528894275589) (lf 131956428636256) (lf 55528894275589) (lf 55528894275589)) (lf 139101174472891) (lf 6107619359)) (node (node (lf 113809185431687) (lf 3342667) (lf 113809185431687) (lf 113809185431687)) (lf 1433773) (lf 9445602264933595480224) (lf 68726792429613)) (node (node (lf 30238650343447) (lf 83572547584016) (lf 30238650343447) (lf 30238650343447)) (lf 106114751783057) (lf 15906513101) (lf 1859795)) (node (node (lf 8117414157133615939724) (lf 123156577386536) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 105015642742935) (lf 9003002017000365523092) (lf 141304224555201))) (node (node (node (lf 13355786375) (lf 3260715) (lf 13355786375) (lf 13355786375)) (lf 1368103) (lf 9298023808194401632412) (lf 1876069)) (node (node (lf 7674638247921714299016) (lf 3318163) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7315365933) (lf 15369609413) (lf 1957999)) (node (node (lf 100615985488019) (lf 98966247473176) (lf 100615985488019) (lf 100615985488019)) (lf 8855301943827497320592) (lf 13893165199) (lf 16712130743)) (node (node (lf 1318945) (lf 105565330604086) (lf 1318945) (lf 1318945)) (lf 106115288703145) (lf 2040021) (lf 3285391))) (node (node (node (lf 92919001325703) (lf 3408183) (lf 92919001325703) (lf 92919001325703)) (lf 100617059360903) (lf 106115691405495) (lf 7449927751)) (node (node (lf 14161240211) (lf 3228009) (lf 14161240211) (lf 14161240211)) (lf 4228243495) (lf 8486466157489704943750) (lf 7584210993)) (node (node (lf 1261025489527668744) (lf 116558702215196) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 11363464594523139899412) (lf 15101206733) (lf 1135045110511911098)) (node (node (lf 53330676293657) (lf 16644571200) (lf 53330676293657) (lf 53330676293657)) (lf 4228341787) (lf 51133398294557) (lf 3293449))))) (node (node (node (node (node (lf 155653) (lf 3211535) (lf 155653) (lf 155653)) (node (lf 123705863954589) (lf 15033172035) (lf 123705863954589) (lf 123705863954589)) (lf 12819325083) (lf 53332555702301)) (node (node (lf 11342520453) (lf 3391803) (lf 11342520453) (lf 11342520453)) (lf 8486285992611741450374) (lf 105015911309471) (lf 131407143297191)) (node (node (lf 46730922074131) (lf 3211631) (lf 46730922074131) (lf 46730922074131)) (lf 11879702695) (lf 1712325) (lf 132507192107217)) (node (node (lf 10404369013426501156891) (lf 92369580261406) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1387141674136010772) (lf 132505178579089) (lf 1711436586065559612))) (node (node (node (lf 4630585349) (lf 3522841) (lf 4630585349) (lf 4630585349)) (node (lf 1368227) (lf 125358687682646) (lf 1368227) (lf 1368227)) (lf 68723839311917) (lf 139103053652125)) (node (node (lf 112711552868493) (lf 3293509) (lf 112711552868493) (lf 112711552868493)) (lf 6789194545579406164104) (lf 141300197744817) (lf 1007723)) (node (node (lf 117110136316053) (lf 3391869) (lf 117110136316053) (lf 117110136316053)) (lf 62125695672361) (lf 1679437) (lf 2056437)) (node (node (lf 121506840682651) (lf 15033720928) (lf 121506840682651) (lf 121506840682651)) (lf 1396149973036711974) (lf 1744981) (lf 9335178535360133824700))) (node (node (node (lf 1105927) (lf 3211559) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 16644866148) (lf 125905692598437) (lf 125905692598437)) (lf 106115557138589) (lf 1843297)) (node (node (lf 113811198828687) (lf 3424597) (lf 113811198828687) (lf 113811198828687)) (lf 1925295) (lf 680003) (lf 132507057823917)) (node (node (lf 47832446984211) (lf 13087408144) (lf 47832446984211) (lf 47832446984211)) (lf 132503030833321) (lf 14832738445) (lf 16712114405)) (node (node (lf 4228112407) (lf 16644374568) (lf 4228112407) (lf 4228112407)) (lf 9076626847213796245654) (lf 14430036119) (lf 1157563659344281824))) (node (node (node (lf 13356032135) (lf 3457327) (lf 13356032135) (lf 13356032135)) (lf 56627600613383) (lf 35738356211759) (lf 13134568224772871192612)) (node (node (lf 1812127763) (lf 3490145) (lf 1812127763) (lf 1812127763)) (lf 12684992677) (lf 1630279) (lf 7449927727)) (node (node (lf 118209782210711) (lf 117657945423896) (lf 118209782210711) (lf 118209782210711)) (lf 3959873587) (lf 62128917192781) (lf 16712130745)) (node (node (lf 53328528793625) (lf 12214689846) (lf 53328528793625) (lf 53328528793625)) (lf 136901614280857) (lf 1117015867253227672) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 1204357) (lf 1204357)) (node (lf 123705863954577) (lf 16107724912) (lf 123705863954577) (lf 123705863954577)) (lf 9224227824150620029082) (lf 68725718556701)) (node (node (lf 1155085) (lf 3350935) (lf 1155085) (lf 1155085)) (lf 2751782949) (lf 1581121) (lf 1108012517094375590)) (node (node (lf 46731190542357) (lf 3408241) (lf 46731190542357) (lf 46731190542357)) (lf 12819226791) (lf 745549) (lf 1153054011731837136)) (node (node (lf 120407194837147) (lf 116558836432926) (lf 120407194837147) (lf 120407194837147)) (lf 103916265447589) (lf 132506252353681) (lf 141304224768237))) (node (node (node (lf 78582687194285503361908741) (lf 3293467) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 29140078370853) (lf 131955757547606) (lf 29140078370853) (lf 29140078370853)) (lf 68723570810909) (lf 9298167940976408625308)) (node (node (lf 918828891648401540) (lf 3293511) (lf 918828891648401540) (lf 918828891648401540)) (lf 828759099802173576) (lf 141300197728441) (lf 1941613)) (node (node (lf 7822122132367603810436) (lf 3539325) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 62126769446953) (lf 5436448781) (lf 2056439)) (node (node (lf 88521223348365) (lf 2031651) (lf 88521223348365) (lf 88521223348365)) (lf 11437260579116744491030) (lf 1531270608053633044) (lf 909375))) (node (node (node (lf 1543626759) (lf 3424553) (lf 1543626759) (lf 1543626759)) (node (lf 99517413499013) (lf 16107044971) (lf 99517413499013) (lf 99517413499013)) (lf 139101174472861) (lf 1585320401323032608)) (node (node (lf 44533509398541) (lf 3359063) (lf 44533509398541) (lf 44533509398541)) (lf 3288703013) (lf 1728707) (lf 139104127590605)) (node (node (lf 84023517546408279781031942) (lf 125353990062096) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106114751733905) (lf 663631) (lf 16980549845)) (node (node (lf 105014031999119) (lf 123157382692916) (lf 105014031999119) (lf 105014031999119)) (lf 101717107974313) (lf 1843415) (lf 1157561459784024256))) (node (node (node (lf 22541666164743) (lf 3375413) (lf 22541666164743) (lf 22541666164743)) (lf 88859811084653856798556166) (lf 4362592303) (lf 1099008066820260004)) (node (node (lf 10403094675) (lf 3309923) (lf 10403094675) (lf 10403094675)) (lf 15906349229) (lf 15503843527) (lf 132507191861423)) (node (node (lf 1253401) (lf 10201423896) (lf 1253401) (lf 1253401)) (lf 12148170899) (lf 12396716465226540220432) (lf 1024123)) (node (node (lf 35736342732825) (lf 116561118134336) (lf 35736342732825) (lf 35736342732825)) (lf 9150449853405433495704) (lf 745499) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3277079) (lf 1335431) (lf 1335431)) (node (lf 123705863938193) (lf 117661971955796) (lf 123705863938193) (lf 123705863938193)) (lf 68723839311931) (lf 139103322218715)) (node (node (lf 42333143965709) (lf 3473729) (lf 42333143965709) (lf 42333143965709)) (lf 2751766537) (lf 1441187619047702576) (lf 7584145449)) (node (node (lf 29139004465157) (lf 3359091) (lf 29139004465157) (lf 29139004465157)) (lf 16040452239) (lf 1794253) (lf 1153054011597390000)) (node (node (lf 120409073901723) (lf 126454441230366) (lf 120409073901723) (lf 120409073901723)) (lf 9002857885867424759956) (lf 5704933395) (lf 141304224653533))) (node (node (node (lf 13221568645) (lf 3440925) (lf 13221568645) (lf 13221568645)) (node (lf 55528088969221) (lf 126458870415456) (lf 55528088969221) (lf 55528088969221)) (lf 95509714816837451367415836) (lf 794703)) (node (node (lf 9961593105864873598982) (lf 3244363) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 483375) (lf 7121298999747529801888) (lf 68727060930637)) (node (node (lf 30238247673875) (lf 3441023) (lf 30238247673875) (lf 30238247673875)) (lf 106114751783081) (lf 7315628109) (lf 2056419)) (node (node (lf 6936696433977169445004) (lf 100066832859176) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 135802505339063) (lf 14832804037) (lf 141304224751809))) (node (node (node (lf 9597689991) (lf 3162411) (lf 9597689991) (lf 9597689991)) (node (lf 6641602578041397330052) (lf 138554572243056) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100905906333) (lf 6913040483)) (node (node (lf 82209907429036952849055752) (lf 3490135) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3020201997) (lf 46734412128261) (lf 8855504637150434525356)) (node (node (lf 100615985504407) (lf 86871619387416) (lf 100615985504407) (lf 100615985504407)) (lf 7084346957107568115856) (lf 16040730831) (lf 16443416757)) (node (node (lf 855771900802187406) (lf 131953475846196) (lf 855771900802187406) (lf 855771900802187406)) (lf 136902151184567) (lf 16711868569) (lf 3227907))) (node (node (node (lf 9740061023700435124228) (lf 3506485) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 100616656707719) (lf 34638307647519) (lf 1099008066820014244)) (node (node (lf 12013723795) (lf 3457381) (lf 12013723795) (lf 12013723795)) (lf 3288719399) (lf 15503777927) (lf 1080995317913600174)) (node (node (lf 1261025489527685140) (lf 86871887822876) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 6863008549520194945170) (lf 132506252353743) (lf 16980599003)) (node (node (lf 53330676293661) (lf 126456722931776) (lf 53330676293661) (lf 53330676293661)) (lf 4094124083) (lf 1810525) (lf 3408135)))) (node (node (node (node (lf 873787397950718084) (lf 3408153) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 303139) (lf 131955623329876) (lf 303139) (lf 303139)) (lf 35738221977645) (lf 139103322218701)) (node (node (lf 9887797121271134789636) (lf 3178821) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 101716168335525) (lf 1441187618913386528) (lf 197919610028072)) (node (node (lf 99516339626131) (lf 3449251) (lf 99516339626131) (lf 99516339626131)) (lf 35737416622097) (lf 1925327) (lf 811059)) (node (node (lf 85837127537679366701088780) (lf 14228414548) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1499191) (lf 14698602707) (lf 9445872513900345131228))) (node (node (node (lf 11074183301) (lf 3178789) (lf 11074183301) (lf 11074183301)) (node (lf 88255274378863047984037892) (lf 16644833376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399665309) (lf 745503)) (node (node (lf 96217938927759) (lf 3178833) (lf 96217938927759) (lf 96217938927759)) (lf 1417379) (lf 9445602264933327044768) (lf 110016382146554406048989228)) (node (node (lf 47830836387863) (lf 85771570872336) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607919) (lf 14832738501) (lf 1859763)) (node (node (lf 8117414155484147122316) (lf 125355600674856) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 135802505322663) (lf 1761367) (lf 141303956250849))) (node (node (node (lf 10134610055) (lf 3309867) (lf 10134610055) (lf 10134610055)) (lf 30239724216359) (lf 1564735) (lf 59930162520101)) (node (node (lf 7674638256168252850316) (lf 3375457) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686309) (lf 13758931077) (lf 7584211047)) (node (node (lf 118208171532435) (lf 105563317338136) (lf 118208171532435) (lf 118208171532435)) (lf 1466419) (lf 16040714383) (lf 16577781975)) (node (node (lf 18144022470681) (lf 116560447045686) (lf 18144022470681) (lf 18144022470681)) (lf 106115288703129) (lf 2040033) (lf 3293443))) (node (node (node (lf 11342520455) (lf 3424567) (lf 11342520455) (lf 11342520455)) (lf 127005875364007) (lf 106115691405471) (lf 7449927719)) (node (node (lf 7748434236364146507923) (lf 3309929) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3154436111) (lf 14027382981) (lf 62129856716849)) (node (node (lf 10268893333) (lf 117658213859356) (lf 10268893333) (lf 10268893333)) (lf 1387141674136125476) (lf 16174948557) (lf 2072701)) (node (node (lf 53330676293649) (lf 138551351017536) (lf 53330676293649) (lf 53330676293649)) (lf 94905178124558541550665754) (lf 53332555767885) (lf 3326217))))) (node (node (node (node (node (lf 548869) (lf 3260687) (lf 548869) (lf 548869)) (node (lf 106113677910169) (lf 15033983072) (lf 106113677910169) (lf 106113677910169)) (lf 16845889723) (lf 68725987057693)) (node (node (lf 92919001391241) (lf 3178813) (lf 92919001391241) (lf 92919001391241)) (lf 8486322024707295297670) (lf 105015642808479) (lf 1108016365720846534)) (node (node (lf 46732801122323) (lf 3285391) (lf 46732801122323) (lf 46732801122323)) (lf 12819243183) (lf 1613961) (lf 141303419363537)) (node (node (lf 10404369013426501148690) (lf 98966650126366) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 101716973740197) (lf 16175079633) (lf 14020088513050138345532))) (node (node (node (lf 2483134469) (lf 3195163) (lf 2483134469) (lf 2483134469)) (node (lf 1466531) (lf 126458199326806) (lf 1466531) (lf 1466531)) (lf 68723839311901) (lf 9298167940976811344076)) (node (node (lf 95118293049477) (lf 3162439) (lf 95118293049477) (lf 95118293049477)) (lf 828759099802173604) (lf 141300197744801) (lf 1941739)) (node (node (lf 99516339626117) (lf 3416479) (lf 99516339626117) (lf 99516339626117)) (lf 35737416605713) (lf 5436448837) (lf 2007267)) (node (node (lf 86322065875085) (lf 15302156388) (lf 86322065875085) (lf 86322065875085)) (lf 1396149973036711958) (lf 51132995510293) (lf 9445872510601273245884))) (node (node (node (lf 1543577607) (lf 3309863) (lf 1543577607) (lf 1543577607)) (node (lf 99517145063557) (lf 15435915366) (lf 99517145063557) (lf 99517145063557)) (lf 139101174472885) (lf 6510321745)) (node (node (lf 927837190414786694) (lf 3473749) (lf 927837190414786694) (lf 927837190414786694)) (lf 1532067) (lf 811075) (lf 139104396091597)) (node (node (lf 47832447049751) (lf 116557896908816) (lf 47832447049751) (lf 47832447049751)) (lf 106114751766673) (lf 15906480269) (lf 16712114389)) (node (node (lf 88521357615247) (lf 100067638165556) (lf 88521357615247) (lf 88521357615247)) (lf 9076653869361651826838) (lf 1108003719927611542) (lf 1157563659344281792))) (node (node (node (lf 7305658333200028598407) (lf 3178801) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 30239724199943) (lf 35738356211743) (lf 125909316706469)) (node (node (lf 5570224147) (lf 3514795) (lf 5570224147) (lf 5570224147)) (lf 11611185293) (lf 56630687883271) (lf 110620845065368920025317422)) (node (node (lf 118209782145159) (lf 123155503644696) (lf 118209782145159) (lf 118209782145159)) (lf 3691405331) (lf 53331750395921) (lf 17249018041)) (node (node (lf 35736342749201) (lf 131953610063926) (lf 35736342749201) (lf 35736342749201)) (lf 136902151184553) (lf 1794139) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 3522833) (lf 1335429) (lf 1335429)) (node (lf 123708011454623) (lf 2031683) (lf 123708011454623) (lf 123708011454623)) (lf 1548349) (lf 68725718491165)) (node (node (lf 15944059559941) (lf 3375425) (lf 15944059559941) (lf 15944059559941)) (lf 26940786663433) (lf 35738356260913) (lf 1108016365720617126)) (node (node (lf 29138736029701) (lf 3457393) (lf 29138736029701) (lf 29138736029701)) (lf 11745419407) (lf 12175328519692063703106) (lf 1153054011731837104)) (node (node (lf 120407060603027) (lf 117658348077086) (lf 120407060603027) (lf 120407060603027)) (lf 101716973625493) (lf 1728595) (lf 141304224768221))) (node (node (node (lf 9463472261) (lf 3326235) (lf 9463472261) (lf 9463472261)) (node (lf 55528357437477) (lf 16644751446) (lf 55528357437477) (lf 55528357437477)) (lf 68723570745373) (lf 794715)) (node (node (lf 918828892453707908) (lf 3342663) (lf 918828892453707908) (lf 918828892453707908)) (lf 828759099802157192) (lf 141300197728433) (lf 68727060930661)) (node (node (lf 7822230218758660702340) (lf 3359103) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 62125695639569) (lf 6241755205) (lf 2023651)) (node (node (lf 121506840682645) (lf 2031779) (lf 121506840682645) (lf 121506840682645)) (lf 101717107957927) (lf 12544200348022960848916) (lf 210014909087806))) (node (node (node (lf 2617434119) (lf 3457321) (lf 2617434119) (lf 2617434119)) (node (lf 125906229502117) (lf 2031723) (lf 125906229502117) (lf 125906229502117)) (lf 103915996946589) (lf 15101304993)) (node (node (lf 44533509398537) (lf 3408215) (lf 44533509398537) (lf 44533509398537)) (lf 4094042157) (lf 1859779) (lf 139104127590573)) (node (node (lf 87421443301523) (lf 126453501706256) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607913) (lf 647239) (lf 16980549813)) (node (node (lf 7010483411371519295630) (lf 125356405981236) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 101717107974297) (lf 16711950551) (lf 3162371))) (node (node (node (lf 13745036271621) (lf 3391797) (lf 13745036271621) (lf 13745036271621)) (lf 100617059377319) (lf 4362592287) (lf 1062975421309026468)) (node (node (lf 12013707411) (lf 3342691) (lf 12013707411) (lf 12013707411)) (lf 15906218125) (lf 13893165191) (lf 131407143362735)) (node (node (lf 18143619768329) (lf 15771828248) (lf 18143619768329) (lf 18143619768329)) (lf 12550856883) (lf 15101206735) (lf 8389615707)) (node (node (lf 53328528777241) (lf 117660629778496) (lf 53328528777241) (lf 53328528777241)) (lf 9150449853405299277976) (lf 14832853203) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3293463) (lf 1597575) (lf 1597575)) (node (lf 123708011454621) (lf 123159530176596) (lf 123708011454621) (lf 123708011454621)) (lf 33539064504349) (lf 123709890977949)) (node (node (lf 42333143932933) (lf 3506497) (lf 42333143932933) (lf 42333143932933)) (lf 3288670217) (lf 1441187619047702560) (lf 7584129065)) (node (node (lf 46732801187861) (lf 3391859) (lf 46732801187861) (lf 46732801187861)) (lf 8781505959783715618958) (lf 1925325) (lf 1007699)) (node (node (lf 981886983952621714) (lf 16644292638) (lf 981886983952621714) (lf 981886983952621714)) (lf 9002839869819446395028) (lf 5839151123) (lf 141304224653501))) (node (node (node (lf 10000375941) (lf 3490077) (lf 10000375941) (lf 10000375941)) (node (lf 29140078338053) (lf 15033262176) (lf 29140078338053) (lf 29140078338053)) (lf 106115557187765) (lf 794655)) (node (node (lf 87420906365063) (lf 3260747) (lf 87420906365063) (lf 87420906365063)) (lf 876591) (lf 9445602264933595545776) (lf 68727060930605)) (node (node (lf 47830433718291) (lf 3506559) (lf 47830433718291) (lf 47830433718291)) (lf 97318524493969) (lf 14027432133) (lf 2056403)) (node (node (lf 8117288054694580748428) (lf 116559507521576) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 101717107859607) (lf 14295802005) (lf 141304224686305))) (node (node (node (lf 10134560903) (lf 3195179) (lf 10134560903) (lf 10134560903)) (node (lf 8412490009117514285188) (lf 16913465468) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7084401006900703232156) (lf 106993846205060452603936802)) (node (node (lf 6493974569610265067656) (lf 3539287) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315234853) (lf 55531042021381) (lf 9298240007368015970476)) (node (node (lf 100615582834823) (lf 10939990040) (lf 100615582834823) (lf 100615582834823)) (lf 8855301943827497320616) (lf 14027448463) (lf 16712130791)) (node (node (lf 855771900802154638) (lf 16644472884) (lf 855771900802154638) (lf 855771900802154638)) (lf 136901614297257) (lf 1843413) (lf 3252619))) (node (node (node (lf 92918464454791) (lf 3522869) (lf 92918464454791) (lf 92918464454791)) (lf 127005875314855) (lf 4228309039) (lf 1892455)) (node (node (lf 14161207443) (lf 3178857) (lf 14161207443) (lf 14161207443)) (lf 4228259887) (lf 127008023109831) (lf 1076488969238724782)) (node (node (lf 1261021641035644936) (lf 98966515908636) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1482805) (lf 123709085573265) (lf 16980598971)) (node (node (lf 35736342700049) (lf 12885778496) (lf 35736342700049) (lf 35736342700049)) (lf 4094124059) (lf 53332555817045) (lf 3178761)))) (node (node (node (node (lf 1089541) (lf 3424537) (lf 1089541) (lf 1089541)) (node (lf 319523) (lf 16644735060) (lf 319523) (lf 319523)) (lf 35738221977629) (lf 123709890863261)) (node (node (lf 86321394720901) (lf 3195205) (lf 86321394720901) (lf 86321394720901)) (lf 101716705222823) (lf 106115691421881) (lf 893035)) (node (node (lf 117110136283283) (lf 3187075) (lf 117110136283283) (lf 117110136283283)) (lf 62126769446959) (lf 1794243) (lf 679987)) (node (node (lf 85837127663781805736280084) (lf 14362001443) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 34638307680295) (lf 14430134419) (lf 9445872513900345131196))) (node (node (node (lf 13221666949) (lf 3195173) (lf 13221666949) (lf 13221666949)) (node (lf 88255274414894044026257412) (lf 138553498501216) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139100906021045) (lf 712783)) (node (node (lf 113810124972175) (lf 3211601) (lf 113810124972175) (lf 113810124972175)) (lf 1532077) (lf 9445602263833815416992) (lf 110016824868412175078228012)) (node (node (lf 30238247673863) (lf 86871082516496) (lf 30238247673863) (lf 30238247673863)) (lf 132503030849681) (lf 15906480325) (lf 1728691)) (node (node (lf 8117414157133615890572) (lf 126455112319016) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 7010591510958326464662) (lf 5839052823) (lf 141303956250817))) (node (node (node (lf 11208351879) (lf 3326251) (lf 11208351879) (lf 11208351879)) (lf 56628003282983) (lf 35738356244535) (lf 7315693637)) (node (node (lf 7674638256168252850312) (lf 3408225) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12685025453) (lf 15369674949) (lf 7584211023)) (node (node (lf 118209782145171) (lf 10201096216) (lf 118209782145171) (lf 118209782145171)) (lf 3691421747) (lf 1071971074416623758) (lf 16577781943)) (node (node (lf 35736342749213) (lf 117659958689846) (lf 35736342749213) (lf 35736342749213)) (lf 136902151184565) (lf 1843353) (lf 3318163))) (node (node (node (lf 84122371432581) (lf 3473719) (lf 84122371432581) (lf 84122371432581)) (lf 127005338427527) (lf 106115691372719) (lf 6912794663)) (node (node (lf 1220629) (lf 3178861) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 1630405) (lf 7584194609)) (node (node (lf 6789122479188201341064) (lf 123155772080156) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1387141674136125460) (lf 14027432081) (lf 68726792364093)) (node (node (lf 87046201075363972919820304) (lf 14228676692) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 12819341499) (lf 68725987057749) (lf 3178765))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3326223) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123705863954585) (lf 15302418532) (lf 123705863954585) (lf 123705863954585)) (lf 12550824091) (lf 68725718556749)) (node (node (lf 10268844169) (lf 3277117) (lf 10268844169) (lf 10268844169)) (lf 1384489) (lf 864796144299327662) (lf 1108016365720846502)) (node (node (lf 15944596496389) (lf 3342703) (lf 15944596496389) (lf 15944596496389)) (lf 11879702671) (lf 1712265) (lf 141303419363505)) (node (node (lf 87421711769747) (lf 100066161770526) (lf 87421711769747) (lf 87421711769747)) (lf 103915996995733) (lf 15101206673) (lf 14020088513050138345532))) (node (node (node (lf 4630683653) (lf 3244315) (lf 4630683653) (lf 4630683653)) (node (lf 1859747) (lf 14362173526) (lf 1859747) (lf 1859747)) (lf 33538661785629) (lf 8265136760400524181660)) (node (node (lf 112710479093893) (lf 3211591) (lf 112710479093893) (lf 112710479093893)) (lf 792726454291169416) (lf 106115557171377) (lf 1958123)) (node (node (lf 117110136348821) (lf 3441021) (lf 117110136348821) (lf 117110136348821)) (lf 62126769446957) (lf 6241787981) (lf 2007251)) (node (node (lf 103914386186381) (lf 15436374118) (lf 103914386186381) (lf 103914386186381)) (lf 1396146124410372118) (lf 1531274456545771588) (lf 1007727))) (node (node (node (lf 2617319431) (lf 3375401) (lf 2617319431) (lf 2617319431)) (node (lf 125906229469349) (lf 16644882534) (lf 125906229469349) (lf 125906229469349)) (lf 106115557073053) (lf 6510321697)) (node (node (lf 927837191354310790) (lf 3490133) (lf 927837191354310790) (lf 927837191354310790)) (lf 1053944579064430754) (lf 1614019) (lf 139104396091565)) (node (node (lf 47832446984199) (lf 117657408552976) (lf 47832446984199) (lf 47832446984199)) (lf 132504104607917) (lf 8707854109071898083468) (lf 16712114357)) (node (node (lf 87421577519247) (lf 105565196386356) (lf 87421577519247) (lf 87421577519247)) (lf 9076653868811560468630) (lf 1761493) (lf 1157563659344150720))) (node (node (node (lf 1122313) (lf 3211569) (lf 1122313) (lf 1122313)) (lf 56628540203047) (lf 4362592311) (lf 130307497435301)) (node (node (lf 82814444134824463330082835) (lf 3539297) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 15906218149) (lf 12027736546106338197510) (lf 132507192058063)) (node (node (lf 7895918115861830975622) (lf 125354526933016) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12282405043) (lf 62128917192721) (lf 1153058410315284664)) (node (node (lf 53330676293663) (lf 16644489270) (lf 53330676293663) (lf 53330676293663)) (lf 7084382990303170461848) (lf 761947) (lf 3457285)))) (node (node (node (node (lf 1597573) (lf 3358995) (lf 1597573) (lf 1597573)) (node (lf 123705863938201) (lf 2031811) (lf 123705863938201) (lf 123705863938201)) (lf 35738222026805) (lf 105181121531399715726917660)) (node (node (lf 24740152582149) (lf 3408193) (lf 24740152582149) (lf 24740152582149)) (lf 3288670247) (lf 35738356260897) (lf 7584145509)) (node (node (lf 46730922074117) (lf 3482023) (lf 46730922074117) (lf 46730922074117)) (lf 16040452263) (lf 1695949) (lf 1085498367919390896)) (node (node (lf 120409073885339) (lf 123155906297886) (lf 120409073885339) (lf 120409073885339)) (lf 6936804533563976614036) (lf 5839167571) (lf 141304224768189))) (node (node (node (lf 10000343173) (lf 3375389) (lf 10000343173) (lf 10000343173)) (node (lf 29139809902597) (lf 138552827412566) (lf 29139809902597) (lf 29139809902597)) (lf 95507501207548606221221916) (lf 794711)) (node (node (lf 9961593097067841052678) (lf 3162443) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 385069) (lf 106115288670369) (lf 62129722662989)) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (lf 62126769446929) (lf 7315497029) (lf 2023635)) (node (node (lf 121506840682637) (lf 16912769148) (lf 121506840682637) (lf 121506840682637)) (lf 105015777091751) (lf 1531274456545656852) (lf 141304224751857))) (node (node (node (lf 4765048839) (lf 3506473) (lf 4765048839) (lf 4765048839)) (node (lf 125905692565637) (lf 2031851) (lf 125905692565637) (lf 125905692565637)) (lf 139100905971885) (lf 1153045214430625952)) (node (node (lf 82208726765350394861289480) (lf 3424599) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 7315267629) (lf 1613893) (lf 130307497500845)) (node (node (lf 100615582834835) (lf 16644177936) (lf 100615582834835) (lf 100615582834835)) (lf 132503030800529) (lf 909391) (lf 16443547861)) (node (node (lf 720663361889681550) (lf 12080472116) (lf 720663361889681550) (lf 720663361889681550)) (lf 136901614297269) (lf 2040023) (lf 3187075))) (node (node (node (lf 22541666164741) (lf 3424565) (lf 22541666164741) (lf 22541666164741)) (lf 96218610196615) (lf 34638576148511) (lf 1099004218327990436)) (node (node (lf 14161191059) (lf 3391845) (lf 14161191059) (lf 14161191059)) (lf 8707709976289488437388) (lf 15503909063) (lf 1080995317913796814)) (node (node (lf 18143619751945) (lf 131951596797976) (lf 18143619751945) (lf 18143619751945)) (lf 12282388627) (lf 16174948559) (lf 8389615675)) (node (node (lf 35736342732817) (lf 123158187999296) (lf 35736342732817) (lf 35736342732817)) (lf 1531963) (lf 14698569883) (lf 3358983)))) (node (node (node (node (lf 1335443) (lf 3326231) (lf 1335443) (lf 1335443)) (node (lf 123708011454617) (lf 126458065109076) (lf 123708011454617) (lf 123708011454617)) (lf 68723570860085) (lf 139103053766813)) (node (node (lf 9887797121270329483268) (lf 3522881) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10920688686960707141640) (lf 11806208975238779502624) (lf 197919610028132)) (node (node (lf 46732801122309) (lf 3539315) (lf 46732801122309) (lf 46732801122309)) (lf 1450033) (lf 1695939) (lf 1007667)) (node (node (lf 1286173) (lf 12215148598) (lf 1286173) (lf 1286173)) (lf 9002857884217955877012) (lf 14698586323) (lf 141304224522429))) (node (node (node (lf 11074117765) (lf 3522845) (lf 11074117765) (lf 11074117765)) (node (lf 55528894341157) (lf 15772418144) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187741) (lf 745559)) (node (node (lf 96216999387271) (lf 3293515) (lf 96216999387271) (lf 96216999387271)) (lf 10994736881380318609442) (lf 9445602264933595545760) (lf 68726792429645)) (node (node (lf 17044108140551) (lf 3539327) (lf 17044108140551) (lf 17044108140551)) (lf 132503030849705) (lf 14832771277) (lf 2056371)) (node (node (lf 8117414157133615939732) (lf 117659019165736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 135802102669463) (lf 121510330671253) (lf 141304224686273))) (node (node (node (lf 11208302727) (lf 3244331) (lf 11208302727) (lf 11208302727)) (lf 8412526040113556504708) (lf 9298023808194401697964) (lf 15504023779)) (node (node (lf 7674566190327676371080) (lf 3277149) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094009357) (lf 11953940561512599404548) (lf 9298226494919463764140)) (node (node (lf 118209782161559) (lf 92369177608216) (lf 118209782161559) (lf 118209782161559)) (lf 8855234388183685070992) (lf 16040714439) (lf 16712130775)) (node (node (lf 855771350710796430) (lf 138550545711156) (lf 855771350710796430) (lf 855771350710796430)) (lf 136901614297241) (lf 16711950549) (lf 3260675))) (node (node (node (lf 9731907719) (lf 3359031) (lf 9731907719) (lf 9731907719)) (lf 127004935774343) (lf 4228309023) (lf 6913024039)) (node (node (lf 12013756563) (lf 3211625) (lf 12013756563) (lf 12013756563)) (lf 7449485359) (lf 127008023044231) (lf 1974385)) (node (node (lf 1261025489527685128) (lf 105563585773596) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 33538661834789) (lf 132505178595473) (lf 16846119099)) (node (node (lf 53328528744465) (lf 131954281152576) (lf 53328528744465) (lf 53328528744465)) (lf 8254890043) (lf 68725718605909) (lf 3211529)))) (node (node (node (node (lf 872488965) (lf 3473689) (lf 872488965) (lf 872488965)) (node (lf 811043) (lf 138552693194836) (lf 811043) (lf 811043)) (lf 68723839311925) (lf 139103322218653)) (node (node (lf 95118293082253) (lf 3227973) (lf 95118293082253) (lf 95118293082253)) (lf 101716168335497) (lf 106115691389105) (lf 909419)) (node (node (lf 99516339658901) (lf 3219847) (lf 99516339658901) (lf 99516339658901)) (lf 35737416605737) (lf 1925339) (lf 1666398938913718322)) (node (node (lf 85837127663781805736230924) (lf 14362632278) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 34638307680279) (lf 14698569875) (lf 9445872513900345000124))) (node (node (node (lf 13221798021) (lf 3227941) (lf 13221798021) (lf 13221798021)) (node (lf 99517413531813) (lf 15301697636) (lf 99517413531813) (lf 99517413531813)) (lf 139100906021021) (lf 5839118367)) (node (node (lf 96217938911367) (lf 3375445) (lf 96217938911367) (lf 96217938911367)) (lf 1433763) (lf 565315) (lf 139104396091621)) (node (node (lf 47830433718279) (lf 10939924496) (lf 47830433718279) (lf 47830433718279)) (lf 106114751766697) (lf 13758931085) (lf 9224480056518695862450)) (node (node (lf 1302559) (lf 11275165736) (lf 1302559) (lf 1302559)) (lf 9076653869361651925158) (lf 1540278906820018198) (lf 141303956119745))) (node (node (node (lf 11208417415) (lf 3359023) (lf 11208417415) (lf 11208417415)) (lf 30239321546759) (lf 35738356244511) (lf 6778560549)) (node (node (lf 7674638256168252833928) (lf 3440993) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686285) (lf 15369543813) (lf 7584210991)) (node (node (lf 100615985488007) (lf 13087473688) (lf 100615985488007) (lf 100615985488007)) (lf 3959857203) (lf 1712209) (lf 16577650871)) (node (node (lf 18144022437905) (lf 123157516910646) (lf 18144022437905) (lf 18144022437905)) (lf 101716973658265) (lf 16711950489) (lf 3326211))) (node (node (node (lf 92918464454789) (lf 3506487) (lf 92918464454789) (lf 92918464454789)) (lf 127005875298439) (lf 106115691372703) (lf 61029808136231)) (node (node (lf 15944596496403) (lf 3309933) (lf 15944596496403) (lf 15944596496403)) (lf 4228243471) (lf 1712327) (lf 13577312605488510795824)) (node (node (lf 1269787) (lf 125354795368476) (lf 1269787) (lf 1269787)) (lf 1387137825643986964) (lf 132506252353741) (lf 1711436586065690716)) (node (node (lf 88521357631633) (lf 14362001475) (lf 88521357631633) (lf 88521357631633)) (lf 12685107355) (lf 53332555767837) (lf 3293453))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xef61de87310789 0xf1640e891b11bd 0xe3e1c787290731 0x92e092824b089a) (w 0xe3a52bc3670781 0x6ca52cc125048a 0x169a52dc2e305ca 0x157252ec77f0e2a)) (q (w 0xc240ca81d500c2 0x23ba52fc2c1060a 0x14fc05548ef924a 0x1e9439187a094c3) (w 0x1e96088837c8f43 0x24bc4654a6386ba 0x299649788769197 0x29a61d28a679032))) (q (q (w 0x444535c35d02e6 0x29be492892294db 0x1bc0034a7191ba 0x1c943394a7380d6) (w 0x96c1d1466d8cda 0x215c11d82b708ea 0x1f4c3e787d51076 0x312339c0070f9a)) (q (w 0x1cec3434a758626 0x5040b94a778e62 0x29ee36d87ac94f3 0x148405680b901b1) (w 0x29fe465881894fb 0x514540c35d0749 0x2a0e2c785a8828b 0x6ca542c92f1259)))) (q (q (q (w 0xdf2543c1870236 0x1c7420e8a898212 0x275c35f89cc9517 0x1d3452a49d793a6) (w 0x1ec44f74a8d8e8e 0x1efc4fd4a8f8f66 0x1e6a4fdca8f147a 0x12041634a918e56)) (q (w 0x177451d4a9388f6 0x259254bc5e1152b 0x2a6654b89710bb6 0x27e2418c9251061) (w 0x2a6e51d8995041a 0x2a76437891b1065 0x109c1bcc379033e 0x2a86492888e953f))) (q (q (w 0x22c2551c5eb0309 0x14344018aa5923e 0x1600280010166 0x2a9e3f889130e3d) (w 0xf7e1ef83e31385 0x28821f1c91b10dd 0x192554c5dd0ba2 0x2994435406589e2)) (q (w 0x2ab649288c09557 0x2254471c8e511c5 0x2ac6550886c955f 0xdfa559c75f0781) (w 0x1e0a55ac7e310da 0x246c4614ab79252 0x67c2d688331573 0x1fac439837e9577))))) (q (q (q (q (w 0x23743254abd918e 0x1eb255fc8c10fc6 0x223c24d4ac18ed6 0x1f644024ac38fc6) (w 0x2016497888c8fb3 0x1262412c91f1049 0x2b1649687f1111a 0x29944464ac78f5a)) (q (w 0x2b2e24c83a31593 0xb1a566c7310725 0xbec1d14acf867e 0x119c24c42fb85fe) (w 0x2b4e1a684bc95a3 0xdfa56ac5450f45 0x1c5c3d64ad786ba 0x2b6e35f87a095b3))) (q (q (w 0x1e7240ac7dd1029 0x20d256ec7290e6e 0xd3438648358fd6 0x2b86123839095bf) (w 0x143442d88d9116d 0x1d044ea4ae3856e 0xdac1c94ae58e9a 0x2ba6278801a95cf)) (q (w 0x258a575c62f1425 0x11143cf4aed8c5e 0x16ba578c74d15df 0x66c41987e51186) (w 0x1f8442e4af38bfe 0x18bc4bd485d856e 0x2bde31789c895eb 0xf0257cc62f1459)))) (q (q (q (w 0x1d343cf4afb86de 0x1dd41634afd88a2 0x2c064478ad095ff 0xb1a40bc7e1102d) (w 0x24944364b0385b6 0x26b4507801a960b 0x2c1e393879e941f 0x2c2631186c50f41)) (q (w 0x231c585c8e510e5 0x2af655e85aa961b 0x1744587c5e11459 0x9d43ae868c9623) (w 0x2c5622883929627 0x24b258bc26d0779 0x2ac424d4805900a 0x2afe55f85ae9633))) (q (q (w 0x2c6e19f823f0559 0x2bb258ec8e5118d 0xf843b34b1f8b9e 0x2ba62648ae89643) (w 0xaa2591c34d0559 0x1e82592c2210446 0x185c2904b278d56 0x2cae38e85aa9653)) (q (w 0xaaa596c85b056d 0x187c57e4b2f84ee 0x2cce2ab86f49663 0x6362cf818d0be1) (w 0x2cd636383430e25 0x67a562cac514f5 0x1d7c1e14b378c0a 0x88c11289971673)))))) (q (q (q (q (q (w 0xab4173870c9677 0xd9c3a68b14967b 0x2cfe1a682aa962b 0x12525a0c4670751) (w 0xf8c4934b439592 0x10ac3c1837d168b 0x2d1e3b581090c0a 0xe0a5a4cb450f05)) (q (w 0x2c66118832b1632 0x223c5a5c4670929 0xd741be886d0fc6 0x2d3e3028782969b) (w 0x107451787b313d9 0xcac5654b518856 0x2b2e3d78a2b08ce 0x8c4355866b1445))) (q (q (w 0x248c1bd87890452 0x2d2c44787e310da 0x2b2c51785fd083e 0x249c3c14b5386ba) (w 0x2d5e3b5878296ab 0xe8a5acc76b0f01 0x1fc443b8b5b88ce 0xc2c18184b296bb)) (q (w 0x119c5a183a296bf 0x2d8655089229687 0x14f436a4b63892a 0x2b445ae888c96cb) (w 0x137626e866e96bb 0xdf25b3c7770e7d 0x79c4a94b698e3a 0x1434552890296d7)))) (q (q (q (w 0x246c46749038dca 0x24cc48d887a919f 0x2a9648c87d290f7 0x1b525b6c00710ae) (w 0x2dbe334866f05ce 0x212a5b8c44f058d 0x10f45b84b739236 0x1c55288b296e3)) (q (w 0x212c14b4aa58a1a 0x192c538878296eb 0x2dde48c88b294e3 0x17c25bcc3670729) (w 0x19a25bdc18b0c2e 0x1b2c3354b7d8d96 0x2e061ae83a296ff 0x2e0e21f8453058d))) (q (q (w 0x151a594c6231651 0xb1c00d86d1007a 0x62c0c480eb0a42 0x2ca45c181bd0372) (w 0x6c3b9818c970b 0x2e14050809d0a42 0x121a5c3c1ff1652 0x100e0ea81cf0806)) (q (w 0x3ea243c7e10fbd 0x1c245b247df86d6 0x19ac156866f05c2 0xe8a3f0c3e1048e) (w 0xb1a5b2c5a70e3a 0xe541c9848305c6 0x6a5c4c36714ae 0xdb439f4b8b8236))))) (q (q (q (q (w 0x169c2678668971b 0x2e464658920971f 0x21fc469c8e511a5 0x2e562778aec9727) (w 0x6c573c11b15cd 0xdb41634b9794b2 0x2e6e3b5877e9733 0x1cfa5cec4671701)) (q (w 0x4542d44b9f8ee6 0x1b441634ba18bfe 0x1e7c3b987750a42 0x1b465948b830f42) (w 0x12e25d1c479096d 0x1ab44f24ba5881a 0x2d8c3c14ba793c2 0x2ac655884949753))) (q (q (w 0x7e420f8bab86fa 0x27344f8811106ba 0x1fc443b8b80975b 0x13bc4e44baf9242) (w 0x2eb25d9cbaf1763 0x1dfc35586ad0cd6 0x1c2a5d6c5fd1766 0x12625dac71105c2)) (q (w 0x2ed436b4bb78656 0xa741404bb98e16 0x2d843c04bbb8606 0x2efe20f849b177b) (w 0xd740fc841f1685 0xf944e489ed1783 0x88c4ee828107c2 0x17645094bc384b2)))) (q (q (q (w 0x2f1e5c983a6978b 0x1e025e4c5d913b5 0xc5c24d4bcb8d6a 0x2f3e3178bc4979b) (w 0x2f3a411c7ed1045 0x13fc3854bcf89de 0x12ec2238a9297a3 0x12da5e9c201097a)) (q (w 0xcfc1638a93086e 0x2f5e1008bd317ab 0x3725ecc12f02ed 0x13bc4ee40c7818e) (w 0x2e9a5edc5a90b1e 0x2b7c4e94ba795be 0x2ec256fc6ab0d5a 0x2f525d8c5a90b1e))) (q (q (w 0x7e45684bd58402 0x26145ea89c717bb 0x248c3f1888f0c6a 0x274a5eac31713a2) (w 0x1dfc35586ad17a2 0x2f563b585fd17aa 0x1aac356870d13a5 0x18bc2338bb297bf)) (q (w 0x18d44c28bd3138e 0x88c5ea8bdf0efe 0x9c42fe868304b2 0x1d1c4e88275138a) (w 0x13bc5e149858ed6 0x18c4c2862f13a3 0x2f724c2c27504e2 0x2b7c5ef89c7062e))))))) (q (q (q (q (q (q (w 0x1dac44889270efe 0x25d6085897495bf 0x1f9446189851762 0x1a0c3a389c515be) (w 0x192a4c2c2750bfa 0x1f8c38888dd0abe 0x1dfc5d6892313a6 0x7e4317846715bf)) (q (w 0x27144e38bdf0ed6 0xf841f2829b053a 0x9643aa89850ece 0x9d42fe86810d06) (w 0x119c3558ade930b 0x271c33581f90c5e 0x1d9c1f2829b053a 0x27144e6876b0e86))) (q (q (w 0x1a0434182590eaa 0x26164c282750bfa 0x249a4e2c7471641 0x1dfc2d789c79572) (w 0x19ac33786ab099e 0xe9c0a089d095bf 0x96449087f110ee 0x1c344fb49d180c6)) (q (w 0x27443bf86ab0d5a 0x1dac5e08adf13e2 0x17f4340868304b2 0xd743aa87670222) (w 0x1e0c38a85a893a3 0x1fac49388c71643 0x2eb643788730fca 0x2614138827513a1)))) (q (q (q (w 0xa7414d83e5138a 0x2f6a4e8c7550ece 0x2ec63c18929163a 0x27444ec876b083e) (w 0x9d42fe876707ca 0x1d544e289850222 0x107c5e08bb093a3 0x2ec63b581110bfa)) (q (w 0x215c15b84ef144d 0x4f400387d30faa 0x2f6c5d783a708ea 0x10a420b821b0052) (w 0x163c2c9837d06fe 0x16bc2d484bf0e3a 0x1f9443b886f1186 0x44449089270fe2))) (q (q (w 0x263410084b6975f 0x13bc5e189ed12f6 0x1fc443b83a308b6 0x18c330837f10d6) (w 0xd7431a827104ea 0x16a42c785af04b2 0x2f5a330c5fd0222 0x2644520897f07ca)) (q (w 0x1f4c003497f93e2 0x130c4f8c7d51323 0x8e415b871f10ae 0x4cc09e821b0cb6) (w 0xe8c1d3837f08ea 0x1fac43b891310e6 0x198445f88c70fe2 0x88c1ae863512fe))))) (q (q (q (q (w 0x10345d8811104e2 0x1e0c21584170852 0x9d45d7877f0d3a 0x196e3b585fd04b2) (w 0x1aac32d8ba713b1 0x1dac5d88baf0efe 0x9d42fe868304b2 0x27144c289d10e86)) (q (w 0x1d0c56f465b8eaa 0x1f9446185a88cc3 0x1e0c1be89270e3a 0x1d0c3344913975a) (w 0x1d0c3568a2292ff 0xf4c5e887671456 0x1aac31789dd13da 0x230c3f289270efe))) (q (q (w 0x17f438e835d0b52 0x18bc51149858ed6 0x1ab4114866d13a3 0x21cc3bf837f0d56) (w 0x231c3f287eb124e 0x1dac2fe85a91186 0x1ab44bf8a229483 0x19845114ba78d56)) (q (w 0xdfc330c2290462 0x1dfc49387e510de 0x17f4520858f174e 0x2f445158a418ed6) (w 0x1dfc2d786ab099e 0x1f943f58927118e 0x19841bf886f10e6 0x1a0c3aa84ef130a)))) (q (q (q (w 0x244c20f862f0d02 0x12d2330c5fd0ed6 0x16a23f5c30b0606 0x23041bf886f8e3a) (w 0xc0c25c48c790da 0x44433049858616 0x1c2a330cbcf172a 0x13bc4db4bb18abe)) (q (w 0x2f3c32d862f0cc2 0x14e436b4661972a 0x7425d9c70d0e22 0x19743bf4bc18312) (w 0x2bda5e8c5a71787 0x2f5e3a38bd589de 0x18bc5eecba71455 0x2ecc34084ef09fa))) (q (q (w 0xa0415c82c30606 0x2f5c3b38bd5079e 0x2f3c32d87550cc2 0x1dec0318223172a) (w 0x2edc4db4bdf8d06 0x2ede0fc862f08ce 0x28aa5f0c62f13d9 0x2f8431789dd176e)) (q (w 0x248c3f1888f09de 0xc0c5d98bdf0efe 0xf7414082b90586 0x88c3b58bd5079e) (w 0x17f43bd868300c6 0x196c3308bd70ece 0x2ece3aa8b95179e 0x5da5efc717074d)))))) (q (q (q (q (q (w 0x18d44c64be380e2 0x75c5f3c62f17cb 0x1cfc07a80f917d3 0x1b5400d85130ef2) (w 0x19bc388838504a2 0x132427e84ff0cd2 0x230c5b243858ef6 0xc0c277838496cb)) (q (w 0xb04161830d0616 0x2f541e782810572 0x19845eb87671766 0x88c3aa8bcf0cb6) (w 0x2e54340868300c6 0x1f9443b8b648587 0xe1649089270fe2 0x244a32dc59b16cd))) (q (q (w 0x1c3a330c111083e 0x192c3bf855f0d56 0x1f9446e892716cb 0x17f446088c30fc6) (w 0x236c4908b649187 0x14bc3bf4b658bfa 0x2d9418b84989767 0x2e641e04b65911a)) (q (w 0x16ba5e7c22304f6 0xd9c1c84bd581fa 0xdb4202873e97af 0x9ec11182c7179e) (w 0x21463f6885097d7 0x6a440c7ed1101 0x2fb61c98a5906d6 0x6e25f7c271058d)))) (q (q (q (w 0x44456b4bf18312 0x2fce0c482c695af 0xada3f6c7ed10e9 0x1aac3bf487596da) (w 0x133c491897f16db 0x9345eb4bf58fc6 0x2de61e78b7897ef 0x19ba5fcc111118d)) (q (w 0x2fe42d78229099e 0xdf25fdc1111182 0x2ffe38b8bfd975a 0x1986330841f0222) (w 0x16a2600c857056d 0x1dfa601c77f138e 0x22fc49085a90e2a 0x1c5c38e8c02980b))) (q (q (w 0x3026459850c980f 0xb1a605c443172d 0x10ec1634c0d886a 0xf845f68c0f889a) (w 0x30465b0878897db 0x2432609c7150f05 0x1dd45c6490d921e 0xc0c14e82c70502)) (q (w 0x30561118711176a 0x206a60bc737072d 0x5e460cc86d124a 0x307601d83929837) (w 0xdfa60fc2e30725 0x11dc5364c218222 0xf943b34c238272 0x1cfa612c7410f66))))) (q (q (q (q (w 0x25d2613c3910f1e 0x3dc1b949758222 0xdce04f82ee81ef 0x2f5a614c1e31845) (w 0x224424c4c2b879e 0x30be1e78a56985b 0xea2618c6cd0cd5 0x299c0bc4c338272)) (q (w 0x25da61ac1111702 0x5da61bc1f903da 0x206a61cc3a914ce 0x30f62d58c3b955a) (w 0x1f363e787cd000d 0x7425cbc3e1172d 0x23042d44c3f830e 0x310e40d8c418fc6))) (q (q (w 0x30ac1c9803b1715 0x2e2e1b383cf181e 0x3116277862f145d 0x2132623c8cb10d5) (w 0xa5c40f8c49921e 0x29fc2df4c4b82f2 0x29fe2c7814114f2 0x30825e3cbc70b7d)) (q (w 0x1dfc603892b0fda 0x1ef4515876b0d5a 0x444330823113da 0x18bc4e489b71446) (w 0x1d0c3a385fd04ea 0x2ebe5d7877e989b 0x1ef4515876b0d5a 0x2724511866113da)))) (q (q (q (w 0x1d0c3a385fd04b2 0x30ba626c62f189a 0x5ca627c12f08b6 0x2902628c5a91876) (w 0x26dc27e8bdd180e 0x28ac088868104ea 0x17f433089ed0f7a 0x2e5427782c30c5e)) (q (w 0x13f45ee8bae9483 0x27b43de876b1482 0x17f434082590cc2 0x2e5427782c30c5e) (w 0x8242b389469483 0x2a4c46e84b30c96 0xe444c687e30532 0x10d41b486351246))) (q (q (w 0xb1c3b5877f03da 0x2c6c5158bdd12f6 0x17f411187bd1816 0x2d925d7c3e11452) (w 0x1f242338b5b14ca 0x27b40fc89ed0c86 0x1f8c18b8b0096cb 0x1aac5ee88c10e1e)) (q (w 0x2d9438e8c070b52 0x2ebc4f681f90ed6 0x9c427e84ff0a02 0x1a0c03182590992) (w 0x272462685fd0d02 0x3114161862f1482 0x1262580cb9509de 0x223c1958173073e)))))))) (q (q (q (q (q (q (q (w 0x230c3f18a2b1036 0x1c5c38e85a91182 0x29ca1cfc1f90bfa 0x230e0b981790266) (w 0x27b41cf876b16c9 0x5e40388946873f 0x4bc0ea81d90412 0x26343f183a71036)) (q (w 0x1fc431a892310ee 0x2e9c6028c070efe 0x1ef4515876b09fa 0xc341858303073e) (w 0x27745808281136e 0x1a0c03182590446 0xb0c31785fd0d02 0xe7e5ca84ef188a))) (q (q (w 0x11fc25284a3018d 0x27b42128494818f 0x30bc4a3845b018e 0x5cc0bc812f00e2) (w 0x27b2063c81b111e 0x1e0c5ee84250f7a 0x248c2d487150efe 0x13f406387e31182)) (q (w 0x13fc28081ed09d6 0x9ec5c589b712f6 0x1d54264839f04ea 0x17f434080630446) (w 0x29044e48a29189a 0x13bc62282c30c5e 0x9ec5c540c7972a 0x2fb4140439f8446)))) (q (q (q (w 0xca45ae44a58446 0x8045f24b0183ee 0x251c58089ed16be 0xdac00d803701b2) (w 0x88c1c9838f06b6 0x2c06181830d04b2 0x1f8c5b2c92316ad 0x2e9e5a5888f1717)) (q (w 0x103422189ed03f2 0x132427f85011602 0x133c2d34b0180c6 0x1c3c2868bdd0b22) (w 0x289c4ff86ab0a52 0x2f7c3bf4baf8abe 0x1443258551175e 0x1f943f7887711be))) (q (q (w 0x5dc40c881d0fe2 0x22dc5398007027a 0x216c3ea87dd0fa6 0x108c20982b710ae) (w 0x17f4460892316ca 0x7e4513899d13fe 0x1f7609e81768aa3 0x1f543e98a73000e)) (q (w 0x108c20982b710ae 0x1f8c40d888f1696 0xf744f681f90aa2 0xc0c13889b71602) (w 0xe7c4ee84a505e2 0x40c087810b12f6 0x29044e480c701fa 0x27fc4ce8a271452))))) (q (q (q (q (w 0x138c2648c4d0c5e 0x1a04341806304b2 0x17f416184ef172a 0x13bc5f040c7988a) (w 0x288a161c0c70f66 0x4445fd88c70462 0x251c5c3897a894b 0x1c45a8855f131a)) (q (w 0x126c24c864b0386 0x223c46e817302f2 0x13ac25287e31036 0x9d413d89b70656) (w 0x1a0403182230992 0x28a408881f90e82 0x1ca0e1c7af1456 0x214c01087cf0fea))) (q (q (w 0xc743f182b7118e 0x4f4207841b065e 0x29b45a18b5d10f2 0xd745a98b5b186a) (w 0x28ac0e189dd08ce 0x964317899d144e 0x7e43d787410d02 0x844c841c38222)) (q (w 0x21ac42b8ad70faa 0x106c18e87f1056e 0x21dc099813d081e 0x30d45368b4316ba) (w 0x1546233835d16b6 0x6e42be818b0a41 0x1fbe5c181ff170a 0x224442bc91b1039)))) (q (q (q (w 0x1264463c17310b7 0x263423681311323 0x38400d809d0fde 0x18cc28647ef9452) (w 0x29cc3e987d51166 0x132403889470fde 0x27fc4ce8a270222 0x102a3f7c32b03f2)) (q (w 0xb1c0c58a4186da 0x2dfc618878b0a42 0x8a4511898d0cd6 0xa5c34a845b08da) (w 0x1fa4448884d0932 0x5e440e881f0fca 0x2e0c19584eb0fde 0x277413a827b136e))) (q (q (w 0x28a4515897b0aa2 0x18bc4ff899d144e 0x17cc2ff85fb0bea 0x88c26481110386) (w 0x1d04340806304b2 0x12620e1c1f90f5e 0x20644468173189e 0x2c06620888e8fdf)) (q (w 0x26dc22d832b0932 0x2bdc0fc8275185e 0x28ac3aa82c30386 0x31c3d784ef0c5e) (w 0x2d465ca810b0bfe 0x237424c86fb0c95 0x1eb446087e3111e 0x119c5ad87170b52)))))) (q (q (q (q (q (w 0x7e412c8b5113ba 0x13bc3178a2b0586 0x42c2ff80c70f5e 0x24b64968877172a) (w 0x13f427585470a41 0x1e2c3c682e509fe 0x2fac39f8c270ee6 0x2d6c4ee8367079e)) (q (w 0x1324496858d0e3a 0x70c57b868104b2 0x1d545ca87410586 0x31c277862f1452) (w 0x8a414b478d90ee 0x309c1958a73125b 0x9d41b383cf136e 0x1c742c983a713ba))) (q (q (w 0x1d0412c87550b1a 0x1ebc515899d13fe 0x22cc3ea87d30b52 0x18cc31685630a1a) (w 0x230446f884d0c96 0x207c3f187e50fd2 0x4bc0b9881b103a 0x7e434088770f1a)) (q (w 0x27fc16181c315ee 0x13bc3178a2b144e 0x42c2ff80c70f5e 0x1fbc5ed478d972a) (w 0x1f4c039832b1186 0x22cc3e787d50fea 0x158c2b3850d115e 0x11401186330c5a)))) (q (q (q (w 0x5cc0bc85af0c96 0x1fc440c88bf11b6 0x7e42ff810b0f1a 0x2e5416181c315ee) (w 0x289c4ce89ff0eaa 0x1ebc277862f1456 0x1c4496478d818e 0x7fc0d08947072e)) (q (w 0x4bc4c681d503ae 0x21dc42583a91866 0x22441ad87f10fca 0x2b2c186830b111a) (w 0x26dc1408bb70656 0x11444ee8b9708ce 0x28ac3c6897b073e 0x70c57b862f1452))) (q (q (w 0x13243d782c303f2 0x1d0403182590446 0x70e5ca84ef018e 0x1f94038822916e9) (w 0x6844488947072e 0x7540eb8bb703fe 0x1144594879f0e6e 0x26dc1958a290992)) (q (w 0x2edc38e8b008343 0x25ec2ff810b16b6 0xa04186830b0342 0x18c12c8223138a) (w 0x15444e441a18e82 0x2674513898d0342 0x9640a0813913fe 0x1d5406381c309d6))))) (q (q (q (q (w 0x4bc5ca81f909de 0xb0e31789dc8343 0x68643b84ef0342 0x27921cfc2231775) (w 0xe7c3888a2b0282 0x2e5434180630342 0x1d040e184ff0ece 0x6862778755018e)) (q (w 0x12923c6c62f1455 0x25ec2ff841d1586 0x28a44db86d10656 0x2a8446047cf83f2) (w 0x2bdc31787ce8fa7 0x1a0411184c90f1a 0x17fc3f18bf88f9f 0x288c4bd888f0462))) (q (q (w 0x18bc24d89b71392 0x1cd42f6879f081a 0x1afc3688c150a42 0x1c2c18b86a50d8a) (w 0x9ec1e787cf0e22 0x88c26481a104ea 0x1d9c340868300c6 0x1d040e184eb09fe)) (q (w 0x7e42778755018e 0x249425241a1972a 0x25ec0b985ff1036 0x26dc36889c912ea) (w 0x88c13a827b079e 0x28a43a087550ece 0x17b45a089dc8bdb 0x1a0412c84c90c5e)))) (q (q (q (w 0x13ac43b81a103f2 0x2e5427780c70386 0x17b63178a288343 0x18bc4e48a8b1741) (w 0xf3c2f686d115ea 0x88c26482c304f6 0x1d040e184eb0ece 0x2e542778755018e)) (q (w 0x6843f888bf10d6 0x2edc1f089c88da3 0x26745138a2b0aa2 0x1c440fc862f13fe) (w 0x2234368839b073e 0x18c12c81a10fe2 0x13fc3b38b950d06 0x1d5406387410386))) (q (q (w 0xf4c4ee41a189de 0x1d9c317855193da 0x2612368c7550e82 0x251a3e7c44b0402) (w 0x4bc03881d50412 0x263440d817302f2 0x7b42528c230fc6 0x308a252c1110bfe)) (q (w 0x1f3c4c2898d03b2 0x2724252897b0896 0xc34185862f136e 0x88c61283dd0502) (w 0x2f841cd87410ece 0x31c0e181a10da2 0x1a04031875509de 0x13bc5e240c7972a))))))) (q (q (q (q (q (q (w 0xdfa063c62f018e 0xe9a0d0c1791832 0x1c742df41c386ba 0x1a060868178894b) (w 0x1b463f88877074d 0x1e0a3e7c09f01b5 0x21b4491837d0e2e 0x223c24a47d58fc6)) (q (w 0x2084585837c8fc7 0x1fa61a480da8fcb 0x26da3f7c12f03a9 0x61c07d47f18c5e) (w 0x1e163b587849097 0x1264426caaf0c95 0x31e2f080c690db 0x2ff243bc7af0e21))) (q (q (w 0xdea459c42b022a 0x1ab43bf48c19562 0x1024203873e9187 0x1ad421487808813) (w 0x115e1ff845691bf 0x126a062c30d0189 0x2e4c2df49238652 0x2a2e2208c0c94e7)) (q (w 0x1dfa550c6f70f91 0x1f4c24c4aaf870a 0x2aae555837c9563 0x2b0e24c8ac90751) (w 0x2b2e3a383cf0ecd 0x19bc57bc53d0cd5 0x2c2e463849a9603 0x75a459c60b1165)))) (q (q (q (w 0x2ca624181590322 0x2d061eb81530781 0x2d46215860b1225 0x59a5a9c9c70f05) (w 0x2a2a5b2c0170026 0x2dd625d84b70672 0x2dfe085860b1505 0x1e7439b82db0721)) (q (w 0x246c5aa4b8585c2 0x2d4e5a985a896ab 0x2e4e3b58b878c16 0x16a25cac0bb01b9) (w 0xaf42444b978c16 0x195c3454baf8572 0x240b34bb78eaa 0xff422c4bbb8016))) (q (q (w 0xd9c60e8c2a97b7 0x2f7e0ae8a0e97bb 0xb1a5f2c6411535 0x22725f5c437088e) (w 0x9541c8489d923e 0xf0a5f6c2bd06d2 0x283a5fcc06100c6 0xe4c5eb80e90076)) (q (w 0x155c3794bfb86ce 0x1b843718ae297fb 0x301e32b86868dc3 0x12ec25e847d17d5) (w 0xb1c5f58ba29817 0x2e8e60583470676 0x16b43c3c9c70f0d 0x23c22d6c4d10d6e))))) (q (q (q (q (w 0xd1c54948f19236 0x1e0248dc4b7097a 0x243c4794c0d8d5a 0x2a4c18184ba91e7) (w 0x2a4a60ac4411516 0x307625b84bd068a 0x2a4c19c80bb0629 0x30742208a8b182a)) (q (w 0x116c09783c0982b 0x11f41a382c6984b 0x309e25b84bd08f2 0x102a619c27b077d) (w 0xc41c74c358312 0x1afc3ce4c45805e 0x313e17280de989b 0x2c0a598c7b91661))) (q (q (w 0x1643454b03860a 0xe641b48b0280b3 0x2e521ccc4bd0726 0x271c3bf4c53895a) (w 0xe4262ac5a7138f 0xe5262bc7250e76 0x1c4262cc7250e76 0x121c0034c5b8b0a)) (q (w 0x195c3ad868a890f 0x317e170867098bb 0x3186206845b096d 0x372631c27f0785) (w 0x19044ca4c658b0e 0x31a605d81d498cf 0x1222635c0b501b9 0xb0422c448987fa)))) (q (q (q (w 0x1d44128839498db 0x31c618783be98df 0xd9c52b830b0785 0x1cac3ba82c718e7) (w 0x31de3ae8c3298eb 0x122263cc75d14ad 0xe52244ca5718e6 0x226444b4c1f983e)) (q (w 0x31ee18681d4912f 0x37a63ec485077a 0xdc0de4c7f8b16 0x320e16d83549903) (w 0xe4c6398b890911 0x2f42ae4c8586ce 0x20765aa881c990f 0x2d5602b805d01a9))) (q (q (w 0x2e4e085858f1725 0x32261068a930975 0x322e00880090255 0x19a2646c05f077d) (w 0xb1a647c6c109b2 0x2e5a648c4490872 0x1a4c5234c93822a 0x325e32b8684992b)) (q (w 0x135c2868b77113d 0x326635686b316ef 0x326e22083470979 0x1e7264ec7330ce1) (w 0xe4c1cc87370d4a 0x9521ccc445096e 0x29d264fc03705ca 0xe45304a758ab6)))))) (q (q (q (q (q (w 0x31602e80c48073 0x1de2530c221193d 0x1a9c37a47798d52 0x1bbe35386ee8deb) (w 0x1bc227cc4c909f1 0x132c2d046f18d4e 0x138626384e08b43 0xa12140c2230501)) (q (w 0x88c14142858446 0x1bce35386f28507 0x1b52369c6a50da5 0x1a9436b46d58d4a) (w 0x95611082548d4b 0x95a129c22104a5 0x1a9c59942578442 0x2cce3a38c2a8daf))) (q (q (w 0x2de2615c759185d 0x101c07b4b798e8e 0x101e3ac8aca81ef 0x2ff2565c2211605) (w 0x1a7435e46a78d4e 0x1aee34e86ba8d7b 0x135a10ec21d04d5 0x1304273426b897e)) (q (w 0x139e34f86e489af 0x8ea32ac6a10ca9 0x86c11e423b8436 0x1b9603d8b2e847b) (w 0x1372581c3d91635 0x1d2461844dd8e9e 0x2c6e1e78bdc8e9f 0x2e12597c7591681)))) (q (q (q (w 0xd0c59e4b41889e 0x2e163ae8bce967b 0x2fb25a8c11516a1 0x82460e4bcf858a) (w 0x16b630385ac97bb 0x1b825f6c69d1931 0x82460a46e18d3e 0x297e1838a5e97fb)) (q (w 0x1f825c4cc731711 0x5453e47e18e8e 0x86e10d867294fb 0x1a339c7db000d) (w 0x1f5c00347d18fa2 0xae3f3802a800f 0x39a028c7f300a1 0x204407347d7901e))) (q (q (w 0x1f6e42982b681cf 0xada3f3c855056d 0x217c18042b790b2 0x203e43183008fe7) (w 0xfea180c8610601 0x22bc28643fb9106 0x214e458850c9023 0x143242ac8b50a19)) (q (w 0x22e42864859916e 0x217e47486548a1b 0x1952430c8ed0ca9 0x245438f465591d6) (w 0x1c7e48b871e90c7 0x1fca3ebc92f0fad 0x24941fd47f3925e 0x218e492886287f7))))) (q (q (q (q (w 0xaa405c90f1015 0x243c407402b921e 0x20864728820901f 0x203241bc899106d) (w 0x2264073480d9132 0x220e48e88a481cf 0x20423edc91d0fb5 0x247c41e4811923a)) (q (w 0x1f4648f87d0907b 0x214a3f3c91f0fcd 0x246441f4853923e 0x226648c889e907f) (w 0x23e244fc9191151 0x246442f48a59232 0x228648288a090bf 0xada003c905000d))) (q (q (w 0x241442a42b7920a 0x1fe646c87f890ab 0x20aa3ffc8d90ffd 0x2364451482b91b2) (w 0x22a646c88aa9147 0x2162339c8d90ce5 0x222c403485991b2 0x20b6445882c900f)) (q (w 0x20023fdc88b0ff5 0x145c00d48019116 0x132e265801a8a2f 0x6a263c4c70035) (w 0x133400d44c98992 0x1446288801a899b 0x6a28ec51d0035 0x27f400d488b940e)))) (q (q (q (w 0x22be4f4801a9157 0x6a458ca110035 0x280400d48b59416 0x22e6504801a916f) (w 0x6a46cc95f0035 0x250c00d48e5940a 0x6600c85208037 0x1482007c00f0a41)) (q (w 0x89407b4015802a 0x133611384cc81ef 0x2182290c7471635 0x87c32a4861843e) (w 0x87e10f885e8cab 0x22aa42fc9a51115 0x2664457488b9336 0x22be4d788b09157))) (q (q (w 0x22da458c9a91169 0x269c45c48b5933e 0x22e64aa88d8916f 0x6a46cc9a311c9) (w 0x1d345a0401b927e 0x23a65c283bc91cb 0x297a475c4bf17d9 0x2453e48ed8022)) (q (w 0xd841af887491f3 0xe0c1be822f120b 0x307c0188254921f 0x645074915872a) (w 0x245e527800f002a 0x53e0aa814f141d 0x9d40aac75d0d15 0x247644083a49233))))))))) (q (q (q (q (q (q (q (q (w 0x1c4c3ba834308a9 0x1d2435f87a10f36 0x91c1b58394923f 0x18fc31c8858924b) (w 0x24fe1228394925f 0x12ea4a1c2750d0d 0xec1c8495f88fa 0x26965e783691333)) (q (w 0x12dc4728305058e 0x2a921ccc399097a 0x2afa4f4c5930b22 0x16ba4fec5ff0216) (w 0x28160bc8a019876 0x1b4a503c5ff0216 0x1e7c1c8854105ce 0x282639587310f3a))) (q (q (w 0x2c145568b2b06f9 0x1e7c1708afe9417 0x2ffc4894a118f42 0x97413188749227) (w 0x11143a6839884bb 0xec173825484c7 0x1e7c39b83910726 0x26941c943998f42)) (q (w 0xce4163487586d2 0x4cc4f849a5868a 0x29f622d84b294bf 0x2a962b085630a19) (w 0x126a57fc10702f1 0x166c5bd4b1b8656 0x208c4884b2b8ee6 0x16740ad80fa9683)))) (q (q (q (w 0x46c0c3836b16f7 0x2f3e03b8a0e970b 0x26b452789a5129d 0x52c003881297db) (w 0x216447f86bc97ff 0x305609e84868d7b 0x5e40bb810f0206 0x4cc0818172983b)) (q (w 0x1bc0358486985f 0xe9260ecc2f183a 0x30c60998c2f86ca 0x58c64cc47f0781) (w 0x26543af83670792 0x1a545214c9f93ce 0x328e2fa85a69943 0x4c6081813102e5))) (q (q (w 0x1b4a652c3c917ad 0x1c741d24ca78a82 0x10cc15b88869953 0x32ae16d82548867) (w 0x25064a081ff12ed 0x32b609980ff02e5 0xe8a657c09d01bd 0x97c1d34cb18e2e)) (q (w 0x27404080de9967 0x31ae03b8c6a996b 0x35265bc57101bd 0x32ee05a8cb9813e) (w 0x192a65ec3c90781 0x13540154cbf8ac6 0x8ce119806f021e 0x4de035813702ed))))) (q (q (q (q (w 0x262252fc13d14bd 0x4e41d2498982c6 0x5dc0838c149983 0x2062083c179195a) (w 0x17f43254c15950a 0x30363b58c0c9987 0x1f6c662c885085d 0x1e243bf86a307ee)) (q (w 0x331e351877e8f13 0x1064664c76f0f05 0x32d46358a0e9997 0x2e6e3568b9a999b) (w 0x333e0ad8161141d 0x1eb25efc16517bd 0x169a668c2f505ee 0xfaa669c4c3097e))) (q (q (w 0x33561c7839706ce 0xbd41798cb119a1 0x15ac40888ba9963 0xd9c1e483929177) (w 0xbd417983a899af 0x331e34e8cc699b3 0x5e266dc4131991 0x27a266ec06f021e)) (q (w 0x334c2d485af09a2 0x40c07f861099a7 0x302442a89f111ae 0x18463638a9281ff) (w 0x1d341cb87370f3d 0x3386277868499bf 0x1252671c5890a11 0xd9c65e4ce588c2)))) (q (q (q (w 0x339e01f84c6997b 0x1f72674c6c704a9 0x3942d447dd80d6 0xa241d340e58206) (w 0x33b6410817299d7 0x14fe284853f09c1 0x339a677c2010329 0x58c1e34ce78442)) (q (w 0x33ce3198cd299e3 0xe9a67ac7710f59 0x32d42704cf78272 0x2f42bb80da99f3) (w 0x1b9c27a855c99f7 0x132267ec0bd0aee 0x14a452e4cff8032 0x23fc35d4d018a4a))) (q (q (w 0x241c2734d0390b2 0x1dfc355871289cf 0x192c2948ae2920f 0x17f421186330efe) (w 0x30d2682c62d0ed6 0x18443894d078eea 0x104c67246118972 0xc6418f8b2c99cb)) (q (w 0x108c2358ae29a13 0x9ec3434d0b8932 0x5445a4d0d8dd2 0x343e5148019001e) (w 0x2e14688c1ff1999 0x7441a48bf29a27 0x293c4d681ff199a 0x336c5b08ce497e7)))))) (q (q (q (q (q (w 0x345e2068b569a2b 0x1432685cd0b0935 0x171c50e4d198d6e 0x2e2a68ec5fd1a37) (w 0x342c66a888f081a 0x14246848031005e 0x148c2bd84db10b2 0x1b9c13f8917141e)) (q (w 0x16742cd86850d16 0x58c2e287270e72 0x18cc3168635132a 0x29344d582871a2a) (w 0x13bc3ad89f9141a 0x16244a74b8b9a3a 0x347e18b83290e26 0x291c0b58b8b13cd))) (q (q (w 0x2aba5c5ca430d22 0x2b8c3558a1d09a2 0xc6418f8d1f0b8e 0x283452689ab051e) (w 0x18cc68a84670ed6 0x1aac5d84aaf8c5a 0x1eb43bf864b0db2 0x22545428a6f11c6)) (q (w 0x2ec63b5888d111e 0x119c5d88aaf0931 0x190c68e8b8b0f8e 0x1dec6508a51145a) (w 0x1252557c9f91486 0x10845964b8b912e 0x126424d846108d6 0x215c44884949763)))) (q (q (q (w 0x2b8c08384111a3f 0x120c16341078a1a 0x33341a4833d17e6 0x293c4d6858903fe) (w 0xb5c002809a97e7 0x126c06980d108d6 0x1644888090932 0x3fc1cb804d1259)) (q (w 0x5dc0bc8cdd01fa 0xca4002885716e6 0x2e145f9894f00e2 0x20444c087fd08a2) (w 0x26ac32285fb0bfe 0x18cc1b38a0d149a 0x171c50e81630c5a 0x2a3452a8635132a))) (q (q (w 0x58c5c28bf2800b 0x3fe295819a8137 0x192c5ff88bb01c6 0x208c41b88dd02e6) (w 0x42c66988c9155a 0x1c44a7809b1302 0x29344d5806f00d6 0x279c5288a2d141a)) (q (w 0xca406842d7932a 0x2604025809b129e 0x3374072810b17fe 0x2034556817702f2) (w 0x192c47388dd1046 0x279c5168a0d1356 0x281c4c0404b932a 0x253c45d809b09a2))))) (q (q (q (q (w 0x26e5288a0d149a 0x136c05386230a8d 0x9fc48b8a0f0d8a 0x1ce4342868b0dce) (w 0x1a4452384ef0b8a 0x1d7c4c08b851656 0x5e23feca5502c6 0x42c5d8892d90b6)) (q (w 0xca42b288590ffa 0xb5c025855f0136 0x26542e38a1d000a 0x26ac319862d0c6a) (w 0x29445168a0d149a 0x185c48b400593ce 0x1dd43d1404b8c46 0xb5e0b189948137))) (q (q (w 0x328455780051485 0x1624689400593f2 0x126418b8329129e 0x260460e88571122) (w 0x26ac2fd85ff0a1a 0x34223feca0d149a 0x125461884110ce6 0x334c46488971102)) (q (w 0x2dce085806f00d6 0x2dcc50384d1020d 0x253c2c48d131302 0xc5c1948319063e) (w 0x1ff45068a4d1356 0x2cac67e8916820f 0x253c3488981148e 0x334c29185650216)))) (q (q (q (w 0x307466e864b0a1a 0x2ab442b88e30fba 0x12644478891112a 0x171c50e87fd020e) (w 0x18cc3168635132a 0x119c5068a4d1356 0x2954521800513f2 0x28b46508a51155e)) (q (w 0x41e31a8c9e800b 0x32b43bf84871a31 0x239c46e882314de 0x1e743b989168ffb) (w 0x12e454986c70146 0x26b452a8a8d0f6e 0x28e1048351149e 0x249c32888f10cc5))) (q (q (w 0x1dfc3ad84ef0d16 0x22ec2948a470a4a 0x1ff432586910526 0x2a2c051876b1a3a) (w 0x2d405d80bd0502 0x344c06f80dd1302 0x253c1a885890412 0x19c037806b00e2)) (q (w 0x29344d589ad050e 0x29445218a0d149e 0x307450e40a38736 0x1dfc35b85c70a1a) (w 0x239c46e882314de 0x1ff65068a4d1356 0x1354478c10f1409 0x4f42e389f1143a))))))) (q (q (q (q (q (q (w 0x2abe50689ab0266 0x30c274856f0ab9 0x1dcc16389170dd6 0x1e7c36286c70eea) (w 0x2ec652789ad0f42 0x2fce1a882090971 0x2a3422287b71761 0x2ec62f98d1d14aa)) (q (w 0x10bc38e84710749 0x1ae432e8a070b4e 0x29bc53287830efe 0x307440d8819155a) (w 0x20442868aaf110a 0x283452689ab1812 0x22162e38a1d0ed6 0x253c4c083511a25))) (q (q (w 0x22142688565140e 0x1ff450e864b0abe 0x122c1ba876b0b8e 0x23c4f447fd9762) (w 0x2cc32880cf10c6 0x96412f839d0d16 0x2cb4190822d052e 0x33e23887a908ea)) (q (w 0xd8c596808f0465 0xe9412d825f13e2 0x202c06783a91862 0x824308408f9892) (w 0x33e3db83510b12 0x206440f8a65011d 0x2abc4018c1d1036 0x3024429850d10b2)))) (q (q (q (w 0x1d6c5068a4d1356 0x1741cf408f89de 0x1b9c388868d0aba 0x2cac13189170ade) (w 0x134450389810402 0x33c4a7808f0a46 0x11143db85c7143a 0x13bc5d887fd14aa)) (q (w 0x28c3488a470eb6 0x18cc3168635132a 0x26b414381070736 0x29445168a43149e) (w 0x2952002c0051942 0xc3c163408f9a3a 0x1ccc3ba868b0d0a 0x28e3d0879f0d8e))) (q (q (w 0x245a083c6e7122d 0x291a116c56f0af6 0x162466642338d22 0x26544a78b8506a2) (w 0x78c0fb898113f2 0x140ec81ed03f2 0x166508a2d14a2 0x1e72190cb6316ad)) (q (w 0x1adc3bf46118eea 0x2ab45378bd08ffb 0x12645ae888f0e3a 0x1dac23382950522) (w 0x299c61842918bfa 0x14344f88c1d110b 0x2ac46694a679812 0x1ac037810b16e6))))) (q (q (q (q (w 0x2f5c2908254955f 0x1a32558c3cf0e8e 0x1d5e3ab85c30dd2 0x1e725b1c92d0931) (w 0x2dce1638b710d8e 0x4dc0988cdd13e1 0x12245d78ab08263 0x5467341379856)) (q (w 0x18142128ba88913 0x2ec65de84949753 0x2f46319862d10b1 0x32b6319862d1811) (w 0x297c4f8888502ed 0x4f426a84d1195a 0x134453348859872 0x1adc5334ccd89aa))) (q (q (w 0x28141c2877f021e 0x4f466685fd0ed6 0x1a321c2c62d1872 0x16aa533c6e709d6) (w 0x16446514d13955a 0x1ebc2288b089947 0x2dd41888a8a9a33 0x2dd61048bdd17fa)) (q (w 0x17ec5fec5650c95 0xd1c19d82c69a3b 0x89411083909a43 0x349639b83949a47) (w 0x1a2a693c1ad0255 0x1d9a694c5c50e72 0x13c467f4d2b87ba 0x29941d24cff89d2)))) (q (q (q (w 0x304424d4d2d911a 0x126a608c4230d6a 0xc3c1404d2f96c2 0x30b2698c68b0d0a) (w 0x5dc1478c2d90ae 0x34ce23382911872 0xe4a69ac2611585 0x42c62049999332)) (q (w 0x34e62e780049a6f 0x36a562c76b1589 0x30ca69dc33d0176 0x303c1c94c33890a) (w 0x208c5ec4d3d824e 0x2d5c22d892b1856 0x7e421286051752 0x42c4bd4bd98ed6))) (q (q (w 0x4bc2068c0f1616 0x267c5148b890726 0x1ff46854d3f86ce 0x232455c8897124e) (w 0x3f4319862d19a6 0x34544c68c331a7e 0x289450985fd0c6a 0x1ac14a86910bb2)) (q (w 0x27fc4ce874700de 0xd9c3ac81f9144e 0x27b44ee876b079e 0x34e451780051446) (w 0x103440e81768ffb 0xd9c5c48393025e 0x10c5568cf2903b 0x5e445a84d51036)))))) (q (q (q (q (q (w 0x3f4092811b140a 0x17f431a898d103a 0x289c4ce899f1452 0x2f143b589dd03f2) (w 0x28bc3fe8bd912f6 0x1d644f68a230e8e 0x1469c89dd079e 0x207634a8a2a8ffb)) (q (w 0x277451184070f5e 0x1ff669c87fd000a 0x125ecc6911449 0x23c43394cf38bb2) (w 0x7e41478d09110a 0x96c1c2428f88ce 0x238c3198b571a0a 0x1264447889514de))) (q (q (w 0x3454099813d051e 0x7e42fe8d330522 0x33cc509428f88ce 0x289c4ff899d051e) (w 0x288c51789ed0ffa 0xc5c616428f9a72 0x1bac2868877183a 0x343c16385490ade)) (q (w 0x1e843ba87730d8e 0x119c68c845115fa 0x17fc2fd85f512f6 0x28a42f985d91426) (w 0x289c4ff899d133e 0x2f62148c7af03f2 0x1bac5b943858eaa 0x1e4430b83691a1e)))) (q (q (q (w 0x267c5148cdf072e 0x22d2478c4510d8a 0x954478811b18d6 0x1b1c2c481ff196a) (w 0x221412f8ccc91e3 0x25ec3198aaf140e 0x1624389887711e2 0xa1c18b8329128e)) (q (w 0x289c4ff899d0e8e 0x119c3168a230f5e 0x18d44c685d91426 0x1ff4002828f0522) (w 0x221669c89ed03f2 0x1c645ae828b0cc5 0x333429485a70e3a 0x192c4f88633195a))) (q (q (w 0x238c6188cdd0fba 0x299455688ef10ae 0x22344478891112a 0x119c31688850932) (w 0x1414885d91426 0x288c51389ff133a 0x1ff469c89ed03f2 0x34e4511881d051e)) (q (w 0x1d1c1c287668517 0xa2c1ee8d391446 0x1414587bd000a 0x26646748390800b) (w 0xa2e39587310f3a 0x2072147c5530de5 0x1669c8a23000a 0x245a148c10b172d))))) (q (q (q (q (w 0x228c47f4385817a 0x297238cc6bb04d6 0x29bc55686b709a2 0x20762a5864a8ffb) (w 0x221623182670745 0x19cc52f8269074d 0x36a134cb2d1802 0x126a477c0dd005a)) (q (w 0x1adc62a48f1864a 0x135408785ae9453 0x2abe20f878094bb 0x16825cbc4050ef1) (w 0x144c3144bd981ea 0xb405646298c56 0x24c2016c0db01ba 0x6c4056462b90c6))) (q (q (w 0x37416f80350a86 0x1afc3cd41b181ae 0x3244690895e85bf 0x318a60ecc270872) (w 0x15c02c4c278eba 0x318e360871280b3 0xa0a666c531033d 0x33a6031830f0d06)) (q (w 0x73260ec7b71839 0x20045524cf38176 0xa2e1458a089a0b 0x9aa685cc590cdd) (w 0x95244dc7cd1136 0x1e8a68ac395183e 0x9343354d338d9a 0x1d543b34d398d86)))) (q (q (q (w 0x1a1406386869a7f 0x350632b866a818f 0x1aac6a1c65712fd 0x2ec18180d49a8b) (w 0x31c61888c709a8f 0x30aa6a4c27f176d 0x32361b38759191a 0xa0a6a5c7af0ecd)) (q (w 0x26945e94d4d80be 0x195c0634437886e 0x2a446a54d4f8eaa 0x2f72548c7430d7e) (w 0x26942594437886e 0x5fc0ce4d518412 0x354e181828282ff 0x2fda6aac5850e25))) (q (q (w 0x4946374bf7889a 0x179c2f485a89aaf 0x35660a085be8bd3 0xdf2569c3d915a5) (w 0x119c1d24d5b86ba 0xdf467688729abb 0x357e3b5886299db 0x7b45034d6190f2)) (q (w 0x28065008172940f 0x358e08581ed0bfe 0x5ca6b2c1ed0c95 0x4240b94d679046) (w 0x357e1ae8d5e9ad3 0x12626b5c1f902e5 0x42c53f4d6d88ca 0x42c2ff85ae9adf)))))))) (q (q (q (q (q (q (q (w 0x35ce3178a029ae3 0xdf2577c7b315dd 0xc4c0ea4d75961a 0x35e62e889fe9aef) (w 0x193a5a5c1f31695 0xc826bdc7b50b16 0x35fe2128d7d8c16 0xe3a6c0c4eb0d09)) (q (w 0x18bc6bc4d83848e 0x1d6c6704d799406 0x35e26c2c65719c3 0x4541be4d798bba) (w 0x24963a889249b0f 0x1e826c4c2e704a5 0x199c2dc4d8b8896 0x36361ee89988ccf))) (q (q (w 0xdf26c7c72b0ecd 0xe4a6c8caa710d6 0xd746604d9387ba 0x365643188789983) (w 0x35c20a2c8810289 0x12526cbc88f155a 0xd744314d999a5a 0x330623b8cc09b37)) (q (w 0x28326cec2150c9d 0x5842e24d9f8bb6 0x368e35f866a9b43 0x19aa6d2c5db1405) (w 0x1d1c6c94da78716 0x36a61a787109b27 0xb7a583c735160d 0x3040ea42df8e92)))) (q (q (q (w 0x184635f86108183 0x19ba6d5c2ed0da9 0x1d246264dad8cae 0x36be6ba85aa989b) (w 0x1a326d8cb0506f9 0x2f2a6d9c75b09de 0xd746ae4bcb8846 0x2d426dbc1411b6b)) (q (w 0x243437f4b518ed6 0x1cc43b183929b73 0x27fc6cf8d728ec7 0x28406f4d738b9e) (w 0x1d1c69545838b06 0x367e2288ada9a57 0x36ee375856f0e21 0x36f638985530e19))) (q (q (w 0x28326dfc6570cd1 0x1bac3864d739ae6 0x370e0f984949b83 0x352a6e2c2770551) (w 0x36243344dc78e86 0x372639387390cde 0x19ba6e5c2750551 0x2b6a6e6c6570492)) (q (w 0x1d7c1e34dcf8f6a 0x352e3a08d4a9ba3 0xdf26e9c2750785 0x1d441ca4dd586b6) (w 0xb941294dd786ce 0x376e0c8840a9bb3 0x375a6eec3cb0725 0xaa26efc3cb048e))))) (q (q (q (q (w 0x107c24a4de18106 0x37960888a789bc7 0x5400780191115 0x4844454a199432) (w 0x2840da4de78232 0xc243794de98c3a 0x91c1b483909bd7 0x2b3e1998ace9bdb)) (q (w 0x13826f7c75d077d 0x14322dbc03d0b6e 0x2e322f3c5330bce 0x11d45714b8d8eba) (w 0xfc1294df188e2 0x19ac4bf82e31be7 0x1afc56d879b0e66 0x195c48c4df58f5e))) (q (q (w 0x321e2b88c869bef 0x37e60fd81e71279 0x1e825b5c1f916d5 0x26a6fdc44b0f6e) (w 0x22e204dc2c71706 0x25b400780150032 0x15b42bc801492db 0x37fe0ed8d689bfb)) (q (w 0x2d3a482c90506f9 0x5f25a7c76b0856 0x173c4ce4e01810e 0x1ecc695499d8c5e) (w 0x176c4ce89a09c07 0x268668f8172933b 0x2d8e038832916c5 0x6ae06e81ab01b1)))) (q (q (q (w 0xaa268fc72701f5 0x301a702c245005e 0x13bc62e4c0784f6 0x381e038817898bb) (w 0x382630d86d30f39 0x1a9a705c24d0e9d 0x21ec3d64e0d8612 0x1712708c4671c1f)) (q (w 0x3f456f4e138e6a 0x385e4668d589c2b 0x171270cc5fd1505 0x10d46f64e1b825e) (w 0x5e270ec3d90ea2 0x26744d54e1f83d2 0x126c14a8178933b 0x26ae1b683be852b))) (q (q (w 0x1b4a710c7430ecd 0x32fa711c54505da 0xf543b34cbf8bf6 0x187c3cf4e258eb2) (w 0x38a619a8b949c4f 0x30d2603c75d180d 0x2c342d44e2b86da 0x38be2fe89129c5b)) (q (w 0x1bd25acc41f16b1 0x154e38687130aa6 0x1cfa718c44b1611 0x102407b818b0ef2) (w 0x84c2c38cb49c67 0x25766bc895c9c6b 0x87a32ac4c50ca9 0x1314430421f898a)))))) (q (q (q (q (q (w 0x15162a28daa898b 0x32322dbc53b0b6d 0x48c6f34861879e 0x35e63db8e30991b) (w 0x30ca063c755018d 0x1d445fb4c338eba 0x18463a4861097ef 0x2a426c6c7471b19)) (q (w 0x1d1c5774a918f5e 0x36ae1098de895df 0x37b22f3c69d0bcd 0x1c843b14de78ea2) (w 0x1ff630387fc8ec7 0x2822476c51911d9 0x1a7435e4a098e42 0x2ea60f98ba88d7b))) (q (q (w 0xa2a69ec7531a79 0x1d341cc428b8e42 0x37a63a18df48733 0x27f25b1c1f516c5) (w 0x1d345b949fd83da 0x30461938c1096e7 0x1a3209bc3cf026d 0x3402344c6890e5a)) (q (w 0x1d6409b468d8c0e 0x270c044894e826f 0x270c03d8a0e9a03 0x240088d269bdb) (w 0x17d42fd850c9a4f 0x367e30f8d9e9beb 0x1e8466f87350ccd 0x49c22886210f3e)))) (q (q (q (w 0x122600c84888ccf 0xa8428187110dd6 0xfc29e82550da6 0xb9c2dc8393058e) (w 0x1cdc3ba87730442 0x337c3d086a90e6a 0x1884093845115fa 0x26244ec45b98e96)) (q (w 0x1aa671181bc8c43 0x1314553474b8f42 0x276611c837e9313 0x1c4a44dc99d1135) (w 0xe0a718c6c70692 0x10342d48e37961a 0x38e63cd879d0be6 0x176c71dc62f13dd))) (q (q (w 0x38fe2e789ed1c7b 0x6f400582030329 0x65653082550376 0x39063b9861715f9) (w 0x18bc721c5cf13d9 0x165409a85be9c8b 0x39262c2864e9c8f 0x226c28685f70b4d)) (q (w 0xe9a725c99d090e 0x169a726c14306ca 0x29bc55686071766 0x394630f87a29c9f) (w 0x394e2bf861d0c9d 0x1e0a6eec3671bb9 0x7d44784e558846 0xd74696849291e3))))) (q (q (q (q (w 0x1340a44d2d88ce 0x73a0a4c3a50746 0x22b426b4e578416 0x18dc31e8ae2915b) (w 0xd7c3d24e59933a 0x16042ba800e8f4b 0x1b864ce86e09cb7 0x972487c99d121d)) (q (w 0x26743e6425d933a 0x1e4ce80068f9b 0x27a23e8c99d0fa1 0x267424349e9933a) (w 0x27c64ce89f0890f 0x2cb2339c99d0ce5 0x267442e4b2d933a 0x30064ce8c0090bb))) (q (q (w 0x1f9a3edc99d0fb5 0x267415b47e7933a 0x334e4ce8cd2856f 0x2ffa3c4c99d0f11) (w 0x26745714bff933a 0x34264ce8d0895c7 0x4c2219c99d0865 0x267452f4131933a)) (q (w 0x9a64ce826894bf 0x24126f8c99d1be1 0x1ebc7124905933a 0x19cc422821c933b) (w 0x397e3398b2c9cbb 0x398645d832515c5 0x2eaa731ca770785 0x195c4a14e658222)))) (q (q (q (w 0x288c11889b69287 0x39a637a870e9ccf 0x1fd25c5cb8b126d 0x26723fac0730f9a) (w 0x5446c499d8e82 0x28de51b8019001e 0x39ae362857b0e15 0x25b2736c4870a19)) (q (w 0x34224b6c6230c2e 0x39be24a849b08ba 0x1b8c23a8e0f1701 0x1afc3894e0f84ce) (w 0x189a739c5851ce3 0x39d63ce87a10ee6 0xa9273bc23106fd 0x6f273cc2ab0062))) (q (q (w 0x2fba73dc2ed05d6 0xf346394bef8446 0x39fe127866c9cfb 0x2e62740c3cb17ad) (w 0x1d641de83c104da 0xf346374b9987aa 0x10746c34e838242 0x374e3ae8dd29b0f)) (q (w 0x3a161ae81410749 0x1a22743c75d1285 0x227c26b4e8989c6 0x13dc6d04e8b9812) (w 0x3a3e1308b809d1b 0x1b82748c76b14f5 0x5d2749c7ad0c76 0x1ad45714e959046))))))) (q (q (q (q (q (q (w 0xefc6a683c09d2f 0x173c2f68a369a9b 0x147c28d85150bb6 0x146e24388ac8a2b) (w 0x147e1d3871d1ab1 0x17b63358df30cd1 0x1e8a456c05f0501 0xd9c1df4e998c4e)) (q (w 0x103c20d885c9d37 0x6e401a81b69d3b 0x3a864ec82689d3f 0x972751c729077d) (w 0x1982752c35f06c2 0x4bc1e34ea78bfa 0x7e424c4ea988b6 0x1db42fb877e9d57))) (q (q (w 0x3abe13083a29d5b 0x3ac639087310721 0x1ac635886af15c5 0x124a759c7dd0ce5) (w 0xe8a75ace91100a 0x40c0ba4eb786c6 0x18f42864eb9826a 0x3af652f81729d77)) (q (w 0x1dfa75fc0e517fd 0x97c4f84ec18c0e 0x4fc2434ec39802 0x105c3c04ec5826a) (w 0x295a763cae30ede 0x7e46f14ec98796 0x124023851e9bc7 0x161c327451f8282)))) (q (q (q (w 0x8743f388429d97 0x11ac2308b2c9d9b 0x145628a8a4e9d9f 0x362a527c58f1c9d) (w 0x2ff26c5c7b90c3e 0x1c40946018c02 0xdbc42540078292 0x361c38e8ba08293)) (q (w 0x2ff63f68aad1027 0x3b46035813f02e9 0x16fa769c6731d9d 0x3b56762848709ca) (w 0x389e3da84511c4d 0x183a76bc1f500e5 0x13e276cc85511ae 0x142406e8559016a))) (q (q (w 0x14343fd80728ab3 0x3b7635c87809db7 0x367a76fc4d10b4d 0x1dbc3c04d9f8f6a) (w 0x80410a898e9dc3 0x3b9623387ac9dc7 0x5d42a6802316ed 0x6240e64ee78b7e)) (q (w 0x14b42f48ee69dd3 0x3b9e2c785a90b56 0x221e21882b7110d 0xe0a775c6371d75) (w 0x3b5a776c41b046e 0x108c76e4ed78092 0x2a9c45486549dbb 0x104c7704eef89ae))))) (q (q (q (q (w 0x11143dc84bc9dc3 0xfde1fb8aa69de3 0x1a2a63ac51518e9 0x88c1634ef384fe) (w 0xf041e1847908fa 0x1a845534ef58a2a 0x85c7784ef78d46 0x106c1c14ef987b6)) (q (w 0x8ac10d4efb8456 0x9aa77ec23106ba 0x14b430788d71142 0x228632a8aa68c1f) (w 0x235e30385f71811 0x300277fc6bf0cd9 0x226a22fc45f08d2 0x11a62d485ab0a5a))) (q (q (w 0x3922780c2ff0165 0xdc6ec4f038406 0x89411183be9bb3 0x8ac21383829e0b) (w 0x9843d489889e0f 0x22824c4c3a7074a 0x19a23d3c7a70db6 0x1ea455348a18e66)) (q (w 0x3c240a18c2e9e13 0x1b341294c2f86ca 0x3c2e13084d69e13 0x23e2163c515058d) (w 0x145454948f98a2a 0x23a628a88e89527 0x2f4a5c4c5151711 0x14543f04bd38a2a)))) (q (q (q (w 0x2e0e28a8b828fc3 0x2dba607c515181d 0x14545454b6f8a2a 0x2fae28a8bea9517) (w 0x302a5dcc5151771 0x145448d4c0b8a2a 0x2b2e28a8aca9237 0x32225eec51517b9)) (q (w 0x14546484c898a2a 0x2dc628a8b709923 0x3a642c5151909 0x1454131400f8a2a) (w 0x284628a8a1084c7 0x524d2c5151349 0x145400c40158a2a 0x33e28a80ce8033))) (q (q (w 0x2dca051c5150145 0x145469e4b738a2a 0x2dd628a8b749a7b 0x3072690c5151a41) (w 0x14545d14c1d8a2a 0x33fe28a8cfe9747 0x10da6a8c5151aa1 0x145456744378a2a)) (q (w 0x37f628a8dfc959f 0x396a04dc5150135 0x14542444e5b8a2a 0x2e6628a8b988913) (w 0xfda28ac51517dd 0xb6435d43f786c6 0x25f42218cd697df 0x57c1de4f0d93be)))))) (q (q (q (q (q (w 0x3c462318b2c9e1f 0x98a662c7db1989 0x39ec36942639a46 0x6400a88b69e27) (w 0x80449d4f15801e 0x342a4a0c9410412 0x25ca685c2470ea2 0x25ce771897d041a)) (q (w 0x3b8e5498acf0965 0x284470e87751c11 0x2b4c19988e5159e 0x23963a684451de2) (w 0x12f425b8479159d 0x3244567895e9c13 0x2b324afce090872 0x2740204acd8e42))) (q (q (w 0x382602485be8083 0x3876207841b1659 0x3bc64b281111395 0x3c5e11282210729) (w 0x256278cc26f0551 0x25664ba8951022a 0x1e8c04f80a10da5 0x13ac2844f1b837a)) (q (w 0xaaa78fc5711e3b 0x91c6d64f21869e 0x2d941e14f238ea2 0xd0c1634b658446) (w 0x6241634f25866e 0x6f40db809f1e4f 0x8344c34f299706 0x1d441238e80930f)))) (q (q (q (w 0x121424182c69d03 0x1cdc1238f1a9e57 0x1d342288393071e 0x3cb63948c349e37) (w 0x1e74389830916e1 0x1d34362857b1cd6 0x3cbe73d87a29cd7 0x22e2798c5390a11)) (q (w 0x3cce4a8811b024a 0x11a279ac07b0a11 0x11e41634f378052 0x3cee1b38dd29e73) (w 0x3cf66e9873b1231 0x2b5210ec2f90439 0x3c6c11f80ab0e6e 0x1d341c781bd0726))) (q (q (w 0x9d46f74ad594b2 0x3b8e0c48ee29e37 0xd2c0554f3f836e 0x3cfc0d984b30a86) (w 0x277a79fcee31526 0x1ee44724987930e 0x3d061398f0e91cb 0x113c5b88f2b162d)) (q (w 0x3d1679282aa9e87 0x2a4a7a3c775058d 0x2b3c6444f49867e 0x3ce27a5c4490872) (w 0x348c4724f3988fa 0x57c46c4f4d8e9a 0x43c2434f4f82b2 0x1b7c3d64f518206))))) (q (q (q (q (w 0x3d562428b169ea7 0x1d746fb86a71285 0x14041b68f449287 0x3d1613a8f3d1ba6) (w 0x193a7abc2d506f5 0x2e8a7acc7b50ae6 0x2f041634f5b8f82 0x33442494f5d9e56)) (q (w 0x3cac5c18f2e9ebf 0x1c9439d83c7090a 0x12146bb4f2f8e66 0x3d8648c86870d4e) (w 0x3d8e1128dd3134d 0xb7c35f87491141 0x39e412b82a49ecb 0x3da6168823a9ecf))) (q (q (w 0x2faa7b5cd210971 0x10ac3c34f6d8666 0x283a3c3cc930c16 0x1a1a7b7c15f02b2) (w 0x42c4b84f718d4e 0x42c4b24f739302 0xc443534f7592fa 0x374c53b83bd1eef)) (q (w 0x321279ec2751e7a 0x3de61b38c1f1dea 0x2e1a7bdc52d1db1 0x2aea5c3c76b084a) (w 0x24e30484d10126 0x1a9a7bec7bb1c49 0x29dc48c83111e8a 0x1d641e1873b077a)))) (q (q (q (w 0x37b407483bc9e8b 0x381415282a9060a 0x9b41238ddf050e 0x29545218e8116e2) (w 0x90c3a74ddf935a 0x3c860448f209eff 0x5360a68151141d 0x245a0a8c6e90d0d)) (q (w 0x160448b4f818c2a 0x30ec53c4f838aea 0x234261dc58f0b56 0x347c1c948d1921a) (w 0x347e1b5811b030e 0x26527c2c6431531 0x1ed47244f878c62 0x3b627c4c20314aa))) (q (q (w 0x7ac6284f8b89a2 0x3e364b889811ee6 0x26b451d8be511c9 0x7dc4a748e593f2) (w 0x3e4606e894e9f1f 0x2954472c62f11c9 0x20844698ee69f27 0x3e5643c887f155a)) (q (w 0xb7a65dc0751975 0x1b341634f978f6a 0x315c3a782c69f33 0xab41818b711bce) (w 0x119c4d04f9b8552 0x26047b98f9d83d6 0x1034222845113f2 0x37b478c4f9f92e2)))))))))) (q (q (q (q (w 0xdac01e84c7058e 0x315c1c8866f0e9e 0x26b41438de7071e 0x8442594de7848e) (w 0x3e8619a82aa9e33 0x3e8e08f8c0f071d 0x3e6a7d2c8971221 0x1a227cdc247164a)) (q (w 0x1c6c48e4fa78612 0x3ea643c83a4923b 0x5cc0ba8ed71ab1 0x3b5e0a0882111a6) (w 0x30ea7d5c18301cd 0x29e27d6c10b03d6 0x18ac67a4faf985a 0xe92315c77106c6))) (q (q (w 0x37123b8ca8515b2 0x13842844ad980f6 0x3ec6147850f1b8b 0x13cc34483091bd6) (w 0x3ece03d82770dca 0x13b6276856f1e69 0xe3c1b4823f058d 0x3ed66078f358726)) (q (w 0x1b9427987070d11 0x21fc6184fb784ee 0x32ea7dcc4871dae 0x17f46284cbb8682) (w 0x3ef60c381d29f77 0x29645738fb311b1 0x363c5774fb388a2 0x1f82577c7470f66)))) (q (q (q (w 0x1acc74b47e18a0a 0x3a5e31789649b1f 0x11144be8f9d13dd 0xe4407e811b081a) (w 0x23640a0836b124a 0x39627cec24713be 0x187400c46b98d72 0xbf43d64fbf8c2a)) (q (w 0x3f0630f8f8885fb 0xe5c39b8f131ca1 0x13c43f83a89e27 0x7ac6b78ed71f72) (w 0x16942868ed90ff6 0x5042c784d109aa 0x9140538f128b4b 0x6dc0218187141e))) (q (q (w 0x80c07e8f51037a 0x147c0ba47fb8c3e 0x3b5e0c589168a3f 0xea27dcc9290efd) (w 0x1a245234fc3809e 0x3f1e61681769f8b 0xa9c0de83350071 0x283c6f6820304de)) (q (w 0x190416384df132a 0xda41b5874f0cde 0x114430f83970e76 0x26b414380fd1ee6) (w 0x1cc2470ea2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8412530502476195242009),(3,421964425521710937570674693505602948218884),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(21,128450877253388956818538501),(22,515044718053547161499015979150),(28,42041865971324216843388072583167123477),(32,59243416400319521383055493),(37,1139547059999326365),(40,125730867955240634914242567),(44,1108012517093875847),(50,7932847631706153353351),(71,1135043459968409693),(73,2048733844561317598386226358026257),(77,626471413061253001856599474333),(81,42540427923887284501313768215067197602),(96,7637807818416556523655),(98,113260906021007),(99,1121527164602957921),(103,76473450290566916352499857),(114,12544200348019135275027),(115,130869245464505973024653331),(123,100067639189659),(127,703177750596666467320108105748),(131,9150670559477277343948),(152,983009019136208714960300400665),(155,616563055420211393316076634262),(162,15975272215088604815391),(164,63475357754257671850197139),(166,1116980129031184516),(167,1116993323170717828),(168,9076883578784056729766),(170,1040455772025577638),(191,85839452097665674579779604),(198,1126020867819806867),(202,310374907631947240924395466014091417723028),(208,16020111946448387969286152),(213,62870636581021727692275848),(216,66800826099900788803485832),(225,1396146124611698710),(269,3456759802112509794809503356636015011421011972),(270,10847144917140509089798),(271,218259904036963),(278,136355616866513),(281,136354877710377),(285,10773348923201055662084),(286,10773348927599370608644),(293,828761848849604741),(297,810742502202318980),(298,1026915284316102788),(299,1026919682631049348),(302,2150190453584585897409895756611588),(305,42540427918930686869812682946327675040),(308,3456759802610970293228846808983953707041439748),(309,1459221259950268420),(320,819750800968704134),(321,1035923583082487942),(322,1035927981531652230),(325,633901773785923822537653264552),(327,131957436063918),(328,12544348966810663755801),(330,792366252348363368079688933396),(347,1806001728584532012),(353,117659958779958),(355,102266259734690),(363,1117010917370028062),(367,9445872513900143747292),(381,1396146124410445839),(382,1720442132025958439),(384,125732343802867218601263118),(400,4612100385331395133472),(441,71333560125763489279221905),(444,1866130252360779871084523250941964),(450,9150566957439561900175),(455,846777897163456660),(460,633901773084911518939671339176),(463,833265998501306502),(478,855785096552431766),(482,2892057),(495,101716973527080),(497,3449141),(507,15237452002731642806327),(509,126035017979635242799349786),(513,58035154740059337426911374),(515,140754199961781),(516,9076897086833086128283),(537,307041168527758110209454997532),(539,77378373727300121617735825),(555,9298023808193998979227),(559,14610298723676822274079),(564,6896266878942124250284575321800708),(579,1842008532686258180),(580,981897982156251301),(594,1540278906014556182),(610,224307217989731),(611,887298196832829572),(612,896305396087570564),(613,950348591616016516),(614,124804368744580),(619,1468229558850871302),(622,125909249728676),(624,1026937276964839556),(627,15053047628335000698926),(630,1085481322804486279),(636,1035945575865442438),(646,15053020595190753755202),(648,923326993851793540),(650,1040433780048076967),(651,932334193106534532),(653,30830486412040401280090116),(654,986377388634980484),(655,6937351691901245574964989965533191),(656,1121499673590669445),(671,68916594074378699415814276),(674,138554573168781),(680,9187442420738211446838),(681,9445818463007295275182),(684,4665484110048072876624641868832904),(705,72845344589573134576918664),(720,981902380739747986),(722,6227534775198857171187852011463855039318874679284222352752665),(726,309521885785468468857410125844),(731,125359158239381),(732,9445872501803636400285),(755,1837528577592639554),(756,186923084324884),(758,73753182891143742128226472),(768,12987070831176427241489),(775,307039356430458420304583819268),(776,9445872508951535780027),(784,7932964725840985636894),(788,1135030266232471708),(789,4058725094063721635895),(810,222108194734179),(813,74357940935341591244529842),(816,4612100396326712680473),(819,77380587606841781669765277),(822,129757741613220),(825,1823994134176776196),(832,10330415389651463372805),(836,130857387475110),(838,14021056788617746849869),(850,1135037413527748780),(851,131957435981998),(852,594282856124500891624589729940),(856,2292182188181463838263381710028846),(860,2535571103425283869838850331721774),(861,13429734148748914294828),(862,307042076661112988414421516332),(872,1860016886029533206),(873,1080994217999302828),(874,1135039063399170220),(875,131407076188334),(880,33551491928950896100589612),(882,1040432680804884615),(887,131957436235982),(888,131957436235950),(889,131957436039342),(890,131407076245678),(908,33853944789819434383802372),(911,1945622115810689074),(933,5192923328738667914020240177209492),(935,1139536614974136484),(939,75264524642103917297320087),(945,1121532109519233172),(952,15238406781245875216406),(956,138555311210682),(962,1711436585126035516),(963,37783433354946641343717405),(964,7707625167041847724932197085708316),(966,131955757547617),(976,1153060608667254972),(978,11363577188362718978073),(979,124836496353389807105884210),(998,1751936540138848260),(999,62870636653085369849487502),(1000,1769950938648330244),(1001,2793793),(1002,15385147558008749203476),(1003,124824616366432827151122451),(1004,3285263),(1005,1751958533056086060),(1006,10330424401798990340103),(1007,7748447747163028619411),(1008,636377351706831180216216756393),(1009,1873533183275270176),(1010,1265544484197122068),(1011,1769972931565568044),(1012,72845455256526777146785932),(1013,9445602263833815408807),(1014,3547445),(1015,855771900802088983),(1016,117659019255848),(1017,124825649438156246720233486),(1018,19948751844240868136501252),(1020,3318025),(1021,20540227949270498216893185581918247643649838975321132155215893),(1022,1878069770868924493),(1023,3318029),(1024,3350797),(1026,3137857),(1027,3350799),(1029,3481873),(1030,3547409),(1031,128452426897000134244352014),(1032,14352044320389790793794),(1033,102770058298488782395449373),(1034,3318039),(1035,3350807),(1038,1585320401323024416),(1040,3514649),(1041,3547417),(1042,3219739),(1045,3318043),(1046,3350811),(1048,3416349),(1050,3514653),(1051,3547421),(1054,3219749),(1055,3252517),(1061,63475173286816934754680979),(1062,1445708812874547232),(1064,3547433),(1065,14499618272979467206722),(1066,14794766178158820032578),(1067,3449113),(1068,14942340130748496445506),(1069,2629913),(1070,1842030525603495980),(1071,1026900988382969956),(1072,1121500773102297223),(1073,1878068121400131634),(1078,29319845686888028522807328),(1079,1531274456545517588),(1082,73752887558569537844977832),(1083,9335174030111373131952),(1085,3137847),(1088,3547447),(1089,3187015),(1090,11437445232199360462895),(1091,307041168638452088749129302044),(1093,954843394345042004),(1099,3547457),(1100,3252549),(1101,30225949706249592599789572),(1102,3219781),(1103,3252551),(1104,1130537662728151236),(1105,3318085),(1106,3252585),(1108,3318087),(1109,864771401797632064),(1110,819750800968704151),(1111,1134987379439861884),(1112,1080944183911415920),(1113,562996686222671901),(1114,963850593599782998),(1115,1035908187637710950),(1116,684627416702812184),(1117,277330608654923736974124138512),(1120,19647332235247982129479712),(1121,14020088513050473963612),(1123,1445673074249875476),(1125,3383639),(1127,3449175),(1128,3023191),(1129,3514711),(1131,119688268305299409180672066),(1132,1008886589873487968),(1135,14020088513050473570349),(1137,3514721),(1138,76473708504447703818362944),(1140,8523251547150365327510),(1141,37783101318059662709923844),(1142,62871780369240584889786503),(1143,7674638256168252850309),(1144,11806208974138261053457),(1145,3481957),(1148,4422080338314117699579800034803847),(1153,2271904730338006202848682145497134),(1154,51177427936563469212387987540404125700),(1155,940911810001611834206425399388),(1158,3481969),(1159,51177427936563469212387987541813526534),(1161,4612100396326377136148),(1162,604183654732200676539210301577),(1163,136354073264332),(1164,1040455772025577641),(1165,633898145016036472503902929055),(1166,1950113068638199830),(1167,42540427911503349861769561325069213852),(1169,11806208974137992675345),(1170,8449437547607555735699),(1174,1445673074249859080),(1175,14942340129099094704159),(1183,73751264213560905203613829),(1184,725166955476254736),(1185,8855477612800871088297),(1196,810733705034899477),(1198,548888),(1199,633901771793477301443631530144),(1206,9335047910074916995096),(1209,869283245211238428),(1210,810733700538114069),(1215,1121526064957112516),(1218,9445602263833211363488),(1219,7121262956101197283358),(1220,8377645419075637493668444786466838),(1224,19647332181193240051105812),(1228,9002857885867424759941),(1230,1139547611097129129),(1232,19647332235236435579551764),(1234,869296994543485073),(1237,9076653871010986516646),(1250,1153058410314768553),(1251,1535796200598241372),(1256,125358687682657),(1259,8744567407048492089396),(1260,11363649242107861958661),(1268,262468981064678267941168398340),(1272,1787965337157812228),(1277,1157562001754161216),(1278,3579051200253008257049),(1280,27808430103891370167156756),(1282,27808430103891370167140360),(1283,3579051193653321211912),(1284,633901773785977887723682726069),(1285,15384967400829514850324),(1287,136349240836228),(1288,633901773675207329297907171490),(1292,981901280825409620),(1300,309521885785499995704404844612),(1307,1008926177124515936),(1312,9224227824150620070042),(1319,15385147574503235821645),(1323,9076653869361651949718),(1324,6936804533563372576901),(1325,6383316631413488566420),(1326,12544240884268098854917),(1327,14647012062339038109700),(1328,125355601207437),(1329,11363577188362450542617),(1330,3383607),(1331,1108018014988132518),(1332,1265545583842967574),(1333,18740379584583234373206036),(1334,25691961310803128658108438),(1335,3416445),(1336,37783433305410893599178784),(1337,1400667318371532822),(1338,131401304367238),(1339,130857387319462),(1340,10330568524683647590420),(1341,1720442135448969278),(1342,7121289990348714803263),(1343,26297272838392927807021076),(1344,1396149973036736534),(1345,1531274456680013844),(1346,3383679),(1347,56826191963905616159858828),(1348,11363464594523139842073),(1349,869298644079460514),(1350,16443154556),(1351,1157564209166024768),(1352,9335174030110769250488),(1353,869299742987010207),(1354,16644251744),(1355,1253472),(1356,786456),(1357,1116981224716894238),(1358,2531613),(1359,1866112920293351043608965686657036),(1360,1157563657733275761),(1361,1270046982769172498),(1362,123314603042287727034376258),(1363,1860053722890649650),(1364,10268442710),(1365,1400652473018236948),(1366,3416405),(1367,14020088513050138124341),(1368,75264044833085625088704680),(1369,7932955736791659724950),(1370,1878030185027371028),(1371,1927609368179343420),(1372,3449173),(1373,1866192158128120523177374324523020),(1374,25692699239112873404039188),(1375,29319845709414273399390228),(1376,210015110414398),(1377,19647332212727234408218646),(1378,37783101291024319976439840),(1379,4501500985682430394400),(1380,2629943),(1381,105015844151461),(1382,1112492474403037332),(1383,869296994543542434),(1384,1441187618577842208),(1385,77380144655277889508679840),(1386,42041703689753284469790917725640695956),(1387,11363577185613537116185),(1388,1040432680335081607),(1389,9445872508951536042172),(1390,1153060608666992819),(1391,4949474988139360190908788021829652),(1392,73752924452056035795288233),(1393,262470492037476332793191841836),(1394,16980549684),(1395,9002857885867424587923),(1396,968383332164452484),(1397,117661972045908),(1398,117657945514008),(1399,9335174018563480944821),(1400,9445872513898734166197),(1401,240186059803931909357631078412),(1402,117658213949468),(1403,9003042556543501901988),(1404,16644751457),(1405,9076653869361651695763),(1406,9445872513898734067869),(1407,10330320812410021150725),(1408,1099004218328064164),(1409,869294245496037512),(1410,3416373),(1411,1153060607593439420),(1412,9445872508949925167261),(1413,19647258394216945212899348),(1414,2793781),(1415,14362550358),(1416,1253462),(1417,1071983718196240553),(1418,9334881264245931221140),(1419,7010591510958125162646),(1420,279804976653788186213557207060),(1421,11806425149670160670752),(1422,3514709),(1423,136899399000088),(1424,114860497212360430753120276),(1425,8892199939422498881672),(1426,101166412488840),(1427,1153060607593250925),(1428,842273746303737998),(1429,1139531116677685405),(1430,1819512527466643500),(1431,9187334333253817720985),(1432,9335178524911887360157),(1433,1121499673590669476),(1434,9445872508950126370985),(1435,703187724824897537175839735820),(1436,7932928714643804045462),(1437,968375085894385718),(1438,77380144857937673180225672),(1439,8892199939422498898056),(1440,3023129),(1441,2398346975799809458208),(1442,3121461),(1443,4612122896731656658969),(1444,1391681012522254396),(1445,11806353092076122857501),(1446,2398346975800010735636),(1447,1711436584387518493),(1448,68725181423645),(1449,37783433282889047305846804),(1450,6494006103054195196039),(1451,208915598639164),(1452,1711436585125814325),(1453,1396151622304153638),(1454,2398324455052759318560),(1455,7121289990348647751840),(1456,3121473),(1457,2398355975300804935697),(1458,609131183648982553635614605464),(1459,74357940935341590908985522),(1460,1387154318989631508),(1461,711652310518341665),(1462,1711498158918287452),(1463,76171329727819428086251716),(1464,1139514621721690274),(1465,633901773896662832675353378978),(1466,77378373727310567179542673),(1467,262473514794756239832709087236),(1468,1121496924677243028),(1469,7932901679850289528979),(1470,9335151505515361181892),(1471,12544348967910376710169),(1472,1396149973036736550),(1473,1139514621251829917),(1474,968373436358566035),(1475,4612068869480053448724),(1476,4990076932854822215709697988804756),(1477,1724914395572043808),(1478,75566866777478066511241399),(1479,841872979896949730667626405970),(1480,3121495),(1481,4612077878328240087065),(1482,62870636662092569238446216),(1483,138555311210687),(1484,75262642858011976906588310),(1485,1711436585461653596),(1486,1396151622304178214),(1487,76473634987712128990462130),(1488,12544222866021097578525),(1489,633898145016018457555637633181),(1490,9445602264932790042685),(1491,4612100385331260874784),(1492,4612235510912603635741),(1493,19647332235247982129446932),(1494,11400650838089163833364),(1495,105565935476894),(1496,37783433354935644885319712),(1497,14020088513049064480837),(1498,1153054011731607725),(1499,1121523316177813670),(1500,77380550699847784177729740),(1501,963857191877664901),(1502,1445724208050831420),(1503,37783433354935644281241632),(1504,7010605009111549714582),(1505,14020088513049668583493),(1506,136903559659604),(1507,26297162157928486757777430),(1508,136901412159542),(1509,14020088513050473668653),(1510,1441249191900184608),(1511,1116972981668618372),(1512,1824016129711505474),(1513,77378373727307818400473245),(1514,1531305793096949828),(1515,9002857885867559002276),(1516,981902380739747991),(1517,9298023809294114586780),(1518,77378373745326614956466321),(1519,1117010917370028164),(1520,117660629868608),(1521,10330361346455935041553),(1522,1116981224717082688),(1523,14362591329),(1524,7896062232149351317601),(1525,869298643609600157),(1526,1116998822943662096),(1527,13429734148748914294845),(1528,66497856896837421320347788),(1529,77380144655278989489987729),(1530,1032517256845904827934420205637),(1531,8449437548707872874653),(1532,9076694401758298259591),(1533,614092010897349643393312153734),(1534,130881604994736979389620253),(1535,212945636025492529259076435972),(1536,1783483730447679532),(1537,37783433354950489835978772),(1538,15200680126069894455316),(1539,1071983720276615343),(1540,14610298737421724516418),(1541,633883637574137181230851162269),(1542,1711436585461653564),(1543,851279847053607069),(1544,4612194975767178092576),(1545,1711436584052219964),(1546,3137817),(1547,9261364506677514371220),(1548,2531609),(1549,1391629878721413128),(1550,76473450290564718738555040),(1551,9002839869819446468756),(1552,11363577184513824161817),(1553,3136194219649335025689),(1554,9076626847213795401751),(1555,8523224525002509566087),(1556,3579051186508106293273),(1557,1121500773102297238),(1558,1265547233580154912),(1559,124833028297936759951908883),(1560,1396149973036507155),(1561,8523224525002509770911),(1562,75564874335441879278280861),(1563,864776896871931929),(1564,18740379517029239962648584),(1565,26297272829385728552280084),(1566,1265558230038773780),(1567,7010483411371720622227),(1568,1878051627853299732),(1569,1265562078530912276),(1570,846777897163235461),(1571,2810165),(1572,3481897),(1573,118854636663162253121731854344),(1574,9445872513900143747260),(1575,62870636653088118829883528),(1576,27808430166941764950343700),(1577,5213094309532466471032427897823368),(1578,37783433354950489835978820),(1579,1022420481855627428),(1580,1022418282630906004),(1581,1153054011731746992),(1582,127008962699430),(1583,73752924623199418436657316),(1584,9445602261633180622909),(1585,9445818459157528420528),(1586,8301827554674377605256),(1587,16644292695),(1588,7010550965916021211281),(1589,7674638256169192398983),(1590,9298023808193663434908),(1591,8449437547608159715461),(1592,9076874545743393079471),(1593,9076626847213997645974),(1594,626473526762809314453939830934),(1595,8523251547150365376687),(1596,8523251547150365401238),(1597,7010550969764379091094),(1598,6789226074074929946774),(1599,72846082459336082153635976),(1600,66497856797758229383905413),(1601,8855301943827497287845),(1602,4990076935272710757444748573851796),(1603,1071970524056510609),(1604,633893309312739995191319216287),(1605,954848893111279751),(1606,815235655193903188),(1607,1099010815599329485),(1608,1139516821281816738),(1609,12544348966810663952413),(1610,136354877808681),(1611,1108016365720871110),(1612,74356059178275094828146838),(1613,77380144655275690485457056),(1614,9261364533069014925476),(1615,9150553440594841485342),(1616,136354743590953),(1617,1531277205727518788),(1618,9002880406064719110308),(1619,1080994217999442092),(1620,1396161518378606614),(1621,1026918033095172228),(1622,1783483733065171010),(1623,62870636594536924620849285),(1624,1720545485649223727),(1625,11437229051169969717255),(1626,7674638256169058181253),(1627,7637744768020833730696),(1628,53199119357155448965939336),(1629,52292277418492987725455495),(1630,9076667383459068944534),(1631,12987016787981436035104),(1632,1396146124611641369),(1633,12987070831176964505632),(1634,262462633392378466706752110620),(1635,208915598762076),(1636,1711436584052031547),(1637,1711436584052023325),(1638,703177750449056501326776868884),(1639,1117010915759415428),(1640,210014908588079),(1641,6896281739058667973788143892611076),(1642,5030641754480161663230886806749332),(1643,9002880406064719110292),(1644,1396146124343336982),(1645,1711436584052072507),(1646,10330559509787811454981),(1647,77380587498732848476881044),(1648,130857387704535),(1649,1085476375001964680),(1650,1441220604597854240),(1651,108312969494662),(1652,131404995559591),(1653,93693780387184392930508809),(1654,18135842874288826065534996),(1655,65893578449967793822720146),(1656,74356870862035935812698271),(1657,57430433512784046031290513),(1658,210014103388219),(1659,11437229051169768464409),(1660,4624914339080907636745215457599633),(1661,72845418376549429549342860),(1662,8892371093253319286929),(1663,8043748802220791185540),(1664,136348636086288),(1665,2271899778577775274351287710793772),(1666,81304430810679363213336642),(1667,76471568700152851159310493),(1668,14905446628855839596585),(1669,8449491592453157101716),(1670,9076883578784056795311),(1671,981902380337037398),(1672,74961075454362628134158481),(1673,1878047779361161236),(1674,604183654732200676539210301572),(1675,208919893876828),(1676,9335174030109158318237),(1677,16644759636),(1678,12986944723789791100945),(1679,56826302738945650591973523),(1680,1085473625552068770),(1681,1098981675520925859),(1682,9261364504478491115668),(1683,8154415732221512163463),(1684,9076838533989810880662),(1685,1153058410314866869),(1686,2398346975800010866710),(1687,1715907196182986784),(1688,74357461319984127709347974),(1689,76473782561666368001245357),(1690,255035295425001063863829135382),(1691,15384998935374231478297),(1692,9003096601389706944685),(1693,72845455265533977341075596),(1694,64382089111547529435299997),(1695,1153058410180960440),(1696,1099008066954502308),(1697,1121526065091354820),(1698,1121523316177797229),(1699,52896666541324006669254792),(1700,9187519006128649724039),(1701,1139547611433148600),(1702,609136019573626447386241253544),(1703,1121527164602982497),(1704,477902286077402023408285507729),(1705,1035925232349929606),(1706,1153054011597529264),(1707,8449437547608159789189),(1708,12617964804669589348377),(1709,1387141674270367764),(1710,1396151622304153622),(1711,15385147561308760498229),(1712,1400688210166300722),(1713,3579051193653321211926),(1714,12986944727638283100185),(1715,1950076232515371028),(1716,10330415389651731947542),(1717,10330613566177009647636),(1718,11806208971389683367967),(1719,26297272838392927807053849),(1720,12544222866020157857817),(1721,67),(1722,1535760461839351828),(1723,8818399447380372218006),(1724,1139543210634780829),(1725,9335137992517052792977),(1726,37782068102217756999680029),(1727,4612068860134003310621),(1728,1108016365720846543),(1729,8449455563656138137748),(1730,130857387729111),(1731,11363577191111095369757),(1732,1067452079008948356),(1733,1139540463197888669),(1734,9187347846801680384133),(1735,2535581007852476998544656895000622),(1736,36875853429412795251048468),(1737,9187347846801680384148),(1738,1400686560898859058),(1739,11843246591219194896409),(1740,19647332235249081641074710),(1741,15385134050509878386741),(1742,9445746396615688069277),(1743,9335137994716411764893),(1744,9076766473646993825927),(1745,9335151512112632447140),(1746,16710893635),(1747,73753182891143742732312757),(1748,9445818464105330450577),(1749,8301958157414907936913),(1750,1099005318040944804),(1751,25692699239116721896177684),(1752,1878034033519509524),(1753,130857387614374),(1754,1396151622304178198),(1755,11437373174605322559513),(1756,15680241429891399680048),(1757,1153054009650970799),(1758,1153054011597381808),(1759,1099008066954502340),(1760,9445818463005751771311),(1761,11806353092076257116189),(1762,68916594074382001775902852),(1763,9335174032860353700024),(1764,8449559153044570308740),(1765,8523224525001905701000),(1766,9003051565391419875461),(1767,9335137994716412084412),(1768,7932955736241568268438),(1769,8523224525002509721750),(1770,1387207095547764756),(1771,8449437548707872800916),(1772,98967322140813),(1773,75564874335441879278280851),(1774,9002857885317668872340),(1775,74960190042184382900306020),(1776,828755251310133381),(1777,96718677692073663508422681),(1778,84628017489329076144701465),(1779,626472622282261061759160197289),(1780,76473745654667421699965096),(1781,131957436039345),(1782,1116972981131706408),(1783,8523251547150365376678),(1784,262470492037476332793527459884),(1785,887308094182588581),(1786,123314344747336099095494722),(1787,1040457421293019305),(1788,711647912471830561),(1789,9335137998564367016093),(1790,123709689569415),(1791,10330415389101976133654),(1792,6789122479188201341073),(1793,1139547611432755381),(1794,6789217063577542893701),(1795,10330361346455935025169),(1796,12617964804666367746055),(1797,1139536614974202029),(1798,131957435982001),(1799,549495783079452719),(1800,1400686561704026167),(1801,1130538760830238870),(1802,4949474988139360298996830359486549),(1803,15348082927578602987545),(1804,12544348973408069525524),(1805,1108003719927611415),(1806,14905446628856040955950),(1807,10330307299411780313096),(1808,1153058410315161784),(1809,131957302001805),(1810,1153058410180567209),(1811,76473782561672965406498973),(1812,62870599741582824055120008),(1813,75564874335441879613825181),(1814,1391662868097286164),(1815,4612122914324513988628),(1816,9445872508950126370961),(1817,41875671944170399535920279178701938843),(1818,1013406683718885509),(1819,1535760461839237140),(1820,42540427933790804630471768255534235668),(1821,123158187925568),(1822,136902083272768),(1823,16711680064),(1824,1153060607526084765),(1825,136902083264576),(1826,136902083354688),(1827,1540278906014343187),(1828,1153054010859290784),(1829,3791296842547965798877896812522907600360095748),(1830,1396163716931960851),(1831,15385147574503101579341),(1832,76473782561670216627486877),(1833,9445818456958303469725),(1834,14020088513049064382509),(1835,8301750990182512992398),(1836,32039744295566358048260140),(1837,1013429776952729733),(1838,252559716987521837668862312452),(1839,262463237744553761983627837444),(1840,152464114477142015958780054190553332850734),(1841,74357719596911461265621142),(1842,210469454010749894714980565017),(1843,8412679160296561352741),(1844,72846488530926476014780590),(1845,77380587633869975966884002),(1846,262470492037476332790507159556),(1847,1000352269719158943043713048608),(1848,9445872508951535943856),(1849,9445872508951536083120),(1850,5192923329947888899567644306800796),(1851,11363649242107862130708),(1852,828759099802173573),(1853,8744747577974843482260),(1854,9076622342514455814294),(1855,1062975419295572101),(1856,1031427681043259561),(1857,8449433044008532385925),(1858,11437373172956055117849),(1859,1071983720276615337),(1860,130857387212871),(1861,262474119257666047147430658054),(1862,9076838533990616129671),(1863,11437445230550093045801),(1864,1720443784716410942),(1865,7748182557097167792182494637686815),(1866,1950072384023330824),(1867,123155503570968),(1868,42041906573284951457934968668837871772),(1869,9076653869361651949734),(1870,15089914069593136472110),(1871,8117414157133615939717),(1872,1900524953319499691610939065681275752275786290126536212498),(1873,9076901570639759335590),(1874,2150190453584401461496005454520324),(1875,4612122914324849532953),(1876,9076622340864583655447),(1877,11806353092076257017881),(1878,1711436585126027349),(1879,11437445230550093021225),(1880,1112492474403037348),(1881,8215069155850231684807248299835396),(1882,37783101291024319976538160),(1883,1396149973305188390),(1884,10330568541175852195848),(1885,15053020595191357734978),(1886,983009018435182895615164186628),(1887,462799306878925532512718438117670727499780),(1888,14020088513050138288205),(1889,17613609726801645310645872814238875652),(1890,15089828501747556081668),(1891,517249969098023311461261407400700556984364),(1892,9076653868811761819798),(1893,1153045214430232721),(1894,262474118076930293647676858374),(1895,1819512527936544812),(1896,10330568516986596392967),(1897,262463238002884740209226858500),(1898,8296352310013454361379438493581316),(1899,9150512914244033552539),(1900,2515281263158786803703400460992540),(1901,17614096554156082120555970151365787652),(1902,14020088513049668362285),(1903,12544240884268099321933),(1904,1711436585125814331),(1905,32071438946930506450836585654959448219),(1906,1720442135247331383),(1907,465562775817001839479646700767038520082452),(1908,57430876234641815261855886),(1909,1837526927922528322),(1910,11363649248705133256724),(1911,8376937254509023636203131195768838),(1912,8264952076524132671509),(1913,9076838540037124972679),(1914,74356059178275094828253334),(1915,227056332455986),(1916,9335065917328211706009),(1917,11363487112520941248532),(1918,421967748591690496340153399992239440052228),(1919,1139543212245418148),(1920,9961593115210722435078),(1921,9445818456959310094493),(1922,1107989974287311011),(1923,11363433064927097757716),(1924,76473302878739515617616004),(1925,98530332310453589293457414),(1926,604182446138422438739300499484),(1927,7010591510957521100935),(1928,122105418783589787358388268),(1929,23112715657918082936186744903237874052721737441428),(1930,1035947774888738918),(1931,1098979476296196244),(1932,58337681405931764137042065),(1933,8523251547150365376681),(1934,1040445877025013896),(1935,1040445326530584712),(1936,1085468676608802961),(1937,1040457421158785193),(1938,1085469776657326242),(1939,6420241645857945133211),(1940,5131994375935408803559223275454609),(1941,860288145685758111),(1942,75566903486297736943493277),(1943,2821379143184480994498338360671455288979800212),(1944,1067465824917815432),(1945,6678405983748827086872),(1946,604171565474004528048507207828),(1947,56494218272293881969218881507607855110),(1948,869299743725289634),(1949,8523224525002711048342),(1950,8855477588061859422358),(1951,262729227853254708845253309685427799752836),(1952,7010591510957722427527),(1953,5131917626676062516850938336239766),(1954,616563961819428192511400886422),(1955,1139548706112372898),(1956,7121303497298836471967),(1957,5192923324203904678766434235728031),(1958,626465669077045732339084501152),(1959,8264965591174996852832),(1960,15089819494548301324294),(1961,1720442135448633391),(1962,6789226074075533926550),(1963,11363685274753373192237),(1964,9335137992517053178016),(1965,596755108134178590791965081757),(1966,453138648998012049449500778646),(1967,115464222238879153125818415),(1968,40878629220687648703617258580620861590),(1969,6789226070776596316262),(1970,9445872508951536042180),(1971,68915560930597689567289510),(1972,10773348932546904498180),(1973,633898145016045481903791554720),(1974,7121294490099581730973),(1975,1116993323573371012),(1976,74357793383910846921818278),(1977,1116978479696093205),(1978,8264843990133075779605),(1979,131957435982015),(1980,609140250592629665003625169044),(1981,2515281263158786803703399991230492),(1982,9187577559522687246505),(1983,1139536614974136489),(1984,9150598491985956929693),(1985,1117016417277452433),(1986,1843224),(1987,136350045839447),(1988,74962293160181409944674428),(1989,168797668312490710580357389383408701423644),(1990,614065413200738163195948572694),(1991,1116971878934913049),(1992,74961075454363176883257360),(1993,74960190033170583555596352),(1994,6308091860250353609142682482032660),(1995,9335178533710396661980),(1996,9335119980315284979874),(1997,9335083926778918805640),(1998,23112715642944993345994675908184112393766474276889),(1999,626472620252903021071141625878),(2000,6789190041979778637960),(2001,55617266207344130883035289),(2002,3023169),(2003,1040440377453437094),(2004,1873531533537984534),(2005,589415916619536741029447013733910945366035),(2006,26297272829391227653955609),(2007,215421214167868895066453123092),(2008,4868370109131773383393844093059204),(2009,2821376423085764338078893920369088448953557088),(2010,604170356437472921030434726036),(2011,9482711948402848243847),(2012,1927609368179474524),(2013,309514329408786528776199782420),(2014,7010483411371720597646),(2015,1013431426018943123),(2016,76473708761177071163777148),(2017,11437301115362016935943),(2018,1117023562760503398),(2019,19647332181193240051105800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695797,get4 s2695797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x291a7e4c31d0931 0x29ec6ac86d91d12 0x1c5c4658a850f5a 0xea41d288bf04b2) (w 0x5042c78f950b52 0x114430f8dcf14a2 0x18f42d24dcf8cb2 0x3e244c08fad0bf2)) (q (w 0x25c451d8d730be6 0x3f047c64e8988ce 0x295451d858f1d12 0x3e02744c9710282) (w 0x18dc2d24f818c3a 0x3e260f48c508b4b 0x86427c808919c5 0x16dc3138a930a32))) (q (q (w 0x6b42a086c71a4e 0x1e746918acd189a 0x1cac22284bd096a 0x352c71f834d15de) (w 0x13e61f087471a7e 0x3a2a313c5ff18a1 0x5d42df863d0092 0x338e2c7881b119a)) (q (w 0x3aea693c46b1ebd 0x38fe2c78ce31daa 0x9d448c8c331ee1 0x3f2e36c86889ebf) (w 0x3a127e6c2751e89 0x19b27e7c1411f2a 0x283a7e8c24909be 0x2c747734fd3830e)))) (q (q (q (w 0x21ac43988cb1042 0x5d27ebca631fab 0x845058fd99036 0x3cac5cc4fdb8052) (w 0x3f5e0a08fd69733 0x361a7eecbf90991 0x3f7e1ae8ba1161a 0xe9a7f0cfd506f9)) (q (w 0x37c43d64fe384b2 0x181c2fb8ae29fcb 0x35162678d449fcf 0x3fa60fb85670c95) (w 0x26ae56784a31355 0x253a7f5c485078d 0x2c7464941df83be 0x15ec3894fed90e6))) (q (q (w 0x23240e081449fdf 0x4442c785a918a2 0xc9472c41458276 0x2684585846108d6) (w 0xc9649684948383 0x3142496c1e102e5 0x1d0c7124ff18282 0x3f5e0888fd69fe7)) (q (w 0x11960f0846514d9 0x3fd611082230549 0x9d448c85010555 0x37940ec84bc9fef) (w 0x2a9c6c88819081a 0x3fe61ae81110b1e 0x277a7fdc5db1461 0x138c7e54ffd8bb6))))) (q (q (q (q (w 0x250c18883bc9fff 0x16aa800c2751d0e 0x2ab41bf84690052 0xcbc24c4469960a) (w 0x2f406e500383f6 0x3f2e7e58a46a00b 0x361c2d58f8b0b51 0x183a7c5cb05155a)) (q (w 0xdfc2d585a90052 0x21e45828aad1b0e 0x401e1ae858f074a 0x40261a08335058d) (w 0x1ee4805c62f1475 0x3eac3e8500d93f2 0x276403987f7104a 0x36bc464840f0fda))) (q (q (w 0x135476d500f8b56 0x7ac0fa900f09a2 0x3e2c40d817302ea 0x38240ba4edb8222) (w 0x382609f881b119a 0x1cc11d883d0fed 0x5cc0ba81f50042 0x16a4001860e8fef)) (q (w 0x206c55684690b56 0xdf4610841b0fee 0x183e0888fd50b1e 0x321c7b78ed703a1) (w 0x1bc426c84df08b6 0x291c714850914f6 0x138c4a78df70b0e 0x5d42df81f500ce)))) (q (q (q (w 0x208c4658a8502e6 0x80c52888c9117e 0x16ac7bd85a88fef 0x1b341a08372907b) (w 0x34042c38e291eba 0x80c4d68287129e 0x161c7148b82a01f 0x7d44a78d01201e)) (q (w 0xa1c114802102f2 0x178a807c203135a 0x168c0b585bb0c86 0x119c7c58fa8a023) (w 0xd742c7863d0c6e 0x3c4622e8f109f17 0x3ea631b8467200d 0x368a803c55b03a9))) (q (q (w 0x404e3a48f970e66 0x361a80ac40d0379 0x187c4c081151c5a 0x3c946e04e2d8be6) (w 0x36f221fc43f1706 0x1afc21f86111e4a 0x80c30f8e48a02f 0x18e431f8f7aa033)) (q (w 0x217418d84908c73 0x225477687a51d9e 0x44440d8821160a 0x3b1231fc1eb083a) (w 0x18fc0b9817900da 0x163c049850d10b2 0x18f40f5841d0222 0x5fc72b40938c6e)))))) (q (q (q (q (q (w 0x4bc46480bd106e 0x186c7c685a9122e 0x82c76585f30c26 0x28342c78093129e) (w 0x7ac20e811102d6 0x3b3c248417f9302 0xdb40a882c68c7f 0x1d7479583c70e76)) (q (w 0x3f6c44c826aa037 0x206c1c18c091416 0x3e340b98fd50c12 0x4440b58a0d0b1e) (w 0x22664c081eb083a 0x1dcc2b9857f0911 0x3e5c809891f1eca 0x282c79b83828aff))) (q (q (w 0x223c48fcb05155a 0x22843cd4f378936 0x1e6e3a486cb09b2 0x31442f2854d1ef5) (w 0x7d448b8c3b14fe 0x193c4a785790ada 0x28343bd858f1d96 0x28ec10181970282)) (q (w 0x361c60c8de49143 0x22826c3c35d03d6 0x4442c78a3b1c5a 0x504232899506ba) (w 0x17c2232cd871302 0x112c0c5879f0e4e 0x109c53148a18ee6 0x15345828df11c5b)))) (q (q (q (w 0x29b4628881b0a5a 0x7a46f28c3b14fe 0x245c2f288a11302 0x193c4a785790ada) (w 0x444506858f1d96 0x228651d820d0282 0x298c1a5845b1749 0x22043f6894f1d0a)) (q (w 0x16a44c088c903d2 0x22842f9861f18a2 0x28ec088858f041a 0x77c61d48a18282) (w 0x65c10a86391d96 0x77e2f98a3b141a 0x11cc5828e2d1659 0x29b440d892f08de))) (q (q (w 0x26040ed8dff0c12 0x22844ca814503be 0x5040888a0d0ef6 0x76e1688886828b) (w 0x31420efcf390969 0xab2237c5ff03da 0x3dec68944738112 0x18e60b98c511036)) (q (w 0x11ac19386091cb1 0x22867c58fa8910f 0x21e2497c3d51f99 0x121c2624ba59882) (w 0x344e2ed8a389877 0x1e944434dff933a 0x3f544d08b0b18a2 0x221e0f5841d0b1e))))) (q (q (q (q (w 0x26a2496c13b1259 0x12da716c2211b46 0x3d261008bd31e92 0x2524531840d17b9) (w 0x314446481e90fda 0x3d964d181110b52 0x29944658c2f1c7d 0x21ac582865309aa)) (q (w 0x10345318fd71b5e 0x3d942f986090f3e 0x4442c7898f12fa 0x19046b9814106ba) (w 0x112c7a44c2f8c6e 0x176c4d1898f185e 0x19043a087670e56 0x36be71289de985f))) (q (q (w 0x28ca71fc22f1df9 0xfdc71f4efd9a7e 0x30ec46488bf1102 0x1fb41be837f045e) (w 0x7421fbc35d1192 0x138c5e34c3b9526 0x3d96343868504b2 0x100e376855b0805)) (q (w 0x3dee37983111aed 0x3dea7c5c6230da5 0x7dc5f144038806 0x3dee0fb8e0697c7) (w 0x16aa7cbca930971 0x2c1458e8ce309a2 0x2b5a7e6cad710e6 0x21e47ca8b050462)))) (q (q (q (w 0x3f6e08881411d0a 0x4442c782311f99 0x9645db4fcd8282 0x262440c501d89c6) (w 0x8ac144885d02ea 0x11c423a83a715ae 0xd747ed8f951faa 0x2626088858f0282)) (q (w 0x25fc33584491be5 0x408635f901f989a 0x1ecc1ee84450515 0x1fb4783890e8517) (w 0x305a783c13f1192 0x33ac56b4c1794c2 0x2064435887902ea 0x278c1ae8ef710c6))) (q (q (w 0x1a8c1f283d3137e 0x1a22675c1110d42 0x371277bc4eb0dce 0xdfa811c00900ae) (w 0x30d41634e3f9c7e 0x3ff431b8fcca04b 0x176c4dc4fcd9ae6 0x272a7e6cfcd204f)) (q (w 0x26247fe50298bb6 0x1a9a815cfcd1ae6 0x2edc33583090d7e 0x964114820d0972) (w 0xe9c56b898308b6 0x3d94320840d1d0a 0x3f5c32b8f951faa 0x26cc4dd835d0282))))))) (q (q (q (q (q (q (w 0x3f3481589b9137a 0x163c54c90290222 0xf4c6b983e51a56 0x1d043178a8f0ece) (w 0x26ee34890269307 0x35cc7fe89892051 0x260c54c89bb204e 0x1d9c1e983e51a56)) (q (w 0x260e3a0862f151e 0x27ba4decc1902e9 0x260e31789830bb6 0x1e7425a86c71525) (w 0x3d963178a98951f 0x28ca7e6c4f91411 0x1d543178fd78bb6 0x409a816c9832057))) (q (q (w 0x40c61f2902f8c5e 0x3f363d984451f99 0x30be3d98c2f1375 0x2824569864d1f99) (w 0x40a4326c44515de 0x18bc4dd8ffd185e 0x196481686912062 0x260c3ac85bb0b46)) (q (w 0x26ee7b2816b0f66 0x2b4e4f0902113c9 0x1d64396872b0e82 0x2bbe1f283dd0f66) (w 0x27344e989d7203d 0x1dec3498aef1312 0x35cc396872b0e82 0xf941ee902b0f66)))) (q (q (q (w 0x19dc6cd8e1693a7 0x3a141d387a90cfa 0x504088835d1f2a 0xf944e989b31362) (w 0x1d646b9858f07ba 0x26245694677a056 0x1ecc6b9874106ea 0x18bc81447a9850e)) (q (w 0x274e3178a389363 0xa2c62689d78bb6 0x1ecc39589b1088a 0x1cac34987a9050e) (w 0xa2e81587590e5a 0x19f425b81d914fd 0x3a141d3840d08b6 0xd747ca8fd506fa))) (q (q (w 0x3ff23d4c1110282 0x35cc3d48a7f8c5e 0x1ecc33b902b0eb2 0x1ea64c18f651376) (w 0x2732569c7f11371 0x272a326c7b30c9a 0x111457049cd8c5e 0x168c817864d1362)) (q (w 0x5ac39887410b76 0x19dc14587a90c9b 0x38f44c18f651376 0x278c0a08cea8517) (w 0x34ac33bc3d3139e 0x1ea62c787551a7e 0x19de2c783dd0ced 0x13e41a68ff9139d))))) (q (q (q (q (w 0x1a3c4df8a4b0bb6 0x1a8435185bb0d22 0x278c2d185e112d6 0x1ecc3a087670eb2) (w 0x19f46ac44f993ea 0x366c43c88cd074e 0x260e0a0858f06ba 0x11143498c4d1495)) (q (w 0x28fc4c189cf0c9a 0x1cac3ac89e309f2 0x1ea452286770ece 0x27d43d985e112d6) (w 0x1d0414586a30d42 0x13e637387108517 0x1dd448b822d1a42 0x1c2a326c9ad0ee6))) (q (q (w 0x30d469046778dce 0x2fc16347a98972 0x25ae26c8e74817f 0x1d243348f090cdd) (w 0x137c128866e9307 0x26fe02f868a9377 0x27d679c836f1bdd 0x348426c8dbd0911)) (q (w 0x28fe33586690ee6 0xaaa525c7491b45 0x28fa570cb25159e 0x1d2462686110e66) (w 0x137c6e64a3f8d7e 0x30be3178a3095df 0x290a675c62f12f9 0x1a4c3488a51147e)))) (q (q (q (w 0x1ccc5c74da3935a 0x1afc56d8c4d0be6 0x18c451d4b8f8e92 0x11fc36389951aaa) (w 0x28ea318c9ad1e72 0x36f610a82011f0e 0x28ea6e6c309180d 0x401a70bc62f0c3e)) (q (w 0x13ac3458685076a 0x28ec30d8613122e 0x2844320862f132a 0x26b424f84af1b9a) (w 0xa1c1ba83e90eba 0x38f632b874902d6 0xebc73acf710d15 0x28ea784c4b908fa))) (q (q (w 0x16a45d085f30c9e 0x7a40bc881b155a 0x6240c98981045a 0x102c0388641132a) (w 0xd443ba836d129e 0x163c24f84af1a42 0xa1c1ba83e90222 0x3dea257c9ad02d6)) (q (w 0x2e844a788c91046 0x19044ca8a9b0412 0x4442c78dbd1302 0x12bc31884b89ee3) (w 0x5ac143837507d2 0x195c71e8f08895f 0x3dc42578a511942 0xa1c1ba83e90eba)))))) (q (q (q (q (q (w 0xa2c5238f6502d6 0x279c23f8c66895f 0x3dc425b845b1fb6 0x3d942578a0d149a) (w 0x18bc0a244af8516 0xf444f38145949a 0x40445f2895e8c63 0x26b4318814513ce)) (q (w 0x270c4afcf650516 0x178a257c28b095e 0x178e6bc864d1662 0x3dcc07e8e170e95) (w 0x36f47b9464d82d6 0x3dcc2f1864d02d6 0x19360b585bb0b46 0x7a462885f31c91))) (q (q (w 0x28ec54d80cf129e 0x2604320846f132a 0x163c2dd85a30bc6 0x279c0a089ad02d6) (w 0x3d9432c864d0792 0x18bc5f245e38516 0x186c1c280dc8c9b 0x253c76585870c26)) (q (w 0x1a221c2c06700e2 0x245c4c2830909d6 0x362c30f86cb1422 0x3e9a3a5c9ad1c82) (w 0x3c45e74985930a 0x2f40ea81d301ae 0x13ac2b6898506ae 0x184c30d8917015a)))) (q (q (q (w 0x15b448b40ad8972 0x2bc43cd864f0ee6 0x1d2c3208995015a 0xa1c25c862f1476) (w 0x26ec70589ad147e 0x2a4c63340ad8cae 0x382c32680ad06af 0xa2c4d68a430cae)) (q (w 0x178c6508a50815b 0x2b9452380ad0cb2 0x2b614584af13aa 0x98e145864d04c5) (w 0xd5c145864d096d 0x26b413186571c16 0x2b9452380ad0516 0xa1c14584af13aa))) (q (q (w 0xf6414588e4815b 0x12bc4ea80ad1386 0x3b1475d40ad8516 0x17e430484d519c6) (w 0x2c1458e85a90b56 0x290c118838310e6 0x26045068a4d0b1e 0x23541c28e9484c7)) (q (w 0x28ec3f7858f0b7e 0x1a2c18984e30c5e 0x19044ca8657180e 0x98c13d875d12ea) (w 0x103452384a707d2 0x2a4c14389d51922 0x112c4ba8641132a 0x26b4224816b088a))))) (q (q (q (q (w 0x279c1ad8c3284c7 0x206c5828a6306fa 0x2fb403881e902f2 0x265454982630976) (w 0x10345238f710c82 0x26b464884390892 0x2754225898112ea 0x3d9414580ad088a)) (q (w 0x279c4fa8dec84c7 0x18c40a28ae11cf2 0x98c4e18515159e 0x112421c844513aa) (w 0x291c4d68f65015a 0x9ec81240ad8516 0xb1a0a2c75d078e 0xdb41d68a771aee))) (q (q (w 0x245c2b88d1084c7 0x6f40c581870142 0xa2c8064357836e 0xa2c6d140ad815a) (w 0x12be3a48a42870b 0x257c4ea83d91f25 0xa2c1c289c30ef6 0x178e3498a50870b)) (q (w 0x1ee451d90111ec9 0xe1614580ad070a 0x2e822fcc68f1485 0x11be2c7846f1e0e) (w 0x29445218d211ce5 0x28ec4d686930d22 0x26b464882f108de 0x112c4ba898113aa)))) (q (q (q (w 0x2934506840d088a 0x2b41c284391eca 0x404451d40ad8516 0x190431889951e96) (w 0x26b422289d51eca 0xe1405689c30516 0x2b6145900d0516 0x261a1c2c7491b59)) (q (w 0x298a237c1410276 0x20ec318cad71ed2 0x1d2e6cd89ce8c9b 0x3d9a3f7c47f1e09) (w 0xe0a472c3d104da 0x18bc778495f9832 0x26162f98c4292eb 0xe0a4c3c6111a41))) (q (q (w 0x23343f68a0b0cbe 0x4bc0eb49cf91aa 0x284626c8b7c93eb 0x27e227cc56f09f1) (w 0x34fa056c28b015a 0x28a145c5e107ce 0x1dcc3c8891709d6 0x3bda570c72b135a)) (q (w 0x185c0a28a37076a 0xe0c1ad841d12fa 0x16a446487ed1842 0x3cac36285f30f22) (w 0x28da3c8c9a30d8e 0x1e7c051877309d6 0x28e4d186c50f22 0x2c2451b856f0ced)))))))) (q (q (q (q (q (q (q (w 0x1fb41c1841d12fa 0x17cc3b985a91192 0x263c05187a10f3a 0x272c77882310c82) (w 0x34fc2ed828b0c5e 0x5ac245858f0eaa 0x4bc7c640a3815a 0x1e7c47485f30c3e)) (q (w 0x1b1c3628ae11e56 0x184c0834677935a 0x19dc3d0870b0c36 0x28ec232858513ce) (w 0xfb432089950c5e 0x163c0518a4d13aa 0x28e056816b0916 0x3d92083cf2b0289))) (q (q (w 0x1b1c16340a38146 0x1dd468687a1028b 0x30ba33bc79f0e66 0x28c3c8ca430bb6) (w 0x406c34185088147 0x338c0bc812f00ce 0x28dc4be85e503d6 0x1ba437387031706)) (q (w 0x28d44d18a030cea 0x1b1c0568641131e 0x2f3443b46838d8a 0x5e403889490b12) (w 0x2c1444788731042 0xcf443b4ae18706 0x25244be85891706 0x103457081f503d6)))) (q (q (q (w 0xba42a348779346 0x1dd451b84550af6 0x1a0c5c18e390ee6 0x17cc43b86e90dce) (w 0x16ac2d484cf09a2 0x21cc5828821163a 0x3bc44d182310706 0x122c2c7862f1396)) (q (w 0x176c2f0840d015a 0x2b4245828b1eca 0x28ec781817e8517 0x16a44ca85f30c5e) (w 0x21cc4108b1d125a 0x29342c781110706 0x25c2341c231015a 0xcf45ca4877952a))) (q (q (w 0x1a0c3178876925b 0x103414589d510ef 0x398a051c0a30f22 0x1ed4805428b8eba) (w 0x28e05187af0f23 0x1c9c391818f0be1 0x2a563738d809397 0x1e8436389cb058d)) (q (w 0x26b430f8b09122e 0x1a0c54c4ae18e82 0x28ec5708981083a 0x2b940568d0d0c5e) (w 0x1c843928741152a 0x119c7ed8f648d07 0x2834526868313ce 0x1a0e3a08ae5015a))))) (q (q (q (q (w 0x21da386c3030e19 0x1d045728683081a 0x28c3a08a430f22 0x1a0e71582c68147) (w 0x259a1f3c5e107cd 0x1a4451948778d22 0x18bc2ed8a3115c3 0x1d9a584c0a315e3)) (q (w 0x1bac38543e787ce 0x1c36187870c9663 0x28c58482331485 0x2c2616d87128147) (w 0x2df62f6866b0a06 0x31342f682e30cd5 0x1afc3a4872b0e5a 0x2df44bf4b958f5e))) (q (q (w 0x2f360f5897c96fb 0xc642358b830922 0x3134206890f05e2 0x268c51a8b7d0e66) (w 0x1ebc35f85db1406 0x2a647688efb0e92 0x225c41187ed0c5e 0x17cc2c785a91192)) (q (w 0x124605180ad1bd2 0x1c2c62686eb1705 0x25b45be856f0e66 0x1244088895912aa) (w 0x371c6f486bf07ae 0x28c3a487af172a 0x2e54056848b07ce 0x26c405187490f5e)))) (q (q (q (w 0x17b4584866a87cf 0x1e7430b8733045a 0x124635f87490f42 0x25662f682db0cd5) (w 0xff46a68a9707d9 0x313430f82dd08aa 0x1ccc39d865705be 0x1c2c18489590e5a)) (q (w 0x1d2451d8e730b0a 0x2b4245862f0d7e 0x245a22ac0a307ce 0x188c30b822d1662) (w 0x2e0c2f6873305be 0x1afc3a4849108a6 0x361c54c4491935a 0x279c24889811fbe))) (q (q (w 0x28c056858f08aa 0x1e8a051c3e713aa 0x3ffa22ac7730c2e 0x1e44051449184b2) (w 0x40bc4e140a387ce 0x343416340a38146 0x243a1f3c7330eea 0x1a5451847919df6)) (q (w 0x28e2584ca3912db 0x30bc3178bcf8d2a 0x30662f0896e97cb 0x35a621c6931465) (w 0x28c5f24d778ae2 0xd525f2d02f0bb6 0xc1e06f80d7060e 0x98a6c0cf2b11d1)))))) (q (q (q (q (q (w 0x98e0838d811e56 0x126c25f8a0b111d 0x1dd47cc4d8b9e6e 0x368e40d8f7a9b37) (w 0x2c2c09f81351b15 0x3cac3414dbd8b1e 0x3b4a341c7a30d9a 0x225c195849919ba)) (q (w 0x4d47f04e179046 0x1ccc4ac4e2b86c2 0x6a436680db0f3a 0x2f40ea81cf1e56) (w 0x188c30b8a370ae2 0x301c51949599346 0x1eb453d82c70db2 0x1e843b487750d9a))) (q (q (w 0x123c4a489590f3e 0x385c54281d903ea 0x268c50188c9117e 0xc024acc40d146a) (w 0x1b6c12e8301815e 0x1f4428d8e1d1006 0x123c2df801d0ce6 0x385c0978f4f03ea)) (q (w 0x263c195858f12b2 0x28d4501898913be 0x25f4207841b0cb2 0x2ab446480ad083a) (w 0xc0212ec8bf1196 0x20ac3ec82b70f4e 0xa240c1848f1052 0x1c41bf80e70c72)))) (q (q (q (w 0x97475c8361026a 0x2ab441187ed1c12 0x103c41e88c9117e 0x1dec2c7841d0836) (w 0x2b419586410cb2 0x18dc31e8a351406 0x3bec235890e81cf 0x225c3f68e090926)) (q (w 0x7ac41e88c9155a 0x18f431b80e71b7a 0xcac2ed8a03146a 0x1d043bd858f1a26) (w 0x2a643178659015a 0x409c0518be50c5e 0x4447b240e78c5e 0x98a073c0e704bb))) (q (q (w 0x1da41bf82290e9e 0xa5a131c6570e2e 0x387412c8673045e 0x1eb436c86df0d0e) (w 0x4bc09a816d04c6 0x5b632b840d0656 0x146c41283611f55 0x5d426b806f114e)) (q (w 0x107433a816d0b7e 0x1fb44288823081e 0x310c19588970932 0x2ab44658a851c12) (w 0x20f40ff88c9117e 0x1dec2c7841d12fa 0x263c51a89a31406 0x5b60568b631292))))) (q (q (q (q (w 0x7ac4478aad1079 0x163c0b68dbd0926 0x28d450186590ef6 0x385a0b6c0ad0656) (w 0x18e4464813f026a 0x107420d848f107a 0x98e056877b0b1e 0x2ab43f68e090f21)) (q (w 0x36f40f5883d1192 0x25940b6846b04c6 0x1dec2c787590bc2 0xcac51a8a030cb2) (w 0xfdc41e416d815a 0x21e42498e8f083a 0x50c0a38469111e 0x277c1ae84671f52))) (q (q (w 0x190431e863702da 0x26e45018a350656 0x1dec2c7862f1472 0x9743d88659015a) (w 0x39e0518be501ce 0x26c20a1c06b02ed 0xd7c57140e781ce 0x1e7c6cd87a082db)) (q (w 0x9ec7f542639706 0xb1c1b68b2e856f 0xc7470e43019e56 0x11a630f826287ef) (w 0x188c2be80a10a8d 0xdea247c6cb09b2 0x7ac58c437b8456 0x1e9e34a8a508f23)))) (q (q (q (w 0x1f6607380a31386 0x1e7c603873718e1 0x1d7430f874908d2 0x243e0c3812c914f) (w 0x93c17281bd0372 0xd6c61049598e9e 0x19bc6038c710452 0x1e2c7ea84df0d06)) (q (w 0x36042f6812f1ede 0x279c3ae88a712b2 0x168c4b883ed1312 0x26b45068a4d0916) (w 0x1f6452186570e92 0x2604101861f081a 0x2b43178a3b083a 0x2a5c07389d51386))) (q (q (w 0x114c4ac478b8c5e 0x32d46e68354914f 0x161c4538d811ede 0x7d44c0894f0c3e) (w 0x36f44f381d903d6 0x168c4b883ed1312 0x26b45068a4d0916 0x18bc51d8a510656)) (q (w 0x28c4ea89c3015a 0x39c3ec8a430cae 0x319c3178a970f16 0x29444e18c9501ce) (w 0x275412e80a301ce 0x1d7415b40a381ce 0x3e42f785a084bb 0xdb45c6840b056f))))))) (q (q (q (q (q (q (w 0x17be1b38e8287db 0x199a3c5c3cb1e75 0x1d3471346678ea2 0x25660448f1e914f) (w 0x26ea4c4c2271c59 0x1ed473949bb8ea2 0x2c663ae8d0c94f7 0x226a261c4c313d1)) (q (w 0x1d6c694489b897e 0x146e260851a93d3 0x3d32597c22516c9 0x8547ad4b6587b2) (w 0x2f9678b8fb4971b 0x98a686cd231e69 0x1d2423442638e92 0x2e2678b8b8888d3))) (q (q (w 0x3a2a25fc4bf16ed 0xf2c6ef44c18982 0x26ae25889aa96ef 0x1ac2689c69d1b1d) (w 0x3c5c64246b18d3a 0x34a61008ee2990b 0x18aa56ac45115a9 0x1d246f3462b88e2)) (q (w 0x366e1008f3e9b1f 0x2df21abc1ff06ad 0x1d243414b7d8e86 0x377e3968f2e8d07) (w 0x392a6f3c75d1ebd 0x11445734e178986 0x199c2dc4e278e9a 0x199e3a489888b73)))) (q (q (q (w 0x32ea4c4c44516c9 0x2e0c3414b6583fe 0x32ee1138dde8d07 0x35226efc7551a95) (w 0x408c1cf4bf997f2 0x101c3d88b08873f 0x3602584c3cf1bbe 0x268c4c789bb1e9e)) (q (w 0x195c2038e0b0f62 0x18bc1e786411612 0x1a4c4b74b0981ce 0x176c3498a389b03) (w 0x3f5c3ac83cf1a96 0x2c260738b090c5e 0x38b635f8da71899 0x13ac77b839f09f1))) (q (q (w 0x390468c8a370ade 0xe7e6ef87af0bb6 0x18dc5328fc30981 0x29e42a684d11032) (w 0x119c0f58d6f1f5a 0xe7c5e74e398282 0x168c5188e3912fa 0x18bc2ed8a350cea)) (q (w 0x13642444bcf815a 0x350c6a087730913 0x371c35f8e2d152a 0x195c3aa87410f5e) (w 0x34c402f84029b8f 0x1d542758c87176e 0x17c0e744038cae 0x147427980b5176e))))) (q (q (q (q (w 0x1dcc30b818b031a 0x123c0ff8403146e 0x3eba02fc5db1346 0x252402f897d03d6) (w 0x371c51c8b630656 0x263c5e786571376 0x1904233848b0bb6 0x100e0568a7f0c5e)) (q (w 0x2f3e1308f950751 0x18bc2338a33146a 0x176c32c80ad0282 0x29fc6b9840315e2) (w 0x100e0738b091eca 0x40ba3b8ca650ee1 0x1dd40a244038806 0x2e0c0a2c79f0f42))) (q (q (w 0x2c261ea8a7e95e3 0x29dc16386ed1bd5 0x9047958def06da 0x3cf47a78de11cf2) (w 0x12626e3c9a304ea 0x321c18b894903ea 0x141427e845b055a 0x1bc439d866d0782)) (q (w 0x2e6415c8f7f0486 0x185c7e88a371e9e 0x1d644d187930c46 0x183a378c99d1b8e) (w 0x2e641df812f06b6 0xa1c15c848504da 0x3dfc16347938eb2 0x1a0e34187330eea)))) (q (q (q (w 0x225c70486f10f26 0x18f441e88c9155a 0x163c3bd81970c6e 0x1a3c51889a31406) (w 0x263c4ce8dc71466 0x37fc0568a350c82 0x90c7a78b988de3 0x252404482ad0492)) (q (w 0x10746de8317065e 0x28c4378897d03d6 0x37fc6e38a330d1e 0x268c6d7898f133a) (w 0x19043a0862f13be 0x38947fe46f1815a 0x1e4e3a086430f62 0x2c243c986f11399))) (q (q (w 0x1c7a378c4031eca 0x228444086a30d42 0x119c2c7835d1d0a 0x1c7e0a0862f1ae6) (w 0x2b43bd862f2052 0x19b2378c6f11eca 0x3e6c12387950a0a 0x19044c748a19d02)) (q (w 0x1a3c7eb8dc7139b 0x26746ff88a11462 0x1d0431789df1b5e 0x100c37883e10f26) (w 0x23642768a368f27 0x389c52c8e4109c2 0x15342d248a188a2 0x7ac7d68d6f18a2)))))) (q (q (q (q (q (w 0x1dec7fd88a112fa 0x35cc143858f0b46 0x1cac7358a3508ce 0xf842ed89a31a96) (w 0x1ebc0a080ad0c5e 0x16941238a4a8b4b 0x16961f08d4b0e5a 0x28cc71c8fb312f9)) (q (w 0x28d42d18a310d1e 0x2286056862f1472 0x3e6c03d80831f39 0x1d042ed85a51142) (w 0x1696317839b07c2 0x3d92450c68f1461 0x100c37887930b4a 0x2e6415c86828807))) (q (q (w 0x28ec20190108b4b 0x5fa378c40312e2 0x19044ca9019149a 0x27544b880ad0f6a) (w 0xffc0eb417f8806 0x245c7b7855b0c22 0x186c7e8870b1e4a 0x15fc35f8a7b0c26)) (q (w 0x4064795817f1486 0x122c4d68641132a 0x11944f38585166a 0x190c52680ad0f6a) (w 0x27544b880a30de2 0x1d747b0417f8806 0x20c48743ff84ea 0xb9c17682a70372)))) (q (q (q (w 0x32ec728810705c2 0x9d41ff87330e76 0x146a083c2030c3e 0x16fc76d82ed86c2) (w 0x2ab400e88cb1c12 0x20f40978f6f117e 0x260431b863d020e 0x163c2d1840d083a)) (q (w 0x293414389ad141a 0x5fc05186f10c86 0x1dec38f89e70cea 0x27540568641132a) (w 0x972232c40312e2 0x41c1ff8b830e76 0x313c15341078406 0x1cec1e38f2b0682))) (q (q (w 0x253c2c3820b07fe 0x41c4c080931a02 0x27544d68a0d0b46 0x29344b880ad050e) (w 0xdf2049c2750eba 0x2ab43f68e0905da 0x2c141c141079192 0x20f4304865f19c6)) (q (w 0x7408385a90b56 0x24c0978f6f0b7e 0x11944e786370c7a 0x190c5268a0d0b1e) (w 0x5fc33a80a30de2 0x26543bd871f13ce 0x25c44ea80ad0c82 0xdbc26440938806))))) (q (q (q (q (w 0x250c2798f6f04ba 0x24c5218df715de 0x1c7c32089e7132a 0x2b405189ad0ef6) (w 0x5fc20189d512e2 0x1cac39b83c68127 0x7440618ed6820f 0x41c72886cb03aa)) (q (w 0x80c341826d090a 0x103420e89810c3e 0x1c5c3074107935a 0x4bc55687f71c12) (w 0x10740838981107a 0x29341438a0d0b1e 0x1c7c4f38a430c86 0x2b432089950ef6))) (q (q (w 0x23c448241078806 0xe0c05d900f129e 0xbc424287ed03aa 0x80c41e86831192) (w 0x29343bd81970c3e 0xbb632189ad141a 0x182426980951575 0x11847678e590ce6)) (q (w 0x362c24a8327063a 0x206c176898103d6 0x4bc09f891f111e 0x290c5268a0d0b1e) (w 0x26543bd871f13ce 0x18dc20180ad0c82 0x1c5c3fb40958c7a 0x2264443837d107a)))) (q (q (q (w 0x41c71580951faa 0x279c4ca86370c7a 0x163c3bd871f0c82 0x1a3c5218643141a) (w 0x100c5288a4d015a 0x28c3788093148e 0x100c0bf89d512e2 0x16ac2968e588127)) (q (w 0x2ab420d840f0b52 0x4bc2df88cd139e 0x138c35382f104ba 0x279c13a89190d0e) (w 0x28342c7877b0e3e 0x2934056868f148e 0x290c633840314a2 0x1c8439287290e92))) (q (q (w 0x28c4ea817f0126 0x402a049c40312e2 0x24c2ee80958806 0x41e39987a28127) (w 0xd4a0bfc77b1f81 0x13ac27c8bb5190e 0x186c30989170dce 0x1d7412e8b710cee)) (q (w 0x1ed41b3874d135a 0x2602119c2330b0a 0x7840f5899502fe 0x4bc11942ed92e2) (w 0x2b4245858f18a2 0x100c4e189e70126 0x664048863e8467 0x2084405889501a6))))))))) (q (q (q (q (q (q (q (q (w 0x1c41948179103e 0x82c45e894f0ad2 0x1824327885310b2 0x190c5068a4d0be6) (w 0x1bdc11989c30333 0x18f44b885850f6a 0x26540bf89810c6e 0x25405682ed0c82)) (q (w 0x39e47b742338806 0x2dc47a1826d066e 0x2dca1a9c3cb135a 0x31d458b80eb0816) (w 0x37744cc8bfb0256 0x2cd47958f4106a6 0x26540bf82330796 0x1d344d685a30c82))) (q (q (w 0x24c20189e706ce 0x177404a85850f6a 0x1ccc7054233812a 0x2dc43088c4d058e) (w 0x29ec35f870b0612 0x26b42c282331486 0x2543da80930806 0x100c4e187a7012b)) (q (w 0x2dc41228c568467 0x26546198de71ede 0x1a3c523878b0c82 0xd9c4d682330796) (w 0x254528809313ce 0x1dd41f642338806 0x382c5b88f2b058e 0xd9c3a6865704ba)))) (q (q (q (w 0x3d721ffcc9506a7 0xffa205cf2b18d2 0x26ec7b743ff935a 0x1a4c523865706a6) (w 0x2ddc4e18641132a 0x26b42d1877b0b76 0x25452889e70126 0x25620182331486)) (q (w 0x3a2431c819918a1 0x29443da858505da 0x2834526858f0ef6 0x18bc51d8641132a) (w 0x25405689710282 0x66620186370c7a 0x1c6c28d80210cc5 0x5d46ac86af09a2))) (q (q (w 0x38246718c31074a 0x220441188cb11e6 0x232445f88c5155a 0x6643478e39107a) (w 0x2834526858f0ef6 0x25c40a0862f08ce 0x18dc31e8095015a 0x2dc45c741998806)) (q (w 0x1c2c40d8309155a 0x29ec17686bf14f2 0x26b42c787b50b0a 0x25c43178a3b0126) (w 0x6645218095015a 0x9f47d342338806 0x382c507835509e6 0x291a176c6571376))))) (q (q (q (q (w 0x2b9c68882ed179e 0x253c0f585871302 0xfac1958b631f5e 0x122c5068a4d1386) (w 0x2654233839b0e9a 0x290c3178a3b0c82 0x8cc5288f9f0332 0x25c40a08093015a)) (q (w 0x1dc2176c0950806 0x29e47d788190df2 0x1bfa1a9c14108ce 0x135c36c8d5911a2) (w 0xc5c14e80430d12 0xe5c08d8d11141e 0x13f444182c706d2 0x2bbc79188f51c16))) (q (q (w 0x26b452386990cae 0x363c12382870e9a 0x232c773429d9486 0x242c4848823155a) (w 0x3442232c1411222 0x1bfc18b83570236 0x14cc14e86db08ca 0x161c7148ed90a4e)) (q (w 0x253c680861f1b9e 0x7640f581f51302 0x3e7c176828706a6 0x664521823314a2) (w 0x265451d863d0c6e 0x25c40a086410c5e 0x2834526858f0ef6 0x2b404a84670126)))) (q (q (q (w 0x5ac7b240938806 0x7ac0b940938126 0x6663688818812b 0x2542119c22f06fd) (w 0x3dd214ec1f303f2 0xf3c58a82ed8c5e 0xd4e073809301fa 0x1c2c70586eb058d)) (q (w 0xe7c57044038e66 0x100a1cfc5a31462 0xe7c35f8c4d0c22 0x34647208a370ade) (w 0x18bc7ba89b908a2 0x1144176439f8f5e 0x268a176cd4b0ec6 0x2eda1cfc39f0c5e))) (q (q (w 0x26e213ec4f304fa 0x119651c840392da 0x7d45db82591871 0x28dc4a484eb00e2) (w 0x195c4dd8a1100be 0x122c4b289b90e82 0x11946218ffd08ce 0x28e44dc87651c82)) (q (w 0x3ff40a08641131e 0x146a02fc0ad12ca 0x5bc14b825f04c2 0x234c4468d590932) (w 0x21f443f8a651892 0xe3c1ad8229074a 0x119c31e805f0726 0x40c0a084510656)))))) (q (q (q (q (q (w 0x3dd44dc8a39021e 0xe7c31789651ffa 0x163c05680e706a6 0x17e3a0809301fa) (w 0x39e03881f51f8d 0x17e80585e100bd 0x7ec2b3884d2005 0xe7e05e8d7686a7)) (q (w 0x337c3ba82e70329 0x17a0cace410f42 0x80c32744658bb6 0x149e43d83a889a7) (w 0x290a2b4c5750c9d 0x2bf22bac4650fb2 0x656228861f032a 0x1aa40de8c171ca1))) (q (q (w 0x1ed4228861f0e9a 0x11b4073457f832a 0x253c09d80ad0656 0x83c109899512e2) (w 0x1ed4528857f0406 0x17c04980fd032a 0x4ee2ba84651386 0x65602f8643152d)) (q (w 0x1194049813b1ee6 0x30c7b781d48277 0x19044ca82031e56 0x1b2c1c9891707d6) (w 0x337c3d0873704a2 0x122c2288afd1c82 0x11a405689d50572 0x25c47b981110c3e)))) (q (q (q (w 0x26b402f809301fa 0x65409d874908ca 0x83e7b783fe815b 0x123c1ab88ed122d) (w 0x119c0a080e7129e 0xb1c6fe820f13ce 0x62c0c38189141e 0x26b42dd8203036e)) (q (w 0x2654228861f0656 0x335412682510c82 0x168c4b88f7308a2 0x4ec3a4809301fa) (w 0x29444e187b913f2 0x119402f80ad0f6a 0x24a02fc1950146 0xdb480440a392ea))) (q (q (w 0x28a056c3bf0556 0xbb2051c5e10bb6 0x28c04980fd07c2 0x360c7d9413b80be) (w 0x18bc7ba8a3308a2 0x1d0404980fd0b46 0x4ec02f80a307c2 0x137c03d84c6832b)) (q (w 0x83e68589251f36 0x654107868f185d 0xf8478b813b13a6 0x28c04980fd0e82) (w 0x28e2ed85e100be 0xc7442e413ba016 0x2dc46864195864e 0x4442ee8970841f))))) (q (q (q (q (w 0x28c4ea80930276 0x13ac14d868a85db 0x1cac39989171e26 0x14347288a470a46) (w 0x290c3fd86a90d1e 0x18dc31e8a0d0072 0x62c0bf8a5112e2 0x3f430f8203036e)) (q (w 0x11445268641132a 0xf7c7b9813b0e9a 0x24c02f828705da 0x80c56a40398146) (w 0x1cdc32088a7132a 0x3f4228861f0726 0x4ec051805f0126 0xe601c82ed0e9a))) (q (q (w 0x4ec4c0810b1f09 0xe605180930072 0x17c202fc5251135 0x1d3410740938326) (w 0x1ccc392879e8147 0x5fe18889428277 0x28520c9c62f13bd 0xbb651d820f8bb2)) (q (w 0x2c14410888f0529 0x287214ac38310e6 0xf7e2ed83578baa 0xbb601c862f05da) (w 0x1a2a0d0c2310341 0x176c50a43ff8d4e 0x2df2234ca1d08cb 0x15d632b87af0d7e)))) (q (q (q (w 0x15fe31785d908d1 0x18bc304c5d51475 0x18e61e281728c1f 0x1c4231fc7b31a7d) (w 0x182450e465f8dd2 0x2bc419d84b88c13 0x88c1e146778896 0xfdc24c4225844a)) (q (w 0x35a1fbcecf092a 0x71e0c581c71cb6 0x2862354c0bd03a9 0x2852309c6130c36) (w 0x1abe01c861b8c5e 0x19d41ea8f631e89 0xb9c12b46cb84ea 0xb1a368c2a51cf2))) (q (q (w 0x176451d46f1860a 0x18fe1f2863e8df3 0x7ac04a8ea90929 0x1c6e1938ece8e17) (w 0x1c2e20e8dd50e15 0x1c7e26684c91231 0xec479582411b95 0x1d8e0af81590e3e)) (q (w 0xb1a0bfc17f1d0d 0x80c0e3477185c6 0x108459641c7813a 0x1c6c24d47938822) (w 0x109c596471b892a 0x1fbc59747a7882a 0x1c6c1578e1c8f73 0xd7c1be43f787ee))))))) (q (q (q (q (q (q (w 0xe0c165849a8e37 0x84c6bd42cb8836 0x88c13d8af08fb3 0x1fde03083bc8fdf) (w 0x25ca3fdcecf1d55 0x4fc0a1483d8c82 0x11a631784688287 0x126c24a84611a11)) (q (w 0x6360c6801890fb 0x19ca441c1ff1e51 0x96c5c0488786c2 0x2d406b489988ea) (w 0x51e0a38cb291a3 0x23a2273c85d09cd 0x1d246a048ed9e72 0x44e08989d891eb))) (q (q (w 0x2426397873d077d 0x12d2485cdbb122d 0xe42487c34d07b2 0x1cdc48fc3d9047e) (w 0xf644878a8f1526 0x352a492c445069a 0x1ccc626494387a6 0x4244af817892db)) (q (w 0x1f946b5495f883a 0x1f961ae841d0212 0x5124bacfe30d15 0x370416341459922) (w 0x1ccc3ba8f7f1e4a 0x2aac74249cf8d7e 0x28de67781ba93a7 0x2b6c6f487331b4d)))) (q (q (q (w 0x2a3e35f82df1522 0x32424a1c7591285 0x1e4c7374a918676 0x2aae301864a952f) (w 0x118c56ac3190931 0x11141cc4a97952e 0x2b562358ad48733 0xb606d82e90059)) (q (w 0x29e2174c33d058d 0xc9c7884a7983da 0x2aaa570c49b092a 0x1bc57f4aab8ac6) (w 0x1a06037868095e3 0x321257fc27f0d11 0x118c7e44b09879a 0x2b8642c8ae10f26))) (q (q (w 0x16f627185bd12e9 0x40124bac1411ad1 0x1edc4924b158ae2 0x21164548844924b) (w 0xc5637580c30629 0x1c2a386c70d167d 0x89c26e470b8212 0x82c32748a98442)) (q (w 0x11e623c8a40962f 0x3a6a3b4c7691ea5 0x290613a83cb0eba 0x2cbe3d787b713f1) (w 0x2cd619887db10c9 0x2dce52186911385 0x24ee0f981fb1275 0x1eb21f3c72b07cd))))) (q (q (q (q (w 0x1b9c64b4b77900a 0x2ed63e08d9c971f 0x32625e7c5cf144d 0x2da42d44bfb87a6) (w 0x30be0888172982f 0x312651385cf1499 0x313e1b18d130f01 0x10940f98605174d)) (q (w 0x326612d8ec298eb 0x32ce51e87bb14a5 0x3cb265dc52f0d75 0x18c1404ce38e46) (w 0x30d2031c6870d0a 0x3482677c72b0e62 0x246c6448435886a 0x35d46494d0b9936))) (q (q (w 0x3e9437f4c93822a 0x35a61058eca9a33 0x24f60fa81e11279 0x35be36384490f41) (w 0x28b26bac7211d45 0x176c50e4d778bb6 0xf7c01c8d769af7 0x6dc01a80aa9b07)) (q (w 0x172c6c140358372 0x343c01c8a189b07 0x5e401185ae9433 0x2ab44738823021e) (w 0x104c72c4d8b91ba 0xd2406f4d8f8846 0x1146694d9d8b12 0x369e52e817302f2)))) (q (q (q (w 0x2a4a64bc755192d 0x11fc5594daf8892 0x1dd421c8dda9567 0x1d6c2758b8e9b7b) (w 0xdee214837a971f 0x16a402280230985 0x37060b981790b5e 0x371e18d831d1175)) (q (w 0x16741b7815d01f5 0x277401c89da81f7 0x23a4188828a9b9f 0x124a474c2b904f6) (w 0x2fac25b4dd5883e 0x3a40b34ddb842a 0x248e0fa89229bcf 0x39a26e5c3d51b95))) (q (q (w 0x274a29ac50f0a6a 0x163c62849d386ba 0x2a2c6864de98c16 0x144db4dfd87b2) (w 0x1a2a704c9c91bff 0x1d6c2778223044e 0x36244bf4e29933e 0x4aa6c4c7430cde)) (q (w 0xd347fa4e2b8886 0x25542f089ac9c73 0x23d635f88f492ab 0x8843a486bf0ce1) (w 0x45c0034671844e 0x2c02003c35d020a 0x19ac36a82270442 0x41611382210576)))))) (q (q (q (q (q (w 0x33d208bc5190ef1 0x11d468942bb88e2 0x4163a181049603 0x4c0068017141d) (w 0x38f62e788b499eb 0x5c26e899b0072 0x89c1108013001a 0xffc0634105820a)) (q (w 0x217c34789a70eaa 0x5c37b8cf5020a 0x89c1118013001a 0x311c6ac4105857e) (w 0x4142ed89a2844f 0xcbc0fa849a820b 0xffe0fa8e06857f 0x5c0068105141d))) (q (q (w 0x40543c041058026 0xf1a26ec6ab0a8a 0x269e3af816308fe 0x3662623c1630815) (w 0x283a67ac35d083e 0x43c3394e078b9e 0xc3c3794e4b8206 0x6ca728c68b0d0a)) (q (w 0x1d0c5b74e5b813e 0x39ae2ec8a0e9cc7 0x1a3c45b87551ca1 0x176450c8e6310be) (w 0x132426384cd0dee 0x144428b851d1c0e 0x34c242fca0f020a 0xb6c62f48b78eaa)))) (q (q (q (w 0x39be2be850898bf 0x14e412980310a11 0x39ce5b7866905ce 0x2342741c1010fa1) (w 0x89c5314e8980ee 0x2d8458d42278b1e 0x1c745a94b618f0a 0x2d4e5d683810e2e)) (q (w 0xe4a5d6c42b1925 0x1e3e3a687370f1e 0x154a051c0a30f91 0x324e15c82db05ce) (w 0x70a4afc1eb12bd 0x84465b41c384c2 0xf4c3de8e20996f 0x1b043344e8b8eb2))) (q (q (w 0x230620f88c09d2b 0xd2c25d82e31525 0x3d2274dc20917ba 0xb1a751cbd31eda) (w 0x34c2754cef506da 0x2a4c25949bf937e 0x42421583829d73 0x3b0e2a684c09d77)) (q (w 0x15ae325854b0ad5 0x6d60da84570379 0x1e1a22bc7431b59 0x23723c3c7170e3a) (w 0x226a5fec8e717fa 0x3940358dad8a62 0x2bc40bc819f0b5e 0x208441a8b1d02e6))))) (q (q (q (q (w 0x1d042574af18216 0x3b4e18c8eaa895f 0x2b5476bcbd11659 0x3b6e3648fee9db3) (w 0x13a667f84e9001d 0xb1a67fc6dd1fcd 0x143c3694ee38622 0x23a4353828a8da7)) (q (w 0xbac771428b8b86 0x170e1fe87130e22 0x1022771cbeb0971 0xd8c64c4ee7856e) (w 0x4f412f81989deb 0x3312781c71d0fba 0x2fea662c47108ea 0x74a782c75902c6))) (q (q (w 0xcec5f54f078316 0x3c265e982011236 0x38ca789c7431a7d 0x15ec6314e33856e) (w 0xcec64889869e3f 0x261e3608dbe8677 0x1712794c6390c95 0x742796c1630ebe)) (q (w 0x3312797c1630402 0x359c4954cc588ce 0x9aa6b3c1eb0f06 0x18cc6d348a39146) (w 0x1e7a79bc5ff1e6b 0xcea79dc7a30e02 0x9c25f433b8f6e 0x82405d802c804f)))) (q (q (q (w 0xc3c345402d8672 0x1bcc3ad84ef0cae 0x60c3eb46ef8dde 0x136c05385468307) (w 0x36a62c48da889b7 0x1c8c3948a932049 0x1edc6fd81450d8e 0x7fc62341459706)) (q (w 0x32be03f8cae988f 0x37ee08784c30b4d 0xf0a79ec2bb15c5 0x3cfe3af836f02ba) (w 0x2fc20c8c19116f5 0x2dee19c89a517d6 0x4545b4cb691741 0x237455688e70fda))) (q (q (w 0x2fc618886f2822b 0x18f4767853310b1 0x18dc3d687810f06 0x21ac3f68a851256) (w 0x4347414f438ed6 0xbc02a888a9d07 0xb743784f4581d2 0x3d2615186f187fa)) (q (w 0x9d41e58e0516f1 0x15f47444e05848a 0x269423d8ee89e97 0x4244bd4ee983fe) (w 0x13cc7794f4d92c6 0x167c5b34f5b8eba 0xebc5f8868696cf 0xd9c3ae83ed0726)))))))) (q (q (q (q (q (q (q (w 0xe4c1da87de9ebf 0xc441e347df86ce 0x3d863ae827b180e 0xff400c8c8f1ebd) (w 0x1d740aa83c70aae 0x1cd43a883670cae 0x3d4077859d0b32 0xebc1c94f5f8b3e)) (q (w 0x627b1c36707fa 0x19ac29e86d5152a 0x10f41c58f658cde 0x195c3ae83ed18f2) (w 0x166439a82bd0ea2 0xfb62cf80f50b3a 0xfb47b18f5f0d0d 0x1d4432b875d01de))) (q (q (w 0x1a9c647801887db 0x1ddc0aa86870aae 0x195c1b383ed0e7e 0x166616087510eba) (w 0x3a463c838d1ec9 0x1ddc20285990fbe 0x1cfc20487750802 0x195c3ae82bd07da)) (q (w 0x39421f6c75106ce 0x3bc39f811709fa 0x19ac17586c3072e 0xb1c1268e0b0cde) (w 0xd9c32b875d04f6 0x3be1f680170ea2 0xe3433586c317e1 0x3d841e383c3058e)))) (q (q (q (w 0x5c3a8836701d2 0x1a1c0aa855707da 0x45e3ae865701de 0x93433582eb072d) (w 0x1dcc00c44018ea2 0x273451044059422 0x167627e8b6e8b33 0x1cfc20287790a26)) (q (w 0xb1c0a88f6101ea 0x1a1c2ab81170802 0x5c1f680ef02aa 0x1d441b386570eba) (w 0x45e31788d881df 0x26a20aac6571eb5 0xfb6110810511ea 0x18bc51e4405935e))) (q (q (w 0x9fc4dd84c88b3f 0x1d7434386850446 0x283a111c0ef0cae 0x39443348701080e) (w 0x5542648517098e 0x3bc3a886570eba 0x3be32b89bb0446 0x19ac38084071359)) (q (w 0x3bc11081051352 0x3be3a886570446 0x22c20aac7511a71 0x175408b422390be) (w 0x13dc7794117916a 0x4144d444f78eba 0x1f7e2cd8b9e8cd3 0xe5a458c18b1cad))))) (q (q (q (q (w 0x26a63a8824d089e 0x26be3bc85190de5 0x3ce4545824d1949 0x49411149cd8ea2) (w 0xe44b14b9f8236 0xe44db4ca592c2 0x7944c74d39936a 0x22cc4bd4e0b9292)) (q (w 0x395e50989c9145e 0x28b2779c58f1759 0x350a7afca1d0072 0x16427984d91e62) (w 0x1de2798c6570eaa 0x8727b1c6a70582 0x262a26bc4d7108a 0x42470f48458c82))) (q (q (w 0xe4c1b5885e9c3f 0x3d961c7875104a2 0xe9a082c1050ccd 0x16ba10ec3a5043a) (w 0xb3c3c046679bf6 0x3726fdc4230926 0x38dc2d54f67a012 0x50453983a89c6f)) (q (w 0x6240e94a738b1e 0x19c633886689ed3 0x184a31fc7410c7d 0x38e433446138c32) (w 0x6461b881908c33 0x247a508c7491421 0x82c354491f8882 0x1f6630f87d88417)))) (q (q (q (w 0x2fea591c3e51645 0x58c5594bfb8eb2 0x36f623d8dbc9567 0x33c271cc7431d29) (w 0x11f44e64cf18ebe 0x2736082901688fb 0x273a51fc7b7147d 0x1d0c54749cf820a)) (q (w 0x3a561108e9a951f 0x3cba2e1c6f10b85 0x13c26b4e9b88fe 0x139e34f84e689af) (w 0x102a34fcf171ef1 0xae4472440b83fe 0x342e3e08d0a91cb 0x2dea29ac53d0a69))) (q (q (w 0x2c940564b7b8422 0x38b63a48e2c815b 0x19da073c32901cd 0x4142d246778f6e) (w 0x1a0e08286828b4b 0x37a215ac2b51b8d 0xad47304dc78216 0x1e4ae8006856b)) (q (w 0x278a4aec7c118b5 0x1d2e35186a10e96 0x3d6c26480f31bdd 0x37dc800827502fe) (w 0x88a079c6690cae 0x3c6a4f1c36f15de 0x11e262dcf3907a2 0x63e3bb8beb031e)))))) (q (q (q (q (q (w 0x169c2d48cc7004d 0x11e626c8986804f 0x1c3c343830300c5 0x1e1e3c38bac8b4f) (w 0x9a269c61509a5 0x3c1114987949e 0x31b615c8c6c998f 0x3d426f4c7bd1a55)) (q (w 0x5e40bb8df7827a 0x2a436485469cc3 0x187c22881bc8153 0xf2479c83be8a8f) (w 0x2a262158a888d93 0xe92797c4df0cdd 0x3d2a1f8c3f307e2 0x27c0dc43f38142))) (q (q (w 0x12045498beb1e97 0x119c5c58ee49edb 0x13ec2d34b8b83d6 0x195c3ad8685048e) (w 0x13ee3a88dbf1a82 0x3b0a2d3c3d31745 0x356430385f704c2 0x232c2d48147074e)) (q (w 0x206c40c8aad14ca 0x4441ae81410b1e 0x36fe7618d589747 0x293c037810f1fb1) (w 0x2b8a761c4c10a36 0x225c5378a4f1bf6 0x3b0c6ac88d5119a 0x18dc12d826104be)))) (q (q (q (w 0x163c23383a90c7a 0x43c0ba4ec38282 0x37ec64c4f7180de 0xd941b18717073a) (w 0x35cc23383a50752 0x11ce1a584729eeb 0xd741d28c6106f9 0x1d8c1ea8f1a98c3)) (q (w 0x5a60058bbb02d2 0x1d8e0fa832f15a1 0x398c00585130b41 0x24fa2d0c7391b92) (w 0x17c249fc3670796 0x14522f8c18b0c2a 0x14561ec82ab1606 0x167a581c7bd1c49))) (q (q (w 0x3de65178dc98bb6 0x2b3c7fb4f7f8b9e 0x3e1e1ea873b06da 0x167e2cf85db14a9) (w 0x1a5a7c6c2490559 0x13647374e8f9d1e 0x150e2a180da9cdf 0x17447c9c59f145d)) (q (w 0x3abe38e8eae9f33 0x2ce2692c7231a49 0x2c444b14b3986ce 0x3e7e0fc8cc29f3b) (w 0x366222fc13108bd 0xe926ccc41306c6 0x129653288cb094a 0x3e9642c88fb0d35))))) (q (q (q (q (w 0x1dfa174c34905d1 0x182c5d34fa79fce 0x143c28c86249f53 0x26c64d889c88c4b) (w 0x108c18f8d2f1db9 0xadc07b873e9393 0xade2e789b081ef 0xf1a4d8c2411bc1)) (q (w 0x27c3f44de194ee 0x34ce3a48d328fd3 0x1e8a6b2c6051ac9 0x1edc7b54fab8e52) (w 0xd442c48c6a9ed7 0x3e360418f8c98d7 0x240a15bc2b713a9 0xacc66d86070bee))) (q (q (w 0x240e6298a8a8567 0x12ea4eac6931449 0x10d63de84b7086a 0xcee19d88751a41) (w 0x1d342228ef91312 0xcea10bc21707b6 0xcee1a684450e9a 0x288425e820517cd)) (q (w 0x11143db82170676 0xada102c3db133e 0x313400242179516 0x816102844512c6) (w 0x2eca19dc445056d 0x9341c743db8a5a 0x11162408a931516 0x34ea3a6c65702a9)))) (q (q (q (w 0x2ec0ff81d3034e 0x1c9c3978b08834f 0x2b8c7a98d028e4f 0xfca2a7c7ad0a9e) (w 0x2a4c7b443f383fe 0x30b243ac9a5068a 0x37ba4c4c09503d6 0x3bd20bfc27502fe)) (q (w 0x1c545384b0986ca 0x2374556842b1742 0x28e25d0c5fd0c96 0x2f9c2cc478d8f1a) (w 0x326c21a8a931767 0x176c2e783dd0f7a 0x3c5c2ec8e2a886b 0x10d400b800d1a46))) (q (q (w 0x1e3221ac74707ba 0x286a3c6c5db0b9e 0x10d43c64c2d8bb2 0x318221ac5e1056e) (w 0x29746694c538282 0x326e2fe85a898c3 0x16ba66dc5cf1455 0xc2c3b84bc39786)) (q (w 0x170c2838b3f1646 0x186425d84bd07fa 0x18663de83e5069a 0x27723b8ca9317cd) (w 0x11fc3178e5706ba 0x111c224837517ce 0x176425d84bd0ee2 0x2f9a224c5cf0f7a))))))) (q (q (q (w 0x44471744bd88f6 0x10e47c98aeb0ee3 0x348425e84b7081a 0x173c3de85d90892) (w 0x265c3ac87b88873 0x232444087ed18a6 0x44401c859f1c32 0x173c21c899b133e)) (q (w 0x16ba21cc7bd0bb2 0x29945568c051976 0x297c48083a710f2 0x9847078c0110ba) (w 0x1dac56f8657144a 0x8a4733822f0e86 0x2b5c73b837b082e 0x289c2fe81111ab6))) (w 0x11261ae8619136e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8412530502476195242009),(3,51509329334359951176778211917119528966),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(19,63145226128563981892316692146670911564),(21,128450877253388956818538501),(22,515044718680813029445344657553),(26,544755279439118145865691381904),(28,16979255381),(32,59243416400319521383055493),(37,1139547059999326365),(40,125730867955240634914242567),(44,1108012517093875847),(47,3689713644246086500356),(49,74357719596934550942761128),(50,7932847631706153353351),(71,1135043459968409693),(73,9224362949183414952095),(74,10330469431197724491796),(77,626471413061253001856599474333),(81,42706317697550471646345480833531658388),(84,72845898136035275568423069),(86,609123930094064860912965263496),(95,6862963503626974257287),(96,7637807818416556523655),(98,113260906021007),(99,1121527164602957921),(103,76473450290566916352499857),(114,12544200348019135275027),(115,2398355975300804952081),(119,127008962437301),(121,72544072604065286315122820),(123,5071211541165059901782640270147739),(125,968374535534575763),(127,703177750596666467320108105748),(130,16980418723),(131,9335151509363719110844),(137,11363649242107862032389),(138,13023838211936069525533),(139,963887428044636292),(152,983009019136208714960300400665),(155,616563055420211393316076634262),(157,1153060608063275196),(161,10330568516987066195975),(162,626470505776470883335402676381),(163,11437373169107428777991),(164,63475357754257671850197139),(166,1116980129031184516),(167,1116993323170717828),(168,9076883578784056729766),(170,1085493419445756077),(180,338959623252509411973887580961612739166341),(182,2150158270771006118239079124811820),(191,72544072604065286315196585),(193,562193327265861663952377045139369488449555),(198,9224362942036186472595),(199,66195809909387146512580765),(200,968376734893375635),(201,123157516836918),(202,15089945617330784911409),(204,1265541735216627734),(208,250079908047615781915729231880),(211,596749970088787277775604261009),(213,62870636581021727692275848),(216,66800826099900788803485832),(218,5111711971772587458231506138464396),(224,144294180470558627078559607024630735470609),(225,11437445226701668032534),(227,557121078272726585324201902213),(237,307041168638452088749129244700),(239,633883637721715641269385265314),(258,42540427933789897124936761228967723049),(261,8301967182756440096913),(263,136904230830164),(267,869298643609600052),(269,3456759802112509794809503356636015011421011972),(270,767611684168060962188527058950),(271,218259904036963),(273,131951194325124),(274,1107986675685154966),(275,26297272838395678129823769),(278,136355616866513),(281,11363433067675876753413),(285,10773348923201055662084),(286,10773348927599370608644),(293,828761848849604741),(297,810742502202318980),(298,1026915284316102788),(299,1026919682631049348),(302,8523220018653901873302),(305,77380587539282836839481501),(308,3456759802610970293228846808983953707041439748),(309,1459221259950268420),(318,1121523316177625223),(320,819750800968704134),(321,1035923583082487942),(322,1035927981531652230),(325,72544072541023137936367782),(327,131957436063918),(328,12544348966810663755801),(330,160950340949933194365798391828),(334,702645111263600673),(345,517249969179165334112849705612287899344955),(346,18611342099260499994968268333807779889),(347,1474612),(349,210014103363639),(351,11806425149670160539665),(353,117659958779958),(355,102266259734690),(357,96725429056282854917668884),(363,1117010917370028062),(367,9445872513900143747292),(372,1085469776657268881),(374,2072663),(381,1396146124410445839),(382,1720442132025958439),(384,75262384563062547856744601),(387,4868293345967529398097962876371080),(394,72845418439608621499465887),(400,4612100385331395133472),(402,19647332235236435579535368),(413,139101174472756),(425,4169401060404111065105),(427,16644841556),(441,71333560125763489279221905),(444,1866130252360779871084523250941964),(445,11363757328498919055401),(450,1139537714687279268),(455,846777897163456660),(460,633901773084911521688450408616),(463,7637672709877039988872),(478,855785096552431766),(482,2892057),(493,1711436586065436741),(495,1843284),(497,3449141),(499,76473819441644813566705826),(502,139103724937379),(504,1396149423549374486),(505,923325345322639495),(507,122113314206249757130006560),(509,126035017979635242799349786),(511,10330469437794794242065),(512,8449626698792509481108),(513,1026943871617998944),(514,127008962273404),(515,140754199961781),(516,9076897086833086128283),(517,55314702657001202174312593),(537,307041168527758110209454997532),(538,1121502420825669684),(539,77378373727300121617735825),(540,5050916736745661407739859515645977),(543,5192923329041194458282832027730077),(546,567034875710985569766638608532),(548,1888220852283769970406261829399001818418432583512772485145),(554,9335151509363181977757),(555,1121523316177797284),(559,381133864946563473257242248670869387993113),(562,136903425523796),(564,14227791956),(567,58337386136381010359820311),(569,869295894495002769),(572,1099010815733571789),(574,8449478085502700003490),(579,1842008532686258180),(580,1031444175261311141),(583,1139536613564719249),(584,127001042673703),(594,15237402456538739040278),(599,16980549732),(607,32040223973969267557703684),(608,32040297760945562395926534),(609,32039670540121858879045636),(610,224307217989731),(611,887298196832829572),(612,896305396087570564),(613,950348591616016516),(614,124804368744580),(617,9445746396065931976861),(619,3763487110844574400551),(621,8707854109071897763973),(622,63143441561286480012960423494999318650),(624,1026937276964839556),(627,33854018585804027250196524),(628,981902929958592674),(630,1085481322804486279),(635,1040455773166428295),(636,1153054011261837488),(637,596759038729724023150615118005),(646,15053020595190753755202),(648,923326993851793540),(650,69822587363726335031976072),(651,932334193106534532),(653,3763487110841554223108),(654,986377388634980484),(655,6937351691901245574964989965533191),(656,1121499673590669445),(659,1724912745834659862),(666,8892366584155462828206),(671,68916594074378699415814276),(673,66800826302577616448790670),(674,138554573168781),(675,76472859940697968619978892),(679,519971729593174812451925006650796918915116),(680,9187442420738211446838),(681,9445818463007295275182),(684,4665484110048072876624641868832904),(692,9445746396615620690065),(693,871611341558262914637088686096),(698,76473745654668521815572648),(703,16710819924),(705,72845344589573134576918664),(716,123159664902240),(718,76171329727819428086251719),(719,16912449623),(720,41875732781496597018722297416554807464),(722,5132066193082557301217158006808726),(723,633900564638585650286750335133),(726,309521885785468468857410125844),(731,125359158239381),(732,1153060607123431581),(734,767597181818255693534821015602),(737,9445818447611515347106),(753,136355548815401),(755,1837528577592639554),(756,186923084324884),(758,73753182891143742128226472),(759,1031424932129742981),(760,9224385467181551575197),(764,136354743591015),(768,12987070831176427241489),(772,16643784788),(775,16644743255),(776,9445872508951535780027),(777,1139534415615606868),(780,1121528811319795872),(781,123159530102868),(784,7932964725840985636894),(786,1135030266232471759),(787,240186060320440743421431431188),(788,1135030266232471708),(789,495449840583925815),(792,6247705145133938837241673724141572),(796,1589788262325731348),(799,1139547610426122409),(806,7870337527507329603326250598998020),(810,222108194734179),(813,74357940935341591244529842),(815,9445818460257039810735),(816,4612100396326712680473),(819,6896281736338326593711902633959430),(820,1966243),(822,129757741613220),(824,139103590449315),(825,1823994134176776196),(827,5132053817308941951305837886832797),(832,10330415394599735599109),(833,626466878998967003452074614941),(836,130857387475110),(838,14021056788617746849869),(847,74357940746170613403664532),(850,1135037413527748780),(851,131957435981998),(852,7637807818416556523665),(855,139103255035991),(856,279807395833728110513388732462),(860,2535571103425283869838850331721774),(861,13429734148748914294828),(862,307042076661112988414421516332),(868,609124836751527081486377599138),(869,1121523313090568342),(872,71637267356225689452093606),(873,1080994217999327404),(874,1135039063399170220),(875,131407076188334),(880,33551491928950896100589612),(882,1040432680804884615),(887,1080995317578129614),(888,105016045478050),(889,131957436039342),(890,131407076245678),(892,15034130528),(901,53175367506875337320618076055888175129),(902,633898146602478980841933709448),(908,33853944789819434383802372),(909,1387141674538803220),(911,69822218352273219801628804),(915,63777921358654241313570964),(933,1878101112252096594),(934,1085494519158710445),(935,1139536614974136484),(939,75264524642103917297320087),(945,11806425149669824995345),(948,1720513053948624943),(952,4612122914324513988633),(956,138555311210682),(962,1711436585126035516),(963,4612172453921891459101),(964,7707625167041847724932197085708316),(965,1040432131384615062),(966,16712073328),(967,9482766002593493065876),(968,2292162368747832821461460438949908),(969,14905446628856040898589),(973,1153060608197492941),(976,1153060608667254972),(978,11363577188362718978073),(979,14905446626656480772125),(980,348490686990447881973653780134568473649309),(998,1751936540138848260),(999,62870636653085369849487502),(1000,1769950938648330244),(1001,2793793),(1002,15385147558008749203476),(1003,124824616366432827151122451),(1004,1139543211976663185),(1005,1751958533056086060),(1006,10330424401798990340103),(1007,76473634987712128990503090),(1008,636377351706831180216216756393),(1009,1873533183275270176),(1010,29318849450111458238210070),(1011,1769972931565568044),(1012,72845455256526777952116878),(1013,9445602263833815408807),(1014,3547445),(1015,5192923329948073398537975430963357),(1016,117659019255848),(1017,124825649438156246720233486),(1018,19948751844240868136501252),(1019,7342659926432953974919),(1020,3318025),(1021,1000352269719303060980098236441),(1022,1878069770868924493),(1023,3318029),(1024,3350797),(1026,3137857),(1027,3350799),(1029,3481873),(1030,3547409),(1031,128452426897000134244352014),(1032,14352044320389790793794),(1033,102770058298488782395449373),(1034,3318039),(1035,3350807),(1038,1585320401323024416),(1040,3514649),(1041,3547417),(1042,3219739),(1045,3318043),(1046,3350811),(1048,3416349),(1050,3514653),(1051,3547421),(1054,869283245211705372),(1055,3252517),(1058,116558836457556),(1061,63475173286816934754680979),(1062,1445708812874547232),(1064,3547433),(1065,14499618272979467206722),(1066,14794766178158820032578),(1067,3449113),(1068,14942340130748496445506),(1069,2629913),(1070,1842030525603495980),(1071,80273342496881),(1072,1121500773102297223),(1073,1878068121400131634),(1078,29319845686888028522807328),(1079,1531274456545517588),(1082,477898356109140476696028389518),(1083,1026904284836732952),(1085,3137847),(1086,122113314174702019414401056),(1088,3547447),(1089,626464157218677831915835392145),(1090,11437445232199360462895),(1091,14942159966420623998980),(1093,954843394345042004),(1099,3547457),(1100,1396146124611772457),(1101,3689691126247949647876),(1102,3219781),(1103,3252551),(1104,1026943867926929504),(1105,1824012829767278596),(1106,3252585),(1107,9335178533710127866013),(1108,15369674915),(1109,864771401797632064),(1110,819750800968704151),(1111,1134987379439861884),(1112,68010157743385838343037070),(1113,562996686222671901),(1114,963850593599782998),(1115,75264155684695099590377606),(1116,684627416702812184),(1117,277330608654923736974124138512),(1120,37781330218939061262123040),(1121,14020088513050473963612),(1123,1445673074249875476),(1125,3383639),(1127,3449175),(1128,62870046294216368882516103),(1129,3514711),(1131,119688268305299409180672066),(1132,1008886589873487968),(1135,14020088513050473570349),(1137,3514721),(1138,68915892985504014513070249),(1140,1040432681274695830),(1141,37783101318059662709923844),(1142,69822587354720235020370070),(1143,7674638256168252850309),(1144,11806208974138261053457),(1145,3481957),(1146,1139543212379906212),(1148,4422080338314117699579800034803847),(1153,42705668583689965552067585973433802888),(1154,51177427936563469212387987540404125700),(1155,940911810001611834206425399388),(1156,950363987329343654),(1157,77380403125884197774164143),(1158,3481969),(1159,77380144655278989490167977),(1161,4612100396326377136148),(1162,604183654732200676539210301577),(1163,136354073264332),(1164,1040455772025577641),(1165,633898145016036472503902929055),(1166,1950113068638199830),(1167,9002880402216092803241),(1169,11806208974137992618001),(1170,626471413245598849251845357727),(1174,72845455265533977341075592),(1175,9187518980837935956118),(1181,702640713217089569),(1182,711647910324084761),(1183,9002835366219214913669),(1184,725166955476254736),(1185,1139547611097211063),(1194,1335320),(1196,1040445326530781329),(1198,1085498367181070512),(1199,2398315440155648008200),(1205,42540427918933106049779630492586836124),(1206,9445872508951536099516),(1209,869283245211238428),(1210,84628017354219986402648089),(1215,1121526064957112516),(1217,76473007717332334281031812),(1218,1265632997030903828),(1219,4650222659586080175621638772194707298239266894),(1220,19647332181191590783664148),(1224,19647332181193240051105812),(1228,9002857885867424759941),(1230,1139547611097129129),(1232,19647332235236435579551764),(1234,869296994543485073),(1235,7932969247040450379935),(1236,9335083925129450070164),(1237,636375536251859229494211821730),(1239,9298289548613519884462),(1240,828757450534731909),(1245,125909249466501),(1246,1391626030229389320),(1247,74357461319984127709347991),(1250,1153058410314768553),(1251,1535796200598241372),(1252,37783433323410446352719904),(1253,1103502869683200157),(1254,77380587593330982384902301),(1255,77380587638373577205080233),(1256,125358687682657),(1257,26296424243129542303227924),(1258,1035945569623392297),(1259,136905304703063),(1260,11363649242107861958661),(1265,604187283243869638887063494790),(1268,1040449724711485590),(1272,1787965337157812228),(1274,855771350710730775),(1277,1157562001754161216),(1278,3579051200253008257049),(1280,27808430103891370167156756),(1282,27808430103891370167140360),(1283,3579051193653321211912),(1284,633901773785977887723682726069),(1285,15384967400829514850324),(1287,136349240836228),(1288,139103590695117),(1292,9335034403677772824780),(1300,309521885785499995704404844612),(1307,36558191927280464109599749622318907532),(1311,9335137994714264338594),(1312,1040435979809628329),(1317,1139543212245663908),(1319,15385147574503235821645),(1323,9076653869361651949718),(1324,6936804533563372576901),(1325,6383316631413488566420),(1326,12544240884268098854917),(1327,14647012062339038109700),(1328,125355601207437),(1329,11363577188362450542617),(1330,3383607),(1331,1108018014988132518),(1332,1265545583842967574),(1333,18740379584583234373206036),(1334,25691961310803128658108438),(1335,3416445),(1336,37783433305410893599178784),(1337,26297272838396777641328665),(1338,131401304367238),(1339,130857387319462),(1340,84628386433217747979804692),(1341,1139543212245655728),(1342,7121289990348714803263),(1343,136901412184118),(1344,1396149973036736534),(1345,1531274456680013844),(1346,3383679),(1347,56826191963905616159858828),(1348,11363757328498918924313),(1349,869298644079460514),(1350,16443154556),(1351,77380587629366377950445736),(1352,9335137974922786513058),(1353,869299742987010207),(1354,1108018014988288207),(1355,1000352269719158940293994381341),(1356,786456),(1357,1116981224716894238),(1358,2531613),(1359,1866112920293351043608965686657036),(1360,1157563657733275761),(1361,1270046982769172498),(1362,123314603042287727034376258),(1363,1860053722890649650),(1364,10268442710),(1365,12987016787980898795549),(1366,3416405),(1367,14020088513050138124341),(1368,75264044833085625088704680),(1369,7932969247590541836447),(1370,1878030185027371028),(1371,1927609368179343420),(1372,3449173),(1373,1866192158128120523177374324523020),(1374,25692699239112873404039188),(1375,29319845709414273399390228),(1376,210015110414398),(1377,19647332212727234408218646),(1378,37783101291024319976439840),(1379,4501500985682430394400),(1380,2629943),(1381,105015844151461),(1382,1112492474403037332),(1383,869296994543542434),(1384,1441187618577842208),(1385,123159664984104),(1386,1441187618040913952),(1387,11363577185613537116185),(1388,1040432680335081607),(1389,9445872508951536042172),(1390,1153060608666992819),(1391,4949474988139360190908788021829652),(1392,435580207154399965940830382033066233430045),(1393,262470492037476332793191841836),(1394,16980549684),(1395,9002857885867424587923),(1396,968383332164452484),(1397,117661972045908),(1398,117657945514008),(1399,1099005318040723589),(1400,8701401335782853755795872046882841),(1401,240186059803931909357631078412),(1402,117658213949468),(1403,9003042556543501901988),(1404,16644751457),(1405,9076653869361651695763),(1406,9445872513898734067869),(1407,1071983718196240519),(1408,2535581007851886648684505389809719),(1409,9187577559520539762857),(1410,3416373),(1411,1153060607593439420),(1412,262463237633895815541051154436),(1413,19647258394216945212899348),(1414,2793781),(1415,14362550358),(1416,1253462),(1417,1071983718196240553),(1418,7637744768021773295752),(1419,9445746396615687790737),(1420,1085494518957400239),(1421,11806425149670160670752),(1422,3514709),(1423,136899399000088),(1424,114860497212360430753120276),(1425,9187564022331767816328),(1426,101166412488840),(1427,1153060607593250925),(1428,842273746303737998),(1429,1139531116677685405),(1430,1819512527466643500),(1431,141304224686144),(1432,9445818463005819134127),(1433,1121499673590669476),(1434,277330607474187983474303238160),(1435,703187724824897537175839735820),(1436,7932928714644005372054),(1437,968375085894385718),(1438,77380144857937673180225672),(1439,8892199939422498898056),(1440,3023129),(1441,2398346975799809458208),(1442,3121461),(1443,4612122896731656658969),(1444,1391681012522254396),(1445,11806353092076122857501),(1446,2398346975800010735636),(1447,1711436584387518493),(1448,68725181423645),(1449,37782326446705681499455508),(1450,6494006103054195196039),(1451,208915598639164),(1452,1711436585125814325),(1453,1396151622304153638),(1454,2398324455052759318560),(1455,7121289990348647751840),(1456,309519165960660268824102510624),(1457,2398355975300804935697),(1458,6383334645262242160775),(1459,74357940935341589365407891),(1460,841892317581220102634742194196),(1461,711652310518341665),(1462,1711498158918287452),(1463,76171329727819428086251716),(1464,1139514621721690274),(1465,136354744041575),(1466,77378373727310567179542673),(1467,176479804440638),(1468,1121496924677243028),(1469,544751954487240799467821211788),(1470,633900564638779330363789836456),(1471,12544348967910376710169),(1472,1396149973036736550),(1473,1139514621251829917),(1474,968373436358566035),(1475,4612068869480053448724),(1476,609140250592629665003423842452),(1477,36876296074709370749034521),(1478,72846082535910472508784797),(1479,1085494519158989007),(1480,3121495),(1481,4612077878328240087065),(1482,76473745681695617137934504),(1483,138555311210687),(1484,75262384554053699334561942),(1485,1711436585461653596),(1486,1396151622304178214),(1487,1080963426908545158),(1488,37782510914157413711216669),(1489,5699666615675685070290609437483033),(1490,1400670067352027156),(1491,4612100385331260874784),(1492,4612235510912603635741),(1493,19647332235247982129446932),(1494,4612068869479248314397),(1495,105565935476894),(1496,37783433354935644885319712),(1497,15034138782),(1498,8892344074404401520797),(1499,1121523316177813670),(1500,77380550699847784177729740),(1501,963857191877664901),(1502,1445724208050831420),(1503,37783433354935644281241632),(1504,7010605009111549714582),(1505,940937193163791765516623454228),(1506,136903559659604),(1507,26297162157928486757777430),(1508,136901412159542),(1509,14020088513050473668653),(1510,8264843959344669401113),(1511,16710983766),(1512,1824016129711505474),(1513,77378373727307818400473245),(1514,1531305793096949828),(1515,9002857885867559002276),(1516,981902380739747991),(1517,9298023809294114586780),(1518,77378373745326614956466321),(1519,1117010917370028164),(1520,117660629868608),(1521,10330613552982870114321),(1522,73751264213558706180432020),(1523,14362591329),(1524,7896062232149351317601),(1525,869298643609600157),(1526,1116998822943662096),(1527,13429734148748914294845),(1528,131957436039359),(1529,77380144655278989489987729),(1530,1032517256845904827934420205637),(1531,8449437548707872874653),(1532,616568497025452864129841119367),(1533,9187347844052699832470),(1534,13023838211936405069853),(1535,212945636025492529259076435972),(1536,1783483730447679532),(1537,37783433354950489835978772),(1538,15200680126069894455316),(1539,1071983720276615343),(1540,14610298737421724516418),(1541,633883637574137181230851162269),(1542,1711436585461653564),(1543,851279847053607069),(1544,4612194975767178092576),(1545,1711436584052219964),(1546,3137817),(1547,102770058275970783923052564),(1548,136905304703000),(1549,1391629878721413128),(1550,76473450290564718738555040),(1551,9002839869819446468756),(1552,11363577184513824161817),(1553,3136194219649335025689),(1554,9076626847213795401751),(1555,8523224525002509566087),(1556,3579051186508106293273),(1557,1121500773102297238),(1558,136905304703060),(1559,10330559516384881221654),(1560,1396149973036507155),(1561,8523224525002509770911),(1562,75564874335441879278280861),(1563,864776896871931929),(1564,18740379517029239962648584),(1565,58337017206038325001142422),(1566,1265558230038773780),(1567,7010483411371720622227),(1568,1878051627853299732),(1569,1035951067181613097),(1570,846777897163235461),(1571,64986515087325502857519249),(1572,876630),(1573,118854636663162253121731854344),(1574,9445872513900143747260),(1575,517249969381994377072934743620515988398126),(1576,27808430166941764950343700),(1578,37783433354950489835978820),(1579,1022420481855627428),(1580,1022418282630906004),(1581,69822587350213886613987490),(1582,127008962699430),(1583,9003042556542897758381),(1584,6896281739058667973788144228270086),(1585,9445818459157528420528),(1586,8301827554674377605256),(1587,16644292695),(1588,7010550965916021211281),(1589,8892199926227688104071),(1590,1135012671898640540),(1591,8449437547608159715461),(1592,9076874545743393079471),(1593,9076626847213997645974),(1594,563003284097785885),(1595,8523251547150365376687),(1596,8523251547150365401238),(1597,7010550969764379091094),(1598,6789226074074929946774),(1599,72846082459336082153635976),(1600,66497856797758229383905413),(1601,8855301943827497287845),(1602,609140250887782074883392061588),(1603,1071970524056510609),(1604,633893309312739995191319216287),(1605,954848893111279751),(1606,815235655193903188),(1607,1099010815599329485),(1608,1139516821281816738),(1609,1153054011194450085),(1610,136354877808681),(1611,1121527164602982598),(1612,2150098843603716459575852614696964),(1613,12544348973407935283220),(1614,9261364533069014925476),(1615,9150553440594841485342),(1616,136354743590953),(1617,1531277205727518788),(1618,1139528367697231896),(1619,1080994217999442092),(1620,1396161518378606614),(1621,1026918033095172228),(1622,1783483733065171010),(1623,62870636635070971340005509),(1624,1720545485649223727),(1625,9482761497890326970464),(1626,7674638256169058181253),(1627,62569032400989367489888392),(1628,53199119357155448965939336),(1630,9076667383459068944534),(1631,12987016787981436035104),(1632,1396146124611641369),(1633,12987070831176964505632),(1634,32038858784290777862602780),(1635,8855419053362740609158),(1636,1711436584052031547),(1637,1711436584052023325),(1638,703177750449056501326776868884),(1639,1117010915759415428),(1640,210014908588079),(1641,6896281739058667973788143892611076),(1642,5030641754480161663230886806749332),(1643,9002880406064719110292),(1644,1396146124343336982),(1645,136905304703062),(1646,10330559509787811454981),(1647,77380587498732848476881044),(1648,130857387704535),(1649,9039760383413524357277),(1650,1441220604597854240),(1651,108312969494662),(1652,131404995559591),(1653,123155772006428),(1654,18135842874288826065534996),(1655,9113547359708362563741),(1656,7932955736241568268447),(1657,57430433512784046031290513),(1658,37781330218940160975044630),(1659,11437229051169768464409),(1660,4624914339080907636745215457599633),(1661,72845418376549429549342860),(1662,8892371093253319286929),(1663,20771479621279251839931340023090495532),(1664,136348636086288),(1665,2271899778577775274351287710793772),(1666,81304430810679363213336642),(1667,76471568700152851159310493),(1668,14905446628855839596585),(1669,596755108134178589692453453983),(1670,73751411801025943365296276),(1671,981902380337037398),(1672,74961075454362628134158481),(1673,309519165997544756919495245870),(1674,604183654732200676539210301572),(1675,208919893876828),(1676,11843318662559812943920),(1677,16644759636),(1678,12986944723789791100945),(1679,56826302738945650591973523),(1680,1085473625552068770),(1682,1130504673687797908),(1683,14094753691269427855407),(1684,3914970574576477838236887830208667),(1685,1153058410314866869),(1686,2398346975800010866710),(1687,1715907196182986784),(1688,74357461319984127709347974),(1689,9335178527112722612397),(1690,255035295425001063863829135382),(1691,15384998935374231478297),(1692,1139528367697362984),(1693,72845455265533977341075596),(1694,64382089111547529435299997),(1695,1153058410180960440),(1696,1099008066954502308),(1697,1121526065091354820),(1698,1121523316177084485),(1699,52896666541324006669254792),(1700,9187519006128649724039),(1701,1139547611433148600),(1702,609136019573626447386241253544),(1703,1121527164602982497),(1704,477902286077402023408285507729),(1705,1035925232349929606),(1706,1153054011597529264),(1707,8449437547608159789189),(1708,12617964804669589348377),(1709,1387141674270367764),(1710,1396151622304153622),(1711,15385147561308760498229),(1712,1400688210166300722),(1713,3579051193653321211926),(1714,12987070831176628543513),(1715,2535603285633736633878457295749140),(1716,1153045214430224529),(1717,10330613566177009647636),(1718,11806208971389683367967),(1719,9445872508950931841197),(1720,12544222866020157857817),(1721,67),(1722,1103486374659940518),(1723,15101247574),(1724,1139543210634780829),(1725,15101231188),(1726,37782068102217756999680029),(1727,4612068860134003310621),(1728,1080947480365178904),(1729,2072801),(1730,130857387729111),(1731,26297272815874931079487513),(1732,75264081897717705106325636),(1733,13023815693936053395461),(1734,9187347846801680384133),(1735,309517049565640635083299201070),(1736,36875853429412795251048468),(1737,9187347846801680384148),(1738,1400686560898859058),(1739,11843246591219194896409),(1740,37781330218942360132517910),(1741,32071438946930506450836585105069342852),(1742,8892109854234201129096),(1743,9335137994716411764893),(1744,9076766473646993825927),(1745,15348127941031868137489),(1746,16710893635),(1747,56497869158021764166160151371535556628),(1748,1153054011731288209),(1749,8301958157414907936913),(1750,3689659573012676001796),(1751,9334921801041160978591),(1752,1878034033519509524),(1753,130857387614374),(1754,1396151622304178198),(1755,11437373174605322559513),(1756,15680241429891399680048),(1757,1153054009650970799),(1758,9334921798841399500947),(1759,56826647007790112698964401251512688646),(1760,56497869158019043824780075127055523860),(1761,11806353092076257116189),(1762,68916594074382001775902852),(1763,37782141979249549630447638),(1764,138555176222807),(1765,9187518980837935972488),(1766,1040457420286337199),(1767,1139528367697477686),(1768,7932955736241568268438),(1769,8523224525002509721750),(1770,11806479192865823432752),(1771,8449437548707872800916),(1772,98967322140813),(1773,633893309312767021187264168093),(1774,9002857885317668872340),(1775,1139547611097522360),(1776,74357719596914759800504470),(1777,96718677692073663508422681),(1778,84628017489329076144701465),(1779,7895918115861831000198),(1780,1121531563320287413),(1781,131957436039345),(1782,1116972981131706408),(1783,8523251547150365376678),(1784,262470492037476332793527459884),(1785,887308094182588581),(1786,123314344747336099095494722),(1787,123615801299356177391607829),(1788,711647912471830561),(1789,114859759342613973703311405),(1790,73751596254952032952402068),(1791,68916667739741308687400985),(1792,6789122479188201341073),(1793,1139547611432755381),(1794,9187518980838741319813),(1795,118207298977924),(1796,68916667681155480130322457),(1797,8264852992934283845665),(1798,131957435982001),(1799,549495783079452719),(1800,1400686561704026167),(1801,1130538760830238870),(1802,4949474988139360298996830359486549),(1803,462804790350093481308189430282135533568004),(1805,1108003719927611415),(1806,14905446628856040955950),(1807,10330415388002196004872),(1808,1153058410315161784),(1809,131957302001805),(1810,1153058410180567209),(1811,1139511872942481555),(1812,15503482966),(1814,633901773896662856317873365173),(1816,9445872508950126370961),(1817,343045504566643914208291560309722291871899),(1818,1013406683718885509),(1819,25692699239116721896062996),(1820,9187564042126802657476),(1821,123158187925568),(1822,1121476580557750358),(1823,3457034751261902909926668778704163414525231110),(1824,1153060607526084765),(1825,136902083264576),(1826,136902083354688),(1827,1540278906014343187),(1828,1153054010859290784),(1829,14942245541958624911366),(1830,1396163716931960851),(1831,15385147574503101579341),(1832,9076879075184429613254),(1833,9445818456958303469725),(1834,14020088513049064382509),(1836,32039744295566358048260140),(1837,56825896815999337094086801),(1838,252559716987521837668862312452),(1839,262463237744553761983627837444),(1840,1012719580079057849254460727304),(1841,76171514195260165181767876),(1842,210469454010749894714980565017),(1843,8412679160296561352741),(1844,72846488530926476014780590),(1845,117107787350148),(1846,262470492037476332790507159556),(1847,1031437027898433672),(1848,9445872508951535943856),(1849,41875631369448579203028976807133380773),(1850,9076879075184429351078),(1851,11363649242107862130708),(1852,828759099802173573),(1853,8744747577974843482260),(1854,9076622342514455814294),(1855,1062975419295572101),(1856,1031427681043259561),(1857,14499438108649850052614),(1858,11437373172956055117849),(1859,1071983720276615337),(1860,7674566198024459092103),(1861,1121528813735911607),(1862,9076838533990616129671),(1863,891410524169014998250637664297),(1864,1720443784716410942),(1865,7748182557097167792182494637686815),(1866,77378373727303970311102609),(1867,123155503570968),(1868,42041906573284951457934968668837871772),(1869,7932969247039175237786),(1870,15089914069593136472110),(1871,8117414157133615939717),(1872,1900524953319499691610939065681275752275786290126536212498),(1873,77378373727303970109776029),(1874,2150190453584401461496005454520324),(1875,4612122914324849532953),(1876,609124836788429574634028155030),(1877,11806353092076257017881),(1878,1711436585126027349),(1879,11437445242095434915881),(1880,1112492474403037348),(1881,8215069155850231684807248299835396),(1882,37783101291024319976538160),(1883,1396149973305188390),(1884,477901681466873220910678278303),(1885,11363757328497979400217),(1886,983009018435182895615164186628),(1887,462799306878925532512718438117670727499780),(1888,14020088513050138288205),(1889,28317988185936561297284965195761011038804464836626),(1890,15089828501747556081668),(1891,517249969098023311461261407400700556984364),(1892,9076653868811761819798),(1893,1153045214430232721),(1894,262474118076930293647676858374),(1895,1819512527936544812),(1896,10330568516986596392967),(1897,96717644530288697423503385),(1898,8296352310013454361379438493581316),(1899,32040113230447832239292460),(1900,53171270006997961640416655698829844512),(1901,1153054009516753069),(1902,14020088513049668362285),(1903,12544240884268099321933),(1904,1711436585125814331),(1905,633883637795466583818462560413),(1906,1720442135247331383),(1907,74357940935338842264133787),(1908,477898356109135971996419629198),(1909,1837526927922528322),(1910,11363649248705133256724),(1911,8376937254509023636203131195768838),(1912,8264952076524132671509),(1913,4612077878327770497053),(1915,132506654990502),(1917,11363487112520941248532),(1918,77380440032886441267478624),(1919,1139543212245418148),(1920,9961593115210722435078),(1921,3062407236757427003399),(1922,9187446928742395822239),(1923,8080529676185585819790),(1924,77380144655275689210273949),(1925,98530332310453589293457414),(1926,604182446138422438739300499484),(1927,7010591510957521100935),(1928,14905446628856175190060),(1929,1153058409308528824),(1930,1035947774888738918),(1932,58337681405931764137042065),(1933,8523251547150365376681),(1934,1040445877025013896),(1935,1153054011127603376),(1936,1085468676608802961),(1937,1040457421158785193),(1938,1085469776657326242),(1939,6420241645857945133211),(1940,29319845686869884097708052),(1941,860288145685758111),(1942,968389381894627487),(1943,1099004218327728261),(1944,1121523316177870983),(1945,6678405983748827086872),(1946,56497869158021764350659121154313363476),(1947,56497869158021764350627566819662307348),(1948,869299743725289634),(1949,76473782561672966346342588),(1950,63472868126256626652379754119018430508),(1951,968375087236694163),(1952,7010591510957722427527),(1953,6267574085787558647063809985314860),(1954,954846144130785364),(1955,1139548706112372898),(1956,472950223541155074972583215240),(1957,66497856833787026402918545),(1958,7895909108658213396501),(1959,8264965591174996852832),(1960,15089819494548301324294),(1961,1720442135448633391),(1962,6789226074075533926550),(1963,11363685274753373192237),(1964,9335137992517053178016),(1965,127008761110663),(1966,453138648998012049449500778646),(1967,139104865665236),(1968,8523427186985741443222),(1969,9298289548613520146631),(1970,69217939977471082215030897),(1971,515039277629059442638784151688),(1972,7010605009111549714574),(1973,626470504780333200254396809376),(1974,4462608015390717002396293422858385),(1975,1116993323573371012),(1976,10330559509787341668357),(1977,1116978479696093205),(1978,63144820938417279697267733924419911684),(1979,131957435982015),(1980,138555176960124),(1981,10330613552982870097937),(1982,9187577559522687246505),(1983,16913473660),(1984,1117016417478754461),(1985,1117016417277452433),(1986,1843224),(1987,75264155536068065348624546),(1988,227806659927573427674333478929),(1989,76473413595259146729783453),(1990,1031425481550143621),(1991,1116971878934913049),(1992,74961075454363176883257360),(1993,16913186940),(1994,6308091860250353609142682482032660),(1995,633883637721679606424112726175),(1996,16912687228),(1997,9335083926778918805640),(1998,14362001432),(1999,106390084249001693230407705),(2000,6789190041979778637960),(2001,55617266207344130883035289),(2002,277330609097686127139799711784),(2003,517249969381982002508503476739809894318124),(2004,37782068102216657152507933),(2005,9335178530961013309619),(2008,4868370109131773383393844093059204),(2011,9482711948402848243847),(2012,1927609368179474524),(2013,309514329408786528776199782420),(2014,7010483411371720597646),(2015,1013431426018943123),(2018,1117023562760503398),(2021,1117001570380013670),(2023,17614299400537759427590288122937810964),(2025,9150301219222755262596),(2030,609126650177158998776142250116),(2034,63473111525080226932717212668506071084),(2035,2535563671855448907461402672087084),(2036,12987016787981905371153),(2038,11400650834240671752221),(2040,227807264501402406704774324244),(2041,1153058409173934249),(2043,8523413676736950698153),(2046,136901412257846),(2049,11806425167262682431505),(2052,837766848812695697),(2053,16644833367),(2057,9335137994716412084388),(2062,1121523316176773159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695797 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c541a88589120d 0x24ac7bd85a9128e 0x21cc3f68821163a 0x18bc4db85510892) (w 0x18643de848b0bfa 0x251a224c1111ae6 0x33047bd898d019e 0x21ac4398a651042)) (q (w 0x44451f8e6715ae 0x251a25ec039133e 0x3dec097898d18d2 0x7b44108c2f1846) (w 0x112c1be897b10e6 0x12f4206849d1922 0xe469c835d133e 0x4442248f931b9e))) (q (q (w 0x10e457583d30c32 0x10d43c685e10bb2 0x1ca439187a88873 0x10e62e784388893) (w 0x2a4c24086c30aa5 0x297c656449d893e 0x178421c8b1e893f 0x25f47f68eba8873)) (q (w 0x8c451085a70b1e 0x173c4d18a151372 0x17642ed8a3d1462 0x18643de89431d16) (w 0x1e3421c8a991ffa 0x3843e845a7886a 0x31ac65a883911b2 0x25240fe83510b12)))) (q (q (q (w 0x3794768817500e2 0x2eb45d1897d1ee2 0xe42c7898f147a 0x28540a086410222) (w 0x26e42e785d91442 0x169c1ae85db146a 0x2a6424586191ae6 0x7f621a878d0872)) (q (w 0x3302185c30b0509 0x314221ac81914ca 0x12f451044398e3a 0x28946ef85db0952) (w 0x373c69c8a230d22 0x250c2e785a30072 0x17641768a12897b 0x352a25ec5cf097a))) (q (q (w 0x4145ca8a3f0952 0x2632254c375097a 0x164c64c820119ee 0x16a420b822f12f6) (w 0x356c56b8a8906f6 0x20645828aad14ca 0x4441ae8a271036 0x26347bd894086f7)) (q (w 0x17f431a837b1166 0xdee088835d0916 0x163c628860b1079 0x11bc0ec8111097b) (w 0x10ac23b89d28b4f 0x8344bc898b0212 0x169c50a89db042a 0x288223bc1fd0c5e))))) (q (q (q (q (w 0x11dc4ee8a1306f6 0x176c2e78f9315a6 0x12a47458d730bb2 0x2d3c510437b83fa) (w 0x2634100820d12f6 0x1fb4532892b1982 0x284c1ae8c2110d6 0x3e4c23b89dd1cce)) (q (w 0x173c0fe837b0952 0x169e5fd8be688ef 0x163c7dd8619825e 0x2fec0978dc68f1b) (w 0x19040ec898f12e6 0x1e3608881d90f1a 0x3eec40d871d1569 0x18643d4c111185e))) (q (q (w 0x7643c68e671442 0x139e37084e68c33 0x3e4c30c861b1425 0x176c3b385cf0e52) (w 0x1ef423b83d30eb2 0x17641bd81fd0952 0x11bc6e38a1486f7 0x277223bc1d91442)) (q (w 0x24ac31787ed1ab6 0x4242158477169e 0x308c100898c88ef 0x7644ee8a1312f6) (w 0x18bc61189728953 0x804422461983b2 0x12a453f861912f2 0x18bc41e447788ee)))) (q (q (q (w 0x25ec1008be68c33 0x173c2ed86191442 0x1c0c59e86a48c33 0x8622bdc57b0a0e) (w 0x324c25a847308fe 0x1bd428786a505d6 0x65c2a9857b0e22 0x1ef41f285db0c32)) (q (w 0xdd41a688e50ef6 0x1c947fb42199d16 0x11dc71282190af7 0x173c2ec834d0bb6) (w 0x2c8a10cc7bd07ca 0x11de004807b04ae 0x30042ff8091153d 0x289c5098a21128e))) (q (q (w 0xe9c4ba847114be 0x21cc53288210746 0xd74084838310d6 0x12a401c89788c33) (w 0x8a412b801d0c32 0x36a438885071646 0x1fac187840d0896 0x96423b828505e2)) (q (w 0xdd40ec86d10d8e 0x373c31f834d0bb6 0x26743de85d90b9e 0x141c386447787ca) (w 0x141e1a687130aa6 0x18fc28386bf08ed 0x178410c8f931ae6 0xdec1f285cf03fa)))))) (q (q (q (q (q (w 0x2bb454c42198f7a 0x178410c837b8b9e 0x11de2e789628433 0x7641c980fd0979) (w 0x110c6e3897c897b 0xdec317846f097a 0x1d1c20385db03b2 0x1ef47c98d2b0e62)) (q (w 0x176c30d85bb07ba 0x17642ed86af0bb2 0x17840fe8219056e 0x28145fa881a88df) (w 0x251c08580711ef6 0x26341008b7512f6 0x3e4c3b585fd0c6a 0x267c0ec8205000a))) (q (q (w 0x1cb43958a1307ba 0x612102c7bd1a56 0x67436c88290576 0x159441b871110aa) (w 0x2a1449585930abe 0x300c316863314e2 0x1dac2068c050efe 0x251c487810b0bfe)) (q (w 0x2dd4549897b1f26 0x7640df8201124a 0x284c4ff8a27133e 0x247c3558be7069a) (w 0x1cc410289b70a0e 0x101c6958a2113ba 0x11bc2e785d90bb6 0xf743a38d3f06f6)))) (q (q (q (w 0x17843de8219056e 0x336c4eb81fd83fa 0xe4616420583fa 0x99c658880e8433) (w 0xbee23a82fb0dc6 0xe941f882f903b5 0x81452841db874e 0x12f6297871888df)) (q (w 0x17a283c8811951 0x20746d3405f8b26 0xf261e482b68c33 0x1a960b2815d0445) (w 0x1c42357c26d1ae9 0x1c470f46d18dea 0x1c361a38eda8e07 0xef238cc2151ca5))) (q (q (w 0x25e23c6c05700aa 0x28823dcc5fd0c0a 0x13a42e247eb97ce 0x25fc27e8d30901f) (w 0x94c09682e70022 0x4632b87550076 0x1bca40ec5cf13b9 0x156c3e748398f7a)) (q (w 0x20f615c828f0de6 0x2d842a081d90369 0x17b435585450daa 0x22520dac2b7083e) (w 0x3c8a422cb1b15e2 0x126a3f0c6570fc2 0x173c16148b39a32 0x1e92480cffd11cb))))) (q (q (q (q (w 0x387443e47a5881e 0x1c1c7fb487d95aa 0x195c1ea8ff3120f 0x9fc3fb8d48921f) (w 0xdbc4608ce708b6 0x8a407782b706b6 0x23063aa8bf88fef 0x247e0ae815917cd)) (q (w 0xf0422d8b771bc5 0x1fdc46084c7123e 0x25fc335803f0ed6 0x1d0c3aa87010eca) (w 0x7e432b80c70db2 0x2df201fc0ef056e 0x195c06380ef121e 0x23065b380188fef))) (q (q (w 0xb1c46084df098d 0x1d543fb86c30d82 0x31c3738b190e86 0xfc32b8f5b0cae) (w 0x1cfc2cb8aea898f 0x3c163865b0eee 0x350c6c48e390d86 0x2c643a18755098e)) (q (w 0x195c063890f0dce 0x131e07782b71d4e 0x165e4bd81ff1319 0xdb416386c316f9) (w 0x243c58c803f098e 0xfe0778657018e 0x3a9c01f88a91335 0x258201fc0ef056e)))) (q (q (q (w 0xfc58f44c78bc2 0x3c4a01fc5e11efe 0x1b542f6465b8f92 0x156c1d78be88fef) (w 0x3d8427e86f30d16 0x1d5407a80f90b42 0x17641b78657018e 0xfc3e48e251e26)) (q (w 0x3bc3a1848b0c86 0x394428787f681f3 0x1cfc3bc8f63057a 0x31c077875501f2) (w 0x1f24712836f0cae 0x1d0c2458643007e 0x144c2ce8e5081f3 0x3d6c11180f90a32))) (q (q (w 0xfc32b87430eaa 0x3a9c50d40f98b9e 0x1dac5df43af94a6 0xebc4b7451383f2) (w 0x255c0da8950875f 0x122c2fe8ea716a2 0xcac28941b5856e 0x1aac0da8961136a)) (q (w 0x3e4c6a1824f0076 0x173c26f8f2f075e 0x3e42f085d915de 0xadc32b8743007e) (w 0x2d0437f403f81de 0x3e6195856707fe 0x7fc755845f1319 0x24444bd88971046))))))) (q (q (q (q (q (q (w 0x22cc37f841d0836 0x251c0fc832b13fe 0x165a0dac11101f2 0x208c3f6870b0262) (w 0x306a098c9ff112e 0x1c742618c2100d6 0x302409888c90b56 0x6d42b18561097e)) (q (w 0x13fc00785e5060e 0x7424584eb19d2 0x3e44a381f913fe 0x4c636c8a130222) (w 0x142413d85710de5 0x3e44a381310d16 0x34e46528a130222 0x93c01886ab0b9e))) (q (q (w 0x3cbc6a182291bb2 0x1d0c32c875509be 0x284417680c70db2 0x3bc15b8657007e) (w 0x7fc4af897a8263 0x6d606c80db00ce 0x18b455f85330d79 0x6d44a3856701f2)) (q (w 0x1d3c1148dd905b6 0x156c59482c70592 0x974379828f0a92 0x44431a898d02b2) (w 0x329450989ff03f2 0x1b6432b86591a72 0xadc17683ed0ef6 0x133c2e7836f01de)))) (q (q (q (w 0x3bc09889830446 0x195c7ad803f018e 0xf5457780f281f3 0x312466d874301f2) (w 0x1784480803f05da 0x26742ba40f38bb2 0x2404077803f01e6 0x24047458e44807f)) (q (w 0xfc72240f3807e 0x251c0fb87a8807f 0x8a406c862f1426 0xa2c22b8f930a02) (w 0x4bc29e85390a8a 0x23a42f687f7176e 0xae46e6827b0626 0xf4c78987b30e86))) (q (q (w 0x31c2ec80ef056e 0x3d42d340d98cae 0x137c28b836f0e7e 0x173c32b87430eaa) (w 0x1fdc5b782bd135e 0x20e4353850f1a92 0x31c077874301b2 0x1ecc07986690cae)) (q (w 0xfc48083d31e26 0x19a47c3817e818f 0x178457640d987a6 0x31c07cc5cf01eb) (w 0x2404079803f01b2 0x102401d81ba807f 0x151436782c704a6 0x115c5b785a10a82))))) (q (q (q (q (w 0x1a145f584fd1a86 0x195c3a18755180e 0x1ecc745866901de 0x1372063c3d31e26) (w 0xec2df82011722 0x94c271812f1776 0x15043678e7311da 0x1d0c6a1845716de)) (q (w 0x1ecc74586690cae 0xee07783d31e26 0x1cfc4c78bd917f5 0x14641b789af0c82) (w 0x394411182b9057a 0x136427e84df0fee 0x3d6c4be80c70076 0x1d5450a8b510b1e))) (q (q (w 0x1ecc74586570e86 0x5ac24589fb0ed6 0x288407782b71532 0x17641e98f130f7e) (w 0x1c5c6d8403b8b9e 0x2c6c063cbbf111e 0x2aba06cc41f0656 0xdf435580f38e2e)) (q (w 0x8a43f689290cd6 0x16ac71b88c9163a 0x4c620f81110b1e 0xb9c06c81d91eb9) (w 0x350c22b897d0d56 0x285427e8ef116a2 0x19041da898f0bb2 0x28e44f787c91dfa)))) (q (q (q (w 0x1d0c33a85db1372 0x3bc15b803b0cd2 0x1d543438685180e 0x176c51e40d98cae) (w 0x14041838948836b 0x14e45df81d903ea 0x17b43fb86ab0a8a 0x195c3a186a70572)) (q (w 0x28e44dc832b056e 0x93e0da876b13de 0x26bc50a85b10e7d 0x1fdc26782bd0262) (w 0x9ec1d6850f16de 0x3bf4127868b1ca2 0x176c4f789650f92 0x1d0c3aa867501b2))) (q (q (w 0xadc01d81b50cae 0x366480803f01de 0x364127c5db1441 0x196a06cc03f0b9e) (w 0xec06c83d70bbe 0x288206cc901007e 0xbb412742538072 0xfc2e780d904bb)) (q (w 0xa2e077857481b3 0x3bc42e983010b31 0x2abc49587ed0706 0x27bc50a841f0ed6) (w 0x88411485db056e 0x350c22b86ab0d86 0x195c58c803b01de 0x8862ec828b036a)))))) (q (q (q (q (q (w 0x1d0c51081311531 0x176c4f78657142a 0x884267803b0bb2 0x3bc15b828b036a) (w 0xfc48080d90b9e 0x5fc7ad89e28077 0xec1ea8e87121e 0xee3a186571202)) (q (w 0x24643438e0d1fed 0xfe13a83d50eaa 0x2ebc56c81590999 0x3c6c13a89b105b6) (w 0x13844ac40d98e76 0x36479583591776 0x143c13a86691356 0x1cec6388f1b0de6))) (q (q (w 0x316c051825681b3 0x5645d940a38cd2 0x36473c86e5099a 0x17843aa85d904ea) (w 0x173c3658e250bb6 0x28a06cc3d5007e 0xaac07482db060a 0x14040b4871f1b96)) (q (w 0x3c6c06c8b1309e6 0x173c365803f0e76 0x19a471285e10bb6 0x1a1a01fc27507aa) (w 0x1c946ba89191eee 0x9d41ea8755007e 0x28e4638eaa807f 0x64c01fc03b007d)))) (q (q (q (w 0xfda06cc03f103a 0x190c7fe413197a2 0x26ca01fc03f01b2 0x27844f2803f0d2a) (w 0x4dc15b40d98076 0x3ce079837c826f 0x232458e87ed1252 0x2f6c558417f883e)) (q (w 0x2184613815f175e 0x30320c9c367079e 0xe44bd42219256 0x1451c428b92f2) (w 0x101a16dcc191382 0x864529877b0f92 0xeba16dc2db08de 0x27da180c16b0bb2))) (q (q (w 0x28e4180830588de 0x3642ed82db056e 0x306401d803f0432 0x1415b40d999b6) (w 0x4bc0ec8c2e800b 0x173c34a89d08433 0xfc3f8803b01b2 0x163c60142db8b9e)) (q (w 0x107408487908603 0xd6634a89b8860f 0x176c06c82db0805 0x2d6201fc03b007e) (w 0x38dc3f6892b0cba 0x107c54c81110706 0x285401c859f0b1e 0x28c411885cf1442))))) (q (q (q (q (w 0x27ba06cc5d90076 0xfc37b80d903fa 0x7d42d681c081b3 0x28d450189651de2) (w 0x163c20f876b06ea 0x3c8450a89490bc2 0x26740da82750bb2 0x24bc0978a2107aa)) (q (w 0xfc01d8a310b9e 0x3644dc89a313be 0x2c0c1a6857a8383 0x26e41ea81c113de) (w 0x3664ef803f01b2 0x70613a89070d0d 0x2c4c6ee80e91fb9 0x29041b387070de2))) (q (q (w 0x190451042db8f16 0xaac02a84cd02ba 0x3d3c4c781c105b6 0x268c13a8e050f16) (w 0x101c1e787550e8e 0x1c140d5894882bb 0x15402d868916c6 0x2594236827f0326)) (q (w 0x5ec4c788d91fba 0x34547a780fd01d2 0x377c1b389a30076 0x27bc1e787550e8e) (w 0x5744dc84070f7a 0xfc4ef80d9056e 0x28543058d6682f7 0x494094896512fa)))) (q (q (q (w 0x28820c9c0fd0242 0x2d5c0b1860d1cb2 0x11b42358a6f131e 0x280c04a89a11036) (w 0x7060f5812f146a 0x27240e0810b041d 0x25920e0c76b03d6 0x11641f781c10bc2)) (q (w 0x32cc3de89ef12fa 0x26e46ef86f7080e 0xf3c60f840d02ba 0x59a0e0c74706ce) (w 0x9ec61987570bc2 0x10340c981c1181e 0x5ec00580090a42 0x27bc1b389a3025e))) (q (q (w 0x1dac01d8a310f7a 0x377c37b84071966 0x277c06c82b7079e 0x7ac6be400b807e) (w 0x10344b2897d142a 0x148409081250252 0x28540f58d7e82cf 0x46c08e896512fa)) (q (w 0x116c0b388d90232 0x1d5452b8c85184e 0x27bc1b383cf0e8e 0x23647ee8afe82cf) (w 0xd9c4d18d1501d2 0x31dc60781c082f7 0x148420686f10326 0x4bc005870702f6)))))))) (q (q (q (q (q (q (q (w 0x27bc3b5815d02ce 0x101c6ef87bd1966 0xadc3a383cf06ce 0x268c4ef8a3101b2) (w 0xfc37b803b0eaa 0x187430a800e8017 0x2e2ed800a81b3 0x59e40e815d8c5e)) (q (w 0x2c946e5816904ad 0x18427785010686 0x1ca43458ff71ba6 0x9d471285e10e4a) (w 0x101c01d875507aa 0x2f82030c03f02ce 0x8145768aeb1d4e 0x59c20382b70dee))) (q (q (w 0x1d043a28f930016 0x5a62e785e1007e 0x5ee319885d1be9 0x225477d85a915aa) (w 0x206c4108b05155a 0x6840bc871d06be 0x39da0c9c1f90222 0x2254439887d110e)) (q (w 0x1fbc3748de08343 0x1e7c1458b830b86 0x4bc30c85f30bfe 0x208458e88e3185e) (w 0x162471883e70342 0x1bc0358071128e 0x154408881f90326 0x312451189ff1426)))) (q (q (q (w 0xbb46528d39133e 0x1d542ec85cf1f26 0x101c15b800b0076 0x5a469f83d700c2) (w 0x2f12030c167007e 0x34fc00585511d4e 0x101c15b806102d2 0xf5c23b85cf02ce)) (q (w 0x5740b381691a7e 0x173c0ae89ec80c3 0x57601f80610f7a 0x26da0b4cea70009) (w 0x57c0b488b51c0a 0x2f9c509896302b2 0x574005803b0c5e 0x1ebc0b385d91f26))) (q (q (w 0x258a0c9c03f00c2 0x18bc3f88a1302d2 0x1d540c98225125e 0x3e4c0ae800b0076) (w 0x1ebc0b383cf0bb2 0x173c2f0803f00c2 0x2bac75380f48077 0x1ebc00585cf1f26)) (q (w 0xadc0ae803f00c2 0x36fa005c5d90076 0x299446588210a3e 0x21ac43986070bee) (w 0x5040888a630cc2 0xe42cf841f0b1e 0x16f41b2851a8077 0x3b447b88d590a9a))))) (q (q (q (q (w 0x232445f88231196 0x35cc33a8f950b56 0x37a201fc1410b1e 0xccc15240618eaa) (w 0x1c0433540f584e2 0x1260248dbe82bb 0x3b1a0b3c45d1b31 0x1fb4110419391be)) (q (w 0xe8c02680068343 0x1e72003c35d074a 0x1dd415e813b1f16 0x4bc12c89e8809b) (w 0x28520e0cdb5173a 0x2c241d4422184a6 0xe62129cd73074a 0x6f213dc7b307ba))) (q (q (w 0x17841bd427f946e 0xdee57b845685b7 0x313a1ccc4fd176d 0x2a1453783a51ea6) (w 0x124c446888f14ca 0xe8e233876b1ae6 0xeb6305810b1805 0x3dd21e9c4251725)) (q (w 0x248440c88811ee2 0x356425288d5111a 0xf5e2c784670282 0x94a1f3c1eb1b8d) (w 0xcac1d143ed9ee2 0x27b4212897a8747 0x116600a8cc68807 0x117630e8fbf0c2a)))) (q (q (q (w 0x39b222cc01908b1 0xc7c76c445f997e 0x2a1444a82bb1d56 0x119c6b988191042) (w 0x40746ac446f83f2 0x24cc44088cf0752 0x5042338ee5126e 0x24da23bc00b05b6)) (q (w 0x119c77284770a0e 0x11de00582db0282 0x27b21bdc65706f5 0x11da249c9eb0072) (w 0x1f844e244778ed6 0x29ca26ec2b70eaa 0x325c34384e304b2 0x167c23384770db2))) (q (q (w 0x28544f78a210442 0xb6c00587550bb6 0x397a23bc5cf0cae 0x2b5461887dd19ba) (w 0x225c440882319ca 0x3b0a27fc4671ae6 0x18ac49b88811862 0x1dac2c78d731dca)) (q (w 0xbc4140450188ce 0x37ec2608e590086 0x29bc527888d0566 0x9641d4887914ca) (w 0x35cc33a86d90d12 0x18f4233876b0736 0x24da159c4e30c6e 0xacc7728501123a)))))) (q (q (q (q (q (w 0x1a543b5846707ae 0x167c5188a351372 0xb6c510800b0282 0x235c2688a288567) (w 0x1a6c47b88a510a6 0x1f2431e86370dee 0x163c2cf8d730ed6 0x28c41598287138a)) (q (w 0x28d44f78a210442 0x11dc15b87550cea 0xace23285db0b9e 0xaca232c7551389) (w 0x9dc11142b38bb2 0x37f473a8129023a 0x3d45458c570cd2 0xccc12a40f58cd2))) (q (q (w 0x1a1c53b8c571b1a 0x110c2598b5f0612 0x1ab41d6897d12e6 0x18451c83dd0cb2) (w 0x120415c876b0b1e 0x28542cf8641131e 0x16ec16d85d90442 0x11de15982b70eaa)) (q (w 0x1e044be840d15cd 0x23343558a6f075a 0x13f411185bf1a86 0x9f445b89bb09c6) (w 0x11dc518865709ba 0x1841ee87470736 0x1dac2c7800b0282 0x28542cf82b705b6)))) (q (q (q (w 0x16ec2ec82210566 0x11144b981d484fb 0x133c01f80fd0216 0xa3c02c805d0a12) (w 0x18c14088ad0d4e 0x195c26e8e751372 0x19a41ee839b1462 0x19044c78a3500c2)) (q (w 0x17640058221142a 0x1d5415985bb05b6 0x28e2031c27d056e 0x1ccc61a428f86b2) (w 0x39d41c484a3159e 0x2e7c13b8ad90dca 0xeb44be828f17ca 0x9f454580630d5a))) (q (q (w 0x34ac3b58641131e 0x2854110859f0b1e 0xb6c3aa85bb0bb2 0x28e433483dd0e8e) (w 0x18e15b82b300c2 0x18c13ec5cf1441 0x1efc3aa8d2a80c7 0x18e15b82b300c6)) (q (w 0xccc39d80590a29 0x37f46c982230582 0x19a4221812715ce 0xf7403080f5048a) (w 0x353a02cc7550e8e 0x1d1c32b824702ba 0x1d5415b89c500c6 0x25ec63a89ec80c3))))) (q (q (q (q (w 0x18bc03140f5945e 0x17642e78a1302bb 0xb6c2e78dfe851f 0x3d1a159c063056e) (w 0x10143a68e2d0dd2 0xf8415986571a9e 0xe466d8ddf0f5e 0xa3c03182b70ef6)) (q (w 0x108c27f893686b3 0x119c3b58ba70f5a 0x353c03086d9136e 0xb6c0fc800b0bfa) (w 0x18c14783591efe 0x22d2030ca2719b6 0x103452c8ae71f6e 0xf844e28ba701ea))) (q (q (w 0x1d5466d80611bfe 0x17f410282b70e8e 0x2c14783591efe 0x173c16d806303f2) (w 0x5744f6406182ba 0x18610280610b9e 0x1a241998fb11071 0x9dc372807b09e6)) (q (w 0x2b9c02c8a5910be 0x18437b87470886 0x1d5415b89c507c2 0x3d636e8d1280b3) (w 0x824481823f1d71 0x157c23980890696 0x238c7f4864b128e 0x7b431a8929131a)))) (q (q (q (w 0x173c511897b1736 0xf840ae866905b6 0xadc4e287c909ba 0x1bdc03186430eaa) (w 0x18c3dc877b00c2 0xa3c02c87c8851f 0x27142ec80630c86 0x1dec26e8755056e)) (q (w 0x2ada02cc0610dee 0x2c043d6428f95e2 0x35cc49489350efe 0x2aac6e043598ed6) (w 0xd644108b1d11c6 0x18cc316828f0832 0x26dc08581ed0ed6 0x173c5098a2712f6))) (q (q (w 0xb6c2ec80610f72 0x353c36c86590016 0x18c0ae80590566 0x1f7466e84c28713) (w 0x22445378857004e 0x21647888eab111e 0x2382013c1f91ae6 0x32fc2b186b31b72)) (q (w 0x33747a88ebc880b 0xd6223bcd730fba 0x22fc5428b1d0576 0x1b64005806106b3) (w 0x16403182b31a9e 0x101401344dd82ba 0x9e0fc832b1822 0x3f4100844503a9))))))) (q (q (q (q (q (q (w 0x133c31a85af131a 0x2edc4df8e6300ba 0x2b9c11184f31e62 0x9c4f683dd0886) (w 0x173c4dd89b709ba 0xadc3a3839b0eaa 0x1dec03086f70cd2 0x195c32c800b05b6)) (q (w 0x1641598d4f0db2 0x5745e7838900c6 0x10162e789b6804f 0x227437e826b18a9) (w 0x2c41148803052e 0x14422c82ff06f6 0xea40f184e30aae 0x1ac12f87dd1a62))) (q (q (w 0x1d540218001027a 0x1bdc15b87470736 0x353c32b86590016 0x57402c84050566) (w 0x1db42c885e50a16 0x212440d8879004e 0x18416d88dd1fd2 0x43c70b405180c6)) (q (w 0x9ae64d80b18206 0x2cb421784631da5 0x17ac3eb42ff9112 0xbfc33983650266) (w 0xaec00543659ae6 0x1bc015437b8db2 0xbfc3ff809906ca 0x392c114850b1fd2)))) (q (q (q (w 0x19ac267837b05fe 0x1e0c35586b51a86 0x231458e89291d5a 0x24c4028826b117e) (w 0x1d1c6b9888f11ba 0x2c16d8061056e 0xacc6a786570cb2 0x2f3c1c4819700c6)) (q (w 0x142c0ae8059080a 0xae013876d0b22 0x29bc6518d451d59 0x18c013802b155a) (w 0x18cc0ae80590566 0x173c509402780c6 0x17f4013402b8bb2 0x9e031815d0056))) (q (q (w 0xc9c18e86fb1e79 0x32fc3258ad10c66 0x223c6b981f90c5a 0x199a028c93111ba) (w 0x1f7466e8cbf1136 0x299442b88e31862 0x223444888950c66 0x101432c832b15a2)) (q (w 0x2ab423381f90566 0x173c70189ed00a2 0xe45e78755056e 0x18c03080271efe) (w 0x3e8202cc00b05b6 0x297c534409984e2 0x1c746b98cad1b82 0x16bc26886330b52))))) (q (q (q (q (w 0x2645b88d0d01fa 0x2247cd8a2314ba 0x2ab41a9894700b2 0x1d1c3b2805108ce) (w 0x1845e786f70cd2 0x380c4f681f90016 0x3dfc01c8755056e 0xb6c03185cf004e)) (q (w 0x144232805880a3 0x18bc0154051856e 0x146031805100b3 0x18fc3d98f1304f5) (w 0x1442f982b707ba 0x32b423b8df48133 0x1b640fc846f0c66 0x17ec2e78d4f13da))) (q (q (w 0x2f3c01582b3080a 0xb6c0058d730c5e 0x26604c806300a2 0x5767cd85051e45) (w 0x1ccc6f586d30f45 0x13cc11f868b0d12 0x88c13b8ad90dca 0xa2c2288e2714b2)) (q (w 0x1bdc3a387550b9e 0xac2ff85f300c2 0x17640ae805100c6 0x18bc04c82b707c2) (w 0x9e0138f7f00c6 0x1012028c1ed1e6d 0xa6c1cc40618d2a 0x15d435f88f51a86)))) (q (q (q (w 0x18e01383751bbe 0x26340eb821903a5 0x21cc53288211982 0x115c1148ad710d6) (w 0x1bcc5f884fd0626 0x343c3b980f71ca2 0x1d04005839b0eaa 0x353c176802b0bb2)) (q (w 0x18c32b8a1104ba 0x9c1ba82db0b9e 0x32fc2ff8dc08133 0x4bc0ea81d90952) (w 0xe9c4c689ed08b6 0x238c6608b9d1702 0x21cc5328821163a 0x4441ae839b10d6))) (q (q (w 0x263422d89f481ef 0xd746608b81074e 0x17ec38a8fe482bb 0x24dc65185af0b56) (w 0x57443c8881155a 0x1d3c26782c71dce 0x3084168822908ae 0x2edc12c80f714c6)) (q (w 0x1524275855b0dda 0x1b640318cdb0132 0x35cc3aa86571a9e 0x2f3c2ec874106ba) (w 0x267c005802b0222 0xb6c2e7825d05da 0xc6c6004063804e 0x4cc09e8a5f0fea)))))) (q (q (q (q (q (w 0x35ac568840f02f2 0x399c31f89ed03f2 0x308473b89d905a2 0x2c14410888d14c6) (w 0x35cc43c887f14ca 0x288c088800b06ba 0x26616d802705da 0x215c4718df50c31)) (q (w 0x224444a8633155a 0x121c1798ad1111e 0x2d6c618813d1cba 0x27b40fc84671b6a) (w 0x39dc4ec8e670c7e 0xd746b986751842 0xbb4511800b0222 0x3b3207bc2db004e))) (q (q (w 0x5e420d8cb1051a 0x2d6c24a840f15a2 0x5761ae81f908ce 0x27b4102863f00c1) (w 0x44433a813d02ba 0x21ac5428a230016 0x2c1444788731042 0x974031809901ee)) (q (w 0xbb45e7802b0b9e 0x39d2030c2db004e 0x12e419c89a5009a 0x251c3d9844b019e) (w 0x116c4f682590516 0xe9c0ec81ed03ee 0x1846178a811b6a 0x263407b88731042)))) (q (q (q (w 0x97403180991982 0x2f3c01585cf133e 0x2c1ae87550bb2 0xb6c01382ed0e82) (w 0x185c3118458809b 0x18e2078baa80c3 0x3b3204ccea71425 0x5d473b82f9008e)) (q (w 0x220441187ed1502 0x2f1c214841711aa 0x4442c782270b7e 0x28d45188a150282) (w 0x36d2023c35d1442 0x3642067c76b1c22 0xec2c786a30d42 0x16f201dc35d0222))) (q (q (w 0x89c531886b14ca 0x15e422c40f786ba 0x16a42968dbe82bb 0x51c2f48a35157a) (w 0x4441ae862f0b1e 0x2c7443588cb14ca 0x8120a3cad710e6 0x326c4f687151186)) (q (w 0x51c51081690bfa 0x21cc3f68b1d1256 0x2c33a811115ae 0x3dfc2e785db05b6) (w 0x9c1188659009a 0x8662ec861a82d3 0x5a60b4857f0055 0x135c3288d610749))))) (q (q (q (q (w 0x16fc271854d0d16 0x3dfc1ae87550cea 0x50412c8027009a 0x3b32118c00b05b6) (w 0xdfc6ad8237082e 0x87417c88431d06 0x235444087ed1d0a 0xd746b986750462)) (q (w 0x5a4013804d1efe 0x87600582db0282 0xb6c33a862f008d 0x3dfc2e785d90bb6) (w 0x2c32c8027009a 0x8743a588cc808f 0xe6c023804f0462 0x5a401383750016))) (q (q (w 0x8a42398946809f 0x237410ecad71fd2 0x2ab410283e50fda 0x44464d89ed1192) (w 0x284c4db85fd1d4e 0x176c16d800b1442 0x1347bf85cf0bb2 0x181c0244231804e)) (q (w 0x16a42f4874b02ea 0x5041ba839b0222 0x2084469861b155a 0x13c1d3887910fe) (w 0x19d41188141008e 0xb6c005802706ba 0x1347bf85d90bb6 0x238c10e404782d2)))) (q (q (q (w 0x230c49589290fda 0x3a9c4f6820507ca 0x288450989b70bfa 0x176c01382db0016) (w 0x1347bf85cf0bb2 0x126023871502d2 0x11c024858f0c35 0x1a62023c5d90bb6)) (q (w 0x10a420b8c01114a 0x195c1d382f901ee 0x28d45188f951f9e 0x5042bf81110c5e) (w 0xd746b987550cea 0x3dfc2ed82db0016 0x1260238027009a 0x34a409680e903a1))) (q (q (w 0x90c4c68d9b1526 0x2b7c61484a9081a 0x1c544f683e50ee2 0x4443a1865715de) (w 0x25ec11885fd1d4e 0x28845098a23136e 0x5ac1cd80491c52 0xb6c005802706ea)) (q (w 0x3dfc2e785d90bb6 0x6ca027c047009a 0x26346ec80111c66 0x1dac61484a915be) (w 0xdd40b5839b0eaa 0x17f44bd804f050e 0x288c32b87430222 0x27b43b8840d008e))))))))) (q (q (q (q (q (q (q (q (w 0x3dfc2ed8a211d4e 0xb6c0058027009a 0x462e785d91426 0x24ac2d78d450efd) (w 0xdfc43987ed163a 0x2c1ae8adf0452 0x195c3a181110bfa 0x176450980471446)) (q (w 0x176c510802705b6 0x3a60268f7f0b9e 0x115c32b84cf007d 0x18bc1148a351462) (w 0x1d5433a8111028e 0x176c16d800b004e 0xfe008804f008e 0x176c50a862f0021))) (q (q (w 0x51a008c5d9007e 0xe9c0ba8a150512 0x19d40a0804914f2 0x299408485d90bb6) (w 0x2a24439882110d6 0x1347bf835d0022 0xfe16d800b004e 0x284c07487151935)) (q (w 0x21cc58e803f1442 0x3dfc00881091512 0xd742ed85d90b9e 0x13416d800b004e) (w 0x4621a81728017 0x3fa2013c6391985 0x356a01fcf7b078a 0x10ac023c781168a)))) (q (q (q (w 0x24845cd40498212 0x3d5c3c0404d8be6 0x19f41d3404f8852 0x89c4358a650076) (w 0x5041ae841f14c6 0xada01dc0390b3e 0x1a3c51540e987c2 0x51e2338cf481ef)) (q (w 0x28920b4c68f1465 0xb8473f421d8d1e 0x8c617488ee844f 0xada049c59b0125) (w 0x1bdc0fe42378886 0x163c0858f8884bb 0x26e4317840484d7 0x11041c8427b8bb6))) (q (q (w 0x11ec61a428d849a 0xada159c44306d2 0x99c1d442db9332 0x9ee13d89c285e7) (w 0x12da17fcdf70a19 0x297a189c4bb1522 0x49c15b432794ba 0x47e08f82b6824f)) (q (w 0xada1b2cc2b056d 0x5b41be436b86d6 0x125424d82f50596 0xdee29082b682db) (w 0x35ba1c4c7231939 0x34ec5c143998f6e 0x7247b643c58142 0xf7654983450f9e))))) (q (q (q (q (w 0xf86464892b1641 0x182c1f08837033d 0x10be22682b6880b 0xada11fc23f056d) (w 0xe5415b43918722 0x92e12582b6872b 0xada21aca57056d 0xf3c15b43938726)) (q (w 0x110622082b6879f 0xada091c123056d 0xe3c15b4397872e 0x110e54382b6871f) (w 0x4b2222ca59056d 0x49415b412d86ea 0x46e08d82b6824b 0xada08cc119056d))) (q (q (w 0x48415b411d823a 0x4a609482b68243 0xada1c6c38d056d 0x1d4c15b444d8e8e) (w 0x118e3a882b688af 0xada1ecc3d9056d 0xf2c15b4245848a 0xf361e682b68797)) (q (w 0xada1b3c367056d 0xda415b4387870e 0x10ee21d82b686d3 0xada21ec43d056d) (w 0x93415b4247848e 0x94612882b6849b 0x95a1f4c37507d1 0xe2c15b425786ea)))) (q (q (q (w 0x114622882b68717 0xada227c44f056d 0x2bf415b4465951a 0x11ee4e282b688df) (w 0xada254cbd7056d 0x2e2415b44d79666 0x13ae60782b689bb 0xada279cb79056d)) (q (w 0x311415b4407880e 0x141e60f82b68a03 0xada285cb71056d 0x31cc15b450f990a) (w 0x145663782b68a27 0xada28fcc57056d 0x327c15b452198b2 0x14e65c282b68a5b))) (q (q (w 0xada29eca09056d 0x32f415b4541922a 0x154666a82b68a8b 0xada2abccd7056d) (w 0x34f415b456199be 0x15e65ba82b68aeb 0xada2bdc861056d 0x355c15b457f97ee)) (q (w 0x166664682b68b2f 0xada2cecdd7056d 0x390415b45a19b3e 0x16b62dc82b68b4f) (w 0xada2d8c3751be5 0x39f415b45b99d62 0x174e2f782b68b7b 0xada2efcec9056d)))))) (q (q (q (q (q (w 0x1a7c15b45e5914e 0xdd61ba8ef08bd3 0xada2f6cc79056d 0x347c15b45ef9e66) (w 0x186674082b68c2b 0xada31ccf0d056d 0x3e8c15b463f959a 0x196e57382b68ca3)) (q (w 0xada32ecf9b056d 0x26ec15b46679c4e 0x1a1668582b68cfb 0xada344c78f056d) (w 0x100415b447d88fa 0x5560aa82b68803 0xada34ac9a9056d 0x3d9415b469f973e))) (q (q (w 0x3be07782b68d43 0xada351c6c9056d 0x151c15b44fb89f6 0x1a9e59c82b68a8f) (w 0xada35ecd25056d 0x1c9c15b46c9927e 0x1b3e3a682b68d97 0xada146c28d056d)) (q (w 0x1c7461042b38566 0xade01180210b56 0x1b4e50e800b142d 0x3cba372cc671459) (w 0x1ff457146ed8cae 0xf043948c5e8df7 0x1d7447684470966 0x8ac1c146fd8cae)))) (q (q (q (w 0x57c0ac88b48e03 0x94e16482528e0b 0x2c51286930409 0xf9438fc9b70e17) (w 0x1c9e3498a2a8e47 0x313435f873312fd 0x43608682328e53 0x1c7a119c68f1445)) (q (w 0x288431a898d1d46 0x1c8c4cf87610bb6 0x28bc5a38a208e3f 0x11ca3a2c7b30f7e) (w 0x362c13444739d2a 0x2a1417d8415084e 0x236c47081151102 0x11cc4a38fe911ce))) (q (q (w 0x27fc513802b0bfe 0x25ec3a281ed0e46 0x1c2c4db835d0e3e 0x2c5128635131a) (w 0x164c3134269840a 0x7b4134802b0266 0x5ac38f897b1e9a 0xc745ae424f849e)) (q (w 0x362c65f426984ce 0x19cc3198bd11bea 0x4cc09e8e1d1d3a 0x2632239ca6d1cca) (w 0x2892313c98b0072 0x572385c6d30072 0x31c15f415d8ada 0x31e20f81f5065e))))) (q (q (q (q (w 0x15b61b4843b072d 0x37238fc2031f79 0x13ac1098303061a 0xb601682168e8b) (w 0x3e423a3c5210cdd 0x10d23a5c55f0ace 0x3dbc633474d879a 0x2c1453780f28e9f)) (q (w 0x1d463b58e9281e7 0x28fa3a9c1870445 0xe42cf47558676 0x1c8439883948b3f) (w 0x3fe32480fe8eaf 0xaf44a78bed1971 0x2c145568c168c93 0x2ec03088828ec3))) (q (q (w 0x32bc03f80d50aaa 0x396a2aac1ff013a 0x1c140c38b9908a6 0x7fc4cf8555116a) (w 0x3f441180948aab 0x61407f864a8ecb 0x1e4c571882b0c06 0x336461886350c66)) (q (w 0x206c40c883114ca 0x26846b584210822 0x239c07e89ff144e 0x25ec0fc87650c5a) (w 0x3f44bd898908ce 0x326c219460388ce 0xe9466c83f10e3a 0x206c40c8aad14ca)))) (q (q (q (w 0x26846b58991059a 0x289c07e81271426 0x1aea1d2c19703f2 0x107c3c18aaf0a66) (w 0x10ce3488a2287e3 0x1edc1898daf1235 0x14ce12382328627 0x8723b2c53509c1)) (q (w 0x289210eca2b0016 0x18d4510476d8e4e 0x1a1610686848ef3 0x7c62b381f10c95) (w 0x1e2e361824d0cd9 0x171c307c60f1459 0x28ea3c8c5d90f1f 0x9847e247b995f2))) (q (q (w 0x2cc428547bd84b2 0x2ec2a147978f2e 0x82410b802d0672 0x150e5a38a54805b) (w 0x1f5e23e83c90779 0x98a3f0cc9514a1 0x15c422c47ef8f96 0x1fde31a89948fe3)) (q (w 0xa261448ea506fd 0x2a023ffc24d072d 0x584060481d94fa 0x20ae49588de8183) (w 0x20c63b587ed1e86 0x2c5a41cc7af151d 0x4940de48438b16 0x4440034861813a))))))) (q (q (q (q (q (q (w 0x1dcc647880e800f 0x21f63a487330e6a 0x15721e9c3d30b3d 0x365c5a54887861a) (w 0x227644781309137 0x229e2d785251b81 0x261a454cbd5072d 0x167c2c78aad14de)) (q (w 0x22ce3ba82b2915b 0x22de3da84510f41 0x163c08581eb1fe1 0x1e72460c59f0c16) (w 0x2b94366824d0712 0x19c619d86711526 0x3c52463c69104f5 0x2c42467c9170016))) (q (q (w 0x329c3cf48d38b76 0x388c0dc48d58f3a 0x78c09c801091bf 0x2a1417e8b808023) (w 0x283a0f1c47514ca 0x1c84275865b05b6 0xd9c4d685df1eaa 0x13aa17ec3cb1e82)) (q (w 0x49422286c90d5e 0xf2c4d682fd1ede 0x177e7a483be85fb 0x59413c84851ba1) (w 0x186630c827a84f3 0x1abe099813d0f99 0x2c52a85fd0da5 0x1fb432647cd8cea)))) (q (q (q (w 0x192c01388e70d5e 0x251a013c1111ae6 0x3572474c9450072 0x25440c8a650872) (w 0x10e62ff810b03d6 0x4024515835311d1 0x9ec12382a51e4a 0x267c12c82610742)) (q (w 0x124c21c85ff087a 0x3294228828b0676 0x284c005870b161e 0x1c7469b888e8743) (w 0x11445a184950516 0x10e623381f9081a 0x140c37580c30ab9 0x18d450c862709fa))) (q (q (w 0x1ca43b982c709b2 0x28ac3d78c4d0c22 0x1c2c4cf824d0d26 0x1ccc3ce40c38016) (w 0x10f635f87af0cd6 0x10f441c85f30871 0x124e5098ae51c12 0x10f43948c930b61)) (q (w 0x10cc3d787410016 0xa1c0058a25081a 0x258c088802a8867 0x7e414a443d961e) (w 0x2c3c4b185db1442 0x281214ac43d0866 0x133c2d98a130526 0x1afc41c866d0be6))))) (q (q (q (q (w 0x10f414a82291cce 0xa1c2ed8a2103f2 0x124a149cb0f12c6 0x20e435f866d0b66) (w 0x28845878963000a 0x277413082870bb6 0x28943d78293080e 0x10e406142958016)) (q (w 0x20e42f987910056 0x28845878963000a 0x277413082870bb6 0x28943d78293080e) (w 0xb1a061c2950016 0x1b1c7928d0f1b76 0x1e843b987750d8a 0x1ebc3a0899f0f3e))) (q (q (w 0x3a82149c0c304f6 0x22043f68a8505f6 0xd7446488bf118a 0x29b409e813318c2) (w 0x185c687854908ce 0x103c20d897b0c46 0x27fc5138111083a 0x27740058a2503f2)) (q (w 0x284c061827b133a 0x288458789630bb2 0x103414985f30bb6 0x23cc2688662852b) (w 0x334c52f88c5195a 0x198a219c13d0c66 0x297426a88c511e6 0x10cc1d28602887b)))) (q (q (q (w 0x1e7411486ab087a 0x1cac2dc80fd08ce 0xa54074847b0c7e 0x1d044ff8a270ca6) (w 0x9ec4ce89dd0f5e 0x284c0058a250186 0x288458789630bb2 0x103414985f30bb6)) (q (w 0x273c6478d0e852b 0x288c62687330ee6 0x1ebc3a0840d052a 0x25fa14ac0c304f6) (w 0x1dcc4e78a4b0912 0xe9635f87af0e66 0x318c39682a11a95 0x14ec29b8eff12fe))) (q (q (w 0x36b2150c6bf0f5e 0x5e40cf8d71003e 0x4f40998835163a 0x1d843f288731036) (w 0x42c0fc847b14c6 0x25fc267889a8867 0x258c51084330e5a 0x10ce32c8a13161e)) (q (w 0x25ec4e686171a1d 0xb7c2f982a10866 0x176c3d786bf074a 0x30c13d899d13ba) (w 0x3992150c2950bb2 0x11ec16fc46706ba 0x267c21f879d0e56 0x258c0fc87af0e82)))))) (q (q (q (q (q (w 0x27742ed8a21161e 0x284c061827b133a 0x369a1d2c2950bb2 0x1d84439881b163a) (w 0x22d2219c11114c6 0x111433385b709da 0x10cc074847b0c7e 0x343c2a483a50f32)) (q (w 0x1ebc51386230c2e 0x9ec4ce89dd03f2 0x258c2ec8a130186 0xa542ed8a21161e) (w 0xe962f982a11446 0x268426884d5093d 0x10ce0fc84671136 0xe944bd843d8216))) (q (q (w 0x26744ee89ff144e 0x2c3c4b180c304f6 0x288c14a85db1442 0xe962ec8a130542) (w 0x27744ff8a270879 0x284c061827b133a 0x288458789630bb2 0xa8451182950bb6)) (q (w 0x25ec16f84508543 0xa541d282930542 0x26744ee85d91426 0x258c0fc80c304f6) (w 0x30e2ed8a21161e 0x27b2127c24f13b9 0x30e37b80c303fa 0x1c9a0fec25d13d9)))) (q (q (q (w 0x9ec0058a250186 0x10e41d08a228527 0x38942ff89dd087a 0x289c50985db1442) (w 0x2c3c4b1874113fe 0xa56206829301d2 0x16e2150c47b0525 0x25ea16fc53d048e)) (q (w 0xcec22889ed052a 0x3a406182a105be 0x379a14ac5d90526 0x15ec1b2822302b2) (w 0x147c282866e8543 0x87451182470cba 0xa4c07480c30e82 0x2c2998a24843b))) (q (q (w 0x1484335823285bf 0x8ce074800b144a 0x177c79580551bcd 0x1d6413682a10a26) (w 0x19b202ac38701d2 0x288c5a183a10b6a 0x1b6c5c5868f0e2e 0x7e4074800b144a)) (q (w 0xb7c1198b0f12c6 0x10343ca845112f6 0x27b43d88a21043a 0x28ac14982950f66) (w 0x177a150c7410186 0x1d641368055005e 0x8cc1c382a113ba 0x1e54227850b05be))))) (q (q (q (q (w 0x267c0748295043a 0x30c5158b0f0e82 0x2aac44e40558526 0x284c2ff8bfd0ec2) (w 0x7e44ff8a270bb2 0x87658789630212 0x93a119c11119d9 0x1ecc39187671c4a)) (q (w 0xa4c58789630e82 0x11cc015424f80aa 0x9a423389ff144e 0x28840fc805506ba) (w 0x27b458789630bb6 0x28940618a2b049e 0x119c23942958016 0x9a60fc835d04d2))) (q (q (w 0x88c2aa80ed0781 0x251c7c68f410e0a 0x116c18b898d12f6 0x126c31a821d057e) (w 0xf543ac81f9092a 0xa544ee868f1446 0x93c4f685db1442 0x30c515829300aa)) (q (w 0x2c5128b0f12c6 0x2f47b48f6681db 0x9b434180610ae2 0x2241ea8759015a) (w 0xd0415640ad83fe 0x3cac056421d8486 0x2b61ea8089043a 0x2afc470852f1b71)))) (q (q (q (w 0x18cc0988df5197e 0xcbc801846b1d3a 0x2f9c05689470ace 0x267c076841d12f6) (w 0x288c08881f90db6 0xa544ee802b0d1e 0x93c4f685db1442 0x30c515829300aa)) (q (w 0x2c5128b0f12c6 0x392056ca2713fe 0xadc2d28bff0be6 0x26344bd812f008a) (w 0x18d44098c2f02f2 0x22445828aad10ae 0x1a3c51180ad111e 0xa544ee802b0222))) (q (q (w 0x27fc2ed8a2103f2 0x30c515800b144a 0x15412789ed0526 0x28b402acb0f12c6) (w 0x30e156827a815b 0x3b6572833b0725 0x876392873b0725 0xe52123c24704f5)) (q (w 0x16f208cc11906d6 0x96c561424f82ae 0x28ec3178b108527 0xa863fb8a3a852b) (w 0xa562ee85e10529 0xab651d800b1885 0x287215fc5e11475 0x1e413d42df898e)))))))) (q (q (q (q (q (w 0xaa6154827a80f3 0xe5a197cb3f04f5 0xc7c42e4387824a 0x3a7424a849b08c2) (w 0x2d47e943a195aa 0x29c21d2c1d503a2 0x289221cc60503da 0x7844b2443d8016)) (q (w 0x259221fcb6b131e 0x2e1a222c29d179a 0x1c8428344738b1e 0x1e3402b8f2b0786) (w 0x17844ca447b86ce 0x55c58781530c82 0x12266fc8e0a82a7 0x24ec4a481ef12f9))) (q (q (w 0xc43ab85bd0ca2 0x764090817d00fa 0x17740b58955079a 0x52446c407d82a6) (w 0x47c0be86cb08f6 0x4860b58955079a 0x124e22687590bd1 0x2524263c3cd1c01)) (q (w 0x1f4090897d03de 0x177424581d902a6 0x28842398f9883df 0x2aa226cca150442) (w 0x3f409184d90b76 0x263c090897d03de 0x54c2ee848b03b2 0x174457a412180fa)))) (q (q (q (w 0x24ea091c1f3023e 0x48c0ec817d010e 0x21e1e681530242 0x122423d81490035) (w 0x5f43658087098e 0x76409081fb0246 0x122c0b58955079a 0x1f603e81530bba)) (q (w 0x12244be811f1c01 0x1f40df81dd03ce 0x7641e685dd02a6 0x6942c088d080fb) (w 0x15c10581cd002a 0x1cbc39585f10776 0x71c0d94087816a 0x2342090c09d0a02))) (q (q (w 0x7e44a4412380ae 0x7ec4b241539272 0x2b2c5aa41a583ea 0x13ac04f88d909ae) (w 0x3cac24181250236 0xd9424983c30a26 0xd9c4d18a3b0eb2 0x2d5465584d68367)) (q (w 0x13ac2bf809f16ca 0x144c79581250bde 0x1d641b284930786 0x6cc0fc895512e2) (w 0x10fc0cb81d906ce 0x6ce03e81a502a6 0x13ac0188d47077d 0xe4c1ca809d1e56))))) (q (q (q (q (w 0x11343ac80318a0e 0x25544b885ef1172 0xc20e3c19706ce 0x3d3c2268759024a) (w 0x71c0fc89a31476 0x54c0d9815f02b2 0x7641b3843f034a 0x161c477403180fa)) (q (w 0x176c7b741b38176 0x35a0e3c3030366 0x49428a809d0a82 0x17c47b78f8305fa) (w 0x35d4484872b0eb2 0x121405d81c7077e 0x49409041c786ce 0x28645cb8d4c8243))) (q (q (w 0x11343ac8f7d0e7e 0x144428b84cd0016 0x3dbc28e82230996 0xd9c2ba84eb0242) (w 0x4860ac815f02c6 0x71c09085db1359 0x26540f089708243 0xc409085db038f)) (q (w 0x259a090c1d900fa 0x22e428a86c9118e 0x254c0af81590bde 0x2c22681e512d2) (w 0x1f41b389711272 0x253a0e6c121032e 0x4840e681f50bb6 0x9cc46341218062)))) (q (w 0x46c2bf801b1296 0x8941e18f2b024a 0x1d641b28493129a 0x7d449e894f0016) (w 0xe6c12106ce 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,8412152194057900466201),(3,767548819398283230912360726549),(5,2040039),(7,119860593524869),(8,3578916077418297106452),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(19,1393932703973687962780995878808659251452649476),(21,16710811732),(22,4482927563801006277222981738569780),(24,67706635124483406732623905),(26,544755279439118145865691381904),(28,16979255381),(29,3210116310531607797785),(31,34155733486817281222803473),(32,59243416400319521383055493),(35,37783433354932895636430868),(36,37783433354930146722947097),(37,1139547059999326365),(38,1855604550901047397),(39,114859316620756203868667949),(40,6896712543703828656082466451431444),(42,139104932773974),(44,16710901844),(47,30226281810701563914665988),(48,1139542661952815261),(49,19647332230744382502076436),(50,7932847631706153353351),(60,84121834545192),(62,824242848810827809),(67,336236366767363130465016092658542165762183),(71,1135043459968409693),(73,9224362949183750496415),(74,10330469431197724491796),(76,529902414494705247877689942041),(77,626471413061253001856599474333),(81,240180014953544966570481205268),(84,72845898136035275568423069),(86,16980295766),(88,462804790350093481308189430282136003452934),(95,6862963503626974257287),(96,7933032301282316247175),(97,828759099466383400),(98,113260906021007),(99,309519165960538665034744758289),(103,4612181450124217982998),(108,1013431426018943109),(114,12544200348019135275027),(115,2398355975300804952081),(116,136901614182452),(118,9334921797192131969076),(119,127008962437172),(121,126035128867268016761905172),(122,309519166071417308204323258414),(123,1080981565226131542),(124,16710901784),(125,968374535534575763),(127,703179262159787394365707730964),(130,16980418723),(131,9335151509363719110844),(134,11363433067675876794373),(137,11363649242107862032389),(138,13023838211936069525533),(139,963887428044636292),(140,9002839860471919697972),(141,86321663205428),(142,117107988783156),(143,86321931657268),(144,55617339917752078719942689),(145,62870304553144697360580743),(146,86321663090740),(147,117108525670452),(148,117107988668468),(150,7822104116319625445429),(152,6490650879657526262053080322711584),(155,616563055420211386168579899444),(157,1153060608063275196),(161,10330568516987066195975),(162,626470505776470883335402676381),(163,4611978782643293782038),(164,63475357754257671850197139),(166,1116980129031184516),(167,1116993323170717828),(168,9076883578784056729766),(169,8264825971334438985744),(170,1085493419445690420),(174,131956496613585),(179,4611978784842451255318),(180,1035951067181654112),(182,3568538477255042852988783921808678113652244500),(189,262472608211103513002180460588),(191,12581242467601325924372),(193,562193327265861663952377045139369488449555),(198,9224362942036186472595),(199,66195809909387146512580765),(200,968376734893375635),(201,4237311749177297981555786200275051154778791982),(202,15089945617330784911409),(204,1265541735216627734),(208,1391681011918348348),(210,1008889883777048593),(211,596749970088787277775604261009),(213,62870636581021727692275848),(216,66800826099900788803485832),(217,68008571395454743230947461),(218,138555176222816),(224,93700274384278590750908469),(225,11437445226701668032534),(227,1116979579207557153),(230,455617248606193503676378914841),(237,51510100117918976274520047852777078806),(239,633883637721715641269385265314),(241,1860053720004730927),(248,12987016787981905403921),(254,1121528812728401984),(258,16711688304),(261,8301967182756440096913),(263,136904230830164),(267,869298643609600052),(268,136904230756436),(269,3456759802112509794809503356636015011421011972),(270,1022420481855356980),(271,218259904036963),(272,1139533865390080096),(273,131951194325124),(274,1107986675685154966),(275,1031432078687051909),(278,136355616866513),(280,596749969941091719748711989381),(281,25691887514817985297719318),(283,106115556941876),(285,10773348923201055662084),(286,10773348927599370608644),(287,95119098552372),(290,92919806599220),(291,125905154768936),(293,828757449729155124),(294,125905692565556),(295,9076766458802043297844),(296,125905155432500),(297,767575114309623100191906381828),(298,1026915284316102788),(299,1026915284114505781),(302,16712081601),(305,77380587539282836839481501),(308,18777495630924891461988970365651951641),(309,27808503967427209403219985),(316,7932924208295196221575),(317,1376296),(318,136904230830166),(319,4462669912998103529001676059066508),(320,819750800968704134),(321,1035923583082487942),(322,1035927981531652230),(324,419245490406791950403391823703690264518660),(325,1139528367697264668),(326,73752924474574033730773044),(327,20771662135726772305057629382782459929),(328,12544348966810663755801),(329,160950945486661509220533534742),(330,153),(334,702645111263600673),(336,16644833438),(340,828753601908244520),(342,123152886399017),(345,9224241334397867106356),(346,18611342099260499994968268333807779889),(347,841892317138354110433968857093),(349,210014103363639),(351,15033639008),(353,117659958779958),(355,102266259734690),(357,96725429056282854917668884),(363,1117010917370028062),(365,9002857885867223064628),(367,14227767320),(372,1085469776657268881),(374,2072663),(377,11437445230550092996630),(381,128462463042699176935047215),(382,74960411403106669674340404),(383,17614096571487847502513097820594167829),(384,37783433354950489970221076),(386,16107044928),(387,34155880939179279103795225),(389,1035932929870848134),(393,76473450290564717329252511),(394,72845418439608621499465887),(400,4612100385331395133472),(402,19647332235236435579535368),(403,8052958442405198745915195285250071),(407,8892199939422297325608),(413,139101174472756),(425,4169401060404111065105),(427,16644841556),(428,844312889893951911843857023031),(434,1121500773102043188),(435,12282388532),(436,12550823988),(437,12013690932),(441,71333560125763489279221905),(442,8264825944947502260245),(444,1866130252360779871084523250941964),(445,1121499673590276148),(450,1139537714687279268),(451,73751411773994998611091508),(452,1130533264211607716),(453,103916265316404),(454,101715899752500),(455,846777896022474804),(456,9002857885867223318580),(457,9002857885867223187508),(458,9002839868169239298100),(459,9002857882567748780084),(460,1139543211641413805),(463,7637672709877039988872),(464,123624471449220305413021728),(465,2535581002109046225107153553006614),(466,614075689365654573485302882436),(470,37783433354946641343520793),(471,623994323171112632275012427829),(478,855785096552431766),(482,42041723942457465297727444645611544721),(484,106115288719412),(485,101717107875892),(486,101717107744820),(487,136901614297140),(489,391859901187727385),(491,2535563670042060142010111933882393),(492,106115288604724),(493,1711436586065436741),(494,4462645154197428393775879282729105),(495,1843284),(496,15938549880221713530900),(497,3449141),(499,37782141979267691572305942),(500,9150418326557834805301),(502,51513264173823492832552645276297535510),(504,7708216907519667890909367100678188),(505,923325345322639495),(507,122113314206249757130006560),(509,126035017979635242799349786),(511,10330469437794794242065),(512,8449626697142906290228),(513,7896071240446439505981),(514,37782068079683264107937804),(515,140754199961652),(516,9076897086833086128283),(517,55314702657001202174312593),(535,103915459944500),(537,144296507045528894381931160502001769586708),(538,9076653869361651695668),(539,77378373727300121617735825),(540,37783433305404295186980889),(541,103916399468596),(542,136903559790678),(543,1008893188150665249),(544,106115557072948),(545,56825417196149820548546612),(546,1008892088639037473),(548,42540265652215639209134905175349387421),(550,16712114228),(551,139100905906228),(552,139100905775156),(554,9335151509363181977757),(555,16443416628),(556,131956026753228),(558,1080987620459790493),(559,3925084980185476497832361012339828235668865028),(561,16443547700),(562,16442687540),(564,14227791956),(567,9445872513898733871156),(569,4612077878328575631380),(571,1012754948353597334298070089753),(572,1099010815733571789),(574,8449478085502699847732),(579,1842008532686258180),(583,1139536613564719249),(584,127001042673703),(585,9187307311654174359604),(590,5192893615155447287749678086766751),(591,262472607583828640053606932484),(594,15237402456538739040278),(596,9002857885867558862900),(599,16980549732),(606,4132561619850535206916),(607,32040223973969267557703684),(608,32040297760945562395926534),(609,32039670540121858879045636),(610,224307217989731),(612,896305396087570564),(617,9445746396065931976861),(619,1121499673590530100),(621,8707854109071897763973),(622,609140250592629652908191940660),(624,1026937276964839556),(627,2271904725501417417617634327117868),(628,981902929958592674),(629,851275997957562420),(633,1121496923536261172),(635,1040455773166428295),(636,1153054011261837488),(637,596759038729724023150615117876),(639,71947000835528008480213431446415867929),(643,9002839868169843277876),(645,1139514621251829812),(646,15053020595190753755202),(647,609140250887782074881311670324),(648,923326993851793540),(649,9076626847213594787892),(650,8449437545956878884916),(651,932334193106534532),(653,3763487110841554223108),(654,986377388634980484),(655,1022420481855488052),(656,1022418281489924148),(659,1724912745834659862),(662,9150553440586318643230),(666,8892366584155462828206),(668,968361341596360756),(671,68916594074378699415814276),(673,76171476657660502212845593),(674,9076667383459068690484),(675,76472859846120726573711412),(679,519971729593174812451925006650796918915116),(680,5030641754480161604681891822338100),(681,9445818463007295275182),(683,9002880406064718839860),(684,4665484110048072876624641868832904),(688,77380587498732847335899188),(692,9445746396615620690065),(693,871611341558262914637088686096),(694,9002853371271070253108),(700,77378373727300121617637428),(701,1121500773101920308),(703,8449437548707335872564),(705,72845344589573134576918664),(715,8449437545957482864692),(716,689132665597231156),(718,8449437548706731819060),(719,8322211925),(720,9335137994716411568180),(723,1153060607525888052),(726,1153060607123234868),(732,1112492474402897972),(737,9445818447611515347106),(745,1031424930250530868),(753,136355548815401),(754,9335178533710127669300),(755,1837528577592639554),(758,8523251547150365147188),(759,5608481308422950846488),(760,9224385467181551575197),(764,136354743591015),(768,12987070831176427241489),(772,16643784788),(775,16644751573),(776,9445872508951535780027),(777,1139534415615606868),(778,56826302639865358808408116),(780,1031427681042202664),(781,123159530102868),(784,7932964725840985636894),(786,1135030266232471759),(788,1135030266232471708),(789,495449840583925815),(792,6247705145133938837241673724141572),(796,604182446138273791361476362268),(799,1112492474402766900),(804,614076596539639133972722679824),(806,7870337527507329603326250598998020),(810,222108194734179),(813,9002857885865813893172),(815,9445818460257039810735),(816,4612100396326712680473),(819,1139511871331786804),(820,1966243),(822,129757741613220),(824,633901773121696923445282201652),(825,1823994134176776196),(827,5132053817308941951305837886832797),(830,125909249073204),(832,10330415394599735599109),(834,72846082535910471099473972),(836,9482766002593492795444),(838,14021056788617746849869),(842,9335083923479846879284),(847,1080950232232017972),(848,69217939977452939333476404),(849,609124836751513567388557918260),(850,1080982120351064196),(851,7932928714642998607924),(852,7637807818416556523665),(855,14351864157159685283844),(856,279807395833728110513388732462),(860,2535571103425283869838850331721774),(861,13429734148748914294828),(862,1130504672546816052),(871,1085494519158644788),(872,77380144821922072515444910),(873,14227914836),(874,1135039063399170220),(875,131407076188334),(880,33551491928950896100589612),(882,16644751518),(886,1099005318040682629),(887,1080995317578129614),(888,105016045478050),(889,131957436039342),(890,131407076245678),(892,15034130528),(893,567611759361745005446402918074190282473516),(894,314458960162156668058677226385640569151638),(896,11363464594522804396052),(897,10330415394599534272529),(898,7896030709700805820502),(902,1153054009516892333),(908,9445818456958303740061),(909,1387141674538803220),(911,8301890604520210325646),(913,1121513967912951894),(930,4564057201005875482563798098837556),(931,73752924488084831673155636),(933,614071458125209349542170599505),(934,9076653868809882615860),(935,1116993323036344407),(936,7748189984737403504464144032432159),(937,8855153314043402436740),(938,9335137994714264125492),(944,15384998935372755279892),(945,11806425149669824995345),(946,596756620582851302725189484676),(948,1720513053948624943),(950,1080990368768114729),(952,4612122914324513988633),(956,123159664312351),(962,1711436585126035516),(963,4612172453921891459101),(964,7707625167041847724932197085708316),(965,1085493417432424500),(966,855785096552194183),(967,2031829),(968,213),(969,14905446628856040898589),(971,5132046388157585925557391514157108),(973,1153060608197492941),(976,1153060608667254972),(978,11363577191111498047513),(979,14905446626656480772125),(980,309514329408655926586499080214),(988,16644833494),(990,9150657026126594252839),(998,1135034113918247005),(999,62870636653085369849487502),(1000,1769950938648330244),(1001,2793793),(1002,15385147558008749203476),(1003,69218124440399974285623348),(1004,1139543211976663185),(1005,1751958533056086060),(1006,10330424401798990340103),(1007,76473634987712128990503090),(1008,136355549855785),(1009,1873533183275270176),(1011,1769972931565568044),(1012,72845455256526777952116878),(1013,123159664902230),(1014,3547445),(1015,42041865998560108220135749176211554461),(1016,1080983771363770513),(1017,124825649438156246720233486),(1018,19948751844240868136501252),(1019,16644292705),(1020,3318025),(1021,1000352269719303060980098236441),(1022,1878069770868924493),(1023,73752924452052736723288116),(1024,3350797),(1026,3137857),(1027,3350799),(1029,3481873),(1030,3547409),(1031,74356981655105213906043030),(1032,14352044320389790793794),(1034,3318039),(1035,3350807),(1038,6288024878813484704637954325651478),(1040,3514649),(1041,3547417),(1042,3219739),(1045,15938549896716266938413),(1046,3350811),(1048,51343966918200530299349478621498015797),(1051,3547421),(1054,72544367513273636559757457),(1055,3252517),(1057,9445818456959310094481),(1058,18777373909228961172332419005009862681),(1061,63475173286816934754680979),(1062,1445708812874547232),(1064,3547433),(1065,14499618272979467206722),(1066,14794766178158820032578),(1067,3449113),(1068,14942340130748496445506),(1069,2629913),(1070,1842030525603495980),(1071,80273342496881),(1072,66497856775238581174181940),(1073,1878068121400131634),(1078,29319845686888028522807328),(1079,1531274456545517588),(1082,477898356109140476696028389518),(1083,1026904284836732952),(1085,3137847),(1086,626473529050466814763476467862),(1088,3547447),(1089,626464157218677831915835392145),(1090,11437445232199360462895),(1091,8781587041620982096039),(1093,954843394345042004),(1099,3547457),(1100,1396146124611772457),(1101,240186059804080545189710766105),(1103,3252551),(1104,1026943867926929504),(1105,1824012829767278596),(1106,3252585),(1107,56497869158019043824793587025449263124),(1108,6896623436806820511134950149881908),(1109,864771401797632064),(1110,1032478868691268590847188967502),(1111,1134987379439861884),(1112,68010157743385838343037070),(1113,9334921798840124416052),(1114,963850593599782998),(1115,76473450484242045186842676),(1116,684627416702812184),(1117,277330608654923736974124138512),(1120,3210116310531607601177),(1121,14020088513050473963612),(1125,3383639),(1127,119860593524838),(1129,1761433),(1130,633901773896676373164203671724),(1131,119688268305299409180672066),(1132,1008886589873487968),(1135,594282856124500891624589729946),(1137,3514721),(1138,136901412266038),(1141,37783101318059662709923844),(1144,11806208974138261053457),(1148,4422080338314117699579800034803847),(1154,51177427936563469212387987540404125700),(1157,77380403125884197774164143),(1158,3481969),(1161,4612100396326377136148),(1163,136354073264332),(1169,11806208974137992618001),(1174,72845455265533977341075592),(1194,1335320),(1198,1085498367181070512),(1205,42540427918933106049779630492586836124),(1206,9445872508951536099516),(1218,1265632997030903828),(1234,869296994543485073),(1235,7932969247040450379935),(1246,1391626030229389320),(1251,1535796200598241372),(1252,37783433323410446352719904),(1253,1103502869683200157),(1257,26296424243129542303227924),(1258,1035945569623392297),(1259,136905304703063),(1260,11363649242107861958661),(1268,1040449724711485590),(1272,1787965337157812228),(1278,3579051200253008257049),(1280,27808430103891370167156756),(1283,3579051193653321211912),(1285,15384967400829514850324),(1287,136349240836228),(1292,9335034403677772824780),(1311,9335137994714264338594),(1317,1139543212245663908),(1319,15385147574503235821645),(1325,6383316631413488566420),(1326,12544240884268098854917),(1327,14647012062339038109700),(1328,125355601207437),(1329,11363577188362450542617),(1330,3383607),(1331,1108018014988132518),(1333,18740379584583234373206036),(1334,25691961310803128658108438),(1335,3416445),(1336,37783433305410893599178784),(1337,26297272838396777641328665),(1338,131401304367238),(1341,1139543212245655728),(1345,1531274456680013844),(1346,3383679),(1348,11363757328498918924313),(1353,869299742987010207),(1354,1108018014988288207),(1355,1000352269719158940293994381341),(1356,786456),(1357,1116981224716894238),(1358,2531613),(1360,1157563657733275761),(1361,1270046982769172498),(1362,123314603042287727034376258),(1363,1860053722890649650),(1365,12987016787980898795549),(1366,3416405),(1369,7932969247590541836447),(1372,3449173),(1373,1866192158128120523177374324523020),(1375,29319845709414273399390228),(1376,210015110414398),(1377,19647332212727234408218646),(1378,37783101291024319976439840),(1379,4501500985682430394400),(1380,2629943),(1384,1441187618577842208),(1386,1441187618040913952),(1387,11363577185613537116185),(1389,9445872508951536042172),(1390,1153060608666992819),(1391,4949474988139360190908788021829652),(1392,435580207154399965940830382033066233430045),(1393,262470492037476332793191841836),(1394,16980549684),(1396,968383332164452484),(1401,240186059803931909357631078412),(1402,117658213949468),(1404,16644751457),(1405,9076653869361651695763),(1410,3416373),(1411,1153060607593439420),(1413,19647258394216945212899348),(1414,2793781),(1415,14362550358),(1418,7637744768021773295752),(1420,1085494518957400239),(1422,3514709),(1427,1153060607593250925),(1429,1139531116677685405),(1430,1819512527466643500),(1431,141304224686144),(1434,277330607474187983474303238160),(1435,703187724824897537175839735820),(1437,968375085894385718),(1444,1391681012522254396),(1445,11806353092076122857501),(1446,2398346975800010735636),(1447,1711436584387518493),(1448,68725181423645),(1449,37782326446705681499455508),(1451,208915598639164),(1453,1396151622304153638),(1454,2398324455052759318560),(1457,2398355975300804935697),(1458,6383334645262242160775),(1460,841892317581220102634742194196),(1462,1711498158918287452),(1465,136354744041575),(1469,544751954487240799467821211788),(1471,12544348967910376710169),(1472,1396149973036736550),(1473,1139514621251829917),(1475,4612068869480053448724),(1478,72846082535910472508784797),(1479,1085494519158989007),(1481,4612077878328240087065),(1485,1711436585461653596),(1488,37782510914157413711216669),(1490,1400670067352027156),(1491,4612100385331260874784),(1492,4612235510912603635741),(1496,37783433354935644885319712),(1498,8892344074404401520797),(1500,77380550699847784177729740),(1502,1445724208050831420),(1504,7010605009111549714582),(1505,940937193163791765516623454228),(1508,136901412159542),(1509,14020088513050473668653),(1512,1824016129711505474),(1513,77378373727307818400473245),(1518,77378373745326614956466321),(1519,1117010917370028164),(1521,10330613552982870114321),(1523,14362591329),(1525,869298643609600157),(1526,1116998822943662096),(1527,13429734148748914294845),(1529,77380144655278989489987729),(1535,212945636025492529259076435972),(1536,1783483730447679532),(1537,37783433354950489835978772),(1538,15200680126069894455316),(1540,14610298737421724516418),(1541,633883637574137181230851162269),(1542,1711436585461653564),(1545,1711436584052219964),(1546,3137817),(1550,76473450290564718738555040),(1552,11363577184513824161817),(1554,9076626847213795401751),(1555,8523224525002509566087),(1556,3579051186508106293273),(1559,10330559516384881221654),(1560,1396149973036507155),(1561,8523224525002509770911),(1562,75564874335441879278280861),(1563,864776896871931929),(1564,18740379517029239962648584),(1565,58337017206038325001142422),(1566,1265558230038773780),(1567,7010483411371720622227),(1568,1878051627853299732),(1571,64986515087325502857519249),(1572,876630),(1573,118854636663162253121731854344),(1576,27808430166941764950343700),(1582,127008962699430),(1586,8301827554674377605256),(1587,16644292695),(1589,8892199926227688104071),(1590,1135012671898640540),(1592,9076874545743393079471),(1597,7010550969764379091094),(1598,6789226074074929946774),(1599,72846082459336082153635976),(1600,66497856797758229383905413),(1601,8855301943827497287845),(1603,1071970524056510609),(1604,633893309312739995191319216287),(1605,954848893111279751),(1607,1099010815599329485),(1608,1139516821281816738),(1610,136354877808681),(1613,12544348973407935283220),(1616,136354743590953),(1621,1026918033095172228),(1622,1783483733065171010),(1624,1720545485649223727),(1626,7674638256169058181253),(1627,62569032400989367489888392),(1631,12987016787981436035104),(1633,12987070831176964505632),(1634,32038858784290777862602780),(1636,1711436584052031547),(1637,1711436584052023325),(1638,703177750449056501326776868884),(1639,1117010915759415428),(1640,210014908588079),(1641,6896281739058667973788143892611076),(1646,10330559509787811454981),(1648,130857387704535),(1649,9039760383413524357277),(1650,1441220604597854240),(1653,123155772006428),(1655,9113547359708362563741),(1656,7932955736241568268447),(1657,57430433512784046031290513),(1660,4624914339080907636745215457599633),(1661,72845418376549429549342860),(1662,8892371093253319286929),(1663,20771479621279251839931340023090495532),(1664,136348636086288),(1665,2271899778577775274351287710793772),(1666,81304430810679363213336642),(1667,76471568700152851159310493),(1668,14905446628855839596585),(1672,74961075454362628134158481),(1673,309519165997544756919495245870),(1675,208919893876828),(1677,16644759636),(1678,12986944723789791100945),(1680,1085473625552068770),(1683,14094753691269427855407),(1686,2398346975800010866710),(1687,1715907196182986784),(1689,9335178527112722612397),(1690,255035295425001063863829135382),(1693,72845455265533977341075596),(1696,1099008066954502308),(1704,477902286077402023408285507729),(1705,1035925232349929606),(1706,1153054011597529264),(1708,12617964804669589348377),(1709,1387141674270367764),(1710,1396151622304153622),(1711,15385147561308760498229),(1713,3579051193653321211926),(1714,12987070831176628543513),(1716,1153045214430224529),(1717,10330613566177009647636),(1718,11806208971389683367967),(1720,12544222866020157857817),(1721,67),(1722,1103486374659940518),(1723,15101247574),(1724,1139543210634780829),(1725,15101231188),(1727,4612068860134003310621),(1728,1080947480365178904),(1729,2072801),(1730,130857387729111),(1731,26297272815874931079487513),(1733,13023815693936053395461),(1735,309517049565640635083299201070),(1736,36875853429412795251048468),(1738,1400686560898859058),(1742,8892109854234201129096),(1744,9076766473646993825927),(1745,15348127941031868137489),(1746,16710893635),(1749,8301958157414907936913),(1753,130857387614374),(1755,11437373174605322559513),(1756,15680241429891399680048),(1757,1153054009650970799),(1758,9334921798841399500947),(1761,11806353092076257116189),(1762,68916594074382001775902852),(1763,37782141979249549630447638),(1764,138555176222807),(1768,7932955736241568268438),(1770,11806479192865823432752),(1773,633893309312767021187264168093),(1779,7895918115861831000198),(1781,131957436039345),(1782,1116972981131706408),(1783,8523251547150365376678),(1784,262470492037476332793527459884),(1786,123314344747336099095494722),(1789,114859759342613973703311405),(1795,118207298977924),(1799,549495783079452719),(1801,1130538760830238870),(1802,4949474988139360298996830359486549),(1803,462804790350093481308189430282135533568004),(1805,1108003719927611415),(1807,10330415388002196004872),(1808,1153058410315161784),(1818,1013406683718885509),(1819,25692699239116721896062996),(1821,123158187925568),(1822,1121476580557750358),(1823,3457034751261902909926668778704163414525231110),(1825,136902083264576),(1826,136902083354688),(1827,1540278906014343187),(1828,1153054010859290784),(1829,14942245541958624911366),(1830,1396163716931960851),(1831,15385147574503101579341),(1832,9076879075184429613254),(1834,14020088513049064382509),(1836,32039744295566358048260140),(1840,1012719580079057849254460727304),(1844,72846488530926476014780590),(1845,117107787350148),(1847,1031437027898433672),(1848,9445872508951535943856),(1850,9076879075184429351078),(1851,11363649242107862130708),(1853,8744747577974843482260),(1858,11437373172956055117849),(1860,7674566198024459092103),(1861,1121528813735911607),(1862,9076838533990616129671),(1863,891410524169014998250637664297),(1864,1720443784716410942),(1867,123155503570968),(1868,42041906573284951457934968668837871772),(1869,7932969247039175237786),(1870,15089914069593136472110),(1871,8117414157133615939717),(1875,4612122914324849532953),(1876,609124836788429574634028155030),(1877,11806353092076257017881),(1879,11437445242095434915881),(1881,8215069155850231684807248299835396),(1882,37783101291024319976538160),(1883,1396149973305188390),(1884,477901681466873220910678278303),(1887,462799306878925532512718438117670727499780),(1888,14020088513050138288205),(1890,15089828501747556081668),(1893,1153045214430232721),(1895,1819512527936544812),(1896,10330568516986596392967),(1898,8296352310013454361379438493581316),(1899,32040113230447832239292460),(1902,14020088513049668362285),(1903,12544240884268099321933),(1904,1711436585125814331),(1905,633883637795466583818462560413),(1906,1720442135247331383),(1908,477898356109135971996419629198),(1909,1837526927922528322),(1910,11363649248705133256724),(1911,8376937254509023636203131195768838),(1913,4612077878327770497053),(1915,132506654990502),(1917,11363487112520941248532),(1920,9961593115210722435078),(1921,3062407236757427003399),(1922,9187446928742395822239),(1923,8080529676185585819790),(1924,77380144655275689210273949),(1925,98530332310453589293457414),(1927,7010591510957521100935),(1928,14905446628856175190060),(1932,58337681405931764137042065),(1934,1040445877025013896),(1935,1153054011127603376),(1939,6420241645857945133211),(1940,29319845686869884097708052),(1941,860288145685758111),(1942,968389381894627487),(1943,1099004218327728261),(1946,56497869158021764350659121154313363476),(1948,869299743725289634),(1949,76473782561672966346342588),(1951,968375087236694163),(1954,954846144130785364),(1957,66497856833787026402918545),(1958,7895909108658213396501),(1959,8264965591174996852832),(1960,15089819494548301324294),(1964,9335137992517053178016),(1965,127008761110663),(1966,453138648998012049449500778646),(1967,139104865665236),(1972,7010605009111549714574),(1973,626470504780333200254396809376),(1975,1116993323573371012),(1976,10330559509787341668357),(1977,1116978479696093205),(1980,138555176960124),(1981,10330613552982870097937),(1982,9187577559522687246505),(1984,1117016417478754461),(1985,1117016417277452433),(1986,1843224),(1991,1116971878934913049),(1993,16913186940),(1994,6308091860250353609142682482032660),(1995,633883637721679606424112726175),(1998,14362001432),(1999,106390084249001693230407705),(2002,277330609097686127139799711784),(2003,517249969381982002508503476739809894318124),(2004,37782068102216657152507933),(2005,9335178530961013309619),(2012,1927609368179474524),(2021,1117001570380013670),(2023,17614299400537759427590288122937810964),(2035,2535563671855448907461402672087084),(2036,12987016787981905371153),(2046,136901412257846),(2053,16644833367),(2057,9335137994716412084388)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695797 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3cac13d857f10ed 0xf0c2f7895304e6 0xd9424981e512d2 0x25c449c800b0eb2) (w 0x1f41b381cd12aa 0x32aa0e6c121032e 0x162c3dd80dd1c42 0x9cc26b827b1b02)) (q (w 0x17bc275805700ba 0x25a41e18513024a 0x25c400587590926 0x1f40ec836712aa) (w 0x7340908031032e 0x9cc6418c6483bb 0x122c111805700ba 0x135c08d812503b2))) (q (q (w 0x298409141e589d6 0x3df47108283026e 0x135c0f2858b0f76 0x8941e1851309d6) (w 0x2c22687590926 0xc40ec848b06ce 0x102a091c1cd0242 0x26b405a81378fd2)) (q (w 0x28448b41e58b16 0x1cbc14185f11a76 0xef410582fd0e56 0x7942c584350bda) (w 0x92c30a8a0e83df 0x7ce2428f2b09d6 0x7964d681e503de 0x283a0f7c9ad03e5)))) (q (q (q (w 0xa0c6a981490366 0x17b41de82fd0e5e 0x79434f81ef086a 0x21c3a2863e8293) (w 0x21e21a83bd0f1a 0x3cac2bf8b6516e5 0x291c4588f83010e 0x26b40a48c27016a)) (q (w 0x7740f08123132a 0xd9c0188121039a 0x7ac4b8403183b2 0x176c22240879302) (w 0xc603e8031010e 0x1f401883cf010d 0xf3c03e89708243 0x49c44141238062))) (q (q (w 0xf3c2e5894f1ebe 0x187c09181f50062 0x253a093c1210572 0x1d4a0a4c15f0816) (w 0x151c2a881b7006e 0x187c2288ae50d3e 0x132479640378292 0x3c50c8019002a)) (q (w 0x1cd43b986c50b5a 0x179445b87b51eb2 0x7642458127006e 0xc41e783cb00fa) (w 0x48430f812303ea 0x19a43ec801a806f 0xdc00b800d0026 0x6e09181f50242))))) (q (q (q (q (w 0x33ec0e48f810371 0x13ac04f83490fd2 0xde2c584851e56 0xdc4308f6f0749) (w 0x162c0d384ea824f 0x3dbc7b482308293 0x162c7c0820b017a 0x61c08d81b68367)) (q (w 0x5240d98126836f 0x73a01bc94f006e 0xda093c1d30762 0xf3c090812303ea) (w 0x26b201bc1d90062 0xde0188037079e 0x35c74480810a2d 0x15a409381870352))) (q (q (w 0x193a06bc587017a 0x7642c380d708ba 0xdc3e286690242 0x122c00d8031079e) (w 0x7d401883cf129e 0x48c0fc8a3b0246 0xf3c0e38031079e 0x264a00dc07d0062)) (q (w 0x176c46c40318d26 0x26b403ec62f006f 0x286206bce07116a 0x144428e8e6b1c0e) (w 0x48645780d70a2e 0x572091c5cd11b1 0x5c06b41278b0a 0x35e1b88dbc802f)))) (q (q (q (w 0x1c12049c7770125 0x2dfc2cf414982c6 0x54e0d2815282bb 0x63a0d2c105147d) (w 0x824635418f858a 0x6ce231828c8353 0x167a0e3cb930b3d 0xd9c35141c9949e)) (q (w 0x7761128ea8839b 0x1d1a0f2c00d0461 0x7846b641ef88c6 0x82e34e8d0283e7) (w 0x167a112c20110e9 0x8dc016423187ce 0x3d636f80f4805b 0x3fa079c41f01e5))) (q (q (w 0x371c2cf40ff8c8a 0xb163b58d26851b 0x21f217ec2010891 0x1e643cb4105820a) (w 0xe960888fce86e3 0xada051c1f90145 0xcfc13d42b7821e 0xd061a0827a867f)) (q (w 0x9ea1a1c34304f5 0x8fc13d42418482 0xcce199827a847f 0x9ea1a5c34b04f5) (w 0xf5413d434d869a 0xeee1f2827a8763 0x9ea1e8c3d104f5 0xd3c13d43d587b2)))))) (q (q (q (q (q (w 0xa6614c827a869f 0x9ea19bc33704f5 0x21413d4335866a 0x226044827a810b) (w 0x9ea03fc07f04f5 0x1ec13d407580ea 0x916122827a80f7 0x9ea1e5c3cb04f5)) (q (w 0x9bc13d426d84da 0x9c6138827a84df 0x9ea13bc27704f5 0x90c13d427584ea) (w 0x926124827a8487 0x9ea041c08304f5 0xa6c13d429f853e 0x9ce139827a8537))) (q (q (w 0x9ea074c0e904f5 0xa8c13d42a5854a 0xaae155827a8547 0xa0213dc2a704f5) (w 0xa1c1414281850e 0x95614382548507 0xd52153c28707d5 0xa1c1f44355850e)) (q (w 0x1460858050850f 0x15121ecc69d0a9d 0x91c33743e588fa 0x2a4c17e43e788c6) (w 0x1d7413a868a85fb 0xfae2f08a0e87d3 0x217c75382051155 0x48c1f588b90242)))) (q (q (q (w 0x17244454123941e 0x2faa224ca0f0246 0xef4259847b84da 0xf440b1847f1676) (w 0xf4425d44838736 0x112408b4489869a 0x112642f8204822f 0x11244558ea7006d)) (q (w 0x22e408b888b0242 0x283a01bca0f07d6 0x1f65078e3d00fa 0x31fa08bccd11669) (w 0x48604e834f0426 0xaa46f782411e71 0x13f42e2421387a2 0x19b4335872d07d7))) (q (q (w 0x112439083ea8893 0xfae33684df199e 0x35c4224c5311959 0x131e4398b1d0927) (w 0x1145ff89f114c6 0x4443b0881b02f2 0x2a7453144c981c6 0x1142648bff033e)) (q (w 0x4443b0881b02f2 0x1c7455d419f81c6 0x84011801f06f2 0x2ae41f18b68803f) (w 0x7c0cf819d1066 0x4443b0881b02f2 0x226479a8630833f 0x20cc5328ab907c6))))) (q (q (q (q (w 0x9ea1bcc111105e 0x22645c0834d04b2 0x8a424988c91102 0x27c4088817900ce) (w 0x27e433987a708ea 0x11244fe43e3883a 0x121c1f18a51154a 0x4444f884c706fe)) (q (w 0x21e4556849287c7 0x2c2e78a248893 0x124c31683e28927 0x167c2248b8104ce) (w 0x300423a835d0856 0x66a1f1c415084e 0x4441bc83e31546 0x10542138c01104e))) (q (q (w 0x86c2688cac86f3 0x2ab4532837f1ae2 0xde440d8819160a 0xd7452f86af1076) (w 0x10540888133027a 0x2c522421b884e 0x2c3452e4379949a 0x67a089c35d0226)) (q (w 0x86e09c81ed0436 0x134421386331be1 0x86c500823314da 0x7b4085835d0226) (w 0xf8e1ea84b486ff 0xcde1a18337058d 0xa0a20acb2f15b5 0x1d3c1de4449816a)))) (q (q (q (w 0x14c06d449384e6 0x924152405381be 0x9cc0b283bc81b7 0x13261a780c2898f) (w 0x95c163836d0425 0xaac154833f0666 0x10947d4421384ea 0x62405f807c84af)) (q (w 0x2fe0e881d5030e 0x1672265c6db1061 0x105c38d44cd848e 0x13b62a685be89b3) (w 0xc7c6848f111d6d 0x3d3c7958434863f 0x13f64d18245047e 0xa92239c47312f9))) (q (q (w 0x1322280c3bf0de2 0x1b8c56044c980fe 0x26f41c1450388d6 0x85c13681cc8a23) (w 0x4c00b41cd8882 0x90413d400d801a 0xb1c11f80c28027 0x54200bc26f00ae)) (q (w 0x25b4525415184e2 0xdc6006824706e2 0xd0e36183430e25 0x3b8a220c33f058d) (w 0x5c1524517842a 0x54007807c802f 0x2ec224400f8032 0x27c1a082ee802b))))))) (q (q (q (q (q (q (w 0x90c33540198486 0x30a224c7490d9a 0x12a2170c2e105ce 0x59435342e7847e) (w 0xb9a28ec3cb04e6 0xb9e57283cb089e 0x11620cac1950a19 0x14c06e80a10172)) (q (w 0x2e605e800e80a7 0x6043b7836307f5 0xcc443388250fce 0x6636680188303) (w 0x3682020c4df0081 0xe3c39e869f09e2 0x1cec45443fb8722 0x118c336866b099e))) (q (q (w 0x29bc6098c9a889f 0xa8a22cc5fd155a 0x48a1dcc3b90de2 0x48e1a58cb500a6) (w 0x48e091857d0fe1 0xaaa297c34b1e31 0xd2c044852f08f6 0x224061447b87a2)) (q (w 0xccc6ed45318696 0x259225dc2150976 0x9243764533857e 0x14ee1b483908a6f) (w 0x7fc04f834101bd 0x15067f489468a7b 0x88e1118ae91b41 0x151e0928c81072d)))) (q (q (q (w 0x1ffa111c00d0445 0x1a822a6c463085e 0x204020454f8d3e 0x8dc2a7404184a2) (w 0x7ce19581f28103 0x1d3202ec05d0505 0x105c664415782ae 0x392c0998d6a8aa3)) (q (w 0x9ea2aacd730ce6 0x9240614569848e 0x2bec01b45758106 0x11fc26340378d4a) (w 0x160c05c80dc898f 0x16061a780b983fe 0x160c05c8577001d 0x41c5254587869e))) (q (q (w 0x342298c46820f 0x15dc05e81368b3b 0x4de00681ff02c6 0x18cc32383a11be9) (w 0x15de45185aa8743 0x8042258bc11ed5 0xd7c03145a5801a 0x16b62e8897080c7)) (q (w 0xa425f45b18b9e 0x225c3f682ca8b67 0x2c1444a816c8b6b 0x1a0b6c81b1042) (w 0x119c31a84951592 0x2145958586800f 0x7ec0f3894f132a 0x1cdc7d5408583b2))))) (q (q (q (q (w 0x7e4042897083cf 0xe0c77685b2810b 0x253a0fdcb051416 0xc5c05ccd010172) (w 0x7ec447849b11e2 0x17d46fa8ae31d3a 0x4445068a4d0bf6 0x7ec3f14587845a)) (q (w 0x17d46fa8ae31d3a 0x2e22d9c0630bf6 0x2e611683170636 0x13a457486c509b5) (w 0x3842d584cf0a12 0x11415b814b0986 0x2ab442b817900ce 0x28c4478891160a))) (q (q (w 0x2cac11680b91d56 0x21452685bb037e 0x205c3fb800d0222 0x29342fd85f31bea) (w 0x28e2d8839b141a 0x2d322dbcb2b0171 0x29340bd4007800e 0x1c207841b141a)) (q (w 0x16dc24c45bd8b76 0x299431a888d132a 0x216447d869b110a 0xd7423385bd0c66) (w 0x29342fd85f513ce 0x16de04286f7141a 0x253a2dec6330b65 0x16061168d010b02)))) (q (q (q (w 0x265459586330b0d 0x16c4042846108da 0x2145068a4d0b7a 0x28a042c5b10222) (w 0x16dc042846b0c66 0x30bc4ec8a5e810b 0x4441ae88230fda 0x103c20d817a8147)) (q (w 0x224c3228db882f7 0x5ec18e86df0932 0x1c20687a10d56 0x283452685f308ce) (w 0x2e0c59386fe800f 0x224c17886df121a 0x191409885b3032a 0x17d42f980630c66))) (q (q (w 0x3742098c00d0bf6 0x1e6c136880f0e7a 0x58c595875f04c6 0x1cec6e8417b801a) (w 0x291c277827507d2 0x58c0bd8a430d1e 0x4c422d846d132a 0x1c4f385b10222)) (q (w 0x122c2f985bb0f96 0x29445068a4d0c86 0x7e42d64007810a 0x346c003c5cf000e) (w 0x1c2dd802a810b 0x17fc68d4007810a 0x23c2e780071302 0xdb41e040078b9e)))))) (q (q (q (q (q (w 0xae0068f2b058e 0x17f4042c5cf1a35 0x317418787ee8263 0x122c5288ca11b0a) (w 0x291c2ff89810c86 0x4c452a85c7143a 0x5ee00685f3000e 0x136c0dc818700f9)) (q (w 0x245c36280a107e6 0x98e2c48b2b03fe 0x1afc23c8455001d 0x7fc1e2800e863b) (w 0x2cac1168cfd04c6 0xffc4a743c5801a 0x22444ca8857078a 0x29340bd83a10c6a))) (q (q (w 0x17fc4c08111141a 0x29542e38a1d148e 0x4c62f980070262 0x1ac14480af0fe5) (w 0x1b846848ae31d9e 0x3bec340817907fe 0x2c1442b88070f4a 0x223444788911bea)) (q (w 0x18d41d0863317a2 0x7e45068a4d000e 0x287408885fb0bea 0x173c2d681310b8e) (w 0x662298018800f 0x2be1ff885b1245 0x4c63a182491e5d 0x28ea0bdc6930da5)))) (q (q (q (w 0x1e2e780070b96 0x19da144c0a1001d 0x341cc82011526 0x30c03a830a8743) (w 0x1034114852f054a 0x1d61a58a6315ae 0x356c26c842915c5 0xfce2148700878b)) (q (w 0xffe10084810971 0x2fa229c0111329 0xf4426344819526 0x2ec06b82c6898f) (w 0xb1c6488d3289b7 0xef439b836d04da 0xf4423f81631566 0x664617452f801a))) (q (q (w 0x96418681d5025e 0x305415d419986ba 0xb44010843102f2 0x4445318ad70c62) (w 0x12022c3c8891082 0x4bc52f82c9003a 0xbec15d8c2f165a 0x21cc5328a851042)) (q (w 0x1b6c2c3886b10e2 0x1a64006820106ba 0x27e45e88cad11f6 0x17ec5068a4d000e) (w 0x196452885ff1302 0x1dec3238c29132a 0x28ec2e38a1d12e2 0x14bc3fb42fb8b9e))))) (q (q (q (q (w 0x27e42f982fb13ce 0xbee2e78a3b000e 0x338453687391c35 0x13bc3ad86d90f56) (w 0x4bc16682328a5f 0x2cb435889e90dfe 0x1e8a119c2f104e2 0x1dd40c48ce311be)) (q (w 0x8e426a8e36859b 0x29b43d68a5f0e2a 0xaec0888df10862 0x2a4c16682c68473) (w 0xaec11982390592 0x1a3c52384ef0a5e 0x22240518911126e 0x191c3198bd1195a))) (q (q (w 0x283452685f30c8a 0x112c2fd85f50ef6 0x8041ae8a4314a2 0x1c4fc8c29132a) (w 0x28e00685ff1302 0x34443a5853d09b5 0x159c4a78d010696 0x8ce00682010abe)) (q (w 0x28ea11cc09f0901 0x31f422040a38146 0x11fc0b18483059a 0x112c31a89950402) (w 0x28c4f3800d07a2 0x28742ff89810be6 0x28e00389f91476 0x84c79f80831bd9)))) (q (q (q (w 0x28a218c00d04ea 0x173c2e3897105f6 0x43452f81da8147 0x2c145328a6315ae) (w 0x37d423b881b1032 0x17ec3238633195a 0x4b20edc35d0bfe 0x35c5bd8883013a)) (q (w 0x112c6a884b30582 0x76a096c00d0402 0x25c43bd8a0d149a 0x156c37741db943a) (w 0x29443498a471b0a 0x11fc0b181d51942 0x260431a89950402 0x279c4fc8a1d0bfe))) (q (q (w 0x171c52880a303b6 0x28e2e780071476 0x11fc0b186a9122d 0x34420edc2111656) (w 0x2845f681b9030e 0x112c23f81db059a 0x512050c94f0422 0x516006844b07fe)) (q (w 0x30a44f383d103bd 0x112c1a68145132a 0xe820a2c00d0732 0x341cc844b05fa) (w 0xb1c0c7891683bf 0x1a445238b19152a 0x265461489e70ebe 0x4ec521814503be)))))))) (q (q (q (q (q (q (q (w 0x2cbc1cc8d79082a 0x112c4b885f30146 0x171c50e85ff1302 0x1c2e789f91476) (w 0x173c51d808f001a 0x23e2148df0800f 0x3d2a051c2010905 0x1a09dc4470422)) (q (w 0x37ac06d40078b96 0x3cfc34384f500fa 0x195c13a83e909ee 0x1b7c67f40db8ebe) (w 0x6f425586fc828b 0xce006802f0066 0xce41a284b103b9 0x854327803301be))) (q (q (w 0x361464a418f813a 0xcfc79c41dd8dde 0x27da0efc00d1816 0x234c00342c18d26) (w 0x171c10d8a1c800f 0x208c70f817300da 0x8244a78fe911ce 0x1c2dd8011132a)) (q (w 0x4240f68a0d149a 0x208c10d81728023 0x2942166c8e71b16 0x464b889810022) (w 0x7540e985c10811 0x9c42ad8a93058e 0x31746c284491ca2 0x1d6c52184af0cae)))) (q (q (q (w 0x31420e9c00d09de 0x44c1bf821b0b22 0xb32089c10903da 0x74a10dc10903da) (w 0x346c61489950226 0x293400385bb0022 0x25c451d8981141a 0x10ac3b88d1a8023)) (q (w 0x260451d801114aa 0x36c218401192e2 0x4600889e707a2 0x1f206dc78f1439) (w 0x92416381d381ae 0x2d4142827b0486 0x8241a580dd0176 0x290c4a78d010abe))) (q (q (w 0x44c4ca8fe90c96 0x1c2dd8c290436 0xe6c0f68a0d149a 0xb3652880db001a) (w 0xbee12080830185 0xdb413682c7067e 0x11fc55983bd006e 0x18d44ca8163098e)) (q (w 0x3451d83d10ebe 0x28ec4b882cd13ce 0x3412008c0111302 0x940ce80970bd6) (w 0x20dc2b1856705a6 0xf845d0840516a6 0x4452a842b1a36 0x29445068a4d000e))))) (q (q (q (q (w 0x26040848a3b03da 0x1fc65b401192e2 0x2f40ea8ccf013a 0x1932012c34b0402) (w 0x1abc3f68aad19a6 0x23746c58633027a 0x4443258f2911ce 0xb1c5498cf2806f)) (q (w 0x56c0c380d70276 0x7dc4a78d010246 0x8045958233006e 0x29340038c29132a) (w 0x28ec0068a51141a 0x25c400885c7143a 0x2a4c044864880ff 0x7dc4a780bd004a))) (q (q (w 0x26541008233006e 0x283452680071852 0x28ec2e38a1d14a2 0x4403f804b12e2) (w 0x56c2e24037801a 0xcfc199802a80ff 0xf443af80a302c6 0xdc04ec9e70fee)) (q (w 0x9a01bc0111476 0x2f445528cbf1b16 0x1aac60240a38c5a 0x90c04f8a8505de) (w 0x12e422d8a931d22 0x28c0fb894f0696 0x10a4521885d165a 0x1dc4347840d082e)))) (q (q (q (w 0x383c3c78a1d0222 0x28345268007148e 0x2654100876b14a2 0x9a051c00d0c6a) (w 0x23746c58a6f1736 0x14f47cb40279986 0x159c4a78d010696 0x265410080270abe)) (q (w 0x343b8840d0c6a 0x1ce40e585c4804f 0x13bc6808ce101aa 0x12e4549883d013e) (w 0x9c0fb894f0696 0x171c50e8771081a 0x265410080a30eb6 0x4400386350f86))) (q (q (w 0x28ec528803714aa 0x4404e800d12e2 0x157c73840119476 0x7b4089864b1486) (w 0x1c5268a0d0436 0xd342e38a1d0b76 0x150c2458b2f1302 0xb1a013c35d1302)) (q (w 0xdb4136807d05f6 0x11fc55983bd06de 0xf441a68163098e 0x9c4f387f7001a) (w 0x9e00889711476 0x2a4c36384f90aa5 0x2cac1ff84b9122e 0x2cbc225834d0402)))))) (q (q (q (q (q (w 0x9c0088d790916 0x44468d4037801a 0x28c01b84528147 0xf0a01bc9711476) (w 0x2f7c03e80d584e6 0x2b7417780fb0482 0x1b1c0d681af0346 0x307425a8f390732)) (q (w 0xdc4f3875f07a2 0xd34245844b165e 0xde00680270022 0xc5207dcb491ab5) (w 0x3c9c01a41138332 0x20c0094035801a 0x333c61f807c8027 0xd406082850026))) (q (q (w 0x28741cd86250226 0x8ec2688bd08027 0x333c3d48a01003a 0x28345268007025e) (w 0x245c01280128183 0x8041a681d10316 0x340429e40138b8e 0x330c300855f129e)) (q (w 0x2a4c5358a5f1b16 0x2f44291801308b6 0x2cb42068a0d0182 0x383c2148c01107e) (w 0x1dac07d8417148e 0x293452a80071476 0x4e00685c7143a 0x62c29e815b1875)))) (q (q (q (w 0x160468085891a22 0x25c400981f7129e 0xdc008834d1476 0x4e00680270402) (w 0x142473d803d09c1 0x1b9c01a829f0e1e 0x15bc5338113171e 0x96277875b0c4a)) (q (w 0x3a340628a751b65 0x94007859b1e0e 0x1d6c100834d0966 0x24c42c68c40804b) (w 0x14bc09787ad0b8a 0x13bc3ad876b14d6 0x14f406080be806b 0x1624044883f196a))) (q (q (w 0x11d40128c01165a 0xd34526803508b6 0x10a420b840d0402 0x1c51d876b01f6) (w 0x960068a1d14aa 0x148c76b84750069 0x105c5068a4d004a 0x28ec3b580fb0852)) (q (w 0x9650e8a55000e 0x1624688859b00fd 0x940fb894f0b02 0x4c3ad85c709de) (w 0x441a68a3b12e2 0x3002008c037004e 0x42009c4170852 0x28ec3fb89710146))))) (q (q (q (q (w 0x4651d8027013a 0x17140e0858d1749 0x291c097875b09de 0x1c233826914d6) (w 0x29440fc8a0d149a 0x25c42e38a1d0222 0x9651d801113f2 0x239c1fb8cbf17a1)) (q (w 0x9e4108823112a 0x1cc55688dd1fd1 0x20540a5800301ca 0x3afa01ac0450ff2) (w 0x223c5828aad056e 0x30bc022803507ee 0x4440fc802702f2 0x2ab475f40358c6a))) (q (q (w 0x287201bc8dd1b16 0x294401285c7006a 0x283452680070b76 0x28ec4b8801113f2) (w 0x1fb42da8904804b 0x232417a8045003e 0x370c24d8c2f02f2 0x223c40d854b114e)) (q (w 0x287408a87610c96 0x283452680070b8e 0x4244fc841d03f2 0xa429284c2803f) (w 0x2b5c2d485af0c96 0x208c5828aad11ce 0x3aaa01ac1111036 0x302405c8565109a)))) (q (q (q (w 0x5e40368a5f1802 0x4f43198581006a 0x29b4031841b1656 0x119c5a6862d132a) (w 0x283452680071852 0x3a9c52a811103f2 0x2f4415a87fa807b 0x192c31686330a4a)) (q (w 0x239c16587a50b5e 0x208c5828aad112a 0x4440fc881b1042 0x16d45e887fa808b) (w 0x23242b280cd112e 0x2ffc01b80e50c96 0x30bc0bc806900da 0x6fc5958581008a))) (q (q (w 0x283452680070b76 0x295408886f703f2 0x28743fb803d1d4e 0x7c4c089f90b8e) (w 0x4451d8971004a 0x2ab478185a88023 0x2a9423b881b006a 0x18b43258633195a)) (q (w 0x7b4088821b197e 0x67c40d8c2e804b 0xd60f681110ec2 0x290c11483851929) (w 0x1c742678e771842 0x2c1455685a90b5e 0x28740888b5114aa 0x25c41b819a807b))))))) (q (q (q (q (q (q (w 0x229c40080e31192 0x1ac3198aa517fe 0x5e465f862d0c96 0x206c46e8cdd185e) (w 0xfc01a8427007a 0x287401281ed0222 0x16ec0038a4d141a 0x21bc73b40258c6a)) (q (w 0x294201ecb05155a 0x3ae2012ca3b004a 0x2f42b882250f9e 0x8440ed8917050e) (w 0x1160068b2b0896 0xf7405082870259 0x114311857d091e 0x1fdc006894f0422))) (q (q (w 0x1c50e8111007e 0x944c08a3b14a2 0x25c400889f90f1e 0x269c6c28282808b) (w 0xdb405e80b50de6 0x12e44d28ee90672 0x10dc143816308fe 0x32843fb800d0422)) (q (w 0x29543e18771081a 0x44401f894f008a 0x28ec5288007143a 0x27e43c780251302) (w 0x2112012c9710022 0xd52022c41d060e 0x75406e809f0622 0x2f42b8855d073e)))) (q (q (q (w 0x340ff891709d2 0x1a62478ca080c7 0x1a43fb8b2b00c5 0x30bc0bc812f00ce) (w 0x122c5068a4d004e 0xfc4a78ea714aa 0x7e402289810222 0x440038a511476)) (q (w 0x944b8878f143a 0x2fcc23f8286804b 0x2072013c00d17ba 0x38fa022c9e7050e) (w 0x1141ae813d0266 0x25c45068a4d13ce 0x253c01e8da280c7 0x10340d280271486))) (q (q (w 0x29342dd81bf006a 0x27e40038111141a 0x28ec5a88a55165e 0x171c50e801112e2) (w 0x9e51d87f7004a 0x28ec013848b003d 0x58c2d2401f92e2 0x804189828708fe)) (q (w 0x18cc1054027801a 0x1dfc325862d0a4a 0x2ab453788e70b5e 0xd63b5881b1046) (w 0xd4406f8cb50471 0x4bc4a780670b12 0x4446178f7b02f2 0xd2034c00d0402))))) (q (q (q (q (w 0x1c034881b007a 0x10a408886f7141a 0x43425e40698ee2 0x16a42d7877f0e3a) (w 0x4445828aad14de 0x116c4528e8e80db 0xa1c44c84b31802 0x3a6c4fc8a4d13ce)) (q (w 0x25c4003806d10f2 0x9c52a876b0dee 0xd4468881870402 0x1b64a7858913f2) (w 0x21cc6008b1d064d 0x279c02280631132 0xf443c8a0d149a 0x1b474d89710222))) (q (q (w 0x16241a88d11030e 0x103403481f7129e 0x29543b884170852 0x440038201004e) (w 0x171c50e8a3b004a 0x27e400f898112e2 0x98a013ca3b0fee 0x167409b80458096)) (q (w 0x2bc4f3894f00c7 0x8a41f54069969a 0x16a438e858d1842 0x4440038b05155a) (w 0x11409b89e680db 0x3dec600894f14be 0x206c56a8cdd185e 0x10345068a4d111e)))) (q (q (q (w 0x2954034840f0836 0x1a608881f91d4e 0xf452186bf00d9 0x3a9c52a811100d2) (w 0x260401387f7000e 0x942e38a1d003e 0x172c0088a3b12e2 0x19b411386d4800f)) (q (w 0x4626f82490aea 0x2a4a00fc00d058d 0x345e94025801a 0xf600684ea804f) (w 0x2faa034c00d042d 0x34644406d801a 0x1fe006850a80e7 0x348204ec00d1349))) (q (q (w 0x3427440a1801a 0x2e60068d508147 0x3ce204dc00d0135 0x3479540c1801a) (w 0x3ee0068b8c81bb 0x102a086c00d1eb9 0x346234113801a 0x48e00685c2822b)) (q (w 0x3ba2096c00d08f9 0x343784137801a 0x52e00682e88277 0x3c220ccc00d0939) (w 0x34407419b801a 0x68e0068578833f 0x1d520d6c00d0d09 0x3401641af801a)))))) (q (q (q (q (q (w 0x70600687d6805b 0xf920e5c00d15d1 0x3405f41db801a 0x84600684ba817f) (w 0x145a10bc00d08f5 0x341dc421b801a 0x84e0068212844b 0x5a119c00d066d)) (q (w 0x340e64017801a 0x360068500839b 0x12da003c5d1000d 0x9c100833f004a) (w 0x8540ef82108473 0xa6014863083bf 0x2f42003c5cf000d 0x24ac59685af07b6))) (q (q (w 0x21cc3f681e3163a 0x78e3b58d7310d6 0x2922108c3490225 0x285211dca171d4e) (w 0x68454442418cc2 0x7a40b841a18856 0xed400a81d483d3 0x29543c78f5e802b)) (q (w 0x2be2124c0070487 0x1fb44154263800e 0x383c1d283c51be2 0x3a7a134c1110ed6) (w 0x43400f8f6f0312 0xf4403684b3067e 0x15d47b7429f88fe 0x265414f833318fa)))) (q (q (q (w 0x279c14fc3d10c82 0x29345068269056f 0x1c51686590be6 0x260410a85f70c0e) (w 0x27e43c78a1d0c16 0x1c516863d1476 0x23c6c842698bf2 0x4443b5835d074a)) (q (w 0x87c15b808f8b1e 0x19645268a0d1812 0x1c516878f143a 0x181c4c082150c7a) (w 0x28b43c78a1d0c16 0x98c51d85f3000e 0x340409781e8856f 0x208c10983c300ce))) (q (q (w 0x24ac1e882750eba 0x124606835b13ce 0x1dac084842b0342 0x2b02024ca430d5a) (w 0x37c4084ce8510f6 0x11c20b8429028a 0x11e30381110ed6 0x379c0788a5b0549)) (q (w 0xf0c23f80c10946 0x37b41b7807b1bde 0x77c3ae82130106 0x85400383d104ea) (w 0x283402386088183 0x1ab40038a2d149a 0x279c31e8a511486 0xadc02489810182))))) (q (q (q (q (w 0x291c51d8007145a 0x9244fc826304d2 0xd5a023c97114a2 0x98c51d80470bee) (w 0xfcc72c40478492 0x64c49587ed09b2 0x3c7406240498ed6 0x294327818f0066)) (q (w 0x62c507812709be 0x75408681d1030e 0x195c7ad875d042a 0x62400f403388fe) (w 0x12cc26f8e9f044e 0x39d401983b51ede 0x1d7410a865700da 0xd7c6c8403388fe))) (q (q (w 0xbc4024877d1a26 0x294432089950066 0x28b42c7876b0be6 0x26043e68a3b000e) (w 0x17dc604821f0c16 0x28743038a0d149a 0x196433a877b0f1e 0x302410f808f13ce)) (q (w 0x196433a8a4d141a 0x181c0038a2d0222 0x18f43c78a1d0bee 0x1f846508007145a) (w 0x25c44fc8249008e 0x233476a403394a2 0x3ad476781fb046a 0xdf41c1819506c2)))) (q (q (q (w 0x44420f84cb0f4a 0x11e28688590b1e 0x4440638d69129d 0x25c450e8ea71476) (w 0xf644028dd48093 0x3b3c6c8835f032a 0x12435686b5043e 0x17dc46b8859008e)) (q (w 0x2874088858f0c0e 0x17cc5268a0d0f1e 0x122c3bd87c50ed6 0x28b420f8641132a) (w 0xcc1248971000e 0x1c516863d14a2 0x28740888a828067 0x37c436f81088093))) (q (q (w 0x10a420b863d1cb2 0x296003860e811f 0x3b4414b806f090d 0xd841bb8e7504ea) (w 0xbe44f38aa70eba 0x23c1788cd1043e 0x2b8c604850d07b2 0x195c31e85510f06)) (q (w 0x208c4288a851252 0x232445f8b1d1486 0x300c2d486ad0d6a 0x29450e81110b1e) (w 0x28b44b88a4d141a 0x1dac5288033000e 0xc02060ca470492 0x1acc0528a1d0222))))))))) (q (q (q (q (q (q (q (q (w 0x25c40038a2d0182 0x9243b58a510066 0x2960038a2d0c6e 0x249c55c878f0091) (w 0x3dba024c007145a 0x187419f810d0022 0x1a4c1e8829f0966 0x344c22d89e705e2)) (q (w 0x2a1431e8e91011e 0x28ec4ca8a9b117e 0x18bc2c786410b52 0x1e3c4c08a1d0222) (w 0x290c206842b0d66 0x2e6c2a887830efe 0x25c45268a0d0092 0x2944fc876b0ef6))) (q (q (w 0x1c51680330492 0x1c516863714a2 0x107c0248b568023 0x25c401982490022) (w 0x8c27684be8023 0x16ac40d88cd02ea 0x163c088817f01e6 0x167c33085f70c0e)) (q (w 0x80403684b28067 0x11fc5e080a08093 0x3e04724408f8402 0xd343e0821b1b76) (w 0x28741ae8ef31302 0x1c51680110baa 0x21e2052cd8314aa 0xe9474286531abe)))) (q (q (q (w 0x28742c780a508b6 0x28b45268a0d0baa 0x295400389e712e2 0x2a244c040a59b06) (w 0xa1c43c819b160a 0x1f0452a80a50386 0x98c51d8a9b1b06 0x6fc4fc8011148e)) (q (w 0x25c44f3814106ba 0x92052c007145a 0x1ba448b821b0e1a 0xa1c1a6871109f2) (w 0x3bcc4c084d30336 0x16143e085d5143a 0xbb452a82631476 0x28b44f3835d014a))) (q (q (w 0x2964fc8011000e 0x35541a88703129d 0x1e1c46486ab1046 0x295400887c102ba) (w 0x1c516858f1b06 0x3c7c48540c192e2 0x1f0410d86911486 0x5d44c28e9e818b)) (q (w 0x1c4047812f1ede 0x284253894f0312 0x3ec26980c506a2 0x12242c280c11302) (w 0x163c088847f0f82 0x28b400885d5143a 0x86a062c971000e 0x362063c7c10cbe))))) (q (q (q (q (w 0x3dbc1da8e9f1dee 0x28404784a70312 0x3044c080fb018e 0x175450e80c5148e) (w 0x2a6c2c287c10912 0x29423f82631476 0x23e4fc8011037e 0x265400386411459)) (q (w 0x5040a3408f811e 0x179c167885c814b 0x1e042818ce50936 0x29bc542889516ae) (w 0x1dac40d88191042 0x40402781808183 0x274c17b8b0514de 0x119c69680cf10f2))) (q (q (w 0x107c1ae81411b6e 0xb1442e404f8ed6 0x225426c85e705aa 0x2c143ea80f3150a) (w 0x144440d88191042 0x3d7a062c41f02ea 0x2d441ab40c78baa 0x18bc51d80c714aa)) (q (w 0x33e0038a2d1302 0xc9440d81fb1d9d 0x5b206cc11102f2 0x8c71b40f1883e) (w 0x3c40b98ec50042 0x163c088841f01b2 0x1984303850d10b2 0x13541c48a428043)))) (q (q (q (w 0x38dc0c682eb05c6 0x61c11780a90372 0x33ec68880890a0a 0x44c04f83491b3a) (w 0x4bc0a08ec513ce 0x14342c78111083e 0x253c33085f30c0e 0x175450e802103ea)) (q (w 0x161432089950406 0x18dc31e862f1476 0x28b400880cf0486 0x25c45068a4d000e) (w 0x3dbc0e8409f811e 0x4840c589e701ba 0x1bdc2c0804f0a7a 0x840fa894f032e))) (q (q (w 0x27c06280670c6e 0x175450e81110c7a 0x161432089950406 0x90c516862f1476) (w 0x23c0038011019e 0x2a65068a4d12e2 0x52c43583ef0305 0x3841b08d1106fa)) (q (w 0x2a4035806f13e2 0x7d44a7809f018a 0x235c42a88290042 0x4442c786610c0e) (w 0x26542c285d5143a 0x190431b863d1476 0x28b45268a0d0c5e 0x90c20f819712e2)))))) (q (q (q (q (q (w 0x23c0038011019e 0x16241a78d108023 0x8e4199806c811f 0xcfc00f4027804e) (w 0x27e61a801e80db 0x4da054c025017d 0x360c52a40c5816a 0x28ec2ee8010819f)) (q (w 0xc340eb401184c6 0x25c169838081b3 0x20040c2800306c2 0x7c45558aa5105a) (w 0x181421581ed1aca 0x3a441fc85eb0c6a 0x2a144718b37033a 0x248449487ed106e))) (q (q (w 0x27fc5158b4f1256 0x7b40058a25144e 0x18142158b0f12c6 0x440038055145e) (w 0x18bc0038b0f1e9a 0x83a001c00715ea 0x71c50a40978b3e 0x25f404b842b0bb2)) (q (w 0x1c00185331442 0x18f468940038022 0x24ac31b82bb0f02 0xdf443587ed150a) (w 0x1dac36d835d1c1e 0x3862ed8010812f 0x176400840038006 0x15602a8a2e81e3)))) (q (q (q (w 0x2c2a079c571001d 0x15207dc40d01fa 0x1c00881018c5e 0x1542cf80f1142a) (w 0x42084c0070022 0x176c084410d8bc2 0xcfc01541098022 0x11fc1008c7d0092)) (q (w 0x20c03d807c8093 0x18dc0fa804e8107 0x13e0a08641028e 0x28ca04cc0991441) (w 0x1d42a041218476 0x232455687ed11ba 0x4400387230016 0x20fc01440758736))) (q (q (w 0x383c0f180131842 0x440058a25144e 0xd742fe8111000e 0x1a3c3b88429082e) (w 0x1d464d85af0e2a 0x4440058a250006 0x4240788a130bfa 0x23aa009c011000e)) (q (w 0x1243bf8149003a 0x2374319862d14de 0x7dc2b38fe9157e 0x263423f8217128e) (w 0x1d642fe876b0c6a 0x424001801313ba 0x1c8c0788a130222 0x27b43498011000e))))) (q (q (q (q (w 0x2c0038a21144a 0xa631780138022 0x396203ac6071cb1 0x10a403a8c030d66) (w 0x1dac04b8e0f082e 0xdd451a8a030b1e 0x1d60058a3302d6 0xccc256833f013d)) (q (w 0x4c42ba87330e76 0x3d3c45083bb004e 0x11fc3ac83bb0092 0x2c5198641131e) (w 0x27bc349807513be 0x4c0148a33142a 0x42400180110016 0x18bc7ce400381e2))) (q (q (w 0xa629980070027 0x18bc04c40038006 0x42400180f1000e 0x181c31e80468093) (w 0x28d450a86610bee 0x26409080491406 0x1dec008800b000e 0xe084800301e2)) (q (w 0xa2009c0130a65 0xa618280038006 0x28e4014810d075d 0xc07881090ef6) (w 0x3c4509400381c2 0x1c0fe4029800e 0x262023c0110006 0x4402a80470bb6)))) (q (q (q (w 0xa601485a3000e 0x11e008825d0005 0x3840238e3b0051 0xa410c8010808f) (w 0x361c027404981c2 0xc37b89df146a 0xa4023859f1d4e 0x4401d8ffc80eb)) (q (w 0x11c014859f1d4e 0x18f4010403b8092 0x3a9c5018a350043 0x167c02386610bee) (w 0x5ca04bc0290092 0x223c40d8495184a 0x442ed80968133 0x24b458a86d0812f))) (q (q (w 0x54c2c48089069e 0x176c0ec800b087e 0x25c008800302d6 0x2945e44097808e) (w 0x1ebc3dd8dc900ea 0x440148003012e 0x13c4ef4075808e 0x1d40fc81eb146a)) (q (w 0x1ebc02386f71b92 0xa400180970f76 0x1c7bc404f8022 0x4400180970f5e) (w 0x27e317802880eb 0x285412085f70041 0x27c5018a350bb2 0x4404b87bb008e))))))) (q (q (q (q (q (q (w 0x8603a80290006 0x14f44968f4f0055 0xd3c2c48089196a 0x7e4222843f02a6) (w 0x11c0b5802103b2 0x1d6400180970f76 0x86008804f0762 0x482027c04300f9)) (q (w 0x3c4008800b0bb6 0xa402480470072 0xb2449583f080eb 0x3d3c1c181130fda) (w 0x7620f801d045e 0x38dc019822b0d75 0x14342c784bf1d8a 0x17dc303881111fa))) (q (q (w 0x167c088841f1226 0x263c4be8949003a 0x2bc3208b870dee 0x181c40888fd0d22) (w 0x17dc2c7876b0c7a 0x167c088841f1226 0xec00180110bb6 0x11c03a8021013e)) (q (w 0x28d2001c0290092 0x3694001401d8bb6 0x4c04f8011003a 0xe00885db000e) (w 0x287a003ca5f104d 0xccc03640119b06 0x460088a148027 0x3ca00ec0dd19e1)))) (q (q (q (w 0x2e3c18e40218afa 0x159c06940298e92 0xce03881f7065a 0xd440d48cb500f9) (w 0x1dc029403b8412 0x274023ccb500fa 0x162401d40498042 0x11e01080468077)) (q (w 0x3b92029c60d1999 0x18bc512406d8cfe 0x25e199801e80eb 0x27e00182472025) (w 0x19aa052c56d003d 0x13b478540af8a3e 0x27c42ca8e4d1c8e 0x3860a08d73113e))) (q (q (w 0x1e32078c5290415 0xf2c15282a90276 0x25c2079c00304e6 0x9dc03e4109852a) (w 0x43600184630a6e 0x118c16e82e1015d 0x2be00182470186 0x88a03bc0770355)) (q (w 0x2c1c2b0872b024a 0xc29c845108de 0x6c418480a48223 0x8464380bd162a) (w 0x188c00c81ff0146 0x91c2318b2b00c2 0xcc200cc0030112 0x18b4078402190d2))))) (q (q (q (q (w 0x2f8a030c6330c96 0xc45940a5893e 0x7dc66e80a481e3 0x2bc04b40a58bf6) (w 0xe4403d83690186 0x91c23182370102 0x122040c00307aa 0x80429c8b2b01e2)) (q (w 0x114408340498006 0x17cc2fe8a550d7e 0x91c3c88a1d08c6 0x2db422740978006) (w 0x41e0018aad14de 0x32c408b856509cd 0x24c45688f9f1dca 0x41c447887911ba))) (q (q (w 0x104c211862d0c66 0x91c0fc8ba7081a 0x385208bc0030ed6 0xf54090c38f0a3e) (w 0x1dac08b89f9046e 0x29343c88a1d08c6 0xc5288097048e 0x18d41f58994812f)) (q (w 0x28b435f8a4b0e72 0x91c04b859f14aa 0xc5288791143a 0x2dc1168076812f) (w 0x2d8c04d894f067a 0x165c07e824d00fa 0x79c23386890722 0x199c22a87a10f46)))) (q (q (q (w 0x17f452a86bf08a2 0x1e4450e84630be6 0x1843bf40778006 0x13fc473892b00c3) (w 0x7e43b58ba70846 0xc2318120816f 0x287432c80b68243 0xa9c03b8a4d0f22)) (q (w 0x35cc04b816b0916 0x49e08489e714a2 0x159407382ff16c5 0x52c38386108263) (w 0x344405180bd0aba 0x4c44a7848f008a 0x18b4526864b0c66 0x7e43c88a1d08ce))) (q (q (w 0x118c35f8455045a 0xc7a022c00308a2 0x208c56887dd0aaa 0x239c6c588971102) (w 0xa45238261008a 0x11440fc8a4d143a 0xc3c88635132a 0x167c52a8a2d0cce)) (q (w 0x122c1538077024e 0x25c5288791143a 0x4240b58d7313ce 0x105452a40298006) (w 0x1e4450e85f30bfa 0x1dfc5f78782808b 0x23fc23b881b14de 0x18046568bd10a1a)))))) (q (q (q (q (q (w 0x28b429c803b129e 0x2934316862f0c66 0x18d44ca876b14a2 0xec7c740778006) (w 0x18d44ca8a5100ee 0x26543178a2d0a72 0x11404b86590c6a 0x295452889f9046e)) (q (w 0xee0018791143a 0x13ec7278eaf148d 0x2b0431986d90416 0x1aac16c8cc50c5a) (w 0x18bc3bf8783145a 0x65c52686590ed6 0x29444fc8237008a 0x22043c88a1d14aa))) (q (q (w 0x2a1446e8a6f11ce 0x25c014803b11b6 0xc6b9810913ce 0xc11b81a48077) (w 0x294401489f90076 0x292c39c83ea8053 0x45c52a803b8d7e 0x29343c88a1d048e)) (q (w 0xc528862f145a 0x6140378006808b 0x358c44d83f501c6 0x14ac2928af3140e) (w 0x18d432586331176 0x2d8c0f6862d0bfe 0x30c4759400788ce 0x225c4408823152e)))) (q (q (q (w 0x11400388e71b16 0x265423381ed149a 0x1e4450e85ff0c6a 0x11600181ae800f) (w 0xa1466780eb01b1 0x148403d80830616 0x30c15285750cae 0x91c1a683d515be)) (q (w 0x29543c88a1d08c6 0x3ee203bc003008a 0x229c45d8b1d0a52 0x10b422c40979ef6) (w 0x7b42ff881b006a 0x3c049801e806b 0x317473486c10d86 0x162458a892d0502))) (q (q (w 0x253c1a882090352 0x7b40bc8f7b00ce 0x1c4fc80450c52 0x26040b58a1d1ee6) (w 0x29446b9810913ce 0xd43c886430052 0x29543fb876b00ee 0x17fc5288659008a)) (q (w 0x35cc4f3800713f2 0x3dcc4c0862f145a 0x2874084816b0052 0x50414640078f22) (w 0x4443fb4029945a 0x1f2c2f985fd14aa 0x28743178a2d0c86 0x6408840358f22))))) (q (q (q (q (w 0x88a00cc003048e 0x1cb439d8739070e 0x116001853908c6 0x2b4403bccbf0329) (w 0x18cc083888f11ba 0x1dac5d3840d0826 0x26544a7801914aa 0x293401a863506a6)) (q (w 0x190c37b87cb048e 0x119c316862f145a 0x27e40fc8791143a 0x1f4c57040198006) (w 0x362c0118cbf1ae2 0x5e4099813d0fea 0x8e2ff81f9012a 0x22544738cbf15c1))) (q (q (w 0x7e401188211046 0x17fc1a986330047 0x18b400c89811ee6 0x28740b589f908ce) (w 0x295200cca4d0f22 0x1aac206833b0f0a 0x133c1f3866d0a3e 0x23745568a6f1ae2)) (q (w 0x14c42ff894f1fd2 0x287404083d51302 0xc12386f70f22 0x279c0848d730032) (w 0x337422f4019800e 0x215c4718c310c66 0x224444a804314ca 0x2b44316854f111a)))) (q (q (q (w 0x7e41958467054e 0x1e4450e8d730916 0x5ac00386f7149a 0xd600189e70212) (w 0x34cc0598f010ed1 0x1a7c66780a90086 0x344045827f024a 0x2a14405880301a6)) (q (w 0x206440f863310a6 0x3dec2f985f50bf6 0x1c41968567007e 0x3c4024894f03ee) (w 0x26541008b2b0a72 0x29343c88a1d0c6a 0x24e00184510dee 0xcc40488570149))) (q (q (w 0xce2f9827f0116 0xabc12d823d052d 0x9fc02585490166 0x1f4404588411006) (w 0x1f7406980d11c96 0x239c4118851101a 0xcb42b380331fd2 0x1244a781f700e2)) (q (w 0x2654595853901e2 0x3f408781030c6a 0x114401a89f90126 0x19642cf8a55145a) (w 0x29343c88a1d1ae6 0x6400386f713ce 0xc82019c0030212 0x7e42338035081a)))))))) (q (q (q (q (q (w 0x28742fe810913ce 0x31425c40358f22 0x944012807d199e 0x7fc29c8237049a) (w 0x8dc02240498006 0x253c0248adf0006 0x18bc01f8995145a 0x17f408484630c6a)) (q (w 0x1f0c3b58791143a 0x190c00386f70ef6 0x64019803513f2 0x19f411140458006) (w 0x1cec39e80498006 0x1bdc23183970e62 0x12e0018539046e 0x9440128ccf017d))) (q (q (w 0xc100804b049a 0x3f45168635132a 0xd44fc80450c5e 0xce00c80070066) (w 0x35c466e8aab097d 0x2ab442b88e30c66 0x18b44478891112a 0xd619581ed15a2)) (q (w 0x2604526865913f2 0x279c00380190066 0x1163c88a1d0212 0x1cec39e836b0091) (w 0x12600186f70e62 0xc23186ed1929 0x1b344b586708097 0x1e4423180250942)))) (q (q (q (w 0x3ac0e880030676 0x322c0258ccf00fa 0x118c02483970722 0x253c104833b0c86) (w 0x18d44ca8a2d007e 0x28747b989810bfe 0x22e001816b0f22 0x2d4049c1d3003d)) (q (w 0x9466781d50176 0x824045824d04a2 0x167c52a8a2d008a 0x18d44ca803f129e) (w 0xcc7b989810bfe 0x640b58791143a 0x1160018109000e 0x1bdc0e780bd03b9))) (q (q (w 0xe5c667812b01d6 0x253c23180490096 0x17fc31a8995007e 0x1e4450e8f731302) (w 0x1f2024c00302d6 0x27405a804b8322 0x9466784b903aa 0x1241268251071a)) (q (w 0xfc4a781a30412 0x26042ff8635132a 0x5ac3c88a1d1ee6 0x1034147403f8006) (w 0x190c3b587c3007e 0x1dec2ff81ed0dee 0x29344c0803513f2 0x11432c8791143a))))) (q (q (q (w 0x42400c803313ce 0x26040f68029000e 0x1e4450e81090066 0x6607c800793ce) (w 0x402014c6c306e5 0x14ea019c0070b9e 0x45a01ac0030876 0x173c2fe862f144e)) (q (w 0x312405b403f80b2 0x16401f85fd0c5e 0xfe1028e450cb2 0x1a022c40d0241) (w 0x35cc01f82c30b9e 0xce01980070032 0xfe3b58045174d 0x11600182470241))) (q (q (w 0x1ec282869f03dd 0x5ea024c003048e 0xc020408b8f22 0x25602c80068083) (w 0x18bc02a85fd007d 0xc0c00f403f83f2 0x12406180af0552 0xc1238463006a)) (q (w 0x3a401f80948093 0x1c00c85cf048e 0x167c02a403f8006 0xcc349803e812b) (w 0x1c00585cf00ea 0x1fc00711ca 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,53),(2,8412152194057900466201),(3,136354811265121),(5,2040039),(6,609123627862609962203474067496),(7,14631420108),(8,116556554829908),(9,106115355779112),(10,4665424681974384059709015861633065),(11,56221839806623085169639464),(12,125906295988248),(13,100609676443681),(14,7932924208294994952351),(15,12483674284),(16,122105640072451731046596624),(17,84566322259472694372881895896527406299299772950020112),(18,106115691282591),(19,9445602261633114284072),(20,596756316875494730389601362065),(21,74355727132373220223869078),(22,66800826248541567678816308),(24,1035914783297445918),(25,125906296111201),(26,1098981125764972701),(27,480493989958814332612813926714070842662918),(28,16979255381),(29,76473708761179273945186463),(30,103915527053364),(31,125906295988289),(32,1031410636263923845),(34,567033364295190889629930397736),(35,72543592750015393731592337),(36,1080989816999616552),(37,7932942212246533095556),(38,1855604550901047397),(39,9798975495),(40,841883855432596271494441705497),(41,703187724087068322017468194836),(42,136903559970902),(44,16710901844),(46,1035923583015182377),(47,30226281810701563914665988),(48,517287686287244292442394341511526435094560),(49,626472622171517544171662712977),(50,7932847631706153353351),(52,106115557081140),(54,115456917242660869959508007),(57,77379554359465331444252831),(58,126458199326817),(59,3925084980185476497832361012339846380295430176),(60,84121834545192),(61,9195020328),(62,9798992004),(63,139100905914420),(64,8855468585808661717032),(65,9799016488),(66,1761364),(67,1116978479695929377),(68,9731907624),(69,7583989801),(71,74962292862909199049433128),(73,76471679317558651020951684),(74,136903559970901),(75,14061474226338067823191724053037072601648352967248012596420628),(76,69124845709195373082523225809890779156),(77,76473561164703735578198173),(79,9335137994716412084264),(80,132504104681649),(81,119861197504711),(84,58337017197030575856337028),(86,16980295766),(88,462804790350093481308189430282136003452934),(92,58337681405932864185557137),(95,57430322832319603975307396),(96,5699666615676275334581818870956064),(97,828759099466383400),(99,139104865755350),(103,16644841596),(106,74355727132375417770532904),(107,1139516821147476115),(109,2031700),(110,105015642783903),(112,8052963457331545359738197434744836),(114,12544200348019135275027),(115,2398355975300804952081),(116,136901613223976),(118,9334921797192131969076),(119,127008962437172),(121,851280945893924904),(122,37783101327077308130410554),(123,1080981565226131542),(125,57127242399285560157085718),(127,85837312225822874018201620),(130,76473819464168312349057174),(131,1032511210703894517567466471509),(132,2031640),(134,1040457419212341288),(137,6752283037535315345553),(138,7932924204995587580049),(140,9002839860471919697972),(141,86321663205428),(142,117107988783156),(143,86321931657268),(145,1153054009718202557),(146,86321663090740),(148,117107988668468),(150,1031430430359216180),(157,12819341489),(161,10330568516987066195975),(162,2535581008456939921866618655162412),(164,824246153117728854),(165,132503634845841),(166,1116980129031184516),(167,1116993323170717828),(168,9076883578784056729640),(169,1008889889078911009),(170,1085493419445690420),(171,9076766462650870865972),(174,1531271707766267929),(179,4611978784842451255318),(180,1035951067181654112),(198,9224362942036186472595),(204,633898146381280186492880625823),(207,9076779987195460681878),(209,9445602261633114185780),(211,596749970088787277775604261009),(214,8892344059559383654452),(217,8449478081654073696308),(218,138555176222816),(219,66497856775239681491230772),(224,8449478081103512387636),(227,391859900852183065),(228,1878068120661958733),(229,118210855846020),(230,9076667382909312073768),(237,9076829514694921470004),(242,72845455315073572302602373),(243,1139540462862303411),(248,12987016787981905403921),(249,96718234826095207435722777),(258,16711688304),(264,72844532937336941228245137),(270,1022420481855356980),(272,1139533865390080096),(273,74357793311844454106284164),(274,472950223541218124266982146088),(278,136355616866513),(280,3210116310529862737942),(281,132503634845736),(283,106115556941876),(284,77378373745326614755123240),(286,10773348927599370608644),(287,95118829191208),(289,16644751484),(290,90718635196456),(291,125905154768936),(293,828757449729155124),(294,125905692565556),(295,9076766458802043297844),(296,125905155432500),(297,767575114309623100191906381828),(298,1026915284114505769),(299,4612068860133533548573),(309,27808503967427209403219985),(310,100617059360808),(311,96218475716648),(312,127005338427432),(313,100616522227752),(314,127005875298344),(315,127004801294376),(316,7932924208295196221575),(317,792724804889280552),(318,136904230830166),(321,1035923583015108649),(322,1035927981531652230),(324,981897979001708685),(325,1139528367697264668),(328,12544348966810663755801),(329,160950945486661509220533534742),(330,153),(332,97317987590184),(333,101716034101288),(334,702645111263600673),(336,16644833438),(337,6789194543930004275240),(338,828759099600830504),(339,9150449853405433364521),(341,828759099600601128),(342,123152886399017),(345,9224241334397867106356),(346,18611342099260499994968268333807779889),(351,15033639008),(352,1080969470597922857),(363,1117010917370028062),(365,9002857885867223064628),(367,14227767320),(371,1139511322648936488),(377,11437445230550092996630),(386,16107044928),(400,4612100385331395133472),(407,8892199939422297325608),(409,106114751782952),(410,97318524297256),(413,139101174472756),(416,97318390079528),(417,9445818459157528158248),(422,132504104607784),(423,132503030603816),(425,4169401060404111065105),(428,844312889893951911843857023031),(434,1121500773102043188),(435,12282388532),(436,12550823988),(437,12013690932),(440,5192923329040936266926642786893864),(444,876646),(445,1121499673590276148),(453,103916265316404),(454,101715899752500),(455,846777896022474804),(456,9002857885867223318580),(457,9002857885867223187508),(458,9002839868169239298100),(459,9002857882567748780084),(465,2535581002109046225107153553006614),(470,37783433354946641343520793),(478,855785096552431766),(484,106115288719412),(485,101717106917416),(486,101717107744820),(487,136901614297140),(489,391859901187727385),(490,106115287646248),(491,2535563670042060142010111933882393),(495,1843284),(496,15938549880221713530900),(497,77378373754336014173110312),(499,1031448572635545640),(502,51513264173823492832552645276297535510),(509,40878710372605659655966852719507120180),(512,8449626697142906290228),(513,7896071240446439505981),(514,37782068079683264107937804),(515,140754199961652),(535,103915459944500),(537,144296507045528894381931160502001769586708),(538,9076653869361651695668),(540,37783433305404295186980889),(542,136903559790678),(545,56825417196149820548546612),(550,16712114228),(551,841870561786871402707760619572),(552,139100905775156),(555,16443416628),(556,15385147560759206051860),(558,1080987620459790493),(561,16443547700),(562,16442687540),(564,14227791956),(567,9445872513898733871156),(569,554644290318933745518697259028),(571,1012754948353597334298070089753),(572,1099010815733571789),(579,1842008532686258180),(584,127001042673703),(585,614075690251206363318581911592),(594,15237402456538739040278),(596,9002857885867558862900),(607,32040223973969267557703684),(608,32040297760945562395926534),(610,224307217989731),(612,8892159396029125402664),(614,8449437548705657290792),(619,1121499673590530100),(622,609140250592629652908191940660),(624,1026937276964839556),(630,1540278906820091926),(633,1121496923536261172),(638,4990027415253250728439454489804840),(641,1720443784045010991),(643,9002839868169843277876),(646,15053020595190753755202),(647,609140250887782074881311670324),(649,9076626847213594787892),(650,8449437545956878884916),(653,3763487110841554223108),(654,968374534258720808),(655,1022420481855488052),(659,1724912745834659862),(662,9150553440586318643230),(664,869295894159302696),(665,15033171992),(666,8892366584155462828206),(668,968361341596360756),(671,68916594074378699415814276),(674,9076667383459068690484),(675,604181237028121879175312220212),(678,8449410521610939695156),(683,9002880406064718839860),(684,4665484110048072876624641868832904),(692,8449401510561984184360),(693,871611341558262914637088686096),(694,9002853371271070253108),(699,1002834194205556931943454638084),(701,1121500773101920308),(703,8449437548707335872564),(705,72845344589573134576918664),(715,8449437545957482864692),(716,689132665597231156),(719,8322211925),(720,9335137994716411568180),(723,1153060607525888052),(726,16644759576),(732,1112492474402897972),(745,1031424930250530868),(753,136355548815401),(759,5608481308422950846488),(760,9224385467181551575197),(777,1139534415615606868),(780,1031427681042202664),(781,123159530102868),(784,7932964725840985636894),(789,495449840583925815),(796,604182446138273791361476362268),(799,1112492474402766900),(810,222108194734179),(813,9002857885865813893172),(819,1139511871331786804),(822,129757741613220),(825,1823994134176776196),(830,125909249073204),(838,14021056788617746849869),(842,9335083923479846879284),(847,1080950232232017972),(851,7932928714642998607924),(860,2535571103425283869838850331721774),(862,1130504672546816052),(871,1085494519158644788),(873,14227914836),(874,1135039063399170220),(875,131407076188334),(880,33551491928950896100589612),(882,16644751518),(890,131407076245678),(892,15034130528),(893,567611759361745005446402918074190282473516),(908,9445818456958303740061),(911,8301890604520210325646),(936,7748189984737403504464144032432159),(945,11806425149669824995345),(946,596756620582851302725189484676),(950,1080990368768114729),(956,123159664312351),(964,7707625167041847724932197085708316),(965,1085493417432424500),(966,855785096552194183),(968,213),(969,14905446628856040898589),(988,16644833494),(990,9150657026126594252839),(1005,1751958533056086060),(1007,76473634987712128990503090),(1012,72845455256526777952116878),(1013,123159664902230),(1019,16644292705),(1022,1878069770868924493),(1040,3514649),(1041,3547417),(1046,3350811),(1051,3547421),(1055,3252517),(1057,9445818456959310094481),(1061,63475173286816934754680979),(1065,14499618272979467206722),(1067,3449113),(1072,66497856775238581174181940),(1073,1878068121400131634),(1078,29319845686888028522807328),(1088,3547447),(1091,8781587041620982096039),(1099,3547457),(1106,3252585),(1107,56497869158019043824793587025449263124),(1110,1032478868691268590847188967502),(1117,277330608654923736974124138512),(1120,3210116310531607601177),(1121,14020088513050473963612),(1125,3383639),(1127,119860593524838),(1130,633901773896676373164203671724),(1131,119688268305299409180672066),(1137,3514721),(1148,4422080338314117699579800034803847),(1169,11806208974137992618001),(1198,1085498367181070512),(1251,1535796200598241372),(1252,37783433323410446352719904),(1253,1103502869683200157),(1258,1035945569623392297),(1259,136905304703063),(1268,1040449724711485590),(1272,1787965337157812228),(1317,1139543212245663908),(1326,12544240884268098854917),(1327,14647012062339038109700),(1330,3383607),(1335,3416445),(1336,37783433305410893599178784),(1337,26297272838396777641328665),(1341,1139543212245655728),(1346,3383679),(1356,786456),(1357,1116981224716894238),(1360,1157563657733275761),(1366,3416405),(1372,3449173),(1376,210015110414398),(1377,19647332212727234408218646),(1378,37783101291024319976439840),(1379,4501500985682430394400),(1390,1153060608666992819),(1393,262470492037476332793191841836),(1394,16980549684),(1411,1153060607593439420),(1415,14362550358),(1422,3514709),(1429,1139531116677685405),(1430,1819512527466643500),(1445,11806353092076122857501),(1451,208915598639164),(1453,1396151622304153638),(1454,2398324455052759318560),(1457,2398355975300804935697),(1475,4612068869480053448724),(1485,1711436585461653596),(1491,4612100385331260874784),(1492,4612235510912603635741),(1496,37783433354935644885319712),(1498,8892344074404401520797),(1500,77380550699847784177729740),(1502,1445724208050831420),(1505,940937193163791765516623454228),(1509,14020088513050473668653),(1512,1824016129711505474),(1519,1117010917370028164),(1523,14362591329),(1529,77380144655278989489987729),(1535,212945636025492529259076435972),(1536,1783483730447679532),(1560,1396149973036507155),(1561,8523224525002509770911),(1563,864776896871931929),(1564,18740379517029239962648584),(1566,1265558230038773780),(1572,876630),(1573,118854636663162253121731854344),(1576,27808430166941764950343700),(1587,16644292695),(1590,1135012671898640540),(1592,9076874545743393079471),(1597,7010550969764379091094),(1603,1071970524056510609),(1605,954848893111279751),(1607,1099010815599329485),(1610,136354877808681),(1616,136354743590953),(1622,1783483733065171010),(1624,1720545485649223727),(1637,1711436584052023325),(1639,1117010915759415428),(1641,6896281739058667973788143892611076),(1646,10330559509787811454981),(1648,130857387704535),(1649,9039760383413524357277),(1653,123155772006428),(1655,9113547359708362563741),(1656,7932955736241568268447),(1660,4624914339080907636745215457599633),(1664,136348636086288),(1667,76471568700152851159310493),(1672,74961075454362628134158481),(1673,309519165997544756919495245870),(1675,208919893876828),(1677,16644759636),(1678,12986944723789791100945),(1687,1715907196182986784),(1690,255035295425001063863829135382),(1696,1099008066954502308),(1708,12617964804669589348377),(1710,1396151622304153622),(1713,3579051193653321211926),(1714,12987070831176628543513),(1716,1153045214430224529),(1720,12544222866020157857817),(1721,67),(1722,1103486374659940518),(1723,15101247574),(1724,1139543210634780829),(1725,15101231188),(1727,4612068860134003310621),(1729,2072801),(1733,13023815693936053395461),(1735,309517049565640635083299201070),(1738,1400686560898859058),(1749,8301958157414907936913),(1762,68916594074382001775902852),(1779,7895918115861831000198),(1784,262470492037476332793527459884),(1789,114859759342613973703311405),(1801,1130538760830238870),(1803,462804790350093481308189430282135533568004),(1808,1153058410315161784),(1818,1013406683718885509),(1821,123158187925568),(1825,136902083264576),(1828,1153054010859290784),(1829,14942245541958624911366),(1830,1396163716931960851),(1831,15385147574503101579341),(1834,14020088513049064382509),(1836,32039744295566358048260140),(1840,1012719580079057849254460727304),(1847,1031437027898433672),(1850,9076879075184429351078),(1861,1121528813735911607),(1864,1720443784716410942),(1867,123155503570968),(1868,42041906573284951457934968668837871772),(1888,14020088513050138288205),(1893,1153045214430232721),(1895,1819512527936544812),(1902,14020088513049668362285),(1903,12544240884268099321933),(1904,1711436585125814331),(1906,1720442135247331383),(1909,1837526927922528322),(1911,8376937254509023636203131195768838),(1915,132506654990502),(1922,9187446928742395822239),(1927,7010591510957521100935),(1940,29319845686869884097708052),(1949,76473782561672966346342588),(1954,954846144130785364),(1959,8264965591174996852832),(1960,15089819494548301324294),(1967,139104865665236),(1972,7010605009111549714574),(1975,1116993323573371012),(1976,10330559509787341668357),(1977,1116978479696093205),(1984,1117016417478754461),(1986,1843224),(1993,16913186940),(1994,6308091860250353609142682482032660),(1998,14362001432),(1999,106390084249001693230407705),(2002,277330609097686127139799711784),(2003,517249969381982002508503476739809894318124),(2021,1117001570380013670),(2035,2535563671855448907461402672087084),(2036,12987016787981905371153),(2046,136901412257846),(2053,16644833367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695797 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ec4a385670871 0x1140408531081a 0x1bdc317876b13da 0x173c04a85fd048e) (w 0xfc02c800301d2 0x6600380190066 0x2c34985cf00e9 0x1e01980070032)) (q (w 0xe4200cc003085d 0xc1ca40338006 0x166001824a807f 0xe4a03ac0030869) (w 0xc1e4409d8006 0x2be0018396814b 0x110a059c003071d 0xc08e40b58006))) (q (q (w 0x2ee0018128816f 0xdaa062c0030719 0xc22640d18006 0x3660018ae481a7) (w 0x118a075c00308ad 0xc1b340f18006 0x406001836881f3 0x932088c0030479)) (q (w 0xc12841178006 0x486001838a823b 0x1142093c0030675 0xc23241298006) (w 0x4ce001846e8263 0x135a09bc0030951 0xc1b241478006 0x5d600184dc82db)))) (q (q (q (w 0x13ca01ec0030079 0xc1bd41798006 0x1a6001806882f7 0x141a0bfc003080d) (w 0xc03f41818006 0x60e001851280ff 0x147a0c5c0030a29 0xc296418f8006)) (q (w 0x64e00185388323 0x155a0cac0030a89 0xc002419b8006 0x686001857a800b) (w 0x15fa0d2c00305b5 0xc2cb41a98006 0x6be00185a08357 0x16e20d8c0030b4d))) (q (q (w 0xc2e941c38006 0x74600185ee839f 0x18fa0e9c0030c71 0xc32d41d78006) (w 0x776001866683b3 0x1e220efc0030cf9 0xc09641e38006 0x7a6001850e825b)) (q (w 0x5520f7c0030801 0xc34a41558006 0x3be00180ee83ef 0x1af20fdc0030d4d) (w 0xc36741fd8006 0x46e001811a8417 0x6ca107c0030b31 0xc15941b38006))))) (q (q (q (q (w 0x85600183cc8427 0x68a10bc003079d 0xc08f41a38006 0x8660018236823f) (w 0x49210dc0030d3d 0xc0d641258006 0xb6001802c835b 0x15b210fc00310c1)) (q (w 0xc0e042278006 0x8ae001878a8383 0x3a2117c00307cd 0xc12340e98006) (w 0x8de00183d4846b 0x3b20edc00303b5 0xc10e40ed8006 0x8ee0018244843b))) (q (q (w 0x6a0dbc003036d 0xc1e5401b8006 0x8fe001823e847b 0x462120c003049d) (w 0xc30c41198006 0x91e00184cc848b 0xfea124c00307c5 0xc173424b8006)) (q (w 0x93e00184fc849b 0xdc200bc003002d 0xc28e42518006 0x73600181cc84bb) (w 0x1532131c003089d 0xc2a342698006 0xa06001856884ff 0x2a62001c00302ad)))) (q (q (q (w 0x212c03e4157800e 0x1cc4397811f029a 0x1c2e78a3a829b 0x30e40448152850f) (w 0x30c152806704b2 0x3a401a823308ce 0x5040b580f1046a 0x2ab472780b08113)) (q (w 0x18f427288791f2a 0x119c3b583d70752 0x224130858f0282 0x35cc32c88c112fa) (w 0x28540058a33146a 0x27ba044c791000e 0x2545108089040a 0x285451c8a3b050e))) (q (q (w 0x2260ab80070f22 0x27c309857304a1 0x27e3c88a1f0f6a 0x41a0a9c5cb0111) (w 0x41e3b58a6f1a2e 0x9464c0808704ad 0x34d212bc12500f9 0x1b4c53d8467062e)) (q (w 0x50401c81eb013e 0x3e4c0d780ad0516 0x7246c7409f8f22 0x18f43b5881b0182) (w 0x89c1198280815b 0x5cc0bb80fd00ce 0x3c412c8267015a 0x2c2056c141046a)))))) (q (q (q (q (q (w 0x21e47ca8aad0392 0x50453983a909ca 0x34041a782808163 0x96405681f5129e) (w 0x1dac23386590162 0x18f40b58251149a 0x3922056c791143a 0x3bdc1408f810e12)) (q (w 0x8d40788d410bb6 0x7c08d822682e7 0x8d40788271021a 0x5dc282817282ef) (w 0x291c32b820b045e 0x9443728203015a 0x1e442ed8a1d145a 0x54c04f816b1ae6))) (q (q (w 0x2c2056c1570112 0x1cbc2f8417384c2 0x3bdc34588cf0e56 0x214c47b8696835f) (w 0x9641d488790392 0x291c32b8479035e 0x138c31b863d02e6 0x9440a083d70dca)) (q (w 0x3c432c8a4d145a 0x1dac233816b1ae6 0x27c3c880ad1af6 0x176c0ab808902a6) (w 0x8dc0d6409f8112 0x2fcc0168842815b 0x27e2016c7c10b16 0x16c03e41738bb6)))) (q (q (q (w 0x2ac05a80a91ed2 0x84c39981df191e 0x12e45f980a1068e 0x16e3e080f10432) (w 0x182c135802d129d 0x6b40cc805b1302 0x50432089951536 0x1f041028a2d143a)) (q (w 0x5cc3c88d831f26 0x27c0a980070cea 0x27e2050c1570112 0x253a0b9c9f30016) (w 0xb44c085f304d6 0x2a6c012805b0c9e 0x5041058641132a 0x16141028a2d148e))) (q (q (w 0x1e4436981730f82 0x27c0a980070142 0x294202dc1570112 0x16e044805b0bb6) (w 0x16c044cffd13cd 0x1244be405b800e 0x16c37b89ef07a6 0x3a43c88007142a)) (q (w 0x71c20680448093 0x124040897d0c16 0x288450a8a3b01d2 0x1dac02d86f70a66) (w 0xa1c00382211f26 0x16c00382ad0f22 0x2952024c5cb008b 0x3d47d3409f836a))))) (q (q (q (q (w 0x29bc36e863b1796 0x223c0b38ac704b6 0x4e40f981e11586 0x28619584670ed6) (w 0x2cb446b86b50efd 0x3d7a07ac67313e2 0x3f2a09ccf93012a 0x1dac2338ee51d22)) (q (w 0x253c305826a82a7 0x8dc04085311302 0x54a040c2350dee 0x119c54284a509c6) (w 0xf436a826282a7 0xcd41a085f30c3a 0x34044a7827b1ad2 0x54c44688bf0ec6))) (q (q (w 0x1bdc3bd87c5046a 0x2044fc816b04a2 0x28b43c881390282 0x3f406881ee82a7) (w 0x3e5432b810d02ee 0x96405883a9148e 0x119c128863d02a6 0x504372808113f2)) (q (w 0x35cc32c8a2d149a 0x4e43b5815702d6 0x1141ef87910092 0x20602285db00b6) (w 0xfb2058c43d1459 0x108c45688791036 0x253c6b483a30be6 0x265407386370c7a)))) (q (q (q (w 0x1f1454c80a10282 0x1bdc0038d730cb2 0xde4233848b0ef6 0x4e43b586930162) (w 0x124040808b0f22 0x1142ed805b008a 0x138c36c87bc8143 0x2a1425283a91582)) (q (w 0xac40f140d194ca 0x385c07a88d70d66 0x3e54618410d93e2 0x4320a9c1410206) (w 0x1f2086c25f04b6 0x22b402185f3036e 0xea453988790a36 0x5040cb8219021a))) (q (q (w 0x4340ae8980821b 0x206445f8f7102a6 0x18dc31e80d11242 0x29343b58d730cb2) (w 0x25c4372820d0282 0x22c09c8a2d052a 0x1244fc805b0102 0x3460508791008a)) (q (w 0x43612f839d1ddd 0x3dc407a81b7009d 0xd6441189290be6 0x13e3b588c9163a) (w 0x43c26086070b51 0x2f405540018002 0x1c7c134845d0c3a 0x1f410d81b7016a))))))) (q (q (q (q (q (q (w 0x13c000851b0086 0x43472683a706b6 0x344c1d689810432 0x13b431b8d590f56) (w 0x35cc32c8a651196 0x163c526876b0dee 0x25c4372820d0282 0x22c09c8a2d052a)) (q (w 0x1244fc805b0102 0x116c0508791008a 0x6068847508e2 0x131432a8f510aed) (w 0x10e2c781c910c6 0x18dc68988d70efd 0x21e446680e109da 0x1dac12f839d0086))) (q (q (w 0x11d423881410b1e 0x16ac0b782968087 0x143425f832308ee 0x181c46b8fe705a2) (w 0x18f4689877f0f02 0x22fc7b880430c6e 0x44908819108e 0x77c068847108ea)) (q (w 0x5043498a470cae 0x29342c7829512e2 0x1dac6b98659145a 0x20404587910272) (w 0x1142ed805b0092 0x400380888003 0x2584079820e8003 0x91c12282350f22)))) (q (q (q (w 0x32003c001047a 0x1fc396804384da 0x1e4450d8a1f1496 0x91411e823501f2) (w 0x10c03f40458002 0x8f411a80f914aa 0x1d7c2e78001048a 0x1e4402281390002)) (q (w 0x73c08c807c8087 0x411e823501e2 0x412e8971008b 0x2e1c0e840498b9e) (w 0x3e742c780f3008a 0x91411a80070092 0x411e824701fa 0x58c01540078086))) (q (q (w 0x2142348a128057 0xd0c01540498f22 0x122c31a87c7132a 0x8d4006826d0ef6) (w 0x1d7c07c8245047a 0x35942af8a3b0002 0x28ec4c0845911ba 0x1c12380fd081a)) (q (w 0x9b401e80430092 0x3e411e8235001a 0x173c00082450ebe 0x13e3e4817e8057) (w 0x1dec245802b14a2 0x253a015c0010086 0x132423687510122 0xf040b18bdf132a))))) (q (q (q (q (w 0x8ac00f83ef07fa 0x2ae42d784cf00a6 0xf844938931106e 0x10345ab8107080a) (w 0x283400d824701fa 0x260430580ef148e 0x8d4006826d007a 0x9143af80f9047a)) (q (w 0xac2e68a510002 0x12fa015c0490086 0x2ae445d8d71011a 0x18b420289270a56) (w 0x27fc4bd8b570a96 0x18bc2fe8a711892 0x3f4122840d0cb2 0x400d823d048e))) (q (q (w 0x1dac0158049000e 0x11cc51040078086 0xf412380fd000e 0x1ee43ac800d04da) (w 0x8d402180490056 0x412280f9047a 0x6ac08d807c800f 0x411e824701f2)) (q (w 0x16e5c3898080a7 0x28b42c780f300a6 0x91c07e8245046a 0xac0218001047a) (w 0x1e00385db0092 0xd34034826d0549 0x1e4450d89eb0057 0x4122823d046a)))) (q (q (q (w 0x48c1e04049800e 0x1f1c53886210abe 0x3e41cd876b0c6a 0x27dc3bd840d047a) (w 0x12402189770c16 0x256c02989ef186e 0x114122875f039a 0x173c003800104ba)) (q (w 0x8f401540438b96 0xac71d89ec8057 0x1c0008245046a 0x10e00383050086) (w 0x8d42ed802b13f1 0x10c0038001048a 0x7343ac8a508057 0x914003802b13ee))) (q (q (w 0x1fc3e440078002 0xae0bf800d04da 0x8d407c8791143a 0x1c37b823d048a) (w 0x10e000875f0916 0xefc5ef802f0449 0x295403f826d0306 0x91c122823501f2)) (q (w 0xbe000875f047a 0x1261e0846d05ad 0x30c18b813b092e 0x223c46e81f11a02) (w 0x28ec4c085ff08b2 0x103411a80f9005e 0x8f412380fd048a 0x14c3af801b000e)))))) (q (q (q (q (q (w 0xac021800104ba 0x8f4122823501f2 0x1d7c24580070dee 0x3d14112402b8002) (w 0x1e441368183077e 0x91c122823501f2 0x36a021c001047a 0x122040c02b0b9a)) (q (w 0x2a14748804988b6 0x1d7c07c8b571242 0xbc52389810c16 0x14c01585cd0102) (w 0x91420680ef04ba 0xae0008007047a 0x1fc02187591439 0xbe3c88001048a))) (q (q (w 0x1c37b804f1439 0x1e4401780010916 0x1e4409c402f87be 0xa8a021c02f0056) (w 0x1e413984930276 0x8f411a81cf008a 0xac5168001048a 0x86c2428492809f)) (q (w 0x26044ca81ab007a 0x91c07c83d30c82 0x1c37b8245047a 0xac5168001005e) (w 0x1a015c04f12e2 0x10c3bd848b1542 0x176c000802b02fe 0x173c4fc40078056)))) (q (q (q (w 0x4122875f039a 0x3d140e0402b800e 0x1a4199826d0546 0x91411a879113d6) (w 0x1c000823d048e 0x25c40e38980805f 0x27e414a8219145a 0x1c0008245081a)) (q (w 0x25da021c02f0056 0x114029895b038e 0x1d640e680f313da 0x1c015802f0086) (w 0x411a8245081a 0x1fda015c693000f 0x1fc09b811701ba 0x3c410a80030482))) (q (q (w 0xbe51d80010ebe 0x22fc46d88a70c95 0x7dc47c40439032 0x322c02b8e6f0a32) (w 0xc3c14186d70dea 0x253c2c480630e1e 0x3e43c883170652 0x1afc003800101de)) (q (w 0x9e4683801e808b 0x13e07c819300fa 0x18cc45d883701fd 0x38c316864b1192) (w 0x31245ff803701ca 0x17c79440378bfe 0x1bc01b8d6318a2 0xe6c32c807100d6))))) (q (q (q (q (w 0xde2ff80070002 0x19943ef81051d31 0x1e4407885091cde 0xf04090804f0d7e) (w 0x3740b1875f01f2 0x401d8117023a 0xc3c38740538b12 0x14c2788283067a)) (q (w 0x19c038894f0b12 0x7435f800701de 0x407c803b022e 0x4840278f731896) (w 0x37412c80450782 0x8a408b811d003a 0x18d44ca81630076 0x1d7c00d800701f2))) (q (q (w 0xbc4b88a3b0002 0x172c5288a55010a 0x3bc0158a46803b 0x260200ec01d0002) (w 0x7a422d811f1afe 0x73c10a814f0006 0x1d7c00d848b01e2 0xe000801d010a)) (q (w 0x253c08a81170051 0x1c00083170652 0x3e7c34686e08053 0x22545568a6f11c6) (w 0xa424c8ac7111e 0x260420684230826 0x6c5d4862d0642 0x18d44ca876b141a)))) (q (q (q (w 0x742fe800312e2 0x40778a47010a 0x7fc7b940299476 0x3043168097002a) (w 0x12344a78a710c66 0x16ec624801b0652 0x33c4003876b141a 0x2944014845b0782)) (q (w 0x26540b1875f01f2 0x17f400189710c6a 0x3bc5238085003a 0x182015c0011476) (w 0x21244278a6f11c6 0x34bc72a402f8ed6 0x206c66e403b8846 0x19641148111020e))) (q (q (w 0x11600380010036 0x5401b81ff1301 0x1c4035894f1c96 0xbc41f8045052e) (w 0x6c32c8ecf1802 0x25c450685bb1892 0x11ac01580070006 0x1d7c0b183c108c2)) (q (w 0x18d44ca8cf104b2 0x21400e8a3b0bfa 0x2944014845b01de 0x17f401d800101f2) (w 0x21400d8a3b0056 0x172c00e876b0002 0x3bc52380070d26 0x9a47b940038002)))))))) (q (q (q (q (q (q (q (w 0x5600080f901fa 0x47400ec125015d 0xa0c0d48c8a8053 0xa015c18301ba) (w 0xbe51680038b9e 0xba01bc6411425 0x1e4401b403b8c82 0x1eec3bc40378006)) (q (w 0x85c3ac8a2b1c42 0x190401d80030002 0x2b1432080b0808b 0x1141958037012a) (w 0xc000801b08da 0x5d201bc03b000e 0x3c40b683c30056 0x1c07780f90f22))) (q (q (w 0xae00082170eb2 0x41c20680fd0131 0x52408e817b0316 0x1eec51085fd0056) (w 0x1d6410b80551c42 0x28ac4c6816b005e 0x3e43c88f9d1426 0xdc00180010036)) (q (w 0xee3c882de805f 0x11607e811f00b5 0xa0c636814d03d1 0x5f406e878d077a) (w 0x81c022809d0302 0x18bc15f8995029e 0x1c07780f901e2 0xe42cf80370916)))) (q (q (q (w 0x410a81cf0b1e 0xe6017803b12e2 0x2fa01dd00b005d 0x3dcc02d40458406) (w 0x77c0aa80be809f 0x439683b3076e 0x3c401440538406 0x3442014c00101f2)) (q (w 0x2d8c08d894f0692 0x116c06e801504d2 0x5ac003800101f2 0xf200ac037132a) (w 0x2ef4491405798f6 0x19b44a7840d0d56 0x137c09280410052 0xae402e4041823a))) (q (q (w 0x3bc014804503aa 0x3e41e38203000e 0x3e41e380570002 0xa602982030002) (w 0x112020c041000d 0x1047b780290352 0x29440278585002a 0x43b5803b132a)) (q (w 0x167c01c816b006e 0x5601780db0b1e 0x286c71087bb0c35 0x85c3ac802f0f22) (w 0x25f2014c001002a 0x4bc7a782310356 0xafc299898f0056 0x3e471087bb0c5e))))) (q (q (q (q (w 0x5410b8759006e 0x275c01780290002 0x275200ac02f002a 0x54001800101de) (w 0x3bc64a4003800e 0xa600380150002 0xbe0bd80fb0315 0xa431785db0a65)) (q (w 0x3bc01840038006 0x540038001006e 0x564017807c8063 0xc4015812f02be) (w 0x6c07c800302d6 0xa410b80070656 0x27e2001c0150002 0xc0c2f1800312ba))) (q (q (w 0xefc0b2828318e2 0x4b4052875f032a 0xa844fc8a47145a 0x1c00080ef01f2) (w 0x28b200acc670006 0x41cd89f90322 0xa600a81bf0006 0x402a015c00313f1)) (q (w 0x2940148015035a 0x1c2f180010056 0x5600080ef148e 0x38ea014c0031c86) (w 0x85c3ac8e210f76 0xc0148001002a 0xc4f980070582 0x2852001c00101de)))) (q (q (q (w 0xa63c8898b0c6a 0x176c3f585cf0029 0x3c143b6402b802a 0x3a2c00380ef0056) (w 0x407c80150006 0xac14a8e968057 0x71c31781d2805f 0x10341cd8029005e)) (q (w 0x16ec14a8de70336 0x76c09681a10056 0x407880150eb2 0xa600a85db0006) (w 0xc601587910c35 0xbc01881c719d5 0x5ec20681ab0056 0x76c014815900fa))) (q (q (w 0xc09681a10eb2 0x400a821701f2 0xac3df80728057 0xa0c18181b30052) (w 0x3e43ac8217077e 0x4b40d0800701de 0x600080150006 0x952001cd1b1459)) (q (w 0x2ec03e4007834a 0x8ec01f4015816e 0xae07580bb0053 0xcd446a8775003d) (w 0xbe00080d90682 0x408080070069 0x7fc5958046800f 0x72c29f40318326)))))) (q (q (q (q (q (w 0x1cf40cf40378002 0xdc13f80a70e62 0x14d201cc193037a 0x714119806504de) (w 0x14240dd84e10312 0x20c0e5807d006e 0x67a01dc0010326 0x1cc439e81e70d8a)) (q (w 0x72c4f4803a807f 0xe4057829b0476 0xe611681930106 0x9ec177826f0135) (w 0x1b143d187750466 0x1f401b850909c2 0x4a406281250396 0xe201bc0010106))) (q (q (w 0x8b401b8129007e 0x384a01bc1931656 0x138436287a30e56 0xdc0d281cb0a12) (w 0x64c0418129007e 0xde0008b2b045a 0x21b446e831b0df5 0x138201cc1f91f3e)) (q (w 0x72c01b85090c46 0x3640c98083199e 0xde0008b2b045a 0x192c28680cd1cc1) (w 0x21fc41088e31a3a 0x9ec12c8b5b16ba 0x89c057823306b6 0x4a401b823b024a)))) (q (q (q (w 0x28c443800e8077 0x9ec79d86c5050a 0x2bc119873703ce 0x8ec0928675044e) (w 0x1a6c041822d0012 0x22940c98b2b006e 0x4a431a8cad132a 0x17f42fd8a550262)) (q (w 0x29346b985a30be6 0x1b8434d403794a2 0x32b415a88a5158e 0x108c20980390aca) (w 0x7e4316876b174e 0xea01cc63308ce 0x18cc01c8a550262 0x64c041808f129e))) (q (q (w 0x294401b8635132a 0x290c5268d730b46 0x279c51d81f90c5a 0x8ec00e40378002) (w 0x18d44ca81930446 0x2c1c099872b0e6e 0x17f452a81310252 0xc200ec6f70be6)) (q (w 0x1dc24c402f805e 0x24a4209889711c6 0x119c5cd8ba71256 0x2954094802e8063) (w 0x26544a786330062 0x1f2c00e863506a6 0x29346b980370dee 0x28ec0fc862d1486))))) (q (q (q (q (w 0x7600089e708ce 0x2b8c3398d8b1a39 0x17fc0fc84110f26 0x4f42688d62805f) (w 0x1084208802f15c6 0x2ab442b8050805f 0xcc2018c88f1122 0x1f6c01788650046)) (q (w 0x108401884991962 0x2a1461884330822 0x17fc319804314ca 0x18b400e89811ee6) (w 0x16b40b5800503f2 0x29345218a3b08ce 0x46b9800313ce 0x16406e401d93f2))) (q (q (w 0x58c0c983c100fa 0x97411e875f01f2 0x3e402440238fee 0x32c010402f8ebe) (w 0x14ac24b850317a2 0x1014538888f1262 0x1a3c3b5842508b2 0xb241268a4714aa)) (q (w 0xf040fd80dd04ea 0xbc31a899502c6 0x8c4c08f730bfe 0x16b40b58005047a) (w 0x28345218a3b0036 0x3e43af8c4913f2 0x28b40008003003a 0x80401284b28007)))) (q (q (q (w 0x8dc197401d8432 0xd343db82488043 0x8ec0594023824e 0x9bc010402f80fa) (w 0x70c125403180f6 0xbe10d802e806f 0x8fc02c801700f9 0xee0c9801d057a)) (q (w 0x8603d82770041 0x8ec0a8804b003d 0x1d6c059821d047e 0x2ab45378bc2803f) (w 0x17140ad812a807f 0x1c9439d8739034a 0x10b404884048083 0x1b1c56e80328087))) (q (q (w 0x1edc0118025047e 0x8e09380d9046e 0x3712019c11b04ad 0x28c007823b0ade) (w 0x1edc6bc81b10186 0x8dc0ee8083069a 0x9c4049400f8002 0xaac11f823b04ee)) (q (w 0x4aa022c2370186 0x40406b80ed034a 0x11e09380d9052a 0x28ec31a803b1329) (w 0x142201dc34d046e 0x13c401080310eca 0x41a6800900f6 0x3384020801e8043))))))) (q (q (q (q (q (q (w 0x1b64523875b09de 0x37c45718ac10dc6 0xeaa00fca4d141a 0x1c745718df104ca) (w 0x332c656842d14be 0x116452e829119a6 0x22045568a6f0ffa 0x18b430289371262)) (q (w 0x271c6b840318c66 0x10630284d10d6e 0x10141d5808d14bd 0x2b041b184190cf6) (w 0x10c0108df1003e 0x23746b2856b0abe 0x8dc01f869b10f2 0xc430281ed0fee))) (q (q (w 0x214c45e8cad114a 0x18b4521876b0082 0x260450e8f730c66 0x293414a897114a2) (w 0x5c200fc001141a 0x324046881b14be 0x10e420284591176 0x18cc656801f081a)) (q (w 0x7b45268a0d0c5a 0x260450e80411ee6 0x290c14a89710ed6 0x294401d85c70002) (w 0x265200fca3b14aa 0x8611b8635004e 0x253c49488e31fd1 0x1fdc30281a31186)))) (q (q (q (w 0x1bdc3e180211302 0xa544b88a43003e 0x8dc51d8a550ed6 0x18d40c8401f8002) (w 0x28ec0028a3b003e 0xc14a8971145a 0x171c007401f8002 0x2a411f8036801f)) (q (w 0x18d44ca820102c2 0x774017800901b2 0x3c51d8237024e 0x26001801f145a) (w 0x1fda007c23f002d 0x291a00bca3b0046 0x34043478021808a 0x290c55688dd1fd2))) (q (q (w 0x8e000829512e2 0x5c434780670041 0x25c452188e71046 0x30a010c001052a) (w 0x2e406f802505ca 0x157c4a78d010412 0x4f4010864b1fd2 0x29340118a5d19a6)) (q (w 0x290c14a897103da 0x64431980130bfe 0x49c11b8a2d037e 0x28740238f730002) (w 0x5c52882a10b8e 0x7c14a8a2d1476 0x244c08003046e 0xa5451d8971000a))))) (q (q (q (q (w 0x262e780038002 0x16242ac858319f1 0xe44a381ff069e 0x263420681d90106) (w 0x284c2fe8635174e 0x3a4069800b0bb2 0x7e451389ff0dee 0x288c02a8b0f12c6)) (q (w 0x5b200bc0010006 0x5ec11f814901ba 0x12141df401f828e 0x263400f803d04da) (w 0x277407c87590c6a 0x3a400489ed002e 0x9cc00a40178006 0xac0a481750786))) (q (q (w 0x118424b401581f2 0x164c41681850196 0x1434202819d1176 0x284c020810b0522) (w 0x18d43168be7002a 0x2d2c4ee87590872 0x225c41b8ab90c66 0x18145ab892b124e)) (q (w 0x25ec14e876b0806 0x2c3c5118a2712c6 0x244f689ff00aa 0x3a406986f7002e) (w 0x288a00ac0010006 0x542e780b101ee 0xa00ac0010006 0xc102801504fa)))) (q (q (q (w 0x240588a230d1e 0x144b140038002 0x245108003161e 0x12141de40038002) (w 0x3c3a002c23d04da 0x2ca004c23d04e6 0x864019801d047e 0x18bc0014015846e)) (q (w 0x129403683a8802f 0x14cc0a08a65150a 0x7e2338003002e 0x1ae2010c0170df1) (w 0x2c0b440238c1a 0x9e00b8a311476 0x280c7f38edf1cb1 0xc2c7859f146a))) (q (q (w 0x5c5188021142a 0x36546ae402b8002 0x28542cf876b0b1e 0x5c29981410042) (w 0x99c293402f8006 0xbc1b1802b0a06 0x223449088bf1bf6 0x27bc00f84670c7a)) (q (w 0x2c5198653040a 0x28c429981411476 0x8450a859f0ed6 0x7e0008003002e) (w 0x3cc5c3803312f9 0x93c0bc814701fa 0x277c51d8759042e 0x27bc320898f003e)))))) (q (q (q (q (q (w 0x8450a859f0b1e 0x28cc34880170006 0x5c5188a3b0016 0x5c51d82050002) (w 0x172c001c001004e 0x5e2ed80028017 0xfb200fc0011486 0x22044118a6f1bf6)) (q (w 0x8649b8931112e 0x35da013c6b71d81 0x2ec2005c0030016 0x10940b38ba70046) (w 0x29340058981010e 0x7c3b58467141a 0xea42488ac08047 0xae5328a85094a))) (q (q (w 0x12941d4867f1581 0x29ca017ca65150a 0xbca018c67b0cf2 0x18ac49b8e591102) (w 0x3b7401380311dca 0x504329802f1242 0x163c00f876b08ce 0x9c7d2402f8016)) (q (w 0xbc523802b1242 0x2874013c63d0c6e 0x31c52a876b0f22 0x279c4fc814108ce) (w 0x7c001823d046e 0x2934084800b0b76 0x16ec121402f941a 0x50423380268063)))) (q (q (q (w 0x1dac5068a4d003e 0x2c3c88a1d0062 0x8ec7b740278212 0xcc0eb80b300ea) (w 0x35d401440378012 0xf4002826d1ede 0x3e400480370066 0x3dbc06a8032800b)) (q (w 0x6402c81c30166 0x3e400280dd047e 0x13c4ca802713ce 0x1e4450e858f0c82) (w 0x424017803102d6 0x2b463340058016 0x2c001800513f2 0x116c1298024800b))) (q (q (w 0x2940d64009805a 0x9e7c28002804b 0xa4a014cc670015 0x119c04380230632) (w 0x9540fe818c8047 0x6dc0c380191b56 0x80c71a8d110236 0xa2200cc0011f02)) (q (w 0x62400381b91396 0xcf40a58349007a 0x1b646438f810032 0x39c2718ee5129e) (w 0x28741eb85850042 0xa401182030baa 0xa9c0638a550ed6 0x16ec001848b08ce))))) (q (q (q (q (w 0x5040b58a4d000a 0x1e005802713ce 0x1a4452386e71771 0x145da87191f02) (w 0x1c4fc8d830f82 0x40018585003e 0x253c7b880088033 0x232413588811046)) (q (w 0x644c0815d0c16 0x29540148791143a 0x50400389f91b06 0x14005800313ce) (w 0x3baa003c027149a 0x4fc44784870392 0x39c24c810f0206 0x167c3b5832916c6))) (q (q (w 0x3dbc1088d108013 0x69a00cc21f036e 0x3dba010c03d090a 0x3740898f6903ca) (w 0x647c080bd0fd2 0x2934004894f0042 0x13c101801b141a 0x27e42cf816b0b1e)) (q (w 0x260018585004a 0x19cc26a8c3d19b9 0x163c09f81351c96 0x206c0a18e4a8033) (w 0x39647f381c918a2 0x118476780190c7a 0x1dac4e4858f08d6 0x2400f800b0b3e)))) (q (q (q (w 0x27e400d8791143a 0x9c0038029004a 0xc0028a4d141a 0x294400185db0016) (w 0x45214005802e 0x263478004800f 0x3b840a24007800e 0x29bc5608bcb1736)) (q (w 0x1dac446888f150a 0x3b2a00cc0050d5a 0x80c4a7802b009a 0x6452386e50ec6) (w 0x119c0a0800904a2 0x290c3e28a1d013e 0x190c7af8a4d13ce 0x2c2dd86f70006))) (q (q (w 0x1e44002848b1ae6 0x5c000802702d6 0x33c2eb80108033 0x2c00186430b3e) (w 0x5415e800e8023 0x39d2007c237003a 0x338c01a87330532 0x4c251821319de)) (q (w 0x24523800f0666 0xeb44c082190472 0x1e4450e858f0dca 0x27e452182370d5a) (w 0x2c2dd86f70212 0x1400c80110ed6 0x328400185db0002 0xc2ed8001000a))))))))) (q (w 0x26320800a8007 0x39d411d800d031d 0x244ca8c331ede 0x291c3ae82750786) (w 0x3e400286f7000e 0x146508003047a 0x170002 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h47 h52 h58 h59 h60 h63 h64 h100 h108
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695797 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3380,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z806,Z4084,Z806,Z806⟩,(R u85 Z1482 85),Z2343⟩,⟨⟨(R u100 Z180 100),Z3579,(R u100 Z180 100),(R u100 Z180 100)⟩,Z983,Z1587,Z2636⟩,⟨⟨Z462,Z3817,Z462,Z462⟩,Z1154,(R u108 (R u100 Z1853 100) 108),Z2887⟩,⟨⟨(R Z640 u5 5),(R Z3958 u60 60),(R Z640 u5 5),(R Z640 u5 5)⟩,(R Z1313 u58 58),Z2052,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3437,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4124,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1514,Z2374⟩,⟨⟨Z288,Z3637,Z288,Z288⟩,Z1026,Z1639,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z499,Z3873,Z499,Z499⟩,Z1194,(R u101 (R Z1904 u69 69) 101),(R u121 Z2930 121)⟩,⟨⟨Z698,Z3999,Z698,Z698⟩,Z1358,Z2112,Z3208⟩⟩,⟨⟨⟨Z87,Z3495,Z87,Z87⟩,⟨Z921,Z4143,Z921,Z921⟩,Z1537,(R u63 (R u47 Z2401 47) 63)⟩,⟨⟨Z344,Z3708,Z344,Z344⟩,(R u85 Z1066 85),(R u37 (R u1 Z1672 1) 37),Z2791⟩,⟨⟨Z522,Z3903,Z522,Z522⟩,Z1220,(R u101 Z1939 101),(R u121 Z2973 121)⟩,⟨⟨(R u47 Z734 47),Z4030,(R u47 Z734 47),(R u47 Z734 47)⟩,Z1390,(R u108 Z2200 108),Z3310⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3538,(R u65 Z129 65),(R u65 Z129 65)⟩,Z945,(R u63 Z1557 63),Z2560⟩,⟨⟨Z406,Z3761,Z406,Z406⟩,(R u85 Z1106 85),Z1763,(R u63 Z2823 63)⟩,⟨⟨Z556,Z3929,Z556,Z556⟩,(R u57 Z1245 57),Z2019,(R u108 Z3084 108)⟩,⟨⟨Z783,Z4057,Z783,Z783⟩,Z1435,(R u108 (R u100 Z2269 100) 108),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3394,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,Z4090,Z811,Z811⟩,(R u85 Z1493 85),Z2347⟩,⟨⟨(R u100 Z186 100),Z3603,(R u100 Z186 100),(R u100 Z186 100)⟩,Z992,(R Z1603 u127 127),(R Z2643 u116 116)⟩,⟨⟨Z471,Z3826,Z471,Z471⟩,(R u85 Z1159 85),(R (R u100 Z1867 100) u116 116),Z2900⟩,⟨⟨Z647,Z3966,Z647,Z647⟩,Z1322,(R u100 Z2056 100),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3446,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z883,Z4128,Z883,Z883⟩,Z1518,Z2378⟩,⟨⟨Z293,Z3645,Z293,Z293⟩,(R Z1039 u116 116),Z1644,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z505,Z3878,Z505,Z505⟩,Z1199,(R u37 Z1908 37),(R u121 Z2934 121)⟩,⟨⟨Z706,Z4010,Z706,Z706⟩,(R (R Z1366 u28 28) u59 59),(R (R Z2140 u44 44) u58 58),(R u63 (R u47 Z3227 47) 63)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3509,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z925,Z4152,Z925,Z925⟩,Z1541,(R u47 Z2444 47)⟩,⟨⟨Z366,Z3715,Z366,Z366⟩,Z1076,(R u101 (R u65 Z1698 65) 101),Z2795⟩,⟨⟨Z534,Z3909,Z534,Z534⟩,Z1224,Z1958,(R u121 Z2977 121)⟩,⟨⟨Z764,Z4040,Z764,Z764⟩,Z1421,(R u108 Z2252 108),(R Z3314 u127 127)⟩⟩,⟨⟨⟨Z146,Z3550,Z146,Z146⟩,Z956,Z1561,(R Z2588 u116 116)⟩,⟨⟨(R u65 Z434 65),Z3769,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1110 85),(R u100 Z1796 100),Z2839⟩,⟨⟨Z562,Z3933,Z562,Z562⟩,(R u121 Z1268 121),(R Z2032 u36 36),Z3105⟩,⟨⟨Z788,Z4066,Z788,Z788⟩,Z1444,(R u47 (R u37 Z2287 37) 47),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3410,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z817,Z4100,Z817,Z817⟩,Z1503,Z2354⟩,⟨⟨Z261,Z3616,Z261,Z261⟩,(R u52 Z999 52),(R Z1627 u28 28),(R u52 Z2651 52)⟩,⟨⟨Z475,Z3832,Z475,Z475⟩,(R u85 Z1170 85),(R u101 Z1890 101),(R Z2910 u116 116)⟩,⟨⟨Z656,Z3973,Z656,Z656⟩,Z1336,(R u57 Z2070 57),Z3192⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3452,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z898,Z4133,Z898,Z898⟩,Z1524,(R u47 Z2389 47)⟩,⟨⟨(R Z324 u5 5),Z3663,(R Z324 u5 5),(R Z324 u5 5)⟩,(R u21 Z1046 21),Z1650,Z2766⟩,⟨⟨Z513,Z3882,Z513,Z513⟩,Z1205,(R u37 Z1912 37),(R u121 Z2938 121)⟩,⟨⟨Z715,Z4017,Z715,Z715⟩,Z1373,(R u108 Z2145 108),Z3302⟩⟩,⟨⟨⟨Z113,Z3515,Z113,Z113⟩,⟨Z929,(R Z4162 u60 60),Z929,Z929⟩,Z1545,Z2488⟩,⟨⟨Z378,Z3721,Z378,Z378⟩,(R u21 Z1081 21),Z1729,Z2799⟩,⟨⟨Z543,Z3918,Z543,Z543⟩,Z1228,(R u47 (R u37 Z1973 37) 47),(R u121 Z2981 121)⟩,⟨⟨(R Z773 u111 111),Z4045,(R Z773 u111 111),(R Z773 u111 111)⟩,Z1425,(R u108 (R u100 Z2258 100) 108),Z3319⟩⟩,⟨⟨⟨Z158,Z3568,Z158,Z158⟩,Z969,(R u63 Z1566 63),Z2592⟩,⟨⟨(R u65 Z443 65),Z3778,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1129,(R u100 Z1800 100),(R Z2854 u127 127)⟩,⟨⟨(R Z587 u44 44),(R Z3937 u60 60),(R Z587 u44 44),(R Z587 u44 44)⟩,(R u121 Z1280 121),(R u100 Z2044 100),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z792,Z4071,Z792,Z792⟩,(R u21 Z1449 21),(R Z2325 u111 111),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3432,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z825,Z4119,Z825,Z825⟩,Z1510,Z2367⟩,⟨⟨(R Z271 u5 5),Z3620,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1016,(R (R Z1631 u28 28) u64 64),(R (R u52 (R Z2671 u36 36) 52) u60 60)⟩,⟨⟨Z488,Z3854,Z488,Z488⟩,Z1187,(R u101 Z1895 101),(R u57 Z2926 57)⟩,⟨⟨Z691,Z3988,Z691,Z691⟩,Z1340,(R u121 Z2100 121),Z3204⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3470,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z903,Z4137,Z903,Z903⟩,Z1530,(R u47 Z2395 47)⟩,⟨⟨Z333,Z3670,Z333,Z333⟩,(R u85 Z1060 85),Z1656,Z2771⟩,⟨⟨Z518,Z3895,Z518,Z518⟩,Z1216,(R u101 Z1934 101),(R u121 Z2942 121)⟩,⟨⟨Z721,Z4025,Z721,Z721⟩,Z1384,Z2168,Z3306⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3522,(R u65 Z118 65),(R u65 Z118 65)⟩,Z936,Z1550,Z2541⟩,⟨⟨Z402,Z3756,Z402,Z402⟩,(R u21 Z1085 21),(R u100 Z1750 100),Z2806⟩,⟨⟨Z550,Z3923,Z550,Z550⟩,Z1232,(R u101 Z1997 101),(R u121 Z3029 121)⟩,⟨⟨Z777,Z4050,Z777,Z777⟩,Z1431,(R u108 (R u100 Z2263 100) 108),Z3324⟩⟩,⟨⟨⟨Z175,Z3574,Z175,Z175⟩,Z979,Z1580,(R u52 Z2600 52)⟩,⟨⟨(R u65 Z450 65),Z3795,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1140 21),Z1817,(R u52 Z2866 52)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z3950,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R Z1309 u28 28),(R u100 Z2048 100),(R Z3155 u127 127)⟩,⟨⟨Z796,(R Z4076 u60 60),Z796,Z796⟩,(R u21 Z1461 21),Z2336,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3384,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z807,Z4085,Z807,Z807⟩,(R u85 Z1487 85),Z2344⟩,⟨⟨(R u100 Z183 100),Z3591,(R u100 Z183 100),(R u100 Z183 100)⟩,Z985,Z1591,Z2639⟩,⟨⟨Z463,Z3820,Z463,Z463⟩,(R u85 Z1156 85),(R u108 (R u100 Z1855 100) 108),Z2888⟩,⟨⟨(R Z642 u5 5),Z3963,(R Z642 u5 5),(R Z642 u5 5)⟩,(R (R Z1314 u28 28) u58 58),Z2053,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3439,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4125,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1515,Z2375⟩,⟨⟨Z289,Z3639,Z289,Z289⟩,Z1036,Z1641,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z501,Z3874,Z501,Z501⟩,Z1195,Z1905,(R u121 Z2931 121)⟩,⟨⟨Z701,Z4000,Z701,Z701⟩,(R (R Z1363 u28 28) u59 59),Z2117,Z3209⟩⟩,⟨⟨⟨Z88,Z3500,Z88,Z88⟩,⟨Z922,(R Z4145 u60 60),Z922,Z922⟩,Z1538,Z2435⟩,⟨⟨Z346,Z3710,Z346,Z346⟩,(R u85 Z1068 85),(R u37 (R u1 Z1677 1) 37),Z2792⟩,⟨⟨Z528,Z3905,Z528,Z528⟩,Z1221,(R u101 Z1940 101),(R u121 Z2974 121)⟩,⟨⟨(R u47 Z743 47),(R Z4031 u60 60),(R u47 Z743 47),(R u47 Z743 47)⟩,Z1391,(R u108 Z2205 108),(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3540,(R u65 Z130 65),(R u65 Z130 65)⟩,Z946,Z1558,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z417 1),Z3762,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1107 85),Z1765,(R u63 Z2824 63)⟩,⟨⟨Z557,Z3930,Z557,Z557⟩,(R u57 Z1248 57),Z2025,(R u108 Z3088 108)⟩,⟨⟨Z784,Z4059,Z784,Z784⟩,Z1436,(R u108 Z2272 108),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z812,Z4096,Z812,Z812⟩,Z1496,Z2348⟩,⟨⟨Z247,Z3613,Z247,Z247⟩,(R u52 Z993 52),Z1606,(R Z2644 u116 116)⟩,⟨⟨Z472,Z3827,Z472,Z472⟩,(R u85 Z1166 85),(R u37 Z1875 37),(R Z2906 u116 116)⟩,⟨⟨Z648,Z3970,Z648,Z648⟩,Z1325,Z2057,Z3186⟩⟩,⟨⟨⟨Z61,Z3447,Z61,Z61⟩,⟨Z894,Z4129,Z894,Z894⟩,Z1519,Z2381⟩,⟨⟨(R Z296 u69 69),Z3649,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1040 u116 116),Z1645,Z2753⟩,⟨⟨Z507,Z3879,Z507,Z507⟩,Z1200,(R u37 Z1909 37),(R u121 Z2935 121)⟩,⟨⟨Z708,(R Z4011 u60 60),Z708,Z708⟩,(R Z1367 u59 59),(R (R Z2141 u44 44) u58 58),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3510,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z926,Z4154,Z926,Z926⟩,Z1542,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z369,Z3716,Z369,Z369⟩,(R u21 Z1077 21),(R u101 (R u65 Z1703 65) 101),Z2796⟩,⟨⟨Z538,Z3910,Z538,Z538⟩,Z1225,(R u47 (R u37 Z1960 37) 47),(R u121 Z2978 121)⟩,⟨⟨Z767,Z4041,Z767,Z767⟩,Z1422,(R u108 (R u100 Z2254 100) 108),(R Z3315 u127 127)⟩⟩,⟨⟨⟨Z149,Z3563,Z149,Z149⟩,Z959,(R u63 Z1562 63),(R Z2589 u116 116)⟩,⟨⟨(R u65 Z437 65),Z3773,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1111 85),(R u100 Z1797 100),Z2842⟩,⟨⟨Z565,Z3934,Z565,Z565⟩,(R u121 Z1271 121),(R Z2034 u36 36),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z789,Z4068,Z789,Z789⟩,Z1445,(R u47 (R u37 Z2291 37) 47),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3427,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z818,Z4114,Z818,Z818⟩,Z1504,Z2358⟩,⟨⟨Z262,Z3617,Z262,Z262⟩,(R u52 Z1005 52),(R (R Z1628 u28 28) u64 64),(R u52 Z2654 52)⟩,⟨⟨Z476,Z3833,Z476,Z476⟩,(R u85 Z1171 85),(R u101 Z1891 101),(R Z2911 u116 116)⟩,⟨⟨Z660,Z3974,Z660,Z660⟩,Z1337,(R u57 Z2074 57),Z3198⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3454,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z899,Z4134,Z899,Z899⟩,Z1525,(R u63 (R u47 Z2390 47) 63)⟩,⟨⟨(R Z326 u5 5),Z3665,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1050 21),Z1653,Z2767⟩,⟨⟨Z515,Z3883,Z515,Z515⟩,Z1213,(R u37 Z1913 37),(R u121 Z2939 121)⟩,⟨⟨Z718,Z4018,Z718,Z718⟩,Z1374,(R u108 Z2154 108),Z3303⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3517,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z930,Z4163,Z930,Z930⟩,Z1546,(R u57 Z2490 57)⟩,⟨⟨Z379,Z3722,Z379,Z379⟩,(R u21 Z1082 21),Z1730,Z2802⟩,⟨⟨Z544,Z3919,Z544,Z544⟩,Z1229,(R u101 Z1987 101),(R u121 Z2982 121)⟩,⟨⟨(R Z774 u111 111),Z4046,(R Z774 u111 111),(R Z774 u111 111)⟩,Z1427,(R u108 Z2259 108),Z3321⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3569,(R Z164 u36 36),(R Z164 u36 36)⟩,Z970,Z1570,(R Z2593 u116 116)⟩,⟨⟨(R u65 Z446 65),Z3780,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1130 21),(R u100 Z1801 100),(R Z2856 u127 127)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3940,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1282,Z2045,(R u121 Z3137 121)⟩,⟨⟨Z793,Z4072,Z793,Z793⟩,(R u21 Z1452 21),Z2329,Z3342⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3433,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4120,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1511,Z2369⟩,⟨⟨(R Z272 u5 5),Z3632,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1017,(R (R Z1632 u28 28) u64 64),(R (R u52 (R Z2672 u36 36) 52) u60 60)⟩,⟨⟨Z491,Z3861,Z491,Z491⟩,Z1190,(R u101 Z1896 101),(R u57 Z2927 57)⟩,⟨⟨Z693,Z3996,Z693,Z693⟩,Z1341,(R u121 Z2102 121),Z3205⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3488,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z906,(R Z4138 u60 60),Z906,Z906⟩,Z1532,(R u63 (R u47 Z2398 47) 63)⟩,⟨⟨Z334,Z3689,Z334,Z334⟩,(R u85 Z1061 85),Z1657,Z2776⟩,⟨⟨Z519,Z3896,Z519,Z519⟩,Z1217,(R u101 Z1936 101),(R u121 Z2943 121)⟩,⟨⟨Z722,Z4026,Z722,Z722⟩,Z1385,Z2170,Z3307⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3524,(R u65 Z125 65),(R u65 Z125 65)⟩,Z941,Z1553,Z2548⟩,⟨⟨Z403,Z3758,Z403,Z403⟩,(R u85 Z1103 85),(R u100 Z1751 100),(R u63 Z2811 63)⟩,⟨⟨Z551,Z3925,Z551,Z551⟩,Z1235,(R u101 Z2000 101),(R u121 Z3039 121)⟩,⟨⟨Z778,Z4054,Z778,Z778⟩,Z1432,(R u108 (R u100 Z2266 100) 108),Z3325⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3575,(R u100 Z177 100),(R u100 Z177 100)⟩,Z980,Z1582,(R u52 Z2601 52)⟩,⟨⟨Z455,Z3799,Z455,Z455⟩,(R u21 Z1141 21),(R u100 Z1845 100),Z2869⟩,⟨⟨(R u108 Z595 108),Z3951,(R u108 Z595 108),(R u108 Z595 108)⟩,(R (R Z1310 u28 28) u58 58),(R u100 Z2049 100),Z3158⟩,⟨⟨Z797,Z4077,Z797,Z797⟩,Z1470,Z2340,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3386,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z809,Z4086,Z809,Z809⟩,(R u85 Z1488 85),Z2345⟩,⟨⟨Z184,Z3598,Z184,Z184⟩,Z988,Z1596,(R Z2641 u116 116)⟩,⟨⟨Z469,Z3823,Z469,Z469⟩,(R u85 Z1157 85),(R u108 (R u100 Z1859 100) 108),Z2893⟩,⟨⟨(R Z644 u5 5),Z3964,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1316,(R u100 Z2054 100),(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3443,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4126,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1516,Z2376⟩,⟨⟨Z290,Z3642,Z290,Z290⟩,(R Z1037 u116 116),Z1642,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z502,Z3875,Z502,Z502⟩,Z1196,(R u37 Z1906 37),(R u121 Z2932 121)⟩,⟨⟨Z702,Z4002,Z702,Z702⟩,(R (R Z1364 u28 28) u59 59),Z2135,Z3210⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3505,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z923,Z4148,Z923,Z923⟩,Z1539,(R u47 Z2437 47)⟩,⟨⟨(R Z349 u69 69),Z3712,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1069 85),(R u37 (R u1 Z1678 1) 37),Z2793⟩,⟨⟨Z531,Z3907,Z531,Z531⟩,Z1222,(R u101 Z1941 101),(R u121 Z2975 121)⟩,⟨⟨Z752,Z4034,Z752,Z752⟩,Z1392,(R Z2222 u111 111),(R Z3312 u127 127)⟩⟩,⟨⟨⟨Z139,Z3545,Z139,Z139⟩,Z953,Z1559,Z2577⟩,⟨⟨(R u1 Z421 1),Z3763,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1108 85),Z1785,Z2829⟩,⟨⟨Z558,Z3931,Z558,Z558⟩,(R u57 Z1251 57),Z2026,(R u108 Z3097 108)⟩,⟨⟨Z785,Z4061,Z785,Z785⟩,Z1438,Z2276,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3399,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z813,(R Z4097 u60 60),Z813,Z813⟩,Z1500,Z2349⟩,⟨⟨Z258,Z3614,Z258,Z258⟩,Z995,Z1608,(R Z2645 u116 116)⟩,⟨⟨Z473,Z3829,Z473,Z473⟩,(R u85 Z1167 85),(R u37 (R Z1888 u5 5) 37),(R Z2907 u116 116)⟩,⟨⟨Z651,Z3971,Z651,Z651⟩,Z1328,Z2064,Z3187⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3449,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z896,(R Z4130 u60 60),Z896,Z896⟩,Z1520,(R u63 (R u47 Z2385 47) 63)⟩,⟨⟨(R Z298 u69 69),Z3651,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1041 u116 116),Z1647,Z2764⟩,⟨⟨Z509,Z3880,Z509,Z509⟩,Z1201,(R u37 Z1910 37),(R u121 Z2936 121)⟩,⟨⟨Z710,(R Z4012 u60 60),Z710,Z710⟩,Z1369,(R Z2142 u58 58),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3512,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z927,(R Z4156 u60 60),Z927,Z927⟩,Z1543,(R u108 Z2474 108)⟩,⟨⟨Z372,Z3718,Z372,Z372⟩,(R u21 Z1078 21),(R u101 (R u65 Z1704 65) 101),Z2797⟩,⟨⟨Z539,Z3911,Z539,Z539⟩,Z1226,(R u47 (R u37 Z1969 37) 47),(R u121 Z2979 121)⟩,⟨⟨Z771,Z4042,Z771,Z771⟩,Z1423,(R u108 Z2255 108),Z3317⟩⟩,⟨⟨⟨Z152,Z3564,Z152,Z152⟩,Z967,(R u63 Z1563 63),(R Z2590 u116 116)⟩,⟨⟨(R u65 Z440 65),Z3774,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1112 85),(R u100 Z1798 100),Z2851⟩,⟨⟨Z570,Z3935,Z570,Z570⟩,(R u121 Z1274 121),(R u100 Z2042 100),(R u57 Z3111 57)⟩,⟨⟨Z790,Z4069,Z790,Z790⟩,Z1446,(R u101 Z2307 101),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3428,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z819,Z4115,Z819,Z819⟩,Z1506,Z2359⟩,⟨⟨Z265,Z3618,Z265,Z265⟩,(R u52 Z1008 52),(R (R Z1629 u28 28) u64 64),(R u52 Z2660 52)⟩,⟨⟨Z478,Z3835,Z478,Z478⟩,Z1180,(R u101 Z1892 101),(R u57 Z2924 57)⟩,⟨⟨(R Z670 u69 69),(R Z3978 u60 60),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1338,(R u57 Z2080 57),Z3199⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3456,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z900,Z4135,Z900,Z900⟩,Z1527,(R u63 (R u47 Z2392 47) 63)⟩,⟨⟨Z331,Z3666,Z331,Z331⟩,(R u21 Z1052 21),Z1654,Z2768⟩,⟨⟨Z516,Z3885,Z516,Z516⟩,Z1214,(R u101 Z1932 101),(R u121 Z2940 121)⟩,⟨⟨Z719,Z4023,Z719,Z719⟩,Z1375,(R u108 Z2158 108),Z3304⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3519,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z932,(R Z4165 u60 60),Z932,Z932⟩,Z1547,Z2511⟩,⟨⟨Z400,Z3724,Z400,Z400⟩,(R u21 Z1083 21),Z1732,Z2803⟩,⟨⟨Z546,Z3921,Z546,Z546⟩,Z1230,(R u101 Z1988 101),(R u121 Z3027 121)⟩,⟨⟨(R Z775 u111 111),(R Z4047 u60 60),(R Z775 u111 111),(R Z775 u111 111)⟩,Z1429,(R u108 (R u100 Z2260 100) 108),Z3322⟩⟩,⟨⟨⟨Z173,Z3570,Z173,Z173⟩,Z971,(R u63 Z1571 63),Z2594⟩,⟨⟨(R u65 Z447 65),Z3793,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1131 21),Z1808,(R Z2858 u127 127)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3944,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1288,Z2046,(R u121 Z3138 121)⟩,⟨⟨Z794,Z4073,Z794,Z794⟩,(R u21 Z1455 21),Z2330,Z3351⟩⟩⟩,⟨⟨⟨⟨Z35,Z3434,Z35,Z35⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z4121 u60 60),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1512,Z2370⟩,⟨⟨Z284,Z3633,Z284,Z284⟩,Z1020,Z1633,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z495,Z3866,Z495,Z495⟩,Z1191,(R u101 Z1898 101),(R u57 Z2928 57)⟩,⟨⟨Z694,Z3997,Z694,Z694⟩,Z1352,(R u121 Z2106 121),Z3206⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z908,Z4139,Z908,Z908⟩,Z1533,(R u63 (R u47 Z2399 47) 63)⟩,⟨⟨Z335,Z3690,Z335,Z335⟩,(R u85 Z1062 85),Z1658,Z2778⟩,⟨⟨Z520,Z3897,Z520,Z520⟩,Z1218,(R u101 Z1937 101),(R u121 Z2944 121)⟩,⟨⟨Z723,Z4027,Z723,Z723⟩,Z1388,(R u47 Z2188 47),Z3308⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3525,(R u65 Z126 65),(R u65 Z126 65)⟩,Z943,Z1554,(R u52 Z2553 52)⟩,⟨⟨Z404,Z3759,Z404,Z404⟩,(R u85 Z1104 85),(R u100 Z1752 100),(R u63 Z2814 63)⟩,⟨⟨Z554,Z3926,Z554,Z554⟩,(R u57 Z1239 57),(R Z2009 u111 111),(R u121 Z3040 121)⟩,⟨⟨Z780,Z4055,Z780,Z780⟩,Z1433,(R u108 (R u100 Z2267 100) 108),Z3326⟩⟩,⟨⟨⟨Z178,Z3577,Z178,Z178⟩,Z981,Z1584,(R u52 Z2604 52)⟩,⟨⟨Z459,Z3810,Z459,Z459⟩,(R u21 Z1142 21),(R u108 (R u100 Z1846 100) 108),(R u52 Z2872 52)⟩,⟨⟨Z612,Z3952,Z612,Z612⟩,(R (R Z1311 u28 28) u58 58),(R u100 Z2050 100),Z3178⟩,⟨⟨Z801,Z4082,Z801,Z801⟩,(R u85 Z1475 85),Z2341,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3390,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z810,Z4088,Z810,Z810⟩,(R u85 Z1490 85),Z2346⟩,⟨⟨(R u100 Z185 100),Z3602,(R u100 Z185 100),(R u100 Z185 100)⟩,Z989,(R Z1601 u127 127),(R Z2642 u116 116)⟩,⟨⟨Z470,Z3825,Z470,Z470⟩,(R u85 Z1158 85),(R u108 (R u100 Z1862 100) 108),Z2894⟩,⟨⟨Z645,Z3965,Z645,Z645⟩,Z1320,(R u100 Z2055 100),(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3445,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4127,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1517,Z2377⟩,⟨⟨Z291,Z3644,Z291,Z291⟩,(R Z1038 u116 116),Z1643,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z504,Z3876,Z504,Z504⟩,Z1197,(R u37 Z1907 37),(R u121 Z2933 121)⟩,⟨⟨Z705,Z4004,Z705,Z705⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2138 u44 44) u58 58),(R u63 (R u47 Z3225 47) 63)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3508,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z924,(R Z4151 u60 60),Z924,Z924⟩,Z1540,(R u47 Z2439 47)⟩,⟨⟨(R Z352 u69 69),Z3713,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 (R u65 Z1692 65) 101),Z2794⟩,⟨⟨Z532,Z3908,Z532,Z532⟩,Z1223,Z1957,(R u121 Z2976 121)⟩,⟨⟨Z761,Z4035,Z761,Z761⟩,Z1393,(R u108 (R u100 Z2251 100) 108),(R Z3313 u127 127)⟩⟩,⟨⟨⟨Z141,Z3546,Z141,Z141⟩,Z954,(R u63 Z1560 63),Z2586⟩,⟨⟨Z429,Z3764,Z429,Z429⟩,(R u85 Z1109 85),(R Z1788 u36 36),Z2838⟩,⟨⟨Z560,Z3932,Z560,Z560⟩,(R u121 Z1265 121),Z2031,(R Z3100 u116 116)⟩,⟨⟨Z787,(R Z4062 u60 60),Z787,Z787⟩,Z1441,(R u47 (R u37 Z2278 37) 47),Z3334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3401,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z816,(R Z4098 u60 60),Z816,Z816⟩,Z1501,Z2353⟩,⟨⟨Z259,Z3615,Z259,Z259⟩,(R u52 Z996 52),Z1609,(R u52 Z2648 52)⟩,⟨⟨Z474,Z3830,Z474,Z474⟩,(R u85 Z1168 85),(R u101 Z1889 101),(R Z2908 u116 116)⟩,⟨⟨Z654,Z3972,Z654,Z654⟩,Z1335,(R u57 Z2067 57),Z3188⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3451,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z897,Z4131,Z897,Z897⟩,Z1521,(R u63 (R u47 Z2388 47) 63)⟩,⟨⟨(R Z322 u5 5),Z3661,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u21 Z1044 21),Z1649,Z2765⟩,⟨⟨Z512,Z3881,Z512,Z512⟩,Z1202,(R u37 Z1911 37),(R u121 Z2937 121)⟩,⟨⟨Z712,Z4014,Z712,Z712⟩,Z1372,(R (R Z2143 u44 44) u58 58),Z3301⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3514,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z928,(R Z4157 u60 60),Z928,Z928⟩,Z1544,(R Z2485 u111 111)⟩,⟨⟨Z374,Z3719,Z374,Z374⟩,(R u21 Z1080 21),Z1712,Z2798⟩,⟨⟨Z541,(R Z3915 u60 60),Z541,Z541⟩,Z1227,(R u47 (R u37 Z1972 37) 47),(R u121 Z2980 121)⟩,⟨⟨(R Z772 u111 111),Z4044,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1424,(R u108 (R u100 Z2257 100) 108),Z3318⟩⟩,⟨⟨⟨Z155,Z3566,Z155,Z155⟩,Z968,Z1565,(R Z2591 u116 116)⟩,⟨⟨(R u65 Z441 65),Z3776,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1128,(R u100 Z1799 100),(R Z2853 u127 127)⟩,⟨⟨Z576,Z3936,Z576,Z576⟩,(R u121 Z1277 121),(R u100 Z2043 100),(R u57 Z3112 57)⟩,⟨⟨Z791,Z4070,Z791,Z791⟩,Z1447,(R u101 Z2320 101),Z3340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3430,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z822,Z4117,Z822,Z822⟩,Z1507,Z2365⟩,⟨⟨(R Z270 u5 5),Z3619,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1010 u28 28),(R Z1630 u64 64),(R (R u52 (R Z2668 u36 36) 52) u60 60)⟩,⟨⟨Z479,Z3841,Z479,Z479⟩,Z1182,(R u101 Z1894 101),(R u57 Z2925 57)⟩,⟨⟨Z671,Z3986,Z671,Z671⟩,Z1339,(R u121 Z2096 121),Z3200⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3458,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z901,Z4136,Z901,Z901⟩,Z1529,(R u63 (R u47 Z2394 47) 63)⟩,⟨⟨Z332,Z3668,Z332,Z332⟩,(R u21 (R Z1059 u5 5) 21),Z1655,Z2770⟩,⟨⟨Z517,Z3886,Z517,Z517⟩,Z1215,(R u101 Z1933 101),(R u121 Z2941 121)⟩,⟨⟨Z720,Z4024,Z720,Z720⟩,Z1377,Z2161,Z3305⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3521,(R u65 Z117 65),(R u65 Z117 65)⟩,Z934,Z1548,(R u121 Z2516 121)⟩,⟨⟨Z401,Z3746,Z401,Z401⟩,(R u21 Z1084 21),(R Z1735 u36 36),Z2804⟩,⟨⟨Z548,Z3922,Z548,Z548⟩,Z1231,(R u101 Z1996 101),(R u121 Z3028 121)⟩,⟨⟨(R Z776 u111 111),Z4048,(R Z776 u111 111),(R Z776 u111 111)⟩,Z1430,(R u108 Z2261 108),Z3323⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3572,(R u100 Z174 100),(R u100 Z174 100)⟩,Z972,(R u63 Z1572 63),(R u52 Z2598 52)⟩,⟨⟨(R u65 Z449 65),Z3794,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1133 21),Z1811,Z2859⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3946,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1293,Z2047,(R u121 Z3150 121)⟩,⟨⟨Z795,Z4075,Z795,Z795⟩,(R u21 Z1456 21),Z2335,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3436,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4122,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1513,Z2371⟩,⟨⟨Z287,Z3635,Z287,Z287⟩,Z1023,Z1637,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z497,Z3868,Z497,Z497⟩,Z1193,(R u101 Z1901 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z697,Z3998,Z697,Z697⟩,Z1353,(R u121 Z2109 121),Z3207⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3491,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z920,Z4142,Z920,Z920⟩,Z1536,(R u47 Z2400 47)⟩,⟨⟨Z343,Z3707,Z343,Z343⟩,(R u85 Z1065 85),(R u37 (R u1 Z1666 1) 37),Z2790⟩,⟨⟨Z521,Z3899,Z521,Z521⟩,Z1219,(R u101 Z1938 101),(R u121 Z2945 121)⟩,⟨⟨Z724,Z4028,Z724,Z724⟩,Z1389,(R (R Z2194 u44 44) u59 59),Z3309⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3536,(R u65 Z128 65),(R u65 Z128 65)⟩,Z944,Z1556,(R u52 Z2557 52)⟩,⟨⟨Z405,Z3760,Z405,Z405⟩,(R u85 Z1105 85),(R u100 Z1754 100),(R u63 Z2815 63)⟩,⟨⟨Z555,Z3927,Z555,Z555⟩,(R u57 Z1242 57),Z2011,(R u121 Z3041 121)⟩,⟨⟨Z782,Z4056,Z782,Z782⟩,Z1434,(R u108 Z2268 108),Z3327⟩⟩,⟨⟨⟨Z179,Z3578,Z179,Z179⟩,Z982,Z1585,Z2613⟩,⟨⟨Z460,Z3816,Z460,Z460⟩,(R u21 Z1143 21),(R u108 (R u100 Z1849 100) 108),(R Z2883 u64 64)⟩,⟨⟨Z618,Z3953,Z618,Z618⟩,(R (R Z1312 u28 28) u58 58),Z2051,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z805,Z4083,Z805,Z805⟩,(R u85 Z1481 85),Z2342,Z3378⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
