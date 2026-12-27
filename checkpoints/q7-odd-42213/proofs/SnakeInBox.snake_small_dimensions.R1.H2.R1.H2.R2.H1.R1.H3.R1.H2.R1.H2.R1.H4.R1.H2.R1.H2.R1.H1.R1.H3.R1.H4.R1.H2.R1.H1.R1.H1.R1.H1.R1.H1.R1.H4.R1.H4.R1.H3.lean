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
private def s2652260 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 106114751766673) (lf 827433) (lf 9518817198302440767492)) (node (lf 7674638256168252850312) (lf 35738222026805) (lf 9224480056518695862450) (lf 7674638256168252850312)) (node (lf 35736342749209) (lf 9445602264933595480224) (lf 3244363) (lf 35736342749209)) (node (lf 101716705222821) (lf 5839151123) (lf 1597603) (lf 101716705222821))) (node (node (lf 11074117765) (lf 12550856883) (lf 139104396091621) (lf 11074117765)) (node (lf 10182836931262867980292) (lf 106115557187741) (lf 1135045110511911098) (lf 10182836931262867980292)) (node (lf 303139) (lf 15369543813) (lf 3285391) (lf 303139)) (node (lf 1053944579064430754) (lf 68725987057741) (lf 105565196386356) (lf 1053944579064430754))) (node (node (lf 13356032135) (lf 9002857885867424645268) (lf 1080995317913600174) (lf 13356032135)) (node (lf 47832446984211) (lf 35738356244535) (lf 141304224686273) (lf 47832446984211)) (node (lf 99517145063557) (lf 1679555) (lf 10469212184) (lf 99517145063557)) (node (lf 1433647) (lf 794655) (lf 15772155968) (lf 1433647))) (node (node (lf 95118293082253) (lf 101717107974313) (lf 67076786634802) (lf 95118293082253)) (node (lf 121506840682645) (lf 105015642808479) (lf 3227941) (lf 121506840682645)) (node (lf 88859811084653856798556166) (lf 909391) (lf 100066027552796) (lf 88859811084653856798556166)) (node (lf 62126769446959) (lf 1062975421309026468) (lf 16912449622) (lf 62126769446959)))) (node (node (node (lf 1335431) (lf 132504104607913) (lf 876643) (lf 1335431)) (node (lf 10134659219) (lf 68723570860085) (lf 2007269) (lf 10134659219)) (node (lf 53328528777241) (lf 680003) (lf 3162451) (lf 53328528777241)) (node (lf 792726454291169416) (lf 1810643) (lf 1335392) (lf 792726454291169416))) (node (node (lf 1105927) (lf 32988906012692) (lf 139104396091565) (lf 1105927)) (node (lf 99516339626117) (lf 139100906021021) (lf 68727664771132) (lf 99516339626117)) (node (lf 1368227) (lf 13893165191) (lf 3219847) (lf 1368227)) (node (lf 7315267629) (lf 12839366271999406604316) (lf 12214517814) (lf 7315267629))) (node (node (lf 22541666164743) (lf 30239925518358) (lf 132507192107217) (lf 22541666164743)) (node (lf 100615985488007) (lf 4362592303) (lf 3162371) (lf 100615985488007)) (node (lf 125906229502117) (lf 1794243) (lf 548888) (lf 125906229502117)) (node (lf 4228243495) (lf 6510321745) (lf 786499) (lf 4228243495))) (node (node (lf 9961593105864873598982) (lf 105565532881064) (lf 2007251) (lf 9961593105864873598982)) (node (lf 8117414157133615939724) (lf 35738289143856) (lf 3162411) (lf 8117414157133615939724)) (node (lf 100616656707719) (lf 62128917192783) (lf 10469769244) (lf 100616656707719)) (node (lf 35737416572945) (lf 61029808136231) (lf 1925216) (lf 35737416572945)))) (node (node (node (lf 873787397950718084) (lf 3691421747) (lf 2056427) (lf 873787397950718084)) (node (lf 7748434236364146507923) (lf 35738221912093) (lf 2056315) (lf 7748434236364146507923)) (node (lf 35736342700049) (lf 1728707) (lf 3293533) (lf 35736342700049)) (node (lf 876589) (lf 47834259308566) (lf 16107462768) (lf 876589))) (node (node (lf 2617434119) (lf 103916265447573) (lf 9298240007368015970476) (lf 2617434119)) (node (lf 1237015) (lf 106115557073053) (lf 9445872513900345131196) (lf 1237015)) (node (lf 29140078370853) (lf 1712327) (lf 10939924496) (lf 29140078370853)) (node (lf 11879686309) (lf 14832738461) (lf 131953610063926) (lf 11879686309))) (node (node (lf 92918464454791) (lf 101717107859607) (lf 132507057660081) (lf 92918464454791)) (node (lf 17593863946248) (lf 4228309023) (lf 3260675) (lf 17593863946248)) (node (lf 8412490009117514285188) (lf 7315628109) (lf 15301640216) (lf 8412490009117514285188)) (node (lf 16040468655) (lf 6913040483) (lf 16107724912) (lf 16040468655))) (node (node (lf 113810124972175) (lf 4501284810151336230938) (lf 2023635) (lf 113810124972175)) (node (lf 87421577519247) (lf 106115691323553) (lf 3309867) (lf 87421577519247)) (node (lf 127005338427527) (lf 12396716465226540220432) (lf 98966650126366) (lf 127005338427527)) (node (lf 97318524493969) (lf 1071983720075411622) (lf 15772450916) (lf 97318524493969)))) (node (node (node (lf 2483200005) (lf 3691405331) (lf 68727060930605) (lf 2483200005)) (node (lf 15944596496389) (lf 68723570810909) (lf 1007675) (lf 15944596496389)) (node (lf 88521357631633) (lf 1876165) (lf 3178861) (lf 88521357631633)) (node (lf 1532077) (lf 1126020867820241050) (lf 11275075624) (lf 1532077))) (node (node (lf 13355786375) (lf 9002857885867424759972) (lf 132507192058063) (lf 13355786375)) (node (lf 47830836387863) (lf 139100905971885) (lf 9445872510601273245884) (lf 47830836387863)) (node (lf 88255274378863047984037892) (lf 1712265) (lf 9664462864) (lf 88255274378863047984037892)) (node (lf 11611185293) (lf 794715) (lf 12885688384) (lf 11611185293))) (node (node (lf 11342520453) (lf 9076626847213796245654) (lf 1153054011731607728) (lf 11342520453)) (node (lf 102815008792731) (lf 106115691372719) (lf 3244303) (lf 102815008792731)) (node (lf 30239321546759) (lf 15906480269) (lf 16912449560) (lf 30239321546759)) (node (lf 16040452239) (lf 130307497681061) (lf 15435874390) (lf 16040452239))) (node (node (lf 2951695242168969035784) (lf 12550824091) (lf 2056371) (lf 2951695242168969035784)) (node (lf 855771900802154638) (lf 141300197695649) (lf 3211583) (lf 855771900802154638)) (node (lf 26940786663461) (lf 16174948557) (lf 138549069316126) (lf 26940786663461)) (node (lf 132503030849681) (lf 843877) (lf 16912449643) (lf 132503030849681))))) (node (node (node (node (lf 1106053) (lf 132504104607917) (lf 925737) (lf 1106053)) (node (lf 7674638256168252833928) (lf 35738222026781) (lf 16980549861) (lf 7674638256168252833928)) (node (lf 53330676293663) (lf 9445602264933327044768) (lf 3293515) (lf 53330676293663)) (node (lf 97318121808009) (lf 12470404365078690807826) (lf 704547) (lf 97318121808009))) (node (node (lf 13221601413) (lf 12282388627) (lf 132507057823949) (lf 13221601413)) (node (lf 99516339626131) (lf 139101174472891) (lf 2072701) (lf 99516339626131)) (node (lf 319523) (lf 1630279) (lf 3342703) (lf 319523)) (node (lf 1417261) (lf 53332555702301) (lf 12080300084) (lf 1417261))) (node (node (lf 7305658333200028598407) (lf 1499191) (lf 1076488969238724782) (lf 7305658333200028598407)) (node (lf 47832447049751) (lf 4362592315) (lf 17249042672) (lf 47832447049751)) (node (lf 125906229469349) (lf 1794253) (lf 10603446296) (lf 125906229469349)) (node (lf 3288719399) (lf 745559) (lf 131954281152576) (lf 3288719399))) (node (node (lf 112710479126669) (lf 106115288719529) (lf 2023669) (lf 112710479126669)) (node (lf 6936696433977169445004) (lf 864796144299262110) (lf 3211559) (lf 6936696433977169445004)) (node (lf 100617059377319) (lf 16040730831) (lf 105563585773596) (lf 100617059377319)) (node (lf 35737416605737) (lf 1099004218327990436) (lf 15301640288) (lf 35737416605737)))) (node (node (node (lf 1597575) (lf 132503030800529) (lf 1007723) (lf 1597575)) (node (lf 14161191059) (lf 35738221977645) (lf 16443547829) (lf 14161191059)) (node (lf 35736342732817) (lf 811075) (lf 3227987) (lf 35736342732817)) (node (lf 828755251310133384) (lf 1728661) (lf 15302156388) (lf 828755251310133384))) (node (node (lf 1543577607) (lf 29140413874196) (lf 139104127590605) (lf 1543577607)) (node (lf 10537312389) (lf 106115557138605) (lf 563017030879117372) (lf 10537312389)) (node (lf 1466531) (lf 15503777927) (lf 9663873040) (lf 1466531)) (node (lf 4094009381) (lf 16980353243) (lf 12214599734) (lf 4094009381))) (node (node (lf 13745036271621) (lf 34088551759894) (lf 132507192107185) (lf 13745036271621)) (node (lf 86871553228934) (lf 4362592287) (lf 3187075) (lf 86871553228934)) (node (lf 125905692565637) (lf 1053962173398220994) (lf 1597464) (lf 125905692565637)) (node (lf 7449468967) (lf 6510321697) (lf 1597536) (lf 7449468967))) (node (node (lf 87420906365063) (lf 4228358203) (lf 2007219) (lf 87420906365063)) (node (lf 8117414157133615890572) (lf 35738289143840) (lf 3195179) (lf 8117414157133615890572)) (node (lf 127005875314855) (lf 62128917192781) (lf 125354795368476) (lf 127005875314855)) (node (lf 62125695639569) (lf 131407143297191) (lf 16107044960) (lf 62125695639569)))) (node (node (node (lf 1409359877) (lf 3959857203) (lf 1941613) (lf 1409359877)) (node (lf 1220629) (lf 68723839311917) (lf 1024123) (lf 1220629)) (node (lf 53328528744465) (lf 1859779) (lf 3318163) (lf 53328528744465)) (node (lf 10994736881380318609442) (lf 1794139) (lf 16912769148) (lf 10994736881380318609442))) (node (node (lf 4765048839) (lf 101716973625493) (lf 1957999) (lf 4765048839)) (node (lf 30238247673875) (lf 139101174472877) (lf 9445872513900345000124) (lf 30238247673875)) (node (lf 29139809902597) (lf 1630345) (lf 100065222246416) (lf 29139809902597)) (node (lf 12685025453) (lf 16980353181) (lf 138550679928886) (lf 12685025453))) (node (node (lf 9731907719) (lf 7010591510958326464662) (lf 1153054011731837136) (lf 9731907719)) (node (lf 17593863929864) (lf 96111964126363120197550110) (lf 3293443) (lf 17593863929864)) (node (lf 8412526040113556504708) (lf 14832738501) (lf 15435874328) (lf 8412526040113556504708)) (node (lf 12819226791) (lf 106993846205060452603936802) (lf 16913031292) (lf 12819226791))) (node (node (lf 113811198828687) (lf 12819341499) (lf 2023603) (lf 113811198828687)) (node (lf 105014032031895) (lf 141300197744817) (lf 3326251) (lf 105014032031895)) (node (lf 127005875298439) (lf 16174948559) (lf 100066161770526) (lf 127005875298439)) (node (lf 132503030849705) (lf 1108012517094375590) (lf 138553766936676) (lf 132503030849705)))) (node (node (node (lf 9463472261) (lf 12282405043) (lf 68726792429645) (lf 9463472261)) (node (lf 29139004497941) (lf 68723570745373) (lf 16980599003) (lf 29139004497941)) (node (lf 106113677910173) (lf 1613957) (lf 3309933) (lf 106113677910173)) (node (lf 1433763) (lf 1810525) (lf 125355600674856) (lf 1433763))) (node (node (lf 10134610055) (lf 9002857885867424759956) (lf 132507192058031) (lf 10134610055)) (node (lf 30238247673863) (lf 139100905971869) (lf 1007679) (lf 30238247673863)) (node (lf 99517413531813) (lf 114362498449544) (lf 126453501706256) (lf 99517413531813)) (node (lf 15906218149) (lf 6510272591) (lf 125357211287616) (lf 15906218149))) (node (node (lf 11342585993) (lf 9076653869361651826838) (lf 1153054011597390000) (lf 11342585993)) (node (lf 120407194837147) (lf 106115691372703) (lf 3277077) (lf 120407194837147)) (node (lf 30239724199943) (lf 8707854109071898083468) (lf 86871887822876) (lf 30239724199943)) (node (lf 8781505959783715618958) (lf 130307497435301) (lf 876630) (lf 8781505959783715618958))) (node (node (lf 6493974569610265067656) (lf 16845856923) (lf 1859795) (lf 6493974569610265067656)) (node (lf 855771350710796430) (lf 7121298999747529801888) (lf 3342663) (lf 855771350710796430)) (node (lf 22542605918217) (lf 132505178579089) (lf 11275624488) (lf 22542605918217)) (node (lf 106114751766697) (lf 925799) (lf 138554572243056) (lf 106114751766697))))) (node (node (node (node (lf 1335429) (lf 132503030833297) (lf 893035) (lf 1335429)) (node (lf 5570207763) (lf 68723839311931) (lf 2072821) (lf 5570207763)) (node (lf 18143888220177) (lf 9445602263833815416992) (lf 3342667) (lf 18143888220177)) (node (lf 6789194545579406164104) (lf 1794259) (lf 1335382) (lf 6789194545579406164104))) (node (node (lf 11074183301) (lf 1482805) (lf 132507057823917) (lf 11074183301)) (node (lf 10537312403) (lf 103916399665309) (lf 68727664902236) (lf 10537312403)) (node (lf 811043) (lf 12027736546106338197510) (lf 3252619) (lf 811043)) (node (lf 3288703013) (lf 68725987057693) (lf 12080382004) (lf 3288703013))) (node (node (lf 1122313) (lf 34088551858214) (lf 1974385) (lf 1122313)) (node (lf 47832446984199) (lf 35738356211759) (lf 17249042624) (lf 47832446984199)) (node (lf 125905424130181) (lf 1695939) (lf 1335320) (lf 125905424130181)) (node (lf 4228259887) (lf 712783) (lf 704579) (lf 4228259887))) (node (node (lf 112710479093893) (lf 106115288703145) (lf 2056437) (lf 112710479093893)) (node (lf 8117288054694580748428) (lf 1581121) (lf 3227943) (lf 8117288054694580748428)) (node (lf 96218610196615) (lf 16040714439) (lf 13087506460) (lf 96218610196615)) (node (lf 35737416605713) (lf 1099008066820014244) (lf 15435874400) (lf 35737416605713)))) (node (node (node (lf 1335443) (lf 132504104607889) (lf 1941739) (lf 1335443)) (node (lf 10403111059) (lf 35738221977629) (lf 2007221) (lf 10403111059)) (node (lf 53328528777233) (lf 1614019) (lf 3342675) (lf 53328528777233)) (node (lf 828759099802173576) (lf 1810581) (lf 15436374118) (lf 828759099802173576))) (node (node (lf 2617319431) (lf 32988905898004) (lf 139104127590573) (lf 2617319431)) (node (lf 12147990677) (lf 106115557138589) (lf 68726725247036) (lf 12147990677)) (node (lf 1859747) (lf 127007486173319) (lf 85771570872336) (lf 1859747)) (node (lf 7315234853) (lf 14832853149) (lf 125356540198966) (lf 7315234853))) (node (node (lf 22541666164741) (lf 101717107957927) (lf 141303419363505) (lf 22541666164741)) (node (lf 17593863946260) (lf 4228341815) (lf 3227907) (lf 17593863946260)) (node (lf 125906229436549) (lf 1679437) (lf 704536) (lf 125906229436549)) (node (lf 11879702695) (lf 53332488618016) (lf 15302418532) (lf 11879702695))) (node (node (lf 113809185431687) (lf 4094124083) (lf 2056439) (lf 113809185431687)) (node (lf 1302559) (lf 35738289045536) (lf 3244331) (lf 1302559)) (node (lf 127004935774343) (lf 53331750395921) (lf 126454307012636) (lf 127004935774343)) (node (lf 91882494582086001678942224) (lf 1108016365720846534) (lf 16912449632) (lf 91882494582086001678942224)))) (node (node (node (lf 2483101701) (lf 3557187603) (lf 68727060930661) (lf 2483101701)) (node (lf 15944596496403) (lf 68723839311901) (lf 8389615707) (lf 15944596496403)) (node (lf 53330676293657) (lf 1679557) (lf 3162467) (lf 53330676293657)) (node (lf 1433773) (lf 761947) (lf 100066832859176) (lf 1433773))) (node (node (lf 10134560903) (lf 103915996881045) (lf 7449927727) (lf 10134560903)) (node (lf 47830433718291) (lf 139101174472861) (lf 9445872513899808129212) (lf 47830433718291)) (node (lf 55528894308389) (lf 1712325) (lf 13087408144) (lf 55528894308389)) (node (lf 15906250925) (lf 1135028616763637916) (lf 13087801408) (lf 15906250925))) (node (node (lf 11342520455) (lf 9076653869361651925158) (lf 1153054011731837104) (lf 11342520455)) (node (lf 10404368998033204142098) (lf 106115691405495) (lf 3326211) (lf 10404368998033204142098)) (node (lf 1368103) (lf 15906480325) (lf 1925144) (lf 1368103)) (node (lf 16040452263) (lf 15504023779) (lf 786518) (lf 16040452263))) (node (node (lf 927828394321764486) (lf 16845873339) (lf 2056419) (lf 927828394321764486)) (node (lf 105014032031887) (lf 106115557171377) (lf 3178801) (lf 105014032031887)) (node (lf 8486285992611741450374) (lf 14027448465) (lf 10603905054) (lf 8486285992611741450374)) (node (lf 106114751783057) (lf 1108016365720617126) (lf 131956831289446) (lf 106114751783057)))) (node (node (node (lf 10000343173) (lf 12550840499) (lf 68726792429613) (lf 10000343173)) (node (lf 29138736029701) (lf 95509714816837451367415836) (lf 16980598971) (lf 29138736029701)) (node (lf 106113677910161) (lf 15369543813) (lf 3211631) (lf 106113677910161)) (node (lf 1532079) (lf 68725987057755) (lf 126455112319016) (lf 1532079))) (node (node (lf 11208417415) (lf 9002839869819446395028) (lf 132507191861423) (lf 11208417415)) (node (lf 47830433718279) (lf 139100905906333) (lf 909375) (lf 47830433718279)) (node (lf 95119098552453) (lf 12175328519692063703106) (lf 15771762704) (lf 95119098552453)) (node (lf 15906349229) (lf 794711) (lf 126456722931776) (lf 15906349229))) (node (node (lf 1155085) (lf 9076653868811560468630) (lf 1007667) (lf 1155085)) (node (lf 51131384602653) (lf 106115691307167) (lf 3244315) (lf 51131384602653)) (node (lf 56628540203047) (lf 663631) (lf 10940022812) (lf 56628540203047)) (node (lf 1450033) (lf 1099008066820260036) (lf 1925206) (lf 1450033))) (node (node (lf 7674638247921714299016) (lf 9224227824150620029082) (lf 1859763) (lf 7674638247921714299016)) (node (lf 1318945) (lf 9445602264933595545776) (lf 3162443) (lf 1318945)) (node (lf 26940786647049) (lf 16174948497) (lf 12080930868) (lf 26940786647049)) (node (lf 97318390276241) (lf 843817) (lf 97318390276241) (lf 97318390276241))))) (node (node (node (node (lf 1597573) (lf 106114751733905) (lf 909419) (lf 1597573)) (node (lf 5570224147) (lf 33539064504349) (lf 16980549813) (lf 5570224147)) (node (lf 35736342732825) (lf 581699) (lf 3293521) (lf 35736342732825)) (node (lf 828759099802173604) (lf 1728659) (lf 786467) (lf 828759099802173604))) (node (node (lf 13221798021) (lf 32988906012708) (lf 139104396091597) (lf 13221798021)) (node (lf 12147925139) (lf 139100906021045) (lf 68727664902204) (lf 12147925139)) (node (lf 1351843) (lf 15503843527) (lf 3187075) (lf 1351843)) (node (lf 4094042157) (lf 68725718491165) (lf 105565330604086) (lf 4094042157))) (node (node (lf 13745036271623) (lf 34088551858198) (lf 62129856946225) (lf 13745036271623)) (node (lf 100615985488019) (lf 4362592311) (lf 17248944320) (lf 100615985488019)) (node (lf 99517413499013) (lf 1794255) (lf 11274616856) (lf 99517413499013)) (node (lf 7449485359) (lf 712735) (lf 1597526) (lf 7449485359))) (node (node (lf 918828892453707908) (lf 101717040857256) (lf 2007267) (lf 918828892453707908)) (node (lf 8117414157133615939732) (lf 35738356260897) (lf 3309863) (lf 8117414157133615939732)) (node (lf 127005338443943) (lf 1712209) (lf 10469687324) (lf 127005338443943)) (node (lf 62126769446957) (lf 1892455) (lf 876640) (lf 62126769446957)))) (node (node (node (lf 1597587) (lf 1466419) (lf 1958123) (lf 1597587)) (node (lf 14161207443) (lf 68723839311925) (lf 16577781943) (lf 14161207443)) (node (lf 53330676293661) (lf 1630403) (lf 3178845) (lf 53330676293661)) (node (lf 828759099802157192) (lf 1098999269451923604) (lf 1925283) (lf 828759099802157192))) (node (node (lf 4764803079) (lf 99517816152213) (lf 8855504637150434525356) (lf 4764803079)) (node (lf 12147925125) (lf 139101174472885) (lf 9445872513900345131228) (lf 12147925125)) (node (lf 1351717) (lf 1630405) (lf 86871082516496) (lf 1351717)) (node (lf 7315365933) (lf 16980353229) (lf 126456051843126) (lf 7315365933))) (node (node (lf 22541666230281) (lf 105015777091735) (lf 141303419347153) (lf 22541666230281)) (node (lf 13745371906056) (lf 4228309039) (lf 3252619) (lf 13745371906056)) (node (lf 6641602578041397330052) (lf 7315529805) (lf 786456) (lf 6641602578041397330052)) (node (lf 12819243183) (lf 1859683) (lf 876611) (lf 12819243183))) (node (node (lf 96217938927759) (lf 8254890043) (lf 2023651) (lf 96217938927759)) (node (lf 88521357582479) (lf 35738154827808) (lf 3260715) (lf 88521357582479)) (node (lf 127005875364007) (lf 62128917192721) (lf 10469859356) (lf 127005875364007)) (node (lf 106114751783081) (lf 1108016365720846502) (lf 126459138850916) (lf 106114751783081)))) (node (node (node (lf 1409392645) (lf 3959873587) (lf 68727060930637) (lf 1409392645)) (node (lf 29138736029715) (lf 68723570810925) (lf 8389615675) (lf 29138736029715)) (node (lf 53330676293649) (lf 15369609413) (lf 3342691) (lf 53330676293649)) (node (lf 1417379) (lf 745555) (lf 11274993704) (lf 1417379))) (node (node (lf 11208302727) (lf 6936804533563976614036) (lf 110620845065368920025317422) (lf 11208302727)) (node (lf 30238650343447) (lf 103915996946589) (lf 9335178535360133824700) (lf 30238650343447)) (node (lf 55528894275589) (lf 1613961) (lf 9664380944) (lf 55528894275589)) (node (lf 12684992677) (lf 6510305367) (lf 12885606464) (lf 12684992677))) (node (node (lf 92918464454789) (lf 9076653869361651925142) (lf 1085498367919390896) (lf 92918464454789)) (node (lf 87421711769747) (lf 106115691405471) (lf 3350935) (lf 87421711769747)) (node (lf 30239724216359) (lf 15906611405) (lf 16107044888) (lf 30239724216359)) (node (lf 16040583343) (lf 1876069) (lf 15301640278) (lf 16040583343))) (node (node (lf 2951623176328392572936) (lf 16845889723) (lf 2056403) (lf 2951623176328392572936)) (node (lf 855771900802187414) (lf 141300197695665) (lf 3277117) (lf 855771900802187414)) (node (lf 1384489) (lf 132505178595473) (lf 10603986974) (lf 1384489)) (node (lf 132504104607919) (lf 9076870067985174806694) (lf 138553901154406) (lf 132504104607919)))) (node (node (node (lf 11074084997) (lf 12148170899) (lf 110016382146554406048989228) (lf 11074084997)) (node (lf 29139004465157) (lf 106115557187765) (lf 16846119099) (lf 29139004465157)) (node (lf 88521290514576) (lf 15369609413) (lf 3244399) (lf 88521290514576)) (node (lf 1532067) (lf 68725718605853) (lf 100067638165556) (lf 1532067))) (node (node (lf 13355901063) (lf 9002857884217955877012) (lf 131407143362735) (lf 13355901063)) (node (lf 47832447000599) (lf 1564735) (lf 8188182590) (lf 47832447000599)) (node (lf 125905692598437) (lf 1695949) (lf 138548129792016) (lf 125905692598437)) (node (lf 15906218125) (lf 794703) (lf 12885778496) (lf 15906218125))) (node (node (lf 86321394720901) (lf 106115288719541) (lf 679987) (lf 86321394720901)) (node (lf 103914654638235) (lf 105015911309471) (lf 3178789) (lf 103914654638235)) (node (lf 56628540137479) (lf 647239) (lf 92369446043676) (lf 56628540137479)) (node (lf 35737416622121) (lf 1099008066820260004) (lf 16107044950) (lf 35737416622121))) (node (node (lf 7674638256168252850316) (lf 1548349) (lf 1728691) (lf 7674638256168252850316)) (node (lf 18144022437905) (lf 9445602264933595545760) (lf 3195211) (lf 18144022437905)) (node (lf 3288670217) (lf 1728595) (lf 12886237248) (lf 3288670217)) (node (lf 132503030833321) (lf 925797) (lf 132503030833321) (lf 132503030833321))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94e129847304b5 0x8de11b846b0481 0x51e0548147056e 0x12d2120c21b04ad) (w 0xf9212dc4b908ca 0x9121f0c3e108ce 0x4e40c982cf02ae 0x132c26784df09da)) (q (w 0xf9600084c9099a 0x12d6239847d07dd 0x1f225cc0bf0199 0x1b61a5806700da) (w 0x91a03ec45d048d 0x30e06185fd8422 0x6822ffc09b0451 0x13fa16bc2d705ba))) (q (q (w 0x84411544ff8a52 0x180e24984be8c03 0x682302c3f90bc5 0xb1c176460783f6) (w 0x182e10483048c13 0x12c2306c42104b5 0x140a307c46b08f2 0x64c19e84f10a26)) (q (w 0x29c10f823a8c23 0x185610482fc8c27 0x12ca30bc3bd0a99 0x13ca30cc487055e) (w 0x94a279c19309ae 0x168a30dc2db02d2 0x121c25945a3877a 0x12740d0461d8576)))) (q (q (q (w 0x155c1ff85508c3f 0x188e0b182528c43 0x18960fd813b031d 0xc6411f847f071d) (w 0x64a313c48d0286 0xd9422144f189e2 0x18ae1fd85568c53 0x12a2316c2090319)) (q (w 0x8a2317c3a50532 0x124c25446318422 0x18d624984a68c67 0x150a31bc31907c5) (w 0x13fc28e41038206 0x133227fc437067a 0x147600084ed0a4a 0xf741f181bb0861))) (q (q (w 0xa9c15c81a08c73 0x18f610882268c77 0x912215c42b07b9 0xaf40d0463f8422) (w 0x135c26a42a98552 0x135e10f809089ab 0x682320c2210901 0x124c25246438442)) (q (w 0x191e163863e8c8b 0xc1418182b105ad 0x2c406846498236 0x133c26680008c97) (w 0x133e1e08574899b 0x190c12b464d877a 0x8e2321c12902de 0xafc25f464f8436))))) (q (q (q (q (w 0x147628e81928ca3 0xcf2276c4ed0325 0xa7c0d045018a02 0xadc15281a08ca7) (w 0xe6606d83988cab 0xf7a32bc1b70475 0x4242b14659885a 0x13240004563822a)) (q (w 0xef42f044c98996 0x196e1de85a88997 0x177232ec3bd0bbd 0x844124465f877a) (w 0xe4422f82488cc3 0x199619083e28cc7 0x3ea333c45f0721 0x27406940df81be))) (q (q (w 0x19a606b80e681f7 0x165a335c45d0951 0x35c048466d877a 0xe1c111866f814a) (w 0x12ae24984aa8ce3 0x1202339c0db01cd 0x129a13cc27b04f2 0xe4213dc419052e)) (q (w 0xaac32946758162 0x19de02785388ca7 0x19e61f1835507bd 0x19ee14a810705dd) (w 0x32e00680090195 0xb8a33ec06f0101 0x682171c1950332 0x8e2150c2a10562)))) (q (q (q (w 0xac60cc821d02a2 0xfba33fc3650881 0x1054253468187aa 0x15e61e38578882b) (w 0x76a341c0b104b1 0x11e411d468580de 0x1a260b782548d0f 0x9f2345c2d50341)) (q (w 0x7c11b427d81b2 0x364073401d803a 0x1a3e21084b08d1b 0x8f201cc03907e5) (w 0x2348c46708fa 0x5cc12c44d589aa 0x1a5603780f88d27 0x1a5e245814d0479))) (q (q (w 0x86c12081d304b1 0x1a66247868883a7 0x8f234dc48f0481 0x8407546578cae) (w 0x108c18b83dc8d3b 0xacc15181a08d3f 0x128620884a08d43 0x5d2221c40f0885)) (q (w 0x103c22041758252 0x10be206842e8883 0x542206c40d0861 0x49c0a74151824e) (w 0x54e0938152829f 0x19fa218c40f0c51 0x101420f440f881e 0x48e0918160883f)))))) (q (q (q (q (q (w 0xc920b0c3090705 0x101c21b4325860e 0xf4e20483d28707 0x186a09cc1210271) (w 0x99431244378192 0x189624486368c37 0x1992314c4830cb1 0x123c32146378912)) (q (w 0x67e0cf82b08c87 0xf92036c00b00d9 0x134c00041218242 0x626880008563) (w 0x64a1f2c4e90325 0x13bc0c944d189d6 0x134e27e833c8327 0xcf2274c5030679))) (q (q (w 0x142c0b0433d8a0a 0x13be286816089d7 0xf4a0b0c50902c1 0x14541e944fd8a2e) (w 0xf9629383e487a7 0x582269c52709a5 0x149c1e941618a4e 0x134629484d087a7)) (q (w 0x1392270c52509c1 0x149427544e58a4a 0x6290800089d7 0x141a0c9c5210325) (w 0x144c28845038a26 0xac628982b08a0b 0x42274c51309d1 0xc440084345868a)))) (q (q (q (w 0xc3618680108623 0x42187c30f0021 0xd0400843138626 0xd261a480108683) (w 0x42283c5cd0021 0x174c00845098b6a 0x14362e880108a17 0x42288c5c70021)) (q (w 0x172c00845138a96 0x145e29a80108a2b 0xd2a008c5650021 0x16041a5400f801e) (w 0x1e003834a8a43 0x1482005c00b0695 0x4b4189434b8b1e 0x10de13184368627))) (q (q (w 0xf4a27ec12509f9 0x162c2834125824a 0x141e2bf850887a7 0x1432284c5930a15) (w 0x1614288450b8b22 0x14462a285128a1b 0x145a289c5890a29 0x157400845158a62)) (q (w 0x145e32182528023 0x1472036c00300d9 0x54228ec2150426 0x148611e8657003e) (w 0x5ac292c48f07e5 0x10bc0de84b28a4f 0x30e16880c28a53 0x12ba298c1410479))))) (q (q (q (q (w 0x5ac1f745298a52 0x7d4100868a8a6b 0xc0a2a5c30505fe 0x9411c430385b2) (w 0x67e0cf821d0acb 0x96c25981b50c3d 0x940dd8150836b 0x12cc23c82390476)) (q (w 0x67c11d457f84b6 0x7d40d0419f843a 0x2cc26645818402 0xda41b5833c8b0b) (w 0x2cc10c824686d3 0x164e12f864e8b1f 0xd5e2588357085d 0x13da2dac45f048d))) (q (q (w 0x136a0c9c29d0326 0x25415840018002 0x2c0078506853b 0x117412244db800e) (w 0x5660ac824889ef 0x1ea283c25f05f5 0x95a2e3c06b00c2 0xb6c28345cb84be)) (q (w 0x17361b583cc8a0f 0x91a2c2c0bb0b09 0x129c2fc40b7816e 0x10522e8c4050816) (w 0x102c25244158926 0x187e10b84608ba7 0x12fa24bc4970951 0x13dc321c1c5038e)))) (q (q (q (w 0x8ea27bc1c50386 0x1a1232bc21b04be 0x70c125465985c2 0x10142e941c3838a) (w 0x19960d384ac8ba7 0x28224bc285092d 0xabc32b40018002 0xabc32740a1890e)) (q (w 0x12ca33fc25f090e 0x1a16243823f08f2 0x172a345c2c305d5 0x9c18645cb8436) (w 0x1a960b7825c8d47 0x1c007800b07a5 0x19960d486648d4f 0x922354c2c905d9))) (q (q (w 0x2bc284417b82f6 0x1a8e09386a28d57 0x12fa26dc5c109b5 0x10cc32845c18932) (w 0x148e29183828ca3 0x13c2345c2850d15 0xfba356c1df03c6 0x1432357c43b02de)) (q (w 0x177400780070016 0x97c16d82fc8bbb 0x1ace20085d68d63 0x123415680ad0cad) (w 0xfb40ea81a08d6b 0x10a423a849d07e6 0x12c235bc25b0966 0x1274258444b8896))))))) (q (q (q (q (q (q (w 0x1aee21d83f48d73 0x13a2351c00b0d45 0x140235ec3bf0772 0xfd235fc3bf0772) (w 0xf32360c439064e 0x7dc0d046c386da 0x49c11c46c58406 0x2bc00846c78256)) (q (w 0xab436346c9815a 0x29c364455d8aba 0x15962b2823a8d93 0x8ea344c2e10d11) (w 0x622365c0ad0caa 0x57c12446cd808a 0x13c427682b10b0a 0x7960f282ee82bf))) (q (q (w 0x129a367c16304a9 0x6c03346d1851e 0x12ba00dc07f0102 0x123c34940678842) (w 0x1a4e20983e080ff 0x94a01cc0370071 0xfac0ba46d38082 0xf8a1f5c04103aa)) (q (w 0xef42cc46d58d22 0x1b661c2838e8daf 0xbea36dc03d02e9 0x5d236ec11d0b02) (w 0x199417746df839a 0x2fc1c846658526 0xc2618483070dc3 0x91a305c2650c15)))) (q (q (q (w 0x4241e646e3858e 0x1b9e04d80cc8dcb 0x45406646e98212 0x1bb61de85c88dd7) (w 0xfb207cc1d901f1 0x9bc30f46ef864e 0x187e0dd814e84df 0xe3a378c2b50965)) (q (w 0xecc25b43db87b6 0xf5431246f3890a 0x1bde18c83e08deb 0x2de1688211016d) (w 0x92a37cc42107bd 0x120c03346fb82aa 0x1bf608082ea80cf 0x34a37fc20908b5))) (q (q (w 0x108435c4701809e 0x1a3e241868e8d73 0x1b8a381c2c705d1 0x1c1605f86e38422) (w 0x18e1bd80630105 0x20e21e837308b1 0x116c1bdc36308a9 0x1c261ea83dc8e0f)) (q (w 0xf72376c6ed0b89 0x11a423d83e30c3e 0x1c2e0b5818a8c3f 0x8a2386c16b04b1) (w 0x122c11e470f841e 0x6e40a747118436 0x1c4e130823a8373 0x1c4613081430e21))))) (q (q (q (q (w 0x8e238ac1d10881 0x181a38bc143043a 0x7cc0c6460783de 0x123c12a471982ce) (w 0x190624786408e37 0x1c7616682cf0c21 0x149a38fc027029d 0x454081472187aa)) (q (w 0x2c00785108207 0x8a22aac555000e 0x124c317451d8a3a 0x3140ac81388c5f) (w 0x13c427682b109c2 0x924019839082b3 0xb643674033818a 0x12340578530818b))) (q (q (w 0x24623480908d9f 0x1a02234c1070199 0xef42c3468182de 0x52431445838b06) (w 0x1c8e09d81868b0f 0x1c5a35dc1670d75 0xa7e132848b053e 0xe3a38bc10501a5)) (q (w 0x63a392c4890632 0xc8c33a4727827a 0x1ca611082548ceb 0x6fe1ac81bf085d) (w 0x19f21acc477071d 0x123c340472b83e2 0x116c1b184428d03 0xc2c27e436388aa)))) (q (q (q (w 0x496185812489fb 0x1a22184c3090a91 0x120c35c430b891e 0x1a2624686ca8a93) (w 0xfd22bfc4870afd 0x17ba1f8c3f108de 0x18021fac3fd0802 0x4ec33f45ef826a)) (q (w 0x160c04c829c8d73 0x1a1423b83da853b 0xaec1d984b304b6 0x3c35143db815a) (w 0xcd422c843d0d47 0xd540a8842f0302 0xe3c11d81a1004e 0x127424d81270376))) (q (q (w 0x96c208847708f2 0x2b415d861d0d0a 0x3aa013c4850766 0x4dc1154181837e) (w 0x10a4102845a826f 0xaee1de85b8837f 0x96a208c5030a35 0x2d41c8442f86aa)) (q (w 0x9b412245038702 0x2fc067424584d6 0x146e2f886a684db 0x9222f8c32f071d) (w 0x14fa060c0c10432 0x145230ec52d074a 0x14f40058007001e 0xb6c13182528a7b)))))) (q (q (q (q (q (w 0x1a9e10d87128d0b 0x12fa0f2c11103c9 0x13ec192407d80fa 0xf0c1e28610864b) (w 0x11ec1c744fb8b06 0x160c26446cb88ce 0x13562c184d48993 0xac2266c5830999)) (q (w 0x160c27842b18b06 0x13ce2c184f289e3 0xf92276c58309d9 0x160c26843e58b06) (w 0x18462c1861089a3 0x64a356c5830d59 0x160c00041938b06 0x16162c185848003))) (q (q (w 0x1c720afc58302bd 0x160c28e47138b06 0x5662c181588a3b 0x48a165c2cb0df9) (w 0x1762273c2b109ce 0x13c22c1c5d70dea 0xf5429a46fd8562 0x1c7622184568a6b)) (q (w 0x1cb60dd81b108ad 0x3c003800b0a25 0xb3c31f472f8bd2 0x10ba399c15d0e63) (w 0x4d4115435386a6 0x63400f8186885f 0x134c28783a88e6b 0x52e0a583e089a7)))) (q (q (q (w 0x1402287c2610c9d 0xe0a280c3bb076e 0x123c3864383838e 0x1cde13086ce8e1b) (w 0x1ce624680af071d 0x1cee10880bf048d 0x193239ec48f0a69 0xc8c1f8473f85b6)) (q (w 0x106620c86108e83 0x1d0e12a86db04ad 0x86c2e586db04a9 0xc9626a83248db7) (w 0x1d16124845f0dc1 0x1c7e1ef871f07b9 0x1b822f4c65f0bd1 0x9522dac0bf0b6a))) (q (q (w 0xa2c279465f8436 0x2c412e46e18502 0x4541764747857e 0x138627084ec8e93) (w 0x89a36dc25f0db5 0xf9428c474b8426 0x88c063866e8a33 0x2f426a466f870e)) (q (w 0xb43a2474d816a 0x138a3a2c0bf005e 0x13c23a7c12309a2 0x1b0a3a8c2c90586) (w 0x5e411346c38742 0x6220bcc2e90c7e 0x4bc300475382a6 0x12405e80ce8eab))))) (q (q (q (q (w 0x1d6620e84a68eaf 0x12fa3adc11b0aed 0xfa4125475d858e 0xc94163807d07d3) (w 0x1b442df475f86be 0x1d622dfc4050816 0x5cc1f947598526 0x102c20484608ec3)) (q (w 0x101432285f88813 0x10e03580428817 0x1d2a035c42107c1 0x13042dc45f98512) (w 0x8601081b88e97 0x6e6095812904a9 0x11823b1c47507b9 0x10b40a744bb8976))) (q (q (w 0x6862f481a08ecb 0xb5a036c5e900d9 0x17a428b42d78bd2 0x19262f486488a2f) (w 0x1952154c5e90551 0x17a431c46558bd2 0x194e2f486528c73 0x1a82150c5e90541)) (q (w 0x17a431d46a18bd2 0x1e2f480068c77 0x6d22a5c5e90a95 0x17a42c041b58bd2) (w 0x2e2f4800a8b03 0x1ada007c5e9001d 0x17a434446b78bd2 0x1b162f486c48d13)))) (q (q (q (w 0x181a36ec5e90db9 0x17a435146078bd2 0x1a8e16284f08bd3 0x7e432cc43b0cb1) (w 0x10a4263476782de 0x142600785088ed3 0xca191c3230721 0x122c36a40338422)) (q (w 0x1d6c2b446d58286 0x1dae0b186528eb7 0x1db609f842507c1 0x1dbe16b860705f5) (w 0xc1417f82d50c0d 0x1a8430383028ee3 0x89a151c7710546 0x2c284430388ba))) (q (q (w 0xa2c2784509800e 0xc0c25447718502 0x4a406582588607 0xaa40f8807a8197) (w 0x17c07280eb01e2 0x3c6037807a81cb 0x682023c04701a1 0x6823b9c1f303fe)) (q (w 0x3ac073806101b2 0x50c28747758552 0xb7c0d0450f8916 0x2c00842df85c2) (w 0x96a3bbc007001e 0xb540d04779836e 0x1df610d870c8ef7 0x78616281e105d9)))))))) (q (q (q (q (q (q (q (w 0x1a36154868d0341 0x7ec07380d90edd 0x1a1c30c476f85f6 0x63a343c487055e) (w 0x1dfe0a1829f0c0e 0x1dea3c0c1fb05ad 0x324289477b85b2 0xb843114783818e)) (q (w 0x18ec0e781848f0b 0x1c842078534830b 0x111c1744535891e 0x129c13d8751097e) (w 0xba2390c493051e 0x120c3b147878c86 0x61a3b1c0670842 0xc0239ac73502a6))) (q (q (w 0x103c1f747898d8a 0x1e3606286528f17 0x1e320c2c2350309 0x10ec1f7478d8436) (w 0x35c048823a8f1f 0x171a048c21f0146 0x10b40d040a380a2 0x1336266850081af)) (q (w 0xcce38c83330d75 0x8dc10e813b0341 0x7f405145018476 0x7f620b84188147) (w 0x13ea20cc3bd0a9d 0x72c25f441d883a 0x108c18b83e08b8f 0x1e1e16487868e33)))) (q (q (q (w 0x1e46231846f07c5 0x3ce3b780f301cd 0x1ca228cc519083d 0x972179c60705e6) (w 0x404066472985c2 0x49c09481868edf 0x138627081388f27 0x682160c2c10d45)) (q (w 0x97423e82210f1e 0x8b2351c48f05be 0xaa435b4795802a 0x2e43b746b78d76) (w 0x19243c082fe8d77 0xd5c0da476f8236 0x16040fa8201093a 0x44c38042018602))) (q (q (w 0x1e0613f822c86af 0x1e5e193843907e1 0xb5a395c05b0e55 0x1e6625882fd0852) (w 0x16923cdc3bd0bd5 0x10e422c479d877a 0xf743b283e28f3f 0x5341f147658906)) (q (w 0xf1c2a1414d863a 0xc5c38385e8863b 0xf7c1ee849b0d8a 0x166420085e28a87) (w 0x162c24186f88bd3 0x49c096857b0802 0x152423a85428df3 0x150e21084830d1e))))) (q (q (q (q (w 0x1c1e2f583ff0bc5 0x1b5a3d0c4010aa1 0x178a36bc79b0806 0xef42b4479b877a) (w 0xf4e1ff83d28f47 0x6823d2c78b07e5 0x88412684b501f2 0x93635c877a81f3)) (q (w 0x100c0bb86f90b21 0x1be616b87888d73 0x1cd20dcc2db0371 0x1b1239ac26302c6) (w 0x10e426d45498a92 0xd4c34784550936 0x1c7c1ee81b70362 0x120c21083d507be))) (q (q (w 0xff42dd85c30b7a 0xd4e0bb84010806 0x10aa26dc1630319 0xdcc3cf442b862e) (w 0x1a3e21481a08b77 0x11d424e86af04b6 0x7e433e471f8966 0x10e621c86ee83f3)) (q (w 0x11560ea81cd08a9 0x68233ec1070ad1 0x1bbe23a849d0d5e 0x145a352c2df0d49) (w 0xb7c07c478985be 0xac43b840f98f12 0x96c24e80d68f3f 0x1ca206bc2a90966)))) (q (q (q (w 0x1de4314472982de 0x3e43524629885a 0xf54241862901ae 0x123c39440d7891e) (w 0x18a610d873681f3 0xf6a352c2610ef9 0x122c0a643db8916 0x1abe24786ae829b)) (q (w 0x32a192c3070649 0x9943c640cb8256 0x1cde132877e8e53 0x1402151c2630545) (w 0xbdc17945018d8e 0x7f620281fc85e7 0x3ca0c2c2310309 0x1407240f38236))) (q (q (w 0x8c6183875e81cb 0x28a013c3db004d 0x46407240a38232 0x96c24e868e81cb) (w 0xf6e15483078966 0xcea347c3c70aed 0x11e412e475f8652 0x11d425b477988da)) (q (w 0x36e06d80f68efb 0x150207bc1330455 0xcea099c10f022a 0xdf4395477f806e) (w 0x18ec3b984da8e57 0xa9e24386a7054e 0x167226dc63b0a01 0xfd61fa859b07f2)))))) (q (q (q (q (q (w 0x16642cdc3fd0bc9 0x151c1fe85528b3b 0x157c200856a8d4f 0x157c1fe856c8ad7) (w 0x151e3d085468adb 0x1e362cc84030bd5 0x16c22bdc6b90af5 0x10042d646b98806)) (q (w 0xef42ce45ad8b2a 0x181630285e48f43 0x154a26dc48709b5 0x18122a8c55107f2) (w 0x1c18947a7877a 0x12ca3d4c00b001e 0xc92233c47508ce 0xffc2c54325878a))) (q (q (w 0x75c29a458b8b22 0x1eb61de85aa8f57 0x15a41d9876707b5 0xbaa3b3c5770a72) (w 0x11fc18547af8ea2 0x10e02980428617 0x14e0b9832b0192 0x18943b280250d39)) (q (w 0x11fe1ea83b30632 0x7d618081f50369 0x1a76177817d0459 0x1c7c21c84270695) (w 0x126c12d8467091e 0x1aa43b8471f8966 0x3323b2c2810d5a 0xe2432047b18172)))) (q (q (q (w 0x8042c083d5093a 0x6a100c4850602 0xdd410082b305ea 0x1bca00dc3b3075e) (w 0x95c15e84790ed2 0x806134848f0a2e 0x1e241548429096d 0x4ac094825885eb)) (q (w 0x46423f85ac86eb 0x1a7413f828d0ac2 0xe3a1c4c59f0b2a 0x3ac18d82a90616) (w 0x10a185c05f0156 0x972021c1730656 0x8a43bd816f041e 0x123c13f82b30d42))) (q (q (w 0xac43b2869c82e7 0x15a4146869c8567 0xbb223fc3b30b72 0x11e412b82bf02fe) (w 0x1a7413f848f0966 0x9a4242847f06a6 0x5fe2cc80d30162 0x1d2c2f385c90565)) (q (w 0xace20185c284af 0x2d40268257098d 0x16640bf80d3017a 0x2d61de85a5077a) (w 0x169c02783890a65 0x2e405a85950ae6 0x1e3205ac0d3019a 0x121424783750ece))))) (q (q (q (q (w 0x9a41a98111020e 0x1ec23a803882ff 0x3d417a82050a26 0x3ac07484c70156) (w 0x19c403082bd032a 0x15a43c483b30402 0x9a41ba85770a72 0x1860838485091e)) (q (w 0xaca074c0fd0222 0xef40bf80e90e96 0x3a605880b50172 0xc2a07ac6bb0b71) (w 0x14e42b487830766 0x80624285890aee 0x117c10a83250721 0x8040838352840b))) (q (q (w 0x9a41de80f502fe 0x33c02780b501fa 0xdd43c440f581d2 0x3f4030417f891e) (w 0x2ac0754061809e 0x804030425780be 0x3d42dc86bb020e 0x2d407e8269077a)) (q (w 0x166407480cf009e 0x1861de85ab077a 0xebc39780710035 0xc040fa820d0756) (w 0xb6c2c484850a96 0x19c412b85128037 0x3a6260878c816b 0x13c00dc5390036)))) (q (q (q (w 0x2c40b9859901a6 0x2e42bb85a50b12 0x16240b9801a81eb 0x1de200dc5770b4a) (w 0xc0425981b502de 0x4142b483b301d2 0x15dc16d80f50036 0x121405880b902e6)) (q (w 0xef42d2858900c2 0x4d437a85e28037 0x134102822b025e 0x3a63ab83e7019e) (w 0x3f408e867701a5 0x3a405c801b0aee 0xef403085990b4a 0x6e20c83bd0b56))) (q (q (w 0x682030c7150311 0x3e420740b9839e 0x119c23c83ef0a4e 0x3a60b5848f0966) (w 0x1dec25881bb030d 0x1c34129847905e2 0x3d6151816b04c6 0xecc1d583af0eed)) (q (w 0x6d638f8797023b 0x6d20e7c3b30f45 0xbaa0fac16b051a 0x81608384690e8e) (w 0x7d4114820f036a 0xaec0b5848f0f3a 0x34c0ee86cc836b 0x16243b341f585de))))))) (q (q (q (q (q (q (w 0x7d408a811104af 0x8b4107812f040a 0xace0b5848f0452 0xaca178c0ed0f3a) (w 0x4543d842b38d76 0xbc415985a50ae2 0x6d60da827f0576 0x2c406682e7097d)) (q (w 0x10cc20781d70ef2 0x119c24883ef0a4e 0x5ac24781cf0966 0x19d407442b3851a) (w 0x15dc1d984670a4e 0x8140fa81150ad2 0x8b4107845f025e 0x5ac24782b30452))) (q (q (w 0x15c3c142b38d76 0xaa40f880f90312 0x16242b485770a72 0x8140fa81150222) (w 0x8a4116820f025e 0x123c35d82b304fe 0xaec0da879d02d6 0x1de432883ee80af)) (q (w 0x10a425b84750922 0x14e207cc48f0d46 0x2ac088804501ca 0x2c43c180cd019e) (w 0x5ac0e7856901f2 0x1aec1de85770b12 0xa34387820481cb 0x123c0b580e5036b)))) (q (q (q (w 0xaa4105865881cb 0x16242bb85690a72 0x4bc0fa81150222 0x6d4072827f045a) (w 0x1e740b5848f0d76 0x6d60a2863681cb 0x39426341cf87aa 0x121415d801b00ae)) (q (w 0x4bc1b2806080af 0x11f425a822b0a4e 0xc3a030c16b041e 0x184293803900b2) (w 0x123c095847d0446 0xc4c18785268073 0xb7c09e870a80c3 0x3240638061049e))) (q (q (w 0x7d63d5873c81cb 0x816141829109e1 0x3d2065c1b90195 0x2c4386817308d6) (w 0xa8c07e8263019a 0xe434180ce81eb 0x1304179818d008a 0x98c0b5848f01ea)) (q (w 0x15c13180cb0f3a 0x6e3d6801b091e 0x106201cc2130451 0x1d042da401b8036) (w 0x1bec05f807d0866 0x3d61638057817e 0x102426841738b42 0x48c27384e30702))))) (q (q (q (q (w 0x543a281ab04d6 0x92413686310392 0x1bb410886010e76 0x18040bd81b9817e) (w 0x9b43ce80bf0422 0x19a200dc01b07ce 0x694177417b814a 0x10620e4c28b045a)) (q (w 0x17c4293401b8036 0x149a127c47508ee 0x1d34135c37f0646 0xc5419e838f0d96) (w 0x12141278529069a 0xcbc365424f8766 0x121435b83db0d5e 0x35a148c3b3091e))) (q (q (w 0x1e0c0ec80e901be 0x73c39e853503ea 0x15dc1d98291049e 0x17242f385890ad2) (w 0xf0c1e383c50b56 0x6c04e809b0126 0x3c18640d7890a 0xc8418f834b0016)) (q (w 0x444325817e81bf 0xf6c12b8195009e 0xecc1e385770f1a 0x16642c485690b72) (w 0x26c06b82690b56 0x35e1de84850036 0xaf435140e9898e 0x9aa07cc16b01f2)))) (q (q (q (w 0x1e0c18d838f0d96 0x12142c480f90162 0xaf405a40f98766 0x464100817f0086) (w 0x15dc2b483b30a72 0xb2405e879e8087 0x44417682ef01a2 0x1664021804f03d2)) (q (w 0xf1c2bb80f904d2 0x16ac2e485e70ad2 0x26c04980e90e96 0x35c00d8097013a) (w 0xf1c3ad4043877a 0x123c13180cb0546 0x6c04d878d0b56 0xecc38f40b58086))) (q (q (w 0x2d42428569056a 0x16ac00d809b0086 0x3cc34240b5877a 0x16240b5868f04c6) (w 0x15a415a83b30f1a 0x6c04d80930b56 0xef402180b50982 0x1b8c15d40438f3a)) (q (w 0x2d60218173017e 0xe3c0bd831b0a25 0x15dc15a83b3090a 0x3441de80fd0ad2) (w 0xa4019802d06fe 0x30c376817709ce 0xb3c10880bf0492 0x4c40ac40338e76)))))) (q (q (q (q (q (w 0x89c2b7855f026a 0x844376827f056a 0x24c01986d68197 0xf9c04b809d0136) (w 0x35e00d8043016a 0x32c17f83bd0eb5 0x30c15f82cf059a 0xf9c01982670e76)) (q (w 0x26c02182430126 0x130400d8097013a 0x6e3ce80b501ae 0xbbc17582c30d59) (w 0x6e00d854e8067 0x6a021c1190ee9 0x55c31f401b877a 0x13cc29140b5859e))) (q (q (w 0x127421486f88187 0x4da065c4b304b6 0x46c065409f813e 0x1162065c4850766) (w 0x99417e40d7866a 0x4ec11c40e98412 0x1e6416b847904ca 0xabc104826501d2)) (q (w 0x35e06b838e81e7 0x1cea028c05100d9 0xecc378406d85a2 0x126c06f40f9890a) (w 0xc1a033c0670ec6 0xc6c3a940df8d42 0xe3c06b833703aa 0x59c30240d7832a)))) (q (q (q (w 0x15dc16b807303b6 0x109c397843d078e 0x35c23b8385095e 0x162406f81950412) (w 0x1cac29c4073890a 0x15dc06680fd020a 0x162406f80bf00da 0x1b439a85aa80db)) (q (w 0x162406f81950412 0x1e3c302406d8b4a 0x119c236851302ca 0xad407c80ab014a) (w 0x1cc049806d0ad2 0x12142c480df0a9e 0xddc028851280db 0x109c05380af0e5e))) (q (q (w 0x96c343849b023e 0x99407986190c16 0x6540368027055e 0x8242c4848501be) (w 0x1462dd8604804f 0x1b61d583af0e5d 0x99411c406780ce 0x1ce093812b055e)) (q (w 0xfda06bc4e50a3d 0x3ce21f8171065a 0x32a07cc34b0621 0xe8c1e640cb856a) (w 0xb240ef82ec8257 0x4d608484b88263 0x55e2a0810d0a55 0xb020acc6c70af9))))) (q (q (q (q (w 0x59617782eb03ce 0x1bca095c36b0255 0x3ea0b9c3b30302 0x8bc392404d809a) (w 0x130437f41818902 0x76605f86e6839f 0x3a20efc3190675 0x3a6157824d0982)) (q (w 0x154a0f3c4550c59 0x24c3c041f58c56 0x11d424286cb096e 0x1bbc226844a8403) (w 0xfc40c682a7030a 0x32401f803505c6 0x1c6c352848f00c2 0x6160b582610436))) (q (q (w 0x614053833309b5 0x18a4130848f090a 0x170c1fd85bc830b 0x49c0968624845f) (w 0x13242e783e4849b 0x85405e813909be 0x72411681c50426 0xbbc1758229019a)) (q (w 0x34a05ec28d0136 0x26c05e824f8f2a 0xb7c32640bd851a 0x1bd40a1801a84af) (w 0x81614e820484b7 0x1a135c0af0a21 0x2f2148c37306f2 0xdec03340bd820e)))) (q (q (q (w 0x10843a58209039e 0xecc10040678b72 0x50c2d280bd0ad2 0xc641ee806b025e) (w 0xfec2f5842100ce 0xf5c0bb83bd090a 0x17943d087a70832 0x1440364067877a)) (q (w 0x16e43a58209004e 0x9e1de87070bd2 0xb940c280f50b55 0x1c1c2a7801b004e) (w 0x19c1de85890bd2 0x984247865e804f 0x96c36b405182d6 0x121418c83dd0842))) (q (q (w 0x9e013806707aa 0x19e0f683e509e9 0x1b42036c0af0d2d 0x11cc13e40f58826) (w 0xffc2ef418588da 0xa761ff85d684b7 0x177a153c2630c45 0x10412e42b38806)) (q (w 0x175c1fc85d88577 0x165c1fe85d885a3 0xb9e359859685c7 0x4e06880130199) (w 0x1bf20e1c1c305d9 0x4c0688217005a 0x163c0e182470496 0x117407a83e08387))))))))) (q (q (q (q (q (q (q (q (w 0xa3c1168229025e 0x994329850081eb 0x4a409683f285e3 0xbd6104879285e7) (w 0x134a183c4330c05 0xb1c03e430b86a2 0xc561cd84aa80fb 0x15f4157848702b1)) (q (w 0x4b4093867882b3 0x49c0cb83df081a 0xd1c2504127825a 0xc7e16685c0832f) (w 0x1912093c1270b15 0xf0c1d443218826 0xc96282809b0647 0x1634231878b05e5))) (q (q (w 0x4a422283fb024e 0x1434013819b025a 0x49e00680050012 0x1102094c39b0951) (w 0x4b61f983ed03aa 0x18e20cdc48907a5 0x66c1ff851b004e 0x17741868313088a)) (q (w 0x49c1a083450692 0xe94364838e8337 0x1b620eac48d0736 0xe841e642f3891a) (w 0xec41d68006861b 0x6bc0d482ee865b 0x22404680e28667 0x26c14c822c811b)))) (q (q (q (w 0x1c9413f8314866b 0xa5408582ee862b 0xcde20085f28217 0xed21a0c6bd09e1) (w 0x152219fc33f068e 0x38a1a3c1f70d42 0x108c38440e381b2 0xd2e08980d28693)) (q (w 0x34a086c10d0799 0x5e0258077002e 0xd1a03bc4250e11 0x1941ad43478982) (w 0x15419481de80cb 0xe1c052838e8653 0xe621a9c4890632 0x75c220435b875a))) (q (q (w 0x9cc0d980b886d7 0x27400a86008173 0x26c2b340fb81f6 0xcac3b042738a9a) (w 0x94426b4375891e 0x972128c21b0476 0x123c0b7868103ae 0x103421c800e83af)) (q (w 0xd561f183df06aa 0xd94207869f001d 0x120424f852507de 0x123c1ea821b070e) (w 0xd520cec19d0916 0x944044869b0466 0x9d424f8277033a 0xe1c2408279093a))))) (q (q (q (q (w 0x86c1ea848f0332 0xcbc09641998916 0x8fc0458481032e 0xf8c1ef81bd084a) (w 0x5bc0d081490b0e 0x122c10d83d5091e 0xdaa045c199001a 0x68411983df084a)) (q (w 0x2240eb825d04b2 0x664006848b0436 0x22c1f7852506ca 0x8fa096c48f07aa) (w 0x122c0a483df037a 0x10ac24d800e832f 0xd0c1978638833b 0x23c240819d0942))) (q (q (w 0x65c0d0878f03ae 0x14941f78365025a 0x123c00681990116 0x22e245821b07aa) (w 0x17b2096c3bd0a25 0x6662f08197877a 0x14320cdc19b0a15 0xdd40a6812d825a)) (q (w 0x1642045c08b07aa 0x5242c94127824e 0x676245877b0ca6 0x111c1b0839509fd) (w 0x174417484bf038e 0x124c36883510946 0x9aa0dec28f0c66 0x7a408541c7814e)))) (q (q (q (w 0x122418c80768217 0x7141a7861080ef 0x125c17782eb095a 0xb433141d78cca) (w 0x26c38b402f805e 0x31613180c483d3 0xa4c17481a9094d 0x1ce243807284a3)) (q (w 0x184a093c2f5024d 0xb641534259891a 0x9d6241842a84d7 0xd6a039c07301d1) (w 0xb640ce40e9870a 0x9de2608542833b 0x32a06fc4c101bd 0x101c06140cb8982))) (q (q (w 0x9e60ca87348187 0x75a0c0c48b0301 0xfe42f941d78ba6 0x181c39142a78bee) (w 0x5ac02882d50ef6 0x100c2fd42d5824e 0x17ec1fd85f685d3 0xcbe13f863485eb)) (q (w 0xd221a1c4130e11 0xa4c0f24317862e 0x18d40d6863c8693 0xe542544355852e) (w 0x1dec12a435b892a 0xa642ff436b84be 0xdfe01385d886f7 0x14c21c4c2a90de5)))))) (q (q (q (q (q (w 0x61a1cac21b04c2 0x9940a1829f0c0e 0xe66089853e853f 0x63a1d1c0590e4d) (w 0x1dfc0ba43a9828a 0xac017417587d6 0xed61d68724805f 0xedc19e83690619)) (q (w 0xe6c322430d8776 0xeee333824686d3 0x1b92199c3330c69 0x75c1e643d3874a) (w 0xdf402d81de83af 0xea602c83a883bf 0x1b121edc5a30b49 0xabc2438347033e))) (q (q (w 0x18342bf419f8412 0xfae15783da868f 0x175a1f7c0a70d55 0xeb433943f38f36) (w 0x101e32e85ea87ef 0xc16157819f0609 0x79a207c11b0c99 0x82422d83630672)) (q (w 0x56e0ad873083cf 0xa7a1b1c3bf0c21 0x19aa14fc50f0ed6 0x10661bd8299074a) (w 0x94a0cdc2230335 0x49a215c037006a 0x98c316412784c6 0x1cc15783468883)))) (q (q (q (w 0x18521a3c4c104be 0x6b4116444784c6 0xb420d6c2970c6a 0x49c16a829f077a) (w 0x104420f42d184be 0xd5c1a7c34f06e2 0x195c0498645079a 0xf5c245827f0536)) (q (w 0xb4433686b30952 0xf6c08483bd077e 0x614296429b8926 0x83436286db0a5e) (w 0xf3407e82fb03ee 0x19141ab81af069e 0x195c3638093033a 0xf5c045848b04fe))) (q (q (w 0x101c33686b30952 0xef41e0849304be 0xab42b3420d877e 0x46c2b342d18a0e) (w 0x834104864d05a2 0x141a106c407077a 0x1b6a168c2ad0236 0xb440fb86c5030a)) (q (w 0x15742b682db055a 0x8320c2c08b0916 0x15aa106c3db0536 0xf6c35a820d074a) (w 0xbc4063826a8537 0x123436786c90022 0x824093843705a2 0xa6a008c21b04be))))) (q (q (q (q (w 0xe94008825f030a 0x4620383db041a 0x4435a83c10ab5 0x6641ed820d074a) (w 0x151c16a85508023 0xa7c353418584be 0x6141ed85450116 0xff429d418587b6)) (q (w 0x460088184841b 0x17a40c2c2d50c09 0x1c92135c25f0916 0x9fc39481510252) (w 0x23c0448259047a 0xdac01e825f0a26 0x17a2047c21b0b12 0x9ac04786cf00da))) (q (q (w 0x23e10d849304be 0x15411b80890a25 0x80c30d813b0746 0x9ac11d41298556) (w 0x22610d825f0112 0xf412a819d0bd1 0x162410d825f0a26 0x159424585e8807b)) (q (w 0xaac0948089007a 0xf610d825f011e 0x1812044c39b0e49 0x1624047c59d053e) (w 0xf6c01e848f07b6 0x1624247808e807b 0x67412f8184811f 0x6742f485890b96)))) (q (q (q (w 0xf42c4808f0b96 0xf6c20380110bda 0x47c1be81be8023 0x9dc35880e102a2) (w 0xc140cf83470aca 0x1cc157867f0142 0x440ac84c1090e 0x101c1ed825f0436)) (q (w 0xf632685d48023 0x15ea039c2db004e 0x9c2ea408f824e 0x1cc22383f48143) (w 0x38620382770982 0x9dc260844705cd 0x4407082250036 0x1d2070c40700e6))) (q (q (w 0x974077803b06fa 0x16ec23e81db08b2 0x123c357843b02de 0x89400d82e68077) (w 0x7a203ac01107ea 0x165c29b8567009e 0x116c1be80270a9a 0x130400880750842)) (q (w 0x38435081f7056a 0x10840f34075880e 0x98c15182790076 0x38435081f700ea) (w 0x101c2608011044a 0xb4a01dc08f00e6 0xca039c4d109f2 0x61a019c1310ee2))))))) (q (q (q (q (q (q (w 0x13ca03ac1b3036e 0x29c11f408f8526 0x8440bc40e1843e 0x47e1ea827481df) (w 0x3e2093c3b30acd 0xa542b340f9800e 0x2c07c41298b6e 0x1c4c2c285fc81f3)) (q (w 0x56604b80cc82a3 0xf6a0b7c2ad07b5 0x15941ed417983aa 0x6762328358830b) (w 0x1d420cfc66d0b31 0x2b41ed41b38666 0x6fe10f83da815b 0x726083809b0391))) (q (q (w 0x7560c482330319 0xf6a0edc2b707b5 0x8e41ed413b8276 0x7de11e83da83cf) (w 0xf6a0a3c14707b5 0x8fc1ed42038482 0x8de11b83da843f 0xf6a054c0a907b5)) (q (w 0x2bc1ed40a7814e 0x8ce11983da815f 0xf6a11cc48707b5 0x122c1ed423b891a) (w 0x8fe13283da847b 0xf6a0a0c14107b5 0x86c1ed424184c2 0x87610e83da8437)))) (q (q (q (w 0xf6a12fc2a507b5 0x5241ed41438286 0x98611282688293 0x53a132c22504cd) (w 0x8940a9414f844a 0x8d611a83da82a7 0xf6a133c2b907b5 0x193c1ed42698c4e)) (q (w 0x9d632a83da84d7 0xf6a00ec01d07b5 0x74c1ed42778c76 0x9e634b83da83a7) (w 0xf6a149c69107b5 0x1a241ed429b8a42 0xa8e112861e853f 0xf6a152c71107b5))) (q (q (w 0x1ce41ed42ab8c52 0xabe39b83da855b 0xf6a15bc6a507b5 0x2441ed42b98daa) (w 0xb4628783da8123 0xf6a0a6c14d07b5 0x6041ed405180a2 0x6e112801a8303)) (q (w 0x8212cc25907b5 0xbcc1ed4021844a 0x71e0e383da844b 0xf6a036c06d07b5) (w 0xe541ed408b8116 0x38607083da85a7 0xf6a16ac3ef07b5 0x1ccc0af41d583aa))))) (q (q (q (q (w 0x1614067415f8bb2 0x324063850c85cf 0x3de04e80f685e3 0x87a179c27f043d) (w 0xf8a10ec21d04be 0xa14047425f8526 0x57400a84e0811f 0x5610882490456)) (q (w 0xac410281e50581 0x16d428182c50002 0x92625e805682bb 0x39403080750039) (w 0x14406380c905be 0x760b58241056e 0x9fc17d82db0079 0xdb400b4051881e))) (q (q (w 0x1afc26a81ed00d2 0x13ac27784f509b2 0x6ec0a7401782c2 0xa3409385e080c3) (w 0x50c1f04069851e 0x1a603485b680eb 0x1532063c36f0219 0x3962b385e10832)) (q (w 0xa8c18883730651 0xc64126838701f2 0x49e1fe8596821b 0x6ee30b81130419) (w 0xe14106c0ad0769 0x67a0abc55502ae 0x8920ddc3cd0376 0x44c296853d015a)))) (q (q (q (w 0x55e18c81570212 0xd9c1be83cb0375 0xd5c1de8536850b 0xe1439280930cda) (w 0xdf40dd86170736 0x1841ee429386ce 0xa4c14887a90c4a 0xdcc1bc83190912)) (q (w 0x1424188817880c3 0xde4148800b001e 0x1c042af417986e6 0xe940cc42938a82) (w 0x24c056861d0526 0xa140308179044a 0xc6412681bb0736 0xdfa030c37d06ce))) (q (q (w 0x184093c027024e 0xef4056856680c3 0xe943928025029e 0x53a0bcc3cd0736) (w 0xe6c3928157004a 0xfb423881790c8a 0x104c21084490332 0xf5437a870900ee)) (q (w 0xd9c18c848900c2 0xcc41b9837906fa 0x159c3b785b680c3 0x1b4422783bd0c9a) (w 0x18d413f862f0926 0x98c2db41bb8826 0x18040dd83bd0b52 0x1b441cd87250126)))))) (q (q (q (q (q (w 0x50c097824d0c8a 0x6ee209849300c2 0xef42b380e90ae9 0x1ea431784750782) (w 0xde424481bb07ba 0x1840a1831906e6 0xc0c04980888377 0xc6414780f50113)) (q (w 0x226044822c844b 0x185c2b384b90ac1 0x24c05683cd074a 0x9041b4872502ae) (w 0xa161de80e482af 0x63c0ab864d01d2 0x11d43d4841308a2 0x128c0dd862507c2))) (q (q (w 0xdcc1bc837d06ce 0x3a618c80610672 0x14da0abc3990ab1 0x55c013854d0226) (w 0xf74097820082af 0x1224210806b00ea 0xf341cd84cb0632 0x3a40ab806106ce)) (q (w 0xe1407c406186fa 0x5a42d540e9870e 0xea409785130c02 0x16e4104862d031e) (w 0xeb42b4415781ea 0x153c049809b0e4a 0x6ac14480148377 0x6e4318860104da)))) (q (q (q (w 0x16e413185ab017e 0xf5c0dd80f502ae 0x153c2f383390632 0x2842f681770e5e) (w 0xdcc07480610baa 0x8c40ae401586f2 0x12e40688013005e 0x5542d580c1017e)) (q (w 0x4440c781890482 0xabc03a85b908a2 0xc6412680150286 0x153c2f385c90672) (w 0x1842ea837d0a72 0x561bc837301d2 0x2fc017c0110b55 0x41408580d10b72))) (q (q (w 0x8342b440c1809e 0x175422280c10217 0x17b41be85390e5e 0x1842a785990142) (w 0x3061bc837301d2 0x2c42bb82db01b5 0x3f407f85b90b56 0x3d413680cf0ad2)) (q (w 0x3040dd81e901a6 0x153c18c8599009e 0x17541be85390e5e 0x3a403080a10bda) (w 0x1c92060c37906e6 0x63a067c3ad014a 0x76409785ab04c6 0x3d42dc8209066a))))) (q (q (q (q (w 0x17542a783190376 0x384209831481b7 0x36c0a18075014e 0x2842f683190912) (w 0x33c2b481050672 0x153c39780c1002a 0xdcc07480610a72 0x16aa00ac37d06f2)) (q (w 0x10413181890eaa 0x144c02a833b02ae 0xeb406787250156 0x3d42dc8209002a) (w 0xc6405085ed0376 0x4bc34984a680c3 0xa641bd833508ba 0x153c18c80610ad2))) (q (q (w 0x19ea030c0a10bda 0x1042dc81d503ba 0x144c02a833b055e 0x93439282ad014e) (w 0x12aa020c54f0632 0x1041cd838d05e6 0x2842f680150912 0x11f418c80750826)) (q (w 0x42c03081430c4a 0x1314041404180c2 0x87411f87730342 0x122412680ad0572) (w 0x50c18c876d0142 0x20e02a875e80c3 0x1c9415680a7068a 0x1c643978061067e)))) (q (q (q (w 0x5418c824d0286 0x17b2030c0410142 0x17b42b482990c6a 0x2941a240c18142) (w 0x20c12680c10156 0x1c92060c319002a 0x104c06080cf86d2 0xc6438c83e10e5e)) (q (w 0x18402080a10bda 0xafc13e85768183 0x10f430183c70342 0x115c23a847d0866) (w 0xe6c322841307ba 0x15a410480a50e4a 0x89419a827f0b72 0x17b42ea84890112))) (q (q (w 0x153c030876d0142 0x540418345025e 0x3040a2824d0632 0xb341aa84fa8107) (w 0x70406286030b56 0x82422b871d0866 0x11bc23e82250b72 0xd3434f83170846)) (q (w 0x30409780830e5e 0x54244804100c2 0x17b42ea85e70b92 0x4340a140418142) (w 0xe14312869f036a 0x106244804108f6 0x1a7c07c84390b39 0x11c423d8387070a)))))))) (q (q (q (q (q (q (q (w 0x33a030c0410912 0x104c212814f004a 0x2842f680610082 0x20e17b825480c3) (w 0x122403087090b39 0x166a030c0410632 0x1042cc80610dea 0xdc01a825c80c3)) (q (w 0xfc15d40378676 0x10940a483e0807f 0x16e425c802e8113 0x2b42b4829501ba) (w 0x129c1cd87250126 0x11c41ee84130c8a 0x111418c848908de 0x17b424980610baa))) (q (q (w 0x1e3a017c54f0142 0x29c0d0851302e2 0xe6c0c08725093e 0x104c39780e90c8a) (w 0xc5c3848439029a 0xbc2ce83d50dea 0x17b402080610112 0xc64244824d0142)) (q (w 0x3a2020c3bd005f 0xf540bc84710872 0xbc1eb85d90b06 0x10842f084250846) (w 0x19141e483cb07fa 0xbc02085e10b2e 0x9a2020c4210826 0x3ec0a84061815a)))) (q (q (q (w 0x1bb41df86bf0796 0x18d413f806106aa 0xe941d0839d0ace 0x15342f086450736) (w 0x1084209802f0bb6 0x10601783bd0082 0x1862f081cf00d1 0xef40af4069877a)) (q (w 0x185c10886ed013a 0x17e42e98461010a 0xe6c034849306aa 0x18040498725044e) (w 0xbc00a80750422 0xf741e7847b0e12 0x1041f0812f0912 0xef417140698632))) (q (q (w 0x1043848069010b 0x10601783190912 0x142034c3850219 0xef42d480e504c6) (w 0x132c10484930952 0x1461cd8041005e 0x540288421039d 0x184139822c80a3)) (q (w 0x1ac01383b3025e 0x5418c84a30842 0x7cc218833a80c3 0x131422d84530306) (w 0x54244870907c2 0x14602880610632 0xe6c050c6450995 0x104c01780610183))))) (q (q (q (q (w 0x104c060405180a2 0xbc18c806b07c2 0x13143bd808280c3 0x114c237847d0dbe) (w 0x282041c3dd08ae 0xc9c1b280830826 0xcec0018489049a 0x5418c814f003e)) (q (w 0xbc030839b00a2 0xc19682848007 0x144030814f005e 0xd404683128007) (w 0x1cfc3a1825d05f2 0x110c262833b067e 0x116c237847d0862 0x1cb40db817507ba))) (q (q (w 0x1dc212814b0362 0xc642448003032a 0x184010802f002a 0x1c24171400380a2) (w 0x12240018421004e 0xbc32d80510632 0xd0c2d740038082 0x7e2ca83fd0c8a)) (q (w 0x16cc00f832100e9 0xc6424485a9004e 0x7e001839b0082 0xcfc15f827d0c99) (w 0x10cc22184bf0342 0x116c229847503a2 0x12a4209827f07ba 0x6641cd84930c8a)))) (q (q (q (w 0x86c09384c50112 0x7c0458011054a 0x542228489049a 0xc64001838d005e) (w 0xbc020865a8007 0x8601f8036803f 0xd6288834b0a29 0x108401bc0a50509)) (q (w 0x122418c83dd005e 0x77c0228034807f 0x93401f830f0676 0x53c0178093002a) (w 0x122418c83dd084a 0x16da01ac625004a 0xef42f082250882 0x53c01a816900aa))) (q (q (w 0x4bc0128421084a 0xc64244862507ba 0xd61c5801f005e 0x14342db873f0041) (w 0x3942f080a5044a 0x11bc1c5801f002a 0xbc100802508fa 0xf640018319025e)) (q (w 0x9601783bd006a 0xc4a01fc0ab0509 0xfc12b8021006e 0x9403583e1084a) (w 0x93401a846f08fa 0x7c01780150632 0x51421c8084804b 0x1a7c23880e900d2)))))) (q (q (q (q (q (w 0x9436587250c4a 0xc01783190912 0xd612b8020804b 0x53423883870622) (w 0x5412686cb0e4a 0xc640448003005e 0xde00f80250436 0x11411986d30675)) (q (w 0x32401080d30f22 0x22400a824d05be 0x158c049821b0632 0x7c2228011005e) (w 0x15e40128037015a 0x942ac85e105aa 0x8d43be403f806e 0x1224210806b07ba))) (q (q (w 0xdc01280030632 0x18d41de81288007 0x11623783dd0826 0x71c05885630199) (w 0x95c02280210406 0x54244824d0466 0x24c10d83190112 0x440178037015a)) (q (w 0xfc00f8445004a 0xd418940038006 0x2bc00187910c4a 0x22410d8037014e) (w 0x54017801f004a 0xbaa001c319049a 0x52410f40158366 0x6a43458362803f)))) (q (q (q (w 0x1e1c17783a1073a 0xa3c31986d1022a 0xa0401c40218926 0xbe0d2863c804b) (w 0xc631f80310bf9 0xd616785c70c7d 0xde02682b10065 0x11140fa808b0c41)) (q (w 0x151c00e831c807f 0x154200ec5450116 0xfc00e85570006 0xfe168819e803b) (w 0x5404786430d51 0x1b0c1dc84e9067a 0x67a00ac493022e 0x5bc11b4045831e))) (q (q (w 0x1860a1819e80a3 0x67a020c0410b55 0x18b40cf40698316 0xb0c0f184f280d7) (w 0x4c437082eb05de 0x1de1b080c280eb 0x1472041c45d0eba 0xac17581c9038a)) (q (w 0xa3406980cd05de 0x4042a740858136 0x153a044c1030aee 0x1532046c1330cfa) (w 0x45429c401d803a 0x45c2a740a18a56 0x1fc2ce40a58222 0x51c04885130146))))) (q (q (q (q (w 0x80c0e982df04ea 0x1ea03fc5890436 0xaac03781cd0536 0xb7c12a823b053e) (w 0x2a413c814700be 0x162410d807f0f06 0x9e416983f480df 0x118c10d87830152)) (q (w 0x9d4168407b891e 0x1ec302859d0f0a 0x4542c4806f091e 0x22405280a1003a) (w 0x1672037c08d01fa 0x7408a85e90116 0xe3a00ec06f0482 0x1214049809b023a))) (q (q (w 0x1ee202851880df 0x1e1a03fc23d04bd 0x7ec0cf40898926 0x2460ff819e811b) (w 0x67a050c13d033d 0x7bc0cf40a38276 0x2a6103819e814b 0x67a060c209033d)) (q (w 0x8fc0cf40c384c6 0x326105819e818b 0x67a067c1f1033d 0x1540cf405b80b6) (w 0x36e0a0819e80ab 0x67a06ec241033d 0x59c0cf40e182c6 0x3d60b6819e81cb)))) (q (q (q (w 0x67a07cc16b033d 0x5140cf40ff827e 0x16602c819e8203 0x67a081c169033d) (w 0x6340cf4105830e 0x4360c4819e8217 0x99208bc17704c1 0x2cc0ac411d82ee)) (q (w 0xbac0d381c2824f 0x30c129412985da 0xd243d7413181f2 0x190c03341118222) (w 0x85c0e5808280cf 0x75a041c2470496 0x4ce1e6835d06b6 0xb1c3ae87590105))) (q (q (w 0x2843bd40838926 0x4ee06180690e36 0x26c146824f0109 0x31417e4085820e) (w 0x4f60618254820f 0xdfa028c0ad00a1 0x854115413f8036 0x3d41f84141812e)) (q (w 0x40431b41438656 0x88409d414587aa 0x23405281530342 0x4ee07c810b00d2) (w 0xe4201cc2890071 0x10d4301414786be 0xc2f541498592 0x179430283fb0297))))))) (q (q (q (q (q (q (w 0x286050810c829b 0x3c00580070259 0x10b407f83de800f 0x28c135400b8906) (w 0x3e11c80dd04ce 0x177a038c071000d 0x16c02240ff87f6 0x424095414f8152)) (q (w 0x5460a785328257 0x7e11e81db003d 0x178a0abc3a10b99 0xff420085e50116) (w 0x12a40d784a482b3 0x57e17384ec82bb 0x4ca0b1c3ab000d 0x4b2099c295074a))) (q (q (w 0x1600680050012 0x2602c81010089 0x1982006c10f0265 0x5403340458b0a) (w 0x1c404040678d16 0x1a038c11900c6 0x324031807106ee 0x3bc018879e80c7)) (q (w 0x18a038c0b5058e 0x33c07840638232 0x28602c80a08103 0x2d6144829709d9) (w 0xb5a064c0050341 0x1432440cf800a 0x3c600282a881df 0x9da080c0050541)))) (q (q (q (w 0x1414f410f800a 0x59e00286dc8267 0xb7a0b4c0050ef5 0x14351416b800a) (w 0x5c6002868c82db 0x10a06fc00501bd 0x140654043800a 0x2e600280b88197)) (q (w 0x4ea0bac0050711 0x33c17f4005800a 0x3c407180c88277 0x23409d40818102) (w 0x66a046c0ef0236 0xb6405286990012 0x3e41ea83750f4a 0x40417d4009891e))) (q (q (w 0x44c02340c98236 0xfdc0fc8100808f 0xc2c25340e386fa 0x402078c4930c66) (w 0x3be077808d014a 0x514011819d02e5 0xb8434a402381d6 0x10e1d980428203)) (q (w 0x4b209dc20f06f5 0x1120b9c05900aa 0x11637684ed0e9e 0x182427b80310e9d) (w 0xef416386470bb6 0x161426e4177822a 0x9c41dc85fd01aa 0xf043768499059a))))) (q (q (q (q (w 0x25c04d863d0032 0x58200cc2110452 0x137c0928461072e 0xdfc2fb40d58272) (w 0x1b8c0598070824b 0x2ce01c815e80e3 0x18f404e809701a9 0xd5410884930c62)) (q (w 0x1cc03b860281ab 0x1c6a039c1ad0072 0x17942b480f90276 0x30c0e083bd0192) (w 0x842d5407785b6 0x4e617285bf0dda 0x5b42f181450f05 0x1d4407c81a30eb2))) (q (q (w 0x8419285e50aee 0xd4417285bf037a 0x124c368828f0c66 0x6209cc7050272) (w 0x9c2f6413b8512 0xa2c017870282bf 0x5861d78162805f 0x58e10982870451)) (q (w 0x5e604d812b0682 0x5160a283530259 0xee2db803b0b51 0xdd2031c05b00c5) (w 0x2840ba812d08ea 0x3e40ca80910852 0xa4421380648123 0xc6c037838501d2)))) (q (q (q (w 0x49c0ad812080cb 0x5e40b1860101f6 0x1be108809b0212 0x660bb82810031) (w 0x5c4003847101e5 0x46c1fb838f028a 0x159c13f80930766 0x4bc037863d0456)) (q (w 0x1bd418c84070016 0xf5c00183d5023e 0x16dc2ec85db0dda 0xf042ba8211090a) (w 0x37c0e080448017 0x1ba404f81610176 0x159c13985bb02c6 0x101c26080cb0182))) (q (q (w 0x15d400585d707fe 0x17642ed82110782 0x175a005c4850b6e 0x30c22283ff0012) (w 0x2c2db85a90076 0x512005c5e10bb2 0x332037c3d506ea 0x5b405882f100ca)) (q (w 0xffc2ef86c10122 0xecc337806f0bae 0x16a42b380f9091e 0xf0400c80850aea) (w 0x176c376800b022a 0x2e2ea85e10bb2 0x2e005813f032d 0x6630081ab0c61)))))) (q (q (q (q (q (w 0x1a032c1690279 0x50c0a9843f023e 0x3940b9812d021a 0xfdc011817b014a) (w 0x46c06582b502e2 0x2dc01785750b6e 0x24c13983b30346 0x49400d800b0032)) (q (w 0x88c0b980048033 0x30c03284450012 0x123c07c85b70076 0x2ac04040238b52) (w 0x464337812d00be 0x14dc2ba805b00a6 0x2140f282cb0ace 0x8c14581910346))) (q (q (w 0x6400d85a90346 0x664092800b0dda 0x84407b80708017 0x12ec3a440198dda) (w 0x21c217817d09fa 0xac01b82150282 0x45403a80cd01a6 0x175c09786f48047)) (q (w 0x1e2015c5ef0c02 0x13c08981eb06de 0x10c16e8166805f 0x17406c802f0a6e) (w 0x32c07580e7080e 0x9cc15a83b30236 0x90c08e802b0126 0x17542ba801b0b6e)))) (q (q (q (w 0x176c0058019016e 0xea00cc1250036 0x64092801b0806 0x10a4379402b8016) (w 0xc6c0bf819d057a 0x100c09680b10bbe 0x1241d9866f01a2 0x24c04b82b10052)) (q (w 0x8c019804d0aea 0x159c09281150782 0x17542e285db010a 0x16a401582e5022e) (w 0x49400d800b0032 0x17ec00183368033 0x2e00c800b0806 0x175c00cc0030bbd))) (q (q (w 0x2c01383f907f6 0xf9c00182f48037 0x6c00583e7054e 0x5cc070810a8017) (w 0x30c16d866f0192 0x161401686608037 0x2d401c80450166 0x4dc2c140238c62)) (q (w 0x6b437685db0046 0x2c24980350422 0x3ba011c601025e 0x159c2db85a90186) (w 0x6e060801a8057 0xac2db85a90986 0x128c015c5750ace 0x8e00584190046))))) (q (q (q (q (w 0xc0413f841501a9 0x2a425184450986 0xafc02385b70a6e 0xb406880fd0062) (w 0x18a017c0bb0cc2 0x16dc29b805b01c6 0x159c01784070aea 0x198401680d101fa)) (q (w 0x176c02280bb008e 0xd409d83550832 0x8c049809d0926 0x1064251802b0016) (w 0x8e1de83c10016 0xb942df86ed0041 0xfca010c00b0046 0xfec20383f90006))) (q (q (w 0x1754010c0210047 0x1402c87828057 0xb6c06181310012 0x17942dc85770b56) (w 0x2622281b9000b 0x15dc2d580c100ed 0x101c0dc80730b72 0xe6c0a240098012)) (q (w 0xa40fe87070c8a 0xb341e18045078a 0x142b4873b006a 0x26c04e85e50b92) (w 0x124c13d84450012 0x1600580210056 0x1c20d832f07ed 0x15a402087970bc6)))) (q (q (q (w 0x3f41a685e50aee 0x13ec0aa802d01a2 0xb3416786610e9e 0xc2439d80bf06aa) (w 0x2404d80930486 0x15a400d85aa800f 0x1c20385b90aee 0x2404d8005080e)) (q (w 0x1601580210016 0x8400283e70299 0xaa002c0210bce 0xc8a002c005078e) (w 0x1c8405e84170a0a 0xa3c31984150c6a 0x4e2003c2e50b7e 0x6b427d4009878e))) (q (q (w 0x17ac0de82c30012 0x22417285bf0b92 0xa3c319863506a2 0x2c0108005000e) (w 0x6b41fc807a8013 0x18d41a88149004a 0x14e200dc28f0c66 0xc941c9811100c6)) (q (w 0x17242f5857701e2 0xd4400d809b0ad2 0xf1c3198635078a 0x1c17285bf051e) (w 0x2c00280210012 0x58056 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,19949194611137382822494212),(1,1974501),(2,3557097497),(6,563003284164976669),(7,1139511322648936488),(8,106115153920052),(9,17593863946245),(10,37782843009592837372649489),(11,46079451181941000793536842668953977027229215489448908272122871814),(12,15368847446),(14,100609676443681),(15,8449410521610939695156),(17,103),(19,2072663),(30,1294422),(31,1031427681042202664),(40,869295894159401012),(42,9195020328),(43,1040379346839592985),(48,125905154768936),(51,1393962651314563480906905926676423795336871968),(52,828753601908244520),(53,8892199939422297325608),(54,1031425481684066356),(62,60477502054422),(63,8449491592452016078900),(65,37783064393052364340650006),(68,68723839303727),(69,127008962437172),(70,77378373745326614755123240),(71,15089999660526313381934),(81,95118829191208),(83,10000425012),(86,10537312308),(87,10000310324),(92,12819341489),(96,132504104607784),(98,106115287646248),(99,508960090381066257),(103,106115691282591),(107,3006759),(109,90718635196456),(110,101717106917416),(112,100617059360808),(122,127004801294376),(127,16106971222),(128,6752296548884087488657),(129,100616522227752),(130,828759099600830504),(131,77378373754336014173110312),(135,139100905914420),(145,10847144907794660253702),(146,15436054630),(148,262463238002880242657853120534),(149,508960089374433305),(150,9798992004),(153,828760199649271860),(154,3579060193705750372372),(163,47834259382294),(165,15368847456),(166,1884256),(167,869295894159302696),(168,58337460017970278553681936),(171,563012082338471968),(172,100611756818473),(174,68727664771117),(175,8322285655),(178,122105677222655503660146720),(181,105015642783903),(183,106115556941876),(194,9002857885867223064628),(201,307041168527758110209454997532),(223,12013690932),(225,2150098845719594947859730302967830),(240,508942495712141344),(243,9002857885867223318580),(251,9002839868169239298100),(258,2150098845719558013830939430526982),(269,12282388532),(279,131956831944768),(283,846777896022474804),(284,16980549684),(285,2007092),(286,16443547700),(290,33539064520742),(292,1040392542656847897),(296,563017027993190445),(297,855785096552431766),(300,103366442246196),(301,16106954838),(311,441397847553171511),(334,15301746774),(345,16106831913),(372,138554572242985),(376,824246153117728854),(387,16040042558),(390,1010196855158174857030407831584),(399,7382458423),(449,13503521126143398363185),(477,391851654649405462),(489,563003285104205849),(498,1751958533056086060),(500,4095641094161963606038),(501,139101174472756),(515,1966192),(516,7181320242),(517,16912310364),(518,1135039063399170220),(526,2535571103425283869838850331721774),(533,855785096552194183),(604,391843406298685460),(614,262472607989702051718334824452),(615,10603995222),(628,14942340130748496445506),(630,1783483730447679532),(635,3691388975),(705,90166799401046),(706,14647012062339038109700),(711,34088551653395),(772,35737819283488),(775,1153060608666992819),(776,262470492037476332793191841836),(779,794648),(786,15369781412),(793,8389361724),(794,8389492796),(837,68723839295520),(857,15301525545),(860,131953609588777),(869,124809335308436),(885,436884899660742676),(886,67),(890,15504023716),(891,15839568036),(905,262470492037476332793527459884),(930,391843405828792327),(932,436884902143983641),(940,563017030409134125),(961,824246153117728864)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2652260,get4 s2652260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2652260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x1aca003c0030565 0x1420184070006 0xef400185e28013 0x2420184070802) (w 0x262a68005800a 0x241de80050a9d 0xfec37a8124800b 0x1403080030bf6)) (q (w 0x2400182e88013 0x160c01380fe8013 0x9c03083d70006 0x9c00380050012) (w 0x185c2a740078012 0xf5c1fd85828013 0x2e002801900c2 0x660df80a703ed))) (q (q (w 0x1d2200dc0c500a1 0x45412883bf00ce 0x8624986ed058e 0x52a00dc0050035) (w 0x592012c00b077a 0x51c18684e9011e 0x410c83810812 0x55c06880130e8a)) (q (w 0x45400686eb03c2 0x1405f83b70dda 0x1b2c1d8840c8003 0x1c25180ad003e) (w 0x8ba009c00508fa 0x422280610dea 0x12e2000c005000e 0x1fc29680930226)))) (q (q (q (w 0x6c0628319029e 0x133200fc00500c2 0x34420580950e8a 0xe9409581350132) (w 0x2fc37684a30212 0x9c00f8000804f 0x94004800b000e 0x18437a814c8003)) (q (w 0x62000c001000a 0xc2034009800a 0x542000c0010806 0xe942d380c7018a) (w 0x18940098561001a 0xc18c86f70b62 0x1403086ed000e 0x1ae2003c0010b56))) (q (q (w 0x600080070006 0x41403480b90855 0x4b4002810301ba 0x37401f800900da) (w 0x1410d823d00c2 0xff400185f4800f 0x404580070806 0x140f34001800a)) (q (w 0x1e00281f68007 0x2ba004c005046d 0x1411c400b800a 0x66002823a8027) (w 0xfaa00fc0050435 0x140874025800a 0xa60028192804f 0x612015c0050265))))) (q (q (q (q (w 0x1412c402d800a 0x460028010805f 0x312018c00502dd 0x1406d4033800a) (w 0x76002801c806b 0x28a01bc00501b9 0x140834039800a 0x3e002800e8077)) (q (w 0x34a002c00502b1 0x13d410281ed0096 0x13b41f280bb0b0a 0x176c0d382830386) (w 0xb1c30482eb09ee 0x4543598016807f 0x35c1c140178002 0x5c13783d10246))) (q (q (w 0xa4122831f077e 0x13dc1dc80bb034e 0xfc09482eb0b1e 0x176c16380210e92) (w 0x1acc08a85a90bae 0xf42a680ed0dda 0x5e2ea85b70002 0x64017802d0259)) (q (w 0x2c01a80068043 0x9c01040078032 0x5ac12980e10206 0x3e01b801f001e) (w 0xac29b81190201 0x341df8567002a 0x15d4178800f0bc2 0x1acc01b80070782)))) (q (q (q (w 0x5c2ed801f0b8a 0xa742db85d50002 0x33c17d400d8002 0x1aa007c0310236) (w 0x130401d40158066 0x2200bc0250182 0x3040074009806a 0x3e04680390986)) (q (w 0x26096800b0011 0xcc00d8031001d 0x3e1ff80108017 0x52004c02f0011) (w 0xa00ac05501ea 0x33c01c84290c1e 0x4c01984c1002e 0x1c4c1834003804a))) (q (q (w 0x304209841b08ae 0xd9c2ef84a502ba 0xffc1d283bf0772 0x2c249856707a6) (w 0x1acc2ed85c50bc2 0x15342eb85d5099e 0x96a009c001001a 0x133c35980130006)) (q (w 0x400685d70baa 0x16a400785d68007 0xe000800d0006 0xdc07082e104a5) (w 0x9fc00a8008801b 0x3e1de80028013 0x4e007815f0005 0x1f41dd83e90105)))))) (q (q (q (w 0x153c2f180bf058e 0x4001800f0b72 0xe7c1e28610802b 0xa543198089074e) (w 0x1e0c006802b0ad2 0x179c2e48037000e 0x124c3ac83c70aee 0x74345801f0bc6)) (q (w 0xc00785b90026 0x542d580050002 0x1072002c00f0026 0x178c3198635074e) (w 0xc00785e70b92 0xc7c16780090002 0x8c2f2824900ae 0x128c019800b0ad2))) (q (w 0x15dc00980050bd6 0x3c001854f078e 0x400785e30802 0xc00885aa8007) (w 0x178c1ff8005001e 0x1001e 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h44 h47 h52 h58 h59 h60 h63 h64 h100 h106 h108
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u107 := (R u108 (R u106 (R u100 Z2251 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2260 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2263 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2264 100) 106) 108)
  have u111 := (R u47 Z2382 47)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2652260 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1222,(R u60 (R u52 Z2662 52) 60),(R (R u1 Z18 1) u5 5)⟩,⟨Z404,Z1501,(R u121 Z2945 121),Z404⟩,⟨Z783,Z1656,Z3665,Z783⟩,⟨Z1026,(R u57 Z2080 57),Z3992,Z1026⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1274 121),Z2790,(R u65 Z67 65)⟩,⟨(R Z484 u42 42),Z1529,(R Z3155 u127 127),(R Z484 u42 42)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u106 Z1758 106),Z3823,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2343,Z4035,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1340,(R Z2856 u127 127),(R u65 Z130 65)⟩,⟨Z528,Z1554,Z3305,Z528⟩,⟨Z923,(R u101 Z1890 101),(R Z3918 u76 76),Z923⟩,⟨Z1129,(R u63 (R u47 Z2392 47) 63),Z4074,Z1129⟩⟩,⟨⟨Z287,Z1422,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z287⟩,⟨Z710,Z1596,Z3491,Z710⟩,⟨Z959,(R u47 (R u37 Z1972 37) 47),Z3945,Z959⟩,⟨Z1191,(R Z2590 u116 116),(R Z4131 u107 107),Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1226,(R u37 (R u21 Z2719 21) 37),(R u65 Z26 65)⟩,⟨(R u65 Z434 65),Z1507,(R u121 (R u106 Z2980 106) 121),(R u65 Z434 65)⟩,⟨Z790,(R u37 (R u1 Z1677 1) 37),Z3697,Z790⟩,⟨(R Z1038 u116 116),(R u108 (R u106 Z2144 106) 108),(R Z4000 u112 112),(R Z1038 u116 116)⟩⟩,⟨⟨Z88,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2794,Z88⟩,⟨Z502,Z1536,(R (R (R Z3181 u58 58) u64 64) u190 190),Z502⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1798 100),Z3868,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1080 21),(R Z2351 u42 42),(R Z4055 u107 107),(R u21 Z1080 21)⟩⟩,⟨⟨Z149,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2888,Z149⟩,⟨Z555,(R u63 Z1562 63),Z3317,Z555⟩,⟨Z927,(R u101 Z1898 101),(R Z3926 u76 76),Z927⟩,⟨(R u21 Z1140 21),(R u47 Z2437 47),(R Z4085 u112 112),(R u21 Z1140 21)⟩⟩,⟨⟨(R Z326 u5 5),(R (R Z1446 u76 76) u124 124),(R u121 Z2933 121),(R Z326 u5 5)⟩,⟨Z721,(R (R (R Z1628 u28 28) u64 64) u160 160),Z3517,Z721⟩,⟨Z970,Z2019,(R Z3952 u112 112),Z970⟩,⟨Z1199,Z2613,(R Z4136 u112 112),Z1199⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z1239 57),(R u101 (R u85 Z2746 85) 101),(R (R u65 Z34 65) u69 69)⟩,⟨Z455,Z1514,Z3105,Z455⟩,⟨Z794,(R u101 (R u65 Z1703 65) 101),Z3747,Z794⟩,⟨(R u21 Z1048 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z4010,(R u21 Z1048 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1326,Z2803,(R u1 Z102 1)⟩,⟨Z512,Z1540,Z3206,Z512⟩,⟨Z894,(R u108 (R u100 Z1849 100) 108),Z3899,Z894⟩,⟨(R u85 Z1103 85),(R u106 Z2373 106),Z4061,(R u85 Z1103 85)⟩⟩,⟨⟨Z173,Z1375,Z2901,Z173⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u63 Z1572 63),Z3323,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z932,(R u37 Z1913 37),(R Z3932 u76 76),Z932⟩,⟨(R u85 Z1159 85),(R u57 Z2490 57),Z4096,(R u85 Z1159 85)⟩⟩,⟨⟨Z335,(R Z1470 u157 157),(R u121 Z2937 121),Z335⟩,⟨Z761,Z1640,Z3524,Z761⟩,⟨Z981,(R Z2034 u36 36),Z3964,Z981⟩,⟨Z1214,(R Z2643 u116 116),Z4143,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1251 57),Z2768,(R u1 Z43 1)⟩,⟨Z470,Z1519,(R u63 (R u57 Z3118 57) 63),Z470⟩,⟨Z805,(R u106 (R u100 Z1752 100) 106),Z3810,Z805⟩,⟨(R u85 Z1062 85),(R Z2325 u111 111),(R Z4025 u112 112),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1336,Z2838,(R u65 Z118 65)⟩,⟨Z519,Z1544,Z3210,Z519⟩,⟨Z906,(R u108 (R u100 Z1862 100) 108),(R Z3909 u112 112),Z906⟩,⟨(R u85 Z1108 85),(R u63 (R u47 Z2385 47) 63),(R Z4070 u112 112),(R u85 Z1108 85)⟩⟩,⟨⟨(R u100 Z183 100),Z1391,(R Z2910 u116 116),(R u100 Z183 100)⟩,⟨Z647,Z1584,Z3385,Z647⟩,⟨Z944,(R u101 Z1941 101),(R Z3938 u76 76),Z944⟩,⟨(R u85 Z1171 85),Z2574,(R Z4126 u107 107),(R u85 Z1171 85)⟩⟩,⟨⟨(R Z379 u136 136),(R u85 Z1490 85),(R u121 Z2941 121),(R Z379 u136 136)⟩,⟨(R Z775 u111 111),Z1651,Z3608,(R Z775 u111 111)⟩,⟨Z990,(R u100 Z2049 100),Z3979,Z990⟩,⟨Z1218,(R u60 (R u52 Z2649 52) 60),Z4158,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1223,(R u60 (R u52 Z2665 52) 60),(R u65 Z19 65)⟩,⟨Z405,Z1503,(R u121 Z2977 121),Z405⟩,⟨Z787,Z1657,Z3668,Z787⟩,⟨Z1027,(R Z2086 u42 42),(R Z3997 u107 107),Z1027⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1277 121),Z2791,(R u65 Z68 65)⟩,⟨Z491,Z1530,Z3158,Z491⟩,⟨(R u21 (R u1 Z842 1) 21),Z1765,Z3825,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1076,Z2344,(R Z4040 u107 107),Z1076⟩⟩,⟨⟨Z139,Z1341,(R Z2858 u127 127),Z139⟩,⟨Z531,(R u63 Z1557 63),(R (R (R Z3311 u112 112) u124 124) u127 127),Z531⟩,⟨Z924,(R u101 Z1891 101),(R Z3919 u76 76),Z924⟩,⟨(R u21 Z1130 21),(R u63 (R u47 Z2394 47) 63),Z4075,(R u21 Z1130 21)⟩⟩,⟨⟨Z288,Z1425,(R u121 Z2930 121),Z288⟩,⟨Z718,(R Z1603 u127 127),Z3500,Z718⟩,⟨Z967,(R u101 Z1987 101),Z3946,Z967⟩,⟨Z1193,(R Z2591 u116 116),(R Z4133 u112 112),Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1227,(R u37 (R u21 Z2720 21) 37),(R u65 Z27 65)⟩,⟨(R u65 Z441 65),Z1511,(R u121 Z2981 121),(R u65 Z441 65)⟩,⟨Z791,(R u37 (R u1 Z1678 1) 37),Z3701,Z791⟩,⟨(R Z1039 u116 116),(R u108 (R u106 Z2147 106) 108),Z4002,(R Z1039 u116 116)⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2796,(R u1 Z90 1)⟩,⟨(R u106 Z503 106),Z1537,(R (R Z3182 u64 64) u190 190),(R u106 Z503 106)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1801 100),(R Z3895 u76 76),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1081 21),(R u106 Z2361 106),(R Z4056 u112 112),(R u21 Z1081 21)⟩⟩,⟨⟨Z152,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2889,Z152⟩,⟨(R (R Z560 u76 76) u107 107),(R u63 Z1563 63),Z3318,(R (R Z560 u76 76) u107 107)⟩,⟨Z928,(R u101 (R Z1904 u69 69) 101),(R Z3927 u76 76),Z928⟩,⟨(R u21 Z1142 21),(R u47 Z2439 47),(R Z4086 u112 112),(R u21 Z1142 21)⟩⟩,⟨⟨Z331,(R u21 Z1449 21),(R u121 Z2934 121),Z331⟩,⟨Z723,(R (R (R Z1629 u28 28) u64 64) u160 160),Z3519,Z723⟩,⟨Z971,Z2025,Z3953,Z971⟩,⟨Z1201,Z2639,(R Z4137 u112 112),Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1242 57),Z2753,(R u1 Z37 1)⟩,⟨Z459,Z1515,(R u63 (R u57 Z3106 57) 63),Z459⟩,⟨Z795,(R u101 (R u65 Z1704 65) 101),Z3756,Z795⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2276,Z4014,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1328,Z2806,(R u1 Z104 1)⟩,⟨Z515,Z1541,Z3207,Z515⟩,⟨Z897,(R u108 (R u100 Z1853 100) 108),Z3902,Z897⟩,⟨(R u85 Z1104 85),(R u106 Z2374 106),Z4063,(R u85 Z1104 85)⟩⟩,⟨⟨(R u100 Z174 100),Z1388,(R Z2906 u116 116),(R u100 Z174 100)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1574,Z3325,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z934,(R u101 Z1936 101),(R Z3933 u76 76),Z934⟩,⟨(R u85 Z1166 85),Z2511,Z4100,(R u85 Z1166 85)⟩⟩,⟨⟨Z346,(R u85 Z1475 85),(R u121 Z2938 121),Z346⟩,⟨Z762,Z1641,Z3525,Z762⟩,⟨Z982,(R u100 Z2043 100),Z3965,Z982⟩,⟨Z1215,(R Z2644 u116 116),Z4146,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u121 Z1265 121),Z2770,(R u65 Z62 65)⟩,⟨Z471,Z1520,(R u121 Z3137 121),Z471⟩,⟨Z806,(R u106 (R u100 Z1753 100) 106),Z3816,Z806⟩,⟨(R u85 Z1065 85),Z2329,Z4026,(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z125 65),Z1337,Z2839,(R u65 Z125 65)⟩,⟨Z520,Z1545,(R u63 (R u47 Z3227 47) 63),Z520⟩,⟨Z920,(R (R u100 Z1867 100) u116 116),Z3911,Z920⟩,⟨(R u85 Z1109 85),(R u47 Z2387 47),Z4071,(R u85 Z1109 85)⟩⟩,⟨⟨(R u100 Z186 100),Z1392,(R Z2911 u116 116),(R u100 Z186 100)⟩,⟨Z648,Z1585,Z3417,Z648⟩,⟨Z953,Z1957,Z3940,Z953⟩,⟨Z1180,Z2586,(R Z4127 u107 107),Z1180⟩⟩,⟨⟨Z400,(R u85 Z1493 85),(R u121 Z2942 121),Z400⟩,⟨(R Z776 u111 111),Z1653,Z3651,(R Z776 u111 111)⟩,⟨Z992,Z2053,Z3982,Z992⟩,⟨Z1219,(R u60 (R u52 Z2652 52) 60),Z4163,Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1224,(R u37 (R u21 Z2710 21) 37),(R u65 Z22 65)⟩,⟨(R u1 Z415 1),Z1504,(R u121 (R u106 Z2978 106) 121),(R u1 Z415 1)⟩,⟨Z788,Z1658,Z3670,Z788⟩,⟨Z1036,(R u121 (R u106 Z2096 106) 121),(R Z3998 u107 107),Z1036⟩⟩,⟨⟨(R u65 Z69 65),Z1288,Z2792,(R u65 Z69 65)⟩,⟨(R u106 Z492 106),Z1532,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u106 Z492 106)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1788 u36 36),Z3854,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1077 21),Z2345,(R Z4041 u112 112),(R u21 Z1077 21)⟩⟩,⟨⟨Z141,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2859,Z141⟩,⟨Z532,Z1558,(R (R (R Z3313 u112 112) u124 124) u127 127),Z532⟩,⟨Z925,(R u101 Z1894 101),(R Z3921 u76 76),Z925⟩,⟨(R u21 Z1131 21),(R u63 (R u47 Z2399 47) 63),(R Z4083 u107 107),(R u21 Z1131 21)⟩⟩,⟨⟨Z291,Z1431,(R u121 Z2931 121),Z291⟩,⟨Z719,Z1606,Z3501,Z719⟩,⟨Z968,(R u101 Z1996 101),Z3948,Z968⟩,⟨Z1196,(R Z2593 u116 116),(R Z4134 u112 112),Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1228,(R u101 (R u85 Z2736 85) 101),(R u65 Z31 65)⟩,⟨(R u65 Z443 65),Z1512,(R u121 (R u106 Z2982 106) 121),(R u65 Z443 65)⟩,⟨Z792,(R u101 (R u65 Z1692 65) 101),Z3706,Z792⟩,⟨(R Z1040 u116 116),(R u108 (R u106 Z2156 106) 108),Z4004,(R Z1040 u116 116)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2797,(R u1 Z91 1)⟩,⟨(R u106 Z504 106),Z1538,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u106 Z504 106)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1810,Z3896,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1083 21),(R u106 Z2362 106),Z4057,(R u21 Z1083 21)⟩⟩,⟨⟨Z155,Z1369,Z2894,Z155⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u63 Z1566 63),Z3321,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z929,Z1905,(R (R Z3930 u76 76) u107 107),Z929⟩,⟨(R u85 Z1156 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4088,(R u85 Z1156 85)⟩⟩,⟨⟨Z333,(R u21 Z1452 21),(R u121 Z2935 121),Z333⟩,⟨Z724,(R (R (R Z1631 u28 28) u64 64) u160 160),Z3521,Z724⟩,⟨Z972,Z2026,Z3954,Z972⟩,⟨Z1205,(R Z2641 u116 116),(R Z4139 u112 112),Z1205⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1245 57),Z2764,(R u1 Z38 1)⟩,⟨Z460,Z1516,(R u57 Z3111 57),Z460⟩,⟨Z796,(R u106 (R u100 Z1749 100) 106),Z3765,Z796⟩,⟨(R u85 Z1060 85),(R u47 (R u37 Z2278 37) 47),Z4018,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1331,(R u63 Z2824 63),(R u65 Z116 65)⟩,⟨Z516,Z1542,Z3208,Z516⟩,⟨Z898,(R u108 (R u100 Z1855 100) 108),Z3905,Z898⟩,⟨(R u85 Z1106 85),(R Z2379 u112 112),Z4066,(R u85 Z1106 85)⟩⟩,⟨⟨(R u100 Z177 100),Z1389,(R Z2907 u116 116),(R u100 Z177 100)⟩,⟨(R Z640 u5 5),Z1580,Z3327,(R Z640 u5 5)⟩,⟨Z936,(R u101 Z1937 101),(R Z3935 u76 76),Z936⟩,⟨(R u85 Z1168 85),(R u121 Z2516 121),(R (R Z4124 u107 107) u112 112),(R u85 Z1168 85)⟩⟩,⟨⟨(R Z348 u69 69),(R u85 Z1482 85),(R u121 Z2939 121),(R Z348 u69 69)⟩,⟨Z764,Z1643,Z3545,Z764⟩,⟨Z985,(R u100 Z2044 100),(R Z3971 u107 107),Z985⟩,⟨Z1216,(R Z2645 u116 116),Z4150,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1268 121),Z2771,(R u65 Z63 65)⟩,⟨Z473,Z1525,(R u121 Z3138 121),Z473⟩,⟨Z811,(R u100 Z1754 100),Z3820,Z811⟩,⟨(R u85 Z1066 85),Z2332,Z4027,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1338,Z2842,(R u65 Z128 65)⟩,⟨Z521,Z1546,(R u63 (R u47 Z3231 47) 63),Z521⟩,⟨Z921,(R u37 (R Z1888 u5 5) 37),Z3913,Z921⟩,⟨(R u85 Z1111 85),(R u63 (R u47 Z2388 47) 63),Z4072,(R u85 Z1111 85)⟩⟩,⟨⟨Z247,Z1393,(R u57 Z2925 57),Z247⟩,⟨Z687,Z1587,Z3445,Z687⟩,⟨Z954,(R u47 (R u37 Z1960 37) 47),Z3942,Z954⟩,⟨Z1182,(R Z2588 u116 116),(R Z4128 u107 107),Z1182⟩⟩,⟨⟨Z402,Z1496,(R u121 Z2943 121),Z402⟩,⟨Z777,Z1654,Z3661,Z777⟩,⟨Z1001,(R u100 Z2056 100),Z3984,Z1001⟩,⟨Z1220,(R u60 (R u52 Z2656 52) 60),Z1220,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1225,(R u37 (R u21 Z2716 21) 37),(R u65 Z23 65)⟩,⟨(R u1 Z421 1),Z1506,(R u121 Z2979 121),(R u1 Z421 1)⟩,⟨Z789,(R u37 (R u1 Z1672 1) 37),Z3694,Z789⟩,⟨(R Z1037 u116 116),(R u121 (R u106 Z2100 106) 121),(R Z3999 u112 112),(R Z1037 u116 116)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2793,(R u65 Z71 65)⟩,⟨(R u106 Z495 106),Z1533,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u106 Z495 106)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1797 100),Z3866,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1078 21),Z2349,Z4050,(R u21 Z1078 21)⟩⟩,⟨⟨Z146,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2863,Z146⟩,⟨Z550,(R u63 Z1560 63),(R (R (R Z3315 u112 112) u124 124) u127 127),Z550⟩,⟨Z926,(R u101 Z1895 101),(R Z3922 u76 76),Z926⟩,⟨(R u21 Z1133 21),(R u63 (R u47 Z2401 47) 63),(R Z4084 u107 107),(R u21 Z1133 21)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1444 u76 76) u124 124),(R u121 Z2932 121),(R Z298 u69 69)⟩,⟨Z720,Z1609,Z3505,Z720⟩,⟨Z969,Z2011,(R Z3951 u107 107),Z969⟩,⟨Z1197,Z2594,(R Z4135 u112 112),Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1235,(R u101 (R u85 Z2742 85) 101),(R u65 Z32 65)⟩,⟨(R u65 Z447 65),Z1513,(R u121 Z3040 121),(R u65 Z447 65)⟩,⟨Z793,(R u101 (R u65 Z1698 65) 101),Z3742,Z793⟩,⟨(R Z1041 u116 116),(R u106 Z2168 106),Z4008,(R Z1041 u116 116)⟩⟩,⟨⟨(R u1 Z92 1),Z1322,Z2802,(R u1 Z92 1)⟩,⟨(R u106 Z505 106),Z1539,Z3205,(R u106 Z505 106)⟩,⟨Z883,(R u108 (R u100 Z1846 100) 108),Z3897,Z883⟩,⟨(R u21 Z1085 21),(R u106 Z2372 106),Z4058,(R u21 Z1085 21)⟩⟩,⟨⟨Z158,Z1373,Z2899,Z158⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u63 Z1571 63),Z3322,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z930,(R u37 Z1908 37),(R (R Z3931 u76 76) u112 112),Z930⟩,⟨(R u85 Z1157 85),Z2488,Z4091,(R u85 Z1157 85)⟩⟩,⟨⟨Z334,(R u21 Z1456 21),(R u121 Z2936 121),Z334⟩,⟨Z755,(R (R (R Z1632 u28 28) u64 64) u160 160),Z3522,Z755⟩,⟨Z980,Z2031,Z3955,Z980⟩,⟨Z1213,(R Z2642 u116 116),Z4141,Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u57 Z1248 57),Z2767,(R u1 Z40 1)⟩,⟨Z462,Z1518,(R u57 Z3112 57),Z462⟩,⟨Z797,(R u100 Z1750 100),Z3774,Z797⟩,⟨(R u85 Z1061 85),(R u47 (R u37 Z2287 37) 47),(R Z4024 u107 107),(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1335,Z2829,(R u65 Z117 65)⟩,⟨Z518,Z1543,Z3209,Z518⟩,⟨Z903,(R u108 (R u100 Z1859 100) 108),(R Z3908 u107 107),Z903⟩,⟨(R u85 Z1107 85),(R u47 Z2383 47),(R Z4069 u107 107),(R u85 Z1107 85)⟩⟩,⟨⟨Z179,Z1390,(R Z2908 u116 116),Z179⟩,⟨Z645,Z1582,Z3328,Z645⟩,⟨Z941,(R u101 Z1939 101),(R Z3936 u76 76),Z941⟩,⟨(R u85 Z1170 85),Z2541,(R Z4125 u107 107),(R u85 Z1170 85)⟩⟩,⟨⟨(R Z375 u136 136),(R u85 Z1488 85),(R u121 Z2940 121),(R Z375 u136 136)⟩,⟨(R Z773 u111 111),Z1650,Z3602,(R Z773 u111 111)⟩,⟨Z989,Z2047,(R Z3972 u112 112),Z989⟩,⟨Z1217,Z2646,Z4152,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1271 121),Z2776,(R u65 Z64 65)⟩,⟨Z476,Z1527,(R u121 Z3150 121),Z476⟩,⟨(R (R Z825 u76 76) u112 112),(R u106 Z1755 106),Z3821,(R (R Z825 u76 76) u112 112)⟩,⟨(R u85 Z1069 85),Z2339,Z4034,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1339,Z2851,(R u65 Z129 65)⟩,⟨Z522,Z1553,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z522⟩,⟨Z922,(R u101 Z1889 101),Z3916,Z922⟩,⟨(R u85 Z1112 85),(R u63 (R u47 Z2390 47) 63),Z4073,(R u85 Z1112 85)⟩⟩,⟨⟨Z284,Z1421,(R u57 Z2928 57),Z284⟩,⟨Z700,Z1591,Z3488,Z700⟩,⟨Z956,(R u47 (R u37 Z1969 37) 47),Z3943,Z956⟩,⟨Z1187,(R Z2589 u116 116),(R Z4129 u107 107),Z1187⟩⟩,⟨⟨Z403,Z1500,(R u121 Z2944 121),Z403⟩,⟨Z782,Z1655,Z3663,Z782⟩,⟨(R u52 Z1008 52),Z2064,Z3988,(R u52 Z1008 52)⟩,⟨Z1221,(R u60 (R u52 Z2658 52) 60),Z1221,Z1221⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
