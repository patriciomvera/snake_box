import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s2696166 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3473761) (lf 286725) (lf 286725)) (lf 10920688686960707141640) (lf 127008023109831) (lf 1007723)) (node (node (lf 918828892453732493) (lf 13087408144) (lf 918828892453732493) (lf 918828892453732493)) (lf 62125695688745) (lf 12396644407632502292496) (lf 811059)) (node (node (lf 1310856) (lf 16107044899) (lf 1310856) (lf 1310856)) (lf 11437260579116744491030) (lf 68725987057741) (lf 141304224768221)) (node (node (lf 106113677893777) (lf 1925187) (lf 106113677893777) (lf 106113677893777)) (lf 106115691405471) (lf 1876069) (lf 3375401))) (node (node (node (lf 2483200005) (lf 3178857) (lf 2483200005) (lf 2483200005)) (lf 10994736881380318609442) (lf 1679555) (lf 132507057823949)) (node (node (lf 26940249612297) (lf 10469531676) (lf 26940249612297) (lf 26940249612297)) (lf 132503030849681) (lf 8855446076609906966672) (lf 1859763)) (node (node (lf 51129237069845) (lf 15771959336) (lf 51129237069845) (lf 51129237069845)) (lf 35738222026781) (lf 14832738461) (lf 141304224751841)) (node (node (lf 1351717) (lf 138552827412566) (lf 1351717) (lf 1351717)) (lf 1441187619047702560) (lf 1892455) (lf 3506485))) (node (node (node (lf 2617434119) (lf 3391859) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 14027432133) (lf 110620845065368920025317422)) (node (node (lf 29139004465171) (lf 10603749406) (lf 29139004465171) (lf 29139004465171)) (lf 3691421747) (lf 1761367) (lf 2007221)) (node (node (lf 86441664369572614550798350) (lf 138550545711156) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 106115557187741) (lf 123710025162911) (lf 3195139)) (node (node (lf 125906229502117) (lf 131956831289446) (lf 125906229502117) (lf 125906229502117)) (lf 1153027620231053472) (lf 1908841) (lf 3227973))) (node (node (node (lf 1188959098322862084) (lf 3359103) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 4228243495) (lf 14027448519) (lf 141303419347121)) (node (node (lf 12282159239) (lf 12885426211) (lf 12282159239) (lf 12282159239)) (lf 11363716796102272647188) (lf 2818134) (lf 1024123)) (node (node (lf 53330676293663) (lf 123158187999296) (lf 53330676293663) (lf 53330676293663)) (lf 1564735) (lf 141302345490653) (lf 3490065)) (node (lf 100617059377319) (lf 1613957) (lf 15638257833) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 1204357) (lf 1204357)) (lf 10920940892388331913224) (lf 13356277897) (lf 2056427)) (node (node (lf 25840603766799) (lf 126453501706256) (lf 25840603766799) (lf 25840603766799)) (lf 62125695672361) (lf 14027448465) (lf 2056437)) (node (node (lf 50029859676187) (lf 16912449571) (lf 50029859676187) (lf 50029859676187)) (lf 1107989974220161174) (lf 15101305051) (lf 9445872513900345131196)) (node (node (lf 15101075617) (lf 16107724912) (lf 15101075617) (lf 15101075617)) (lf 105015911309471) (lf 107598678058756990325784612) (lf 3506473))) (node (node (node (lf 11074084997) (lf 3162479) (lf 11074084997) (lf 11074084997)) (lf 1925293) (lf 1794255) (lf 139104127590605)) (node (node (lf 7674566190327676371080) (lf 125354795368476) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751766673) (lf 1761491) (lf 8389566565)) (node (node (lf 51131384569877) (lf 100067638165556) (lf 51131384569877) (lf 51131384569877)) (lf 68723570860061) (lf 6510338139) (lf 141304224555201)) (node (node (lf 55528894308389) (lf 15772418144) (lf 55528894308389) (lf 55528894308389)) (lf 106115691421873) (lf 13208364209916567371814) (lf 3424567))) (node (node (node (lf 11208302727) (lf 3539315) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 15906480325) (lf 1080995317913796814)) (node (node (lf 47832446984211) (lf 125354929586206) (lf 47832446984211) (lf 47832446984211)) (lf 3691405331) (lf 6376054855) (lf 16577781975)) (node (node (lf 122608365609119) (lf 117659958689846) (lf 122608365609119) (lf 122608365609119)) (lf 106115557138605) (lf 1008928926708973726) (lf 3293443)) (node (node (lf 8412490009117514285188) (lf 16108052592) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 581699) (lf 62129454227497) (lf 3211591))) (node (node (node (lf 11342520455) (lf 3473791) (lf 11342520455) (lf 11342520455)) (lf 11879702695) (lf 14966972615) (lf 9445818464107210014928)) (node (node (lf 118208171532435) (lf 1597603) (lf 118208171532435) (lf 118208171532435)) (lf 134153036538034) (lf 104576584825608357357961242) (lf 1007675)) (node (node (lf 53330676293649) (lf 15772155968) (lf 53330676293649) (lf 53330676293649)) (lf 35738356211759) (lf 141302345474257) (lf 3277079)) (node (lf 127005875314855) (lf 125907840311429) (lf 16712016101) (lf 3178841)))) (node (node (node (node (lf 1335431) (lf 3506533) (lf 1335431) (lf 1335431)) (lf 128104447385737) (lf 127557309087940) (lf 62129722662957)) (node (node (lf 96217938927759) (lf 138548129792016) (lf 96217938927759) (lf 96217938927759)) (lf 62125695639569) (lf 16174948557) (lf 2056439)) (node (node (lf 120407194837147) (lf 105564391079976) (lf 120407194837147) (lf 120407194837147)) (lf 4228358203) (lf 14832853149) (lf 9445872510601273245884)) (node (node (lf 303139) (lf 16913031292) (lf 303139) (lf 303139)) (lf 864796144299262110) (lf 128108474179749) (lf 3244331))) (node (node (node (lf 13221798021) (lf 3342703) (lf 13221798021) (lf 13221798021)) (lf 1532067) (lf 1053962173398220994) (lf 1957999)) (node (node (lf 7674638256168252833928) (lf 16644276252) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607913) (lf 14430134419) (lf 16712114405)) (node (node (lf 121508719763613) (lf 117659824472116) (lf 121508719763613) (lf 121508719763613)) (lf 35738221912093) (lf 53332689936415) (lf 141303419248833)) (node (node (lf 88253503491431971867082756) (lf 126459138850916) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 141300197744801) (lf 13208364209366475784230) (lf 3375425))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (lf 12684992653) (lf 1695823) (lf 62129856946225)) (node (node (lf 47832446984199) (lf 16644292638) (lf 47832446984199) (lf 47832446984199)) (lf 12550856883) (lf 52232641372183) (lf 141303956283625)) (node (node (lf 8191210140627843072142) (lf 12214689846) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 139101174472877) (lf 1843297) (lf 3449251)) (node (node (lf 30239724216359) (lf 16913358972) (lf 30239724216359) (lf 30239724216359)) (lf 1630403) (lf 136904835916005) (lf 3162443))) (node (node (node (lf 1122437) (lf 86871082516496) (lf 1122437) (lf 1122437)) (lf 11745419407) (lf 14966972559) (lf 9445818464106941382832)) (node (node (lf 118209782210711) (lf 15033720928) (lf 118209782210711) (lf 118209782210711)) (lf 1499191) (lf 14832853147) (lf 2072701)) (node (node (lf 10805829777) (lf 14362001475) (lf 10805829777) (lf 10805829777)) (lf 4362592303) (lf 1013431976714698912) (lf 3490079)) (node (lf 127005875298439) (lf 56630687883271) (lf 136905372803241) (lf 3293529)))) (node (node (node (node (lf 873787397950718084) (lf 3424615) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044928033423917192) (lf 127557309087880) (lf 68726792429613)) (node (node (lf 927837191354310790) (lf 92369446043676) (lf 927837191354310790) (lf 927837191354310790)) (lf 106114751783081) (lf 16175079633) (lf 2056419)) (node (node (lf 981886983818403986) (lf 123156577386536) (lf 981886983818403986) (lf 981886983818403986)) (lf 12550824091) (lf 139103322218701) (lf 210014908956734)) (node (node (lf 1351843) (lf 14362173526) (lf 1351843) (lf 1351843)) (lf 35738356260913) (lf 8707908163813707907236) (lf 3375413))) (node (node (node (lf 2617319431) (lf 3457393) (lf 2617319431) (lf 2617319431)) (lf 3288703013) (lf 7315529805) (lf 7584211023)) (node (node (lf 12013723795) (lf 92369580261406) (lf 12013723795) (lf 12013723795)) (lf 8855301943827497320592) (lf 16376365266) (lf 2072821)) (node (node (lf 990895282853224588) (lf 12080472116) (lf 990895282853224588) (lf 990895282853224588)) (lf 68723570810925) (lf 6376054815) (lf 1157563658807279808)) (node (node (lf 125905692598437) (lf 16644866148) (lf 125905692598437) (lf 125905692598437)) (lf 141300197630113) (lf 8781695141208057757862) (lf 3506497))) (node (node (node (lf 7305658333200028598407) (lf 3441021) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433647) (lf 6375989319) (lf 13577312605488242360368)) (node (node (lf 14429642899) (lf 12080021539) (lf 14429642899) (lf 14429642899)) (lf 33538661834773) (lf 999917328870719638) (lf 136905708437736)) (node (node (lf 35736342749213) (lf 138550679928886) (lf 35736342749213) (lf 35736342749213)) (lf 139100905971869) (lf 6510321745) (lf 3178761)) (node (lf 56627600613383) (lf 1459208065340948484) (lf 16175145191) (lf 3342667))) (node (node (node (lf 86321394720901) (lf 98965710602256) (lf 86321394720901) (lf 86321394720901)) (lf 8781505959783715618958) (lf 53331750412305) (lf 1007715)) (node (node (lf 10738647176) (lf 15436374118) (lf 10738647176) (lf 10738647176)) (lf 1396149973036711974) (lf 9224371956933029675162) (lf 14020088513050675216444)) (node (node (lf 123708011454623) (lf 15301640259) (lf 123708011454623) (lf 123708011454623)) (lf 4228309039) (lf 1859683) (lf 3227941)) (node (lf 8486322021408760414342) (lf 13893165191) (lf 1925227) (lf 3490139))))) (node (node (node (node (node (lf 286739) (lf 3490145) (lf 286739) (lf 286739)) (lf 10920940892388331929636) (lf 118211393151111) (lf 1941739)) (node (node (lf 918828892453707908) (lf 117657408552976) (lf 918828892453707908) (lf 918828892453707908)) (lf 62126769446959) (lf 12396716465226540220432) (lf 679987)) (node (node (lf 1269787) (lf 16107462768) (lf 1269787) (lf 1269787)) (lf 105015642841255) (lf 53332555702301) (lf 141304224522429)) (node (node (lf 123708011454621) (lf 1597547) (lf 123708011454621) (lf 123708011454621)) (lf 106115691372719) (lf 59930162274341) (lf 3408169))) (node (node (node (lf 4630683653) (lf 3260777) (lf 4630683653) (lf 4630683653)) (lf 1433773) (lf 1794253) (lf 132507057823917)) (node (node (lf 44533509398537) (lf 13087506460) (lf 44533509398537) (lf 44533509398537)) (lf 106114751766697) (lf 1728595) (lf 1728691)) (node (node (lf 51131384569883) (lf 131952670539816) (lf 51131384569883) (lf 51131384569883)) (lf 68723839311931) (lf 16980353181) (lf 141304224751809)) (node (node (lf 29140078370853) (lf 125359358771296) (lf 29140078370853) (lf 29140078370853)) (lf 11806208975238779502624) (lf 57731273252903) (lf 3522869))) (node (node (node (lf 4764917767) (lf 3424627) (lf 4764917767) (lf 4764917767)) (lf 11879686309) (lf 14832771277) (lf 132507192058063)) (node (node (lf 29139004465157) (lf 13087522846) (lf 29139004465157) (lf 29139004465157)) (lf 3959857203) (lf 6376054867) (lf 16712130791)) (node (node (lf 86441664369572614550765582) (lf 105565330604086) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139101174472891) (lf 123710025097375) (lf 3227907)) (node (node (lf 125905692565637) (lf 16644882534) (lf 125905692565637) (lf 125905692565637)) (lf 1153027620096835744) (lf 62129454243941) (lf 3260741))) (node (node (node (lf 9731907719) (lf 3383707) (lf 9731907719) (lf 9731907719)) (lf 7449468967) (lf 14966989007) (lf 141303419314385)) (node (node (lf 14429642887) (lf 12886237248) (lf 14429642887) (lf 14429642887)) (lf 11363716799950764670996) (lf 23086235734) (lf 8389615707)) (node (node (lf 35736342732817) (lf 125357211287616) (lf 35736342732817) (lf 35736342732817)) (lf 35738356244535) (lf 123710025212065) (lf 3178773)) (node (lf 96218610196615) (lf 15369543813) (lf 136905372803301) (lf 3473751)))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 1335429) (lf 1335429)) (lf 97318121824421) (lf 15637995657) (lf 1941613)) (node (node (lf 43432789811215) (lf 15771762704) (lf 43432789811215) (lf 43432789811215)) (lf 62126769446957) (lf 132506252353743) (lf 2007267)) (node (node (lf 10404369013426366930962) (lf 16912769148) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1107986125593821334) (lf 139103322218715) (lf 9445872513900345000124)) (node (node (lf 123708011454609) (lf 2031683) (lf 123708011454609) (lf 123708011454609)) (lf 105015642808479) (lf 107598678076773038304034852) (lf 3522857))) (node (node (node (lf 13221568645) (lf 3211631) (lf 13221568645) (lf 13221568645)) (lf 1433763) (lf 1925327) (lf 8855504637150434525356)) (node (node (lf 7674638247921714299016) (lf 126454307012636) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607917) (lf 1794259) (lf 8389566517)) (node (node (lf 85837127663781805736280076) (lf 105565196386356) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35738221977645) (lf 6510338135) (lf 141303956250849)) (node (node (lf 55528088969221) (lf 131956428636256) (lf 55528088969221) (lf 55528088969221)) (lf 106115691421857) (lf 108202919607636519910162470) (lf 3473719))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (lf 12684992677) (lf 15906611405) (lf 1080995317913600174)) (node (node (lf 30238650327047) (lf 126454441230366) (lf 30238650327047) (lf 30238650327047)) (lf 12282405043) (lf 6376054807) (lf 16577781943)) (node (node (lf 122606218043535) (lf 123157516910646) (lf 122606218043535) (lf 122606218043535)) (lf 106115557138589) (lf 1008928926708908190) (lf 3326211)) (node (node (lf 8412526037914533249156) (lf 2031723) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 680003) (lf 1621357445551800420) (lf 3227975))) (node (node (node (lf 9731907717) (lf 3506559) (lf 9731907717) (lf 9731907717)) (lf 12819243183) (lf 16040714439) (lf 9445818464107210014896)) (node (node (lf 118209782145171) (lf 14362001443) (lf 118209782145171) (lf 118209782145171)) (lf 134152566751396) (lf 14967087323) (lf 8255135803)) (node (node (lf 10805829789) (lf 131954281152576) (lf 10805829789) (lf 10805829789)) (lf 35738356211743) (lf 141302345474209) (lf 3162395)) (node (lf 127004935774343) (lf 15369543813) (lf 136904835899561) (lf 3211609)))) (node (node (node (node (lf 1597575) (lf 3539301) (lf 1597575) (lf 1597575)) (lf 128104984289417) (lf 114362498449544) (lf 68727060930637)) (node (node (lf 113810124972175) (lf 86871887822876) (lf 113810124972175) (lf 113810124972175)) (lf 62126769446929) (lf 14027432081) (lf 2023651)) (node (node (lf 120407194820755) (lf 11274838056) (lf 120407194820755) (lf 120407194820755)) (lf 12819341499) (lf 15101305037) (lf 8255299647)) (node (node (lf 319523) (lf 123159664394326) (lf 319523) (lf 319523)) (lf 864796144030826654) (lf 130307497435301) (lf 3309867))) (node (node (node (lf 882795696314450053) (lf 3375473) (lf 882795696314450053) (lf 882795696314450053)) (lf 1925307) (lf 1679437) (lf 7584211047)) (node (node (lf 1543675923) (lf 138548935098396) (lf 1543675923) (lf 1543675923)) (lf 132503030800529) (lf 14698569875) (lf 2040053)) (node (node (lf 846764701413228684) (lf 123157382692916) (lf 846764701413228684) (lf 846764701413228684)) (lf 68723839311917) (lf 6510338079) (lf 1157563659344281824)) (node (node (lf 88255274378863047984037892) (lf 15301697636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557105825) (lf 128108608413863) (lf 3408193))) (node (node (node (lf 11208417415) (lf 3375485) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 5436465223) (lf 62129856716849)) (node (node (lf 10256777031044682629126) (lf 138549069316126) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12282388627) (lf 12617996332616565440534) (lf 1153058410315284712)) (node (node (lf 8191210140077751713934) (lf 15772074038) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 139101174472861) (lf 6510338141) (lf 3514795)) (node (node (lf 56628003282983) (lf 16644964464) (lf 56628003282983) (lf 56628003282983)) (lf 1728707) (lf 15638257893) (lf 3195211))) (node (node (node (lf 11342585993) (lf 9663963152) (lf 11342585993) (lf 11342585993)) (lf 16040452263) (lf 8781650092566125265038) (lf 9445818463007429755056)) (node (node (lf 118209782145159) (lf 15301640227) (lf 118209782145159) (lf 118209782145159)) (lf 34638307680295) (lf 14967070931) (lf 68726792364093)) (node (node (lf 12953329823) (lf 14362894422) (lf 12953329823) (lf 12953329823)) (lf 4362592287) (lf 1153045214564941984) (lf 3522847)) (node (lf 6715398561535624495238) (lf 12027664488512300269574) (lf 16175145129) (lf 3342681)))) (node (node (node (node (lf 1089541) (lf 3457383) (lf 1089541) (lf 1089541)) (lf 1044931881915957384) (lf 127557309071496) (lf 110016382146554406048989228)) (node (node (lf 26939175854089) (lf 98966515908636) (lf 26939175854089) (lf 26939175854089)) (lf 132503030849705) (lf 15101206673) (lf 2056403)) (node (node (lf 981886983952621714) (lf 125355600674856) (lf 981886983952621714) (lf 981886983952621714)) (lf 9224227824150620029082) (lf 123709890863261) (lf 210014103650366)) (node (node (lf 1368227) (lf 15772336214) (lf 1368227) (lf 1368227)) (lf 35738356260897) (lf 9003056068993060733092) (lf 3391797))) (node (node (node (lf 4764803079) (lf 3482023) (lf 4764803079) (lf 4764803079)) (lf 4094042157) (lf 6241755205) (lf 7584210991)) (node (node (lf 12013756563) (lf 98966650126366) (lf 12013756563) (lf 12013756563)) (lf 8855301943827497287824) (lf 16376283332) (lf 16980549813)) (node (node (lf 1302559) (lf 15772057652) (lf 1302559) (lf 1302559)) (lf 68723570810909) (lf 123710025195735) (lf 1157561459784024256)) (node (node (lf 99517145063557) (lf 138553766936676) (lf 99517145063557) (lf 99517145063557)) (lf 869299194305052832) (lf 9076843046387410583718) (lf 3522881))) (node (node (node (lf 1122313) (lf 3473789) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 7449731143) (lf 13577312604388730732592)) (node (node (lf 10671546503) (lf 12080930868) (lf 10671546503) (lf 10671546503)) (lf 11363464594523139899412) (lf 1108007568553951382) (lf 140754200477928)) (node (node (lf 53328528793629) (lf 12885450816) (lf 53328528793629) (lf 53328528793629)) (lf 7084401006900703232156) (lf 6510321697) (lf 3211535)) (node (lf 56628540203047) (lf 1679557) (lf 132506789404841) (lf 3178833))) (node (node (node (lf 112710479093893) (lf 100065222246416) (lf 112710479093893) (lf 112710479093893)) (lf 1450033) (lf 62128917192781) (lf 1007699)) (node (node (lf 1310870) (lf 1925155) (lf 1310870) (lf 1310870)) (lf 1396149973036711958) (lf 1810525) (lf 14020088513050138345532)) (node (node (lf 10805813393) (lf 15302418532) (lf 10805813393) (lf 10805813393)) (lf 4228309023) (lf 6913040483) (lf 3309861)) (node (lf 8486322024707295297670) (lf 15503909063) (lf 893035) (lf 3318163))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3514795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940888539839889416) (lf 127008023044231) (lf 1958123)) (node (node (lf 1171471) (lf 123154966773776) (lf 1171471) (lf 1171471)) (lf 35737416605737) (lf 15101206735) (lf 13651140117477859147826)) (node (node (lf 17044376608787) (lf 2031651) (lf 17044376608787) (lf 17044376608787)) (lf 855784546461073558) (lf 68725987057693) (lf 139104127525053)) (node (node (lf 12953329809) (lf 1925315) (lf 12953329809) (lf 12953329809)) (lf 106115691372703) (lf 107598678076773038304280644) (lf 3424553))) (node (node (node (lf 4630814725) (lf 3178861) (lf 4630814725) (lf 4630814725)) (lf 1417379) (lf 1925325) (lf 139104396091565)) (node (node (lf 82209907429036952849055752) (lf 117658213859356) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 97318390276241) (lf 6107619411) (lf 9224480056518695862450)) (node (node (lf 51131384602653) (lf 16644374568) (lf 51131384602653) (lf 51131384602653)) (lf 33539064504349) (lf 9298167940976811278492) (lf 141304224686305)) (node (node (lf 55528357437477) (lf 126458870415456) (lf 55528357437477) (lf 55528357437477)) (lf 1441187619047604256) (lf 56631493189671) (lf 3359031))) (node (node (node (lf 4765048839) (lf 3473779) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 15906513101) (lf 132507191861423)) (node (node (lf 1243008891726479364) (lf 117658348077086) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 3557187603) (lf 5839151175) (lf 16712130775)) (node (node (lf 88521357615255) (lf 12214362166) (lf 88521357615255) (lf 88521357615255)) (lf 103916399665309) (lf 122610245099679) (lf 3252619)) (node (node (lf 125906229436549) (lf 138553901154406) (lf 125906229436549) (lf 125906229436549)) (lf 1597507) (lf 57731273498665) (lf 3293509))) (node (node (node (lf 11342520455) (lf 3408255) (lf 11342520455) (lf 11342520455)) (lf 7449600047) (lf 16040730831) (lf 141303419314353)) (node (node (lf 14429905047) (lf 1597475) (lf 14429905047) (lf 14429905047)) (lf 103366241173668) (lf 2818144) (lf 8389615675)) (node (node (lf 53328528777233) (lf 126456722931776) (lf 53328528777233) (lf 53328528777233)) (lf 35738356244511) (lf 141302345490641) (lf 3277077)) (node (lf 127005338443943) (lf 15369609413) (lf 16175145189) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 1597573) (lf 1597573)) (lf 92919941079177) (lf 15638077637) (lf 68727060930661)) (node (node (lf 9961593105863934074886) (lf 131951059927056) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 35737416572945) (lf 123709085573265) (lf 2007251)) (node (node (lf 87421711769747) (lf 98967321215016) (lf 87421711769747) (lf 87421711769747)) (lf 1107989974220062870) (lf 123709890977949) (lf 9445872513899808129212)) (node (node (lf 8265006124671624773776) (lf 2031811) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 864796144299327662) (lf 130307766132933) (lf 3162411))) (node (node (node (lf 11074117765) (lf 3244399) (lf 11074117765) (lf 11074117765)) (lf 1532079) (lf 1794243) (lf 9298240007368015970476)) (node (node (lf 7674638256168252850316) (lf 15771861020) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030833297) (lf 1728659) (lf 7852564533)) (node (node (lf 121506840682651) (lf 12080144436) (lf 121506840682651) (lf 121506840682651)) (lf 35738221977629) (lf 53332690001951) (lf 141303956250817)) (node (node (lf 55528894341157) (lf 16644833376) (lf 55528894341157) (lf 55528894341157)) (lf 106115691323553) (lf 13208337187768711561254) (lf 3506487))) (node (node (node (lf 10134610055) (lf 3449251) (lf 10134610055) (lf 10134610055)) (lf 11611185293) (lf 14832738445) (lf 1076488969238724782)) (node (node (lf 47830836371463) (lf 15771877406) (lf 47830836371463) (lf 47830836371463)) (lf 12550840499) (lf 5839052823) (lf 16577650871)) (node (node (lf 8191075032088930599054) (lf 125356540198966) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 139101174472885) (lf 1008928926440472734) (lf 3350935)) (node (node (lf 8412526040113556504708) (lf 2031851) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 811075) (lf 1621357445551800360) (lf 3293511))) (node (node (node (lf 9731907717) (lf 3539327) (lf 9731907717) (lf 9731907717)) (lf 16040468655) (lf 13893165199) (lf 8892402629997261095088)) (node (node (lf 100615985488007) (lf 14362632278) (lf 100615985488007) (lf 100615985488007)) (lf 1098981675319574692) (lf 14832853203) (lf 16980599003)) (node (node (lf 106113677910173) (lf 16644571200) (lf 106113677910173) (lf 106113677910173)) (lf 4362592311) (lf 141302345375905) (lf 3391773)) (node (lf 100617059360903) (lf 1630279) (lf 15638241449) (lf 3227993)))) (node (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (lf 792726454291169416) (lf 1044949476048404616) (lf 68727060930605)) (node (node (lf 113811198828687) (lf 10469269532) (lf 113811198828687) (lf 113811198828687)) (lf 91880723694654925561987088) (lf 132506252353741) (lf 2023635)) (node (node (lf 981871590655615122) (lf 13087604776) (lf 981871590655615122) (lf 981871590655615122)) (lf 12685107355) (lf 16980386013) (lf 210014909087838)) (node (node (lf 417827) (lf 125358687682646) (lf 417827) (lf 417827)) (lf 860289795624386718) (lf 9003074085041039229124) (lf 3326251))) (node (node (node (lf 1105927) (lf 3408241) (lf 1105927) (lf 1105927)) (lf 1053944579064430754) (lf 5436448837) (lf 62129856897103)) (node (node (lf 1812111379) (lf 10603487262) (lf 1812111379) (lf 1812111379)) (lf 132504104607889) (lf 134155184259268) (lf 16712114357)) (node (node (lf 990879889489084556) (lf 125356405981236) (lf 990879889489084556) (lf 990879889489084556)) (lf 68723839311901) (lf 6376087639) (lf 1157563659344281792)) (node (node (lf 99517413531813) (lf 15772450916) (lf 99517413531813) (lf 99517413531813)) (lf 141300197728433) (lf 9076870068535266394310) (lf 3440961))) (node (node (node (lf 13355901063) (lf 3391869) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 6376005711) (lf 13577312605488510992464)) (node (node (lf 10671546515) (lf 11274616867) (lf 10671546515) (lf 10671546515)) (lf 1482805) (lf 118211661586583) (lf 1153058410315284712)) (node (node (lf 1318945) (lf 131953610063926) (lf 1318945) (lf 1318945)) (lf 103915996946589) (lf 53332690051153) (lf 3547567)) (node (node (lf 30239321546759) (lf 138554572243056) (lf 30239321546759) (lf 30239321546759)) (lf 1859779) (lf 128108608659625) (lf 3244363))) (node (node (node (lf 1187977) (lf 10939924496) (lf 1187977) (lf 1187977)) (lf 12819226767) (lf 1712209) (lf 1007733)) (node (node (lf 7896026205551422750854) (lf 15302156388) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34638307581975) (lf 14967070875) (lf 14020088513050675347548)) (node (node (lf 15100813471) (lf 15033172035) (lf 15100813471) (lf 15100813471)) (lf 4228341815) (lf 1153045214564843680) (lf 3178789)) (node (lf 8486322024707362447522) (lf 14430101703) (lf 16712016041) (lf 3391835)))) (node (node (node (node (lf 1409359877) (lf 3506535) (lf 1409359877) (lf 1409359877)) (lf 1044931881915941000) (lf 12175328519692063703106) (lf 110016824881924623630434348)) (node (node (lf 44533509398543) (lf 100066027552796) (lf 44533509398543) (lf 44533509398543)) (lf 106114751783057) (lf 16174948497) (lf 2056371)) (node (node (lf 1286173) (lf 126455112319016) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 139103322218653) (lf 1720442135247568958)) (node (node (lf 1466531) (lf 131955757547606) (lf 1466531) (lf 1466531)) (lf 11806208975238779502624) (lf 9003074083391570215076) (lf 3424565))) (node (node (node (lf 1543626759) (lf 3539313) (lf 1543626759) (lf 1543626759)) (lf 7315267629) (lf 7315497029) (lf 7449927759)) (node (node (lf 14161240211) (lf 100066161770526) (lf 14161240211) (lf 14161240211)) (lf 8855301943827363070096) (lf 134155184259268) (lf 2007269)) (node (node (lf 34636696870935) (lf 131953475846196) (lf 34636696870935) (lf 34636696870935)) (lf 68723570745373) (lf 123710025195679) (lf 3162371)) (node (node (lf 125906229469349) (lf 15435915366) (lf 125906229469349) (lf 125906229469349)) (lf 1153027620231151792) (lf 9076870068535266164902) (lf 3547567))) (node (node (node (lf 22541129293831) (lf 3506557) (lf 22541129293831) (lf 22541129293831)) (lf 4228259887) (lf 7449862223) (lf 141303419363565)) (node (node (lf 12282224791) (lf 12214255651) (lf 12282224791) (lf 12282224791)) (lf 11363716799950764785700) (lf 1108003719927611542) (lf 140754200461544)) (node (node (lf 35736342749201) (lf 13087801408) (lf 35736342749201) (lf 35736342749201)) (lf 9298023808194401697964) (lf 6510223393) (lf 3244303)) (node (lf 56628540137479) (lf 15369609413) (lf 16712016103) (lf 3211601))) (node (node (node (lf 918820095555379332) (lf 105562780467216) (lf 918820095555379332) (lf 918820095555379332)) (lf 35737416622121) (lf 53331750395921) (lf 1007667)) (node (node (lf 1228936) (lf 1335403) (lf 1228936) (lf 1228936)) (lf 1396146124410372118) (lf 68725987057755) (lf 114852565098911132447113276)) (node (node (lf 12953329821) (lf 15435874371) (lf 12953329821) (lf 12953329821)) (lf 4228243487) (lf 15504023779) (lf 3227943)) (node (lf 1384489) (lf 14430036103) (lf 909419) (lf 3375457))))) (node (node (node (node (node (lf 1106053) (lf 3539297) (lf 1106053) (lf 1106053)) (lf 10920940892388331929608) (lf 8486466157489704943750) (lf 1925347)) (node (node (lf 17043571204103) (lf 125353990062096) (lf 17043571204103) (lf 17043571204103)) (lf 26941055115281) (lf 16174948559) (lf 2023669)) (node (node (lf 32437673631771) (lf 2031779) (lf 32437673631771) (lf 32437673631771)) (lf 1107989974220161190) (lf 68725718491165) (lf 9445872513900345131228)) (node (node (lf 15100813457) (lf 16107044931) (lf 15100813457) (lf 15100813457)) (lf 106115691307167) (lf 107598678076773038304280612) (lf 3457321))) (node (node (node (lf 9463472261) (lf 3309933) (lf 9463472261) (lf 9463472261)) (lf 1532077) (lf 1695939) (lf 132507057627309)) (node (node (lf 6493974569610265067656) (lf 123155772080156) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030833321) (lf 6107586579) (lf 2007157)) (node (node (lf 33537050976269) (lf 138549740404776) (lf 33537050976269) (lf 33537050976269)) (lf 68723570860085) (lf 1826911) (lf 141304224686273)) (node (node (lf 29139809902597) (lf 15033262176) (lf 29139809902597) (lf 29139809902597)) (lf 1441187618913386528) (lf 13208364209916567371846) (lf 3408183))) (node (node (node (lf 10134560903) (lf 3506547) (lf 10134560903) (lf 10134560903)) (lf 11879686285) (lf 14832738501) (lf 131407143362735)) (node (node (lf 1237015) (lf 123155906297886) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 5839151127) (lf 16712130743)) (node (node (lf 105014166282391) (lf 13087719478) (lf 105014166282391) (lf 105014166282391)) (lf 139100906021045) (lf 122609976598687) (lf 3260675)) (node (node (lf 6641602578041397330052) (lf 16107044971) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 565315) (lf 62129454243881) (lf 3342661))) (node (node (node (lf 1122439) (lf 3441023) (lf 1122439) (lf 1122439)) (lf 7449468943) (lf 14027448463) (lf 141303419117745)) (node (node (lf 100615985488019) (lf 1335363) (lf 100615985488019) (lf 100615985488019)) (lf 1098981675319574692) (lf 6376104027) (lf 1007707)) (node (node (lf 53330676293661) (lf 12885778496) (lf 53330676293661) (lf 53330676293661)) (lf 4362592315) (lf 141302345490593) (lf 3211543)) (node (lf 100616656707719) (lf 13758931077) (lf 132506789388457) (lf 3539287)))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 1204359) (lf 1204359)) (lf 97318121808009) (lf 15637979273) (lf 62129722662989)) (node (node (lf 113809185431687) (lf 16644177936) (lf 113809185431687) (lf 113809185431687)) (lf 62126769446953) (lf 15101206733) (lf 2007219)) (node (node (lf 102815008792731) (lf 100066832859176) (lf 102815008792731) (lf 102815008792731)) (lf 9076653868811560468630) (lf 16980353243) (lf 9335178535360133824700)) (node (node (lf 1335331) (lf 16912449603) (lf 1335331) (lf 1335331)) (lf 864796144299327646) (lf 130307766132901) (lf 3195179))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (lf 1925295) (lf 1925339) (lf 9298226494919463764140)) (node (node (lf 7674638256168252850312) (lf 131951865233436) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751733905) (lf 14698602707) (lf 16980582645)) (node (node (lf 121508719730843) (lf 13087703092) (lf 121508719730843) (lf 121508719730843)) (lf 68723839311925) (lf 6510338127) (lf 141303956119745)) (node (node (lf 55528894275589) (lf 138553498501216) (lf 55528894275589) (lf 55528894275589)) (lf 141300197744817) (lf 13208364209916567142438) (lf 3522871))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (lf 15906218149) (lf 15906480269) (lf 1974385)) (node (node (lf 47832447049751) (lf 131951999451166) (lf 47832447049751) (lf 47832447049751)) (lf 12148170899) (lf 52232641470535) (lf 141303956300009)) (node (node (lf 8191210140627843104918) (lf 126456051843126) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557073053) (lf 1004422578034032798) (lf 3416479)) (node (node (lf 1368103) (lf 16912449643) (lf 1368103) (lf 1368103)) (lf 1614019) (lf 1621357445551783976) (lf 3342663))) (node (node (node (lf 11342520453) (lf 85771570872336) (lf 11342520453) (lf 11342520453)) (lf 12819226791) (lf 16040845519) (lf 9445818464107209818288)) (node (node (lf 118208171532423) (lf 15033172003) (lf 118208171532423) (lf 118208171532423)) (lf 134153036538020) (lf 16846135515) (lf 16980598971)) (node (node (lf 123705863954589) (lf 138551351017536) (lf 123705863954589) (lf 123705863954589)) (lf 35738356146207) (lf 1153045214564942032) (lf 3359007)) (node (lf 127005875364007) (lf 56630687948871) (lf 16712081641) (lf 3277145)))) (node (node (node (node (lf 1597587) (lf 3408231) (lf 1597587) (lf 1597587)) (lf 1044931881915957412) (lf 127556637982856) (lf 68726792429645)) (node (node (lf 927837190414786694) (lf 10940022812) (lf 927837190414786694) (lf 927837190414786694)) (lf 91882494649641645491191824) (lf 123709085556881) (lf 2023603)) (node (node (lf 981886983952629915) (lf 117659019165736) (lf 981886983952629915) (lf 981886983952629915)) (lf 12819325083) (lf 15101304989) (lf 210014909087806)) (node (node (lf 811043) (lf 126458199326806) (lf 811043) (lf 811043)) (lf 1581121) (lf 9003074085041039229092) (lf 3178801))) (node (node (node (lf 1543577607) (lf 3441009) (lf 1543577607) (lf 1543577607)) (lf 1417261) (lf 6241787981) (lf 62129856897071)) (node (node (lf 10403111059) (lf 10940039198) (lf 10403111059) (lf 10403111059)) (lf 8855301943827497320616) (lf 14765670596) (lf 16980549861)) (node (node (lf 990895282853224602) (lf 126455917625396) (lf 990895282853224602) (lf 990895282853224602)) (lf 33538661785629) (lf 6376054863) (lf 1157563659344150720)) (node (node (lf 95119098552453) (lf 131956697071716) (lf 95119098552453) (lf 95119098552453)) (lf 141300197728417) (lf 9076870068535266394278) (lf 3473729))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (lf 8707709976289488437388) (lf 7449747535) (lf 13577312605488510992432)) (node (node (lf 12282159251) (lf 11275624488) (lf 12282159251) (lf 12282159251)) (lf 33538661834789) (lf 1108007568553951430) (lf 140754200477940)) (node (node (lf 18144022470673) (lf 16644489270) (lf 18144022470673) (lf 18144022470673)) (lf 139100905971885) (lf 53332690051105) (lf 3383707)) (node (node (lf 56628540153895) (lf 16913465468) (lf 56628540153895) (lf 56628540153895)) (lf 1613893) (lf 136905372803303) (lf 3293515))) (node (node (node (lf 1384585) (lf 92368640737296) (lf 1384585) (lf 1384585)) (lf 16040583343) (lf 62128917192783) (lf 958515)) (node (node (lf 10805764233) (lf 15435874339) (lf 10805764233) (lf 10805764233)) (lf 11437260579116744491030) (lf 14698569883) (lf 14020088513050675347516)) (node (node (lf 106113677910161) (lf 15033983072) (lf 106113677910161) (lf 106113677910161)) (lf 4228341791) (lf 1153045214430625952) (lf 3195173)) (node (lf 8486285992611741450374) (lf 15503843527) (lf 9150666052579048063144) (lf 3440987)))) (node (node (node (node (lf 4630585349) (lf 3539303) (lf 4630585349) (lf 4630585349)) (lf 385069) (lf 1695949) (lf 139104396091621)) (node (node (lf 44531361882121) (lf 105563585773596) (lf 44531361882121) (lf 44531361882121)) (lf 132504104607919) (lf 132506252353681) (lf 1859795)) (node (node (lf 33537051025429) (lf 11275165736) (lf 33537051025429) (lf 33537051025429)) (lf 35738222026805) (lf 16980353229) (lf 141304224751857)) (node (node (lf 1859747) (lf 16644751446) (lf 1859747) (lf 1859747)) (lf 1441187619047702576) (lf 9003074085041038983332) (lf 3473717))) (node (node (node (lf 4764852231) (lf 3359091) (lf 4764852231) (lf 4764852231)) (lf 7315234853) (lf 7315628109) (lf 7449927727)) (node (node (lf 945853788618670227) (lf 105563719991326) (lf 945853788618670227) (lf 945853788618670227)) (lf 1466419) (lf 16376365252) (lf 16443547829)) (node (node (lf 86441664369572614550798358) (lf 16644472884) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557187765) (lf 123710025162959) (lf 3187075)) (node (node (lf 125905424130181) (lf 15772467302) (lf 125905424130181) (lf 125905424130181)) (lf 1153027620231151776) (lf 9076870067985174806694) (lf 3178821))) (node (node (node (lf 22541129293829) (lf 3539325) (lf 22541129293829) (lf 22541129293829)) (lf 7449485359) (lf 7449731087) (lf 141303419347177)) (node (node (lf 14429708439) (lf 12215148598) (lf 14429708439) (lf 14429708439)) (lf 11363716799950764785684) (lf 1108007568553853078) (lf 2056315)) (node (node (lf 53328528793617) (lf 117660629778496) (lf 53328528793617) (lf 53328528793617)) (lf 9298023808194401632412) (lf 12986944728738600452128) (lf 3293455)) (node (lf 88858040197222780681601030) (lf 1876165) (lf 136904835915945) (lf 3359063))) (node (node (node (lf 918828891648401540) (lf 9664225296) (lf 918828891648401540) (lf 918828891648401540)) (lf 26941189333009) (lf 62128917192721) (lf 811091)) (node (node (lf 10738647176) (lf 1925283) (lf 10738647176) (lf 10738647176)) (lf 1396149973036613654) (lf 68725718605853) (lf 14020088509751603462204)) (node (node (lf 15100813469) (lf 15436636262) (lf 15100813469) (lf 15100813469)) (lf 106115691405495) (lf 8634112179769926238370) (lf 3309863)) (node (lf 26940786663461) (lf 15503777927) (lf 876643) (lf 3408225))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27660ac836b0741 0xcb438785231161 0x1a5c18649db863a 0x1a3c1774305860a) (w 0xb2c18442e585ca 0x27763708718861b 0x19ec38c49df86f6 0x202e42b880a93c3)) (q (w 0x1a2438649e3906a 0xd2c174470d8e22 0x1f7e43187de8e23 0x277a4f2c8630f49) (w 0x215c42a49e78a66 0x167a4f5c7ff13d3 0xbe22ccc5990d16 0x6cc110837903a2))) (q (q (w 0x1cfc3a287750f22 0x167e002873d0e86 0x2aa4f6c6330e2d 0x23e2188083011e) (w 0x4d409c83150235 0x1c6433e82fa93df 0x1d4c43387ad13e3 0x1d463f087e50ea2)) (q (w 0x1d4e2a1853d0861 0x12de25f868d096d 0x1c1c25fc69b0971 0xb0417d49f38d72) (w 0x218c43049f5819e 0x1c644fcc85313ef 0x1b8429c89fb8df2 0x35406d801893fb)))) (q (q (q (w 0x136434a84de93ff 0x137e29f83f509b3 0x20d2500c3e10975 0x195437a8a0393d2) (w 0x1d5c430871a940b 0x1c8c3908960940f 0x26bc397896e9413 0x5d407f4a099412)) (q (w 0xe041c382349417 0xe1e0b980fe8703 0x1db2506c57b0b4d 0x281c3d8476d90ae) (w 0x25b2507c39d140f 0x28464d688d102f2 0x1b6a509c8570f65 0x1f4a36dc6dd0d0e))) (q (q (w 0x10743ad86dd90a2 0x6240b988c68eb7 0x285e24c856e942b 0x286643088630ff9) (w 0x20fe3ab883f0d09 0x1acc50dc6c30db1 0x1b4a50fc5dd143b 0x1acc3694a218d5e)) (q (w 0x1d5c43087189447 0x21343ce4a258f62 0x289e1fe80588f3b 0x1b6a514c9e50f31) (w 0x243c4ab8a2b8bea 0x28be2f68594945b 0x1ee4401c8051005 0x28ce509879a9463))))) (q (q (q (q (w 0x137251ac8030abd 0x1b8438a4a3787f6 0x28ee00e82e09473 0x12d251ec6af0dad) (w 0x1b0425c4a3f87b6 0x6f44da82349483 0x1362521c199036a 0xdb438c4a4587fa)) (q (w 0x1ec2524c6e1148f 0x1ec41d24a4b90c6 0x224a526c8610eae 0x218c4294a4f82fa) (w 0x294e4f287b094a3 0x157a52ac5ef0db5 0x1a5c1744a578a56 0x1d9e3b380d294b3))) (q (q (w 0x12da52dc2a30469 0xac41e14a5d87b6 0x29860b5814c94bf 0x15da531c7a505f1) (w 0x19dc16d4a658932 0x218c41942db85c6 0x2502533c81505c7 0x1b62534c6b50d5e)) (q (w 0x29b62fa8a6b8d8e 0x294c1d24a6f94d2 0x1e4c3fd87d694e3 0x1b5a539c221083a) (w 0x1b1c36b4a758d8a 0x29e616782e894ef 0x6253dc5f50db1 0xd841844a7d87fa)))) (q (q (q (w 0x8843a6879494ff 0x1b6434684dc8f2b 0x12e2540c6c507fa 0x1a042c44a838952) (w 0xd6435d870a950b 0x2a263778234950f 0x2a2e2af8a1913bd 0x1c6a546c16b01f1)) (q (w 0x1ae425c4a8f8c66 0x22e2549c5231523 0x110420c4a9582d6 0x90c11a4a97882e) (w 0x2a6e42b879a9533 0x2636483898d0031 0x137254ec68d0e15 0xd641744a9f87fa))) (q (q (w 0x292e52588609543 0xe9a551ca4d0e35 0x6244954aa59466 0xf4453e4aa79266) (w 0x264c0c4895e94fb 0x5fc0b588c69553 0x6640cd82189557 0x2abe305870c955b)) (q (w 0x2052558c17f01f1 0x2ad64048ab390c6 0xc2a55bc6e70e31 0x1c6255cc6950d46) (w 0x1bb427c4abb8cfa 0x1e4e3c98220957b 0x1c5c171c2e310c1 0x2b0652689ec957f)))))) (q (q (q (q (q (w 0x62561c17d0201 0x36445bc8b71186 0x2312461c0df01c6 0x230c476897313fe) (w 0x237c366830a93ff 0x2a82562c19b033a 0x86a550c2cb0d76 0xf0a563c5f30562)) (q (w 0xe82564c17d06a6 0x1e7442c4acb94a6 0x2b3e4268858959b 0xb6c568cacd0df1) (w 0x2b561b683a095a7 0xb7c3cd874f0f66 0x141437c4ad78582 0x13be27786a495b3))) (q (q (w 0x220a56dc52114b9 0x1d407c4add851a 0x2b8637086f895bf 0x1be2571c1650abd) (w 0xfac25d4ae589f6 0x2ba64fc86f695cf 0xdac4ec8a5305ed 0x1d5c43089e685ef)) (q (w 0xe842ad86f895d7 0x1e9443187b110a6 0xcbc370836d05f2 0x1b844fd4aed8d56) (w 0x2bbe1b682f893f7 0x1b62578c7b10741 0x2b2c17c4af38d66 0x2bde1608af586da)))) (q (q (q (w 0x284c42a4af9865a 0x1e0a57dc3a11427 0x80c57ec79b10ae 0x6a414785c905ba) (w 0x1e1442687b495ff 0x2c0e224862c9603 0x1c0635287010971 0x166a582c5b31439)) (q (w 0x1d5442f4b0787be 0x2b4416e4b098df2 0x2b46355833b0a0a 0x190420e86dd1055) (w 0x20ae0d082028dbb 0xe9a3f0c84d0fc1 0xdcc1d24b0b865a 0x21343d44b0d82c2))) (q (q (w 0x1c6417c87a990ce 0x1e444258742961f 0x93c3164b11800a 0x8d2589c5950b36) (w 0x21343c24b1586ae 0x2c561a38b148f0b 0x2c5e3a788550df1 0x161a58cc2c105b9)) (q (w 0xb2c1754b1b8cf2 0x1d5e3ab8a62963b 0xbe2314c6290b29 0xb0417c4a638d02) (w 0x2c860d48588963f 0x5440a683170719 0x1d2e3a6874a871b 0x2c0a3a6c2cf017d))))) (q (q (q (q (w 0x8742cd82490cc2 0x8d2330c1bd0b2e 0xbac17483890496 0x1f92581c2cb061a) (w 0x6a410147e5900a 0x8d2592c5c91647 0x1b8437a4b2785a2 0x2cae1b68b1e9653)) (q (w 0x2c3a596c36d161d 0x2cbe370853306f6 0x1be2598c8530df1 0x28cc1d04b3395f6) (w 0x19a259bc2df166b 0x19a431786710492 0x2cee50986f69673 0x2cf619786ab074e))) (q (q (w 0x1bda59fc6150ded 0x183459e46518ca2 0xd3c1c04b3d851e 0x2d060b683c30782) (w 0x1d0e3a287430009 0xef23a2c6b10b29 0x18ba5a1c26f04d2 0x2d163358671088a)) (q (w 0x2d1e29585331189 0x1bd25a4c60b0cd9 0x2c9c1844b4b887a 0xb9a593c19b03de) (w 0x1d543c54b4d8596 0x2d3e3aa87ae8f17 0xd8438b4b5185f2 0x1d563aa87a296a7)))) (q (q (q (w 0x882588cb110441 0x19e42c247918f22 0x1f563ea841c96ab 0x8d25abc33f0469) (w 0x1bfa1a2c355068a 0x20ec41c43559426 0x2c925acc8011073 0x202c3c14b5b851e)) (q (w 0x2d7e12582e896bb 0x2bd25b0c67d148d 0x1cf40024b63863a 0x4340a7473d8e7e) (w 0x1e1e41d87868e7f 0x2b825b2c3350741 0x2d9e3d9874f10aa 0xdac17f4b6995aa))) (q (q (w 0x2db616082fc96d7 0x166a5b7c4fb0971 0x2c243dd4b7187d6 0xdb433b8b329613) (w 0xc22599c6e115ea 0x43409b4b738d1e 0x2dde33e86f896eb 0x1d3c3cd885505be)) (q (w 0x1dae427876a8e9f 0x245a3cdc3eb096d 0x43405f48558a56 0x1bee37086fa96f3) (w 0x1e025bdc06b0151 0x1e963d28b7d90c6 0x2cba5bfc5230971 0x2cd416e4b818582))))))) (q (q (q (q (q (q (w 0x2e1630686f49707 0xd725c3c4a909b5 0x1dc080435d862a 0x2e2e14683a69713) (w 0x2d5a5c6c6b50db1 0x92c1af4b578692 0x1c541718656971f 0x28a651482de9723)) (q (w 0xe945c9ca5305fd 0x2e5e1eb84b6972b 0x12ea5ccc78b0405 0x218c4044b9b8952) (w 0x2e7e0b58b88973b 0x2e8629c83730e31 0x161a5d1c0dd0611 0x20341708ba58d02))) (q (q (w 0x21643de884d0f46 0x2afc32b47a390be 0xefc14e8b56957f 0x163c1734ba78782) (w 0x1b5c34886970e12 0xb9a2c7c6b50db6 0x924384869d0486 0x2eae31987149753)) (q (w 0x2eb6083810914e5 0x1962430cb9d10c1 0x2ebe38a8b9d85c6 0x1b5a5d8c84d10cd) (w 0x2ed63978bb38d66 0x20325dbc72f14e9 0x2ee637b8acf959e 0xba25ddc53f09ad)))) (q (q (q (w 0x14ec26b4bbd8596 0x19e437a4bbf895e 0xd344e88b569783 0xd041a782349787) (w 0x1bdc52888148683 0x1aa42bd860d0b52 0x15402b830a869f 0x2f160d082e494a3)) (q (w 0x29ca5e3c46b0c95 0x7225e4c63d0c7e 0x177436c4bcb8062 0x195c4268836979b) (w 0x9bc0fb48379032 0x1a8c55c8309179f 0xde429a8a7297a3 0x115421c861506ea))) (q (q (w 0x196432b87170e2a 0x218c426883310ce 0x75c2d788151032 0x16a222ac6330dc2) (w 0x3fa41bc60d106e 0x29445e74bd38092 0x39426e830b0612 0x1b84319834e94a3)) (q (w 0x15ec3198836869f 0x40401482ea906f 0x2f5629c89de979f 0x1f8c180868309a5) (w 0x19f41804bd78f56 0x20ec43387ab0e3a 0x2f6640c881b109a 0x169a5edc9e30cad))))) (q (q (q (q (w 0xe0c1a04bdd8c66 0x169a5efc3c10786 0x14e45eb4be18cf2 0xc025ebc37b019e) (w 0x16a43de86810f5e 0x14e45ea8bd910da 0x15da3d7c37b019e 0x2f8e28c8bd9891e)) (q (w 0x161a406c84d1019 0x18640d286fd159e 0x17bc4e446fd8d52 0x2f9e305870897cb) (w 0x2eba5d8cbb11031 0x1d4c45d4baf8dc2 0xe023a9c92f1276 0x2fa61df83c30556))) (q (q (w 0x15d240dc83b1035 0xcf437e4beb8916 0x2fb60728ac48dfb 0x14342b94a5194a2) (w 0x2df440a4bef8a76 0x2df60388100902b 0x2c425f8c0891759 0x41c08280870112)) (q (w 0x21e0ab813f0286 0x234a082c60d0ded 0xc2a083c9a10a72 0x203a5f9c4dd0b66) (w 0x1ac436c480f9076 0x2fd636185d11077 0x2fde39585d70db5 0xbac1748313171d)))) (q (q (q (w 0x2fe613483c0971f 0x2fee1a48b570702 0xefc1e182a90701 0xa74048827897fb) (w 0xd245ab8bfb0702 0xaac11a409197fa 0xefc1e1837f0706 0x7be0f7830697f7)) (q (w 0xb925ffc37f0469 0x187c3844c018052 0x301631985a89807 0x16ea54cc26b1531) (w 0xb3454c4c078096 0xbbe1e182e905de 0x302634586a105d5 0x12605c6c11735))) (q (q (w 0xd841df474b8e96 0xa7c5ab4c0d863a 0xf041c18b56981f 0xa444474c118786) (w 0x1ebe31987ae9827 0x30564aa80cf119d 0x27f260bc3130721 0x8b41af4c1986e6)) (q (w 0x1afc0e282ea9837 0x307e23a8574983b 0xb2c186826f0615 0x283e3198a0e9843) (w 0x7ba611c57b0b51 0x308460b4c258d96 0xffc20c4c17861a 0x2d7e5af82ea984f)))))) (q (q (q (q (q (w 0x30a6004800701e9 0x30ae43587e509a5 0x18aa616c28f141d 0x1c2c2c7824f0a32) (w 0x1a5c17386910e12 0x283a617c6b50dae 0xc12618c53906e6 0x30d60e78c3386c2)) (q (w 0x22325e2c31d1789 0x40261bc28f051a 0x1ef43dd4c398ad6 0x30ee43683a30f77) (w 0x4e261ec3730745 0x2c0c60b4c3f805a 0x310616582e91842 0xbac25d83df0391))) (q (q (w 0x1ad43978a769887 0x224414889d4988b 0x12642ec8418988f 0x5e41c083c09893) (w 0x313602983069897 0x2062627cbb10e35 0xbc45f64819909a 0xd441a1823497db)) (q (w 0x314e01584ba98a3 0x315634a86870202 0x315e30683550745 0x316643e829112d5) (w 0xdcc3708c3b1741 0x1dce3de877298b7 0x3ea3decae913b9 0xffc6244ae981ba)))) (q (q (q (w 0x31763708ba09893 0x317e4ac83351139 0x31864e283351155 0x189430f8bcb05d5) (w 0x12e425b89f30d46 0x164c3154bcb8a2a 0x1a8c22482eb16be 0x145425c84b713e6)) (q (w 0x31741b98a4c8b27 0x164c30189f2949b 0x25622c9cbcb0a2a 0x2fea5e5c8d3019e) (w 0xf0a607cc11181e 0x1c22608c3490556 0xba4177869d0c06 0x3d2177c34d077e))) (q (q (w 0x722631c2cb059e 0x31960cc802d049a 0x7d20fcc19b03f1 0x181432641f58336) (w 0x192630286488c9b 0x15fa203c3d1080d 0x66c0f9457f87aa 0x7ee0cd81fa83e7)) (q (w 0x192a0fbc19b03ed 0x180c315464b8c0a 0x18b6301862c8c57 0x722317c6030c5d) (w 0x6640e341c98332 0x72e0cc81ca838f 0xc320e6c1990399 0x1b145114c678d8e))))) (q (q (q (q (w 0x2c7635a8b1c98d3 0x2a62635c6c515e5 0x18145e34a998332 0x31b63958a54978f) (w 0x186a30ec5fb0c39 0x64c0ef461b8bf6 0xfce1e483f283bf 0xf620d8c1910361)) (q (w 0x17f432043d9878e 0x6ce0c881b28c83 0x2e8a583c6bd160d 0x1af45b84ba38d8e) (w 0x2dce3638b7296e3 0x12ea637c6c31799 0x33c5b54c718d82 0x2ea61ab8ba896d7))) (q (q (w 0x1e8a593c6cb164d 0x5dc5fe47a38d5a 0x20de2e1883697fb 0x2f421a7c5c3069d) (w 0x1ae44ed4bd18d2a 0x1c0635c870093b7 0x2f2262bc6a918ad 0x5dc0484bc98bfa)) (q (w 0x2c0e6108b028123 0x2942330c6b50cc1 0x4c0474a5185e2 0x11562e38454811f) (w 0x122cfc1910b3d 0x1d0400247498e92 0x163a380048e83 0x8823a3c78d0441)))) (q (q (q (w 0x1f4420e42218f1e 0x1e3e3e9841c8f1b 0x10723e8c7d70839 0x1fd4274441d8fb2) (w 0x1f5e3fc84e88fa7 0x1a12274c7f709d1 0x210c34247d99082 0x1fde42486848feb)) (q (w 0x1a123fcc8470d09 0x218c3b74685908a 0x1f4e42b87d28edf 0x1fd23ecc8570fb1) (w 0x20143b047f5909a 0x1dc640287708ec3 0x20a23ebc8050fad 0x213c3a34805909e))) (q (q (w 0x1e36427878c8e8f 0x1d023bbc8510eed 0x2144110474190a2 0x1e3e428878e8443) (w 0x1df23bcc84b0ef1 0x212c3e0477d9096 0x1f2e42587ca8f83 0x208a3f6c84b0fd9)) (q (w 0x20bc3e14823905e 0x1641780048f87 0x1f123afc7fb0ebd 0x1fec3e647c58ff6) (w 0x1fc63fd87f08f9b 0x1f423a4c7fb0e91 0x261400c47d18ff6 0x109e21380188ff7)))))))) (q (q (q (q (q (q (q (w 0x621e9c3d30031 0x239400c43cf879e 0x20be4c180189053 0x621e2c3c50031) (w 0xf5400c43d187a2 0x1086210801887ab 0x62216c42d0031 0x25ec00c4841922a)) (q (w 0x21164ae80189087 0x62423c9910031 0x25cc00c48499312 0x21364a380189097) (w 0x62427c97f0031 0x24bc00c485192ee 0x218e440801890af 0x10c200cc8a30031))) (q (q (w 0x23a42184017802e 0x3600684309103 0x2202009c0130861 0x23fc3fd443191fe) (w 0x15fe0cf857e8ff7 0x20ba414c18f1051 0x239c1e2482f91fa 0xf560cf83d4878b)) (q (w 0x2102440c6b51779 0x23d4421484191ae 0x211647188449087 0x2122423c90b108d) (w 0x23b442548499206 0x213646f884c9097 0x2142427c8f9109d 0x236c42b485191e2)))) (q (q (q (w 0x218e43a886290af 0x2ea200cc8970031 0x2c9c18248758d76 0x228e3568afe912f) (w 0x2942330c5eb0cc1 0x1c04748df8d9a 0x27d4529839c811f 0x6a42c5439d86d6)) (q (w 0x6a454282dc91c7 0x23a60338c4891cb 0x12dc25683e107a5 0x23f635c85150972) (w 0x2456196832f1165 0x24be16282c31621 0xbac5af80290391 0x2a6c40588e4928f))) (q (q (w 0x5c4c648e58d5a 0x25764e6800d0026 0x19e43d9880b0b0d 0x6a43068b3d074e) (w 0xf3a4b9c5c90d5a 0x26324bbc0e101ae 0xb724bdc0e101ae 0x21643aa880d174a)) (q (w 0x172430686f710be 0xbea4bfc6ab0352 0x4124c1c36b019e 0x2d3c17d41058d52) (w 0xdec5ea886d130b 0xd7a4c4c0cf0582 0xbac2cb82cd0c46 0x6f435f8c0905ca))))) (q (q (q (q (w 0x94c38549918bce 0x112434d8a518c56 0x41409186f4950b 0x21943b989e9027e) (w 0x14e41bd8bd510da 0x12ea57fc60d0dc2 0x10f45394b2787ae 0x161c2c485fb047a)) (q (w 0x24f43198936967b 0x2ea61608982974b 0x3844bb83d1082d 0x6ec1754c4981ae) (w 0x1aec63ac2cb18e7 0xcbc19a889a98ef 0x2946528870698f3 0x290463dc4ad079d))) (q (q (w 0x1aa457f4c7d896e 0x4fc5f8814295ff 0xe72045c1430116 0x28a44fa439d865a) (w 0x35c42b4a298582 0x7a42db4bf181c2 0x1e7c407858698ff 0x17244bf82dd0cf2)) (q (w 0x320630681a90d5a 0x2ffa552caa505b9 0xf0c1df829d0552 0x2ffe1c183c08553) (w 0x25ca641c4fb0abd 0x32024b9c28f065e 0xbea4bfc97f0cfa 0x1efc1ec4c81857e)))) (q (q (q (w 0x161c2c2878d0356 0x19e4371850108ee 0x20e408286ff0cb6 0x1ecc3db880b13d2) (w 0x183435485c9074e 0x319409c41ab851e 0x2f042c34c8585ca 0x2f06354880b13d2)) (q (w 0x112c643c24f0c55 0x1a5c384870b05ce 0x9245444c898d22 0x2eca544c70d0e16) (w 0x7645884c8b8d8a 0x1aec1774c8d83a6 0x323e0e7820285df 0xeea648c2cd05d1))) (q (q (w 0x75c2d44c9386c2 0x2ada64ac57b0c66 0x11ec20e4c978a52 0x183c32a4c9988ee) (w 0x32760eb8c229937 0x195a64fc28f074d 0x80a650c5fb0bfa 0x2fa651c1930322)) (q (w 0xbea652c4b101d2 0x17244dc4ca78592 0x32ae12181c89953 0x1c6a656c1d70b59) (w 0x256a657c37b0a66 0xfe42094cb186da 0x2dfe35d8b7e9967 0x257265ac51f147d)))))) (q (q (q (q (q (w 0x136c65bc5470a8a 0x32d436680f11973 0x15ec5ee4cbb8952 0x32f633e82f897bb) (w 0x1c620eac1d505f9 0x161c4794cbf86ee 0x2912660c191032e 0x1dcc09f4a4581de)) (q (w 0x2d3c4fb89f09987 0x157c662c8070ffa 0x33263068584998f 0xf1c1e68979131e) (w 0x180437b89ce9997 0x1b840824ccd8bf6 0x334639983c2999f 0x1362669c4a91481))) (q (q (w 0x1b9437c4cd58a8e 0xf8420d4cd78652 0x336e3608a0099b3 0x2ca6354860d1651) (w 0x3be07480ef1319 0x17ec3c688250c39 0xa5c3a387968c3b 0xf643a587c6852f)) (q (w 0x20961e380230f8f 0xbe266ec5ff0b0d 0x6441024cdf84ba 0x10c2d64ce18326) (w 0x97c12d8c228087 0x1aec1a68bbc99c7 0x10e020804299cb 0x1612673c43507b1)))) (q (q (q (w 0x2340a14ce98af6 0x18042fe871499d7 0x33be374871899db 0xe82678c3fb0b69) (w 0x17ec66e4cf3863a 0x186411d86f699bb 0x33de5aa86f699eb 0x72267cc031079d)) (q (w 0x841024cfb8c4a 0x33fe2548a3699fb 0x2f0e1a6890b1785 0x33e2680c3610e31) (w 0x149c26c4cf98332 0x1ba438b4d0387da 0x12ec22385249a0b 0x342600b83d09a0f))) (q (q (w 0x212a418c8310c81 0x266c00b800d0026 0xe9458082069a17 0xb3c5af8c429a1b) (w 0x1372687ccdb0d82 0x3ce36683fd01e6 0xe82688c7bb0741 0x34561908d13944a)) (q (w 0x327268bc7b50741 0x1dc40a14d19989e 0x3bc65b84d89a37 0x27dc5b082fa9a3b) (w 0xe943d88b6193ca 0x348640a82069a3f 0x10d437a8acf0b09 0x16b2691c6a90c2e))))) (q (q (q (q (w 0x15ec2e28c9d08b6 0xfec20c445b83ae 0x349e1f684d89a4b 0x2572692c5d91a49) (w 0x2b82694c4870922 0x1bbc3844afb95f6 0x34b629988d29a57 0x33e260bcc171101)) (q (w 0x2d3c40f4d2f8026 0x2cee59d83a09a63 0x34ce29785290fa1 0x34d629785290fa9) (w 0x1c6a3abc7570f01 0x34842d64d3790da 0x34862e2857b03ae 0x2445d3827716ad))) (q (q (w 0x8d2048c17717fa 0xb9a0bbc2ab053e 0xf0a13bc19d0332 0xff46844ba78302) (w 0x4c42443fd87ea 0xbea5fec9c9002e 0x157a684c7b113ca 0x34e632d8b5996b2)) (q (w 0x34ee1b5853316c1 0xe9a69ec4a919b5 0xd56199861506aa 0x34fe1fa854709ad) (w 0x12825b0c36d16c1 0x15fa250c419152e 0xac208457f8c0e 0xdb468f4d418832)))) (q (q (q (w 0xdcc2998aa29a3f 0x35160eb8b949a87 0x20aa6a3c1d71a19 0x2b145e8482b8f0a) (w 0x2b0226ac2f109aa 0xc745f34ac18dc2 0x308c0ff8656958b 0xf4a5f3c8390b0e)) (q (w 0x11d42af4d498962 0x32065a78c809a97 0xba20f7c38b03dd 0x1ce436b4d4d868a) (w 0x35461b98aa29a9f 0x354e1d288190f69 0x2e3250cca1913b9 0x1c8c36b4d558d8e))) (q (q (w 0x3566232864a9aaf 0xfca6adcce30749 0x76c17c4d5d808a 0x114c2d34d5f86d2) (w 0xcbc37b445388ae 0x358e1ef81c89ac3 0x17bc6b2c72d0db5 0x2bc01380829acf)) (q (w 0x11f42af4027815a 0x2c604180b0815b 0x150c6b4c4850ae9 0x18cc3708a049ad7) (w 0x53413a80969adb 0x10a429e8097829e 0x35be3ec8864829b 0x2e4631986e11721))))))) (q (q (q (q (q (q (w 0x4126b8c7211479 0xe4a6b9c86513d2 0x2bfa1c7c38f045a 0x1acc25d4393819e) (w 0x18343708abe95ff 0x35406d8840957f 0x35de3638d709aeb 0x1c1a6bcc515096d)) (q (w 0x5dc5ff4d7b8c3e 0x2fee5fd834318a2 0x2b925ffc0e501f5 0x1246034ae5863a) (w 0x27ae4f5855e980f 0x35f6185804901f9 0x21926bfc0e509b5 0x27ea58bc6e1162e))) (q (q (w 0x2fea4fdc5050676 0x1ac0804bfb8e4e 0x355e3578d569b03 0x360e357871f0dad) (w 0x137261ec2931879 0x21026c2c0e51572 0x11fc32d4d878096 0x362e03383d29b13)) (q (w 0x3fa6c6c5e91075 0x363e031817101b6 0x36461b98533151d 0x16c6c9c0c701f9) (w 0xc42c881c89b2b 0x366607180fc9b2f 0x40237fcacf0dfd 0xb926cdc0fb008e)))) (q (q (q (w 0xac0188101076e 0x358e1f08d629b3b 0x367e1758b5f0391 0x9c613886cb03ed) (w 0x1b526d0c6c105d1 0x2c142db4da38d86 0xe2c5d14b058b6a 0x369e2f787389b4b)) (q (w 0x36a607380ed1081 0x319a6d5c4a909b9 0x313616586c7189a 0x2c126d6c05303ed) (w 0x36be36185d10afa 0x36c63188633123a 0x33262bd86a91991 0x2eac171c2e30ca9))) (q (q (w 0x2d7c6cb4db38c66 0x36de1ef84b49b6b 0x1c5a6dcc1790785 0x9140534dbb9762) (w 0x15ec2e18586814f 0x36f624c8574848b 0x36fe0c9819505f1 0xf0c1df83171531)) (q (w 0x370e35984b89b83 0xbea6e2c3e10969 0xcbc4bf4dc786da 0x372e39785729b93) (w 0xb3c67c4dcd8312 0x32c26e7c2e505d2 0x1d442694cb19b96 0x370a6e9c5391ba3))))) (q (q (q (q (w 0x1c5a6eac4f109ee 0x2194429839f0ca2 0xcbc3ec883f0f66 0x1b841e683cb0582) (w 0x18c46d7465186da 0x317429c8c2a9baf 0x30ae1e583c9019e 0x12e26ecc3e1096d)) (q (w 0x13dc25c4ddb8d0e 0x59c56a44f789e2 0x15c26eec32d15ab 0x20fc578449b8936) (w 0x15c40aa86e106da 0xcbc16083cd0796 0x37566ea898a95e3 0xb922dac3f70b69))) (q (q (w 0x330c3f34ddf837a 0xcbc41f8b308fcf 0x2cc61e683cb0582 0x15c203dc07b13dd) (w 0x374a4f7c53f090a 0x330e06783cb0792 0xf2c1e487e709a5 0x3ea6e9c5390fcf)) (q (w 0x341e24de1816e 0x37962458de3802e 0x12ea6f3c9810886 0x119c0a84de987be) (w 0x1a8c63844678aea 0x37b61748dcf1bd7 0x3ea6f7c17301f5 0x5cc08a4df182fa)))) (q (q (q (w 0x2df41e24df382fa 0x1b2426e4df59be6 0x37a635e8de89bef 0x3f26fcc24f038d) (w 0x1b2451b4dfb80ee 0xf341e48cac946f 0x37fe1a9870a9bfb 0xb926f2c4951bc9)) (q (w 0x148c3874dc19b82 0x14546e24e018d72 0x381647388fc9c07 0xdac067852d0fcd) (w 0x1f9e0aa816b1182 0xf12703c5231bb1 0x31c6e84e0987c2 0x1c407e83cb0792))) (q (q (w 0x2bfc25489710a56 0x38144ba836d1c12 0x17744be4dd1878a 0xf341e38b209c0b) (w 0x2c865cc8812878f 0x256c4c58dd11289 0x4e401784bc9733 0x1a6c377811b02da)) (q (w 0x1c8c1e286af0e16 0x2e646ea852306a6 0x1d54409416d9316 0xc5c6f983be9ba3) (w 0x1c8c0b68119062a 0x5b64c58dd51732 0xc5e07e840f0975 0xfd426e4b998db6)))))) (q (q (q (q (q (w 0x1c8c3578b989be7 0x136a5ccc0b7017a 0x14544ba4e098d8a 0x38360b88ade9c17) (w 0x244c2fa80770431 0xb740e781a10352 0x1ecc4f28a9b163e 0xcb435683a10f62)) (q (w 0x25e4174892d0582 0x12ec45083df02ce 0x2ec05e86af0a46 0x2f425c8e0b06da) (w 0x2ee5cc895b0d5e 0x12ec381840f0db5 0x2f435780fd0972 0x17746d14b99816e))) (q (q (w 0x5b45cc80ba9c17 0x12ea05dc98b128a 0x12e20b6c4b9088e 0x5140804b999a0e) (w 0x383e0388d0781fa 0x38464ad86e11661 0x2f41e98e0f0229 0x383e35988e71732)) (q (w 0x40c03887e70201 0x25142548971078a 0x28046ea8df512b6 0xf161e2898b0d66) (w 0x244a3f3c85f15c1 0xf147074df59bfa 0x25d46ea898b0176 0x12e40968de0878b)))) (q (q (q (w 0x1acc70783c5017a 0x2f605d898b1baa 0xe821e2c2c1107d 0x17c46fa4de19a12) (w 0xa341d24df58b82 0x384e35a82e89c1f 0x13ec57889811bc9 0x1aac3288b31130e)) (q (w 0x2e244894af18dc2 0xd7c2e3817f1663 0xba45af897d062a 0x2e344c386970d86) (w 0x1b6c496872b0d6a 0x17044c7839715e2 0x385639786da9bcb 0x170470a8de512b5))) (q (q (w 0x1b846b78a489bcb 0xf341e585271c2f 0x15ca70cc6ab0582 0xc541af817f025e) (w 0x1b5c34b82e916be 0x2ec42d3412f8d6a 0xf2431989ed1c37 0xc741744e1d879a)) (q (w 0x20fc1cf82bf1c3f 0xa3c40988090f76 0x177c35489131996 0x1b0c5fa86d912f2) (w 0x1cac4c38e1d12fa 0x2bc449686b5025e 0xf2c6f286e106da 0x263c05e8397079a))))) (q (q (q (q (w 0x25146ea898b0176 0x25e43548cca825f 0x38744be8bf515e3 0x4126f2c98f0dc2) (w 0x2e344bc892d065e 0x2cc2710c6c317ea 0x159c710897d0b8e 0x2f46f285c10db6)) (q (w 0x27a4405836d1316 0x4bc2938a4710ca 0x251405d898f0dc2 0x1b6c6fa897c9663) (w 0x2cc44c3872b17ee 0x1b8452388671032 0x262c05d898f017a 0x4be0978527128a))) (q (q (w 0x332c49683c51011 0xf2c35386b50d62 0xd841e043c5879a 0x21a432c871704f6) (w 0x169c559881b1066 0x1b5c361897d0c66 0x11d46f38987078a 0xf341e48dcd0aea)) (q (w 0x38542e081890e5e 0x2eaa598c98f0dc2 0xf341e486331c36 0x31b44c34de78dc2) (w 0x1b0c4be8de71beb 0x38542e0872f0dae 0x244c40b8dfc9c37 0x2fdc2f887d912fa)))) (q (q (q (w 0xf1449689870582 0x149c70d86a70d6a 0x38542e086e11662 0xf341e5812f12b6) (w 0x263c4c58dd5128a 0x374a05dc0bd0176 0x17446d140bd86f6 0x11d427d8570825f)) (q (w 0xe9432d86f502aa 0x203c3dd883510b6 0x183466588131016 0xf164c789790d52) (w 0xf2c16086ab0ff1 0x37f23fcc6e1079a 0x136a598cccb156a 0x13625fbc4d700aa))) (q (q (w 0x5841d244038806 0x12a45fb4dd386d6 0x171c70e4dd58d8a 0x388e3b887ac9c37) (w 0x12a436280e3153d 0xdb462785a6953f 0x1c8c4c3895b0c66 0x38961e683c90e3e)) (q (w 0x1b4a54fca9f0175 0x36aa713c6c50e56 0x187c2cb4e298d8a 0x38b602984dc9c57) (w 0x38be2c289e30ca9 0x288a328c6ab0ca1 0x153a718c6c30bba 0x15cc2bb84f508c6))))))))) (q (q (q (q (q (q (q (q (w 0x38d6615895a9c67 0x40c71981550179 0x25c446080cf12ea 0x1fe4709892c817b) (w 0x15d429384d30fca 0x4b44c78013090a 0xc6418a851d0a36 0x2f4278811b022a)) (q (w 0x3c1e589810792 0x25c446080cf12ea 0x1cbc71a898e817b 0x25c446080bd0e42) (w 0x1a4c33040bd92ea 0x170c03489790db2 0x387435a89130b82 0x19441b6892d1c36))) (q (q (w 0x263c4c3895b0dc2 0x2604390872b0e5e 0x244c70d8df480d3 0x4561b686e11456) (w 0x1b6a18cc5ef1c29 0x18cc2d387f98b82 0x1a1440d8319130e 0xf2c1e482c10d56)) (q (w 0x25e218cc6e1079a 0x261c0eb8291106e 0x31b4489887f0bd2 0x24b451580910db6) (w 0x239c08a895b0632 0x2d3c57740919302 0x16c433e8115903e 0xf341e486331c36)))) (q (q (q (w 0x1b6a18cc36d03ae 0x287c4be897500d2 0x372a719c9450176 0x2f8c00984f509e2) (w 0x244a27ac1791ad6 0x17bc2fa89870632 0x263c27a895b1c66 0x1a405e89810122)) (q (w 0x2a7c50f897d12ea 0x2cc2034c9450176 0x25e44c389130d52 0x17042f485ef0bea) (w 0x36c07e4091931e 0x37f205ec0bb00ce 0x134c3f1881b0ff2 0x33c1e483cb0a5a))) (q (q (w 0x1fe6515891289eb 0x25c405e88c109ea 0x287c4be8945153e 0x14ac52440bd80d2) (w 0x263c391895a89eb 0x2eac38d86e106da 0x256a598c52b0c66 0x5540b9827b1546)) (q (w 0xbd407f88c10436 0x16c406380cf039e 0x219c3f0881909a6 0xf2c1e486331662) (w 0x230217ac52b079a 0x263c4ad8c2b1a0e 0x261c2d8c71f0e5a 0x341e03385f505ea))))) (q (q (q (q (w 0x171c5988bb11bf9 0x244c03385b1130e 0x25f403480bd1a0e 0x251454f8971143e) (w 0x1c0c17440698176 0x2ee63884b70d46 0x12a405ec6b91969 0x2a7e2548a928b63)) (q (w 0x262a54ec69b1539 0x19c07c406980d2 0x35ea65ac0db1663 0x388c17d4d078d6e) (w 0x6240804d7b827e 0x388e24785709b97 0x2fa719c3df096d 0x38d606c82cf0962))) (q (q (w 0x378a71bc4ad0971 0x187c6954de38026 0x378e4c08de29a57 0x37a2201c0e30805) (w 0x150c2b84e39895a 0x300e35b8c029c77 0x38f629d853f1bc5 0x38fe2a1853d1bc5)) (q (w 0x1062720c4851bc5 0x1a6c3834e4380ee 0x1ae42208445096a 0x378c2558abc9c8b) (w 0xf9425b4abd9c8a 0x391e038841287cb 0x1b14724c067080d 0x2445c6841b0822)))) (q (q (q (w 0x392e35a8c6f12fa 0x2e3440585c11bc9 0x25c41d186c50f66 0x30ac1498335125a) (w 0x21fc450836d0ca2 0x256c4c789871182 0x5540ba818702fe 0x15c46e687210e56)) (q (w 0x153a43fc5130ade 0x107c2bb8a7502ea 0x392a450c6b50846 0x25f42e1897907ba) (w 0x27a46f285c11c42 0x1b8452488651016 0x261c293841f131e 0x1cbc4ad836d0e56))) (q (q (w 0x1c8443f85131142 0x2286289887f1142 0x263c4c3865112b5 0x3796390872b0e5e) (w 0x153c710c6af14e9 0x5d44ad8e19131e 0x24b46f285770312 0x107c43f85131142)) (q (w 0x21fe4a2898b0846 0x17bc4be8e1d130d 0x2cfa450c5c10bba 0x37f47024b3f8666) (w 0x1704559898b128a 0x25f45ee89789c33 0x386448985df0bd6 0x1704559898b0792)))))) (q (q (q (q (q (w 0x371e1608dc69c33 0x1b6a725c5c317b9 0x262a70cc98b1c32 0x170c4bc4e4d8db6) (w 0x1a9c35786b11996 0x393e18c895a8d4f 0x23040bc8e3f0ae9 0xc640eb895b17ae)) (q (w 0x29d44b887f90792 0x1a9c31985a71036 0x262c4a283cd0792 0x170470c880910fe) (w 0x262c7268e051c9a 0x2302353c98b1bea 0x38f44b88c2b1c7e 0x2f5e129862c8ff3))) (q (q (w 0x1a4c34b859705ce 0x244c4bc81bd0db2 0x387470d85c10b86 0x1ad44c786e1130e) (w 0x244c14783c49857 0x2e342e085d10bbe 0x261c4c786e10ff2 0xdb4615897d0d86)) (q (w 0x1cbc4ad8de5125a 0x1c844a2887f0e56 0x13e21e2c98b0d4e 0x12ac25c46a78a12) (w 0x1b844508b8c8ff3 0x15b46f28cb1125a 0x2460488e0490ff 0x244369856910fd)))) (q (q (q (w 0xf144c589450de2 0x1a4434a86a690ff 0x1acc43f46a780d2 0xf144c58e410d4e) (w 0x39042148abc8d4f 0x1c841e280690a2a 0x1a64c586a7131e 0x14f4460837b1985)) (q (w 0x38f423189711bc6 0x1a61e2894500d2 0x3912353c5df0db1 0x2bc44c7487f8886) (w 0xf1424780689143 0xf1635683c680d3 0x1b5c52c834d1c9d 0x205c40583c5125a))) (q (q (w 0x25f44bc8dfd0122 0x17d42ee85e91226 0xf1e36d85c1128a 0x196255ece4f12f9) (w 0x1acc1e34af1851e 0x17746f3897c878f 0x14ac391898f0b82 0x30ae0348975078e)) (q (w 0x171c489807705e9 0x1b0c4be8de705eb 0x14ac3598c2b0db2 0x1a44ba8723131e) (w 0x3892615c945078e 0x14ac361897d05ea 0x25d43278c2b0e72 0x2bcc4a283c700d2))))) (q (q (q (q (w 0x1774712897c85eb 0x14ac39c82f50b82 0xf1c327806912ea 0xb7217acc2b128a) (w 0x2d3c69b4c2b865e 0x330e2588a369963 0x25c435986c51799 0x31c17d4bcd85ea)) (q (w 0x149c5a78e091a6f 0x170c5ee8e25103e 0x256c1b684a90792 0x17ac36c4de38e46) (w 0xc644898de312f2 0x1c8c4ad8bcd12fa 0x251416086c5078e 0xc6617a89710d66))) (q (q (w 0x206c2d385c10db1 0xf2437086330d0a 0x25c436283cd0796 0x1acc4a282c105ea) (w 0x1a1618c898f0d56 0x1b645fa85c11995 0xf2c370883f1012 0xbd44b886c5079a)) (q (w 0x1aac342897d131e 0xb043598319131e 0x1c8c55e4319928a 0x29ec04885dd1226) (w 0x31aa048c6b5171a 0x2444a246858bea 0xbd44b886c5078e 0x2e32048c319125a)))) (q (q (q (w 0x1b1404889870bde 0xc663968e1085eb 0xc641e3c4fb1505 0x31a438f898f0d56) (w 0x251417a892d0d66 0xbd604889870bde 0xf341e5852b1c2d 0x2514160806912ea)) (q (w 0xc6617a89710d56 0x37a41e6c077128d 0x2e3407e86950d2e 0x219c3f084d3018e) (w 0x24b435a852b1492 0x25d41e583c90632 0x2444c385ef00d2 0x1a64a282f512e2))) (q (q (w 0x261c17ac71f14a9 0x1a6034898f0122 0x17bc0348d6512b5 0x2a0a034c091130e) (w 0x119433540918d66 0xf7c20843198ce6 0x1f861fb84188797 0x262a4a2c1670741)) (q (w 0x5f409b406980d2 0x2a0e35c8a8292fb 0x136a55ec07711bd 0x1c407e4bcd895e) (w 0x1b340728b869997 0x166c6fc85949bc7 0x106a6f2c68d0d3e 0x3845984df58932))))))) (q (q (q (q (q (q (w 0x29762898a5c9bf3 0x262c6fec6c71075 0x3846be4e0980d2 0x38460bf80fa9afb) (w 0x38264c585e91c11 0x244c05d83c51259 0x205c53d898f1016 0x25e41e48bdd1bce)) (q (w 0x14ac2e086b30dae 0x382403486c715e6 0x1a43638af31c0a 0x17bc57943c59316) (w 0x262c03483c98d8e 0x2af21e2c3c5130e 0x28dc25d80fd0d1e 0x25c403480e50952))) (q (q (w 0x13ac2a543c5878a 0x2af63598b9a92f3 0x3745eec17501f5 0x27dc62e88c11bcf) (w 0x261c4ad88a11012 0x1b64395872f0b82 0x263c3638e090dae 0x1a41e289751aee)) (q (w 0xf163598abd12e2 0x228628a86b90969 0x28da460c6c105d5 0xf144c5495b8d1a) (w 0x1240258d84878b 0x25dc07e49758d9a 0x2bcc1f0840f130f 0x262c36383c511ce)))) (q (q (q (w 0x1b1c57943c580d2 0x36162f88af2931f 0x1b1c6c64e058d8e 0x1afc0de82ea9c13) (w 0x386603b80fe9c2f 0x71a1e6c3cd01f9 0x1b42094e1b849a 0x136c2028d4880db)) (q (w 0x296a6a4c6c909b2 0x1b2c1834a5b8532 0x1b0c35786d89c3b 0x106c2358e489c4b) (w 0x139c20e4e3d8822 0x1b2467f441d887e 0xdd41bc8a7299ff 0x390601881c69c7f))) (q (q (w 0x169c2d6826303bd 0x5a40b088709c8b 0x393633b82fa9c93 0x1d32727c6b514e9) (w 0x123c0094e51895a 0xc4c11a4e53890a 0x27240068bfc8627 0x843a5841c97fb)) (q (w 0xb7437c82df0dee 0x24be49782de883b 0x12ea546c0db1519 0xbba72ac6950d0e) (w 0xcec56c4e578e46 0xce437c4ad98dc2 0x28fe2898a3e9cb3 0x1de406881d50365))))) (q (q (q (q (w 0x396e3c987910e92 0x397657787a51945 0x1cac480828f0b92 0x397272fc1950326) (w 0x30aa72ec901051e 0x20a2615c191032a 0x363c07d80d51b02 0x398e59588e09cc3)) (q (w 0x22d4732cb2f11b9 0x6540c980df01ca 0x35c5be88289ccf 0x6540c98b2f11ba) (w 0xa441004e69808e 0x1eac735c8d50f0e 0x237441482fd00de 0x398406e80d510e6))) (q (q (w 0x16c0238e69116a 0x5f407d8101018e 0x39860c881950326 0x1bc3d58e6b10e5) (w 0x20a402d82fd00d6 0x35406d810111ba 0x6540c9817301ba 0x2f3a734c0c70322)) (q (w 0x2ef41658829076e 0x2cbc46e80e101ae 0x23640c98e69116a 0x1b84730889515a2) (w 0x3992734c191032a 0x5cc1d888b518ce 0x236435a8e6901f6 0x1b84730889515a2)))) (q (q (q (w 0x1cb447789091202 0x6540c9872f0e46 0x1ad46204e618322 0x399636388fb031e) (w 0x1aac1978b351855 0x2cbc46e8e6511b2 0x6540c9816106e6 0x2b4444a4b3591c2)) (q (w 0x3ec732816b11b2 0x2e1a732c191032a 0x14ac4758e698d8a 0x23741b68b0f0a4e) (w 0x23840ca81931cca 0x2cd659a88b50dc2 0xd8446e8c6711b1 0xe9c1d28aef065a))) (q (q (w 0x6540c987bb169e 0x12e44018c829ccb 0x80423f84ad0f12 0x19c46a88731052) (w 0x64c03b807500e2 0x16c07d81550322 0x2352641c52b01fa 0xa4c147887300e6)) (q (w 0x24243578c829cd7 0x238407e8e6b166a 0x23541b98d0c9907 0x64c0b88073116a) (w 0x2252736c05b02aa 0x2a7c05283a7024e 0x1e243c387610f6e 0x11fc03b88d50402)))))) (q (q (q (q (q (w 0x1b642e08e6d10e6 0x1abc0c881930d8a 0x39ac02d80fb02aa 0x320c47540a581fa) (w 0x242438f8901014a 0x29673088e1166a 0x27b44798bf511ed 0xdcc42f886d020a)) (q (w 0x225445a83351cca 0x39ac0aa817f02ea 0x242437080fd01f6 0x23bc39587211202) (w 0x29673088e1014a 0x49e4f287b1073d 0x6540c98aef06da 0x2d3c43689ec8ec3))) (q (q (w 0x382446e8aef06da 0x6540c98bf511ee 0x23642ef8b8c8f13 0x1d8472f832f11aa) (w 0x64c41b88f70d86 0x21ca3b0c72b1202 0x20a4526815d00d6 0x37406b88eb116a)) (q (w 0x23cc3b088dd01ca 0x1cac48086e10f12 0x5845264761808e 0x37459688dc8f13) (w 0x14ac3c48b35916a 0x64c3708e6711d6 0x1e1c1004789832a 0xbf403787ab11aa)))) (q (q (q (w 0x37406a88dd1052 0x31c0c881950326 0x29c2641c04700b6 0x20a2538cb6b06d6) (w 0x29c446e80d700e2 0x22d40b080470326 0x1e244774a719906 0x39446e47618ec2)) (q (w 0x29c468f878991d6 0x1c84477853302c2 0x320c45a87611212 0x2c7446c4761818e) (w 0x20a41d08029065e 0x237443680d70f76 0x5841b98b2f1742 0x1b8402381950326))) (q (q (w 0x14ac59a8e6711d6 0x23bc3708e6711d6 0x240438f872b1212 0x6540c987611cd6) (w 0x23da3b0ce6111c2 0x105c3198a718bba 0x1c7c1f683e11202 0x278438d890909a6)) (q (w 0x2cd61b6852b13ba 0x23825b5c6ab1855 0x1eb43f28e61166a 0x64c17e8b4f10da) (w 0x5d40804b35832a 0x23ac4148b3511de 0x37c06a80db11ba 0x2cd63b080c701ba))))) (q (q (q (q (w 0x24040bd829310e5 0x2424196871f112a 0x1ec45b583a50742 0xbfc3d389e51536) (w 0x30ae0aa819306d6 0xa3c1d28b011945 0x17041b98a7b11aa 0x1abc38f86d91202)) (q (w 0x1e644fb8c5c9603 0x23ac580890916d6 0x30ac46e86c701ca 0x22d43b0810102aa) (w 0x398447080c7166a 0x384c5b188dc9857 0x6540c986970d8e 0x1c8447781611602))) (q (q (w 0x2cd445a8e6111c2 0x2422580cc2b11b2 0x384a5b1cb011cce 0x21b416587bb19e6) (w 0xdcc5978c5d11ba 0x6540c98b6311d6 0x2cd445a8e6111c2 0x2c044848c2b11b2)) (q (w 0x29343c44b6382aa 0x21cc19a829305ee 0x5fc0c38901112a 0x5545b188ef0e56) (w 0x398447081950326 0x242459a88b5018e 0x2943b081011602 0xbde3638d56814b)))) (q (q (q (w 0x7843b0cb1505d1 0xb2c47d818f060e 0x86a3c4c6c70d6a 0x2cd60238b018bea) (w 0x31dc59a80d71051 0xc746168a709053 0x24040b085331102 0x1b646b88d8311de)) (q (w 0x29c646a86c70d6a 0x9ac47088b51052 0xe0c610838b04de 0x23ec3b083610d8e) (w 0x9ae35a82cb031e 0x29c23b0c63311ed 0x238406e88b506e6 0x9ac3c48c670e46))) (q (q (w 0x9ae36386b50dae 0x2e8a3c4c60d0b0d 0x1c5c414c8b506c2 0x16a440d886918ba) (w 0x1b840cb81930c66 0x328c5ae8cc094e3 0x23cc14786a90c1a 0x17042ef85d111aa)) (q (w 0x21a45a98c66966b 0x16a4475881b01ca 0x2cd447b863314e2 0x1704470872b1202) (w 0x64c5c68c450dae 0x1b1c35a82cb032e 0x29c613589090dc2 0x2eac38b85331051)))))))) (q (q (q (q (q (q (q (w 0x18cc2d4881b10d2 0x31c2414c1970326 0x1f642c484a307ae 0x65c0c881951016) (w 0x2d762f7890096a7 0x1b8416585c11052 0x29c4477826b1212 0x1b1c35a86d911ee)) (q (w 0x225428286f49053 0x1ce4407871110b6 0x1aa430686d71982 0x175c2e8890111e6) (w 0x23bc4148d550b82 0x9ac48486e114e2 0x9ae16586b50d8e 0x18346608acf0de9))) (q (q (w 0x9ac482482991e6 0x29c660288f684d7 0x23025b1c6c118e5 0x12a46f44c218596) (w 0x31160728cfe9857 0x31ce24f8187015d 0x328a63bc0e501f9 0x64c5774c83851e)) (q (w 0x18cc5ae4cf3832a 0x17040cb81930b52 0x63c2f885929aab 0x23820c7c7210d76) (w 0x63c617834d15de 0x23dc6aa881f169e 0x1c846b886db0d86 0x237447d81950326)))) (q (q (q (w 0x1a8c175418f84d6 0x63e0c789048b27 0x23da47dc1bd160d 0x397e2ee8c2f9aaa) (w 0x33c296809b0285 0x5cc0c288b510e6 0xef41e1836102aa 0x23bc13588dd069a)) (q (w 0x2d7204dc27b031e 0x328c04d88e1051e 0x1eb43c38771040a 0x23540c881930f56) (w 0x26e36d85c11456 0x23841a68173077d 0x33c1b088b519e6 0x64c04d82fd1b7e))) (q (q (w 0x26e13588dd032a 0x26c47586bb14e9 0x320c46a409b920a 0x2d762be8cf090e7) (w 0x170c47dc8fb11e5 0x240434986c311ee 0x1aec482871f0db2 0x23da641c5c10136)) (q (w 0x1b6448086c30b8e 0x235448285c10e3e 0x320e04d86bb1906 0x1c8c38f8e5d11c1) (w 0x2414678c1950326 0x320c04d826b11ba 0x313e62785a89cbb 0x23dc47586330a56))))) (q (q (q (q (w 0x17d453d8e250d8a 0x320c35d81970326 0x63c4778e5d11aa 0x23841b6871f1202) (w 0x241413588dd0e46 0x2cd4480409b8136 0x1ea438b418f8bae 0x2bbc641c36d166b)) (q (w 0x23740ca81930dc2 0x397604d890904d6 0x178c47986a916a5 0x1b5c36c87390b82) (w 0x242437086c50d6a 0x1e9c1cb85510136 0x65413588dd15de 0x1d844804b538326))) (q (q (w 0x29d436c872b031e 0x242472e8b5311de 0x1d8636286b50136 0x20a647986a91051) (w 0x2eaa5a9c6b5078d 0x2d4c4144e5d8a4e 0x1cb42e089010bd2 0x242437086d70db2)) (q (w 0x238436286b50136 0x30bc36d47618ec2 0x20a65598bb30d86 0x9142e08da311ed) (w 0x183441488090b0e 0x20a60cb81910d52 0x23ca5a9c5e91c29 0x26c4848b531052)))) (q (q (q (w 0x2402414c72f0d6a 0x2372414c82918da 0x20a4470826b19e6 0x63e0c78c2e96a7) (w 0x24043198a1b11ed 0xdb438b86db0e56 0x206c436818f0dc2 0x23845a987ab169e)) (q (w 0x242413588dd1052 0x35520c7c6b50136 0x18342c388091566 0x23dc48088f30d52) (w 0x6442ee85ef0bd2 0x170404d8909032e 0x1b842958baa9053 0x230250dc6c311ee))) (q (q (w 0x23da5a9caf30d2e 0x30be38a8bab1bae 0x3012679c8291719 0x23da602c1970326) (w 0x219c40c8c05143a 0x14ac38a4da39052 0x286c36c4e658dc2 0x1d8447586b51b46)) (q (w 0x23bc04d89091052 0x23ec46a4da3831e 0x1b0c47b85c70b86 0x368c4148cf30d26) (w 0x1b842958b2c91f7 0x9ac46e81950326 0x63c477876111d6 0x238204dc09b1212)))))) (q (q (q (q (q (w 0x2404414809b1aca 0x12b4687409b91f6 0x26e04d8904831f 0x16242c3861707b1) (w 0x1aac0cb81910002 0x2412135c09b11b2 0x17042e288f7143a 0x1d845c488d48ec3)) (q (w 0x3143b287c304d6 0x238444a817d05c2 0x40ca832f0676 0x236435581910006) (w 0xb7454d880b0136 0x6440ca8de911e6 0x2a6c04d88d90d56 0x236435587d90946))) (q (q (w 0x60ca81970136 0x23cc660860d1201 0x1aac2e085eb0be2 0x2362001c09b11b2) (w 0x2402135c09b16d6 0x1d8639688ef1436 0x23b2ca9b04d5 0x301447b40018dc2)) (q (w 0x397c57947c38d86 0x241400088170f86 0x1b0c2eb8af28f87 0x1cb473188dc9053) (w 0x355436c86db0d8e 0x1f0c480882911ee 0x1e9c04d88d90326 0x24143598001102e)))) (q (q (q (w 0x238470a87608f87 0x1b6c36388dd1656 0x24143e185c115e6 0x64c00087a710ca) (w 0x2aba000c09b11b2 0x1a5425c4761863a 0x1ae439085151446 0x23ee00089090f87)) (q (w 0x286e38585231129 0x448487230db5 0xc741968a1a9447 0x2c3c54d867505ba) (w 0x14ac577836d0f4e 0x64c34886c711ba 0x26c46c8191032a 0x23bc00089090d72))) (q (q (w 0x1b4c51188e111f6 0x286e00089090d72 0x2c3c54d867505c1 0x64c577836d0f4e) (w 0x26c46c8191032a 0x2abc4c788dc955f 0x23bc50d852b014a 0x23ee51188e111f6)) (q (w 0x35541708755103d 0x177c47988f70d5a 0x23640c881950bd6 0x23ca50dc8fb0136) (w 0xb8433a86ad185e 0x1e0c3c08a9b13ee 0x286c46a828f1946 0x2404470852b014a))))) (q (q (q (q (w 0x23bc6c18d570dae 0x23640c881951aee 0x448486b90136 0x29636388fb0b82) (w 0x2382477c5f511f5 0xe6445a80f902e6 0xb7406380cf00b6 0x36fc17e8ce11946)) (q (w 0x64c5a7878b0eaa 0x26c46c8191032a 0x23ec05288dd0b82 0x2eca45ac8ef11aa) (w 0x23bc46a8cf10d2a 0x448480a511ba 0xf5c57f88fb0b82 0x64445a88130b12))) (q (q (w 0x1ab447d85c1032e 0x23ca000c09b11b2 0x647d80010bd2 0x2942052c4630aed) (w 0xdcc1d048b59b6e 0x6000890491bb 0x1d5442f83c715c1 0x2424355832f16d6)) (q (w 0x447586b30e3e 0x31a21e3c09b11b2 0x23ac1e388ef8bde 0x1cb447743c78002) (w 0x23ac1e388e111df 0x2c9c2c443c78002 0x18cc2d488171016 0x177c47988f70d5a)))) (q (q (q (w 0x65c0c881930bd6 0xf1c480809b11b2 0x23ac25485c10d66 0x174453841918002) (w 0x228c3c088f31566 0x2384147832d1946 0x22540c888d51aae 0x65c0ca81931526)) (q (w 0x2404362809b11b2 0x447584a9078e 0x9ac484409b8b82 0xc43941918136) (w 0x1e0c0c8879f101e 0x17041e389010eca 0x29d2001c09b1212 0x1acc00188e11cc2))) (q (q (w 0x1b14579800111d6 0x330a000c00111d6 0x1194326400381b2 0x15ba04dc66b0ce6) (w 0xf0a0c8c4b5081a 0x2eaa0c9c27b063a 0x448241959762 0x65e3618b048003)) (q (w 0x36da0f7c6cb03dd 0x1adc695426b8d7a 0x10361a5897c878f 0x32522e8c5dd1c49) (w 0x1ab447147658b8e 0xe760ac839c90e7 0x33d20c7c015031d 0x1aac56c48958d52))))))) (q (q (q (q (q (q (w 0x235635c8cba9147 0x348a46cc6871911 0x1b046a648e1886e 0x23ae3438a5891c7) (w 0x2ea479c1611a85 0x1b2c5f940bb8d82 0x23ee3548cf691ef 0xd52480c5c51a31)) (q (w 0x88c15e43558516 0x10a42a642bb8576 0x1a4c2de42bd8a92 0xb3c70b45498b72) (w 0x16e62e28c9c8a9b 0x305a2dec6ab13f5 0x1ab42c449058d8e 0x34ba484c57b0352))) (q (q (w 0x12fc543497d802e 0x2c424fdc6b90a46 0x97418880b30086 0xbf410182e105ba) (w 0x2d3c3c58755163e 0x97600081d70582 0x974101823b05b9 0x75c160878b0eaa)) (q (w 0x9943ab82028477 0x16e40eb85c519c6 0x10c059874884bb 0xb842c482fd0046) (w 0x1e0454d880b13ca 0x1a416086ad0f06 0x17140d4857b05e2 0x8ea188c00103ae)))) (q (q (q (w 0x1a416087551476 0x10f41ec423b85e2 0x16242c3801f0eaf 0xc44102823b1026) (w 0x171435687930f8a 0xb0412e857b03ae 0x42dc85fd0352 0x1bac25387f684bb)) (q (w 0x1f543e083d88623 0xc443e344a7887a 0x10f411e825d094e 0x8ec40985890b0e) (w 0x116c17880690d5a 0xec10185b90bfa 0x75c2e285ad040a 0x19ca01dc0010af6))) (q (q (w 0x288211dc625055a 0x36d446043118e3e 0x1b5c34a869718e2 0xb846e8858888b7) (w 0x298c2d444a78d5a 0x9b61368d588dd7 0x126428b81830aed 0x5ac08c41838e62)) (q (w 0xbf208cc15102a6 0x367a3e3c0c90592 0x1a8c66d4a1b8d82 0x14ac4cf4a2196c6) (w 0xf3c29284bc9447 0x852210c421085a 0x2c6c082442d83c6 0x28ee1db8a2a897b))))) (q (q (q (q (w 0x28ec709869714f5 0x29663608b89135a 0x1ff431889f7195d 0x5541d8855f04f2) (w 0x1c241c989d68763 0x18ac4e9847f0762 0x23444cf8ac70a5a 0x14c52d8235111e)) (q (w 0x5cc45880e3009a 0x26e44ab8155030a 0x2e2456180fd139a 0xf3c27d807714f6) (w 0x6d40b684bb1482 0x1a7435182cf059a 0x9dc5de82e50d2e 0x1363608ddf05d2))) (q (q (w 0x18341d8c6ff0489 0x17cc2f089d31386 0x275c45885050d52 0x8440808a3b1372) (w 0x6841a5834d063a 0x6f45108a59009a 0xecc10781008423 0x1bfc03b821a8dff)) (q (w 0x10a420384a09477 0x9cc0f28b99168a 0x263411a84ad01b2 0xedc02986db139a) (w 0x83408080fd030a 0x6f410886ff1476 0xd341a486c10332 0x2964026834b067e)))) (q (q (q (w 0x10b411a420d9442 0x1084217806514b6 0x67435182cf1732 0xcfc1a5820d05d6) (w 0x1b040268349069a 0x224a026ca591442 0x21ba106c87102ca 0x836106815b02be)) (q (w 0x218a108c2c115d9 0x222c009800d002e 0x29605285728843 0xdb41608d09073d) (w 0x9d41288312885b 0x53c5308135026e 0xbe402080d2829f 0x15c26c40d385f6))) (q (q (w 0x12c26c425180a6 0x2e7438d4275808e 0x10f43088a728627 0x128600085890b0e) (w 0x1bfe36483fb177d 0x28861bd80cf05fd 0x1c52036c3e100d9 0x29ca51dc6e70a6a)) (q (w 0x296600085350a6e 0x298642f87bb073d 0x21a188c6c50621 0x45d640878002) (w 0x1156000845494c7 0x3232538c0011791 0x459e4a878002 0x1cf6000873c955f)))))) (q (q (q (q (q (w 0x1d02002c0010009 0x43a547418002 0x1d0e00087428e97 0x1e4a3a4c0010e91) (w 0x404547938002 0x1e5600087948117 0x1d1a3c8c0010f21 0x411047478002)) (q (w 0x29ce0008a728443 0x209214bc001052d 0x471f48258002 0x24be000892e95b3) (w 0x396a20ec0010839 0x17ac53540018002 0x25544e989b715db 0x2c463628d82960b))) (q (q (w 0x187c31280310399 0x17cc336821d0836 0x34a428787f8965b 0x274c35c8077165a) (w 0x86c2ea8a508ff3 0x1cc0f484fb0866 0x223c4e1855f14e6 0x364432986390e76)) (q (w 0x1fe4327828b0526 0xe5c4eb89570d72 0x17f431881610aa2 0x1ba436f8c9713ba) (w 0x97c13d83c50e32 0x175629983730e36 0x194e2ef85eb1361 0x1b643fcc6c3129d)))) (q (q (q (w 0x65c4e24b2d94d6 0x2cf6596868b0d5e 0x27125a2ca9f1155 0x270a5b5c9d51b22) (w 0x274a5ceca0f0bc2 0x267a5cecb9d0be6 0xf8420b4bad98ee 0x31c62484d307da)) (q (w 0x58459b4bbf81fa 0x14cc38c86751576 0x2efc5d64bc986e6 0x2e725d6c533155a) (w 0xb541788bad0baa 0x200c3d887df13c2 0x14cc0b083a10f72 0x9ec5ce45d586e6))) (q (q (w 0x2cac0e78219042a 0x68429985d512ae 0xdcc1d087b113ca 0xb7210ac07702c2) (w 0x1c6433a82150f3a 0x345c1b985331576 0x25e210ac37302c2 0x2d722eac4dd08d2)) (q (w 0x18cc4e9479d8ba6 0x2c1c2e985e51386 0x6a44dc8de90d3e 0xdcc299871b124a) (w 0x1ecc54d82dd0342 0x2aec0b082150742 0xdcc29987190cea 0x260c63589a0842b))))) (q (q (q (q (w 0x2dac2f18dfd12b2 0x1c6c3188abb1b5e 0x1e4a4bcc53306e6 0x2cc06582630e92) (w 0x17f42998b611656 0x38146a74b5d93ca 0x249c5ae89590d8e 0x25e44dd81ad0352)) (q (w 0x1c6c2a883970d66 0x2794010853306e6 0x173c41187ee92f3 0x1fb43ea4b5d89c2) (w 0x2cf25b5c47b09c2 0x36c448d46538ca6 0x1c6c3188d910ca6 0x243a329c53306e6))) (q (q (w 0x1b6a59ec91b1c12 0x2c145cec71f0be2 0x14cc4ee8653167a 0x4fa329c6af06e6) (w 0x1d8a05ac0b3016a 0x42e062810b0ed6 0x1d1c0d681a30ca5 0x99c38c86e90bfa)) (q (w 0xdcc38d81610286 0x11f404646538a66 0xfc3a1875d0faa 0x194c3f484e109a6) (w 0x117c08581210abe 0x34ec09f814304ce 0x1f7c01085fd13c2 0x1dbc4bc8161016a)))) (q (q (q (w 0x1c64374871b192e 0xfe1b9853313ba 0x6b40d185cf1c89 0x20b42fe87910c82) (w 0x6cc2e5820684cf 0x173e41087750b97 0x16160d485cd0b09 0x18fc12f82630b9e)) (q (w 0x11f40308267043e 0x339c64c87d50872 0x1efc3ac85fd08ae 0x117c0a042679042) (w 0x157c28181210faa 0x1d243a5877f04ce 0x260c26680cd0e86 0x325c38d85fd1576))) (q (q (w 0x1c6437486790cea 0x58405a8763018a 0x138401083730a66 0x16142e542678fd2) (w 0x97e10f863f04be 0x6b40d18b5d0085 0x208c12f87910c82 0x1fac3f787ed0eee)) (q (w 0x1e3421c843509c2 0x4842af845716d6 0xdc01e81410216 0x201439e80cd0082) (w 0x19d42fe803f04ce 0x2d455980210cf2 0x325c3b789e502c2 0x14cc38c86e90e36)))))))))) (q (w 0x1e1440183c506e6 0x1ecc3da87b91016 0xdcc0b083a10f62 0x5845c182151792) (w 0x14cc38c86751576 0x3786e6 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,28317776298909169624835092882556359134184931999748),(1,15503909011),(2,1805979735667294212),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(19,515044718053547161499015979150),(27,14093749357216107241503),(29,59488956659663841706005026728650768388),(38,123158255804585),(52,1491011),(54,114362498031749),(61,544759511306622051278887469189),(67,389300641935207681905832873525591345864708),(69,3189150858733424164177580376726053472253952017),(71,38884340957047103400135936313234882695),(72,16711909591),(75,549707643026093256057979797638),(77,77380144848956866029813934),(82,1153045214430617760),(83,57128128270896396512624776),(86,106389051217826614702506001),(88,4219246330294658346999938901147780),(93,141304224317621),(94,16980263117),(105,767606847874518221259964399634),(119,1117010915759415428),(121,118211594346631),(130,14020088513050473963580),(131,1135024764445753439),(138,1616828004045307942),(140,549711270910478344306795102350),(147,1400655222401368112),(151,1153058410180960485),(166,557139212270719285252192338054),(167,4746633559128831132593560606687382),(182,16376283341),(187,8892384591956164354210),(193,132506252222621),(199,12148080787),(200,77380255515906660577804498),(201,1153027618216845361),(202,1616859344019447902),(203,1121527164670107874),(213,20771479608898340437291402634765606944),(216,10773132750418941878276),(217,10773348923201055662084),(227,810742502202318980),(228,1026915284316102788),(229,1026919682362613892),(230,1026919682631049348),(234,11437229051169969717255),(239,10846928735012546469894),(247,1040432131183337631),(249,819750800968704134),(250,1035927981531660455),(251,1035923583082487942),(252,1035927981128999046),(253,1035927981531652230),(262,711654512695975969),(264,4612122903329062166566),(272,1769972931565568044),(285,77380587593332631719485585),(290,107598678099293235598630948),(296,122060220457095),(302,886396201694690895436865437737),(309,15369732306),(310,131957436063921),(312,9113515823514512384134),(314,122060220211335),(315,134153036538019),(331,277330607695589446404865884176),(340,633896029395852146353091379345),(349,1080969475564830864),(350,123160269340830),(365,1387141674136010772),(369,14130714927699797540944),(370,12617949348),(375,9445872482560035274912),(378,16980582641),(379,139104932602039),(386,104465886920854),(390,1107989974220185750),(392,1139547611097530583),(393,34156213156235533949059120),(395,134156056674454),(396,9445818463007429746864),(416,8633945525139679756445),(418,8633927506343123763357),(423,4612194981816908087334),(426,37783212016539602115731488),(430,9298023808193998979227),(448,8633945526239057166495),(451,106113543618696),(454,549703412597448901392638066830),(455,105565935550622),(457,309519165702383328294594666525),(462,26296534901074886576562205),(472,2535588436701712375976671587041316),(482,67),(483,9445872508951535780027),(484,16712081591),(485,127558718456006),(486,1099003665552130198),(487,887298196832829572),(488,896305396087570564),(489,950348591616016516),(490,124804368744580),(492,178125984538628),(498,15369732301),(505,1468220762757849094),(510,70730204196258027511496836),(513,122060220784775),(515,1035945575865442438),(518,990898033041580186),(526,284377893859581743626061815833913518716677039432286214),(528,981897982155816976),(531,932334193106534532),(534,2398346975800010866710),(536,119860593524899),(553,13208337187768711651407),(554,20771479608898944531284343423091736617),(557,9445854496202562117800),(563,633893310382754741953678794902),(589,1013431976714305681),(592,32519705027659348935003224510071125509804759826468),(595,257522057164172478927826354196),(603,1802436),(606,63145550647122476797166260155119534116),(607,16846323932),(618,69521167678161807717236870),(620,122060220711062),(623,123709488226454),(628,126941712488478997090025498),(631,74357940935342691024781490),(634,14093875475599671697463),(635,16376357019),(676,1071984270166769830),(678,125906229469331),(703,15436906723),(711,9445872513349582291125),(713,134154580041892),(716,1062977070777794724),(719,3456759802112509794809503356636015011421011972),(728,16980304077),(730,9076870068535266394319),(732,13208364209366676987945),(734,4612122919272450531357),(744,16980582631),(746,609134207402548785087855706262),(781,13429734148748914294828),(782,307042983687519092713074475052),(788,76473561146694288360972484),(789,1080994217999302828),(790,1135039063399170220),(791,1135037413527748780),(804,131957436235982),(805,131957436039342),(806,131407076245678),(808,4612194962023282827317),(816,5213203265182545509298726564601992),(834,16711868585),(851,1121531563521925289),(877,17181909224),(878,2271904730338006202848682145497134),(885,886458763938104537795170590758),(893,1711436585126035516),(894,2535603289261842429467073706270749),(895,127008694296791),(896,9482765999847532806322),(902,1153060608667254972),(904,1098984424098644125),(926,1751936540138848260),(927,67102393472023290916814995),(928,1769950938648330244),(929,1787965337157812228),(930,9187541525778134745284),(931,1751958533056086060),(932,1823994134176776196),(933,1842008532686258180),(934,945855437886111891),(935,126035128903311657187844116),(936,1544786353395785750),(937,8302039248048467902494),(938,3547445),(939,178128199131140),(941,9998612718994336612418),(943,3318031),(944,1153060607592603709),(946,13208377720165559099433),(947,14462634679850460397574),(950,3416349),(951,3383583),(952,3514655),(953,3547423),(956,3252517),(958,3252519),(962,3449129),(963,3481897),(964,881451091183207301929778298916),(965,3547433),(967,14499618272979467206722),(968,1783483730447679532),(969,1819512527466643500),(970,1842030525603495980),(973,15369732229),(974,1108016365720871127),(977,115154169283443240294711316),(978,2548009),(980,3137847),(983,309519165813135867924619509791),(989,3547457),(990,37783433390988083551780924),(992,3252549),(993,139104932921569),(994,3318085),(995,1396163716931960851),(997,3252551),(998,3318087),(1000,14942340130748496445506),(1001,126035018123768025208995866),(1002,14610298737421724516418),(1003,129661795582611912733114394),(1004,15385134060406556999730),(1007,3383639),(1008,1044962121103302792),(1010,3514711),(1011,1945623766286172220),(1014,3252569),(1016,3318105),(1018,15532708012996233412658),(1019,15938536382617843548210),(1020,1121532109115932726),(1021,129202415255684),(1025,3514721),(1029,3416421),(1030,3449189),(1031,3481957),(1034,2941225),(1036,3449191),(1037,3481959),(1042,342311506240749574),(1044,16712081639),(1045,15532901661179784798246),(1047,80273342496875),(1048,15053047628335000698926),(1051,4612194981816907989030),(1052,3481969),(1053,136905708339429),(1055,15237560107816880586802),(1056,756685010740740136),(1057,1026900988382969956),(1058,864771401797632064),(1059,1134987379439861884),(1060,1080944183911415920),(1061,963850593599782998),(1062,819735405523927094),(1063,1035908187637710950),(1064,1008886589873487968),(1066,963862685744357416),(1067,810728206269186100),(1072,3137893),(1073,657604719426961424),(1081,107598382910851808959569961),(1082,1153060604975915181),(1087,140754468610253),(1088,136901815623861),(1098,14020088513049668231213),(1099,8634116662475879710870),(1104,139103322128580),(1105,1711436584387518493),(1114,633901773896676373163666981068),(1115,711649014467035166),(1120,12148162724),(1121,118207634505758),(1130,1139547059596484767),(1132,77380587620358628872519861),(1134,1441187618913255455),(1135,8486470663287281696936),(1136,37783433336941040001228877),(1137,8633891475896837357725),(1138,126034354072493372836585513),(1140,132506655137927),(1141,16577429685),(1143,136905372655809),(1145,495449289687171103),(1147,70428452356703584127434902),(1149,940942028867007175288410374204),(1150,139103321735302),(1152,33249260523596730044178473),(1154,9187343340453273780374),(1156,107598235332395619655786537),(1162,1134992872366907445),(1175,419247152002633912475140212974032112369668),(1186,11806353092076257116189),(1187,9003038028203050729609),(1197,134705678311574),(1198,136354073264332),(1209,37783101282017120117661728),(1210,118209782030471),(1211,887309742778802308),(1213,136351724003460),(1214,8634058124478226407589),(1215,4612194980714644938793),(1217,11437373174605322534943),(1218,1950092727203282966),(1219,887309742778679428),(1220,562997785868541983),(1222,136349240836228),(1223,16712007863),(1224,76171218997795045942567068),(1260,11806208974138932191261),(1261,76473782579684604398510133),(1262,210015110283326),(1263,1720443783440949279),(1264,210013029818430),(1265,3023205),(1266,3383607),(1267,1720443783642275871),(1268,3416445),(1269,14056855885013754445856),(1270,1720442135448969278),(1271,1013430876867518624),(1272,14094708639879789994006),(1273,140754468831452),(1274,11437373172956055117855),(1275,3383679),(1276,3137917),(1277,140754468380829),(1278,37783211921961260960677919),(1279,83021986971678),(1280,16376283269),(1281,3121521),(1282,2535603292889062664220725840937040),(1283,176478999003198),(1284,1157562001754161216),(1285,123705729663112),(1286,13208364209916567396422),(1287,279805582186631672750512930848),(1288,1116981224716894238),(1289,3121473),(1290,106113677393950),(1291,1153054010859307228),(1292,194072191680574),(1293,1026920232789540996),(1294,16712007911),(1295,2040039),(1296,1396163716931960863),(1297,136353803935839),(1298,176479804309566),(1299,7932847631706153353351),(1300,287228385538451353318900097044),(1301,17181909161),(1302,140749702610984),(1303,9003074083391570215081),(1304,2892097),(1305,2629941),(1306,15827743316089871400992),(1307,127008023134358),(1308,210015110414430),(1309,210014103625815),(1310,140754468937974),(1311,134155519803597),(1312,14765670581),(1313,6863004042621361627236),(1314,122060220391559),(1315,1720442134173589559),(1316,1720443783441031223),(1317,3137857),(1318,4612077867332318527519),(1319,869283249371987996),(1320,633901773896676373164203933900),(1321,2629943),(1322,17181909233),(1323,12986944727638753280032),(1324,262472003526792244406432153644),(1325,8633945523490613698722),(1326,1843405),(1327,9445818439364976648352),(1328,1715907196317302832),(1329,2150128559605231334346751075393563),(1330,1153054010859290784),(1331,3023207),(1332,136905640345652),(1333,136905574121655),(1334,136905573720233),(1335,1121496923871608884),(1336,33551491928950896100589612),(1337,262470492037476332793191841836),(1338,140754200461527),(1339,140754200461495),(1340,134153036538003),(1341,136905708437673),(1342,968383332164452484),(1343,1107986125593690175),(1344,1121523864993710215),(1345,16980345047),(1346,5192923329948036532075826305982661),(1347,2150190453584585897409895756611588),(1348,5192923329947815094563755007525026),(1349,309514329740872984489537830943),(1350,87421711614087),(1351,1720437186975481918),(1352,16980345042),(1353,16980263069),(1354,756693258620698654),(1355,127557107761288),(1356,1053947328648847525),(1357,3416373),(1358,1153060607593439420),(1359,16980304029),(1360,139100503318685),(1361,4058707070319363227680),(1362,287221736372624968617094840352),(1363,810736450055700532),(1364,963858837386477632),(1365,88521222914078),(1366,127554691555464),(1367,3969690553638714945877731433676775144420655140),(1368,123705595445384),(1369,3383655),(1370,2941285),(1371,210013029883966),(1372,116010759012502),(1373,210013029646387),(1374,16711868612),(1375,37783101322570960462135344),(1376,37783101291024319976439840),(1377,12953297032),(1378,9445872513900344090685),(1379,1085473624411127944),(1380,1153060605781213341),(1381,1400655222401368096),(1382,3121461),(1383,3121509),(1384,37783433305389451108974621),(1385,309521886338902304169849552916),(1386,11806353092076122857501),(1387,35061247115800046077214740),(1388,262470492037476332793527459884),(1389,1679517),(1390,7895855029177391915049),(1391,10738647185),(1392,1711436585662906428),(1393,106389051217826614903808017),(1394,14020520895449146540148),(1395,134155788238981),(1396,12282232991),(1397,1860055372090761247),(1398,1121530463003271337),(1399,1396151622304153638),(1400,111225344864159681416273961),(1401,16712122600),(1402,2398346975799809458208),(1403,2398346975800010784800),(1404,2398324456701355622429),(1405,37783211921949166332772384),(1406,2531625),(1407,16711827652),(1408,1121493075581255816),(1409,609140252437304072374580404374),(1411,127558718603428),(1412,11843372712352948125756),(1413,11806208970290171740189),(1414,1441205211434975263),(1415,4501428926438655279142),(1416,139104932995287),(1417,5111771407403575510474127448834244),(1418,9335106447525834768546),(1419,1724947384545017916),(1420,11363716799950899028004),(1421,107598936367221066481573924),(1422,136901480063140),(1423,1396149973036736550),(1424,13171443669380897226788),(1425,89464348029142593159110694),(1426,89464680070535919931039782),(1427,16376283205),(1428,1711436585461653596),(1429,1396151622304178214),(1430,1121530463203934262),(1431,4612122897831168360479),(1432,10738647175),(1433,37782326356633689086279712),(1434,170982246301758),(1435,287221736446443471758726266900),(1436,5192920853161189796119410466488524),(1437,309521886338974364513270726688),(1439,114852565098911132782436397),(1440,77379886400854259230040221),(1441,1153027620096827559),(1442,1139537163991171100),(1443,117658348167263),(1444,8892402627796626964589),(1445,114852565098911131373248581),(1446,1098981675453816996),(1447,3547447),(1448,1950092727203282982),(1449,136904768397476),(1450,107598936367221066481573956),(1451,8633945525140149616802),(1452,13614134027244725207072),(1453,89464680070542517336350758),(1455,134152566751405),(1456,1860038327513047062),(1457,99517749076101),(1458,11806479192865823260701),(1459,1445724207648047164),(1460,37783211921949166198513696),(1462,1396146124611698710),(1463,16376283229),(1464,1044961022799282309),(1465,1121531010141839510),(1466,8117414157133750182035),(1467,14020088509750529458227),(1468,7748434239113395355795),(1469,7674566190327676371077),(1470,1310853),(1471,139102315258013),(1472,4612122897831369687071),(1473,287221736446443471758726299680),(1474,114852565098911132782731356),(1475,135254830145686),(1476,1384608),(1477,11806208974137992675345),(1478,136905708339381),(1479,76171329511625752231428252),(1480,37783101313563761341874224),(1481,1445689568937689110),(1482,19647332212727234408218646),(1483,1802309),(1484,9298258014618626179228),(1485,16376324292),(1486,139104932995241),(1487,11342700701),(1488,1720442133703827487),(1489,1121500773102272671),(1490,1080990366486618164),(1491,9445602263833278390417),(1492,11437373174605322559519),(1493,1720442135448969310),(1495,37783101322570959992520752),(1496,3137895),(1497,17181909238),(1498,136905708282049),(1499,1121530462735098049),(1500,13171538285660035973180),(1501,9076811512392852299974),(1502,134153036554421),(1504,126035128867289459990429732),(1505,869298644079460476),(1506,12147204133),(1507,131957435981998),(1509,9297978755151536250903),(1510,1108007568822427798),(1511,1098977826827403397),(1512,69521019978091384634785926),(1513,91819959566471),(1514,1720443782971187231),(1515,1135039063399170237),(1516,1153045214430601376),(1517,13171484235866900856880),(1518,15100797078),(1519,633896029395829624506663829661),(1520,13208422760010325221446),(1521,1153060607928934560),(1522,136904970150000),(1523,4739395698190187053206497946864706519367958569),(1524,633898146528692006745246269599),(1525,9445818456959444705440),(1526,14429905059),(1527,9445746396066401747101),(1528,824257697989820468),(1530,16711999717),(1531,1108007568553951367),(1532,9445602264932722991264),(1533,76473450475217251263070368),(1534,1080983771162443888),(1535,14429905056),(1536,103366240837765),(1537,9445872513900143747260),(1539,9076843046387410083975),(1540,15235195044),(1541,14430011573),(1542,1153027618216861757),(1543,633898146528692003997742284960),(1544,9445818439364506919072),(1545,1116971880008785961),(1546,8855256897381701705751),(1548,37783211921961261162004511),(1549,9298023808193663434908),(1550,125906229543045),(1551,1153045214564450385),(1552,12282405028),(1553,13208364209916567396390),(1554,1040435979809603759),(1555,1044962121102721159),(1556,963870386419851397),(1557,1876183),(1558,279805582186631672750512873504),(1560,279805581928377254618262143007),(1561,100616455241791),(1562,100615380787239),(1563,1080943079768596521),(1564,141302345474184),(1565,14130498728526183006240),(1566,96718234826097955610812433),(1567,8117414159882596360325),(1568,609140252437344605872013459606),(1569,604178214455318432168249933956),(1570,15503909047),(1571,9298239956233342033961),(1573,633896030576466281221019943071),(1574,1121500773102297223),(1575,33249297426094277888819238),(1576,9335106449725394895010),(1577,134154512572549),(1578,16577200261),(1579,2535581005434108737882547498123296),(1580,8855301925678172479529),(1581,37782141889192951520952351),(1582,1720443782971269151),(1583,9297978754048064987190),(1584,9298194926832661831741),(1585,7896021713497137275014),(1586,125355601207437),(1587,1121500773102297238),(1589,16712007895),(1590,16712081633),(1591,16712106215),(1592,14094467253),(1593,8892344050210917433480),(1594,1098978926540431493),(1595,14429905032),(1596,810733703222796349),(1597,950367834143244420),(1598,990891434696556676),(1599,74357719601440902302064809),(1600,1950157049103310870),(1601,1400686561704026167),(1602,68916889132202542184530077),(1603,1080994217999302821),(1605,17181909207),(1607,10921224649951651635236),(1608,134153036587189),(1609,869298093987987519),(1611,210013231210558),(1612,123314603042287727034376258),(1613,111225344864159682825683021),(1615,11806425149670160670752),(1616,1657386792460812336),(1618,968371787091099795),(1619,1396149973036482579),(1620,1117018059497611305),(1621,1026918033095172228),(1622,108202698242201285109932073),(1623,1720435537305067551),(1624,170981440864318),(1625,936862535100989575),(1626,10738720903),(1627,1117015317564457119),(1628,74962477582580656228262038),(1630,1396183508611162150),(1631,1720442134173540383),(1634,1589822349669490710),(1635,240188780772685948737334542358),(1636,107599010140684363347304516),(1637,1228933),(1638,1711506404651393084),(1639,1711436585461653564),(1640,623996742056093833370596147360),(1641,14765711541),(1642,968387732626989206),(1643,14020088509750529450013),(1644,127557308579973),(1645,14094344325),(1646,13134604256868827963428),(1647,11437229051170506792998),(1650,139101174423733),(1652,107598678076773038438522948),(1653,389327891109150983242244042177918649106438),(1654,25636462686),(1655,210013029646395),(1660,108312969494662),(1661,76473450488747290592059524),(1662,89464347758918367367462917),(1663,15503909014),(1664,210019539697758),(1665,118207567093831),(1666,210014103388219),(1667,9445872513900143747292),(1669,981902380337037398),(1670,257511175503540295367743766536),(1672,1950094376940568608),(1673,4501428928088392564768),(1674,36875705778900111823470621),(1677,129660762420795607546511374),(1678,9150553446643297149060),(1679,3468280650072966037526),(1680,31133566412661804285370376),(1682,1085494518219407496),(1683,122060220317767),(1684,136355616866513),(1686,1134993975838253151),(1688,2941239),(1689,14942340134597927993410),(1690,14610298741271156064322),(1691,1396198901773951026),(1692,2292179711696774801765023678332960),(1694,14429888645),(1695,1108003719927685279),(1696,127557309087877),(1698,255035295425001063863829135382),(1699,2109625634075198725154377962881032),(1700,8523395679379461947524),(1701,12987449133546267705376),(1704,4058707070318423572511),(1705,1616828004515053600),(1707,139104933036225),(1709,7261894951168312449307894763348000),(1710,1468220762757849127),(1711,11437445232199360462895),(1712,114852565098911132446892085),(1713,108313439436965),(1715,16712081601),(1716,1153045214564835488),(1717,1153045213557817503),(1718,309520072839564499570479824976),(1719,14130755463394307489842),(1720,139104933036257),(1721,14130768977492731273276),(1722,756692158707171368),(1723,139104932864183),(1724,16980385988),(1725,232751467765222564116929134614),(1726,135252212596871),(1727,1108007568553951415),(1728,10738606213),(1729,139104933036273),(1730,136905708413097),(1731,7342560826347343609896),(1732,111225344855152483302244369),(1733,950348591616041092),(1734,16712122597),(1735,10671497351),(1736,14093821435703349223455),(1737,1114135),(1738,188425),(1739,1049447026616762533),(1740,14429520007),(1741,1310855),(1742,1157533419083047045),(1743,9003038028203050729604),(1744,12617949362),(1746,1121496924476006559),(1747,9482761497897642754240),(1748,6752265023136403062824),(1749,135254360244374),(1750,1035923583082487959),(1753,36876406948852789460844624),(1756,9445746381770938777759),(1757,197370525368382),(1758,1153054010859307168),(1760,77379886400860857574883483),(1761,16711909586),(1762,134155184259205),(1763,1396151622304178198),(1764,4612194980714980483113),(1765,15101075592),(1766,1121520017173348545),(1767,1098986623591686278),(1769,11806353092075787255839),(1770,136904097587335),(1771,136904701681775),(1772,1802373),(1773,16577691858),(1774,11806353092075787296797),(1776,19647332235249081641074710),(1777,14899929271),(1778,70126147096801536703266948),(1779,15100993695),(1780,1876178),(1781,13154820275),(1782,134153036537990),(1783,12953313430),(1784,12953297046),(1785,1108003719927685270),(1786,1085495068646211720),(1787,1040449725517054102),(1788,12282232967),(1789,1384598),(1790,136904768790711),(1791,77380587633871626241056925),(1792,1139548160517439645),(1793,1139544861244539013),(1795,16979828869),(1796,16711983287),(1797,140754200461543),(1798,10671538321),(1799,11806208975237504303121),(1800,15100780694),(1801,136901815607474),(1802,136904768757953),(1804,11342708886),(1805,810740302977540228),(1806,1040435979809603750),(1807,134152566751293),(1808,140754468937943),(1809,1013431976714674336),(1811,9187577559523157352663),(1812,136903627686038),(1813,76473561187228334476247204),(1814,9076766473646993891463),(1815,2353039321721917269672125079879748),(1816,17181909223),(1817,1876188),(1818,118209647952019),(1819,16376365203),(1820,1876115),(1821,8302025739450421870751),(1822,8818588628804915822788),(1824,887308094182588581),(1825,127557309087913),(1827,114362498449541),(1828,711647912471830561),(1829,1612350795918647366),(1830,1396180210076278806),(1831,140754200223925),(1832,99516138307731),(1833,1053966022494265479),(1834,2023620),(1835,9335174003719268483232),(1836,114852565098911131373051949),(1838,1720497661390233703),(1842,1720443784515035223),(1844,136904097587350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf64ca81a9122d 0xfe2fa80770439 0xdc021cd1110d9 0x19b201bc16106e6) (w 0x313a05ac24f0486 0x3362bd86330b86 0x1dea085c73d0eb1 0x77a090c1b30e92)) (q (w 0x1c6a0a0c7910efa 0x4c42841b38a56 0x77e4d48017001a 0x2c7a10ac6810b51) (w 0x76c31f8379166a 0x1b3407584da84bf 0x6a417042678962 0x1616221841288bf))) (q (q (w 0x1a8c34a80e50611 0xb7c01081208b97 0x954040412185ba 0x173e3638d828b9b) (w 0x1c22320c3af1c61 0x194e30186090d72 0x31fa320c6411399 0x366c6f647598d96)) (q (w 0xea41d6875d8d82 0x1dae072830a8753 0x81a3bbc0d701f5 0x24840eb8b1f0f4a) (w 0x170413d805b0426 0x26fc1d683610202 0x1b6c1d4893b0c82 0x1fea1d4c3af139a)))) (q (q (q (w 0x7da3bdc0d701c2 0x3fc18580490426 0x1b1c36b868f0ef6 0x273436d83a912a6) (w 0x19041d783ad045e 0x1c22024c3ad16fa 0x75c58f42138d5e 0xebe37089ec8753)) (q (w 0x1af42ca464193ee 0x1dee303860307be 0x84a3bec633157d 0x1b6a109c6030c12) (w 0x17942ca477f8bc6 0x75c18389528f1b 0xdec1d747a5839e 0x1fa63628d8c8f7f))) (q (q (w 0x1dea3f5cd270b5d 0x185453947ef8bd2 0x1fee2f486da8c2b 0x20164da87ef1399) (w 0x1e92410c1f7060d 0x9723d2c6cd0596 0xea416e83750482 0x2acc4f28a9b0582)) (q (w 0x1e0c40585870f02 0x9062e2857b0352 0x2722411c7230425 0x208c4e8860d11de) (w 0x36b41844823863a 0xb7415f882d860e 0x161c12089531046 0x8bc3c18a9b1016))))) (q (q (q (q (w 0x17142bd85a10092 0x10ac2178d0b0d8a 0x24840d489cd084a 0x3941824783900a) (w 0x80c0e781d712a6 0x12413d81a90f06 0x342c49088050b8a 0x1e0e212842b085e)) (q (w 0x1e960eb87a512a5 0x2742411cb210b0d 0x1cb439189c9106e 0x1ad43d28a7511df) (w 0x1094215842f1a16 0x24ec35687828f4b 0x2484024827b0f4a 0x20823c1c9cd100a))) (q (q (w 0x1e963638c4d0596 0x208635a845b0db5 0x8bc4e88bc30425 0x20dc5f286da92f3) (w 0x254c0eb88ef12f2 0x8bc02485a10f4a 0x23be402827b1242 0xb2c1868dad060d)) (q (w 0x23be47789cc92f3 0x372a582ccdb1435 0x14ac5c84b2180e2 0x1cbc4e481df0c1a) (w 0x10bc21584250e5a 0x355c36b89d1166b 0x2734363882d0d1e 0x1684024822f04f6)))) (q (q (q (w 0x201449087830b8a 0x1e0e12082028093 0x6a4024895303ae 0x9ec477893b0d5a) (w 0x12649088050b8a 0x2734402c7231455 0x2732477c04913a2 0x31aa59ec0491456)) (q (w 0x35b430689b50bd6 0x2ebc29585531a16 0x273439781df08fe 0x10ac157842104f6) (w 0x27243198425085e 0x2cf447780490562 0x170c3bd89b483bf 0x1cbc02644218b82))) (q (q (w 0x109635589cd1276 0xac44e4842103bd 0x1244778b3d084a 0x62e0c585768093) (w 0xb041048afd05b9 0x22b20efc6ad0352 0x165a210c9d11c02 0x39042ca44258342)) (q (w 0x180c114842b8b2e 0x287c4e645538c0e 0x2612024c049137e 0x61408048ef818e) (w 0x7ca57ec075130b 0x14c5e94b3d80a6 0x2dae06c80fc96bb 0x181c30285df032d)))))) (q (q (q (q (q (w 0x175c0cb4bad939a 0x8a44e68bad056e 0x124303822f0c0a 0x33c0b08d1e8baf) (w 0x5ec07c4bad8a56 0x2efe1658a1a975f 0x8bc4da8a430b2d 0x290e30386030466)) (q (w 0x1d6630386050eb1 0x2f0e4fb8abb05f1 0xc125e4cab909b5 0xcbc2104bd381ba) (w 0x180c304831d065a 0x2fce02a84068843 0x290e4da86bf1485 0x402602c4d105fd))) (q (q (w 0x3c41824c1782aa 0xc7c1958794985f 0x31a6519839e9893 0xd7a3bec5c30ef9) (w 0x40417487030262 0x8a45a98a41041e 0x1acc36d80490466 0x83e57986970d2a)) (q (w 0x1aac52485370839 0xb044c085f90dc2 0x26a431981b2883b 0x274438f87211392) (w 0x27dc54d89e9083a 0x1ec43d980c901a2 0x24ec210839f085a 0x266c4a9836d041e)))) (q (q (q (w 0x9ec3598c6b14d6 0x1242eb89bf12d2 0xc1a0d9c9cd0db6 0x1b1c535820f8d1e) (w 0x10761b0836d12a6 0x1b6434a86971885 0xc42a9822911fe 0x181c30185970e8a)) (q (w 0x1ab43c1442d8d62 0x1d162e281d70352 0x1a545a98d6318e1 0x1d1449d86b50db2) (w 0x26fc13d842d136a 0x10b649082290bae 0x6cc216898f12a5 0xfcc3a587ce8367))) (q (q (w 0x6ce0d989cc885b 0x1822ebc7410ecd 0x1de43c840618216 0x1b1c5d9410b8362) (w 0xadc3278be48e97 0x6cc024822f0452 0x254a024c1b30bea 0xdcc1b688cd185e)) (q (w 0x37c26c41b386c2 0x1a1c34b82e68ecf 0x1e0e3668bc88ef3 0x27323e7cb4f1809) (w 0x15c71640498092 0x30be31b8a72980b 0x205659188151845 0x972591cdc913a1))))) (q (q (q (q (w 0xc9c0d48245156a 0x1aac306897f0672 0x24ec2a989b5156b 0x1c445cc45539242) (w 0x310e57986950d2e 0x254a63fc6c50db1 0x5f45c4898f0aa6 0x310c49d88a3115a)) (q (w 0x266c732886513d2 0x1c8c4e8842f18fe 0x26a40cb89bf0c66 0x272430386050e5e) (w 0x154e35986db0e5a 0xc7421082e91275 0x21b40b387bb0742 0xdb4549871b115a))) (q (q (w 0x2bcc4a986950d2e 0x18cc2a98969131e 0x181c3028197137e 0x266c295871f1392) (w 0x1c844d486af18fe 0xa3c49044218db6 0x286c0988b88915b 0x336c5208e131732)) (q (w 0x1b6434a86970ef6 0x1544210842f0d6a 0xb740d08216885f 0x73c0eb87551242) (w 0x2924160821110da 0x1dee19786ab0092 0x14ac3bd8a6b12a5 0x154c4b48c7f1336)))) (q (q (q (w 0x65c4df842113a2 0x10bc49d86070c0a 0x75c108442f8d66 0xbec05981208ef7) (w 0x77416083a905be 0xcbc5958b3f020a 0x1d545a786e10d56 0xebc43289e910da)) (q (w 0x290c45640b386da 0x384a456c105073e 0x2cc49d8697063a 0x1b0c4df86c712a6) (w 0x10bc4d4872b1392 0x154c4b4842113a2 0x24ec45689810db6 0x21943dd89e90166))) (q (q (w 0x254c1b683af10da 0x260436186c7137e 0x1cac4e4855312d2 0x1b6c21789a90dc2) (w 0x2caa456c42113a2 0x1d642db8953039e 0x1072302c6070c0a 0x26fc1a783af039e)) (q (w 0x27dc42f8b4f0c0a 0xcbc370810510a6 0x25a44568b8d1276 0x26a439589c90aa6) (w 0x1b6c21089d1085e 0x10744bf8920883b 0xcbc36d872b1392 0x26a44568b8d1276))))))) (q (q (q (q (q (q (w 0x25a421089d1085e 0x20ec4da441d8aa6 0x29c220ec8ad083a 0x1d945f2442189fa) (w 0x6a416e87991566 0xb0420e8a2b1242 0x254c3f789b50d5a 0x382c4df8d570d8e)) (q (w 0x84c1a6831d1276 0x1072217c6af0e46 0x7fc2d445538bba 0x24844058819048a) (w 0x39942fa886510ce 0x1aa420e85c1166a 0x2724319860d0af6 0x20345f346058e5a))) (q (q (w 0x214c42c885b1566 0x13ec04847598af6 0x1d64456c6f50fdf 0x18144cd85f51242) (w 0x1b8420e86a90b82 0x1cb44e486330c1a 0x27442a986d7137e 0x17d44904605885e)) (q (w 0x181635986049393 0x18163028bb51351 0x2722521cbe50839 0x2eac43388190b72) (w 0x10742958a430c66 0x1b1c4a986c3137e 0x181437086c51336 0x233259ac42f13a2)))) (q (q (q (w 0xd3c3d7831d1b72 0x28ac49040498092 0x26a4521804903ae 0x26fc4a9899b166a) (w 0x1b0c36786c70d8a 0x274420e85c10c0a 0x17a44da4049885e 0x2c3a024c41d0092)) (q (w 0xeec3c983611a66 0x27b2217c31d064e 0x21a408286570732 0x2acc40d89e91066) (w 0x1b84319860d102e 0x18164e4841c8733 0x222c490c0750201 0x24ea445c15502d2))) (q (q (w 0x29d472786af1646 0x290c302804912d2 0x272620e85e9136a 0x6cc5e485271545) (w 0x254c3d2893a8367 0x6ac5e2893a9647 0x17e40eb8ab51046 0x1aa42bd828f1302)) (q (w 0x13ec62b41ab8c1a 0x2efc18e83611bb2 0x25cc49d88810f4a 0x170411781ab12a6) (w 0x1814521828f03fa 0x17a44da85dd137e 0x1244b4888b083a 0x1c1c291835a8357))))) (q (q (q (q (w 0x1824114865308b6 0x12420e86030466 0x8ce359860503fa 0xb9435187031481) (w 0x2ec1f08d971436 0x116e1b08bd286b7 0x2a8c4a981cf119a 0x24ec3a2881511e6)) (q (w 0x18cc295823306b6 0x8a444581ab13a2 0x181414781fd0b82 0x26fc521804912d2) (w 0x10742f489b50bba 0xdb46a987648357 0x149c1284229851e 0x1a941858c2d17a2))) (q (q (w 0x1e94165831d06c2 0x8bc47f86091102 0x7f402489690c0e 0x1b144df8a430c0a) (w 0x20540e781b28467 0x254c07282331276 0x1b4444586330452 0x6ac4cd86c51392)) (q (w 0x17742f489bf136a 0x1814147841d0b82 0x6ae521804912d2 0x6ce308860f14e5) (w 0x254c3d88ab30ec9 0x35c418e86c7074e 0x290c14787210426 0x6ac4d4804912d2)))) (q (q (q (w 0xd8459142138c0a 0xe643be89730eca 0x8bc4df821313a2 0xa3c0fe841d0b82) (w 0x181402489691486 0x1d641cd81048427 0x26fc10986330efa 0x8a606f80fa8427)) (q (w 0x1eec117c31d073d 0x24ec40f89d111b2 0xdb43a287650efa 0x1b3c36389bf12a6) (w 0xa3c327841d0d86 0x181402489691486 0x154c1094233936a 0x2744354860d0dc2))) (q (q (w 0x17044da82331ae2 0x25a4521828f083a 0x6ac4d486050092 0xb72024c41d0bd2) (w 0x351a0d5c1a90d5a 0x2984082421386da 0xebc525839e8467 0x15ec0d4878886b7)) (q (w 0x18f438a439b8d56 0x39c5bc441d8a5e 0x1bd2073c4ad05a6 0x2eaa2a9c6e309ce) (w 0xd9c3c945f98dc2 0x2f844f6460386e2 0x181e01581008c0b 0x2a32304c02b096d)))))) (q (q (q (q (q (w 0x19e42d4465380c6 0x1b463198bab0d4b 0x16a23c4c0d10e85 0xb72130c26104ca) (w 0x1d541cf8b1f03fe 0x1da23d2c7bb169e 0x3832002c0d3000a 0x5a470740d381be)) (q (w 0x208e0b983ba8ed3 0x2732445c6b70b2d 0x6943c940498092 0x1b9437b48cd8fa2) (w 0x23fe1b687168dcb 0x24ee19581ad05b5 0x10420ffc1ff1845 0x1e4a4a9c5d90932))) (q (q (w 0x19c4234969858e 0x26061a58c8492e7 0xf0a372c3230dc9 0x26024cdc34d0e52) (w 0x30d4547498182fa 0x340418449a98da2 0x8d236fc6910dbe 0xc2c1bf83830336)) (q (w 0x33f24dac0490612 0x9fc3c849bf803a 0x266e0c4899a84ff 0x1c6a4e4c6e9197d) (w 0xdd467749cd8c76 0xb040d1859e93a3 0x5fc532459f8352 0x9fe143827e9437)))) (q (q (q (w 0x9fc12d80610409 0x96e1e287430f22 0x9fe1b2836f0f21 0xf14543825b0405) (w 0xa1e28e8a1a84b7 0x386a50dc1751125 0x2a1c2d44a43805a 0x6740cd830694c3)) (q (w 0x68c19b82da951b 0x16be0eb85ae9647 0x211a138c04f04e1 0x3246534b3581c2) (w 0x8d60248234977f 0xe02047c049011d 0x12444b43818092 0x2c0e0248b02912f))) (q (q (w 0x19825a0c0491681 0x1241a246618092 0x2c4e0248b12868b 0xd025abc04916ad) (w 0x12459c43418092 0x2f160248bde9673 0x303a5e4c04917d1 0x12454c4bd18092)) (q (w 0x2f4e0248c4a9533 0x2c525efc04918a1 0x1246204b158092 0x36024800c97cb) (w 0x2a22154c0490551 0x1240094a898092 0x5e02480168027 0x5da471c04911c5))))) (q (q (q (q (w 0x1245fd41778092 0xff602483fc97cf 0x296a5f4c0491b81 0x1247294a5b8092) (w 0x53e024814e97f7 0x211a024c04912f9 0x1cc45e8497d81aa 0x303e006885697a3)) (q (w 0xc14184827102a1 0x54616580dd070a 0x196a138c6bf0e21 0xda43c94385851e) (w 0xbbe13b82ee86d3 0x213a388c63315e1 0x30b600680170026 0x303e00b8013181d))) (q (q (w 0x30d600680171081 0x161a527c173149d 0x19f416e4c418af6 0x48411c839e9887) (w 0xcd444c412185ba 0x310e62186f89897 0x31460ce819905d5 0x229a2c4c57b0b11)) (q (w 0x21ba50dcaab1436 0x21c2555c16b02e2 0x315e555889302f6 0x162a54aca951131) (w 0xa9c11a458b8c1a 0x5e445e4c858536 0x126e24d88769913 0xe261c583890469)))) (q (q (q (w 0x25620a7c10d029d 0x6b416e4b35966a 0x4c61a4c8d8656 0x32561bf8234986b) (w 0x53a644cc891295 0xe0c64a414f81aa 0x53e00a814e992b 0x327629e8543181d)) (q (w 0x73c0f485a91379 0x2c0a651c5ff0bfa 0x2f1c2db4b0381ba 0x2d7c4da8be4978f) (w 0x2c545c74ca78596 0x21ac3684cbb85d2 0x1f8e3f187e51036 0x2eac38a8dd7126d))) (q (q (w 0x1f9650181048e2b 0x280e06a80db1319 0x86a65fc50d12b9 0x15da660c29b03c6) (w 0x150c4ae4cc3893e 0x536089814c99c3 0x2f82671c6450cdd 0xfb42694be18c66)) (q (w 0x33be06a884c99cf 0x17c4678c72b0db5 0x2d565aa8b8499e7 0x33d60378065108d) (w 0x30c2320c64110a5 0x1b0c3534cf78526 0x33f611c86568d4f 0x1ba41638d6f1a09)))))))) (q (q (q (q (q (q (q (w 0xb340da8234858f 0xd161a282e905ca 0x28aa30ac6130c29 0x35442b4d018e42) (w 0x342e33c84a09a13 0x223a687c17f0201 0x146c65f4d1188fe 0x18841ee8598997f)) (q (w 0xbec2658a489a2f 0x212268cc7a710ca 0x36c4be4d1f81aa 0x106c230840692fb) (w 0x18c42a44d23882e 0x34ae247895c9a4f 0x34be3dd87550241 0x308a677c0db19dd))) (q (q (w 0x9a40fd4d3b9b76 0x350e10e821903f7 0x351e23a827b0cb1 0x257241dc5eb1075) (w 0x27e427a4d4d8916 0x12542bb4d4f95c2 0x354e0888134892b 0x85a36ac6b10da9)) (q (w 0x1b6a6aac1990336 0xfb46934d598bd6 0x359623f86589a4f 0x35be0b482930749) (w 0xda26d1c093015d 0xdcc547436986c6 0x36be1498a0e9b5b 0x36c606a80db1089)))) (q (q (q (w 0x36d64a78d771349 0x167a6dbcab30075 0x17a44a6459f834e 0x20243c58db69b73) (w 0x15ec0d485871026 0x6241774db78582 0xbbe1a687230d5e 0x24f26dfc6430a91)) (q (w 0x37464998dc198da 0x342a338c6430ce1 0x1c6c38c863b0c72 0x19c4c64d0b9392) (w 0xf7418c80489baf 0x165c2ca86ed02ee 0x377e35b8e2a8093 0x300c1e386990091))) (q (q (w 0x2ab2024c61f0d6e 0x21b436843c780ee 0x2acc4fb86d0955b 0x2f1e5e385ba9bdb) (w 0x119a024c5e50091 0xfdc6df44678a86 0x18a61ee86289b7f 0x8d2338c4870ce1)) (q (w 0x1c46eb4e058c4a 0x16d632185b49baf 0x19a2620c5c51881 0x292c55d4e178c8a) (w 0x2bd4712c3a11c37 0x92c2cb4e2b86da 0x1a443498c030856 0x178c38f861f0d6e))))) (q (q (q (q (w 0x38fe4fb8a469c5b 0x3832720c0dd01f1 0x29dc4aa4e4581ba 0x2f6e5ed82449c9f) (w 0x2186676886119b9 0x2a3a729c3731179 0x294272dc3a90f52 0xe1272fc707088a)) (q (w 0x146464e438593c6 0x5d439085770aea 0x278e31a8c2e8a33 0x3e2617c1a305b9) (w 0x386c59b4e6180e2 0x113e22785cc9c37 0x30722e6c6c90f39 0x374677479d8596))) (q (q (w 0x33be2f28d16983b 0x4ba68bc5d91b7d 0x1714484412f8d62 0xa1e39282869213) (w 0x39622dac5d90b69 0x170c1cc4dbf8d56 0x1861e280608733 0x32321cdc5c30735)) (q (w 0x1aa42c54c8d8d5a 0x35863558d608b17 0x5325c2c6a91709 0x31441a2400f801e) (w 0xd162fd8614829b 0x278a0d9c5fb0365 0x31445f246158bfa 0x20562e2881493c7)))) (q (q (q (w 0x32ea36fc69d0dbd 0x17146db4be598a2 0xb1e1ba82c69977 0xea5edc5c317b5) (w 0x171c3ac403b8352 0x22e0ab808a8eb3 0x12e2250ccdd0941 0x1aec29182e90d46)) (q (w 0x29543154db786b2 0x1b6c2c6870b04a6 0x1c1c34a84b50892 0x1abc5d986910a2a) (w 0x1ab412042538e42 0x5460b981508483 0x308a2c6c6ad1975 0x18ae0e78af114ce))) (q (q (w 0x35aa578c17b0201 0x1a045a84cbb82ea 0x18cc5478c4f10da 0x39661658ba296a3) (w 0x3812731c48d1869 0x1bbe385870d0dde 0x38160b58c1d01fd 0x19a2733c5391b59)) (q (w 0x31041eb860b1c7a 0x27d43d48e668cd3 0x2acc3c3803a9c7b 0xbf426685ae9cd7) (w 0x39b60eb87a7102e 0x39be4a18db91c29 0xbfc2d6c4cd0b59 0x27d2738c7a7102e)))))) (q (q (q (q (q (w 0xdb471e4e738f52 0x338629e8ce09c7b 0x3273ac0670831 0x80a73bc48f090a) (w 0x386c1d04e798b8e 0x371c2668e4a9c37 0x21b44338b4f1032 0x169c6988dc69cf7)) (q (w 0x39ec54784c90996 0xdb42bd86330b86 0x2f0e4f28bc28997 0xbfa73dc06b01f1) (w 0x15b40804e7d8f52 0x3a0635289ec9cff 0xdb431f8cb11abd 0x142c29e85729963))) (q (q (w 0x38ee2428e3a9d07 0x3a1634986a10611 0x3422743c3ff07a1 0x31c6e34d0981b6) (w 0xb6c0d7892e9d13 0x2942497c6ad1276 0x147c61a493b8dda 0x12b45494e8b8a1e)) (q (w 0x2f8c67085729d1b 0x26b43948a1111a2 0x66c1854e8f92da 0x1e409c4e91833a) (w 0x15f42e98b0680f3 0x143c28f895c9d27 0x1bb405e895c9d2b 0x6fc5b84e978d36)))) (q (q (q (w 0x1b9c27441bf8afa 0x1e4a274c535094a 0x117a29ac325066e 0x21fc607445f8d5a) (w 0x2a144f9487f814a 0x24f9ca93096e 0x1a416081a90346 0x147c607400185e2)) (q (w 0x1d8c06241a38a1e 0x2c7a062c3c50e7a 0x21da39ec37903a2 0x7523b1c28f0526) (w 0xf3c45041d581a2 0x3400b843107a6 0x145453248a18026 0x2e5c4724a858e4a))) (q (q (w 0x20c63ca883096e3 0x1d2244bcc95112d 0x14d629a80c10186 0x6aa634cc690355) (w 0x2a6c22f4e998582 0x3a6e6bd87a7023e 0x87209bc523026d 0x3a7649280770bc2)) (q (w 0x2c1274fcab304b9 0x2092582c6950d2e 0x12d2412c2db058a 0x1ae42878ea18956) (w 0x117c061803a9d47 0x1eac54d87871036 0x2b1a752c2c10f4e 0x5cc5f34ac780ee))))) (q (q (q (q (w 0x1a5435183069d4f 0x88c11383949d53 0x250c196889c9d57 0x1d544df845e9d5b) (w 0x163462088130f16 0xb0435685c50352 0x1b1c3fc458d83ae 0x163456281aa8ff3)) (q (w 0x38b43694eaf8582 0x1ae42918dfe9d63 0x3ace36585b49bff 0xd0c5ef817719c5) (w 0x1bbe5ef86ee8687 0x15ba052c1890149 0x10c41e94ce3891e 0x3ade159821a9d6b))) (q (q (w 0xe9214fc29f17bd 0x12b46c54bdf84fa 0x3ae66ec84b901f2 0x12dc06d80d5079d) (w 0x148c75ccdd91d72 0x19c62ec86709d77 0x8d25efc37117bd 0x1d42094ebd8542)) (q (w 0x3b0603a841a9d7f 0x37b26f5cdeb05d1 0x9dc46d4ec383ae 0x3b160e78dec84ef) (w 0x2392763cae9118d 0x20960d481ab104a 0x18d631a83ef1419 0xe9a764c6cb1605)))) (q (q (q (w 0x3aea765c331050a 0x233c48188af02d6 0x18cc51d4ecd8d72 0x3b461be871a9d9f) (w 0x12da75dc6b91d75 0x17b420d4987930e 0x3f2769c3df00ee 0x3243c44ed59b62)) (q (w 0x3b5e24487e08f13 0x3aea76cc69f0c51 0x12246d14ebb82d6 0x19fc26785a69b47) (w 0x3b6e2f68b06899f 0x38e41ef8e87082d 0x16520dfc1bf00ee 0x6fa220c4450882))) (q (q (w 0x25920dfce930332 0x3b6405e4e87809a 0x105c23084070026 0x1ae403b8ed31d46) (w 0x341e94ed987be 0x3b6076830e9dbb 0x3b7e29c80cf16c1 0x27dc72584c9151d)) (q (w 0x12440064ee19566 0x321c1764ee3890e 0x7c40764c878e1e 0x7c6318831281db) (w 0x3b960e283eb0b39 0x3b9e38f872712d9 0x3ba622f85350355 0x3bae19681671705))))))) (q (q (q (q (q (q (w 0xe162e283850489 0x12e23cbc7470f2d 0x2e3434a88eb0e06 0x1ba42504eed8d72) (w 0x255c76488d09ddf 0x3b26483836d06e6 0x3bc60b3816910dd 0xcb41d38a330355)) (q (w 0x2adc6854a3382ce 0x342e76f87b0956f 0x321a779c36d121d 0x1a6c3518e010892) (w 0x148c1ac8b7f096e 0x1ac68f44498d72 0x5c46c7810101f6 0x347e0728a36990f))) (q (q (w 0xc241698ccb105d 0x3bd625484d6905f 0x328414785f5123d 0x30ca650c5c1138e) (w 0x177c4de89ed1946 0x1c6a619c5c10c02 0xc143c183610a4e 0x26f42d984d89947)) (q (w 0x180438d89ed0a4e 0x38244d94ef78bfa 0xd846338939164a 0xa3c65181cf1dee) (w 0x2acc4fb8c33123e 0x328441e88330f16 0x2c445358967138e 0x1b342fe86af1aae)))) (q (q (q (w 0x301441749b381ca 0x39436683090d46 0x26f425488f6905f 0x17f42ff85c1189e) (w 0xd840e780e518d6 0x16aa181c82f0606 0x17042d989bd1b76 0x136c1f6868d14d6)) (q (w 0x1804181852709b2 0x39436685ff0bfa 0xc0e4178361039e 0x328c43289e91159) (w 0xc2c16589390d56 0x17ec4d989cf0606 0x39436685fd0c02 0x135a181c9511396))) (q (q (w 0x1ad453b45ab8d1a 0xc0e18189988b67 0x107c248864d0169 0x32642af46018446) (w 0x14c42af482f8f2a 0x1f5427f80c48a63 0x2752062c3c50e86 0x29823a1c9af0e56)) (q (w 0xa3c51946158c2a 0x29242ab8ae08fab 0x1e643aa89f710be 0x6842bc85968aaf) (w 0x1e1c40d82030b52 0x18342e48656915b 0xde40ed8d3a91ef 0x2f4c19f81769367))))) (q (q (q (q (w 0x2fe2530cc111792 0x9ac72f4bd384de 0x12ac28586ed0932 0x142e285856f0d72) (w 0x15be31283510e19 0x83a285c53b0a15 0xfd426b420f8d0e 0x30164058ce897f3)) (q (w 0x2fe2608c46b0cdd 0x14fc6b44bf98a7e 0xf3c1fe89529867 0x5c0068bfd185a) (w 0x1a1c2d549538026 0x142c5f188a08b57 0x142e39481891866 0x136426e84f30a95))) (q (q (w 0xe845298e4c89e7 0x161a2a5c36d15f6 0x219c405881903fe 0x17e43198b9110ca) (w 0x7fe30686a90af6 0x12dc25d84ed0a49 0x1d443c44ed8d82 0x21c406a88629143)) (q (w 0x3ec6cd807500e2 0xd441c048638202 0x2ff619c8c2e94a7 0x30b634786a302d9) (w 0x30be34b86a309ad 0x8ce1b686e10465 0xda627c47b1935 0xcec4bf4c67865a)))) (q (q (q (w 0x7c60f885be9933 0x35422dfc32f006d 0xa3c1ad4c9b851e 0x34ee3968a769943) (w 0xfec0cd819f0b75 0x2e0a6a8c8ed0d92 0x1ab419781ab0aae 0x155e1b682c10352)) (q (w 0x1b526aac5f11aa9 0x1f2c3c846d58bc6 0x213a72fc3f31ad3 0xbaa77bc9030c66) (w 0x3be60cc819d0d6a 0x23e446b85df1aa1 0x21026a8c6331b92 0x31b41e388f10aae))) (q (q (w 0x210c6a888490bde 0x545f687e9109a 0x354626080110016 0x542e88d831ded) (w 0x215a77bc0110016 0x3bdc4858ef91aa2 0x440058015108a 0x35544244d518d8a)) (q (w 0x6ac082827b11ae 0x1eec3aa89e9073e 0xcbc38b886d10ca 0x210c42b836d0582) (w 0x2fb43f48ef9109a 0x5442286e11aa2 0x9da6aac0110016 0x207c40a87bb045e)))))) (q (q (q (q (q (w 0xdb42dc81d7051e 0x2134421884f1206 0x2fb43f485d11b06 0x242c3578a7b1082) (w 0x2c00a88451aaa 0x8be6a886c50022 0x85c6a180730571 0x66c0cc8011044a)) (q (w 0x30741c842b98456 0x21343638a8d1d22 0x8ac008800b002a 0x155c48542318462) (w 0xf1c38f88f11082 0x2c00a8a5518da 0x211411885ef0022 0x2c0088ef910ae))) (q (q (w 0x382a1c8c907002a 0x66c36185b70cba 0x1ac40cc85e30b2e 0x7740904557833e) (w 0x1d545958bbf0752 0x1bdc42f87bb169e 0x8c41b686e10582 0x1aac1978557109e)) (q (w 0x165c305861f1216 0xe4447a86b10bc6 0x2114473819f0332 0x3be442b822f11da) (w 0x540058011120e 0x16842fa82b88243 0x484483823105e2 0x206c4368e80845f)))) (q (q (q (w 0xea42e387ab169e 0xdb4117884103ae 0x215c42286330462 0x5400580111df2) (w 0x8be48381211206 0x67c0cd85dd178d 0x8bc47c86c30456 0x1bea090c9070242)) (q (w 0xf5c2c184b709f6 0x8c646088da845f 0x29ca15cc51b1c45 0x102c26e439188b2) (w 0x6642f28b068817 0x17d41e34557833e 0x160e2898bd8878f 0x1976289873114c9))) (q (q (w 0x2c1a3dfc9f70f7d 0x66455a88f50bd2 0x2c1e38841033e 0x359c48180150022) (w 0x2a6c75748458242 0x23b434888431cda 0x1c8c7108d570ff6 0x171c422890b0d5e)) (q (w 0x21046b389030c66 0x440058015078e 0x211648381210582 0x242c427c5c503fd) (w 0x355c42089031086 0x14e41e38d671c12 0x1b1c4da8c1d116e 0x2fb4476819d044a))))) (q (q (q (q (w 0x44005884d0242 0x2c9c4844225802a 0x8944c643c79016 0x211400880150016) (w 0x6740cc88c0844b 0x1aec13b484391b6 0x8c213bc8db069a 0x6760cc819d044a)) (q (w 0x3412112c7970529 0x182c6b6423186ea 0x17743618bc6852b 0x67c0cd819d11f2) (w 0x18cc479419b8456 0x66e327819a8457 0x1e5e2d48d5d0b4d 0x1e7a13bc2d504ed))) (q (q (w 0x211616087991cd6 0x812426c72f1455 0x145c25b48e78482 0x241e1bd8e5a91eb) (w 0x195a4dac53f1de9 0x170c31986e10fca 0x14242b947e58c1a 0x2c0cd898c951b)) (q (w 0x9aa0cdc011002a 0x184c37a4b078a12 0x2f1e2e38ec2964f 0x1eac5a7881b1559) (w 0xefc54c83c2955b 0x17a43588b1297b3 0xf4c1e78afe97db 0x350e359898c9a0b)))) (q (q (q (w 0x350c1e983cf0975 0x27a45944d438336 0x1b0c2ef8af29aa3 0x355629f8bf68bbf) (w 0x29326aec53b17ed 0xa420a4a4d82ba 0x16541278445038e 0x27343c944159626)) (q (w 0x127c0c545958c06 0x2b9c1ea418b8e62 0x1a4c26d8bf701b2 0x212a1eac69f0d16) (w 0x212a26dc0d701c2 0x356a573c06500de 0x1bea589c57b04c2 0x327a5fbc7b313d2))) (q (q (w 0x6aa509c6fb1426 0x2dde54d89e916ee 0x310a5c5c1691715 0xe9a621ca9b13d2) (w 0x3bb26adc28d02ba 0x29ca705ca2b0bea 0xca419e84ff0a0e 0x90c127809a9c47)) (q (w 0x17bc36c409b8446 0x2db2121c6b311d6 0xc425b4b6d83ae 0x39b61ef8de49cd7) (w 0x37a214ec29d0681 0xa3c73c43419cda 0x39e62a28bcc9cdb 0x3a06355832f1705))))))))) (q (q (q (q (q (q (q (q (w 0x30e60148c391cd5 0x32748c5f515e5 0x2eea757c5210a22 0x12525ddc6c90802) (w 0x13c408d44958a26 0x83e1b0820e8237 0x4e20a7c16b029d 0xe9a09ac13506ba)) (q (w 0x1dfa1aec33502c6 0x14ec5e6477f8e56 0x3bde02b84189ddb 0x166a77cc5110971) (w 0xf7c2f48de90d3e 0x178c38f8eb08b37 0x3bee3608e369d63 0x314524845d0e2d))) (q (q (w 0x84060804113ee 0x2cdc6f085070f62 0x2bd45b483a11d02 0x1aac1b686e10582) (w 0x15ac30340c5866a 0x2a8a283cdc50976 0x27144ea86330526 0x22441b68c6f18da)) (q (w 0x5d40c3896f020e 0x130412981550312 0x2fd41d489c4820f 0x181e3d889bb13ca) (w 0x2952083c10701f5 0x94c2a889d50e86 0x31a4303839e9dfb 0x402303c2c1051e)))) (q (q (q (w 0x234c06a817519ea 0x271477e81071c7a 0x29ea083c2530d4e 0x41c4d08cf58d8a) (w 0xac63d410784a6 0x23d46cd81010972 0x181a63dc17f0a2e 0x31ec77e8927122a)) (q (w 0x94c485836d020e 0x34340e78ab8820f 0x3f42b5805b0972 0x29ac2e08a7701f6) (w 0x30c463789c48c0f 0xa3c30380e51342 0x245453b8743124e 0x234c0ac855106e6))) (q (q (w 0x256463d88b31bce 0x29ec129890b020e 0x94c08389590d8e 0x2e242b58a2a820f) (w 0x181e53d86950972 0xdb41cf88ad0f6d 0x367c0eb86330b8e 0x27144ac831d17ae)) (q (w 0x23ac367816d0a0e 0x1a5434b86c30d8e 0x20843a1828f0e56 0x249c2a881071282) (w 0x402367c2530c0e 0x12e4638856b081e 0x365c2b584b68e87 0xf4c5af88c11b36))))) (q (q (q (q (w 0x1d0e3a186a3095a 0x1d0c61c85930a0d 0x20843678af30a0f 0x242c08389410c0e) (w 0x103c6e5410784a6 0x385436b86950976 0x94c083896f1412 0x57470741078aa2)) (q (w 0x1b3e63c8a128c0f 0x13723a1cd330f25 0x10a429248ad81b2 0x17a41e54429883e) (w 0xff41fa800c8797 0x2456244887887fb 0x13ac2318443181d 0x2ae65da892a9427))) (q (q (w 0x24a41b08ba31175 0x1b84523871918ba 0x2ed61b6835a9747 0x15cc2458509181d) (w 0x2f5e24a8c9d0aea 0x145428c8e8310fd 0x1df228cc1750e42 0x1bda43fc7e5181a)) (q (w 0xf0418e83610c82 0x183443f827b0786 0x2f5a320c6e10d52 0x292243fc72b02ea) (w 0x24da5ebcc79162e 0x1ea45104c0d83fe 0x22ec713893118ba 0x24340eb887f0bc6)))) (q (q (q (w 0x1ac453b89291ab2 0x21b261cc12f126e 0xebc5a884550f9e 0x30e449e85c7051e) (w 0x24340eb8939125a 0x24c409789371ab2 0x24a41b686d30d8a 0x385449586b114ee)) (q (w 0x14e45a847cf8bd2 0x24f428c85c71176 0xdb43e789411d62 0x3854362892b1262) (w 0x24340eb85e90da6 0x29dc6ac89371252 0x2bba097c6b1025e 0x18cc0eb85c7042a))) (q (q (w 0x28fc1ef8bec842b 0x146634a86930d62 0x85448685eb0db2 0x21b45a788671032) (w 0x1c844a0836d075e 0x1cac49e872f1256 0x24a2097c6b1025e 0x1ea097c12f1c12)) (q (w 0x24da03dc4230a36 0x402097c12f17ea 0x1bc1498879030e 0x146e1498c5a842b) (w 0x29aa3e7cdbb0b71 0xa3c4948abf041e 0xe6461181cf03ae 0x24f42e18e151256)))))) (q (q (q (q (q (w 0x4bc49a86db0e56 0x2afe0d08bda841f 0x243403782150432 0xe6461181cf041e) (w 0x24f45d2860d0b86 0x24d435486db0e56 0x24dc70a892b025e 0x1a54701420f943a)) (q (w 0x250453487210da6 0x14546ec420f841e 0x2fdc1ae42159282 0x277c4fc8b84943b) (w 0x1b3c5534bed8dc2 0x31e43f24c3982aa 0x32760978935051e 0x3274495872f0c81))) (q (q (w 0x13ec2a88d0f1872 0x24dc2fa890d00e2 0x17bc49e860d0bba 0x8540978935041e) (w 0x1b1477a420f9bb2 0x374261cc931042b 0x24aa64ec55103fe 0x24f41c9864102b2)) (q (w 0x24dc64e890d19e6 0x1d4c49486d70d86 0x144c53b89411136 0x170435985150a2e) (w 0x1584293812f126a 0x158e2b086db0ac6 0x13ac29f8513181d 0x38422b1c5631262)))) (q (q (q (w 0x1d4e107892917e2 0x2fc45d9856701f5 0x159e10789290d8e 0x1b845248c791ae5) (w 0x19043618936993b 0x24ac5538ab90e5e 0x4bc49a8551193a 0x31ea2b3c5670a4e)) (q (w 0x159e2b388db0d66 0x293255cc1871985 0x1cac5324a4d851a 0x29962b18567127a) (w 0x2a9c5248a4b0c0d 0x149c2a8837b14ca 0x21fc45d8cf3121a 0x24f43958ab910f2))) (q (q (w 0x24a22b1c5630ace 0x24f439585630e96 0x29a408345638ace 0xa4c50e45638ac6) (w 0x5fc43c889b18f2 0x18342a88aa7030e 0x35b22b3c12f126a 0x1aa42b18567183e)) (q (w 0x4bc49a81070c1a 0x1acc36d85c1127a 0x159e5d986c3126e 0x1a542b384fb0321) (w 0x158c35986db1766 0x159e3598ea08323 0x370243fc0d910ad 0x21fa0c8c1910c9e))))) (q (q (q (q (w 0xe64725487f81c6 0x35241f68937143b 0x299646d887f09b2 0x22ec43c8c7919ed) (w 0x282c0aa818702fe 0x1d4c63c4aa781fe 0x24343b187650fca 0x24dc1cc807500ee)) (q (w 0x1cbc49587211282 0x24d40c8872b127a 0x9ec5804753825e 0xdb40eb877d121a) (w 0x1d4c5538bf11252 0x170c1cc8c23039e 0x29944988937174a 0x1cbc49587211282))) (q (q (w 0x83c2b1872b127a 0x287c0c8812f126a 0x6462038584825f 0x2e2443c81850e71) (w 0x36cc486847f1456 0x183429586e103fe 0x24c409789330de2 0x287c49b85c30c9e)) (q (w 0x86415281cc83ff 0x34240e7818d0436 0x2a4c1b683e1019a 0x1a54494892b15fe) (w 0x2e2453785f50e46 0x4bc51580771d22 0x25042c08a1f126e 0xa96531813e841f)))) (q (q (q (w 0x1dcc0e9847b08ee 0x21b406683130662 0x22ec73383731862 0x5540bd81711136) (w 0x24e449680750202 0xa3c319852b0b86 0x22ec06e89288ac7 0x11fc189837306da)) (q (w 0x170c063856310f2 0x158e14786330a56 0x12b436382d30e01 0x19c10988571252) (w 0x3f40aa805b00e2 0x24ac147856301f6 0x170c09789330e46 0x158e2c085a10afe))) (q (q (w 0x40445d81731255 0x2404207837b06da 0x1b6c34a892915fe 0x1acc2b18bb314ee) (w 0x18cc09789330a56 0x24341078dfa8ac7 0x24cc4a0852b0ac6 0x174449b420f825e)) (q (w 0x29d2107c941041e 0x158e4a08a690e46 0x1e3c69a86e71755 0x1f3a2e8c7c90f96) (w 0x207c5a781d7197a 0x69425047018b72 0x15141fe84dc8943 0x3c425485b1170e))))))) (q (q (q (q (q (q (w 0x19d42508ad88ea7 0x313c4348bab1476 0x206c1bc837508a2 0x3340d188091066) (w 0x2944761857b0eca 0x2f40eb852b126a 0x17042f4893d174a 0x1a4434a89291262)) (q (w 0x29dc2b186db14aa 0x24e449687231aae 0x94c499890d14d2 0x68e50f89371282) (w 0x171c1b681d716a1 0x83e10789348943 0x29a436386d90bd2 0x24dc29584a11252))) (q (q (w 0x25041298933143e 0x158e48681a31256 0x236c3a988f31175 0x1c023c7c90d051e) (w 0x24d43c7892906da 0x158c49886c50fd2 0x24ac17a893d174a 0x287c49989370346)) (q (w 0x68e4a0890d04a6 0x158e0d18a6919e9 0x1e3e0d18b9d1281 0x1e3c49e8ed9041d) (w 0x17d42b189310bbe 0x1baa0d1c9410346 0x2b02107cb4f1032 0xa8c0e6456386e6)))) (q (q (q (w 0x2e1438a89348bbf 0x1ffc3fe89e913ee 0x1c5607889288dd7 0x14cc606895b18dd) (w 0x17240d18def1176 0x1fa449a8d67127a 0x2fb427d8dd88f1f 0x39445d89290a66)) (q (w 0x24323e5c0df10fe 0x24d43e5878f1d22 0x24f40d187e90d8a 0x1bac2af478f9ace) (w 0x226c43c850508fe 0x1b840aa817d030a 0x1b8437547cb8346 0x2df468446eb8346))) (q (q (w 0x11fc2af815f1176 0x1f3c45081008f9f 0x14ac3e580fb0dd6 0x359c49e878f1262) (w 0x7fe0ff89348dd7 0x1e3c37584fb1c66 0x1bae0d18d67127a 0x219a3c7c5c319d1)) (q (w 0x83e38b886d041e 0x1b62375c6eb127d 0x65e36181970d16 0x27dc2e8c5d10f2d) (w 0xa7415447cb9566 0x4bc499429d978a 0x2772154c93f0dd6 0x1b346bf46eb9876))))) (q (q (q (q (w 0x215e1f18d228f9f 0x110c2848485181d 0x25063648ef49203 0x24ca4adc5331515) (w 0x28642af49019202 0x29da50cc53306e6 0x13d45d189290d1e 0x1ff44fb81a30a56)) (q (w 0x37c50c88ba9477 0x29560d186c5179a 0x24c42958a3b0abd 0x37c5e64a5594aa) (w 0x144444d4a658d8a 0x11d452a8a6982ce 0x24fc4808a1309f6 0x24aa52ac2a91256))) (q (q (w 0x24fc48082a91476 0x13ec23a816914ae 0x245448082a91256 0x30e42218a55181e) (w 0x303c230893f1426 0x24a248ac44314aa 0x28ee0d186c709ea 0x24042a882a90e71)) (q (w 0x245449f81a30de2 0x24f470481fe94ab 0x24540d1898f0cc6 0x7fe49f89290982) (w 0x21ac4018a690abd 0x303c27d852b09ea 0x68c480844308ea 0x7fc154892b127e)))) (q (q (q (w 0x8520ffca55090e 0x1c5445d491588c2 0x31c0b38a190a96 0x1444734889b18f2) (w 0x303c23a81a309f6 0x7fc4988443122a 0x24fc154892b1202 0x27dc30241ff9426)) (q (w 0x2b8a2a5c6331566 0xfb42d3460588fe 0x128c33f84d70b4f 0x174c13985ba8cff) (w 0x192c36483fb0afa 0x19c20942738c92 0x19260388d8a8b77 0x862325c1a3127d))) (q (q (w 0x2fb22efc21b0bbe 0x10146fb47158a72 0xb4c075830a880b 0x1c443f48bb8d9a) (w 0x13742048abc9203 0x2404254893f0d8a 0x284e60288349203 0x21fc49f83e11579)) (q (w 0x2866533865490ff 0x21fe43f890101f9 0x354a131c2630f25 0x1acc25a49018a22) (w 0x295e1b6876894ab 0x23ee40589e911f5 0x18cc2e18a130cad 0x5fc004807a9427)))))) (q (q (q (q (q (w 0x299e0718b3080f7 0x29a66d68bb11c95 0x3ada537c0df070d 0x7c1ec4a7580e6) (w 0xdbc1b2874687b3 0xdbe25984ee86cb 0x12ce0cd85571205 0x1672277cd431091)) (q (w 0xfa635f81c507d2 0x2d32076c6cb01d9 0x1afc64a8b570382 0x155e29c8aa28383) (w 0x231a424cc3718b1 0x263a545c88502ba 0x1d8c4914aa78bba 0x14242898c3495b3))) (q (q (w 0x2c061688a9895c7 0x2c0a1aec28d06b9 0x124420d4b318d82 0x222a5a8c3db0923) (w 0x67c0cc861f0bca 0x1bda0cdc19b1206 0x67e199839f047a 0x9964ee82651471)) (q (w 0x1bde284851312b9 0xdb419a8b67073d 0x240e3918e209117 0x136a5b3c6c51719) (w 0x1b0453c44db81ca 0x15162a28a6494f3 0x18a213bc2771cad 0x144c67146298d6e)))) (q (q (q (w 0x6fe2f681be8d6f 0x41a532c6bf1dc9 0x12bc6ae41078d66 0x12c625888ac9747) (w 0x29d22cdc6b30b35 0xe0c0e048ad8be2 0x29d60b98e408383 0x122059c6510165)) (q (w 0x1c9c37740498e4e 0x1bbe3608dea8ca3 0x24525e2c6ab17f9 0x17f4418491588c6) (w 0xee160803a9063 0xd0a5f8cc51194d 0x6fc76c43438e4e 0x29863988a60837f))) (q (q (w 0x310a218c43112a5 0x1b0476449538d56 0x2dde3548b7697fb 0x2ada412ca9b1049) (w 0x306445e4ab799ba 0x30360c48dbc980b 0x286c2b84c1f8e62 0x342774c398aa2)) (q (w 0x27f628289fc9877 0x40260dc2231835 0x25944658c4382e6 0x2cb427a89e718a3) (w 0x399431881970d66 0xdb4628419780ee 0x5f45c44b2d86f6 0x271445188ab18a3))))) (q (q (q (q (w 0x25947438723126e 0x1aa458b4c598aa2 0x13ec4e289b1032e 0x29047058661063a) (w 0x1a5434980771b42 0x29ec36289970d2e 0x2a4c4e24b178d66 0x31e6196832f1156)) (q (w 0x31e46f080c71bf5 0x1a5458b89370582 0x1dc535894f165a 0x26c258bc6b314f6) (w 0x232c4e08b2d8726 0x41c679826b1156 0x26942b5817f02ea 0x29ac4a78155162e))) (q (q (w 0x29ec36289970d2a 0x316258bcb890d66 0x27144d2819713f2 0x2c5c4b28723109a) (w 0x28ac53d86c5132e 0xc1a0cbc6b30bea 0x337c1014b17992a 0x364071885098b3)) (q (w 0x7c00e84a698f3 0x90458c8205108a 0x6a42bd82c103ae 0xdcc51288dc803b) (w 0x237621d8b26894f 0xade113822d056d 0x2a322abc3730aad 0x17bc7134a258a7a)))) (q (q (q (w 0x15cc2218574951b 0x51e0a3838e9633 0x23fc26e88ef10d9 0xdb4341867b0946) (w 0x2c9e319870091df 0x32760eb8633041d 0x13e2653c5171bb1 0x2c1a088c1110a1a)) (q (w 0x1eec52b450d8956 0x32f60eb8814960f 0x814101829100c1 0x25ce038897280c3) (w 0x31d4661c0d71669 0x1274159866c98eb 0x10a44be864d031a 0x29041e68b890c5e))) (q (q (w 0x1a5c0da81bb02da 0x2bcc5a98c1b0d2a 0x1342f889910486 0x28aa353c6a7020e) (w 0x13435389918e72 0x2562353c6c1020e 0x1a9c4eb4c7598ea 0x287c31989c499bb)) (q (w 0x2bcc1bd85c10626 0x2ef4475847f12b2 0x1cb41db89d5188e 0x26bc49389d71042) (w 0x234c0c288910312 0x26bc469852d02e6 0x3374360818902e6 0x314c3518bce977b)))))))) (q (q (q (q (q (q (q (w 0x330e661895899bf 0x63c5be8d9b108d 0x2ef666e8bbd19c7 0x15f474983df0829) (w 0x36442344158d7a 0x90c4eb484781c6 0x27543d889d9063a 0x2e5417f828f13ca)) (q (w 0x3374493815906d6 0x287c4eb4cf5823a 0x31c67a81d7138a 0x3374493897d11a6) (w 0x290266eccc3023a 0x275a67ac4ab0a12 0x338a67bc9af020e 0x4345cc4ce39712))) (q (q (w 0x1b04256874d0226 0x37ec0c789728227 0x20a44eb474d81fa 0x26422180ab056e) (w 0x306c1af84ed105a 0x1a545de818d171e 0x39ac25d81310852 0x23045af8cf918ca)) (q (w 0x3843ce82e91342 0x330c07282cb01ae 0x1544360895918ea 0x338c3a680f719ee) (w 0x302c1f088468133 0xa345ca42b78e9a 0x27140bd81d71122 0x30a466e8a1f1166)))) (q (q (q (w 0x25bc1b589d7056e 0x1d3406388d302aa 0x249c04c82f119c6 0x367441089d686bf) (w 0x2ef44d08c0b108e 0x1d3407b835f1586 0x4c463e435f99c6 0x17d44c882431982)) (q (w 0x1a9c360814d009a 0xd7c4eb82b71852 0x1d3407b809905e2 0x338c67b85511216) (w 0x10a40c884ec8133 0x1b046ec83e118de 0x3dc06d8cf70aa2 0x2640b580df12fa))) (q (q (w 0x2663a689d719c6 0x1b0462980290b25 0x90e3468592829b 0x106215bc37b13e1) (w 0x6841d8435f87f2 0x183417482eb063a 0x18645fb83a68763 0x992353c2850666)) (q (w 0x4bc49f474d8a56 0x177464785b69053 0x15e4318893f0d86 0x20e449b858711ee) (w 0x216c3f2878b101a 0x694199885f10b2 0x183435485c9167e 0x61456f45798dc2))))) (q (q (q (q (w 0x20a439c8e308b6f 0x24dc32586f10c9e 0x24aa361c93f072e 0x2bfa361c6c30552) (w 0x74c2d447e58d2a 0x23743e846378c6e 0x1d64301855308b2 0x392c5d2877d109e)) (q (w 0x24b449c86e10af2 0x168430686a90c9e 0xe64147864b0d86 0x192c30686a91426) (w 0xaa4495828f0d86 0x116649e85e9126a 0x3af21f3c3e7096d 0x11ac59c42ad855a))) (q (q (w 0x15e63588aec8aa7 0x21b2325c075175d 0x17bc22c46c3960e 0x106c0ff84b688b3) (w 0x226a414c5e907be 0x1b0c27a48dd95e2 0x21e445088dc8d87 0x1acc53589290d86)) (q (w 0x24cc154892b0346 0x21fc4988459025e 0x11ac6428b4890f3 0x1064607831b0dea) (w 0x4c409689e90dc2 0x51c35481ff0a22 0x24d45b784b910ca 0x1a5c51d8b891bf6)))) (q (q (q (w 0x263c41486910d2a 0x2bcc3598adb1322 0x21e448680770bea 0x4bc49986f111b6) (w 0x24c4154892b0346 0x24320ffc89b10fe 0x116636c8a7b08b2 0x21b449487bb15a9)) (q (w 0x1acc22c8a3b0d8e 0x24ac19a887f1262 0x24cc0d181ff0552 0x172c3e7412f825e) (w 0x7fe2e984148347 0x892154c68f16f1 0x89632a8659047a 0x384a097c12f127d))) (q (q (w 0x32440bb4415859e 0x1aec1a6899b02ef 0xd3435d817688b3 0x300c66d81c882ef) (w 0xb94755869d0d46 0xf0c0b98ce51b42 0x1c9c1a68177077a 0x23b422c804d11da)) (q (w 0x172e0c4804c88b3 0x2f4c563465594be 0x23b432a8b570b96 0x172c398804c8b97) (w 0x195666f8c7c8b97 0xc363ce84db0619 0x7445a7878b18b1 0xd0e1a187088f3b)))))) (q (q (q (q (q (w 0x4ba414cb57025d 0x10ec5a54879869a 0x38640b8888290ff 0x264c0638d6f168e) (w 0x268433e872105f6 0x21a41d789ed151e 0x226e1b687b70f56 0xfb410d8d470831)) (q (w 0x20e42d48e4b039e 0x28ac2fa889b1036 0xdb4380891700ee 0x16a62bd85c30c66) (w 0x1c065d18d550025 0x226e346869513c5 0x2eaa450cbb11959 0x38c20248db97c2))) (q (q (w 0x1b0407b8cde880b 0x23de6b388ce91bb 0x2c7a410c821025d 0x5f41b088af1d4a) (w 0xc7413d83c3077a 0x1ab40eb801d0e8a 0x17744db89231382 0x1b6c3fd8a2b0b82)) (q (w 0x185c21745dd9ace 0x7412f827b047a 0x1d142e281d70b1a 0x10be35586e10582) (w 0x5f42178a1f1381 0xf140d48ad1115e 0x1cbc4d582c1138e 0x177439189d50dc2)))) (q (q (q (w 0x16f230bcd6712aa 0x23dc457853306f6 0x1cbc4d5817302fa 0x359c2ee872313aa) (w 0x185c5c489229217 0x185e6b389551216 0x32d427780d516f1 0x248c0eb8b2f119e)) (q (w 0x24361608b7d1712 0x354277807110ad 0xdec4678cb501f6 0x14ac48688af0b7a) (w 0x1a5434b89c1133a 0x36345fa85e90fd2 0x27544858617136e 0x177439787231356))) (q (q (w 0x13ba2eecd6712aa 0x215e65a861781aa 0x27f43fd872f1355 0xb3c5c4899d1b3e) (w 0x242e35a8d6701b2 0x242c486cd9b09dd 0xdec0978b7d1ace 0x366c71c80f49217)) (q (w 0x215c35489b71856 0x242c457492996fa 0x4bc6b3831d0696 0x359c4aa89290eba) (w 0x163c46c490b825e 0xd366ab834d0e46 0x3ec42b890b11ed 0x4bc1a689d516fa))))) (q (q (q (q (w 0x1be22c7cd670bba 0xf14045833d1c9a 0x11f41bd85330dc2 0x1dcc5a7850512b6) (w 0x279c43289e910da 0x1bf472f8cac91b3 0x1aa42bd863f19ae 0x248c2e089b70b72)) (q (w 0x26743428b670fd2 0x206446c8c150196 0x2194433847913d2 0x22bc28289e712b6) (w 0x5f44d5888d11ee 0x5540c4818502e6 0xd344ea86e10b1e 0x4bc35a8c6f1382))) (q (q (w 0x359c4e389550bba 0xb2c1db8e128197 0x10a4203434d8b66 0xf846ec858f8826) (w 0x35c07b84ef154e 0x157c23a80e501c2 0x14cc451885d1006 0x22bc4ea89ab0a0a)) (q (w 0xc5c53545b382aa 0xd84184868f0d46 0x4bc2d985bd0d8e 0x23dc4578533069a) (w 0x6240b9817d1356 0x359c06582f713aa 0x13ba2d9c0fb062f 0x359c2d980d716fa)))) (q (q (q (w 0x32e06583171bf2 0x1ef218bc72f0e95 0x2b346df45b38dc2 0x14f408845b9978a) (w 0x2e1c34b8ca48223 0x3aba074c0e9021a 0x28046ec86871a7e 0x12a452280e909de)) (q (w 0xfec2dd84ee81d3 0x19c27745bb8006 0x2e6a2eece6101f2 0x274a342c6c11b9e) (w 0xb4c27746fd8196 0x33fc66588df01e6 0x13ba3dec0e50952 0x112c31748d981ae))) (q (q (w 0x18be1fa89b48897 0x12e477d8e6b07a5 0x1b343a948df8d82 0x108628084208ea7) (w 0x350a47bc107135d 0x1c32485cdd91c6e 0x2414097470d8a3a 0x22a46e4889e920b)) (q (w 0x2dc427d8b769253 0xe0e1c18c249257 0x2682496c18516f5 0x350a498c95f1b92) (w 0x4046cd80d700d6 0x24d60bd893381f6 0x12f249bc85b199d 0x1834354880b13d2))))))) (q (q (q (q (q (w 0x24e65c6812e897b 0x277249ec4ad0c91 0xb3c176493f9496 0x1f5616087d485db) (w 0x3e473d806307a5 0x4d404980a680c7 0x1acc12184b8814f 0x202c4f48b54826b)) (q (w 0xf9a1e9c60d0d52 0x3ea1f3c00d1d5e 0x3042eb46178c2e 0x175e7758b370042) (w 0xda406880210e91 0x1f1c16e82df191a 0x2d3c3aa8b1f05fa 0x8616082f100d2))) (q (q (w 0x353a16fce151325 0xcd46a74369865e 0x1c6c3d48dc692e7 0x135c26e8527018e) (w 0x1ad436b44d786da 0xb043d2497d825e 0x9f4634861a8f4b 0x1f4436e8827043e)) (q (w 0x1c5c273843f08ba 0x2b846668d611492 0x1b843d2885f10da 0xcbc16082f100d2) (w 0xc74093421f8d56 0xafc61b8c0105f6 0x13bc5e78d810202 0x49e06380d501b6)))) (q (q (q (w 0x1d543ce81d51dd1 0xb041788069169e 0x1a14097445d8352 0x186e06f8cd489cf) (w 0x12f2342c4ab1df1 0x27a430688fb045e 0x87e1b6821e845f 0x185a3cecc07184d)) (q (w 0x185e0b88d8f1b02 0x1f463548b1b1ac1 0x233210fc6f1043d 0x19e432d858708f6) (w 0x291c4e881b30cea 0x27dc4058839192e 0x1edc2fe863b0c72 0xe9455187b10f66))) (q (q (w 0xdb414782f100d2 0x1d244e885948367 0x3043d8804113ee 0x2bd46f081af035a) (w 0xcb47758e1b0742 0x39dc6a0463982ce 0x12145fd8edc8c77 0x3475a4827891e)) (q (w 0xbb405a8d62919b 0x2646625892691f7 0x164e5208e6b0b25 0x22924c8c9911221) (w 0x20a4cdc95f066a 0x20e05780a9048e 0x2a600b80131875 0x1a0c33d8c8305f5))))) (q (q (q (q (w 0x13fc539468386da 0x4147118b2889ff 0x4c46641058dc2 0x143c28f80a8919b) (w 0x123e24780a8936b 0x10d643984350cb5 0x1d54407885f0fa1 0xcbc35582dd0f3e)) (q (w 0xabe1578ba68cb7 0x2cec740860b0849 0x412212c32f0d56 0x18cc2e186351366) (w 0x27e466741058dc2 0x2942439c5f90fa3 0x8e430149ed817a 0xebc12286570f9a))) (q (q (w 0x27dc40688390f2e 0x214c42c885b08a6 0xe642bd8b29140a 0x1b842e1860d0c66) (w 0x1cbc0c486408733 0x11d41eb8e2e8f9b 0x27c603b8e43082e 0x18342e18a1d07da)) (q (w 0x18cc2fa857b0d52 0x29042b58b889477 0x29ec09786950ad7 0x29b44a68a2b0166) (w 0x287c0cb8a3b0d66 0x65c28c8d8c832f 0x23da0cbc64f0de2 0x17d42a881970f86)))) (q (q (q (w 0x21fc11c8a58832f 0x91432b85f90462 0x27a441988690f1e 0x205c559881b1016) (w 0x26cc4f883ed1c96 0x15ec354860d0b86 0x250c28c895f12c6 0x1b844c78af318d6)) (q (w 0x1b6c3198d011412 0x193c0cb896512ce 0x21342fa8551143e 0x33cc4b54197878a) (w 0x14660ba8b888473 0x2d3c5d4856b025d 0x14644678bd510da 0x31ac4aa8695133a))) (q (q (w 0x33cc2fa898f15e6 0x65c11c81071456 0x14242b34197909a 0x146628b8e368473) (w 0xd7a2b3c0b31299 0x1f2a1afc0a917f6 0x2e14502885308f6 0x15ec319860d0b86)) (q (w 0x28642e8456b8dc2 0x10742b585010aaa 0x1b842e1857b0bf2 0x1e3a2aac6330c1a) (w 0x11d4405841b07ae 0x170c2fc8db310ca 0x2b5c60d0dc2 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,15503909011),(2,51509329287318229683920250671667920900),(6,119860593524869),(7,68010157747890537482051728),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,287233524986002379870711488553),(16,71946818293846412130159858474379812902),(19,515044718053547161499015979150),(27,436884902009806879),(29,886454532439467932373360123908),(30,8412679160296561352741),(31,136901010202788),(33,1724914395572043808),(36,9335137994714264338594),(38,123158255804585),(48,6003873048563357055581494565715972),(49,7785255670216062550161),(52,1491011),(54,114362498031749),(60,8117414157133615865989),(61,1013422626704695429),(65,515044717463179285298995593348),(67,389300641935207681905832873525591345864708),(69,389300641935232441916208542080267184160785),(71,4422080338314117699579800034803847),(72,16711909591),(75,549707643026093256057979797638),(76,16912916604),(77,9445818460808271995045),(82,1153045214430617793),(83,2810193377895418023255690019546303536714317960),(84,131956026753228),(86,106389051217826614702506001),(88,4219246330294658346999938901147780),(89,4612194981814492127285),(90,8892402627796626940069),(93,141304224317621),(94,16980263117),(98,37782842865465004040388637),(101,16711688304),(102,4169428086951623770150),(105,14429708433),(115,100615985537171),(116,1080985970789310621),(118,8523251546600273862791),(119,1117010915759415428),(121,118211594346631),(130,517288683208218846395313851576021686870045),(131,16711950460),(133,262460819671553603842240454660),(136,9224385467181551575197),(137,9298167918982618857619),(138,1616828004045307942),(140,549711270910478344306795102350),(141,995397782834733202),(144,1573027),(147,40546322097927467645304802080989831209),(151,1474612),(154,136903963091108),(155,1139514070556450970),(160,262460819745340580137078677510),(163,864796144030720151),(166,12147826821),(167,999920074226901139),(168,8191223664072585445535),(182,16376283341),(187,9335137974922249642146),(193,132506252222621),(197,1085491220019945617),(199,12148080787),(200,569519219118942952499522371718),(201,1153027618216845361),(202,1616859344019447902),(203,16711950505),(205,16980418723),(206,1335399),(207,940931148534693700615275003949),(209,122060220645559),(213,11363649245956354228265),(216,10773132750418941878276),(217,2292169807269766153997007519555616),(223,1139538264443240617),(224,8449478085502700003490),(227,810742502202318980),(228,1026915284316102788),(229,1026919682362613892),(230,1026919682631049348),(234,11437373169107428777991),(239,257522055762161382530610438152),(247,1040432131183337631),(248,334876235092896582349216184136477130080304),(249,819750800968704134),(250,1035927981531660455),(251,1035923583082487942),(252,1035927981128999046),(253,1035927981732978822),(255,76171182113334439884259496),(262,711654512695975969),(263,36876296250373396186456102),(264,4612122903329062166566),(265,257522660409538627833044402184),(266,136904097587398),(271,37783064393032572460245033),(272,1769972931565568044),(274,500914421684389411279827512961182669799440),(276,14429716639),(277,4169428084750654242847),(279,15385147569556574478396),(280,210014103363639),(281,37783101282017120587538480),(282,102266259734690),(284,136904298946756),(285,77380587593332631719485585),(288,10957829906074121445417),(289,14161453220),(290,107598678099293235598630948),(296,122060220457095),(297,16980582625),(301,402911936814960922834865905627892243546116),(302,886396201694690895436865437737),(303,549495783079452719),(304,13208337187768711503919),(305,14905469169393964777511),(306,210015110283311),(307,122060220588179),(309,15369732306),(310,131957436063921),(312,1031430429688086685),(313,1080995317578129614),(314,122060220211335),(315,1139547607875887264),(319,14610298723676822274079),(323,139104395993245),(330,586821361833286796503920902224),(331,277330607695589446404865884176),(334,77378373722796522057474193),(335,9335137974922786513058),(338,26125523834744543262775689672621798926481331822614),(340,9039850439461139824787),(342,1085469776657268881),(343,9445602263832808628369),(347,14094708639879320035350),(348,1013431975707672733),(349,1080969475564830864),(350,123160269340830),(355,4280140074941199900727),(365,1387141674136010772),(367,9187523501481603629142),(369,14130714927699797540944),(370,12617949348),(374,1098981675319459987),(375,1139547610023469237),(378,16980582641),(379,139104932602039),(385,7181353014),(386,104465886920854),(390,9076829513045654282326),(392,1139547611097530583),(393,34156213156235533949059120),(395,136904298733751),(396,9445818463007429746864),(416,1044961019712307332),(417,42540427933790804815619321815931297954),(418,309519165997544756919495245870),(422,1121502422369738913),(423,4612194981816908087334),(426,37783212016539602115731488),(429,37783101291024319976538160),(430,11806479192864413949969),(431,72544109479557728331432071),(434,14352044306644888551455),(436,309520072249196622269336969269),(439,74357940935342691024519315),(448,869299742987010207),(449,1040437629077045423),(450,2353039321117269878901727427895332),(451,106113543618696),(452,860288145685758111),(454,549703412597448901392638066830),(455,105565935550622),(456,2150170653798176453410861072367660),(457,309519165702383328294594666525),(460,2535588436701638589000376749047873),(461,107599010140683813456879657),(462,26296534901074886576562205),(468,11437445230550093045801),(471,1720443784716410942),(472,4949356131387040072451754554073180),(482,67),(483,126039519651745615099371561),(484,16712081591),(485,136904567292102),(486,1099003665552130198),(487,887298196832829572),(488,896305396087570564),(489,126035128889807458127282244),(490,125909316911319),(492,178125984538633),(498,15369732301),(499,119860593139845),(500,8707894651364148945029),(505,1468220762757849094),(510,981902929958592674),(513,122060220784775),(514,127008023134343),(515,1035945575865442438),(517,9076847541189870796937),(518,990898033041580186),(522,136901815607443),(526,1720442134777831503),(528,309518561313305554164122075180),(530,332154142371945088817990507505539889905696),(531,932334193106534532),(532,1135030266232430748),(533,604186074354943536044875022504),(534,25994783133581884581265412),(535,262724574358443866989537110955257699409961),(536,68010121102126211715170406),(538,61151708623732123861249260337978802217),(544,9003056068993060839629),(548,1139542662422372509),(549,1135037413527888044),(551,130302598054029),(553,13208337187768711651407),(554,20771479608898944531284343423091736617),(556,9335137986467927072854),(557,100616455315519),(558,8782545833105299738314094001070109),(559,11363649242107862130708),(563,77379554422519023688474774),(583,1080987620258488526),(584,1085495067304034440),(586,1153054010859167904),(589,68010268698575905854128144),(592,4169428083101386858537),(595,4501428928088258117663),(600,135254360244371),(601,1876131),(603,1802436),(606,126035128889807458127020068),(607,16846323932),(613,34155954888303853835837493),(615,108202919607636519708975187),(618,69521167678161807717236870),(619,609131486839735665730242666549),(620,122060220711062),(621,100615448461398),(623,123709488226454),(627,118210117550132),(628,1891562427138105370),(630,9298167931629485858972),(631,131951194325124),(633,74357203016031898994720918),(634,14093875475599671697463),(635,16376357019),(639,20771337599837721755952508793843449885),(643,77682486970810315119591586),(645,139103322169537),(646,15369773275),(652,134155519369363),(653,309519165185775417787704139793),(664,106389051208812818512216095),(666,262463237855265752723526688774),(674,136903896260767),(676,1071984270166769830),(677,15237519568823499931710),(678,125906229469331),(681,5192920853160968408155732638793927),(682,63473172387166434569745787505471045698),(683,4058675545121031979039),(689,37783101291024319036784671),(691,564555668651120852798290796597),(693,574445286318491843058616541278),(695,9445872508950931841197),(700,136904567087273),(703,15436906723),(705,140752589529248),(706,995408230879887496),(708,107598678058758090038738980),(709,107599010140684363212816420),(710,3984960646211910934569),(711,41875347376097628528194821716127580294),(713,134155184021637),(714,1000371008327802053104945807404),(716,1062977070777794724),(717,16711983268),(719,51509734935509093791522631834990166022),(723,13208765033582005379170),(724,616558821264896846511697567799),(725,134705074331846),(726,108202698242201286250643479),(727,108202919607636518030991401),(728,16980304077),(729,4612208495364099522620),(730,1108018014988288207),(731,12953239697),(732,37783433282871452972195881),(733,8855477605105967595652),(734,4612122919272450531357),(735,563003284097769503),(741,8892294519963281334358),(742,130857387729111),(743,139104932995255),(746,609134207402548785087855706262),(747,86810366557055193599813905981066737273236313717530630),(750,131952133980306),(751,574473094121388434720839237764),(764,1720443784716410974),(768,8892375605099149762725),(769,1819512527936544812),(770,106389641527148872808505361),(771,11806208975237504294929),(772,14765072517),(778,267897727153599900899482910248017527917375774766809092),(779,16107430033),(781,118211393142943),(782,307042983687519092713074475052),(788,1139538264443338957),(789,3387442211508004882837244383600681),(790,1135039063399170220),(791,135255031472335),(794,108203030288100962368938063),(795,108203030288100962167283753),(796,10597147007049270182735389107913762879081418211357),(797,1044958823239434373),(800,77378373619193386508279909),(804,116009349562505),(805,10537320593),(806,131407076245678),(808,76473561187221734990135458),(809,87421711687815),(810,73752592379125415594238086),(813,309517654655852330344134361124),(814,1085491219013312672),(816,636377351706831180215142916232),(820,32521266254068755838940655484004596924223859269668),(824,1153054011261837488),(831,886439425257561279649062641747),(833,495441593105834006),(834,16376357021),(850,13208422760010325221414),(851,37782658519626953905217568),(859,140752589668557),(865,37782510923156366763040785),(871,3651220003732659028513435479777312),(872,115465624150917801633890342),(874,1153058410315260133),(877,17181909224),(878,2271904730338006202848682145497134),(879,1720513058646966366),(882,14020088509751603241019),(885,37782400143611083771740192),(887,13154877621),(891,136354543149262),(893,1711436585126035516),(894,16107708528),(895,127008694296791),(896,9076811512392852275335),(902,9445872506202488275101),(904,111225344837137533896237097),(906,37783101282031965806452767),(926,1396146124611772457),(927,67102393472023290916814995),(928,1769950938648330244),(929,262472608284849956900372332588),(930,3800484172986658979881),(931,1751958533056086060),(932,1823994134176776196),(933,17181909175),(934,1720443783642538031),(935,126035128903311657187844116),(936,1544786353395785750),(937,1139528915506970783),(938,3547445),(939,178128199131140),(940,943345372953688209717109497897),(941,9998612718994336612418),(942,12617949344),(943,3318031),(944,1153060607592603709),(945,756683909819277361),(946,13208377720165559099433),(947,122060220711071),(948,11806353092076256960529),(949,1108003718115508390),(950,3416349),(951,3383583),(952,3514655),(953,3547423),(955,12282232979),(956,135802303979684),(957,37782732329121247551463465),(958,4612194981816908103728),(959,136905372770529),(961,999917327058518166),(962,3449129),(963,3481897),(964,14647106643980540108804),(965,3547433),(966,9003096605238199337156),(967,107598678099293235598630980),(968,1783483730447679532),(969,1819512527466643500),(970,1842030525603495980),(971,886463599641382996314285588558),(973,15369732229),(974,9076843046387410665607),(977,115154169283443240294711316),(978,1072091135268264128056886992937),(980,3137847),(983,309519165813135867924619509791),(989,3547457),(990,131955825238184),(991,15237573616966830579743),(992,3252549),(994,3318085),(995,1396163716931960851),(998,75263934175107290567073893),(999,122060220809399),(1000,1724947384343765052),(1001,126035018123768025208995866),(1002,279804977834402326029422370845),(1003,129661795582611912733114394),(1004,15385134060406556999730),(1007,3383639),(1008,1044962121103302792),(1009,12654975398504162902054),(1010,16712130756),(1011,1945623766286172220),(1012,16711983319),(1013,886432171444096440866301599782),(1014,3252569),(1015,16711868509),(1016,3318105),(1018,15532708012996233412658),(1019,15938536382617843548210),(1020,136905774383158),(1021,17181909221),(1025,3514721),(1026,139104932602025),(1029,3416421),(1030,3449189),(1031,3481957),(1034,33249260523574189116170278),(1036,3449191),(1037,3481959),(1040,140754199838772),(1041,869299194305052831),(1042,1032473428561901739074327486470),(1043,8302016733900568805522),(1044,869298643609600052),(1045,15532901661179784798246),(1046,74357424264358147099312296),(1047,3925084980185476507737997389529068100477354016),(1048,33854018585804027250196524),(1051,4612194981816907989030),(1052,3481969),(1053,136905708314793),(1055,15237560107816880586802),(1056,756685010740740136),(1057,1335348),(1058,93393320049403090404974596),(1059,1135025313731870844),(1060,1080969473349263401),(1061,963850593599782998),(1062,136904298733737),(1063,4612194981816908365865),(1064,1008886589873487968),(1066,963862685744357416),(1067,1080951882170687620),(1072,4280126567442128027684),(1073,10737664016),(1081,4612194981816908365884),(1082,1153060604975915181),(1084,139101174472756),(1088,136901815623861),(1093,37783211921949165862912029),(1098,14020088513049668231213),(1099,8523265057398753345686),(1101,950365086773846166),(1104,115758484614792717451845673),(1105,1711436584387518493),(1110,1121528809709158545),(1114,633901773896676373163666981068),(1115,711649014467035166),(1117,118209782268051),(1120,12148162724),(1121,118207634505758),(1126,981900731069595794),(1130,1139547059596484767),(1132,1080964526017396868),(1133,115465624150917801633890374),(1134,99515936874629),(1135,990891434898112646),(1136,37783433336941040001228877),(1137,815249400767201437),(1138,126034354072493372836585513),(1139,2109625644955272838257960854781960),(1140,132506655137927),(1141,16577429685),(1143,74356870898024594281078839),(1145,495449289687171103),(1146,15101100189),(1147,138555176222816),(1149,40546342521483998248249793126233079955),(1150,139103321735302),(1151,1720442135247331383),(1152,986376289995956364),(1153,139104932782273),(1154,9187343340451730210868),(1155,34155954856761063452778527),(1156,13134545706772720951337),(1157,134155183636593),(1158,131952133947524),(1162,136903627776207),(1168,1310865),(1172,564558692109422070631152033820),(1173,126035128849273409461723177),(1174,7674714809115379597445),(1175,51177428023221085793878941840464576518),(1176,623986464415239727803475075113),(1177,100616052547697),(1178,100615851221105),(1179,1909594969065955388),(1180,136905708339252),(1181,633901773675297423283573186764),(1182,14161297545),(1183,176480005636158),(1184,127008492937414),(1186,11806353092076257116189),(1187,9003038028203050729609),(1193,15385147558008749203492),(1197,37782510945682611237027871),(1198,136354073264332),(1204,14905446623357811671084),(1209,309520072249196622269336969245),(1210,118209782030471),(1211,887309742778802308),(1212,74357424264358147300638888),(1213,136351724003460),(1214,140754200477748),(1215,4612194980714644938793),(1216,8412706195644597207197),(1217,11437373174605322534943),(1218,12953198728),(1219,990892534208200836),(1220,562997785868541983),(1222,136349240836228),(1223,16712007863),(1224,9298023796647515365416),(1229,7896071240446439505981),(1236,945894395627069972385255710814),(1241,36876296250373398803701807),(1242,139104328851662),(1247,10920940888539839766533),(1252,210013029621791),(1254,1720437186371239983),(1256,210013029621815),(1260,11806208974138932191261),(1261,76473782579684604398510133),(1262,210015110283326),(1263,1720443783440949279),(1264,210013029818430),(1265,9076897068139576467606),(1266,3383607),(1267,1720443783642275871),(1268,3416445),(1269,14056855885013754445856),(1270,633901773896676373164203933906),(1271,1013430876867518624),(1273,77380587606847829990670493),(1274,11437373172956055117855),(1275,3383679),(1276,3137917),(1277,140754468380829),(1278,309520072249174090526969028637),(1279,83021986971678),(1280,16376283269),(1281,136350113390724),(1283,176478999003198),(1285,123705729663112),(1286,13208364209916567396422),(1287,279805582186631672750512930848),(1288,1116981224716894238),(1289,35063018219430295808540720),(1290,106113677393950),(1291,1153054010859307228),(1293,88517128732700),(1294,4612194981816908169281),(1295,2040039),(1296,1396163716931960863),(1297,136353803935839),(1298,1153045214363123871),(1299,7932847631706153353351),(1300,287228385538451353318900097044),(1301,17181909161),(1302,140749702610984),(1303,9003074083391570215081),(1304,2892097),(1305,250093206785087918140614320157),(1306,15827743316089871400992),(1307,127008023134358),(1308,210015110414430),(1310,140754468937974),(1311,134155519803597),(1312,14765670581),(1313,98967322140813),(1315,1720442134173589559),(1316,1720443783441031223),(1317,3137857),(1318,4612077867331848757265),(1319,106113676853276),(1321,9334921801041160978591),(1322,136903963328708),(1323,11806353092075787198481),(1324,262472003526792244406432153644),(1325,869296994543542434),(1326,1843405),(1328,72846082535908821832040607),(1329,2150128559605231334346751075393563),(1330,1062975421308903557),(1331,14429716615),(1332,34155954888307702462160927),(1333,136905574121655),(1334,136905573720233),(1335,118210453299336),(1336,33551491928950896100589612),(1337,262470492037476332793191841836),(1338,106115154305160),(1339,140754200461495),(1340,12617949331),(1341,136905708437673),(1342,968383332164452484),(1343,1107986125593690175),(1344,1121523864993710215),(1345,16980345047),(1346,139104395993248),(1347,2150190453584585897409895756611588),(1348,633901773675207329297907171490),(1349,8264852992934283845665),(1350,1121530463808921815),(1351,1720437186975481918),(1352,16980345042),(1353,16980263069),(1354,756693250768879644),(1355,127557107761288),(1356,105015844151461),(1357,3416373),(1358,1153060607593439420),(1359,16980304029),(1360,139100503318685),(1361,4058707070319363227680),(1362,287221736372624968617094840352),(1364,963858837386477632),(1365,88521356574736),(1366,11474383777786751598630),(1367,3969690553638714945877731433676775144420655140),(1368,123705595445384),(1369,3383655),(1370,37783101291044110716018729),(1371,520010609654045720836650860347833543065631),(1372,1153054010859290769),(1373,210013029646387),(1374,16711868612),(1375,408555275982403930960687833136),(1376,37783101291024319976439840),(1377,12953297032),(1378,9445872513900344090685),(1379,132504104542374),(1380,1153060605781213341),(1381,1400655222401368096),(1383,3121509),(1385,309521886338902304169849552916),(1386,11806353092076122857501),(1387,35061247115800046077214740),(1388,8855193839287182696488),(1389,1679517),(1390,7895855029177391915049),(1392,1711436585662906428),(1393,1013431426019033128),(1394,14020520895449146540148),(1395,963863238788849750),(1396,12282232991),(1397,1860055372090761247),(1399,1396151622304153638),(1400,10537279624),(1401,16712122600),(1402,2398346975799809458208),(1403,2398346975800010784800),(1404,2398324456701355622429),(1405,37783211921949166332772384),(1406,1581201),(1407,16711827652),(1408,860288146155643045),(1409,9076897063191639769247),(1410,135804988334248),(1412,11843372712352948125756),(1413,11806208970290171740189),(1414,1441205211434975263),(1415,4501428926438655279142),(1416,139104932995287),(1417,886461786031288140784654999584),(1418,1139514621721690274),(1419,74356059173768746019111074),(1420,1153045214564819104),(1422,136901480063140),(1424,15101075589),(1425,11363433064927097757716),(1426,89464680070535919931039782),(1427,4169428086949476229161),(1428,1711436585461653596),(1429,1396151622304178214),(1430,38219929577725129666117929398366887965),(1431,4612122897831168360479),(1432,1107986125795115167),(1433,37782326356633689086279712),(1434,9297839136966555172918),(1437,309521886338974364513270726688),(1438,819750800968704151),(1440,9445602257235269116061),(1441,1153027620096827559),(1442,1139537163991171100),(1443,117658348167263),(1446,1098981675453816996),(1447,3547447),(1448,132506722082952),(1449,136904768397476),(1452,13614134027244725207072),(1453,89464680070542517336350758),(1454,11208491143),(1455,134152566751405),(1456,1860038327513047062),(1457,99517749076101),(1458,11806479192865823260701),(1459,136904768676021),(1460,37783211921949166198513696),(1461,14429610120),(1462,11437445226701668032534),(1463,16376283229),(1464,126038633730647414276530217),(1465,1121531010141839510),(1466,8117414157133750182035),(1467,126035128835757662777286697),(1470,1310853),(1471,139102315258013),(1472,4612122897831369687071),(1473,287221736446443471758726299680),(1474,14020088513050473963612),(1476,1384608),(1477,11806353092076122742801),(1478,136905708339381),(1479,76171329511625752231428252),(1480,37783101313563761341874224),(1481,1445689568937689110),(1482,19647332212727234408218646),(1483,1802309),(1484,9298258014618626179228),(1485,16376324292),(1486,139104932995241),(1487,11342700701),(1488,1720442133703827487),(1492,11437373174605322559519),(1493,1720442135448969310),(1494,3579060199205053530143),(1496,3137895),(1497,17181909238),(1498,37783101291024319842279472),(1499,1121530462735098049),(1500,13171538285660035973180),(1501,1040455223410835663),(1503,1396163717401862163),(1504,126035128867289459990429732),(1505,1860038327311720486),(1506,11363757328498919055401),(1507,15237519568273140015145),(1508,77380144655277888233537695),(1509,9297978755151536250903),(1510,1108007568822427798),(1511,1098977826827403397),(1512,72846082535909922618753184),(1514,1720443782971187231),(1515,445705566861910357168882196535),(1516,9445602263833949544608),(1517,287236245327382478658266857508),(1518,15100797078),(1519,1441187618040913952),(1521,1153060607928934560),(1522,73751559406503730701779100),(1523,9335137974922383736992),(1524,9445602263833613959323),(1525,9445818456959444705440),(1526,37783101282033065653624863),(1527,9445746396066401747101),(1528,1108019661034135702),(1529,1035945575865442455),(1532,1108009217821393103),(1533,123709689569415),(1534,1117019713328128063),(1535,14429905056),(1536,103366240837765),(1537,9445872513900143747260),(1538,3691789774700230119286529019314230),(1540,15235195044),(1541,14430011573),(1542,1153054010859307201),(1544,77380144848943670346965168),(1545,1116971880008785961),(1547,1114145),(1548,37783211921961261162004511),(1549,1135012671898640540),(1550,87421308928054),(1551,132506252460225),(1552,12282405028),(1553,13208364209916567396390),(1556,963870386419851397),(1557,1876183),(1558,1679539),(1559,122060220711091),(1560,279805581928377254618262143007),(1561,1153045214095073440),(1562,981897982156013608),(1563,1080943079768596521),(1564,8302034753246812422172),(1566,96718234826097955610812433),(1567,8117414159882596360325),(1568,107598678076772488547999780),(1569,12953313416),(1570,15503909047),(1571,9298239956233342033961),(1572,15089914069593136472110),(1574,1121500773102297223),(1575,111225344864159682825822285),(1576,12953395357),(1578,16577200261),(1579,88512699531280),(1581,37782141889192951520952351),(1582,1720443782971269151),(1583,9297978754048064987190),(1584,9298194926832661831741),(1585,7896021713497137275014),(1586,125355601207437),(1587,436884901539864605),(1588,250083535267882063511752671273),(1589,16712007895),(1590,16712081633),(1592,14094467253),(1593,8892344050210917433480),(1595,14429905032),(1596,1008924524165496928),(1597,134155519410333),(1599,136905574121687),(1600,1950157049103310870),(1603,131952066830448),(1604,7121262956101197283358),(1605,17181909207),(1606,11363649248705133297709),(1609,869298093987987519),(1610,869299743725289634),(1611,210013231210558),(1612,4612194980714175078429),(1613,34156213111183592139259935),(1614,36876406930837838443765801),(1615,11806425149670160670752),(1616,37783101291024319976538153),(1617,14094280846850437333102),(1618,968371787091099795),(1619,15100780677),(1620,1117018059497611305),(1621,1026918033095172228),(1622,108202698242201285109932073),(1623,1720435537305067551),(1624,3800452653286959759407),(1625,936862535100989575),(1626,10738720903),(1627,1117015317564457119),(1628,74962477582580656228262038),(1629,140752589545631),(1630,33249260523575288963399721),(1631,1117016417478754461),(1634,1589822349669490710),(1635,240188780772685948737334542358),(1636,107599010140684363347304516),(1637,1228933),(1639,1711436585461653564),(1640,623996742056093833370596147360),(1641,14765711541),(1643,14020088509750529450013),(1644,127557308579973),(1645,14094344325),(1648,1117016417612955807),(1650,139101174423733),(1651,12618469214426065682454),(1652,107598678076773038438522948),(1653,389327891109150983242244042177918649106438),(1654,25636462686),(1655,132506520756388),(1656,136905372795105),(1657,136905372737705),(1658,15101288629),(1659,16912449632),(1660,108312969494662),(1661,76473450488747290592059524),(1662,111225344864161882049978405),(1663,15503909014),(1665,118207567093831),(1666,1121485377456095364),(1667,9445872513900143747292),(1669,1445703313504264223),(1670,257511175503540295367743766536),(1672,1116971880009179217),(1673,4501428928088392564768),(1674,36875705778900111823470621),(1675,132506654990502),(1676,125732897317788767427682354),(1677,129660762420795607546511374),(1678,9150553446643297149060),(1679,127008023134391),(1680,31133566412661804285370376),(1681,8560325195776425787526),(1682,1085494518219407496),(1683,1044962118283944007),(1684,136355616866513),(1685,1117016417277452494),(1686,1134993975838253151),(1687,4828269243116819972885765104543256983550181382),(1688,2941239),(1689,14942340134597927993410),(1691,1396198901773951026),(1692,2292179711696774801765023678332960),(1693,1121530463808659639),(1694,14429888645),(1695,1108003719927685279),(1696,127557309087877),(1697,80273342496881),(1698,255035295425001063863829135382),(1701,12987449133546267705376),(1702,9150670551779823460556),(1703,309520072249196622269337010231),(1704,1878069771674361948),(1707,139104933036225),(1709,11806208974137992667153),(1711,11437445232199360462895),(1713,108313439436965),(1714,111225344864159682556985361),(1715,16712081601),(1716,1472735356159115308),(1717,1153045213557817503),(1718,309520072839564499570479824976),(1719,11806425167262682431505),(1720,139104933036257),(1722,756692158707171368),(1723,139104932864183),(1724,16980385988),(1725,232751467765222564116929134614),(1726,135252212596871),(1728,10738606213),(1729,139104933036273),(1730,136905708413097),(1731,7342560826347343609896),(1732,111225344855152483302244369),(1734,16712122597),(1736,14093821435703349223455),(1737,1114135),(1738,188425),(1739,1049447026616762533),(1740,14429520007),(1741,1310855),(1743,9003038028203050729604),(1744,12617949362),(1745,7637744768021773295752),(1746,1121496924476006559),(1747,9482761497897642754240),(1748,6752265023136403062824),(1749,135254360244374),(1751,279805582186631672750512799761),(1752,864778549764063296),(1753,36876406948852789460844624),(1754,9335174024054931456054),(1755,16980025501),(1756,1121524412534521910),(1761,16711909586),(1762,134155184259205),(1763,1396151622304178198),(1764,4612194980714980483113),(1765,15101075592),(1766,1121520017173348545),(1767,1098986623591686278),(1769,11806353092075787255839),(1770,136904097587335),(1771,16644194441),(1772,1802373),(1773,16577691858),(1774,11806353092075787296797),(1775,9335137996365948010660),(1776,19647332235249081641074710),(1777,14899929271),(1778,70126147096801536703266948),(1779,15100993695),(1780,1876178),(1782,15237519568823500128294),(1783,12953313430),(1784,12953297046),(1785,1108003719927685270),(1786,1085495068646211720),(1788,12282232967),(1790,136904768790711),(1791,1153060609606557853),(1792,1139548160517439645),(1794,716158661542576182),(1795,16979828869),(1796,16711983287),(1798,10671538321),(1801,136901815607474),(1803,77380144848956864553672879),(1806,1040435979809603750),(1807,134152566751293),(1810,3468280653922062196768),(1812,136903627686038),(1813,3468280652822214918176),(1814,76473745681695617137934504),(1815,2353039321721917269672125079879748),(1817,1876188),(1818,118209647952019),(1819,16376365203),(1820,1876115),(1821,1013430876330262687),(1822,34155954825241363753639967),(1823,1860053722622074935),(1826,12282224785),(1827,114362498449541),(1828,711647912471830561),(1829,1612350795918647366),(1830,1396180210076278806),(1831,9445854496203031314486),(1832,99516138307731),(1833,819741997962616886),(1834,2023620),(1836,1121500773102297247),(1837,34155954856764911877791785),(1838,1720497661390233703),(1840,10738647173),(1841,68010121075103512023670824),(1842,1720443784515035223),(1843,14093821435702678134815),(1844,136904097587350),(1845,14765301893),(1846,89464680079549715785760804),(1847,9187491958685784604726),(1848,1029997548557217048855180664870),(1849,14130597807717649653791),(1850,127557309087879),(1852,1108005919286091926),(1854,1724912745834659862),(1855,141302345375880),(1858,124807321936022),(1860,1396198901975277621),(1861,1139532215585407016),(1862,16979828883),(1863,9335169514957343031326),(1864,16712122537),(1866,139104865722574),(1867,139105067270350),(1868,11363649245956488470569),(1869,28409064391208423985656142097124633493288001970198),(1870,1117019712993394728),(1871,1022569606016082725675769102377),(1873,16980336836),(1874,93997782959210404992327709),(1875,9335137974922383736991),(1876,116011228913830),(1877,105015575683230),(1878,7084369465202650300469),(1879,121509860581509),(1881,1085494518957596855),(1884,1098999266230403231),(1885,139099093852317),(1887,114362498449553),(1888,127557309071505),(1890,15237762768151247642718),(1891,1008906932583137310),(1893,11806208965891655467037),(1894,1139542654636507164),(1895,1720437186975457367),(1896,1720435537103675423),(1897,15369633961),(1898,864778548757430336),(1899,1044962121035686024),(1901,125909249368228),(1903,1860034479222349855),(1904,15237519568273610039358),(1905,132505782591621),(1907,141304224686144),(1909,287231407963689860433635999773),(1910,1108009218089869462),(1911,3969700083539074129605931792972945056082542628),(1912,702640713217089569),(1913,819747495520755752),(1915,1044949473967538311),(1917,14765432979)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696166 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x195c0d0827b007d 0x21a44058839048a 0x20da122c5c310ca 0xfc10c827b039e) (w 0x2f6a01fc0770bea 0x17461458611035a 0xd023e1c1d71cd9 0x19245c68d23000e)) (q (w 0x17a450f8aff0d2a 0x235c1a0ce3907be 0x7da43fc4c10f97 0xb4c184830b0716) (w 0x348a1c5cda91082 0x143c54849f187c2 0xd2e1a5812e940b 0x1a4c215809b0b2d))) (q (q (w 0x287c35886d50bc6 0x165e3fd891a8857 0x35ac51285831869 0x153a36ac72f02f2) (w 0x30d451f86b70952 0x153e35986d50e5e 0x359c49187150b2d 0x243c36a88b90e5e)) (q (w 0x13ec28a8927062e 0x18be362862e8b2f 0x245c0c485970aed 0x165e39784850c5e) (w 0x202235bc4231275 0x1834354878f0f7e 0xf5c48d86b7124e 0x2b8c2a782390a1a)))) (q (q (q (w 0x248c50f891d0b2e 0x1b5445c872f1ace 0x8e618b890f0d66 0x33222a7c75d025d) (w 0x27e459445978b86 0x2dbc2aac6a90aaa 0x247c48986b30952 0x247448d82391232)) (q (w 0x13046b38923143e 0x21942ac8d508dab 0x18cc3708e651b66 0x183436a891710aa) (w 0x287c48e891b0b86 0x359c49182391232 0x15643f487ca8ab3 0x1b5628786b68ab3))) (q (q (w 0x1d762ac8903124d 0x1abc75183df0d6d 0x2f434a86d68d6f 0x359c4da86b7186a) (w 0x156449387230d5e 0x1b5e51e89268d6f 0x1b5c34886951169 0x181236bc9270d5e)) (q (w 0x22e443b837b198a 0x3f40b98185018e 0x1b6c295840f0202 0x1b5c27d85231132) (w 0x359c49186b7083e 0xbdc487875d122e 0x249c39182391232 0x1f946ab42398ab2))))) (q (q (q (q (w 0x156449382390d6f 0x156606f8dee8473 0x12ea174c2e9025d 0x249236bc6890d36) (w 0xfd430d475d8472 0xf0414f83be8c37 0x1e3e615891a853f 0x1efe3088cfd0b0d)) (q (w 0x1e603c8b751081 0x104420d879b1b0d 0x1af41ef84b5095a 0x12d63428e628823) (w 0x3a2c3e4845107e5 0x2ca43df89270442 0xb1c3c784fb123e 0x1142d281db0b46))) (q (q (w 0x21b45a782ff1c9a 0x2a3c42988091066 0x24441b68b6111de 0x31c10a85270982) (w 0x18cc3ae86c51b56 0xfb44928a1f123a 0x1b140728daa808b 0x29040974221924a)) (q (w 0x243c26b804507e7 0x1b1448e86330442 0x24441f68925143e 0x2472022c4a90eba) (w 0x248c39a8633143e 0x136402b84d48443 0x135607287cf0f06 0x5b226bc0b3121d)))) (q (q (q (w 0x168e35984d98952 0x3bca2d2c6ab0e9d 0x2e3c60d8945105a 0x365c25b85211132) (w 0x2d7c70f8695171a 0x30b40b68da11182 0x1acc11c8911143e 0x13d4487474f825e)) (q (w 0x14845c78c1b105a 0x1a545c68d97096e 0x5b46d088c116be 0x8e44888a1f185a) (w 0x168c09786b3122e 0x1d3c3d889f7124e 0x17bc0558ad88e9f 0x104c20d840700a2))) (q (q (w 0x12dc25686490886 0x244450f88d702da 0xf6c359841f0472 0x8bc491405184f6) (w 0xe9c2e085ef0f66 0x113422180510836 0x5b425b84ad0c92 0x235c43f83db1236)) (q (w 0x8e4488832f0d66 0x35d40314051922e 0x14841f3816d1c6e 0x5a445c889910ee) (w 0x1440aa816102ce 0x249c46b86b30e9e 0x108c20f82391222 0x186c61a40518b46)))))) (q (q (q (q (q (w 0x24440b088b90a8a 0x151c61a40638472 0x2e41b7416d89d6 0x375410a884107fa) (w 0x1acc36288d71cd2 0x210418e88fa8173 0x16fc0238afb025e 0x2454237841906e6)) (q (w 0x30d41fe88b91be6 0x17bc05c84eb02da 0x15fc35483991246 0x13ec61583e11236) (w 0x1acc2548abd0122 0x247c26086c500c6 0x287c48e892711ae 0x11e02882391222))) (q (q (w 0x18e2a88d750579 0x28041f086490825 0x235c03180098012 0x18e23184690d66) (w 0x2635988d70011 0x235c25d893d0825 0x219436840b98d66 0x73c49183d3102e)) (q (w 0x106402c85c10bde 0x246c238852700ce 0x247423184690796 0xb3c0974059943e) (w 0x243c1b4812e82db 0x210415e80e70226 0x2405c83d700b2 0xf2c48d86a900c6)))) (q (q (q (w 0x245c11c8911124e 0x154429284fb008e 0x13ac61a846308d2 0x1954080400980a2) (w 0x1acc46b81551b36 0x16446cf4059825e 0x12dc34a86a30db2 0x1acc09a85931482)) (q (w 0x135c4914063825e 0x106442085ef1afa 0x247446b8dd90c92 0x1a5411c8911143e) (w 0x12b423184690d46 0x12ac61a86b30972 0x1acc00480630972 0x1e9a004c051124e))) (q (q (w 0x243c1eb898307a6 0xafc35182cb18e2 0x17042f789230762 0x2c1448d8af30d52) (w 0x247403184fb10fe 0x1ad411c8911143e 0x244445c85bf025e 0x1b9453940b98472)) (q (w 0xe9c589885b0516 0x33a43d98817101e 0x1aa42e1860d045e 0x121c2f78e748227) (w 0x246c22881131246 0xf5c1ef8c3507f2 0x12dc3428e371082 0x244448f89131bb2))))) (q (q (q (q (w 0x287c48e80510472 0x226428084fd09f6 0x44e49386b30a0a 0x8e4488832f00c5) (w 0x44e493811309f6 0x30d4304802f014d 0x12dc342884100f2 0x21dc16a814f0ca6)) (q (w 0x44c0aa816900b2 0x13ec28288990d66 0x2e402882391222 0x249c02389170012) (w 0x3ec6c08d748013 0x249c02389170172 0x24440b4887702aa 0x5346ba40518472))) (q (q (w 0x166097810101f6 0x16419786ab16d1 0x244454a8ae9121e 0x2e408e813b0472) (w 0x244938047122e 0x3964779405180a2 0x1e611c891106c2 0x215403c893f1289)) (q (w 0x1e609782391222 0x243a053c9170172 0x1aac42a8bd70792 0x244449180a705aa) (w 0x228a053c8990472 0x2154089c5f913f2 0x2411c8991014e 0x247402380511132)))) (q (q (q (w 0x264403c8927143e 0x245c05c80511132 0x2611c8927008e 0x4ba028c15d0ac5) (w 0x1c9c2b740799102 0x2e60718cfe814f 0x4ba09ac1b5025d 0xbac097414f85ce)) (q (w 0x85619f812e836b 0x4ba117c349025d 0x1ad409742cf85ca 0xb9e35d812e85cb) (w 0x4ba175c6c1025d 0x6ec097433f8d7e 0xb2e165812e8377 0x4ba166c2cd025d))) (q (q (w 0x6f40974347868e 0x7160e2812e837b 0x72a0e3c2d5038d 0xb540e641cb85aa) (w 0xd261ac812e839b 0x4ba1abc357025d 0x19840974359969a 0xdbe58e812e86d3)) (q (w 0x4ba1cccc01025d 0x21d409743b19816 0x108e5af812e8797 0x4ba237cb15025d) (w 0x2f3c09744bb93c6 0x13f6604812e89af 0x4ba280cb7f025d 0x251c097454798c6))))))) (q (q (q (q (q (q (w 0x15be672812e8ac7 0x4ba0c7c18f025d 0x238c097457f99b6 0x164e626812e8b23) (w 0x4ba2d1ce13025d 0x373c09740bb8176 0x194e5f4812e8c13 0x4ba32ace35025d)) (q (w 0x2d8c097427784ee 0xf361e6812e8cc3 0x4ba206c40d025d 0xb546f246b59ca2) (w 0x1afe69e812e8d77 0x4ba360ccd3025d 0x2d4c097454d8a9a 0x136026812e8da3))) (q (q (w 0x4ba372c9fb025d 0x1de4097474f92f2 0x1e0e550812e8ef3 0x4ba3c7c981025d) (w 0x544097479b97e2 0x9c6138812e82a3 0x4ba3e4cbe5025d 0x23ac09747cb97a2)) (q (w 0x1f966db812e8f9f 0x38b2177c2ef025d 0x3684097482d85aa 0x21d6582812e9083) (w 0x4ba43fcb03025d 0x299409746ef8dde 0x22d65fe812e9103 0x4ba460ce1f025d)))) (q (q (q (w 0x13b409748e394c2 0x1126224812e89db 0x4ba475cb67025d 0x29e409748ef9df6) (w 0x245616a8a4291f7 0x4ba367c2d50d9d 0x70409745078a0e 0x24ee598812e8383)) (q (w 0x177a1f4c3e9025d 0x33d409745df85aa 0x26604c812e927b 0x4ba0ffc2d503fd) (w 0x53409742438486 0xc36186812e829b 0x4ba49fcc21025d 0x1164097434d869a))) (q (q (w 0x172e2e5812e88b3 0x4ba44dc89b025d 0x237409742ed85da 0x237e46f812e91bb) (w 0x4ba0bbc177025d 0x49c0974415882a 0x4be16a842a824f 0x1e5a16ac72f0ae9)) (q (w 0x2a2215c57b0c66 0x167a3cbc5110a42 0x1fec4ca459f86ea 0x17e41188742928f) (w 0x2d7442547438c66 0x2606590899292f3 0x2aa44c084db01f5 0x16943d94981872e))))) (q (q (q (q (w 0x121424745a5993e 0x45e2788116890b 0x32fc5f78d2b0aed 0x14ac6f6448f9866) (w 0xfec72385ba89e3 0x14144f588a28aef 0x278e0eb8b328b77 0x2a324fdcecb0c05)) (q (w 0x193c0544a098d66 0x2444e144318862 0x376c5fc4a198dfe 0x28642184a3b8952) (w 0xf3a218ca5d1476 0x12dc1f08431033a 0x12a425c86870e02 0x2dc27c443194ba))) (q (q (w 0x10c400b853b179a 0x12e4343868917f2 0x137a05bc4a914ba 0x144c284801701b2) (w 0x1efc6b44431816e 0x203441c842b0462 0x216442d8ab313ee 0x2ca435489b310a6)) (q (w 0x1b84319857b0b86 0x10ac6f489b88857 0x272c4ab89d313ae 0x10ae22884a90982) (w 0x270a27cc6fd12d5 0x2eec5fc86cd0856 0x13ec25480a90c5e 0x2dc28985090a2a)))) (q (q (q (w 0x10ac50489c28857 0x109a29dc4a91776 0xfd42d584a91402 0x14fc29d8403033a) (w 0x10ac50486f70862 0x215c07d40b7816e 0x10ae0b98b7d084f 0xf4c66b80250215)) (q (w 0x42e30689e91782 0x8bc22783e90101 0xcc27e817d030a 0x2df403883e3059e) (w 0x1a5c0da43d3838a 0xdec06643e98d0e 0x18843c644318a66 0xcb46f0444f87ba))) (q (q (w 0x1c7c4ce44fd8582 0xf45cf88a48a77 0x37845c181dd0bae 0x287c4cb897115ea) (w 0xdc462836d0582 0x27fa29fc9950d5a 0x12747068ec107c2 0x17bc29f81691106)) (q (w 0x2c9a29fc037118a 0x24c44ce45ab86da 0x25222ebc7210e56 0x188648b877b14d6) (w 0xe5c49885ef1339 0x17a44ca462f8de2 0x245c35986210c5e 0x287c4cf4621933e)))))) (q (q (q (q (q (w 0x37a2310c621132e 0x18be35e82e90d46 0x13b2380c4fb07e5 0x3f46e580550b0a) (w 0xf4c6f4884b0c92 0x21e41ef8e331c72 0x257c476862f0696 0x1a546c6899e87a7)) (q (w 0x294c5e445859bd2 0x25f2317c727053e 0x2aa4080478d87d2 0x1444cb484b8aa2) (w 0x1464d0828d143e 0x1444ce872b0e95 0x231461488831aee 0x40407e8175030e))) (q (q (w 0x1460cb89171096 0xcbc452870d1341 0x142386c31d065a 0x7c484405180e2) (w 0x21143c3880f040a 0x182c3868e990f3e 0x7e2e281d70b1a 0x175c00f874b1291)) (q (w 0x287c4cb8917007a 0x267c0cb8397132a 0x141c43a8af2803f 0x65c01ec2e51042) (w 0x7e4cf801f11da 0xf2283c7d1075d 0x2684320899d0b96 0x265c4ca88ed05de)))) (q (q (q (w 0x1d1201ec72f143e 0x1ab448b801d0326 0x26743e681068327 0x265c01e819319e6) (w 0x1cbc5548995143e 0xb7c2e089811292 0x267c2a8801f12be 0x196423a82d4803f)) (q (w 0x1e2c5e3883d0a4e 0x282c02d82070f02 0xf0446289ff04f6 0x1b84107836106f6) (w 0x1704397818900a2 0x26044a481d705be 0x265c31989170aa2 0x1dfc4ce8107143e))) (q (q (w 0x1a9201ec99f003e 0xdb4107867d022a 0x83c40d86a4822b 0x2cac31981938f56) (w 0xdb410742d586da 0xcbc3cd42ef83ae 0x5d44bc45d792be 0xc2418288c505a6)) (q (w 0x175c1ad836106e6 0xbbc4a484db0d8e 0x1b842e3828f0c66 0x1c8439589a1133a) (w 0x245c01e895f0ff6 0x1ac40288a1f132e 0xda201ec99f003e 0x2cc028c54d15ce))))) (q (q (q (q (w 0x257c39086931342 0xb7c36d86d91292 0x33cc2f58579133a 0x154400f86b1007a) (w 0x7e4cf8a1f132e 0x73c0b488ad1105 0x264c1608211084a 0x17c4370836d003e)) (q (w 0x267c028899f0d62 0x1a4c36c403d8de2 0x267c2f886b1007a 0x1466c2899e807b) (w 0xf344298aeb13fd 0x264c460866115c2 0x14434b86870d52 0x7c39c803d132a))) (q (q (w 0x1a1c5b7895f0de2 0x7c39c80510d2a 0xcbc29f40518de2 0x264c39c803d00a2) (w 0x1bc44af899f003e 0x210201ec99f1456 0x2652028c3f30e06 0x26742fa81bf0b52)) (q (w 0x265c01e89a1173a 0xf64af899f143e 0xf44a486c71d21 0x3a444cf403d933e) (w 0x8466ab89a0837f 0xb7e4cf88050079 0x2672177cc2901f5 0x16f44ad85cb08fe)))) (q (q (q (w 0x26821b4c37b0a0a 0x23145a3836905be 0x6140b988a51106 0x25245c4815502fa) (w 0x267c01e81bf0d8e 0x4ba01ec01f1326 0xea475289950c3e 0x245c50f899708b2)) (q (w 0x4be4cf8723007a 0x18cc23f82910625 0x4bc45241bf8b8e 0x2f0c3d842df82fa) (w 0x267416f895f14ae 0x75c00f8993037e 0x287c4cb803d122e 0x1c7c41042df933e))) (q (q (w 0x22942508c67133a 0x220c0c2817b12be 0x287c4cb837b05be 0x14cc01e8917133e) (w 0x2522189c01f1326 0xda64cf83130b9e 0x245c2998c9b12bd 0x287c4cb8633007a)) (q (w 0x109600f8993133e 0x25241b4899d05ee 0x26840aa899f0626 0x16ec23f80ca8627) (w 0x5f40c288a51106 0xf44cf862112be 0x4ec5a3831302aa 0x2b721b4c01f1326)))))))) (q (q (q (q (q (q (q (w 0xc7463286eb0156 0x50c03c836f010a 0x199448280c701ee 0x25f449c85e30cc6) (w 0xdcc4ee886d0ee6 0xf448b834d12be 0x264c09d8b4702aa 0x1b1c1b48313003e)) (q (w 0x70418640ab933e 0x26744278425132a 0x245c47686c70156 0x2d1c1898155007a) (w 0x265c00f89930276 0x2ae1b4899f143e 0x220c28286050195 0x267c0be8185114a))) (q (q (w 0x21ac401813b168e 0xc4c055894913ce 0x266a0e0c01f1326 0x295c715888302f6) (w 0x21b43dd81c112be 0x2ac4a481d713ce 0x265c09d8313168e 0x7c4c9899f143e)) (q (w 0x2ae0aa803d122e 0xf447686211275 0x7c4c9817312be 0x2ac462899f0d8e) (w 0x287c4f189968383 0x267c282899b02aa 0x5ac45281c11292 0x5cc4af803d122e)))) (q (q (q (w 0x7c4c980ab118a 0x265c0eb8af88383 0x18cc315430d943e 0xc2c2e0899508fe) (w 0xb2c5358e09133a 0x264c36385cf01ba 0x257c01e8917003e 0x23140b8888302e6)) (q (w 0x7044d086b90156 0xc4e4cf8a1f132e 0x17042e3853b0db5 0x245c4cf8a1f132e) (w 0xd360e089a1007a 0x1a04164842d1959 0x3434577805d00be 0x14bc4f28ab3069a))) (q (q (w 0xdb452b82df0f62 0x25c4189894903ae 0x7c4c98a1f132e 0x5c4441828d02aa) (w 0x5cc4af803d122e 0x7044d080ab118a 0x11fc388405d933e 0x29ac41c899d0b82)) (q (w 0xe9c4a487b70b9e 0x1ae402e832d061a 0x220c14681c11342 0x5ac0b8895f114a) (w 0x55405588c502e6 0x264c4cf8a1f132e 0x17601e8917003e 0x1094055cae91189))))) (q (q (q (q (w 0xe5c02e8d83133a 0x2aa0e0c99f0d8e 0x7c4c981c102c2 0x8c01d40ab80ba) (w 0xee160845f1212 0x26542f1882d0db1 0x202c3c3881b0076 0x1e9c3d5899d1536)) (q (w 0x25240eb8b2b05aa 0x267c50f89970156 0x2ae35c803d122e 0x26820e0c36304b9) (w 0x264c05582c98c42 0xb22055c03d003e 0x265435886d9105a 0x17042e385c5133a))) (q (q (w 0x267c50f89970156 0xf448b801f1326 0xb2601e88208157 0x2ac4ce89a10e3e) (w 0x13ec03142df933e 0x2bd2186c99f007a 0x75c73e431383ae 0x27fc4a4837313ce)) (q (w 0x3ec5be80c709b6 0x264c50f899705be 0x17401e8917003e 0x5845ca42df933e) (w 0x3ea1a6c0c713fe 0xbbc1a6436980ba 0xb9402e8369024e 0x7c4c9864f0156)))) (q (q (q (w 0x245c0eb82df051e 0x25244cf8a1f132e 0x49e4a4836d007a 0x267c172805d09ad) (w 0xb7e05581270596 0x1b1c16f84db0975 0x2ac1728397024e 0x17413b40ab933e)) (q (w 0x49e4cf80ab12be 0x267a13bc05d0a9d 0xa243a142c98592 0xd146b6865708f6) (w 0x14a40a889490462 0x17e420e8527168e 0x214c42d89f71072 0x264c4b889990df2))) (q (q (w 0xc34055895f003e 0x18cc09389a10dc2 0x265c01e89170b8e 0x26520a8c99f143e) (w 0x26740a886a907a6 0x20a412c82c90e5a 0x49c4d08277063a 0x2ac4af899f11da)) (q (w 0x5462c28994824f 0x245c50f89970736 0x2652118c99f007a 0x1b6c4a485e3085e) (w 0x8c44ce872d1a76 0x26644518859101a 0x264c50f899712e2 0x17401e8917003e)))))) (q (q (q (q (q (w 0x2ac4af86b3024e 0xd8414f4231933e 0x1c8c02e88ed025e 0x8c44d082f71292) (w 0x4be4cf80ab12be 0x64e0eb81930751 0x64c1bd89ff01f5 0x1704097899d0c66)) (q (w 0xbdc36d8c551292 0x8c44d087231aae 0xf448b8a1f132e 0x267c055895f00ba) (w 0x32c4af412f824e 0x2312118c99f0156 0x2b245a089a11702 0x257c00f899311da))) (q (q (w 0x75c09788a50156 0x267c50f8997122e 0x1d144a3412f807a 0x267c50f8997122e) (w 0x4be097827b007a 0x1c8c4d0842f02a1 0x264c4b88999025e 0x2ac4af805d003e)) (q (w 0x287c4cb803d122e 0x2d1c427412f933e 0x264c2c2899515d2 0x1741188917003e) (w 0x267c50f8997007a 0x2ac4af86c70422 0x4bc093401f933e 0x18b200fc01f1292)))) (q (q (q (w 0x5b4174403d8e0a 0x2ae0bc88e280bb 0x70c2ce82550065 0x1cec6bc8734824f) (w 0x5463f184d2825f 0x223c4eb829108a9 0x272c4cf89c312ae 0x18b42ce8915125a)) (q (w 0x1af434f8127078a 0x403041798952 0xdd43c087c703aa 0x64c2788aad06f2) (w 0x18cc0eb82c10a56 0x267c4e18957135a 0x1bf40bc88fd1396 0x6c1f685c10eba))) (q (q (w 0x11b41fc83d10952 0x17942e9841f0826 0x1924769841b0bd2 0x5e625983df1c72) (w 0x24944b681d715ed 0xc6c18e89c312ae 0x51415d8279046a 0x30a40aa814702e2)) (q (w 0x7e40bc8ccb0202 0x49c23685e50d46 0xfe41e886bd0d3e 0x106c2f485d308d6) (w 0x192476983df0826 0x12cc34d84a91c72 0x54c0878524828b 0xd8406e8cbb0232))))) (q (q (q (q (w 0xcbc60c835b11a2 0x13ec20f89d70d56 0x4660e784f0821f 0xd8406e87b1061e) (w 0xcb455188d1193e 0x22c42958c6702ce 0x43c47e8523135a 0x274c4b68633051e)) (q (w 0x4bc4cf89c3124a 0x17942e084ab0d46 0xfe42348e3308da 0x104c20d85e90ba6) (w 0x38e43248ed307be 0x51425986950952 0x234429c8150821f 0xc1c06381cf1386))) (q (q (w 0x29d464a85851996 0x1a540a2810f0dfa 0x170425484a30d46 0x106c2e985e50bd2) (w 0xfe41e8812707da 0x38e425986490826 0x43e35e83df0d3e 0x714440803d029d)) (q (w 0xf447198127021e 0x1a8c35e841f07f2 0x106c2f284130d3e 0xf7c71c84b30c92) (w 0x101c02a80fc807b 0x106c2e984a9007a 0x12cc32483df0826 0x110c292403d9c72)))) (q (q (q (w 0xf44138e33021f 0x49e2598e390956 0x6e469484450c59 0x1af476d8a7b145e) (w 0x12ac34f869507be 0x254c3d9412f807a 0x2b0c4b641459716 0x5164928145028f)) (q (w 0x5160a2832f028d 0x5140d082950b39 0x1aac44781ff1386 0x26b4244846113a6) (w 0x13ec4668d2913ae 0x49c25b8adb0682 0x192434f83df0d7a 0x12cc01e882708ea))) (q (q (w 0x4bc2548e390956 0x516230800c824f 0x38cc20b86bb0886 0xf7c09781270b82) (w 0x38e425986490956 0x11844664127807a 0x17b45178417088a 0x12ac34f83df0d7a)) (q (w 0xf471c84b30c92 0x1aec3148144825f 0x12da0a2c69f082e 0x2d6432c4147936a) (w 0xa440a8c6330a56 0x270c44788b102ca 0x7c49289ad13a6 0x5e627d852302a7))))))) (q (q (q (q (q (q (w 0x51c24484a9096e 0x17042f485e50ba6 0x19241ef8127028a 0x12cc01e882708ea) (w 0x49e0978e390956 0x9c44b6816902a1 0x13ec23a8179021e 0xa444e189ad003e)) (q (w 0x174c49289d3111e 0x122423084170b82 0x110c1a088cd090e 0x209c09781271c66) (w 0x12ac2548649007a 0x38e41ef84b30d46 0x2fec65980a8807b 0x9ac1ef850d0a26))) (q (q (w 0x280471c84ef00ce 0x37a2093c6bd007a 0x12ac466403d807a 0x7b458b412f895a) (w 0x11ba0a2c2cb0e9e 0x19b20a3c7031c2e 0x32dc07441798c8a 0x35bc30b887681d3)) (q (w 0x8e44888ef30387 0x2c2a0fcc64f124a 0x235c722887f0ec6 0x8e448881670d72) (w 0x7fe0fc89250d8e 0xb2c1d0831d1081 0x24440b38c6706e6 0x33aa108c9250472)))) (q (q (q (w 0x134c3b983ef07e2 0x399c3a8868310da 0x1d7c1b580cf0c66 0xcc414982830f26) (w 0x243c4ec8dd30642 0x247c45c852d0422 0x24440b38a1f123a 0x1e4a108c9250472)) (q (w 0x2a2118c74913a2 0x360c05e8d3f140a 0x95649286c50952 0x14cc5348de91235) (w 0x2dc4918919008a 0x244450f891d1b06 0x249436284a90472 0x2462022c2551172))) (q (q (w 0x24940228047016e 0x243c0598058808b 0x287c48e898f02ea 0x11e49282391222) (w 0x3bcc28385e91235 0x287c48e82391222 0x11e0238de7124a 0x166492872b142d)) (q (w 0x2b8c24581750ae9 0x11c491872b00b2 0x209c2b84047924a 0x145c71b816f0972) (w 0x235c02389910d0a 0x1bc449282390d66 0x13f2023c925020e 0x248a02cc36b019e))))) (q (q (q (q (w 0x1d2c493872b0a36 0xcb402c890f1aee 0x18c0bf88771132 0x8e44888155030e) (w 0x22e44928045122e 0x125c25a4255808e 0x155c1d087631322 0x21b43dd83730d66)) (q (w 0x249c022891718ba 0x96649282391222 0x248c12c815d0935 0x15cc390872b0442) (w 0x8e448882550ae2 0x95602388b9124a 0x10e62e83730085 0x22644c8825982b2))) (q (q (w 0x95428a8517124e 0x8e448880471172 0x11e0228917124a 0x248c3d881ff0421) (w 0x249400486c71b06 0x11c48c8045122e 0x26a406e88b883ff 0x7fc55989f71cce)) (q (w 0x29ac6c185c11246 0x287c48e86b30d8e 0x2448b82391222 0x24640228855124a) (w 0x7e410841ff808e 0x2474547886d0f76 0x11442a8917143e 0x7fc77980471232)))) (q (q (q (w 0x7e649282391222 0x27dc06181ad0461 0x1ab43d88ad71dd6 0x251406480d11962) (w 0xcb427e82c11236 0x1c7c6c18821105a 0x243c77981f91246 0x247c0b3885503fe)) (q (w 0x245c11c89111226 0x2450f891d008a 0x32649280471232 0x360c068c6951525) (w 0x7fe75d88b883f3 0x247446b80631c7a 0x243c2918911143e 0x32444c81f91246))) (q (q (w 0x245c02389190012 0x18e4928239008a 0x502108c9250e96 0xdc14180cd063e) (w 0x1ab42e888f306e6 0x246c22481ff0c66 0x215411c8911123e 0x248c485803505e2)) (q (w 0x247403182110e3e 0x22642918045143e 0x11c48c80090192 0xd649288d70d66) (w 0xf7c49c86bb14a9 0x1b1c70380350bd2 0x32444c852300c6 0x249402389190012)))))) (q (q (q (q (q (w 0x11e1298924806b 0x2a3c43687bb0385 0x287c48e836d057a 0x149c02282391222) (w 0x243c492864f006a 0xe2a023c0471232 0x37407e8ccb00ce 0xd40228a1f057a)) (q (w 0x154449280470d8e 0x18c6bb891880c7 0x248a023c925008e 0x11e492804705ea) (w 0x2d3c3ec84c71b8d 0x1b844ee886d10ca 0x149c02289171de6 0x24742bd86a9006a))) (q (q (w 0x249411c8911143e 0x243c1608047124e 0x246c492874b1042 0x2d3c5df8d2e80c7) (w 0x2924587886d03ba 0x3bcc355832f0582 0x1b843a58821121e 0x244450f891d1226)) (q (w 0x11448b89250472 0x11c49380350a4e 0x1042022c0630b02 0x1142b085650bd2) (w 0x249402380091232 0x2e5c2cb4063806a 0x219440589230ac2 0x1cac11c82211472)))) (q (q (q (w 0x149c0048919008a 0x24740238927006a 0x246a004c925143e 0x195a004c00900c6) (w 0xcac14582dd047e 0x1161b889cc806b 0x18cc33d8e5d0cfd 0x2a1436a80a8808f)) (q (w 0x2f8c28a803d014a 0x18e35c87290312 0x2966018cfb0e11 0x2a12064c1bb059d) (w 0x25dc44d414182ea 0x24fc1f98e6b096e 0x1660ac80588387 0x7fe3d886751c7d))) (q (q (w 0x392a108c2cb0799 0x27e462e4221832a 0x2dbc37c4231999e 0x8fe0868ca48473) (w 0x1c5a04ac09508e5 0x45c32a425585c6 0x18241e7834b042a 0xec436082eb1086)) (q (w 0x21e4292426b8ab2 0x9d46d584eb0f9e 0x3f46f881890096 0xec422380e31b36) (w 0x3b8c20942758d82 0x87610e800884ef 0x9e6173887905d1 0xa0e34586a105d1))))) (q (q (q (q (w 0x9aa0dec1bd0011 0xba213ac275029a 0x23e2145c68d0d46 0x9d400f419d833a) (w 0xa561a582ce84eb 0x7a14fc16d0369 0x7c071826b0d7e 0x9e2135c27501fa)) (q (w 0x714167427582da 0xefc1668a98838b 0x5f414a82710786 0x364071898c84e3) (w 0x12c14584dc852b 0x2632145c0e301fa 0x1340c78cb516fa 0x153a15dc1730aa2))) (q (q (w 0xe6408042bd82e6 0x1a2434e82e88593 0x181457e888e85bf 0x14b42828bc10ffe) (w 0x2465489ad04d6 0xb8e4dc860d009a 0x46e099811b0f1d 0xa4459e81f102a5)) (q (w 0x223c1fc80fd08fe 0x13ec74a80670446 0x33e46b18ca9030a 0x1bbc01e854f0972) (w 0x23444ab852b06f6 0x1346ab8009135a 0xb9c14187cf0982 0xb3c13c86a304ea)))) (q (q (q (w 0x54e04c826b0ade 0x2640a98d5713a5 0x363459641538f9e 0x253c46588ab02b6) (w 0x75c3d741f1943e 0x213c2e38db91192 0x29ec00489391b1a 0x14ac3e781f105ca)) (q (w 0xf417141f184d6 0x6840f888d11162 0x20ec00441f1859e 0xc0408281d71346) (w 0x219c5a789e91032 0x269415f886d10ca 0x33c29c89df06f6 0x252c4638a1f0b46))) (q (q (w 0x7c44d689a7114e 0x1bf43e7826b078a 0xb2c420410582a6 0x1fa082c10502a7) (w 0xb4632844d055e 0x194c113840d0266 0x5f4167827117b2 0x5f4064890c805b)) (q (w 0x319408d407f882a 0x243208dc17d059e 0xb3403f811b038a 0x5f439985a3082a) (w 0x4143f28105005a 0x72475583ba805b 0xba406b833f1956 0x3ec014854709de))))))))) (q (q (q (q (q (q (q (q (w 0x9ac2608d9b0202 0x1fe0168189059e 0x324420816d1219 0xb6016818900fe) (w 0xb240168173084d 0x13ba016c02d02e6 0x1fe6cd81010052 0x22c4447847d0115)) (q (w 0x1dcc5b7823712b6 0x358c0aa817d030a 0x1bbc2a7886d0d46 0x33c175804d1082) (w 0x23444ab8bd506f6 0x13041e28b471396 0x3266b3815304d6 0x1c644208c8110d9))) (q (q (w 0x1b8429c837b019e 0x54c06488c71296 0xb415e826b059e 0x2b1c2bf80a48193) (w 0x1a8c16683951686 0x5dc2b78279077a 0x32404c82e70e4e 0xb3c0cc82df057a)) (q (w 0xb3442040a5805a 0x2940c4873117b2 0x3d2016c2cf005a 0x29613584c1031e) (w 0x29605288430155 0x3ec052818f09dd 0x6245c48d9b1642 0x12e46b18242814b)))) (q (q (q (w 0x268a055c2eb096e 0xaec4d640c9807a 0xf0452d8821020b 0x8bc0b988430702) (w 0x46e052802d042a 0x1aa4099c03d1371 0x255c458837b13fa 0x9ac46889ad02db)) (q (w 0x21e404c834b063a 0x46e08d80a5005a 0x29408d804d1041 0x1bf428380c88237) (w 0xc7450f872d134a 0x252c1bd88790132 0x46c01689ad118e 0x63c6a14177814a))) (q (q (w 0xedc0268d9b05de 0x46c052826b0982 0x5b4468418f805a 0x9ac0c786fd0e5a) (w 0x21e404c834b063a 0x5b60bb811b005a 0x41408d872d0856 0x642052c0a502da)) (q (w 0x13b42b181450852 0xf443a80ab1ac6 0xd2c43c826b0982 0x325449f804d05d6) (w 0x210c4148383045e 0xb605282cb005a 0x38427788dd1b95 0x62442187cb01ae))))) (q (q (q (q (w 0x62407d802d014a 0x194004402d805a 0x17e45d885ae809b 0x16ea032c6330b8e) (w 0x102c53740a58a66 0x2562055c6c501be 0x3a4400487bd120e 0x275405588d31a5a)) (q (w 0x12a46458c6b0e5a 0x1b1448189c511ee 0x208a082ca1f005a 0x234c1b0827b063a) (w 0x241c72d8745003a 0x170c01686ad0012 0x5cc42b83868237 0x177c0e7843111a6))) (q (q (w 0x17d403b86951402 0x14ac016811b1d22 0x1cb44ea803d1376 0x23dc50f89c5003e) (w 0xc120a2c1050d66 0x19641b088331d8a 0x2244623847f037e 0x5b64ea86330b6e)) (q (w 0x12ac0be810f0b1d 0x28041f080710202 0x35c0708b351bb2 0x2564536800902da) (w 0xf44dd85c3028a 0x287c4e2872d13aa 0x7c359852b020e 0x26ea087c8f7020a)))) (q (q (q (w 0xf451580cb0236 0x7c2958a1f138a 0x43c3a5895911ee 0x181443d410f820a) (w 0x40440881851006 0xb41eb840f1212 0x227472a894d09f6 0x287c4a5894f0a56)) (q (w 0x2a4c3a58107003e 0x28ac00480cb0db6 0x1a546b3803d13da 0x1ae43918d570d22) (w 0x43a08dc10f020a 0x2d1c55641458d6e 0x404063817305fa 0x17040a2840f01fa))) (q (q (w 0xb0408280cb0db6 0x2408d81d7005a 0x51608787231456 0x229c3b2845d103d) (w 0xb40a289a3134e 0x2a4c0838105003e 0x1b6c2e08d570d2a 0x28ac00480cb007a)) (q (w 0x51608d810f0e46 0x201c3028afd1111 0x26c4455852b08ba 0x46c0a289bd134a) (w 0x32c4f6800909f6 0x17046b3803d1456 0x1b6c34886951526 0x287c01681071aae)))))) (q (q (q (q (q (w 0x1c8c082801f0d72 0x26fc1704105821e 0xfc43e3859f00c2 0x19455687810f32) (w 0x1aac1e2852b09e2 0x75c370820f0582 0x18600485c70c66 0xebc18e8a151925)) (q (w 0xd3c105852b0a72 0x1aac01f856b048a 0x31ac00f8633020a 0x1a5450085df039e) (w 0x1dc2fa86b31d22 0x1bd201fc02d007a 0x399443289e916de 0xb4355803f1346))) (q (q (w 0x18cc08286e10d66 0x3a4434a884d007a 0xfe2fa8c6b003e 0x27a44518c511151) (w 0x18344d18e6510ca 0x2134635801f007e 0x414016803d0bea 0x13544a5403f8c66)) (q (w 0x43e3598a1f176e 0x119a08dcec71295 0x22f428480a9183a 0xc5c6e68b1918aa) (w 0x285408d872f1766 0x149c087801f0a72 0x4141d785f906c2 0x39ba087c03f0c9e)))) (q (q (q (w 0xe6c1cb80c9062e 0x219401f80091016 0x43e0168105021e 0x12a463580ab118d) (w 0x8e208dc6b3176e 0x17e20a2c6ab13d2 0x219417e85af09a2 0x171c31987a7102e)) (q (w 0x1a540a2416d83ae 0x2ecc1df831d02da 0x46c00f80c90e5e 0x64c1b0837b142a) (w 0xb408782c1156a 0x18cc08286e10d66 0x43e01f80090b8e 0x14ac03085fb1721))) (q (q (w 0x2af208dc0090b8e 0x224c6f888c307d6 0x7c63580ab1192 0xc741dd827b0236) (w 0x2ad437086b3028a 0x171c319819306c2 0x2e044f488a3149e 0x41401f800903ae)) (q (w 0x18208dc02d021e 0x12a43ec801f0bfe 0x1b84355811b0946 0xb04087803f020a) (w 0xfb47144061805a 0xbf42d7801f018e 0x1843d3881702da 0x41401682c103ae))))) (q (q (q (q (w 0xfc00485c70c66 0x14cc26a88bc80c3 0xf44a6411b8a4e 0x46c42787bd02db) (w 0x287c2548c6b0156 0xfc004864f020a 0x236208dc061021e 0x5f46f88b7d1bf2)) (q (w 0x5b401e88a902ef 0x219442789e91146 0x46c00f8e650a56 0xfc004810f00c2) (w 0x193c082802d0c66 0x14ac6f1801e807f 0x61449940618a4e 0x12f43ff86051112))) (q (q (w 0x5dc455833b0a0a 0x17d44d880090352 0x17044d28061007a 0xb450f898f062e) (w 0x43e01f81050c9e 0x287c465817310c5 0x5de28286048237 0x63e0cb897f0011)) (q (w 0x277c08d8177134a 0x214c42e89f71006 0x414016833b199e 0xf44d8810f129e) (w 0x2fb208dca1f007e 0x366c465890b09f6 0x5f46f88b7d10ae 0x1acc082811b1156)))) (q (q (q (w 0x26c4087894f0c9e 0x43e50f803f007a 0x31ec46585331349 0x5f46f88b7d10ae) (w 0x193c3598a1f033a 0x7a08dc10f007e 0x14cc29c89a5176e 0x31aa0bbc6b3143e)) (q (w 0x14ac00f84a90156 0x5dc465818f134a 0x43c08d88ab0676 0x287c016803d1362) (w 0xfe065803f020a 0x2ae19d85050df5 0x36aa082c6230cdd 0xedc387410f94fa))) (q (q (w 0x864004411b8e0e 0x16c450283fc82ef 0xa143ca41918952 0x31241d083a706ce) (w 0x346c3d6419797be 0x71629689f5019e 0x1c2a0f8c2ab04ad 0x23d2105ce951d2e)) (q (w 0x35c070801912ee 0x59c0b08892841f 0x58c0358870842b 0x21ba10cc893116e) (w 0x5640ae801900d6 0x366c08080d70432 0x666f3815501f6 0x83a035c15501f5))))))) (q (q (q (q (q (q (w 0xe5c090806b11ba 0x5540808019023a 0x21440b088b68033 0x4867248a8a80d7) (w 0x38406b806b1b02 0x3ec00c815501ba 0x1cac5d9401982aa 0x83e536800880d7)) (q (w 0x2210cc49d1d7d 0x1264242422f8be6 0x91617582ec8473 0x12212bca1f1b69) (w 0x170c31a40498336 0x9ae35c86d48337 0x18da0c0c1810539 0x66446f42718b8e))) (q (q (w 0x9d63638d7c8333 0x22d213cca1f1d39 0xcbc4604283943e 0xa7631f89b2850b) (w 0x1742155c5fd0db9 0x57461e42af8d5a 0x70e01681c282bb 0x72108c03d0421)) (q (w 0x1ab4010401d8b8a 0xaee39383428043 0x20a3c705028d 0x183c21a4001834e) (w 0xaf62f88008834f 0x22151c2a30011 0x6dc00442a7854e 0x4d609a8008836f)))) (q (q (q (w 0x2214cc2990011 0x17ac00442b18562 0xb7e2fa80088593 0x22171c5e70011) (w 0x178400442ed8bb6 0xace159800885df 0x2214dc29b0011 0x1dc004407380e6)) (q (w 0x1be037800880ef 0x220ddc1bb0011 0x78c00441e183c2 0x7960f2800883c7) (w 0x220f5c1eb0011 0x6e400441e983d2 0x79e0f380088373 0x2210bc2170011))) (q (q (w 0x7f40fa40098436 0x7ce0fe81f283eb 0x7220fbc1fd03ed 0x7f40e341c983fa) (w 0x72e0fe81ca838f 0x42a0fec1fd0bed 0xac4004410b8d52 0xc363588c7e8437)) (q (w 0x33c2190c03d12c5 0x674682433f857a 0x220cec98d143e 0x6dc64a434180ee) (w 0x1daa0dbc1771c3a 0xbac0a743438d9a 0xd360f3819c868b 0x32c4b78b1112bd))))) (q (q (q (q (w 0xfc4b2435b89f2 0xa6c11a4369943e 0x1dc63b4371854e 0xe0e23b85308703) (w 0x10621c3c00713e1 0x372a1c5c077045e 0x1340ce439580de 0x5f45ff43998202)) (q (w 0xe860268d988737 0x11943ce8d410339 0x17342e9857d04e6 0x3762139c3fb0d92) (w 0x3540ce43b79d5e 0x9440fb43c181b6 0xb26164830c84a3 0x2acc17e84cd1959))) (q (q (w 0x2186c1d713ca 0x14841f2436386c6 0x3a641868798879f 0xc362e2857b0582) (w 0x1a8c25682750339 0x357c1b187c284eb 0x27943c382f90f8e 0x75c16087990f3e)) (q (w 0xffc0f5854886c7 0xf4e0dd893e87a3 0x3f407d80730319 0xf9603780fc87bf) (w 0xba21f5c2df1271 0xff617584b915ca 0x2acc4fb8047107d 0x149c0e787ea808f)))) (q (q (q (w 0x2acc4fb89a91946 0x25d46cc440b8c66 0x71e30081c6881b 0x73411a82d1036d) (w 0x240bb82a30532 0x26b20dbc2ef03d2 0xdc2151c961007e 0xd0e1a1800905a2)) (q (w 0x103e1b986071109 0xa8c4538a1b02f6 0xf742f284908823 0x2a3c681854a882b) (w 0xc139441793ee 0xfac0dd83e884e7 0x35406d82c1033a 0x2f5426188c70fee))) (q (q (w 0x26b443689dd0dc2 0x264a06dc2a306da 0x286a1f4c9ad18d6 0x36c07f815516ca) (w 0x1ec443683e917aa 0xa8c1b689e5169e 0x15402e819c81ff 0x1eec1cf838b063a)) (q (w 0x36c13d86670376 0x73c4c9800902ee 0x371c17f82e511d6 0xdb407f80fd018e) (w 0x26bc354857b0546 0x17042e286db0e3e 0x287c4d285c31356 0x263c4a54055935a)))))) (q (q (q (q (q (w 0x1562e089ad00aa 0x32202ec1450f4d 0x27ec1d2405580aa 0x1ec40aa87f10822) (w 0x3942058bff09c6 0x287c4d289a70982 0x26b415189ab051e 0x231c157893a81b7)) (q (w 0x269c47883730c06 0xe9207fc6330546 0x3fc77087b1182e 0x36c4c984e50fe2) (w 0x268c2d5894b0d8e 0xa8c4d5828f007a 0x1544d68a1f134a 0x36e4d689af05ea))) (q (q (w 0x3fe38f82bd0db5 0xf44d184cb00a1 0x1a5434b86c51326 0x29ac36d86d91296) (w 0x36c07f89ab05be 0x269415189af0d5e 0x1b6a028c9ad143e 0xabe39c80db85be)) (q (w 0xa8c1cb86f10c9e 0xfae35989ac87d3 0x10764f4814507f9 0xe7c0e7827b0011) (w 0xa1420e87b31ce2 0x1a5c362836d1326 0x29ac36c894b0d2a 0x26ac15e86e10546)))) (q (q (q (w 0x26942bd805507d2 0x14435489ad143e 0x6f4368405587d6 0x5141608d18837b) (w 0x1a5c1b68285037a 0x1b644c9894b0d2a 0x268c35882c91bfa 0xaf437082a300aa)) (q (w 0x26b402883e91356 0x5164c789ac80ab 0x178c358873914ed 0x37242f789aa837b) (w 0xe5c0a281bd1346 0x14437889ad0546 0x10c4c9414580aa 0xa1425d88c701ca))) (q (q (w 0x641cb88f11276 0x51417282cb0546 0x10e02889ad0d8e 0x4040638b930821) (w 0x75c151836d01fa 0x287c4d280431296 0xbfa0a2c9ad00aa 0x40406381551596)) (q (w 0x1440a2833501fa 0x252c0eb82a306da 0x26b450f89a50086 0x6ec167404380aa) (w 0xae0158b9a80a3 0x31e436284091b55 0x10c359802b157a 0xbac3cd402b935a))))) (q (q (q (q (w 0x51613781f680ab 0x3ac45d81bd8612 0x6f4185426f85a6 0x1c442880d705a6) (w 0x10c3638a1f00ce 0x2d843c041bd935a 0x348410384c9099a 0x2212103c1d70b8a)) (q (w 0x2694103828d00ea 0x6f44a589ad143e 0x10c02d82a30192 0x83a015c02b1326) (w 0xac03b40c98d66 0x1bc080402b8086 0x8740fd81768087 0xc2c5808008837b))) (q (q (w 0xa9c10e41fb860a 0x38406b819c840f 0x7a4176800881af 0x83e407893681c3) (w 0x5da151c2df15e5 0x75c16a41fb83f6 0x9841c842c98b8e 0x29c438b8a0d1472)) (q (w 0x161a130c6e10af6 0x2ee43558619035a 0xb5635583390c32 0x3a62176c4611821) (w 0x5cc75543918eaa 0xd461a883c3077a 0x3400b80130339 0x1ddc1ca8398801b)))) (q (q (q (w 0x150c00640138312 0x142411c4017944a 0x6721cac5750ae6 0x8721ccc04d00de) (w 0xd62124c249049e 0xb9e1738357026a 0x4021abc2931ac9 0x81a1acc17f00ee)) (q (w 0x15c0de4135826a 0x1dc6e5405782ee 0x40406a8398840f 0xb36166814e81ab) (w 0x2f120a7cc3f029d 0xb44b143bd8582 0xfa619787a48787 0x1b04381828b09cd))) (q (q (w 0xfae287800c8517 0x5400580110339 0x4617584d88017 0x56117807716a1) (w 0x85444f815b117d 0x2c0b9862e8813 0x29c47688a728823 0x1914220800c883b)) (q (w 0x107e339866b0d32 0x16c46e281911a39 0x12a44588c6711a2 0x4ca0c8c6b90016) (w 0x642212c9c30b86 0x2b5a0c8ca9f09f6 0x7fe1968ad503fe 0x644213c6c50545)))))))) (q (q (q (q (q (q (w 0x1a3c11f819c8323 0x12e46f98e7907ce 0x1b2425480df080a 0x3bc0b580fa847f) (w 0x13ec2df88d11bb2 0x6444eb85051162 0x8d416883088323 0x642168c00b0712)) (q (w 0x39c0874191884e 0x270c00e89570d9a 0xdc46880ef19fe 0x22c401e8dd91372) (w 0x24400586ab065e 0x2460c884fb0a0a 0x3be4eb84fb1505 0x24244db40918122))) (q (q (w 0x2463f78090821f 0x26ea0c8c26903e9 0xe444094269807a 0x24405b802a8723) (w 0x279474484168123 0x21944d443e786da 0x1ec42074417902e 0x2ffc2058a1b02f6)) (q (w 0x474164894b01ca 0x125c006440f8b8e 0x2ed4729442b891a 0x442216c28f1942) (w 0x10be2578eed0d22 0x107e683861f083d 0x1ab42c687610039 0x9563198254886b)))) (q (q (q (w 0x341c17186ed083d 0x2c77386510562 0x7a46f689c2883f 0x12c10d41e9839e) (w 0x25fc4dc404b83ce 0x241a10dc33b03cf 0x3641cc44418a66 0xe42221c10101f6)) (q (w 0xe462c689090de6 0x270c6ec829519fd 0xf5c4dc84430722 0x12e425b89570d7a) (w 0x22c4254817d0736 0x13ec4d680ef0a0a 0x1fbc05b809112da 0x187c18c8e948123))) (q (q (w 0x3b9c158841f05c6 0x32077c6b9072e 0x1e4218cc5210a22 0x67219cc3270672) (w 0x39c0798d3f076e 0x321c8c4a90d9a 0x10bc4ae43b79cf2 0x2c11a441f89be)) (q (w 0x10be0058828846b 0x11ba221c00b1791 0x2c54444458016 0x113600588fc888f) (w 0x325222ac00b0b21 0x2c1c444598016 0x11760058be68713 0x3a9a230c00b0ca1))))) (q (q (q (q (w 0x2c75d44658016 0x11a60058eb888cf 0x261a235c00b112d 0x2c0c0446d8016) (w 0x11be00586488303 0x1d4a156c00b0559 0x2c15d44738016 0x11de0058c7a8577)) (q (w 0x29f20a3c00b028d 0x2c0e144858016 0xd0e00583428387 0xdc20dbc00b036d) (w 0x56c052400b8016 0x2dac500819c814b 0x1dc35c84a90742 0x11fc4c2888e86e3))) (q (q (w 0x102c41943a180ee 0xa443a2865912ae 0x344431985b7111e 0xa5451b89c30b6e) (w 0xf450089b91952 0xdc44e986b90952 0x2342245c9ad12da 0x123629385330ece)) (q (w 0xe8453780a511a1 0xe864e9896d00ee 0xfb40d185af12ad 0xebc293848d06c2) (w 0x214c55989f70bf2 0xe842e388a30c66 0x68e4e988b11386 0xe844e982730435)))) (q (q (q (w 0x22c424589d70346 0x1ec456a41a3935a 0x274c212832d07ce 0x20cc1ab421b9386) (w 0x16621d0c6330816 0xf7416882490372 0x170c0fd89b903c2 0x257444783a10b82)) (q (w 0x234430d8e7902e2 0x1dc07286cd18ce 0x255c4e189d317fe 0x22c44d681a30436) (w 0x234423989d68373 0x1ecc4f48c671146 0x255c0dc828f074e 0xcb40b389d30436))) (q (q (w 0x6e64d681a31162 0x319c4688cb70ecd 0xfec03b82ef152e 0x86e3ea813283f7) (w 0x7ec10d8c4512ad 0x22c44d681a30372 0x1fb43c841a393a6 0x68e05b81a28373)) (q (w 0x7ee15f8a7f1575 0x149c0d083d51bbd 0x2a6c0b381ff05b6 0x86e1968ad50f66) (w 0xb0406080c30009 0x26e4171821a800b 0x279454d8005125e 0x1ec43d981dd03b6)))))) (q (q (q (q (w 0x319c1b68ad515ea 0x68c4c589cb0982 0x22c40b382c1065a 0x59c4e580c4800b) (w 0x275c18980048437 0x59c160832d0436 0xdc44eb40059162 0x22c44ab837b0b7a)) (q (w 0x1dc53788d10a66 0x234210dc96d0702 0xea474a837b0c36 0xf44dc8ea5086a) (w 0x68c39389571162 0x26b410d89c312da 0x1aac00e81328493 0x255c12489d70676))) (q (q (w 0x26b410d89c31162 0x332c137898c8493 0x92436680e5081a 0x19b210dc9ad0436) (w 0xb443268627054e 0x8bc03b834303c2 0x926366861b01be 0x2ddc3f987b3032d)) (q (w 0x23544dc84e113ae 0x272c04884c1007a 0xcb401b88d102ce 0x1c40e341979162) (w 0x71e2f2841519de 0x34a44ae81970491 0x144ab86cd1cf2 0xdc46880df0c36)))) (w 0x22c419689c30346 0x3492002c9ad0436 0x39e451b8d2908de 0x65e00186c901be)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,51509734987502575441508606129801043986),(1,15503909011),(2,9150621011633964810293),(4,1044931881714384936),(5,132503634845736),(6,14631420108),(7,68010157747890537482051728),(8,14430085172),(9,123708011634728),(10,16174915624),(11,9445746398264686805151),(12,100609676443681),(14,35062649252999981638787113),(15,1753174),(16,8782545832198088765692615363829798),(19,515044718053547161499015979150),(21,1835104),(22,1581108),(26,61150735075500300195430143892107182125),(27,436884902009806879),(29,7261984144513478249273217291558953),(30,229),(31,2040001),(33,10738507816),(34,1720437186371264559),(35,68626385287509873659948683947267604530),(36,1139543212245393596),(37,72846340817354050008834088),(38,9195020328),(40,103363018915880),(42,135252212367412),(43,70126183936238790938525736),(44,3210026233041367851037),(46,94002985431970038006906933),(48,12281716831),(49,16980385985),(50,37783101291040263431970857),(52,1491011),(53,136905708413153),(54,114362498031749),(55,9195003944),(57,9731907624),(59,1122344),(60,136901815623732),(61,1013422626704695429),(63,131952469606546),(65,515044717463179285298995593348),(67,389300641935207681905832873525591345864708),(69,389300641935232441916208542080267184160785),(71,4422080338314117699579800034803847),(72,14429167669),(74,71939277558301698171461791),(75,549707643026093256057979797638),(76,16912449588),(77,9445818460808271995045),(82,4612122911575264976925),(83,1139543211641413805),(84,131956026753228),(85,14020088505352818434077),(86,106389051217826614702506001),(88,4219246330294658346999938901147780),(89,4612194981814492127285),(90,8892402627796626940069),(91,1843415),(92,15503908999),(93,141304224317492),(94,16980263117),(98,37782842865465004040388637),(100,16711606312),(101,16711688304),(102,4169428086951623770150),(104,16980566173),(105,14429708433),(106,87971601768488),(107,12282159236),(109,17181909032),(112,8892371075659052679208),(115,100615985537171),(116,9150666042681698017437),(118,8523251546600273862791),(119,9335169526511141658664),(121,118211594346631),(127,139104932995112),(130,77380144857962414540718253),(131,16711950460),(133,4649875533854591027643909671721600993779318813),(135,881485851932587390877892517929),(136,9224385467181551575197),(137,37783101291041914310008861),(138,4058752127206559244326),(139,995397782834741403),(140,124827752596695020689170519),(141,76473782561670216291983521),(144,1008893187613794337),(147,16108003553),(151,14161658060),(153,2031716),(154,8892375573758436868136),(155,1139514070556450970),(160,139104395993247),(162,1035932928863944745),(163,626470506219318860588716105780),(166,9195003956),(167,604181237028121879175312220212),(168,2292169807874229054809219157852192),(169,12617965620),(174,11806425149670160588817),(182,12214632502),(187,1044926384022028328),(188,72846488539933675336630447),(192,1153027619761135761),(193,132506252222621),(197,1085491220019945617),(199,75263933868855918030454837),(200,1035927981732978729),(201,33249297426074484062199849),(202,1616859344019447902),(203,1117025214242939039),(204,120957353115700),(205,13208377720165559361615),(206,9798992004),(207,940931148534693700615275003949),(209,1117024663412899893),(211,7464808181607777688554819541139497),(213,11363649245956354228265),(216,10773132750418941878276),(217,2292169807269766153997007519555616),(218,134152365310004),(219,69823878667337788918505512),(220,1553800149451784236),(221,90718635196456),(222,70126183859667699789512744),(223,34155954870293303415611409),(224,7261357684283166105865730734260265),(225,14765449268),(226,240186664045584383773675610126),(227,8892366597350138224681),(228,1026915284114505769),(229,1026911433608568873),(230,1026915284114505781),(234,11437373169107428777991),(239,257522055762161382530610438152),(240,100617059360808),(241,96218475716648),(242,127005338427432),(243,74961813094416700242567209),(244,1022613432602800708320362217512),(245,127004801294376),(247,1040432131183337631),(248,72846488364282292471103628),(249,819750800901324841),(250,1035927981531652137),(251,1035923583015108649),(252,139104932995229),(253,14094420458437811617843),(254,9150666052579048063017),(255,240188779776449173816988639252),(259,15101075496),(261,9445872512800833257660),(262,711654512695975969),(263,1607853794032132156),(264,134152700739636),(265,257522660409538627833044402184),(266,711654509541597217),(267,1044931881714614312),(268,132504440307857),(270,1044931881580167208),(271,37783064393032572460245033),(272,4501514517374651056198),(274,500914421684389411279827512961182669799440),(276,14429716639),(277,4169428084750654242847),(279,16175145000),(280,37783101282029215551029279),(281,37783101282017120587538480),(282,12483674284),(284,15101280465),(285,77380587593332631719485585),(287,1040452474631348381),(288,10957829906074121445417),(289,14161313844),(290,103365100068916),(296,8486502191232848289833),(297,16980582625),(298,36876406948852789460729918),(299,1139547601768284214),(300,4612077867333123825693),(301,402911936814960922834865905627892243546116),(302,886396201694690895436865437737),(303,549495783079452719),(304,4259929638040117430992961071562445587168575532),(305,14905469169393964777511),(306,210015110283311),(307,122060220588179),(308,16912449636),(309,1153060608935755995),(310,131957436063921),(312,13208377720165357707305),(313,131956899356887),(314,136903359127684),(315,8892312537111576248453),(316,127005405511720),(319,14610298723676822274079),(321,126997955600436),(322,1098976174002413629),(323,139104395993245),(325,1157564208965673012),(330,136353871487108),(331,277330607695589446404865884176),(332,106114751782952),(333,132503030849576),(334,4501473984978004402223),(335,134151425646644),(337,16712122408),(338,26125523834744543262775689672621798926481331822614),(340,9039850439461139824787),(341,277332120254960645426268094510),(342,132503634845841),(343,9298280541413258559528),(344,132504104607784),(345,132503030603816),(347,14094708639879320035350),(348,1013431975707672733),(349,626473226745224938659165888705),(350,136905372803112),(355,4280140074941199900727),(356,4169428067157797150761),(357,12282388532),(358,1098981675722113076),(359,12617809972),(362,37783433336941040000999469),(367,16712015912),(370,16712114228),(371,1139511322648936488),(372,134153036513332),(373,2007092),(374,9445818463005751959728),(375,15638257704),(378,16980582641),(379,139104932602039),(385,7181353014),(386,104465886920854),(390,31133566489225747199598633),(392,1139547611097530583),(395,136904298733751),(396,14832746653),(400,12885721152),(412,14610384314609596538926),(415,136905372737576),(416,127555161341992),(418,103366039732276),(419,139100906020916),(420,139100905775156),(421,106115556941876),(422,824250550828695592),(423,4612194981816908087334),(424,9445872482560102498477),(426,37783212016539602115731488),(427,111225344864159682557124625),(428,15100780584),(429,1121464484453072960),(430,11806479192864413949969),(431,72544109479557728331432071),(433,6267544374017579297857590547357737),(434,14352044306644888551455),(436,16710942784),(439,136901479923764),(448,14429904936),(449,106389641527147772424486943),(450,2353039321117269878901727427895332),(451,1044961571749560453),(452,105015642783903),(453,132505111412776),(454,549703412597448901392638066830),(455,105565935550622),(456,118209782210717),(457,309519165702383328294594666525),(458,140752589668512),(460,9799016488),(461,118210453495965),(462,26296534901074886576562205),(464,4361171196178375258469517121560593),(468,11437445230550093045801),(471,1720443784716410942),(472,14430011444),(475,9076766471448373223574),(478,11363757329598632009769),(480,10671546500),(481,125351036977204),(482,67),(483,126039519651745615099371561),(484,16712081591),(485,1153060604707446836),(486,1099003665350574132),(487,15369609373),(488,1071984270166253608),(489,100614239846440),(492,178125984538633),(495,8265006123022223065128),(498,10067419176),(500,1072093857232939668389298085929),(501,139103053660364),(505,14765670452),(510,114855701297610190945681460),(513,122060220784775),(514,127008023134343),(515,1035945575865442438),(516,864778000343506977),(517,124829523799403360160645223),(519,4543792112889374736440786917171241),(520,139104395731103),(523,125735037423854485358043230),(526,519969071015459071414569056472053036974111),(527,74961702819326258872295574),(528,309518561313305554164122075180),(529,134152365383732),(530,136354877808745),(531,16711868456),(532,1135030266232430748),(533,123709689569425),(534,450657931481948179730174279721),(535,106115557081140),(536,34155954888309350722748447),(544,34155954870271862334890015),(545,9445818439364976574623),(546,139100905914420),(547,77380587606836832189685934),(548,1139542662422175796),(549,1135037413527888044),(550,16980385926),(551,1099010815599329485),(553,13208337187768711651407),(554,97868213100596),(556,106115691372716),(557,100616455315519),(558,1139543209829392544),(559,11363649242107862130708),(560,9335151512112028197038),(562,1139543209829392543),(563,16979845277),(564,134155183849631),(565,1040437629076996246),(566,120958561091716),(567,14161166473),(569,139102650818719),(571,16376406173),(578,118210855846020),(582,1117010918376218719),(583,9445849982156366151837),(586,1153054010859167904),(592,4169428083101386858537),(595,4501428928088258117663),(600,135254360244371),(603,1802436),(607,16846323932),(613,34155954888303853835837493),(615,108202919607636519708975187),(619,1098976176351780916),(627,118210117550132),(628,1891562427138105370),(631,131951194325124),(632,124825760307802113252712486),(633,74357203016031898994720918),(634,14093875475599671697463),(635,16376357019),(636,16107044928),(638,19647332212729982784610326),(639,20771337599837721755952508793843449885),(640,139102315061300),(643,4612194981816908103740),(645,139103322169537),(652,134155519369363),(666,262463237855265752723526688774),(674,136903896260767),(681,5192920853160968408155732638793927),(682,2535581006945672002919285763260482),(683,4058675545121031979039),(691,564555668651120852798290796597),(699,1080990918592037060),(703,14093951028),(705,140752589529248),(708,107598678058758090038738980),(709,107599010140684363212816420),(710,3984960646211910934569),(713,1121500773101920308),(714,1000371008327802053104945807404),(715,13134644792563942072388),(717,16711983268),(722,2535581002713029497046704324870164),(723,13208765033582005379170),(725,4169428086949677555753),(726,108202698242201286250643479),(727,108202919607636518030991401),(728,16980304077),(729,4612208495364099522620),(730,1108018014988288207),(731,12953239697),(732,37783433282871452972195881),(733,37782510954689810357551133),(734,4612122919272450531357),(735,563003284097769503),(746,609134207402548785087855706262),(750,131952133980306),(769,1819512527936544812),(770,106389641527148872808505361),(771,11806208975237504294929),(772,1098986623591301172),(778,267897727153599900899482910248017527917375774766809092),(779,16107430033),(781,14430101663),(782,307042983687519092713074475052),(796,10597147007049270182735389107913762879081418211357),(797,1044958823239434373),(800,77378373619193386508279909),(805,10537320593),(810,118207835955252),(813,309517654655852330344134361124),(814,1085491219013312672),(820,32521266254068755838940655484004596924223859269668),(824,1153054011261837488),(834,16376357021),(851,37782658519626953905217568),(858,84672462872628),(863,14429495348),(864,14765711412),(865,37782510923156366763040785),(871,3164365417335621246404594833367072),(872,136904768258100),(875,2056388),(877,17181909224),(879,1720513058646966366),(882,140754468184116),(891,136354543149262),(895,127008694296791),(896,14093623348),(906,37783101282031965806452767),(926,1396146124611772457),(927,67102393472023290916814995),(928,1769950938648330244),(930,3800484172986658979881),(931,1751958533056086060),(932,1823994134176776196),(933,17181909175),(934,1720443783642538031),(939,178128199131140),(940,943345372953688209717109497897),(941,9998612718994336612418),(946,13208377720165559099433),(948,11806353092076256960529),(950,3416349),(951,3383583),(952,3514655),(953,3547423),(955,12282232979),(956,135802303840308),(957,37782732329121247551463465),(958,4612194981816908103728),(961,139100503121972),(962,3449129),(963,3481897),(964,14647106643980540108804),(965,3547433),(966,140754199806004),(969,1819512527466643500),(971,131956228079773),(977,115154169283443240294711316),(980,3137847),(989,3547457),(991,7464808182514804135206361469042733),(992,3252549),(993,89464680079549716725309476),(994,3318085),(995,1396163716931960851),(996,73751559406502081165754420),(999,16577429556),(1001,126035018123768025208995866),(1003,129661795582611912733114394),(1007,3383639),(1008,1044962121103302792),(1010,16979828788),(1011,1945623766286172220),(1012,16711983319),(1016,3318105),(1018,15532708012996233412658),(1020,136905774383158),(1025,3514721),(1029,3416421),(1030,3449189),(1031,3481957),(1034,33249260523574189116170278),(1036,3449191),(1037,3481959),(1042,1032473428561901739074327486470),(1045,15532901661179784798246),(1047,3925084980185476507737997389529068100477354016),(1048,33854018585804027250196524),(1051,4612194981816907989030),(1052,3481969),(1056,12617924660),(1059,1135025313731870844),(1060,1080969473349263401),(1063,4612194981816908365865),(1072,4280126567442128027684),(1081,4612194981816908365884),(1093,37783211921949165862912029),(1098,14020088513049668231213),(1104,115758484614792717451845673),(1105,1711436584387518493),(1133,115465624150917801633890374),(1136,37783433336941040001228877),(1138,126034354072493372836585513),(1139,2109625644955272838257960854781960),(1140,132506655137927),(1143,14765154356),(1145,495449289687171103),(1146,15101100189),(1147,138555176222816),(1149,12617670708),(1151,1720442135247331383),(1152,986376289995956364),(1156,13134545706772720951337),(1168,1310865),(1172,564558692109422070631152033820),(1173,126035128849273409461723177),(1178,100615851221105),(1182,15101288500),(1183,12282265652),(1184,127008492937414),(1186,11806353092076257116189),(1198,136354073264332),(1204,14905446623357811671084),(1209,309520072249196622269336969245),(1213,136351724003460),(1217,11437373174605322534943),(1218,12953198728),(1220,562997785868541983),(1222,136349240836228),(1223,16712007863),(1236,945894395627069972385255710814),(1242,139104328851662),(1252,210013029621791),(1256,210013029621815),(1261,76473782579684604398510133),(1262,210015110283326),(1264,210013029818430),(1266,3383607),(1267,1720443783642275871),(1268,3416445),(1269,14056855885013754445856),(1271,1013430876867518624),(1273,77380587606847829990670493),(1274,11437373172956055117855),(1275,3383679),(1276,3137917),(1280,16376283269),(1281,136350113390724),(1283,176478999003198),(1287,279805582186631672750512930848),(1288,1116981224716894238),(1289,35063018219430295808540720),(1294,4612194981816908169281),(1295,2040039),(1296,1396163716931960863),(1297,136353803935839),(1298,1153045214363123871),(1299,7932847631706153353351),(1300,287228385538451353318900097044),(1302,140749702610984),(1304,2892097),(1305,250093206785087918140614320157),(1306,15827743316089871400992),(1308,210015110414430),(1311,134155519803597),(1315,1720442134173589559),(1316,1720443783441031223),(1317,3137857),(1318,4612077867331848757265),(1323,11806353092075787198481),(1324,262472003526792244406432153644),(1326,1843405),(1329,2150128559605231334346751075393563),(1331,14429716615),(1333,136905574121655),(1337,262470492037476332793191841836),(1338,106115154305160),(1344,1121523864993710215),(1346,139104395993248),(1347,2150190453584585897409895756611588),(1351,1720437186975481918),(1353,16980263069),(1357,3416373),(1358,1153060607593439420),(1359,16980304029),(1361,4058707070319363227680),(1362,287221736372624968617094840352),(1365,88521356574736),(1366,11474383777786751598630),(1367,3969690553638714945877731433676775144420655140),(1368,123705595445384),(1369,3383655),(1370,37783101291044110716018729),(1371,520010609654045720836650860347833543065631),(1372,1153054010859290769),(1373,210013029646387),(1375,408555275982403930960687833136),(1376,37783101291024319976439840),(1377,12953297032),(1378,9445872513900344090685),(1383,3121509),(1385,309521886338902304169849552916),(1389,1679517),(1392,1711436585662906428),(1396,12282232991),(1399,1396151622304153638),(1400,10537279624),(1401,16712122600),(1412,11843372712352948125756),(1414,1441205211434975263),(1416,139104932995287),(1425,11363433064927097757716),(1426,89464680070535919931039782),(1428,1711436585461653596),(1429,1396151622304178214),(1431,4612122897831168360479),(1437,309521886338974364513270726688),(1442,1139537163991171100),(1447,3547447),(1453,89464680070542517336350758),(1456,1860038327513047062),(1462,11437445226701668032534),(1464,126038633730647414276530217),(1465,1121531010141839510),(1467,126035128835757662777286697),(1470,1310853),(1473,287221736446443471758726299680),(1474,14020088513050473963612),(1477,11806353092076122742801),(1484,9298258014618626179228),(1488,1720442133703827487),(1492,11437373174605322559519),(1493,1720442135448969310),(1494,3579060199205053530143),(1497,17181909238),(1503,1396163717401862163),(1504,126035128867289459990429732),(1507,15237519568273140015145),(1509,9297978755151536250903),(1514,1720443782971187231),(1517,287236245327382478658266857508),(1518,15100797078),(1519,1441187618040913952),(1525,9445818456959444705440),(1526,37783101282033065653624863),(1529,1035945575865442455),(1535,14429905056),(1538,3691789774700230119286529019314230),(1542,1153054010859307201),(1545,1116971880008785961),(1548,37783211921961261162004511),(1549,1135012671898640540),(1550,87421308928054),(1551,132506252460225),(1553,13208364209916567396390),(1556,963870386419851397),(1559,122060220711091),(1560,279805581928377254618262143007),(1563,1080943079768596521),(1564,8302034753246812422172),(1568,107598678076772488547999780),(1569,12953313416),(1575,111225344864159682825822285),(1579,88512699531280),(1581,37782141889192951520952351),(1582,1720443782971269151),(1583,9297978754048064987190),(1584,9298194926832661831741),(1587,436884901539864605),(1588,250083535267882063511752671273),(1589,16712007895),(1590,16712081633),(1593,8892344050210917433480),(1603,131952066830448),(1604,7121262956101197283358),(1605,17181909207),(1606,11363649248705133297709),(1611,210013231210558),(1612,4612194980714175078429),(1614,36876406930837838443765801),(1615,11806425149670160670752),(1618,968371787091099795),(1619,15100780677),(1620,1117018059497611305),(1622,108202698242201285109932073),(1623,1720435537305067551),(1627,1117015317564457119),(1628,74962477582580656228262038),(1629,140752589545631),(1630,33249260523575288963399721),(1635,240188780772685948737334542358),(1637,1228933),(1639,1711436585461653564),(1640,623996742056093833370596147360),(1643,14020088509750529450013),(1644,127557308579973),(1648,1117016417612955807),(1651,12618469214426065682454),(1652,107598678076773038438522948),(1654,25636462686),(1659,16912449632),(1669,1445703313504264223),(1673,4501428928088392564768),(1674,36875705778900111823470621),(1675,132506654990502),(1679,127008023134391),(1683,1044962118283944007),(1684,136355616866513),(1688,2941239),(1689,14942340134597927993410),(1691,1396198901773951026),(1692,2292179711696774801765023678332960),(1696,127557309087877),(1698,255035295425001063863829135382),(1701,12987449133546267705376),(1702,9150670551779823460556),(1703,309520072249196622269337010231),(1709,11806208974137992667153),(1714,111225344864159682556985361),(1720,139104933036257),(1723,139104932864183),(1725,232751467765222564116929134614),(1729,139104933036273),(1732,111225344855152483302244369),(1734,16712122597),(1736,14093821435703349223455),(1737,1114135),(1738,188425),(1745,7637744768021773295752),(1746,1121496924476006559),(1747,9482761497897642754240),(1751,279805582186631672750512799761),(1752,864778549764063296),(1761,16711909586),(1764,4612194980714980483113),(1771,16644194441),(1772,1802373),(1774,11806353092075787296797),(1779,15100993695),(1784,12953297046),(1785,1108003719927685270),(1786,1085495068646211720),(1791,1153060609606557853),(1792,1139548160517439645),(1794,716158661542576182),(1795,16979828869),(1796,16711983287),(1798,10671538321),(1810,3468280653922062196768),(1813,3468280652822214918176),(1815,2353039321721917269672125079879748),(1819,16376365203),(1821,1013430876330262687),(1826,12282224785),(1829,1612350795918647366),(1831,9445854496203031314486),(1837,34155954856764911877791785),(1840,10738647173),(1842,1720443784515035223),(1848,1029997548557217048855180664870),(1849,14130597807717649653791),(1850,127557309087879),(1852,1108005919286091926),(1855,141302345375880),(1858,124807321936022),(1862,16979828883),(1863,9335169514957343031326),(1866,139104865722574),(1868,11363649245956488470569),(1869,28409064391208423985656142097124633493288001970198),(1871,1022569606016082725675769102377),(1873,16980336836),(1874,93997782959210404992327709),(1876,116011228913830),(1878,7084369465202650300469),(1881,1085494518957596855),(1888,127557309071505),(1894,1139542654636507164),(1895,1720437186975457367),(1898,864778548757430336),(1899,1044962121035686024),(1903,1860034479222349855),(1904,15237519568273610039358),(1907,141304224686144),(1909,287231407963689860433635999773),(1911,3969700083539074129605931792972945056082542628),(1912,702640713217089569),(1915,1044949473967538311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696166 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12a435c8a011319 0x16f44eb80030172 0x2344458895706f6 0x26b41fd848d032e) (w 0x16d205cc1a3000a 0x39468f84f30d3e 0x2e410dc3fb0d92 0x2dc0d18005032e)) (q (w 0x3641cc8ac2800b 0x25b4002817d01f6 0x234456d80e88173 0xe6c4ab80b90882) (w 0x3a64e9800512da 0x2cc0d1ca9f13ad 0x926002838112ae 0x8ac4ab839111a1))) (q (q (w 0x3a4124828f0592 0x270c4e989ad000a 0x9260d1800481d3 0x26e40d485c511cd) (w 0x1a3c3508cb7089e 0x16c0868ca5012e 0x383453380f9131a 0x234406f861b1cc2)) (q (w 0x3a44d68249165e 0x255c0eb82c102fa 0x2e4002896d0736 0x5ac11440979386) (w 0xfd41c540e9800a 0x16fc0d1410d890e 0x3a4124c8d10453 0x2bc2137c9ad000a)))) (q (q (q (w 0x9bc04b42a780ea 0x325c056841c812f 0x1ee431e89f71006 0xa3430388f30f62) (w 0x2b61b9853302c2 0x37c2a082b9083d 0x2dc04b426f82fe 0xae62998cc6812f)) (q (w 0x37c11f8df30f2d 0x257211fc4a90d92 0xf3c06386851be6 0x2d3c4dc82fb0d7a) (w 0xdec299886d17da 0x275c46884a913ce 0x255c1608a9f047e 0x14048896d0736))) (q (q (w 0x274c4d680970d92 0x25c11f800485a3 0x26b400282d10492 0x8a61148004847f) (w 0x8a44d686ff0471 0x2e420c80e911a2 0x25c1fd82ef00ee 0x202c4368ab68173)) (q (w 0x3a617d87a7169e 0x2e140d48acf0b15 0x9cc37089b91952 0x274c048850b13ae) (w 0x8e42bb83d70172 0x2e604b823f0dfe 0x257403d8a671319 0xc39a851d13de))))) (q (q (q (q (w 0x140bf848f04de 0x2e404b823f0dfe 0x2d3c69b84f280f7 0x279c0e7886d1a2e) (w 0xdec1fd86c9165e 0x86c4ab82c10346 0x1ec0cb88d1000a 0x2632002c9ad012e)) (q (w 0x1437f88e90c76 0xc1fd807b0bb2 0xdec15c4003812e 0xcbc1f487e6800b) (w 0x2a7c457407b86da 0x2e6355807a812f 0x15ec594804710a5 0x2532023c6e10b86))) (q (q (w 0x65e18180690aaa 0x258a0d1c72f01b5 0x86e4dd894d05ee 0x2582114c0b71295) (w 0x2dc4d5423f816e 0xb6416b87a28493 0x11c594818f0c1a 0x13e41b489630b86)) (q (w 0x34c45f40478d8a 0x32f40c9884906f6 0x64e27c86330b8e 0x9be43e88491ac9) (w 0x1b9c37488690839 0xfb472582211036 0xe0c2af84750826 0x1d472288bf0a66)))) (q (q (q (w 0x1efc62783d704de 0x1ff440488331212 0xf146bb89610816 0x13e431985c712ce) (w 0x554072857b0d5a 0x258c0c9894317fe 0xfc21383690fd2 0x11c2aa89608327)) (q (w 0x258c356819312de 0x13e41e284c10fd2 0x11e01f896706d2 0x64e29981610365) (w 0xdb44d28eeb1689 0x1ab40d482c1016e 0x11c2138dc9138a 0x157a139ca1f1382))) (q (q (w 0x5ec401888908fe 0x14cc58688ab0f72 0x55423988cb18ce 0x9cc4a7825717fe) (w 0x26c41478dc9138a 0x109c0238a1f1382 0x1e0418f8e9e84af 0x65c2d8895884e7)) (q (w 0x1ec20cbc2c90982 0xa3c15cc3a70816 0xe8455542d18b8e 0xcb415c42d781be) (w 0x65c5ff815505ae 0x37c30d8545001a 0x109c12b85c7051e 0x8ac45e4197808e)))))) (q (q (q (q (q (w 0x8ac1d08c568573 0x554168832d01ca 0x65c15c80e517fe 0x95c16485c7051e) (w 0x8a20cbc047084e 0x109c02382570592 0x244001803d032e 0x35c420788a68573)) (q (w 0xb44197832d11ee 0xae40728bff02aa 0x11c21386c5032e 0x244001803d04ae) (w 0x3bac04b89d4832f 0x6a4160836d00f6 0x524128407b8d5a 0xafc184830b1b4a))) (q (q (w 0x5ac61b88af1466 0x3943628a1f1c8a 0x2b4446409797fe 0x22bc195831f02f6) (w 0x25c4678c67006e 0xf1403d895517fe 0x9244e38427008e 0xc12b8197136e)) (q (w 0x258a023c03d0122 0x1e1c40d85e30076 0x1eac1888a9b1016 0x2cbc17c896f0f4e) (w 0x259416081d706f6 0x87c4e2407b943e 0x232c63388aa812f 0x20746998a34815b)))) (q (q (q (w 0x9743c980a10146 0x9041938297040a 0x6a42e2801d0e8a 0x3421981c712c6) (w 0x16e445f861b0a8a 0xb0403d81d704be 0x287c4b28427078a 0xfc37086ab12ce)) (q (w 0x1ee260864f06b6 0x1a3c5b981450615 0x287c0728a6b1502 0x250a050c5ef0d8a) (w 0x109c050803f00f6 0x192c1f1884680f7 0x22cc03a849d0836 0x295c6ee89bb1122))) (q (q (w 0x1e1c40d87b10076 0x1eac4f28a9b1016 0x27140eb8b2b0f4e 0x17bc5888a1f0172) (w 0x21ea051c42700f6 0x217c3dd8b8b01a6 0x1aac19786f9117a 0x28c4ac86e10b7e)) (q (w 0x2c4421380a100f6 0x28e01f823e80f7 0x28c58880b911ed 0x284114842700f6) (w 0xc023807b084e 0x10dc71740038122 0x14dc11040478876 0x11a03dc6e107de))))) (q (q (q (q (w 0x1a2425f4047887e 0x28623886f68123 0x22c40be8353026d 0x4fc0cd810314c6) (w 0x1dcc40c8c4f0f7e 0x219c0ed88091066 0x18cc0668ee110da 0x270c212857b151e)) (q (w 0x28e1bd89cb1316 0x1c6c0e78d2709a5 0x1f7c4fb830113c2 0xecc22340d393ca) (w 0x46a09bc3b90532 0x9e40e6824f0122 0x181427d8dd9026e 0x5f40c288b1111e))) (q (q (w 0x275c295803d0d72 0x46e001899f12da 0xbbc06987fd0202 0xb044cf852b13a6) (w 0x1dc62188d106f6 0x89209bc96d0006 0x13142ae815f058e 0x206441c8e4b0146)) (q (w 0x334433886903b6 0x10942bd8a8f0c66 0x272c1bd81371386 0xf44dc86ad13a6) (w 0x310c468899f0a56 0x25b400189d700ee 0x3aa4500897a826f 0x3b840f489a906c2)))) (q (q (q (w 0xf44dc8ab313ee 0x5266ec846c828b 0x22c4447860509f6 0x1ff403b817d030a) (w 0x255c080852b028a 0x6dc4e1842500ee 0x1dc09b814592ae 0x274c4cf86b912da)) (q (w 0x4de00189d7007a 0x20a0cbc17308d1 0x223c036c06d0126 0x157c30283f708ea) (w 0x65c27d8e950a3e 0x20e23388b102e6 0x16c03a8c1303bd 0x1b202dc9b90b92))) (q (q (w 0x5941fb888f0912 0x65c0418e950a3e 0x234423381731162 0x270c02d852b06f6) (w 0x27944018b6d05f6 0xb0474c87990f42 0x274c4cf86b912da 0xc4eb803d1372)) (q (w 0x464182405b826e 0x6fc32c83611066 0x25ec447847f0522 0x267c0808387030a) (w 0x18401e89b90b92 0xf1a036c9c30c66 0x25ec2778417095a 0x7f4036807100ce))))))) (q (q (q (q (q (q (w 0x26e42e486b91386 0xc03089d3007a 0x12943e9406d93ae 0x1c4c5398a630107) (w 0x27dc4e4808b06fa 0x20e432c87fd0ede 0x1ffc40086110c1e 0x3a542af8d3908a2)) (q (w 0x11fc148814909f6 0x5f40c288b1111e 0x29d408088d102aa 0x26e42e489cb1316) (w 0x45a030c061007a 0x2fc11384b902e6 0x11ac16984ad0eee 0x19c4bd84ef1be2))) (q (q (w 0x1ae4036806100e2 0xc4eb89d3133e 0x4dc02d895700c3 0x30a41f2405b92da) (w 0x732045c351039a 0x22c07083870136 0x3b9c03b822f043a 0x25b407784110562)) (q (w 0x1044468408b8006 0x1e644f289f7056e 0x26e01e89b91d32 0x128c2558ce704ed) (w 0x3f2070ca0107c2 0x1f7c07080ef92f6 0x101c36b82ba81c3 0x34a420980ef000e)))) (q (q (q (w 0x31041eb860b1d46 0x267c07088091212 0xf44dc81a90d5a 0xc12003c9c30006) (w 0x45c116837f03ee 0xb4c25680bf0972 0x1c403380f7131a 0x11740be8465000e)) (q (w 0x3a5424387e0800f 0x29a070c5d90292 0x12b405f8227022e 0x3dc4c6846b05a6) (w 0x1c070807100ce 0x255c232845d02fa 0xc4cf852b0136 0x275c35c805b0116))) (q (q (w 0x11fc4f5405b92da 0x22c444785050156 0x4040aa817d030a 0x26e4468860d0a5a) (w 0xc4cf803d1886 0x25b402d89d300ee 0xf84214846c8137 0x255c0db804b080e)) (q (w 0xdec01e838b0836 0x22c405285bd08ea 0x8bc03b86f10aa2 0x2b0c001899f0a5a) (w 0x26c03b8c4311a2 0x79a025c05b12da 0x2ae4e9809b807a 0x16a077cdf11161))))) (q (q (q (q (w 0x288a055c04b0156 0x25ec6f841198006 0x22c40be813796fa 0x6de50180fa832f) (w 0x6fe0b98c4300e2 0x98453184a50fad 0xddc55989f708a6 0x2384429885d06fa)) (q (w 0x141405288a30b7a 0x1b842bd82d50a5a 0x17141868957032e 0xf44dc89cb1316) (w 0xc4cf81bf11a2 0xdec0698798838f 0x33620efc2c11d32 0x8dc235897b00e2))) (q (q (w 0x27dc51c84571062 0x11d4429837d06ee 0x14b405288a30b7a 0xc4cf81bf11a2) (w 0x77c4ab81971386 0x193c0e389c30bb2 0x2344296803d1372 0x2ac001899f037e)) (q (w 0x12e4b6805b0096 0x12c02dc0771b25 0x29671b898c80e3 0x20a055c14900ce) (w 0xdf409e8a730e26 0x20e455b89c90cb2 0x2004307880b13ee 0x34e422887ff0ffa)))) (q (q (q (w 0x2ac27d8e950abe 0x255c036846b046e 0x6a4148847f019e 0x223c10688d10d5a) (w 0x37c40df89b91952 0x1ae401e8ccb0b6e 0x31c4e5898b13ae 0x274c001899f0a56)) (q (w 0x20e04d807080db 0x1b204dc50501dd 0x12c4b689d30106 0x7b4052408380e2) (w 0x29c2308459060a 0x1b7c30582ba814b 0x206c40588691882 0x18940f840a7902e))) (q (q (w 0x16b2055c4590756 0x31c2bd85c5014e 0x3acc4e140a78a56 0x3a1418281cf014e) (w 0x147c243807d0156 0x255c22e80a51d2a 0x234435681a9019e 0x37c40df89b90396)) (q (w 0x1ae401e8ccb0b6e 0xc4cf80c713ae 0x11f43eb82aa80fb 0x4f426381c708f2) (w 0x223c10688d10abe 0x262c2db8df1037e 0x28e44ee885d1006 0x1be442989f704ca)))))) (q (q (q (q (q (w 0x1aac37080c70136 0x1f4001899f0a56 0x12c4b680830c9e 0x1ea439e404b80e2) (w 0x6fc4b640718e9a 0x46c06987fc8107 0xb041bd80a305de 0x20c468811913a6)) (q (w 0x275c01e89b90d5a 0x25b402d8003133e 0x267c35c814480b7 0x1dc00189d7007a) (w 0x16c080409b92da 0x20c468888f02be 0x26144e9809b00ee 0x35ea02dc96d00ee))) (q (q (w 0x33c1bd80050246 0x1b4030409b8582 0x3a2030c05b12da 0x255c16080cf06f6) (w 0x16c65481a900c2 0x4644cf89d31316 0x26e4356808311a2 0x4e202dc003007a)) (q (w 0x21ac401855f09f6 0x11fc0af89dd048e 0xefc447836108b2 0x26244ab8cd10302) (w 0x274c18e85510e66 0x234408c8003133e 0x22c40be86f10106 0x25b4025805b0676)))) (q (q (q (w 0x1864eb808b00b7 0x71423e808914c5 0xdec19b809b1af6 0x2344458888f019e) (w 0x5540b9817d030a 0x11444b689cb1316 0xc7402d8ee70416 0x14ac4eb86b90096)) (q (w 0x1b61608003133e 0xdec0ad8e9b05f5 0x3b9c22188d1019e 0xc744eb80491372) (w 0x14ac02d896d0096 0x1841608003133e 0x2446ff404980da 0x3dc742406d8a46))) (q (q (w 0x19c407085b5075a 0x117403e80070d96 0x82c295804912ae 0x18435c804b063a) (w 0x3b9c4cf806d1162 0x25b44eb800300b6 0x9746988b6c800f 0xdec73989e68093)) (q (w 0xc4cf808311a2 0x375c080405b800e 0x16c4ab80618eee 0x1c19d88b102fa) (w 0x18e2003c96d0096 0x12e356836d0582 0x12c458852313e5 0x274c39d803d1372))))) (q (q (q (q (w 0xe5c2a889cb1316 0x275c35c852b000e 0x2e0a025c003133e 0xdb41608d130cea) (w 0x1d24131871a80b7 0x30402086e913ee 0x344c3d881af035a 0x3bac0ff8e2b09fa)) (q (w 0xb040b3832d1bba 0x39d2020c6ad06da 0x8bc00a812f07f2 0x1242da89c280db) (w 0x2b6c097832b063e 0x34a401b80cf00da 0x23444c686950d3e 0x381c5498e8d0d0a))) (q (q (w 0x26e402088b108ce 0x275c35c804b007a 0x14ac00389cb1316 0x344a025c003133e) (w 0xcbc3708d4f0ab6 0xdb4025807d8d56 0xc4cf852b000e 0x20e6eb80f88097)) (q (w 0x2260b580dd01ce 0x3f2045c65f1ce9 0x234406e809b80ee 0x12c4ab800718ce) (w 0x1a7c2da89d28147 0x37645008b251d2a 0x3b4187819d039e 0x37401e89b90d96)))) (q (q (q (w 0x10f40ec8824814b 0x17144848c410406 0x29e40581a90d5a 0x13ec095809f0abd) (w 0x73c25c81030402 0x29418784ad017e 0x1ae405389c30d96 0x344c451836113ae)) (q (w 0x1db44f487851006 0x1ed43dc82bf0cfa 0xa345c58a330f66 0x37419681670a56) (w 0x12c4ab8c6711a2 0x26e405181a9000e 0x27e001899f007a 0x37404f8e0d111d))) (q (q (w 0x255c0038c6711a2 0x34a4045409f8096 0x263439d89db07f2 0x2a743428091025e) (w 0x148c5498e8d1c0e 0xdc4eb831d0d72 0x22456d88d10b7e 0x12c4ab809f1162)) (q (w 0x1e00383970aa2 0x2d6c10480391049 0x202c3c28839034e 0x327c3d987b50f6e) (w 0x17241478167065a 0x81c4b640398352 0x9b4004404b935a 0x1c025408b8832)))))))) (q (q (q (q (q (q (q (w 0x32ec2c1895c8097 0x11a204fc175144a 0x1cd4051c6b90a2a 0x1644688175013e) (w 0xc1cb899f1162 0x12c04fc007135a 0x1fc42ca40a592ae 0x323429c84e513a2)) (q (w 0x1e9c5a78a9b10da 0x26e450188d11752 0x272c0938ca71562 0xb0400389ad133e) (w 0x3172055c00313a6 0x23445d48b4f10da 0x29403b80aa817f 0x15c2052c9570096))) (q (q (w 0x2f740a580930dee 0x127c159807318e6 0x275c0628163111e 0x255c4e581750282) (w 0x1c4d680a50096 0x24c02c88d08127 0x255c0258003133e 0x24046a6857080b3)) (q (w 0x5fc52e802f19c2 0xaa2017c8f50a2e 0x2ac41cc8519095a 0x1c4d6802f1406) (w 0x5fc54289d7017e 0xc4cf80591162 0x12c4ab8007135a 0x14540a4402f814a)))) (q (q (q (w 0xcb4468823113ae 0x4c6f389b912da 0x274c001899f024e 0x26b41ac88b100ee) (w 0x25ea009c02f000e 0x8bc6fa809b07c2 0x26b4017801300ee 0x2840134013800e)) (q (w 0xad424f818b020a 0x1c744dc888f0c62 0x21b474c83bd010e 0x2d3c0618a9b0ee2) (w 0x27d451487a70f5a 0x338446880cf06f6 0x1aac370833b0a4e 0x1cc432e89d7181a))) (q (q (w 0x272c4c5818900c6 0x26b40098003133e 0x26e2013c8b1000e 0x26b40098c99024e) (w 0x3a3a017c9d3000e 0x4ec01789d7013e 0x25b2025c8b1000e 0xe7402cc9d700c6)) (q (w 0x26b402588d11312 0x22c4001899f000e 0x8e400780828097 0x26b40ba80dd0ae2) (w 0x624030400f800e 0x26e2041c007135a 0x344c33e812718d2 0x20c4b6832d06e6))))) (q (q (q (q (w 0x234429c808382ae 0x26b40258957001e 0xa44001899f000e 0x22c4009888f13a6) (w 0x21e52e8ce0801f 0x2342049c007135a 0x12c4ab80930106 0x1c4d6800f0a4e)) (q (w 0x4c44789d30522 0xbc4eb400f9162 0x26b4458800f0a2a 0x2df40db400f800e) (w 0xbe00389ad02fe 0x26b44eb86b908ed 0x2b6c670404b800e 0x262401788d08107))) (q (q (w 0xc4cf89570096 0x3a344bd85dc805f 0x4dc4b6404b9c0e 0x234402589d7149a) (w 0x3c0bf802f0112 0x26b40098003133e 0x312007c88f000e 0x2c241ae402f82c6)) (q (w 0x307c2b8896d09f6 0x1b84043804b8932 0x2a144eb86ab0676 0x1c4d6801302ea) (w 0x21e458800f111e 0xa341b98e2518d1 0xf44b689b9065a 0x1c4d6801300c6)))) (q (q (q (w 0x55c001899f0a72 0x223c458808711a2 0x18401389568113 0x275c526896d0312) (w 0x4c04388d10112 0xc4cf8007135a 0x1cfa013c00f111e 0x3e41cf8dd706c2)) (q (w 0x255c42f80dd0f76 0xa3419780b915c2 0x307c61c896d09f6 0x5fc08e84990026) (w 0x26b414389d70d56 0x223c041813b000e 0x3c00389ad004e 0x29340c1896c80c3))) (q (q (w 0xa1c4eb806111a2 0x4c447800f004e 0xc4cf8007135a 0x3c0c38920801f) (w 0xb82003c007135a 0x402007c2dd0a6a 0xc00f401380e6 0xf402089b0804f)) (q (w 0x287c03489bd06d2 0x281c6ee4061800e 0x259a041c63306da 0x20642d34087807e) (w 0x32bc24488670832 0x26d46d888bf031a 0x280425c810101fa 0x1dc19085c30af6)))))) (q (q (q (q (q (w 0x1b6c31986950e46 0x1c16f86af0db2 0x19d40ca40838106 0x4266800f0b5e) (w 0xdd417e81d50f8e 0x396c556879906f2 0x21c3198001978e 0x75c2e382c100d2)) (q (w 0x1ce436d400f8592 0xb7c0418089807e 0x1c2958061001e 0x307407e400f804e) (w 0x22f416f8077070e 0x5b44a18c670072 0x287c001800f007e 0x166c4db400f800e))) (q (q (w 0xcb402d80410342 0x3c4e384f912aa 0x1c01380690a56 0x1c8c009887c801f) (w 0xfc4b7405b82aa 0xb7c02d86da8107 0xb040eb800080b7 0x250a000c5c70c66)) (q (w 0x20c02d8001007e 0xda427c80870a56 0x1a4007816702ca 0x2eaa000c007004e) (w 0x66c1388ecf1dde 0x1e7c55989f7101e 0x16e2bd85c70f32 0x6c0e780d70615)))) (q (q (q (w 0x1e2c40c825b1846 0x884436886707e2 0x19f416182c51756 0x1b1c22f8b23057e) (w 0x16c31985c7000e 0x6e1e286ad0352 0x1e2c053828904b5 0x884436886507e2)) (q (w 0xb7433e82c31756 0x1ab40d4805b0b8e 0x13a4417405b878a 0x13c440c82810ffa) (w 0x47c5438c23102a 0x16c19283370252 0xf1400d80c10186 0x86c319852b0b8e))) (q (q (w 0xda427c80871b1a 0x1c06486c705e2 0x16e01e89b08037 0xfbc23d803514e5) (w 0x19641b3867d0cea 0x18cc7678bab11b6 0x11402d85c7141e 0x2a6c41c852b19da)) (q (w 0x1ecc3db8ab313ee 0xe41478c9f0f62 0x32419683c5143e 0x2e2c52581fa806b) (w 0x6a44468849154a 0x26dc64380dd0d5a 0x14ac633803d119e 0x6c1cb832d006a))))) (q (q (q (q (w 0x6e00386c70192 0xbdc2048e4510f9 0x6c0b381650106 0x601380070002) (w 0x13e41b4852b0225 0x6a01ac0070037 0x1c007801b82ce 0x1852007c001004e)) (q (w 0x1be466b86790dc6 0x1ecc2e38ab313d2 0x17ec309805b0f62 0x327c1aa80c10186) (w 0x3242d286cf1b92 0x141419d86ab143e 0x19f432d4039878a 0x114c24188e10872))) (q (q (w 0x14b41b2855f0fb6 0x2e2c61b8e45119e 0x1ffc40b8945074e 0x17143538b770f66) (w 0x26dc2bd82af0352 0xe44e089c71c12 0x1c50f8035072e 0x141419d86f1004e)) (q (w 0x400d800f0002 0x227a000c007004e 0xf4454803f0996 0x287c4558003114a) (w 0x73c22d400f800e 0x155c40a8aa31126 0x324147852b0c66 0xfc44f8a1f1156)))) (q (q (q (w 0x3c44e8e091152 0x22bc00188a5000e 0x3c44e401b8002 0x227c2048ef11c8a) (w 0x4457801b007e 0x1902000c02b000e 0x25aa007c5391912 0x8c4465401b807e)) (q (w 0x9646f388ce806b 0x94c47b4039865a 0x40838006808b 0xcec0c783208127) (w 0x26e27c80070346 0x26c01f8c990641 0x24c00084f9000e 0x16c09385668137))) (q (q (w 0xcec0008a1f031e 0x27e04d8093000e 0x31444681550025 0x27c4aa89c7005e) (w 0x1c064809b0126 0x37242b3805a8027 0x702017c007143e 0x8430c83a9103e)) (q (w 0x26dc0eb858d1d4a 0x27044e3899d12aa 0x287c0018127005e 0x24c19d8001000e) (w 0x2322010c0130136 0xcec12c8e091bce 0x400380271b92 0x4c049809b0042))))))) (q (q (q (q (q (q (w 0x9e3e083d88027 0x8400980391339 0x400180930136 0x2ad401e88a88027) (w 0x22ac18b889d0346 0x1c03188b3143e 0x324059889c8043 0x227c0038a1f1156)) (q (w 0x22bc00080930042 0x49c494402f8026 0xbc04980010042 0x20a000c013115e) (w 0xa8a009c0db0e46 0x4c4b7802181a2 0x1a009c0070002 0x11044a1402f807e))) (q (q (w 0x2a4c2338275117e 0x25844b2896f1c0e 0x40038a1f005e 0x32009c4f90026) (w 0x84000402f8912 0x35407d4021800e 0xaba031c16b0073 0x4c1cb80070042)) (q (w 0x24e0b58ae88043 0x9d44658bad129d 0x2a4c50f8e0708ce 0x4015828f000e) (w 0x27e23380008137 0x27c45e82751525 0x4164822b1c0e 0x8404d802b051e)))) (q (q (q (w 0xc003801f0026 0x12e46ec82748137 0x9c13f409f8d66 0x202c3b482091212) (w 0x201c3ff87bb0f16 0x24c469852d0abe 0x183c308809f09f6 0x22440b4847f070a)) (q (w 0xa3c001801f126a 0x287c4e285c7139e 0x9e0d486ad000e 0x1f0c0d58c8d04e5) (w 0x9c4ac82c106c6 0x27144e782690352 0x287c010802b0136 0xc003801f0002))) (q (q (w 0xf408740218026 0x9e2958b611012 0x255401380cf1d99 0x1a541eb82a3013e) (w 0x27542918a93096e 0x4c01089c11356 0x7c000811d143e 0x1c0838003000e)) (q (w 0x7c295802a8027 0xb7c04440218006 0x9e00380130de2 0x19455684cd16d9) (w 0x1961b485c703ae 0x13ec5e088351b11 0x18340d4887d1092 0x250c1908935013e))))) (q (q (q (q (w 0x171c2958065007e 0x7c000800706d2 0x9c001802b0026 0x3724059805a80cb) (w 0x287c013801300ca 0x28c42af405b800e 0x2324090847f1ab6 0x27c049888709f6)) (q (w 0x16c0b6803d126a 0x1941978dc90042 0x4c0008007004e 0xa9c44640218056) (w 0x171449587b31716 0xcbc01e89b7055e 0x844e0801b072e 0x40038a1f0056))) (q (q (w 0x11da009c0130de2 0xfc45f401b8d66 0x4c00d80068043 0x1cb44b740018002) (w 0x2fac00640138e3e 0x9e24a8a25002e 0x23da022c0451295 0x1ac4d1405b85ea)) (q (w 0x19a44724065807a 0x148c54e406b9016 0x271418e8a930e3e 0x232c05685bf006e) (w 0x2260008007143e 0xc742918a9d1525 0x22f46338037113a 0x1c000871f0e96)))) (q (q (q (w 0x24e07f8268806f 0x16343488ac50039 0xc842f786d30d5a 0x32c1b480130106) (w 0x4e00380010c9e 0x18404484671155 0xbc40038a1f138a 0x27143fc8d8280c3)) (q (w 0x17c3c44083943e 0xc9c19c82970092 0x17142c6823d040a 0x904038801d0352) (w 0xda419081d70e8a 0x1aac00f83c5010e 0x432780cb0006 0x287c04b401d800e))) (q (q (w 0x126000864f000e 0x17e378801d0ef6 0x193c06583c91285 0x287c1e4894e80e3) (w 0x2261e4816c810f 0x250a013c175004d 0x1cac01340978e96 0x419f802a804f)) (q (w 0x1a5402e409b800e 0x403286e115de 0xcbc16080070d66 0x26c378804903ae) (w 0x3174495886480bb 0xc0354065865e 0x1c00085ef143e 0x3b52035c5c50352)))))) (q (q (q (q (q (w 0x287c03b8387007e 0x1c0008003057a 0x2418d800a8137 0x12e40e78131025a) (w 0x227c5a781010602 0xdec4f385bd10da 0x26c010838f019e 0xb0434886950d2e)) (q (w 0x1acc038898f0546 0x3fc295896f00ee 0x419f82bd0056 0x1c01f8003003e) (w 0x1c400e80128017 0x2c00080070d66 0x206c01d83208027 0x1eac54d880b0f0e))) (q (q (w 0x75c0108a210f4e 0xda400f8097004e 0x4003872b007e 0x2c00180130056) (w 0x2eb404e80048017 0x2f2c27d81c51122 0x370c0aa817b11a6 0x1a54459810100c6)) (q (w 0x273c579804100ee 0xaf407f83c50126 0x1c19f802b0a56 0xbc4001801f0002) (w 0xdb403e800b06da 0xcfc015852b0016 0xc00f8001000e 0x18c405a81cc800b)))) (q (q (q (w 0x27dc1c58e6500ae 0x228c2dd885308ea 0x22f4702889d02ce 0x160403b85bf1402) (w 0x2bcc04489590d2a 0x14ac00286b3131e 0xaf419f802b01fe 0x7c0008007143e)) (q (w 0x1d5a002c00b0006 0x20344848c410046 0x1f145708ad310b2 0x27741b386030842) (w 0x24ac16a88651cca 0x9a40fc88a88027 0x1ec401d8ddd007a 0x2a6c40587871036))) (q (q (w 0xea43d387ab13ca 0x14ac002800700c2 0x2c1b68003003e 0x121c1f5401d8002) (w 0x1714356806b16e2 0x360c34a80bd0e3e 0x2c2011c001000e 0x1d424e823b02e2)) (q (w 0x2e2c1d3887b04f6 0x22740b380230f66 0x119c50080bd1d5a 0x1c7c6c180370d2a) (w 0x2242f78a6b12b2 0x141cb801d0106 0x1c359800b0002 0x17144308012803b))))) (q (q (q (q (w 0x21c04481a90af6 0x1aac370805f065e 0x4003852b003a 0x14001801f078a) (w 0x402d80138016 0xc3402e401d800e 0x4c002801f0092 0x7419786f10006)) (q (w 0x19445e40238016 0x21c04480270b8a 0x1cac3a5801d0046 0x400380130056) (w 0x2c0028003003e 0xe28f83ea8003 0x5a002c493005d 0x32003c3950b06))) (q (q (w 0x38ec048812f0222 0x2e0b7851714ba 0xeda009c3c101f5 0x22fa00bc0df0c36) (w 0x764f388c509ea 0x101420084b10339 0x39402a40238d92 0x322c362828a804f)) (q (w 0xd24700402f8002 0x1a8c1a240378002 0xee00083490a02 0xde2918091006d) (w 0x25a2016c0010059 0xfe17f82fb03a2 0x9e00086cd004d 0x10b2020c533094d)))) (q (q (q (w 0x145c1f9404998be 0x1bc0de40558002 0xb3411a4057833a 0x5dc1e581e3088a) (w 0x16e000804d043a 0x1440bb81e50889 0x16c0ce805700de 0x22aa02bc001053e)) (q (w 0x40da405b82ce 0x17e00082e880bb 0x6c2030c001059d 0x417240638002) (w 0x1ae00082ea80cb 0xd1a037c0010595 0x41f9407d8002 0x21e000836e8107))) (q (q (w 0x10ba03cc00100f1 0x41d840898002 0x24e00084228123 0x135a04bc0010889) (w 0x42bf409b8002 0x27e0008454813b 0x2ea050c0010b25 0x430440a58002)) (q (w 0x2ae0008654814f 0x1ad2056c0010799 0x435f40b18002 0x2d600086c08167) (w 0x1b9205cc0010da1 0x43bc40bb8002 0x2fe0008782817b 0x1f3a060c0010f91))))))))) (q (q (q (q (q (q (q (w 0x414140c38002 0x32e0008448818b 0x23ba068c0011081 0x438040d38002) (w 0x38600088fa81ab 0x90a04cc0010131 0x40a640e58002 0x3a6000893e81cf)) (q (w 0x912076c00109cd 0x40cc40ef8002 0x3fe00087e481ef 0xd2a081c0011279) (w 0x408541058002 0x43e000878c8217 0x6ea088c001028d 0x400c41138002))) (q (q (w 0x46600081c28033 0x54a08dc0010421 0x4028411d8002 0x47e00082e680a3) (w 0xff2090c0010269 0x41a241238002 0x4a600083d2824f 0x53a095c0010785)) (q (w 0x4145412d8002 0x60008010826b 0x17a008cb7d0025 0x1ea44c14013820a) (w 0x41633a86771742 0x4de1b581590749 0x23a09dcc1b03ed 0x6340fa81910446)))) (q (q (q (w 0x19e5338067144e 0x89c18a81c901dd 0xf405a80ab022e 0x100c238806681df) (w 0x121c077819d01c6 0x143c00180010166 0x4340014067816a 0x1382033c067016a)) (q (w 0x1eec5ef89cb0372 0x2774199832310da 0x5841b985330082 0x3be4b688d10dc2) (w 0x43605a810d0631 0x2cc2428c2f0509 0x2344370806b0082 0x2e6427b84eb0156))) (q (q (w 0x2d4254806b0812 0x2ae077810c8083 0x264055804112d9 0x19bc156818c8083) (w 0x1f4382810108c6 0x4d407680e71282 0x101401186430802 0x2a4c00180670d92)) (q (w 0x274c25480b50082 0x1062da800c8047 0x8e0158023003d 0x37c00b86970159) (w 0x5e01e806b0002 0x20408983e10065 0x4840b581710782 0x8bc00a801101fa))))) (q (q (q (q (w 0x5c00f403380ee 0x175413340238046 0x3cc0ce84b901d6 0x12a403586cd0166) (w 0x11cc1c88b9880cf 0x1ac07886cd1cf2 0x172033c0670952 0x8a02ec06b0226)) (q (w 0x25c0684023804e 0x47c1c4830503c2 0x8c4cf402780de 0x37cc09880c28047) (w 0x4c4021407d81f6 0x38c06c80a7033a 0x12a4035831900fa 0xa52021c091016a))) (q (q (w 0x10c00b83df0166 0x234406f8cb8802f 0x16ac4e186c90326 0x12a400080171952) (w 0x8c01e89b912ae 0x19c4b6802b133e 0x1440ce4001933e 0x4e0358012802f)) (q (w 0x200bc0e1002d 0x369c6354001805a 0x8e01780011916 0xdb46a28d950425) (w 0x10e0eb8114805f 0x22fc419817104dd 0x258c3b284311566 0x193c31981d70086)))) (q (q (q (w 0x8c0004051807a 0x1b2000c01f005a 0x34c25580f51a52 0x8e26083df0106) (w 0x34c09783f90339 0x546ec838b0106 0x5c159808e80cf 0x4042438111031a)) (q (w 0x54001850f0242 0xbc4011822f00ee 0x264019800101fe 0x10642a9800c8047) (w 0x8bc03b80151a52 0x560358685007a 0x54458850512e5 0x25b435486f10002))) (q (q (w 0x4cc01186f10e6e 0x9c1ef401593a6 0x8bc1a0402381ae 0xd32013c1e10536) (w 0x30418a83050162 0x35c0138235013e 0x1ac094811d0126 0x544e9895700de)) (q (w 0x30c3818082802b 0xa8c16f86db0d2a 0x1b600a8099004f 0xc64225848702f1) (w 0x27c04180930536 0x10a45f9407d807a 0xf404180ad0716 0x20410a8d4a8103)))))) (q (q (q (q (q (w 0x292443588030066 0x287c000852b0982 0x1bc434b807d01aa 0x19415e86d90d2a) (w 0x48c4fc801c80fb 0x1f44b186a90066 0x130436c86950d2e 0xaf437080650002)) (q (w 0x1bc400a82af007a 0xa14602401d80da 0x1a5c354803301aa 0x1b640b680710d2a) (w 0x415e8065131e 0xcc06489548067 0x5600e806d002a 0x2bbc26688a11575))) (q (q (w 0x760eb836d05fe 0x140c21c81670abd 0x69401d861d1162 0xf5c2c48ce90342) (w 0xfb444786750432 0x32b452b8a47192e 0x206c40187b110da 0x1eac3d689e5169e)) (q (w 0x39c431e880b003a 0x75c2bd85c50086 0xdb44e989b90a56 0x88c0e44033807a) (w 0x39d408881f3024e 0x345c1fb848700db 0x1a5c25c809d0006 0x722038c03d0d2a)))) (q (q (q (w 0x381c01b803b0c4a 0xf6c0204037807a 0x20c25b869f0956 0x1a846a0806c8077) (w 0x345c1fb85b5090e 0xf4038803b0006 0x1ac01989c30bb2 0xce178800113a6)) (q (w 0x1c140c682a105d9 0x29413b80dd0006 0x46c25b809b1d46 0x47404b80bf00de) (w 0x72407480290062 0x255c03780e90126 0x2644e9896d0066 0xf40358015078a))) (q (q (w 0xce3748d148063 0x73c0eb8d171385 0x2d3c07c80c705fe 0x223c436817b00ea) (w 0x14ac3618a4906da 0x2df40988dd88077 0x47407480930392 0x3401d895700de)) (q (w 0xf4035868515b6 0x255c06e811a8077 0xcd460c8d4f11a2 0x1aa401d88b10a0a) (w 0x1ac00089b913a6 0xc400a896d007a 0xf401b80ca8063 0xf417a89b6806f))))) (q (q (q (q (w 0x10617a88ae8077 0x1a8c07280930391 0x1b601e8dd90972 0x325c0d08105155d) (w 0x321c4368061119e 0x30dc5a7880b063a 0xbc00e8e711c56 0x27042bd85c503ae)) (q (w 0x1b4001845105ea 0xdb40328a1f0a56 0x27042e2802e80c3 0x287c03082f504fa) (w 0xdb4019803b078a 0x14ac01b804102ce 0xce381806c805f 0xbd44aa8e4f023a))) (q (q (w 0x404c8065005e 0x3762017c031002a 0x24c02f81c90e06 0x1d2c0378065010e) (w 0xbd44b74037807a 0xbe018802f12d6 0x72201dc0c315e5 0x10634a824b013a)) (q (w 0xf457980b90076 0x27042bd801c8077 0xec2e085ef136e 0x287c524886d169e) (w 0x1ce4727401d807a 0x74032803b0bde 0xc400a80010a56 0xea00ec02f0de2)))) (q (q (q (w 0x744b5802f8bde 0x560168031002a 0x4fc04681090eb5 0x223c30b88d10286) (w 0x20e40cd8c4f06ae 0x219c43487731032 0x2a3c0ee81db10da 0x14ac2e18633019a)) (q (w 0xdb417880690c9e 0x2a200ec1671396 0x1476b8ec107b6 0x15c0898a03031a) (w 0x31c00e89c305de 0x1ac03b810101fa 0x9ac099896d05e2 0x22c400a864f0e76))) (q (q (w 0xf4000809901fe 0x22c40b381b2800b 0x4cc00280bb0b92 0x4295896d0132) (w 0x1600a864f0e76 0x17404c80bf0045 0x76002895700de 0x13042d081fd070d)) (q (w 0x2ada011c03d0c9e 0x27dc40587190cea 0xe8c46887b10f66 0x8c4e180c503de) (w 0x25c0d081c90052 0x4740748093063a 0x1ac29583c50132 0x32a400c813300de))))))) (q (q (q (q (q (q (w 0x25b400e803d051e 0x40028957002a 0x2ca435180d4800b 0x21942d989e9050a) (w 0x14ac4b68a4906da 0x4cc30686a900d6 0x7600280150002 0x255c09480d70235)) (q (w 0x16ca011c01d00d6 0x270c03780c5050a 0x1834035896d12ae 0x14ac09986a9109e) (w 0x540008023003a 0x12840134005800a 0xf450f89631362 0xb7c03b8418803b))) (q (q (w 0xa601380048047 0x17242d5805b0365 0x10c400880208063 0xc44b281d700a2) (w 0x32c00e80290b92 0x193c000852b0132 0xf40028a1f002a 0x474019874a803b)) (q (w 0xa601e8065129a 0xcc40e987730549 0x364461880cd10da 0x3f445e80c706e6) (w 0x11fc43d80750c2e 0xc0a8845108f6 0xa3c0b3806d09f6 0x250c4a8894f113a)))) (q (q (q (w 0x19450f852b006e 0xf42e4864f0196 0x2640138029078a 0x1400a8001003a) (w 0x43c02080c28003 0x1401e80db1766 0x193c00086f10e72 0x6015802d002a)) (q (w 0x5d401c4003816e 0x26e46368000800b 0x11da00ac03d136e 0xc00f401d80d6) (w 0x7e19a82588007 0x9e28a849900cd 0x2344013801f0131 0x400e80051162))) (q (q (w 0x9e001802d12da 0xa6035831d00bd 0x259a008c1750021 0x9340e4402b805a) (w 0x1ac09c812d024e 0x342c4ab4031807a 0x223c08c83730c0e 0x14540a08ab911a2)) (q (w 0xb44b680010e4a 0xfc3f884e48067 0x1ec44298b4f033e 0x317476f80cf10da) (w 0x1b8400180010aa2 0xde1b680150d52 0x9ec44780751b45 0x13ec19a888b0096))))) (q (q (q (q (w 0x11a4670800d1162 0xb44b68a5d0016 0x5d4081806b0dc2 0x272c01b88d10002) (w 0x9c01980990d52 0xb44b680150006 0x964458400b92ae 0x4400e802911a2)) (q (w 0x1bc016896d0002 0xcc04c800b001b 0xcfc005c0270006 0xbc00540158002) (w 0xb44b6400b802a 0x233c00f88ae802b 0x7e00589d2803b 0x41c23b80110039))) (q (q (w 0x7c00580650006 0x4ec068401d8002 0x1bc50f80a1060e 0x7427c401f8d8e) (w 0x18cc021400b8016 0x44000401d8016 0xa60ba80a2804f 0xf44a6801d1361)) (q (w 0x746308232805f 0x18a00ec00b051e 0x152019c7470eea 0xc601880378d46) (w 0x4a019c0250065 0x49438a4013806e 0xde001800b0726 0x26c400585c7005d)))) (q (q (q (w 0xbe01e89b9143e 0x61c2158073015d 0x50c13d8887010a 0x5640678c5b02ba) (w 0x22a446483350a72 0xc00d8103000a 0xebc43687730f76 0x287c4d88001020e)) (q (w 0xf4005836d1372 0xbe01e894d005e 0xbbc4478daf1385 0x1fc1af831d030e) (w 0x113429c815901a2 0x234435180e508de 0x140418a5d01a6 0x255c458836d0206))) (q (q (w 0x2c327825301fe 0xe600085150006 0x7ac1ff808b07a1 0x134005864f05de) (w 0x1f7401287408077 0x12045df85970b0e 0xa4c4708b4f1016 0x1df412a886d10ca)) (q (w 0x42a8836d11fe 0x1ec30686a90dc2 0x28741f8857b0c66 0x8a012c0030016) (w 0x255c51680771cfe 0x2c50e83ed004a 0xe467b802f00d2 0xd2011c0010aa2)))))) (q (q (q (q (q (w 0x287c00d800518c2 0x154467b80030016 0xe4c4ab401b8002 0x11dc46888b102b2) (w 0x1ac001800b000a 0x154401c8cf7005e 0x170c01140058002 0xbc00580050036)) (q (w 0x83c2c540058072 0x17c0d085c1063a 0x1a8c07283d70db2 0x145c02a84b70d2a) (w 0x6e000806b0016 0x234476f87b1026d 0x255c06580291162 0xa3c00080030c9e))) (q (q (w 0x8e01e800b000a 0x22c428b817f0061 0x33dc119831d066a 0xbc2a889570046) (w 0x2c002828f0002 0x44024894e8047 0x94c67b801b003a 0x42a88023143e)) (q (w 0xbc00580050b92 0x33dc1298058800b 0x2f6a008c0010aa2 0x2c3198a130066) (w 0x238427f810a803b 0xd841d7825510ca 0x284400e827b0776 0xc7401b8329067a)))) (q (q (q (w 0x272c03480010aa2 0x1ec30686a912da 0x170c14e857b0006 0x44370800b1372) (w 0x8e01e8957000a 0xbcc55984cf0fe9 0x21cc1a7885310b2 0x8c012cccf0a0e)) (q (w 0x2c31985c30af6 0x1aa44ab86e10006 0xf400280111372 0xc7401d80168047) (w 0x4c45880231386 0xa6000800512da 0xbe17780f7042d 0x1bdc1fb86470129))) (q (q (w 0x29740178ce10ad2 0x2241da81e50002 0x2344003803b002e 0x214c4fb8bd51422) (w 0x8c4e18029199e 0x42a880131162 0x255c4dc80110016 0xf4002896d0006)) (q (w 0x14e401b8872800f 0xe32009c0030016 0x13c0f1835f0a7a 0x1a540048a3f00a6) (w 0x193c16f82a3009a 0x400380650016 0x2f413d8abe8047 0x1aa431980170046))))) (q (q (q (q (w 0x4400589630c1a 0xf400382a3000a 0x1b8401280028047 0x2c2e186a90c66) (w 0x15b477b40258af6 0xb7c02686db0012 0x5c00e827b0046 0x9418e8329067a)) (q (w 0x227c14e8013117e 0x1aa4306801b0b86 0x44370896312ce 0x1400380010016) (w 0x1c00081a3007a 0x240d189648013 0x40038a1f000a 0x240d189428013))) (q (q (w 0x1e00380050002 0x52004c0050021 0x11c52c4011800a 0x20dc1ba8b29112a) (w 0x32742bd829d0eb2 0x183431981d7109e 0xac1b485c90d52 0x1403480030256)) (q (w 0x2c00486e1000e 0x213a004c03d0022 0x1cbc4a78045001e 0x255c4a1894d143e) (w 0x154400280070012 0xf4001800b0002 0x33dc28a8119000b 0xa000c0010aa2)))) (q (q (q (w 0x1e0008005001a 0x21a004c0050192 0xc7464f87b51056 0xd8418381cf00f2) (w 0x1b1c03785c71582 0x24005828f000e 0x3600280190002 0x7c63083611675)) (q (w 0x2437086f10036 0x1aa40028019072e 0x287c00689b10c1a 0xf4000800b000e) (w 0x14e40138020800b 0x1c001812b109e 0x2c00280090002 0x140168965007a))) (w 0x7143e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h59 h60 h63 h64 h74 h76 h92 h100 h106
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3761,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1010 u28 28),Z1808,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z297 u69 69),Z3905,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1189,(R Z2033 u36 36),(R u57 Z2927 57)⟩,⟨⟨(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),Z4009,(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108)⟩,(R Z1367 u59 59),Z2343,Z3187⟩,⟨⟨Z817,Z4092,Z817,Z817⟩,Z1582,Z2541,Z3508⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1890 101),Z2791⟩,⟨⟨Z370,Z3947,Z370,Z370⟩,Z1218,Z2061,(R u121 Z2943 121)⟩,⟨⟨Z678,Z4029,Z678,Z678⟩,Z1503,(R u106 Z2373 106),Z3302⟩,⟨⟨Z883,Z4131,Z883,Z883⟩,(R (R Z1629 u28 28) u64 64),Z2594,Z3569⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3835,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1085 21),(R u101 Z1932 101),Z2829⟩,⟨⟨Z465,Z3967,Z465,Z465⟩,(R u57 Z1239 57),Z2170,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z748,Z4048,Z748,Z748⟩,Z1529,Z2415,Z3319⟩,⟨⟨Z927,Z4150,Z927,Z927⟩,(R Z1657 u92 92),Z2647,Z3635⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3880,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u21 Z1140 21),(R u101 Z1985 101),Z2900⟩,⟨⟨(R u76 Z546 76),Z3987,(R u76 Z546 76),(R u76 Z546 76)⟩,(R Z1312 u28 28),(R (R u44 (R (R (R Z2247 u12 12) u36 36) u42 42) 44) u60 60),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z787,Z4070,Z787,Z787⟩,Z1553,Z2464,Z3397⟩,⟨Z967,(R u106 (R u100 Z1753 100) 106),(R u100 Z2683 100),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1015 u28 28),(R u100 Z1848 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z308,Z3911,Z308,Z308⟩,Z1195,(R u100 Z2044 100),(R u121 Z2931 121)⟩,⟨⟨Z622,Z4013,Z622,Z622⟩,(R Z1390 u92 92),(R u106 Z2356 106),Z3206⟩,⟨⟨(R u76 Z822 76),Z4096,(R u76 Z822 76),(R u76 Z822 76)⟩,Z1591,Z2565,Z3514⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1064 85),(R u101 Z1895 101),Z2796⟩,⟨⟨Z401,Z3953,Z401,Z401⟩,Z1222,(R u121 (R u106 Z2093 106) 121),(R u57 Z2951 57)⟩,⟨⟨Z690,Z4034,Z690,Z690⟩,Z1510,(R u63 Z2385 63),Z3306⟩,⟨⟨Z898,Z4136,Z898,Z898⟩,Z1634,(R Z2616 u59 59),Z3575⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3841,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1106 85),(R u101 Z1937 101),(R Z2853 u127 127)⟩,⟨⟨Z528,Z3973,Z528,Z528⟩,(R u57 Z1251 57),(R u44 Z2175 44),(R u121 Z3039 121)⟩,⟨⟨Z760,Z4055,Z760,Z760⟩,Z1537,(R Z2431 u127 127),Z3325⟩,⟨⟨Z932,Z4155,Z932,Z932⟩,(R u37 (R u1 Z1672 1) 37),Z2660,Z3644⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3884,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1156 85),(R u101 Z1995 101),Z2906⟩,⟨⟨Z551,Z3992,Z551,Z551⟩,(R (R Z1337 u74 74) u92 92),Z2299,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z797,Z4074,Z797,Z797⟩,Z1558,Z2475,Z3427⟩,⟨Z971,Z1757,(R u100 Z2687 100),Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3782,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1031,(R (R u100 Z1865 100) u108 108),Z2766⟩,⟨⟨Z334,Z3916,Z334,Z334⟩,Z1201,(R u100 Z2049 100),(R u121 Z2935 121)⟩,⟨⟨Z648,Z4019,Z648,Z648⟩,(R u21 Z1449 21),(R u106 Z2362 106),Z3210⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4100,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z1603 u127 127),Z2583,Z3521⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1069 85),(R u101 (R Z1904 u69 69) 101),Z2806⟩,⟨⟨Z405,(R Z3958 u60 60),Z405,Z405⟩,Z1226,(R u121 Z2106 121),(R u121 Z2974 121)⟩,⟨⟨Z713,Z4040,Z713,Z713⟩,Z1514,Z2391,Z3310⟩,⟨⟨Z904,Z4141,Z904,Z904⟩,Z1642,(R Z2620 u59 59),Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1110 85),Z1958,Z2863⟩,⟨⟨Z532,(R Z3978 u60 60),Z532,Z532⟩,(R u121 Z1274 121),Z2188,Z3089⟩,⟨⟨Z775,Z4059,Z775,Z775⟩,Z1541,Z2435,Z3333⟩,⟨⟨Z941,Z4159,Z941,Z941⟩,(R u101 (R u65 Z1698 65) 101),Z2675,Z3661⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3897,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u85 Z1167 85),(R u101 Z1999 101),Z2910⟩,⟨⟨Z557,Z4000,Z557,Z557⟩,Z1341,(R u101 Z2311 101),Z3158⟩,⟨⟨(R u76 Z808 76),Z4083,(R u76 Z808 76),(R u76 Z808 76)⟩,(R u63 Z1562 63),(R Z2483 u108 108),Z3465⟩,⟨Z982,Z1785,Z2691,Z3730⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3787,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1039 u92 92),(R (R u100 Z1869 100) u108 108),Z2771⟩,⟨⟨(R Z352 u69 69),Z3943,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1213,(R u100 Z2054 100),(R u121 Z2939 121)⟩,⟨⟨(R Z669 u69 69),Z4025,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1490 85),Z2369,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4127,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1608,Z2590,Z3563⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3829,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1077 21),(R u37 Z1908 37),(R u63 Z2814 63)⟩,⟨⟨(R u65 Z446 65),Z3963,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1232,(R (R u106 (R Z2166 u74 74) 106) u108 108),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R Z723 u74 74),Z4044,(R Z723 u74 74),(R Z723 u74 74)⟩,Z1518,(R u63 Z2401 63),(R Z3314 u127 127)⟩,⟨⟨Z922,(R Z4145 u60 60),Z922,Z922⟩,Z1652,Z2643,Z3618⟩⟩,⟨⟨⟨Z139,Z3876,Z139,Z139⟩,Z1129,(R u37 Z1969 37),(R Z2884 u64 64)⟩,⟨⟨(R u76 Z542 76),Z3983,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1294,(R Z2218 u108 108),(R (R Z3102 u92 92) u108 108)⟩,⟨⟨Z780,Z4063,Z780,Z780⟩,Z1545,(R u44 Z2446 44),Z3351⟩,⟨Z946,(R (R Z1734 u36 36) u42 42),(R u100 Z2679 100),Z3670⟩⟩,⟨⟨⟨Z284,Z3901,Z284,Z284⟩,Z1180,Z2020,(R u57 Z2923 57)⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4004,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,(R (R Z1363 u28 28) u59 59),Z2325,(R Z3181 u64 64)⟩,⟨⟨Z813,Z4087,Z813,Z813⟩,(R u63 Z1571 63),Z2488,Z3491⟩,⟨Z986,(R u100 Z1798 100),Z2700,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1011 u28 28),Z1809,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z298 u69 69),Z3908,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1191,(R Z2034 u36 36),(R u57 Z2928 57)⟩,⟨⟨Z618,Z4010,Z618,Z618⟩,Z1378,Z2344,Z3200⟩,⟨⟨Z819,Z4093,Z819,Z819⟩,Z1584,Z2560,Z3509⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3797,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1060 85),(R u101 Z1891 101),Z2792⟩,⟨⟨Z372,Z3948,Z372,Z372⟩,Z1219,Z2064,(R u121 Z2944 121)⟩,⟨⟨Z681,Z4030,Z681,Z681⟩,Z1504,(R u106 Z2374 106),Z3303⟩,⟨⟨Z894,Z4133,Z894,Z894⟩,(R Z1630 u64 64),Z2604,Z3570⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3837,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1103 85),(R u101 Z1933 101),Z2838⟩,⟨⟨Z476,Z3968,Z476,Z476⟩,(R u57 Z1242 57),(R u44 Z2171 44),(R u121 Z3027 121)⟩,⟨⟨Z749,Z4050,Z749,Z749⟩,Z1530,Z2417,Z3321⟩,⟨⟨Z928,(R Z4151 u60 60),Z928,Z928⟩,(R Z1658 u92 92),Z2648,Z3637⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3881,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1142 21),(R u101 Z1986 101),Z2902⟩,⟨⟨(R u76 Z547 76),Z3988,(R u76 Z547 76),(R u76 Z547 76)⟩,(R Z1314 u28 28),(R (R u44 (R (R Z2248 u12 12) u36 36) 44) u60 60),(R u57 Z3111 57)⟩,⟨⟨Z791,Z4071,Z791,Z791⟩,Z1554,Z2465,Z3412⟩,⟨Z968,(R u100 Z1754 100),Z2684,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1016,(R u100 Z1854 100),Z2753⟩,⟨⟨Z309,Z3913,Z309,Z309⟩,Z1197,Z2045,(R u121 Z2932 121)⟩,⟨⟨(R Z643 u5 5),Z4014,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1391 u92 92),Z2358,Z3207⟩,⟨⟨Z823,(R Z4097 u60 60),Z823,Z823⟩,Z1596,Z2567,Z3515⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3820,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1065 85),(R u101 Z1896 101),Z2802⟩,⟨⟨Z402,Z3954,Z402,Z402⟩,Z1223,(R u121 (R u106 Z2096 106) 121),(R u57 Z2953 57)⟩,⟨⟨Z695,Z4035,Z695,Z695⟩,Z1511,(R u63 Z2388 63),Z3307⟩,⟨⟨Z899,Z4137,Z899,Z899⟩,Z1635,Z2617,Z3577⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1107 85),(R u101 Z1939 101),(R Z2856 u127 127)⟩,⟨⟨Z529,Z3974,Z529,Z529⟩,(R u121 Z1265 121),(R u44 Z2177 44),(R u121 Z3040 121)⟩,⟨⟨Z768,Z4056,Z768,Z768⟩,Z1538,(R Z2432 u127 127),Z3327⟩,⟨⟨Z933,(R Z4156 u60 60),Z933,Z933⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2668 u36 36) u60 60),Z3645⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3885,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1157 85),(R u101 Z1996 101),Z2907⟩,⟨⟨Z554,Z3997,Z554,Z554⟩,(R (R Z1338 u74 74) u92 92),(R u101 Z2304 101),(R u57 Z3124 57)⟩,⟨⟨(R u76 Z804 76),Z4075,(R u76 Z804 76),(R u76 Z804 76)⟩,Z1559,Z2477,Z3441⟩,⟨Z972,(R u106 Z1758 106),Z2688,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3783,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1034,(R (R u100 Z1866 100) u108 108),Z2767⟩,⟨⟨Z335,Z3940,Z335,Z335⟩,Z1202,(R u100 Z2050 100),(R u121 Z2936 121)⟩,⟨⟨Z657,Z4020,Z657,Z657⟩,(R u85 Z1475 85),(R u106 Z2366 106),(R u63 Z3226 63)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4124,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1604 u127 127),Z2586,Z3524⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3826,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1073 85),Z1905,(R u63 Z2811 63)⟩,⟨⟨(R u1 Z408 1),Z3959,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1227,(R u121 Z2109 121),(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R Z718 u74 74),Z4041,(R Z718 u74 74),(R Z718 u74 74)⟩,Z1515,(R u63 Z2392 63),(R Z3311 u127 127)⟩,⟨⟨Z906,Z4142,Z906,Z906⟩,Z1646,Z2630,Z3615⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1111 85),(R u37 Z1959 37),Z2869⟩,⟨⟨(R Z534 u12 12),Z3979,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u121 Z1277 121),(R Z2196 u59 59),(R Z3099 u108 108)⟩,⟨⟨Z776,Z4060,Z776,Z776⟩,Z1542,(R u44 Z2436 44),Z3337⟩,⟨⟨Z943,(R Z4162 u60 60),Z943,Z943⟩,(R u101 (R u65 Z1703 65) 101),(R u100 Z2676 100),Z3663⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3898,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1168 85),Z2009,Z2911⟩,⟨⟨Z558,Z4001,Z558,Z558⟩,Z1352,(R u101 Z2313 101),Z3178⟩,⟨⟨(R u76 Z809 76),Z4084,(R u76 Z809 76),(R u76 Z809 76)⟩,(R u63 Z1563 63),(R Z2484 u108 108),Z3467⟩,⟨Z983,(R Z1787 u36 36),(R u100 Z2692 100),Z3732⟩⟩⟩,⟨⟨⟨⟨Z35,Z3789,Z35,Z35⟩,(R Z1040 u92 92),(R (R u100 Z1870 100) u108 108),Z2776⟩,⟨⟨Z359,Z3944,Z359,Z359⟩,Z1215,(R u100 Z2055 100),(R u121 Z2940 121)⟩,⟨⟨(R Z670 u69 69),Z4026,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1496,Z2370,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4128,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1609,Z2591,Z3564⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1078 21),(R u37 Z1910 37),(R u63 Z2815 63)⟩,⟨⟨(R u65 Z449 65),Z3964,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1233,(R (R u106 (R Z2167 u74 74) 106) u108 108),(R u121 Z2979 121)⟩,⟨⟨Z724,Z4045,Z724,Z724⟩,Z1519,Z2409,(R Z3315 u127 127)⟩,⟨⟨Z923,Z4146,Z923,Z923⟩,(R Z1653 u92 92),Z2644,Z3619⟩⟩,⟨⟨⟨Z141,Z3877,Z141,Z141⟩,(R u21 Z1130 21),(R u37 Z1970 37),(R Z2885 u64 64)⟩,⟨⟨(R u76 Z543 76),Z3984,(R u76 Z543 76),(R u76 Z543 76)⟩,(R Z1309 u28 28),(R Z2219 u108 108),(R (R Z3103 u92 92) u108 108)⟩,⟨⟨Z781,Z4065,Z781,Z781⟩,Z1547,(R u44 Z2448 44),Z3384⟩,⟨Z954,(R u106 (R u100 Z1749 100) 106),Z2680,Z3689⟩⟩,⟨⟨⟨Z291,Z3902,Z291,Z291⟩,Z1182,Z2025,(R u57 Z2924 57)⟩,⟨⟨(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),Z4006,(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108)⟩,(R (R Z1364 u28 28) u59 59),Z2329,(R Z3182 u64 64)⟩,⟨⟨(R u76 Z814 76),Z4088,(R u76 Z814 76),(R u76 Z814 76)⟩,(R u63 Z1572 63),(R u57 Z2490 57),Z3495⟩,⟨Z988,(R u100 Z1799 100),(R u37 (R u21 Z2710 21) 37),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3763,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1013 u28 28),Z1811,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z300,Z3909,Z300,Z300⟩,Z1193,(R u100 Z2042 100),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z619,(R Z4011 u60 60),Z619,Z619⟩,(R Z1388 u92 92),Z2345,Z3204⟩,⟨⟨(R u76 Z820 76),Z4094,(R u76 Z820 76),(R u76 Z820 76)⟩,Z1585,Z2562,Z3510⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3810,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1061 85),(R u101 Z1892 101),Z2794⟩,⟨⟨Z379,Z3951,Z379,Z379⟩,Z1220,(R u57 Z2076 57),(R u121 Z2945 121)⟩,⟨⟨Z687,(R Z4031 u60 60),Z687,Z687⟩,Z1506,Z2379,Z3304⟩,⟨⟨Z896,Z4134,Z896,Z896⟩,(R (R Z1631 u28 28) u64 64),Z2610,Z3572⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3839,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1104 85),(R u101 Z1934 101),Z2842⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3971,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R u57 Z1245 57),(R u44 Z2172 44),(R u121 Z3028 121)⟩,⟨⟨Z751,Z4051,Z751,Z751⟩,Z1532,Z2421,Z3322⟩,⟨⟨Z929,Z4152,Z929,Z929⟩,Z1659,Z2651,Z3639⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3882,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1144 21),(R u101 Z1987 101),Z2903⟩,⟨⟨(R u76 Z548 76),Z3990,(R u76 Z548 76),(R u76 Z548 76)⟩,(R (R Z1335 u74 74) u92 92),(R (R u44 (R (R (R Z2249 u12 12) u36 36) u42 42) 44) u60 60),(R u57 Z3112 57)⟩,⟨⟨Z792,Z4072,Z792,Z792⟩,Z1556,Z2469,Z3417⟩,⟨Z969,(R u106 Z1755 106),(R u100 Z2685 100),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1018,(R u100 Z1856 100),Z2764⟩,⟨⟨(R Z323 u5 5),Z3914,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1199,Z2046,(R u121 Z2933 121)⟩,⟨⟨Z645,Z4017,Z645,Z645⟩,(R Z1392 u92 92),Z2359,Z3208⟩,⟨⟨Z827,(R Z4098 u60 60),Z827,Z827⟩,(R Z1601 u127 127),Z2579,Z3517⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3821,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1066 85),(R u101 Z1898 101),Z2803⟩,⟨⟨Z403,Z3956,Z403,Z403⟩,Z1224,(R u121 (R u106 Z2100 106) 121),(R u57 Z2955 57)⟩,⟨⟨Z701,Z4036,Z701,Z701⟩,Z1512,Z2389,Z3308⟩,⟨⟨Z901,(R Z4138 u60 60),Z901,Z901⟩,Z1640,(R Z2618 u59 59),Z3578⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1108 85),(R u101 Z1940 101),(R Z2858 u127 127)⟩,⟨⟨Z530,Z3976,Z530,Z530⟩,(R u121 Z1268 121),(R u44 Z2179 44),(R u121 Z3041 121)⟩,⟨⟨Z772,Z4057,Z772,Z772⟩,Z1539,(R Z2433 u127 127),Z3328⟩,⟨⟨Z934,(R Z4157 u60 60),Z934,Z934⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2672 u36 36) u60 60),Z3649⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3886,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1159 85),(R u101 Z1997 101),Z2908⟩,⟨⟨Z555,Z3998,Z555,Z555⟩,(R Z1339 u74 74),(R u101 Z2307 101),(R u121 Z3137 121)⟩,⟨⟨Z806,(R Z4076 u60 60),Z806,Z806⟩,(R u63 Z1560 63),Z2481,Z3452⟩,⟨Z979,Z1765,(R u100 Z2689 100),Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1036 u92 92),(R u100 Z1867 100),Z2768⟩,⟨⟨Z346,Z3941,Z346,Z346⟩,Z1203,Z2051,(R u121 Z2937 121)⟩,⟨⟨(R Z666 u69 69),Z4021,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1481 85),(R u106 Z2367 106),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4125,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R Z1605 u127 127),Z2588,Z3525⟩⟩,⟨⟨⟨Z88,Z3827,Z88,Z88⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1906 37),Z2812⟩,⟨⟨(R u1 Z411 1),Z3961,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1228,(R (R u106 Z2164 106) u108 108),(R u121 Z2976 121)⟩,⟨⟨(R Z719 u74 74),Z4042,(R Z719 u74 74),(R Z719 u74 74)⟩,Z1516,(R u63 Z2394 63),(R Z3312 u127 127)⟩,⟨⟨Z920,Z4143,Z920,Z920⟩,Z1647,Z2641,Z3616⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1112 85),(R u37 Z1960 37),(R Z2880 u64 64)⟩,⟨⟨(R u76 Z539 76),Z3981,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1288,Z2211,(R Z3100 u92 92)⟩,⟨⟨Z777,Z4061,Z777,Z777⟩,Z1543,Z2437,Z3339⟩,⟨⟨Z944,Z4163,Z944,Z944⟩,(R u101 (R u65 Z1704 65) 101),Z2677,Z3665⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3899,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u85 Z1169 85),Z2011,(R u57 Z2915 57)⟩,⟨⟨Z564,Z4002,Z564,Z564⟩,Z1358,(R u101 Z2317 101),(R Z3179 u64 64)⟩,⟨⟨(R u76 Z810 76),Z4085,(R u76 Z810 76),(R u76 Z810 76)⟩,(R u63 Z1566 63),(R Z2486 u108 108),Z3488⟩,⟨Z984,(R u100 Z1796 100),(R u100 Z2693 100),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3791,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1041 u92 92),(R u37 (R Z1888 u5 5) 37),Z2777⟩,⟨⟨Z363,Z3945,Z363,Z363⟩,Z1216,(R u100 Z2056 100),(R u121 Z2941 121)⟩,⟨⟨Z671,Z4027,Z671,Z671⟩,Z1500,Z2371,(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4129,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R Z1627 u28 28),Z2592,Z3566⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3832,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1080 21),(R u37 Z1911 37),(R u63 Z2823 63)⟩,⟨⟨(R u65 Z450 65),Z3965,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1234,(R u106 (R Z2168 u74 74) 106),(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z736,Z4046,Z736,Z736⟩,Z1520,Z2412,Z3317⟩,⟨⟨Z924,Z4148,Z924,Z924⟩,(R Z1654 u92 92),Z2645,Z3620⟩⟩,⟨⟨⟨Z147,Z3878,Z147,Z147⟩,(R u21 Z1131 21),(R u37 Z1972 37),Z2887⟩,⟨⟨(R u76 Z544 76),Z3985,(R u76 Z544 76),(R u76 Z544 76)⟩,(R Z1310 u28 28),(R Z2220 u108 108),(R (R Z3104 u92 92) u108 108)⟩,⟨⟨Z785,Z4066,Z785,Z785⟩,Z1548,(R u44 Z2453 44),Z3385⟩,⟨Z956,(R u100 Z1750 100),(R u100 Z2681 100),Z3690⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3903,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1187,Z2026,(R u57 Z2925 57)⟩,⟨⟨(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),Z4007,(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108)⟩,(R (R Z1365 u28 28) u59 59),Z2332,Z3183⟩,⟨⟨(R u76 Z815 76),Z4089,(R u76 Z815 76),(R u76 Z815 76)⟩,(R u63 Z1573 63),(R u121 Z2516 121),Z3501⟩,⟨Z989,(R u100 Z1800 100),(R u37 (R u21 Z2716 21) 37),Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1014 u28 28),Z1817,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z305,Z3910,Z305,Z305⟩,Z1194,(R u100 Z2043 100),(R u121 Z2930 121)⟩,⟨⟨Z621,(R Z4012 u60 60),Z621,Z621⟩,(R Z1389 u92 92),Z2349,Z3205⟩,⟨⟨(R u76 Z821 76),Z4095,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1587,Z2563,Z3512⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3816,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1062 85),(R u101 Z1894 101),Z2795⟩,⟨⟨Z400,Z3952,Z400,Z400⟩,Z1221,(R u57 Z2083 57),Z2946⟩,⟨⟨Z688,Z4032,Z688,Z688⟩,Z1507,Z2382,Z3305⟩,⟨⟨Z897,Z4135,Z897,Z897⟩,(R (R Z1632 u28 28) u64 64),(R Z2615 u59 59),Z3574⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3840,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1105 85),(R u101 Z1936 101),Z2851⟩,⟨⟨Z512,Z3972,Z512,Z512⟩,(R u57 Z1248 57),(R u44 Z2174 44),(R u121 Z3029 121)⟩,⟨⟨Z756,Z4052,Z756,Z756⟩,Z1533,Z2426,Z3323⟩,⟨⟨Z930,Z4154,Z930,Z930⟩,(R u37 (R u1 Z1666 1) 37),Z2654,Z3641⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3883,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u21 Z1145 21),(R u101 Z1988 101),Z2905⟩,⟨⟨Z550,Z3991,Z550,Z550⟩,(R Z1336 u92 92),(R u37 Z2278 37),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z793,Z4073,Z793,Z793⟩,(R u63 Z1557 63),Z2471,Z3424⟩,⟨Z970,(R u106 Z1756 106),Z2686,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1027,(R u100 Z1860 100),Z2765⟩,⟨⟨Z333,(R Z3915 u60 60),Z333,Z333⟩,Z1200,(R u100 Z2048 100),(R u121 Z2934 121)⟩,⟨⟨Z647,Z4018,Z647,Z647⟩,Z1393,(R u106 Z2361 106),Z3209⟩,⟨⟨Z830,Z4099,Z830,Z830⟩,(R Z1602 u127 127),Z2580,Z3519⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1068 85),(R u101 Z1901 101),Z2804⟩,⟨⟨Z404,Z3957,Z404,Z404⟩,Z1225,(R u121 Z2102 121),(R u121 Z2973 121)⟩,⟨⟨Z707,Z4037,Z707,Z707⟩,Z1513,(R u63 Z2390 63),Z3309⟩,⟨⟨Z903,Z4139,Z903,Z903⟩,Z1641,(R Z2619 u59 59),Z3579⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1109 85),(R u101 Z1941 101),Z2859⟩,⟨⟨Z531,Z3977,Z531,Z531⟩,(R u121 Z1271 121),Z2181,Z3083⟩,⟨⟨Z773,Z4058,Z773,Z773⟩,Z1540,(R Z2434 u127 127),Z3331⟩,⟨⟨Z936,Z4158,Z936,Z936⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2673 u36 36) u60 60),Z3651⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3896,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1166 85),(R u101 Z1998 101),Z2909⟩,⟨⟨Z556,Z3999,Z556,Z556⟩,(R (R Z1340 u74 74) u92 92),(R u101 Z2310 101),(R u121 Z3138 121)⟩,⟨⟨Z807,Z4077,Z807,Z807⟩,Z1561,(R Z2482 u108 108),Z3460⟩,⟨Z980,Z1782,(R u100 Z2690 100),Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3786,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1037 u92 92),(R (R u100 Z1868 100) u108 108),Z2770⟩,⟨⟨(R Z349 u69 69),Z3942,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1206,Z2052,(R u121 Z2938 121)⟩,⟨⟨(R Z668 u69 69),Z4024,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u85 Z1487 85),(R u106 Z2368 106),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4126,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1606,Z2589,Z3545⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3828,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1076,(R u37 Z1907 37),Z2813⟩,⟨⟨(R u65 Z443 65),Z3962,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1230,(R (R u106 (R Z2165 u74 74) 106) u108 108),(R u121 Z2977 121)⟩,⟨⟨(R Z720 u74 74),Z4043,(R Z720 u74 74),(R Z720 u74 74)⟩,Z1517,(R u63 Z2399 63),(R Z3313 u127 127)⟩,⟨⟨Z921,Z4144,Z921,Z921⟩,Z1648,Z2642,Z3617⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1128,(R u37 Z1961 37),(R Z2881 u64 64)⟩,⟨⟨(R u76 Z541 76),Z3982,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1293,(R Z2217 u108 108),(R (R Z3101 u92 92) u108 108)⟩,⟨⟨Z779,(R Z4062 u60 60),Z779,Z779⟩,Z1544,Z2439,Z3341⟩,⟨⟨Z945,(R Z4165 u60 60),Z945,Z945⟩,Z1712,Z2678,Z3668⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3900,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u85 Z1170 85),Z2019,(R u57 Z2918 57)⟩,⟨⟨(R u76 Z596 76),Z4003,(R u76 Z596 76),(R u76 Z596 76)⟩,(R Z1362 u28 28),(R u101 Z2320 101),(R Z3180 u64 64)⟩,⟨⟨Z811,Z4086,Z811,Z811⟩,(R u63 Z1569 63),(R Z2487 u108 108),Z3489⟩,⟨Z985,(R u100 Z1797 100),Z2695,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3792,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1044 21),(R u101 Z1889 101),Z2790⟩,⟨⟨Z366,Z3946,Z366,Z366⟩,Z1217,Z2057,(R u121 Z2942 121)⟩,⟨⟨Z677,Z4028,Z677,Z677⟩,Z1501,(R u106 Z2372 106),Z3301⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4130 u60 60),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R (R Z1628 u28 28) u64 64),Z2593,Z3568⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3833,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1083 21),(R u37 Z1913 37),(R u63 Z2824 63)⟩,⟨⟨(R Z455 u74 74),Z3966,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1235,(R (R u106 (R Z2169 u74 74) 106) u108 108),(R u121 Z2981 121)⟩,⟨⟨Z747,(R Z4047 u60 60),Z747,Z747⟩,Z1527,Z2413,Z3318⟩,⟨⟨Z925,Z4149,Z925,Z925⟩,(R Z1655 u92 92),Z2646,Z3632⟩⟩,⟨⟨⟨Z153,Z3879,Z153,Z153⟩,(R u21 Z1133 21),(R u37 Z1974 37),Z2896⟩,⟨⟨(R u76 Z545 76),Z3986,(R u76 Z545 76),(R u76 Z545 76)⟩,(R Z1311 u28 28),(R Z2221 u108 108),Z3105⟩,⟨⟨Z786,Z4069,Z786,Z786⟩,Z1550,(R Z2459 u64 64),Z3388⟩,⟨Z957,(R u106 (R u100 Z1752 100) 106),Z2682,Z3716⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3904,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1188,Z2031,(R u57 Z2926 57)⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z4008,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,(R (R Z1366 u28 28) u59 59),Z2339,(R Z3184 u64 64)⟩,⟨⟨(R u76 Z816 76),Z4090,(R u76 Z816 76),(R u76 Z816 76)⟩,Z1580,Z2537,Z3505⟩,⟨Z990,(R u100 Z1801 100),(R u37 (R u21 Z2719 21) 37),Z3759⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
