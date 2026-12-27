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
private def s2690459 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 57349) (lf 57349)) (lf 127005338427527) (lf 581699) (lf 9076843046387410583718)) (node (node (lf 86321394720901) (lf 3252619) (lf 86321394720901) (lf 86321394720901)) (lf 7449468967) (lf 7315628109) (lf 7449927727)) (node (node (lf 1310870) (lf 123155906297886) (lf 1310870) (lf 1310870)) (lf 11363716799950764670996) (lf 134155184259268) (lf 8389566517)) (node (node (lf 106113677910161) (lf 125356540198966) (lf 106113677910161) (lf 106113677910161)) (lf 139101174472877) (lf 6376054863) (lf 3252619))) (node (node (node (lf 1409359877) (lf 3277139) (lf 1409359877) (lf 1409359877)) (lf 97318121824393) (lf 125907840311429) (lf 128108608659625)) (node (node (lf 113811198828687) (lf 3359103) (lf 113811198828687) (lf 113811198828687)) (lf 62125695688745) (lf 7449862223) (lf 13577312605488510992432)) (node (node (lf 981871590655615122) (lf 1597475) (lf 981871590655615122) (lf 981871590655615122)) (lf 135802505322647) (lf 1108003719927611542) (lf 1007707)) (node (node (lf 417827) (lf 14362001475) (lf 417827) (lf 417827)) (lf 4362592303) (lf 6510338081) (lf 3227927))) (node (node (node (lf 4764803079) (lf 3408225) (lf 4764803079) (lf 4764803079)) (lf 1925293) (lf 127008023044231) (lf 1925347)) (node (node (lf 14161240211) (lf 117657408552976) (lf 14161240211) (lf 14161240211)) (lf 132503030849705) (lf 12396644407632502292496) (lf 9445818463007429755056)) (node (node (lf 990895282853224588) (lf 16912449571) (lf 990895282853224588) (lf 990895282853224588)) (lf 12550824091) (lf 1810525) (lf 139105067180221)) (node (node (lf 88255274414894044026257412) (lf 125358687682646) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 105015642808479) (lf 15504023779) (lf 3522857))) (node (node (node (lf 22541129293831) (lf 3178861) (lf 22541129293831) (lf 22541129293831)) (lf 12685025453) (lf 12175328519692063703106) (lf 139104396091597)) (node (node (lf 12282224791) (lf 117658213859356) (lf 12282224791) (lf 12282224791)) (lf 3691421747) (lf 1728595) (lf 2056439)) (node (node (lf 35736342749213) (lf 105565196386356) (lf 35736342749213) (lf 35736342749213)) (lf 68723570810925) (lf 123709890863261) (lf 210014909087838)) (node (node (lf 30239321546759) (lf 138553766936676) (lf 30239321546759) (lf 30239321546759)) (lf 106115691421857) (lf 9003074085041039229092) (lf 3359031)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342661) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486285992611741450374) (lf 1630403) (lf 62129454243941)) (node (node (lf 918820095555379332) (lf 3449251) (lf 918820095555379332) (lf 918820095555379332)) (lf 11879702695) (lf 14832738501) (lf 132507191861423)) (node (node (lf 1269787) (lf 15771877406) (lf 1269787) (lf 1269787)) (lf 134153036538034) (lf 6376054807) (lf 16980549813)) (node (node (lf 12953329821) (lf 131953610063926) (lf 12953329821) (lf 12953329821)) (lf 139100905971869) (lf 123710025195735) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3473751) (lf 2483200005) (lf 2483200005)) (lf 128104447385737) (lf 56630151012359) (lf 16175145189)) (node (node (lf 927837191354310790) (lf 3506559) (lf 927837191354310790) (lf 927837191354310790)) (lf 26941055115281) (lf 14027448463) (lf 132507192107217)) (node (node (lf 1286173) (lf 14362632278) (lf 1286173) (lf 1286173)) (lf 1107989974220161174) (lf 6376104027) (lf 16980598971)) (node (node (lf 1466531) (lf 15301640259) (lf 1466531) (lf 1466531)) (lf 4228341791) (lf 123710025212065) (lf 3490079))) (node (node (node (lf 9597689991) (lf 3514795) (lf 9597689991) (lf 9597689991)) (lf 1532067) (lf 13356277897) (lf 62129722662989)) (node (node (lf 1243008891726479364) (lf 15771762704) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 106114751766697) (lf 132506252353743) (lf 1007715)) (node (node (lf 86441664369572614550765582) (lf 105564391079976) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 35738222026781) (lf 68725987057693) (lf 139104664527037)) (node (node (lf 125906229469349) (lf 131955757547606) (lf 125906229469349) (lf 125906229469349)) (lf 864796144030826654) (lf 59930430971941) (lf 3260715))) (node (node (node (lf 1122439) (lf 3244399) (lf 1122439) (lf 1122439)) (lf 15906218149) (lf 1925325) (lf 139104127590573)) (node (node (lf 14429905047) (lf 15771861020) (lf 14429905047) (lf 14429905047)) (lf 3691405331) (lf 12470404365078690807826) (lf 2056419)) (node (node (lf 53330676293663) (lf 123157382692916) (lf 53330676293663) (lf 53330676293663)) (lf 95509714830349899919622172) (lf 16980353181) (lf 1720442135247568958)) (node (node (lf 56628540137479) (lf 138553901154406) (lf 56628540137479) (lf 56628540137479)) (lf 106115557105825) (lf 9003074085041038983332) (lf 3506487)))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 1597573) (lf 1597573)) (lf 57727112241189) (lf 1459208065340948484) (lf 62129454243881)) (node (node (lf 17043571204103) (lf 3187075) (lf 17043571204103) (lf 17043571204103)) (lf 11745419407) (lf 15906480269) (lf 1076488969238724782)) (node (node (lf 10404369013426366930962) (lf 11275624488) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1499191) (lf 12617996332616565440534) (lf 16577781975)) (node (node (lf 12953329809) (lf 117660629778496) (lf 12953329809) (lf 12953329809)) (lf 9298023808194401632412) (lf 123710025097375) (lf 3514795))) (node (node (node (lf 11074084997) (lf 3227993) (lf 11074084997) (lf 11074084997)) (lf 1044928033423917192) (lf 15503843527) (lf 1080992019110461608)) (node (node (lf 7674638256168252850316) (lf 9663963152) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416572945) (lf 16040845519) (lf 141303419347153)) (node (node (lf 51129505521685) (lf 15302156388) (lf 51129505521685) (lf 51129505521685)) (lf 4228358203) (lf 14967087323) (lf 68727329366109)) (node (node (lf 55528357437477) (lf 1925187) (lf 55528357437477) (lf 55528357437477)) (lf 4228243487) (lf 1153045214564942032) (lf 3309861))) (node (node (node (lf 10134610055) (lf 3424613) (lf 10134610055) (lf 10134610055)) (lf 3288703013) (lf 15637979273) (lf 68726792429645)) (node (node (lf 30238650327047) (lf 10469269532) (lf 30238650327047) (lf 30238650327047)) (lf 106114751733905) (lf 14027432081) (lf 811059)) (node (node (lf 122606218043535) (lf 123156577386536) (lf 122606218043535) (lf 122606218043535)) (lf 68723570860061) (lf 139103322218715) (lf 9445872513900345131196)) (node (node (lf 125906229436549) (lf 15033262176) (lf 125906229436549) (lf 125906229436549)) (lf 35738221944865) (lf 107598382910851810972958756) (lf 3457327))) (node (node (node (lf 11342520453) (lf 3408241) (lf 11342520453) (lf 11342520453)) (lf 8707709976289488437388) (lf 1794243) (lf 9298226494919463764140)) (node (node (lf 100615985488007) (lf 10940039198) (lf 100615985488007) (lf 100615985488007)) (lf 12550856883) (lf 14698602707) (lf 1859763)) (node (node (lf 53330676293649) (lf 15772057652) (lf 53330676293649) (lf 53330676293649)) (lf 139101174472891) (lf 6510338139) (lf 141303419248833)) (node (node (lf 100617059377319) (lf 16913358972) (lf 100617059377319) (lf 100617059377319)) (lf 869299194305052832) (lf 13208364209916567371846) (lf 3277117)))) (node (node (node (node (lf 1335443) (lf 3293515) (lf 1335443) (lf 1335443)) (lf 10920940892388331913224) (lf 1876165) (lf 7047258153)) (node (node (lf 113809185431687) (lf 3416479) (lf 113809185431687) (lf 113809185431687)) (lf 8781505959783715618958) (lf 6376005711) (lf 62129856913489)) (node (node (lf 120407060603027) (lf 12215148598) (lf 120407060603027) (lf 120407060603027)) (lf 1396146124410372118) (lf 135804653068439) (lf 2056315)) (node (node (lf 8265006124671624773776) (lf 12885778496) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 4362592315) (lf 1004422578034032798) (lf 3522833))) (node (node (node (lf 13221798021) (lf 3277149) (lf 13221798021) (lf 13221798021)) (lf 10994736881380318609442) (lf 15503777927) (lf 876643)) (node (node (lf 5570207763) (lf 100065222246416) (lf 5570207763) (lf 5570207763)) (lf 91882494582086001678942224) (lf 1712209) (lf 9445818464107210014896)) (node (node (lf 121508719763613) (lf 1335403) (lf 121508719763613) (lf 121508719763613)) (lf 12819341499) (lf 14967070875) (lf 14020088513050675216444)) (node (node (lf 55528894341157) (lf 16107724912) (lf 55528894341157) (lf 55528894341157)) (lf 106115691372719) (lf 1153045214430625952) (lf 3375401))) (node (node (node (lf 13355901063) (lf 3424615) (lf 13355901063) (lf 13355901063)) (lf 7315234853) (lf 127556637982856) (lf 110016824868412175078228012)) (node (node (lf 10671546515) (lf 100066027552796) (lf 10671546515) (lf 10671546515)) (lf 8855301943827497320616) (lf 15101206673) (lf 2056437)) (node (node (lf 8191210140627843104910) (lf 15771959336) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35738221912093) (lf 15101305037) (lf 9445872510601273245884)) (node (node (lf 8412526040113556504708) (lf 126459138850916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 11806208975238779502624) (lf 130307766132933) (lf 3391797))) (node (node (node (lf 1187977) (lf 3539313) (lf 1187977) (lf 1187977)) (lf 3288719375) (lf 6241787981) (lf 62129856897071)) (node (node (lf 7896026205551422750854) (lf 105563719991326) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11363464594523139899412) (lf 134155184259268) (lf 1024117)) (node (node (lf 123705863954589) (lf 12214362166) (lf 123705863954589) (lf 123705863954589)) (lf 106115557138605) (lf 6510338079) (lf 141303352131776)) (node (lf 127005875314855) (lf 1153027620231053472) (lf 128108608413863) (lf 3440961))))) (node (node (node (node (node (lf 286725) (lf 3227973) (lf 286725) (lf 286725)) (lf 127005875298439) (lf 680003) (lf 9076870068535266164902)) (node (node (lf 112710479126669) (lf 3375481) (lf 112710479126669) (lf 112710479126669)) (lf 4228243471) (lf 14027432133) (lf 110620845065368920025317422)) (node (node (lf 1228936) (lf 125354929586206) (lf 1228936) (lf 1228936)) (lf 103915996995749) (lf 16376365252) (lf 7852564533)) (node (node (lf 123705863954577) (lf 126456051843126) (lf 123705863954577) (lf 123705863954577)) (lf 139101174472861) (lf 6376054815) (lf 3260675))) (node (node (node (lf 2483101701) (lf 3359063) (lf 2483101701) (lf 2483101701)) (lf 128104984289447) (lf 15369543813) (lf 16175145191)) (node (node (lf 783713206245908614) (lf 3383707) (lf 783713206245908614) (lf 783713206245908614)) (lf 35737416622097) (lf 14027448519) (lf 13577312605488242360368)) (node (node (lf 981886983952629915) (lf 1335363) (lf 981886983952629915) (lf 981886983952629915)) (lf 135801968320663) (lf 1108007568553853078) (lf 1007675)) (node (node (lf 811043) (lf 14362894422) (lf 811043) (lf 811043)) (lf 4362592287) (lf 6510321697) (lf 3277079))) (node (node (node (lf 2617434119) (lf 3440993) (lf 2617434119) (lf 2617434119)) (lf 1433763) (lf 8486466157489704943750) (lf 2056427)) (node (node (lf 945853788618670227) (lf 123154966773776) (lf 945853788618670227) (lf 945853788618670227)) (lf 106114751783057) (lf 15101206735) (lf 1007733)) (node (node (lf 1302559) (lf 16912769148) (lf 1302559) (lf 1302559)) (lf 9224227824150620029082) (lf 68725987057755) (lf 141304224653533)) (node (node (lf 99517413531813) (lf 126458199326806) (lf 99517413531813) (lf 99517413531813)) (lf 864796144299327662) (lf 8634112179769926238370) (lf 3162411))) (node (node (node (lf 9731907719) (lf 3309933) (lf 9731907719) (lf 9731907719)) (lf 15906250925) (lf 1695949) (lf 139104396091565)) (node (node (lf 14429708439) (lf 123155772080156) (lf 14429708439) (lf 14429708439)) (lf 3959857203) (lf 6107619411) (lf 2023651)) (node (node (lf 53328528793629) (lf 12080144436) (lf 53328528793629) (lf 53328528793629)) (lf 68723570810909) (lf 139103322218653) (lf 210014909087806)) (node (node (lf 56628540153895) (lf 15435915366) (lf 56628540153895) (lf 56628540153895)) (lf 106115691323553) (lf 8707908163813707907236) (lf 3408183)))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 1106053) (lf 1106053)) (lf 8486322024707295297670) (lf 1728707) (lf 7047274597)) (node (node (lf 918828891648401540) (lf 3473785) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819243183) (lf 15906480325) (lf 131407143362735)) (node (node (lf 17044376608787) (lf 131951999451166) (lf 17044376608787) (lf 17044376608787)) (lf 134152566751396) (lf 52232641470535) (lf 2007269)) (node (node (lf 15100813469) (lf 138550679928886) (lf 15100813469) (lf 15100813469)) (lf 139100905906333) (lf 123710025195679) (lf 3416479))) (node (node (node (lf 4630683653) (lf 3490135) (lf 4630683653) (lf 4630683653)) (lf 128104984289417) (lf 56630687883271) (lf 132506789388457)) (node (node (lf 82208726765350394861289480) (lf 3539327) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 62125695672361) (lf 14966972615) (lf 141303419363537)) (node (node (lf 33537051025429) (lf 15033172003) (lf 33537051025429) (lf 33537051025429)) (lf 1107986125593821334) (lf 6241869907) (lf 2072701)) (node (node (lf 1859747) (lf 15302418532) (lf 1859747) (lf 1859747)) (lf 34638307647519) (lf 141302345474257) (lf 3522847))) (node (node (node (lf 10134560903) (lf 3309923) (lf 10134560903) (lf 10134560903)) (lf 1925307) (lf 15637995657) (lf 62129722662957)) (node (node (lf 1237015) (lf 131951059927056) (lf 1237015) (lf 1237015)) (lf 132503030833321) (lf 123709085573265) (lf 1007699)) (node (node (lf 105014166282395) (lf 11274838056) (lf 105014166282395) (lf 105014166282395)) (lf 68723839311931) (lf 68725718491165) (lf 139104664395965)) (node (node (lf 125905424130181) (lf 138552827412566) (lf 125905424130181) (lf 125905424130181)) (lf 860289795624386718) (lf 59930162274341) (lf 3309867))) (node (node (node (lf 11342520455) (lf 3285391) (lf 11342520455) (lf 11342520455)) (lf 12684992653) (lf 1695939) (lf 130307497500845)) (node (node (lf 100615985488019) (lf 131951865233436) (lf 100615985488019) (lf 100615985488019)) (lf 12282405043) (lf 1761491) (lf 2056403)) (node (node (lf 35736342732817) (lf 125356405981236) (lf 35736342732817) (lf 35736342732817)) (lf 95509714816837451367415836) (lf 139103053652125) (lf 141304224686305)) (node (node (lf 88858040197222780681601030) (lf 16107044971) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 141300197728433) (lf 1892455) (lf 3522871)))) (node (node (node (node (lf 1204359) (lf 3195211) (lf 1204359) (lf 1204359)) (lf 10920940892388331929636) (lf 1679557) (lf 7047274537)) (node (node (lf 25840603766799) (lf 3219847) (lf 25840603766799) (lf 25840603766799)) (lf 16040452263) (lf 8707854109071898083468) (lf 1974385)) (node (node (lf 87421711769747) (lf 12080021539) (lf 87421711769747) (lf 87421711769747)) (lf 11437260579116744491030) (lf 122609976631447) (lf 16577781943)) (node (node (lf 15100813457) (lf 123158187999296) (lf 15100813457) (lf 15100813457)) (lf 9298010295745849426076) (lf 122610245099679) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3391835) (lf 13221568645) (lf 13221568645)) (lf 1044931881915957384) (lf 13893165191) (lf 1925227)) (node (node (lf 7674638256168252850312) (lf 10939924496) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446953) (lf 14966972559) (lf 141303419314353)) (node (node (lf 51131384602653) (lf 15435874339) (lf 51131384602653) (lf 51131384602653)) (lf 4094124083) (lf 14832853203) (lf 68726792364093)) (node (node (lf 29139809902597) (lf 1597547) (lf 29139809902597) (lf 29139809902597)) (lf 96111964126363120197550110) (lf 1013431976714698912) (lf 3211559))) (node (node (node (lf 11208351879) (lf 3457381) (lf 11208351879) (lf 11208351879)) (lf 4094042157) (lf 127557309087940) (lf 68726792429613)) (node (node (lf 47832447049751) (lf 10940022812) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607913) (lf 132506252353741) (lf 679987)) (node (node (lf 7010483411371519295630) (lf 125355600674856) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 35738221977645) (lf 123709890977949) (lf 9445872513900345000124)) (node (node (lf 6641602578041397330052) (lf 15772418144) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11806208975238779502624) (lf 107598678058756990325784612) (lf 3178801))) (node (node (node (lf 1122437) (lf 3441009) (lf 1122437) (lf 1122437)) (lf 1433647) (lf 1925339) (lf 1957999)) (node (node (lf 118208171532423) (lf 92369580261406) (lf 118208171532423) (lf 118208171532423)) (lf 12282388627) (lf 14430134419) (lf 1728691)) (node (node (lf 10805829789) (lf 131953475846196) (lf 10805829789) (lf 10805829789)) (lf 103916399665309) (lf 53332690034719) (lf 141304157569248)) (node (node (lf 96218610196615) (lf 138554572243056) (lf 96218610196615) (lf 96218610196615)) (lf 1153027620231151792) (lf 13208364209916567371814) (lf 3211583)))) (node (node (node (node (lf 1597587) (lf 3342667) (lf 1597587) (lf 1597587)) (lf 97318121824421) (lf 1613957) (lf 7584161833)) (node (node (lf 113810124972175) (lf 3441021) (lf 113810124972175) (lf 113810124972175)) (lf 1450033) (lf 7449747535) (lf 62129856913457)) (node (node (lf 102815008776339) (lf 12885426211) (lf 102815008776339) (lf 102815008776339)) (lf 1396149973036613654) (lf 1108007568553951430) (lf 1024123)) (node (node (lf 1335331) (lf 15772155968) (lf 1335331) (lf 1335331)) (lf 35738356211759) (lf 1843297) (lf 3178773))) (node (node (node (lf 882795696314450053) (lf 3211615) (lf 882795696314450053) (lf 882795696314450053)) (lf 1433773) (lf 127008023109831) (lf 1007723)) (node (node (lf 10403111059) (lf 105562780467216) (lf 10403111059) (lf 10403111059)) (lf 91882494649641645491191824) (lf 62128917192781) (lf 8892402629997261095088)) (node (node (lf 990879889489084556) (lf 1925283) (lf 990879889489084556) (lf 990879889489084556)) (lf 12685107379) (lf 14698569883) (lf 14020088513050138345532)) (node (node (lf 55528894275589) (lf 16912449603) (lf 55528894275589) (lf 55528894275589)) (lf 106115691372703) (lf 1859683) (lf 3408169))) (node (node (node (lf 13356032135) (lf 3457383) (lf 13356032135) (lf 13356032135)) (lf 7315365933) (lf 127557309087880) (lf 139104396091621)) (node (node (lf 12282159251) (lf 105563585773596) (lf 12282159251) (lf 12282159251)) (lf 8855234388183685070992) (lf 16174948497) (lf 2007267)) (node (node (lf 8191210140627843072142) (lf 131952670539816) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 68723839311917) (lf 16980386013) (lf 8255299679)) (node (node (lf 1368103) (lf 15301697636) (lf 1368103) (lf 1368103)) (lf 1441187619047604256) (lf 128108474179749) (lf 3424565))) (node (node (node (lf 11342585993) (lf 3359091) (lf 11342585993) (lf 11342585993)) (lf 7449485359) (lf 7315529805) (lf 7584211023)) (node (node (lf 10805764233) (lf 10603749406) (lf 10805764233) (lf 10805764233)) (lf 11363716799950764785700) (lf 14765670596) (lf 958565)) (node (node (lf 10805829777) (lf 13087719478) (lf 10805829777) (lf 10805829777)) (lf 106115557138589) (lf 6376087639) (lf 3162371)) (node (lf 127004935774343) (lf 1153027620096835744) (lf 9076870068535266394310) (lf 3473729))))) (node (node (node (node (node (lf 286727) (lf 3260741) (lf 286727) (lf 286727)) (lf 6715398561535624495238) (lf 811075) (lf 9076870067985174806694)) (node (node (lf 112710479093893) (lf 3408249) (lf 112710479093893) (lf 112710479093893)) (lf 7449600047) (lf 14832771277) (lf 132507192058063)) (node (node (lf 10738647176) (lf 126454441230366) (lf 10738647176) (lf 10738647176)) (lf 103366241173668) (lf 1761367) (lf 16980549861)) (node (node (lf 123708011454623) (lf 12214689846) (lf 123708011454623) (lf 123708011454623)) (lf 103915996946589) (lf 6375989279) (lf 3293443))) (node (node (node (lf 4630585349) (lf 3408215) (lf 4630585349) (lf 4630585349)) (lf 97318121808009) (lf 1630279) (lf 132506789404841)) (node (node (lf 927828394321764486) (lf 3408255) (lf 927828394321764486) (lf 927828394321764486)) (lf 62126769446959) (lf 14966989007) (lf 13577312604388730732592)) (node (node (lf 981886983818403986) (lf 1597603) (lf 981886983818403986) (lf 981886983818403986)) (lf 855784546461073558) (lf 794711) (lf 8255135803)) (node (node (lf 1351843) (lf 15033172035) (lf 1351843) (lf 1351843)) (lf 34638576148511) (lf 12986944728738600452128) (lf 3326231))) (node (node (node (lf 4764917767) (lf 3473761) (lf 4764917767) (lf 4764917767)) (lf 1532079) (lf 14027382981) (lf 1941613)) (node (node (lf 29139004465171) (lf 125353990062096) (lf 29139004465171) (lf 29139004465171)) (lf 132504104607919) (lf 16174948559) (lf 958563)) (node (node (lf 86441664369572614550798358) (lf 98967321215016) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1548349) (lf 53332555816989) (lf 141304224653501)) (node (node (lf 95119098552453) (lf 14362173526) (lf 95119098552453) (lf 95119098552453)) (lf 864796144299327646) (lf 1876069) (lf 3195179))) (node (node (node (lf 9731907719) (lf 3342701) (lf 9731907719) (lf 9731907719)) (lf 12684992677) (lf 1679555) (lf 132507057627309)) (node (node (lf 12282159239) (lf 125354795368476) (lf 12282159239) (lf 12282159239)) (lf 3557187603) (lf 5839151123) (lf 2023635)) (node (node (lf 35736342749201) (lf 13087703092) (lf 35736342749201) (lf 35736342749201)) (lf 68723570745373) (lf 16980353229) (lf 210014908956734)) (node (node (lf 56627600613383) (lf 15772467302) (lf 56627600613383) (lf 56627600613383)) (lf 141300197744817) (lf 9003056068993060733092) (lf 3424567)))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 1859779) (lf 57731273498665)) (node (node (lf 918828892453732493) (lf 3506553) (lf 918828892453732493) (lf 918828892453732493)) (lf 16040468655) (lf 13758931085) (lf 1080995317913796814)) (node (node (lf 32437673631771) (lf 138549069316126) (lf 32437673631771) (lf 32437673631771)) (lf 1098981675319574692) (lf 52232641470487) (lf 16443547829)) (node (node (lf 123705863938193) (lf 12885450816) (lf 123705863938193) (lf 123705863938193)) (lf 7084401006900703232156) (lf 123710025162959) (lf 3449251))) (node (node (node (lf 4630814725) (lf 3539287) (lf 4630814725) (lf 4630814725)) (lf 792726454291169416) (lf 12027664488512300269574) (lf 15638241449)) (node (node (lf 7674566190327676371080) (lf 85771570872336) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416605713) (lf 16040714439) (lf 141303419347177)) (node (node (lf 51131384569883) (lf 15033720928) (lf 51131384569883) (lf 51131384569883)) (lf 1107989974220062870) (lf 6376087635) (lf 68727732019293)) (node (node (lf 1351717) (lf 15435874371) (lf 1351717) (lf 1351717)) (lf 4228309039) (lf 123709890896033) (lf 3178789))) (node (node (node (lf 11208302727) (lf 3375461) (lf 11208302727) (lf 11208302727)) (lf 1053944579064430754) (lf 15638077637) (lf 68727060930637)) (node (node (lf 30238650327059) (lf 138548129792016) (lf 30238650327059) (lf 30238650327059)) (lf 132504104607917) (lf 15101206733) (lf 1007667)) (node (node (lf 88521357582479) (lf 13087604776) (lf 88521357582479) (lf 88521357582479)) (lf 33539064504349) (lf 12839366271999406604316) (lf 139104127525053)) (node (node (lf 125906229502117) (lf 125359358771296) (lf 125906229502117) (lf 125906229502117)) (lf 1581121) (lf 107598678076773038304280644) (lf 3326251))) (node (node (node (lf 9731907717) (lf 3342703) (lf 9731907717) (lf 9731907717)) (lf 15906349229) (lf 1794255) (lf 8855504637150434525356)) (node (node (lf 118208171532435) (lf 138548935098396) (lf 118208171532435) (lf 118208171532435)) (lf 12550840499) (lf 1794259) (lf 2056371)) (node (node (lf 53328528777233) (lf 126455917625396) (lf 53328528777233) (lf 53328528777233)) (lf 106115557187765) (lf 9298167940976811278492) (lf 141304224686273)) (node (node (lf 88859811084653856798556166) (lf 16108052592) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 141300197728417) (lf 61029942616103) (lf 3391803)))) (node (node (node (node (lf 1335431) (lf 3244363) (lf 1335431) (lf 1335431)) (lf 10920940888539839889416) (lf 15369609413) (lf 7584161893)) (node (node (lf 9961593105864873598982) (lf 3375485) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12819226767) (lf 1695823) (lf 62129856946257)) (node (node (lf 102815008792731) (lf 12080930868) (lf 102815008792731) (lf 102815008792731)) (lf 1396149973036711974) (lf 135804653068487) (lf 16577650871)) (node (node (lf 15101075617) (lf 125357211287616) (lf 15101075617) (lf 15101075617)) (lf 1564735) (lf 122609976598687) (lf 3383707))) (node (node (node (lf 11074117765) (lf 3440987) (lf 11074117765) (lf 11074117765)) (lf 1044931881915941000) (lf 15503909063) (lf 893035)) (node (node (lf 1204243) (lf 92368640737296) (lf 1204243) (lf 1204243)) (lf 62125695639569) (lf 16040714383) (lf 132506789224625)) (node (node (lf 51131384569877) (lf 15436374118) (lf 51131384569877) (lf 51131384569877)) (lf 4228341811) (lf 14832853147) (lf 14020088513050675347548)) (node (node (lf 55528894308389) (lf 1925315) (lf 55528894308389) (lf 55528894308389)) (lf 106115691405495) (lf 1153045214564941984) (lf 3227943))) (node (node (node (lf 13355835527) (lf 3539301) (lf 13355835527) (lf 13355835527)) (lf 7315267629) (lf 114362498449544) (lf 110016382146554406048989228)) (node (node (lf 47832446984199) (lf 92369446043676) (lf 47832446984199) (lf 47832446984199)) (lf 132503030800529) (lf 123709085556881) (lf 13651140117477859147826)) (node (node (lf 8191075032088930599054) (lf 126455112319016) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 35738221977629) (lf 16980353243) (lf 9445872513899808129212)) (node (node (lf 8412490009117514285188) (lf 131956428636256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1441187619047702576) (lf 107598678076771388835266596) (lf 3211569))) (node (node (node (lf 11342520453) (lf 3457393) (lf 11342520453) (lf 11342520453)) (lf 3288719399) (lf 1053962173398220994) (lf 7584211047)) (node (node (lf 118209782210711) (lf 98966650126366) (lf 118209782210711) (lf 118209782210711)) (lf 6863008549520194945170) (lf 14698569875) (lf 9224480056518695862450)) (node (node (lf 88521357631633) (lf 138550545711156) (lf 88521357631633) (lf 88521357631633)) (lf 139100906021045) (lf 6510338135) (lf 141304157569216)) (node (lf 127005338443943) (lf 1153027620231151776) (lf 13208337187768711561254) (lf 3375425)))) (node (node (node (node (lf 873787397950718084) (lf 3211601) (lf 873787397950718084) (lf 873787397950718084)) (lf 92919941079177) (lf 15369543813) (lf 132506789404901)) (node (node (lf 113811198713999) (lf 3506557) (lf 113811198713999) (lf 113811198713999)) (lf 35737416622121) (lf 6375989319) (lf 62129722499121)) (node (node (lf 120407194820755) (lf 12886237248) (lf 120407194820755) (lf 120407194820755)) (lf 105015642841239) (lf 999917328870719638) (lf 8389615707)) (node (node (lf 303139) (lf 131954281152576) (lf 303139) (lf 303139)) (lf 35738356211743) (lf 53332690051153) (lf 3195157))) (node (node (node (lf 1543577607) (lf 3318163) (lf 1543577607) (lf 1543577607)) (lf 1417379) (lf 118211393151111) (lf 1941739)) (node (node (lf 12013723795) (lf 9664225296) (lf 12013723795) (lf 12013723795)) (lf 106114751783081) (lf 53331750395921) (lf 9445818464107209818288)) (node (node (lf 990895282853224602) (lf 16107044899) (lf 990895282853224602) (lf 990895282853224602)) (lf 12685107355) (lf 16846119067) (lf 114852565098911132447113276)) (node (node (lf 88253503491431971867082756) (lf 16913031292) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115691307167) (lf 6913040483) (lf 3424553))) (node (node (node (lf 7305658333200028598407) (lf 3506535) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 90673421238059478307602444) (lf 127557309071496) (lf 132507057823949)) (node (node (lf 14429642899) (lf 10469531676) (lf 14429642899) (lf 14429642899)) (lf 8855301943827497320592) (lf 132506252353681) (lf 2007251)) (node (node (lf 1318945) (lf 138549740404776) (lf 1318945) (lf 1318945)) (lf 68723839311901) (lf 15101304989) (lf 8255299647)) (node (node (lf 30239724216359) (lf 15772450916) (lf 30239724216359) (lf 30239724216359)) (lf 1441187618913386528) (lf 130307497435301) (lf 3473717))) (node (node (node (lf 1384585) (lf 3391859) (lf 1384585) (lf 1384585)) (lf 4228243495) (lf 6241755205) (lf 7584210991)) (node (node (lf 10738647176) (lf 13087522846) (lf 10738647176) (lf 10738647176)) (lf 11363716799950764785684) (lf 16376365266) (lf 958517)) (node (node (lf 12953329823) (lf 117659958689846) (lf 12953329823) (lf 12953329823)) (lf 139101174472885) (lf 52232909938719) (lf 3187075)) (node (lf 100617059360903) (lf 1597507) (lf 9076870068535266394278) (lf 3506497))))) (node (node (node (node (node (lf 286739) (lf 3293509) (lf 286739) (lf 286739)) (lf 8486322024707362447522) (lf 1614019) (lf 1908841)) (node (node (lf 112711552966797) (lf 3424633) (lf 112711552966797) (lf 112711552966797)) (lf 91277957943850287122137102) (lf 15906513101) (lf 132507192058031)) (node (node (lf 1310856) (lf 10604077086) (lf 1310856) (lf 1310856)) (lf 1098981675319574692) (lf 6376054855) (lf 2072821)) (node (node (lf 10805813393) (lf 15772074038) (lf 10805813393) (lf 10805813393)) (lf 139100905971885) (lf 105784551419033653416149022) (lf 3326211))) (node (node (node (lf 4630618117) (lf 3424599) (lf 4630618117) (lf 4630618117)) (lf 128104984289445) (lf 56630687948871) (lf 15638257833)) (node (node (lf 927837190414786694) (lf 3441023) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416605737) (lf 16040730831) (lf 132507192107241)) (node (node (lf 981886983952621714) (lf 14362001443) (lf 981886983952621714) (lf 981886983952621714)) (lf 1107989974220161190) (lf 23086235734) (lf 16980599003)) (node (node (lf 1368227) (lf 15033983072) (lf 1368227) (lf 1368227)) (lf 4228341815) (lf 141302345490653) (lf 3244315))) (node (node (node (lf 4765048839) (lf 3490145) (lf 4765048839) (lf 4765048839)) (lf 1925295) (lf 15637995717) (lf 68727060930661)) (node (node (lf 29139004465157) (lf 126453501706256) (lf 29139004465157) (lf 29139004465157)) (lf 132503030849681) (lf 14027448465) (lf 958515)) (node (node (lf 86441664369572614550798350) (lf 100066832859176) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 35738222026805) (lf 68725718605853) (lf 141304224522429)) (node (node (lf 99517145063557) (lf 15772336214) (lf 99517145063557) (lf 99517145063557)) (lf 864796144299262110) (lf 59930162520101) (lf 3244331))) (node (node (node (lf 11342520455) (lf 3211631) (lf 11342520455) (lf 11342520455)) (lf 11611185293) (lf 1794253) (lf 139104127590605)) (node (node (lf 14429642887) (lf 126454307012636) (lf 14429642887) (lf 14429642887)) (lf 3959873587) (lf 6107586579) (lf 2023603)) (node (node (lf 53328528793617) (lf 117659824472116) (lf 53328528793617) (lf 53328528793617)) (lf 95507501207548606221221916) (lf 14832738461) (lf 210014103650366)) (node (node (lf 56628540203047) (lf 131956831289446) (lf 56628540203047) (lf 56628540203047)) (lf 141300197744801) (lf 9003074083391570215076) (lf 3473719)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (lf 26940786663461) (lf 1613893) (lf 7584161895)) (node (node (lf 918828892453707908) (lf 3539321) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226791) (lf 15906611405) (lf 1080995317913600174)) (node (node (lf 50029859676187) (lf 11274616867) (lf 50029859676187) (lf 50029859676187)) (lf 134153036538020) (lf 52232641372183) (lf 2007221)) (node (node (lf 123708011454621) (lf 13087801408) (lf 123708011454621) (lf 123708011454621)) (lf 9298023808194401697964) (lf 123710025162911) (lf 3482023))) (node (node (node (lf 9463472261) (lf 3211609) (lf 9463472261) (lf 9463472261)) (lf 1044931881915957412) (lf 14430101703) (lf 16175145129)) (node (node (lf 7674638247921714299016) (lf 86871082516496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62126769446957) (lf 13893165199) (lf 132507057856689)) (node (node (lf 33537319477269) (lf 15301640227) (lf 33537319477269) (lf 33537319477269)) (lf 9076653868811560468630) (lf 104576584825608357357961242) (lf 68727732019261)) (node (node (lf 29140078370853) (lf 15436636262) (lf 29140078370853) (lf 29140078370853)) (lf 4228309023) (lf 141302345474209) (lf 3227941))) (node (node (node (lf 13355786375) (lf 3391845) (lf 13355786375) (lf 13355786375)) (lf 1417261) (lf 14027366537) (lf 68727060930605)) (node (node (lf 47832446984211) (lf 86871887822876) (lf 47832446984211) (lf 47832446984211)) (lf 132503030833297) (lf 16174948557) (lf 811091)) (node (node (lf 122608365609119) (lf 117659019165736) (lf 122608365609119) (lf 122608365609119)) (lf 68723570860085) (lf 15101305051) (lf 9445872513900345131228)) (node (node (lf 125905692565637) (lf 126458870415456) (lf 125905692565637) (lf 125905692565637)) (lf 35738356260913) (lf 107598678076773038304280612) (lf 3522861))) (node (node (node (lf 9731907717) (lf 3375473) (lf 9731907717) (lf 9731907717)) (lf 15906218125) (lf 1925327) (lf 9298240007368015970476)) (node (node (lf 118209782145171) (lf 10603487262) (lf 118209782145171) (lf 118209782145171)) (lf 12148170899) (lf 1728659) (lf 1859795)) (node (node (lf 53330676293661) (lf 12080472116) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187741) (lf 1826911) (lf 141304224555201)) (node (node (lf 88859811120685952352403462) (lf 16912449643) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 141300197630113) (lf 61029808365639) (lf 3178813)))) (node (node (node (node (lf 1597575) (lf 3260747) (lf 1597575) (lf 1597575)) (lf 10920940892388331929608) (lf 13758931077) (lf 62129454227497)) (node (node (lf 87420906365063) (lf 3391869) (lf 87420906365063) (lf 87420906365063)) (lf 16040583343) (lf 5436465223) (lf 62129856946225)) (node (node (lf 120407194837147) (lf 12214255651) (lf 120407194837147) (lf 120407194837147)) (lf 1396149973036711958) (lf 122609976533143) (lf 25233883240)) (node (node (lf 123708011454609) (lf 126456722931776) (lf 123708011454609) (lf 123708011454609)) (lf 35738356244535) (lf 1008928926708908190) (lf 3293455))) (node (node (node (lf 13221601413) (lf 3178845) (lf 13221601413) (lf 13221601413)) (lf 385069) (lf 14430036103) (lf 909419)) (node (node (lf 1543675923) (lf 98965710602256) (lf 1543675923) (lf 1543675923)) (lf 62126769446929) (lf 8781650092566125265038) (lf 9445818464107210014928)) (node (node (lf 121506840682651) (lf 1925155) (lf 121506840682651) (lf 121506840682651)) (lf 94905178124558541550665754) (lf 14967070931) (lf 14020088513050675347516)) (node (node (lf 55528088969221) (lf 16107044931) (lf 55528088969221) (lf 55528088969221)) (lf 106115691405471) (lf 1153045214564843680) (lf 3309863))) (node (node (node (lf 11208417415) (lf 3359079) (lf 11208417415) (lf 11208417415)) (lf 4094009381) (lf 1044949476048404616) (lf 110016824881924623630434348)) (node (node (lf 10256777031044682629126) (lf 98966515908636) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 7084346957107568115856) (lf 16175079633) (lf 2023669)) (node (node (lf 8191210140627843104918) (lf 11275165736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311925) (lf 14832853149) (lf 9335178535360133824700)) (node (node (lf 8412526037914533249156) (lf 138553498501216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1441187619047702560) (lf 107598678076773038304034852) (lf 3375413))) (node (node (node (lf 11342585993) (lf 3482023) (lf 11342585993) (lf 11342585993)) (lf 4228259887) (lf 5436448837) (lf 62129856897103)) (node (node (lf 118209782145159) (lf 100066161770526) (lf 118209782145159) (lf 118209782145159)) (lf 1482805) (lf 16443482309) (lf 2007157)) (node (node (lf 106113677910173) (lf 105565330604086) (lf 106113677910173) (lf 106113677910173)) (lf 139100906021021) (lf 6510338127) (lf 141304157438144)) (node (lf 100616656707719) (lf 9445602264933595480224) (lf 13208364209916567142438) (lf 3408193)))) (node (node (node (node (lf 1089541) (lf 3342673) (lf 1089541) (lf 1089541)) (lf 128104447402149) (lf 15369609413) (lf 15638257893)) (node (node (lf 113810124955783) (lf 3539325) (lf 113810124955783) (lf 113810124955783)) (lf 26941189333009) (lf 7449731143) (lf 13577312605488510992464)) (node (node (lf 837756402579759250) (lf 548899) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642742935) (lf 1108007568553951382) (lf 8389615675)) (node (node (lf 319523) (lf 138551351017536) (lf 319523) (lf 319523)) (lf 4362592311) (lf 6510338129) (lf 3277077))) (node (node (node (lf 2617319431) (lf 3375457) (lf 2617319431) (lf 2617319431)) (lf 1532077) (lf 127007486173319) (lf 1958123)) (node (node (lf 12013756563) (lf 13087408144) (lf 12013756563) (lf 12013756563)) (lf 97318524493969) (lf 62128917192721) (lf 9445818464106941382832)) (node (node (lf 990895282651873420) (lf 16107462768) (lf 990895282651873420) (lf 990895282651873420)) (lf 12819325083) (lf 9224371956933029675162) (lf 14020088509751603462204)) (node (node (lf 88255274378863047984037892) (lf 123159664394326) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105015911309471) (lf 106993846205060452603936802) (lf 3457321))) (node (node (node (lf 1122313) (lf 3539303) (lf 1122313) (lf 1122313)) (lf 11879686309) (lf 630851) (lf 132507057823917)) (node (node (lf 10671546503) (lf 13087506460) (lf 10671546503) (lf 10671546503)) (lf 1466419) (lf 8855446076609906966672) (lf 2007219)) (node (node (lf 18144022470673) (lf 100067638165556) (lf 18144022470673) (lf 18144022470673)) (lf 33538661785629) (lf 139103322218701) (lf 7449862207)) (node (node (lf 56628003282983) (lf 131956697071716) (lf 56628003282983) (lf 56628003282983)) (lf 106115691421873) (lf 9003074085041039229124) (lf 3522869))) (node (node (node (lf 24740957921293) (lf 3539315) (lf 24740957921293) (lf 24740957921293)) (lf 3154436111) (lf 7315497029) (lf 7449927759)) (node (node (lf 10738647176) (lf 117658348077086) (lf 10738647176) (lf 10738647176)) (lf 11363716796102272647188) (lf 16376283332) (lf 8389566565)) (node (node (lf 15100813471) (lf 123157516910646) (lf 15100813471) (lf 15100813471)) (lf 106115557073053) (lf 6376087583) (lf 3227907)) (node (lf 127005875364007) (lf 565315) (lf 8781695141208057757862) (lf 3522881))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27d60b0839d07ad 0x27de4be852512fd 0xc9619286e70659 0xc1618286df061d) (w 0x1d92187c2eb0651 0x27e61d7832d8e36 0x213a365c6cb0ec9 0x1234045484f9132)) (q (w 0x1d6436c8754891b 0x1d661bd83088eab 0x1f82411c8a31045 0x15e44fc49fb9146) (w 0x27fe44c889693fb 0x1b6c2f44a019082 0x77418a45e38bc6 0x1f1c0df8239075a))) (q (q (w 0x1dfc3be87810f5a 0x17f22f4c0090ef6 0x1d8a501c6e70de2 0x2640574a058cea) (w 0x49a04cc475011e 0x49e09d8141067a 0x1d94503c6cd062d 0x1e4445387e91413)) (q (w 0x1e36413882b0f1a 0x1e462c8858b08e9 0x13ee28186dd09f5 0x1d3c281c6eb09f9) (w 0xb8418b48278e0e 0x2282506c0d31417 0x284644a8a0f9146 0x160c509c7390eca)))) (q (q (q (w 0x37c00e4a158e36 0x1b942914a1781b2 0x1634217851d8a3a 0x286620d84fe8a47) (w 0x1a7c39a89ff10e1 0x1e5445087669437 0x287e0bf8104943b 0xede1db83bd0499)) (q (w 0x17c21dec17d0209 0x228c4414a218b7a 0x28743fa4a239142 0x22643fb43d387a6) (w 0x289e4498812944b 0x28a60ca817d1201 0x135c2d84a2b820a 0x2284451883e945b))) (q (q (w 0x1e5443d86d4945f 0x1e54450876490f7 0x22243ed4a318fea 0x28ce30786a28fb7) (w 0x264a51ac6c50e2d 0x5fc47c4a2b9456 0x28ae0828a2b032a 0x1f5a51bc43700b9)) (q (w 0x28ee18a8a3993f6 0x28f64a4862d1329 0x177a51fc65b0bbd 0x287441f4a418c5a) (w 0x290e3ca87d6943b 0x211a522c4350c01 0x28943ec48479092 0x292621a8520948f))))) (q (q (q (q (w 0xbfa525c71b0ec1 0x8417f4a3b9476 0x293e2c7851e949b 0x1d8a528c41309f1) (w 0x1fdc1ee4a538e36 0x287650e85a494ab 0x147252bc70f09f9 0xe7c3b24a59886e)) (q (w 0x1fd252ec71b14b7 0x182c4e64a5f9146 0x1e543fa83da94c3 0x6244674a639142) (w 0x299e4fd87f494cb 0x932534c6e70611 0x9fc18a4a6b8592 0x104c27d42838506))) (q (q (w 0x29be16983fa94db 0x16e2538c7e10629 0xb8417f4a7389ae 0xc0436382f894eb) (w 0xc06451886e85f3 0x1d4253bc6cd0ec5 0x28ca53cc6df0dda 0x20f440c4a7b8cea)) (q (w 0x29f611c84610f96 0xfca53fc2ef0611 0x10dc00e4a8185a6 0x2a161be87529507) (w 0xd143a94a878e12 0x8e43c487cc9513 0x28ee1708a3a8f9b 0x2a2e3ec88991109)))) (q (q (q (w 0xc92546c4eb09f9 0x1b442e94a8f83ee 0xe2438487529523 0x169451789f89527) (w 0x2a560b980fe945f 0x1d9a3d0c8810f41 0x1c1c27e4a978cea 0x23ca54dc5691533)) (q (w 0x120c22d4a9d82e6 0x1e243d24a9f88b2 0x2a8612f824c8f4b 0xc22551c8990fb1) (w 0x297c4504aa58712 0x2a9e531876694bf 0x2582554ca4707b9 0x2a0a555c969032a))) (q (q (w 0x6544c84a838812 0x228454b4aad937e 0x174c4268aaf8f2a 0x5cc4804ab18b7a) (w 0x69c1184ab38316 0x22244434ab5834a 0x1c5c55cc7f9156f 0x296255ec3db1577)) (q (w 0x62c07f4abf8b12 0x2b0e2c7851c9583 0x1d9242bc8a310ad 0x1bcc1954ac58e42) (w 0x1b343b24ac78dca 0x2b2e393853e9593 0x16e23e5c7cb0471 0xc044504acd8a82)))))) (q (q (q (q (q (w 0x19d43b38a330603 0xce414783ca959f 0x189c0fd823295a3 0x1c5c3c7888a95a7) (w 0x19d43c7ca3310ea 0x2b5e256869095ab 0x11d256cc48b0d6d 0x16e425585310912)) (q (w 0x1b7c3a74adb8b6e 0x13d408c853e95bb 0xb240e182348233 0x15c15e823289eb) (w 0x2f417680f9049a 0x41a05ec4f5156a 0x23f400e44f58312 0x39c06e88fd91e2))) (q (q (w 0x285c47f4adf81c6 0x285e56f89291346 0x6a448c87150655 0x1c245524ae1834e) (w 0xb4c1194aa585d6 0x299c1eb4ae38c5e 0x2b9e3ed889a95cb 0x1ce2574c8891135)) (q (w 0xe7c1eb4ae795ce 0x1f643c587f715d7 0x1ce23ecc2e105fa 0x159c5364aed8a92) (w 0x2bc603c80fe95df 0x1692579c71b0e71 0x1c6c39b4af582da 0x2be62a0873895ef)))) (q (q (q (w 0x1cda57dc42309fd 0x299c1894afd9422 0x27f2189c39d13ea 0x1ce257fc7951142) (w 0x1fd444a83d70b46 0xe7c18a87e11146 0x168e38083570e36 0xc523f0c71b1425)) (q (w 0x1fd41eb4a13873e 0xe7c57283149603 0x2896512889695cb 0x1e4c4164b0387ae) (w 0x1792582c7eb0a22 0x2b9c17d4b078832 0x2b9e38083630a92 0x2c262308a2710cd))) (q (q (w 0xe8c1ed4b0b8d06 0x22243f24b0d82d2 0x1d9418a87e5914e 0x1f1c440877e961f) (w 0x9a43374b118012 0x932589c5df0bca 0x22243de4b15870e 0x2c561ba8b148f7b)) (q (w 0x173a58bc2e105f5 0x1e545384b198d92 0x199e33385de8f2b 0xc52538c6d10629) (w 0xe2c1264b1b85c2 0xcfc1e1437786ee 0x1e1a1e1c15b02aa 0x99412647878f12))))) (q (q (q (q (w 0xc3c1858309077e 0x2124415478985d6 0x2c76037845c9057 0x185c58fc1b50425) (w 0x2c8e178824c9643 0x2c6a592c71b0e69 0xe7c5874b27873e 0x15e41d78b0e9653)) (q (w 0xed41fa4b2b8e36 0x2cbe44a8738965b 0x2cc64c086471311 0xf5a599cb030e71) (w 0x2cde17e8b35948e 0x19c435f82630d6d 0x289439b4b398d6e 0x2cee3278736944b))) (q (q (w 0x2259ec6970e6d 0xfca3bfc7810efe 0x19c23c0c28f0512 0x2cfe35c86bf090e) (w 0x15d62ba857911fd 0xca25a0c47f0e69 0x2c8e0d381ff1646 0x25c25a1c2eb060d)) (q (w 0x1e4c3e04b4585d6 0x1fae3c987ea8f83 0x1f7a5a3c1f50499 0x2c4411c47938f26) (w 0x2c4632287348fbf 0x17323e3c7c70471 0x20542304b498d92 0x2d2e1b6824c902b)))) (q (q (q (w 0xdce1c283730499 0x2c821c2c87710e9 0x213c3dd48758566 0x2d3e1328308969b) (w 0xc325a8c6cd14b5 0x19a42f04b5385be 0x1df43bd800896ab 0x1df643b87be8ef7)) (q (w 0x1efe14d834507e1 0x1e2e3c5889715e5 0xd0a44bcaeb0fee 0xe7418d4b5785e2) (w 0x2d6e170831896b3 0x17925aec54109f9 0xebc50a4b5f8846 0x2d8e366873896c3))) (q (q (w 0x1bd25b2c42309f5 0x30a5b3c4ef05e6 0x13bc1798b698226 0x1cee38d873a96d7) (w 0x2ca5b6c06d0159 0x15a427e4b6f80ee 0x2dce08b813c96e3 0x2c6a5bac17b0209)) (q (w 0x2cd417d4b77873a 0x2de63238734966b 0x1cda5bdc4eb0a3d 0x20ea5bec64f06c2) (w 0x2db241dc461144e 0xcf41c74a278102 0x2db614880a6871f 0xf725bfc07d020d))))))) (q (q (q (q (q (q (w 0xd8c46d4b818562 0x2d2e1bc8b4a9707 0x2dba5c2c2650721 0xc043504b6f85aa) (w 0x122c2f04b878ec2 0x103c27d4b898bca 0x2e3627584fe9717 0x1d92451c8a31099)) (q (w 0x2e462c18b8f8746 0xbfc5c9c6d10b9d 0x2e5e33a86a2972b 0x1d44376825f060d) (w 0x19d43b04b9984c6 0x4340878a7c9737 0x228e45188a0973b 0xc063b083010d45))) (q (q (w 0x21425cfc889114d 0x2e8e39b8ba195d2 0xe4a5d2c58d0a35 0xc225d3c3f9031e) (w 0x162428d4ba985d6 0x13cc2904bab89e2 0x1cd25d6c71501de 0x2ec62e68baf8d92)) (q (w 0x2ece1be89f11695 0xdbe1b7837f0499 0x2ed602c805b0655 0x1a3a5dbc1ad0609) (w 0x1a0453e4bb9895a 0xe40ea4bbb8cfe 0x2efe1478208977b 0x2f063798ac70652)))) (q (q (q (w 0x2efa5e1c04d0209 0x14841958329176a 0xc41854bb581d2 0x160c4fc4bbf820e) (w 0x2f1e33a85f0978b 0xfe41fd83b906dd 0x9341b78b2c9793 0xdbe5e482cd058a)) (q (w 0x17c2596c6750d41 0x13342dc4bc98d92 0x21425e6c55f1797 0x2e842e748519112) (w 0x1bfc32981b10e7a 0x228652188a08e7b 0x16da521cb9f10b1 0x1c6c1804b9f8ade))) (q (q (w 0x25c43c888f48603 0xb341db479192ca 0x216a5e7c3f507f6 0x163c2db485b90ee) (w 0x1cf61b2873c97a3 0x2ed4570c0e915c1 0x13242c685b6976b 0x16242a985b497a7)) (q (w 0x2f5e039810697ab 0x42c04880930fbd 0x57c0a28149021a 0x24e32387368123) (w 0x42e4e585831219 0x3a429085f90655 0x17e643b88528293 0x2e12429c54109f5))))) (q (q (q (q (w 0x2e1618583090672 0x9325ecc28907f1 0xfec1da83b9059a 0x7fc1934bdb87ea) (w 0x221e574888697bb 0xc121a1c1150685 0x196c3a84ae98062 0x2f863a889f097bf)) (q (w 0x2a825f1c6750be5 0x13c3004aa18516 0x2f9e01985e497cb 0x178436d86f1060d) (w 0x1b6c378830a97d3 0x2fb6388860497d7 0x225f7c70f1719 0x162428e47878f0e))) (q (q (w 0x2fce1628b4a97e3 0x2fd630d861913bd 0xfec1fc83b91695 0x21c6438869e97ef) (w 0x28525fcc339078d 0x9141c84bfb8746 0x1c340e8830a97fb 0x300625c85b697ff)) (q (w 0xcaa601c293064d 0x3016175830f051e 0x17ca1e9c67507a5 0x1c4c5ee4c078b7a) (w 0xc3c6028bf897bb 0x302621c845a97f3 0x3e25a7cb4f0615 0x1442605c00d0016)))) (q (q (q (w 0xc92415c8a91056 0x2eda606c1db072a 0xac44654bb7868a 0x20043ff4c0f8566) (w 0xf6645583d90fff 0xc92608c395064d 0xd40a04c138512 0x305e2de85f4982b)) (q (w 0x2fe260cc1cd060d 0xbac1848c050f12 0x13fc20c81d497f3 0x188c22d4c1b8616) (w 0xedc1fc4c1d89ae 0x290c3b34c1f830a 0x216644488589843 0x13f2444c31115c1))) (q (q (w 0x15bc2da4ae18ab6 0xe041b8824c9847 0x8ec1228392984b 0x30a62e085fa984f) (w 0x304e1dc8c1307f1 0x13fa615c6730c09 0xad44ce4c2d8066 0x20043d548bb9176)) (q (w 0x2bf657e832c8f57 0x3072617c0e10201 0x1c6c5c84c318872 0x262c1ae88d89867) (w 0x196c5de830a986b 0x13ec41386f30cc6 0x19b25dec55b09fa 0x122c1858b4f0bba)))))) (q (q (q (q (q (w 0x13f427d88270de6 0xe8c5314c378ab6 0x18f44134a639866 0x30de2ad8c371873) (w 0x170427d85591625 0x184c5fa89e70832 0x30da61dc6070c36 0x34c4c54bbd977a)) (q (w 0x2fcc5ed4c37921a 0xb341fd4bf397ee 0x34c4c14bf786f2 0xbbc07c4c3d920a) (w 0x160c1964c3f85d6 0x123601b848c9883 0x81a5b6c05316d9 0x6a417a4207834e))) (q (q (w 0x1a4631f869085eb 0x110a346c63f0d19 0x10342e144438812 0x8160d382048b87) (w 0x822105c1a70415 0x18fc3474209834e 0x19b631e866c8d1f 0x19c2337c63d0cdd)) (q (w 0x6940ea46718c7a 0x74e0d281d283ab 0x7620ebc1a503ad 0x18fc56b41d9834a) (w 0x2a860d28aa095af 0x19625dcc63f1771 0x18d432b46598c6a 0x195631a86548caf)))) (q (q (q (w 0x7ba0f5c19f03d5 0x67c0f641ef833e 0x13a620184e883db 0x6f2216c4010859) (w 0xffc20841bd833a 0x1a0e31b86828823 0x6fa2dfc6390b7d 0x6740e041bf833a)) (q (w 0x29d637e8a748383 0x2c1a569c06b15a5 0x1c145aa4b078e16 0x289e0c38a2696ab) (w 0x13fa5afc70b16bd 0x1bf451d4c438e1e 0x2d660698b589477 0x2b6a5ccc3871731))) (q (q (w 0x1c4c5914adb880e 0x2f063728bc09647 0x2eea0a4c7110291 0x30143c44bbb8c6e) (w 0x2ed61888bb48f13 0x17a204cc0170131 0x1e1400445e9833a 0x263c180088f0b)) (q (w 0x8e23c1c7c30471 0x1f2411c47c38f8a 0x9763e7825c8473 0xcda143c7d1050d) (w 0x204423043378fda 0x1f2640984608f8b 0x11823e7c81708c1 0x206c23047d19032))))) (q (q (q (q (w 0x13a641084e888c3 0x14ba3f6c8330a5d 0x212c2df452f906a 0x204643e86d48b7f) (w 0xcda36ac87f0da9 0x22643f643379132 0x204644c88108fdb 0x1ea2143c877050d)) (q (w 0x20043cc47a99092 0x976400825c8f33 0x1e0a400c8911015 0x22443e247839122) (w 0x1e76449879c8f8b 0x1f223e1c8930f85 0x22043d747c99126 0x1ed644087b48f5f))) (q (q (w 0x20c2401c8811005 0x21ac402480b9102 0x264358008900b 0x1f3a11cc86b0471) (w 0x20f43cb47cf90d6 0x201e41e88068f2f 0x1f423c2c83d0f09 0x26d400e47d1907a)) (q (w 0x11ae235801c9027 0x72205c40b0039 0x248400e4407880e 0x20664d9801c902f) (w 0x721fec3fd0039 0x103400e44098812 0x1196232801c881b 0x72238c4710039)))) (q (q (q (w 0x26ac00e481b929a 0x20c64c7801c9043 0x72419c9bd0039 0x268c00e48359372) (w 0x21264bd801c907b 0x72425c9af0039 0x259400e486b934e 0x21f645f801c90ef)) (q (w 0x11d200ec8df0039 0x249423a401b8036 0x46008847490ff 0x21fa00bc01708e9) (w 0x24ec40944759276 0x170e0d585c29027 0x206240bc19b102d 0x248c1fe48199272))) (q (q (w 0x10360d5840c87fb 0x206a2dfc1a30b7d 0x24c4410481b9222 0x20c648e88309043) (w 0x20d2419c9431065 0x24a441e4835927e 0x212648c8848907b 0x21aa425c9351095)) (q (w 0x245443b486b925a 0x21f6459887c90ef 0x2e6200ec8d30039 0x2c8c192487f8e12) (w 0x224638a8bb49103 0x2f204cc00b0131 0x6d45ca40bd85d6 0x39406d88309127)))))))) (q (q (q (q (q (q (q (w 0x1cfc32285e69133 0x13ec27f85410dde 0x2aec1ee48b38e16 0x237e0da85d6917f) (w 0x24860da8a9105f5 0x30c2492c3a31579 0x106c205494d80d2 0x13f427d896589de)) (q (w 0x23b24bdc7070ab6 0x11724c7c35506ae 0x268e26b86290832 0xc2c5a7803103a9) (w 0x2a8c4278920934f 0x107422e49218e06 0x101a4d5c62909ae 0xbea4d7c0e501b6))) (q (q (w 0x226c3c988511726 0x185c3238737113e 0xc5a428c701036a 0x24a4d9c39d01a6) (w 0x1f44d140938dfe 0x26e63898600936b 0x1fac18b49bd83f2 0xb841d78bc51156)) (q (w 0x197c1c84a9181a6 0xc1418585e105da 0x18ac0e4870d17d6 0x19b413687529647) (w 0x13ec24586eb172b 0x156c413870709fa 0xa2e14582dc9733 0x514049812d0e69)))) (q (q (q (w 0x22ac45287ab13fe 0x1c6c2c183af178a 0x97c0ec412d8c8e 0x7ec3138ad30462) (w 0x31161d78a0c976b 0xbf21c8c3910611 0x2a2e17087171516 0x311e0e482ef0615)) (q (w 0xf5a624c40f09fd 0xd5445f4c4b9572 0x312e6258716989b 0x18bc22d4c4f8746) (w 0x19d44b64c5189ae 0xadc55e4c5392e6 0x2aee55d89f4957b 0x3944d7840908b1))) (q (q (w 0x71c1854c5581b6 0x25aa62cc2eb18af 0x262262dc9730c2a 0x27ca62ec9810c2a) (w 0x279a62fc9e10c2a 0x235a630c60b0c2a 0x102a631c35706ba 0x1d3a632cac703ee)) (q (w 0x1bec4f04b95972a 0x13bc2034c678df2 0x31ae27d8a5718d3 0x31b637d86fd12d5) (w 0x206a096c6ff0259 0x21da637c0e501b6 0x27d2638c0e501b6 0x17e42e74c7386aa))))) (q (q (q (q (w 0x214417d86c90fba 0x191c0da87030c2e 0x2aa655482fa98eb 0x140263bc3b907f1) (w 0x1b3463a4c79881e 0x19cc3b1485190a2 0x1ba438c860518eb 0x31f616f831698f7)) (q (w 0x213c4ff8baf0b9d 0x10d43024baf8dfe 0x6b42e94c7f8e22 0x320e134866c9903) (w 0xc22642c3cd0ef1 0x78c2f94c8785da 0x2b12644c5bd0cea 0x78c6034c8b8ae2))) (q (q (w 0x323e15983dc991b 0x324631a86370d41 0x324e0cf819d0425 0x325627980ed0185) (w 0x196264bc11305de 0xc5a64cc7d110c6 0x1ca43a94c9b85d2 0x327e04d80b0993b)) (q (w 0xdae1b582390fe1 0x1d92650c25f03a9 0x328e28f87190ade 0x1d9a652c1e30be9) (w 0x1152653c3af0af2 0x32c5044ca98866 0x32ae28d85210ade 0x29425b8c70916e1)))) (q (q (q (w 0x16f45e34cad8aca 0x5c00d8830995f 0x1b3418a4cb18022 0x32d60f083189967) (w 0x1a7a65bc3a90ec9 0x24ba65cc6350c6e 0x32ee0ce81a30b9e 0x296265ec43511cd)) (q (w 0x1eac0a24cbf81e6 0x330e32385cc9983 0xffc20289a91376 0x18ec39b89ee998b) (w 0x1c6c0494cc78c6a 0xd9e3f783669993 0x295a3f7c63b0e69 0x165428e4ccb89d6))) (q (q (w 0xd4438f8738999b 0x334620d845c999f 0x2c92669c70f1431 0x1d8a66ac6ff0c8e) (w 0x148266bc27704f6 0x218432b4cd981ea 0x18d412a847b0f8a 0x33760d6821499b7)) (q (w 0x9dc13a8cb319ad 0xaec3c187d299bf 0x1f4e1d383148577 0x338638884350a35) (w 0x1f4a671c2550cad 0x1e1c40447d385ce 0xffc0158ce58822 0x33a631c85ce99cf)))))) (q (q (q (q (q (w 0xc52675c6d10be9 0x18d43f74ced84ee 0x67c0ce82148fdf 0x194423b8bb099df) (w 0x33c602285f49763 0x33ce13d8275180d 0x2ea22fcc5f91115 0x33c267ac70906fa)) (q (w 0x16f42e64cf18086 0x446088814699ef 0x33e623e84810bad 0x33ee18686ed0ea5) (w 0x18d467187cd10c9 0x18ec31b876099fb 0x3406364876099ff 0xe64681c7230ec9))) (q (q (w 0x33ee3848cfa9a0b 0x33c2683c4350bf5 0x19143a74d098b7a 0x33a631a8ce89a17) (w 0x343632982530e6d 0x21ea687c39907ad 0x1cda396c72d0b8e 0xe42034d119692)) (q (w 0x44613c81109a27 0x9e63298b191a19 0x85268ac66303a9 0x5c4104d178052) (w 0x292268cc0110036 0x1c541874d1b89d6 0xdf44a18bb29a3b 0x347e27585009767)))) (q (q (q (w 0x344a690c3950ec9 0x32c28e4d13834a 0x34962b7851c9a47 0x175a658c99b1961) (w 0x10946924d27835a 0x2aa694c0cb1a4b 0x15dc3b24095812a 0x34ae39187628157)) (q (w 0x34b627f84890ad9 0xcba697c85b1115 0x6c2044d3183b6 0x34d643686829a67) (w 0x17f2687c34b1a1d 0x20f269bc68703fe 0x271c00d8011002e 0xbbc5a78c1a9a73))) (q (q (w 0x148260dccd30e1e 0x34ee38a843701ee 0xf5a69ec7ff07ad 0x341453e4d3f9462) (w 0x350e3fc83d69a83 0xc5a610cc211919 0x2d464fd8a0f16a2 0x78c2e98b4d0429)) (q (w 0x6041fb4b4d8b7a 0x323424f85f487ef 0x35160f185bd0c1a 0x116a6a3c4eb19c1) (w 0x109428e4d49886a 0x35226a6c0cb1a97 0x19cc3b44d4f8c46 0x2c0e5818af28ed3))))) (q (q (q (q (w 0x1d426a8c7290ea1 0x354e1268b150cc6 0x217a6aac0171a25 0xd745994d578fd6) (w 0x28941eb4b338a92 0x15dc2b887d0944b 0x15dc2b888149ab3 0x1a1421886028ae3)) (q (w 0x1e563ca87b89ab7 0x35762c985951961 0x9326afcd1309fd 0xc1a6b0c2cd058a) (w 0xfca6b1c1a9034a 0x15c43b04d659ac2 0x10bc21b8d328ae3 0x6c00b88349a67))) (q (q (w 0x27ec18b4d6793da 0x13ac6694d698fea 0x105e20b845c9ad7 0x146a6b6c4350a39) (w 0x116a6b7c42f0b2a 0xe7c5a84d7180ca 0x136c037845a96a3 0x17ec14982049ae7)) (q (w 0x136c22d4d758c02 0x2a7c26f4d7780ca 0x19042e144df88b6 0x116c01984528b87) (w 0xe8c2bc8aa69af3 0x35f6279840a9af7 0x359263ec7eb18f9 0x33cc1ed4d65990e)))) (q (q (q (w 0x11c2164d7f8736 0xe6c0f383149b03 0x36160f483189b07 0x125e24d84970be1) (w 0x361e059802f0161 0x10a621481e90be9 0x7526c4c3570e6d 0xbc0474d8b8832)) (q (w 0x16da017c0b10166 0x363e2c88d8d8986 0x191c33a871b1435 0x55414a80a69437) (w 0x2044452429582ae 0x19d438d8b869b23 0xf1412283c8970f 0x4b6069812c878b))) (q (q (w 0x2eb21e4c4ab0885 0x37c40d4d93886a 0x1dac3a74d9581b2 0x36662ad84fa9b2f) (w 0xfd26cdc65b0e9d 0x3841dd8c13184a 0x30946b08c769b3b 0x344263bcbdb06e2)) (q (w 0x3a40804d9f8c8e 0x368e19e81249b43 0x293a57cc34515f1 0x1345f24a4f81c6) (w 0x36960188b5e97cb 0x1692615cc2b0ecd 0x1340814a019402 0x15244ae4da78656))))))) (q (q (q (q (q (q (w 0x37440d4da991aa 0x1c0c1ab8d9e9b57 0x36b6074851e9b3f 0x36be4a9861512b5) (w 0x1f826d8c1fd0649 0x31da3f0c54906c6 0x1b40834db38eda 0x3a456385209b6b)) (q (w 0x36e6027881a9b6f 0x2a5a6ddc0690815 0x4126dec3a30af2 0x176c0ea4dbf81ce) (w 0x39c08145db8072 0x370e5d0873e9b83 0x3716080804b020d 0xe408383ed0609))) (q (q (w 0x106c6c54dc78066 0x37265f585e49b17 0x372e1858b4f03a9 0x17826e6c70f0611) (w 0xa5c6014dcf8b82 0x374627585209807 0x8226e9cd8b09f5 0x19ec3b04dd580ae)) (q (w 0x16f437f8cc29baf 0x376620c84f89987 0x8226e9cdd30615 0x1d526edc3250512) (w 0x135c3604ddd8ab6 0x290e52187629bbf 0x173a6f0c0f71ba1 0x16da6f1c5bd0c12)))) (q (q (q (w 0x68418a4de589ae 0x1c6c4dd4de7833e 0x220a6f4c5b50ede 0xe7c18b4deb93f6) (w 0x21461ab88509bdb 0x41a6f7c71b1021 0xbbc6894df180e2 0x14426f9c3050612)) (q (w 0x1d8a6fac5830f1a 0x160c4154b3d967a 0x100c20080d31866 0x37be6f788849057) (w 0x106c5bd80bb07f9 0x1b5c29284fb1342 0x14ec29c853509fa 0x18544268cc49bef))) (q (q (w 0x1c2c17089a910f6 0x1be452b84fd12c6 0x1dc43b789b71376 0x101420185b51bd2) (w 0x14ec6fb89a5032a 0x21364bc85350a72 0x13f26f4c41b09f5 0x37ee28f8df98dae)) (q (w 0x13f26fec7071375 0x37f429dc5350a76 0xd540b78aea9bfb 0x1c5c2fc85cc95d7) (w 0xffc37d86151bff 0x13642d94e01880a 0x38163238e009c07 0x1c6c1cf887b1601))))) (q (q (q (q (w 0x101420185b302ba 0x135c580c35705c2 0x1c2c4d48e05136e 0x25e429a85390df2) (w 0x2136426898d1bfa 0x14ec426870f12c5 0x37f629289a0909b 0x21364268df71349)) (q (w 0x174a6fbc4310bf5 0xd041844e078c32 0x7241824341824a 0x20b6660882c9c13) (w 0xb841ab887b165d 0x2ce2597c4050806 0x3fc4db84a508a2 0x4dc702851d0962))) (q (q (w 0x34cc4d480bb0036 0x122420c83fd0ada 0x2cbc4b18c4319a6 0x1cac37c871b0eee) (w 0x263427589b11246 0x94c67e41378a82 0xf6c6bf85cd195e 0x215c5078d0507ae)) (q (w 0x221444187ff109e 0x10043058717111e 0x117c20283ff123e 0x26b2228c6fb073e) (w 0x14742b784510e22 0xff469980bb0a42 0x106420d816f1352 0x15a42b284ff11ba)))) (q (q (q (w 0x248c09b89bb0e0e 0x26344d284eb1362 0x34cc05d8520826f 0x1b5c20d841307fa) (w 0x13ac09b84fd09f6 0x248c4d285251342 0x4de42689791362 0x2c041fe858d0035)) (q (w 0x26c426b841b0826 0x117e6f7871688a3 0x26a47028451136d 0x1bdc383870b1376) (w 0x295c27e84fb12c6 0x15bc196445189d6 0x247e25c85b28eef 0x482042c085024d))) (q (q (w 0x341a660c18b02fe 0x10046fa4cfd8e22 0x14426bfc0d30806 0x160c2018401105a) (w 0x5fc47d839d01a6 0x11444d0810902ba 0xff405d81008213 0x4dc08484fb0836)) (q (w 0x4264bc884d131a 0x114600d801107f9 0x26c4242882d8992 0x2c411d808e9bdf) (w 0x2ec00d809b0786 0x368c1a04df5801a 0xcb414d856f1bea 0x1c3c3ff8a0f07aa)))))) (q (q (q (q (q (w 0x227c44a88fb117a 0x5740b0816b12c6 0xd745818b2f0e72 0x26ec46e86f90e36) (w 0x26c42ad85590aba 0x4246f7839f0a82 0x25e44c6884d026e 0x179c01881068683)) (q (w 0x8fc27f866f0dde 0xff466081250846 0x2212581c70b109a 0x13fa3c5c7170f16) (w 0x2c0c0608b2f8832 0x26ec70289a90e16 0x4242ad85590aba 0x4261a089b7026e))) (q (q (w 0x4de37c855b1375 0x4921a0c4a902b5 0x310a581c33d06f6 0xc246f98da38de6) (w 0x2c0e3878b031bdf 0x48c6fac17d0201 0xc243ac833d1c17 0x1c3c58180bb017e)) (q (w 0x18645a689ac817f 0x14844d48711036a 0x159427f8d330832 0x15e43f089bb0e0e) (w 0x268403e894b075e 0x65402f89a50a4a 0x46c47d81010206 0x26c449188dd1c16)))) (q (q (q (w 0x2ec060800d07fe 0x402060c9630dfa 0x2ec060811b8312 0x6240be81208183) (w 0x2c0c5eb83fc9607 0x4244bc80bf0182 0x1c4429040c1909a 0xffc0da8e069c17)) (q (w 0x35d2703c6fd080a 0x26a438884350b82 0x181c3098619135a 0x221438b4e0d9296) (w 0x38463858b2e9c1f 0x381c709c84f1c1d 0x385e13481d29c2b 0x268c58385df00e6))) (q (q (w 0x26a42e0870b0832 0x184c30c89b7135a 0x38664a586070c36 0x1d5270dc4191165) (w 0x2ec5814e1d8706 0x40a70fc103020e 0x388e4a58e2180fa 0x26a41fe8e070176)) (q (w 0x2fc4b184190836 0x381e442884f09f6 0x292270fc07d1c3d 0x10046524a498e22) (w 0xe0c3a94e25880a 0x4244268e069c4f 0x387c70640c18182 0x30438b8109109a))))) (q (q (q (q (w 0x269470f8e189c0f 0x383638b80bf0a4a 0x2682416c4d31059 0x21340608e071c1a) (w 0x71c1fe40c18212 0x381e184830505de 0x30437e80bf12c5 0x140205fc84d0212)) (q (w 0x384c2e940c18bba 0x1dc470289b68213 0x383621a8458909b 0x38a638385690ead) (w 0x2b82715c5c1160d 0x15a46f44e2d8e0e 0x38c63c988549c5f 0x402719c42f0a41))) (q (q (w 0x5ec5784e35832a 0x5ec03b80fc9c6f 0x13f424484fe9c73 0x34b669684fc9c77) (w 0x38f64d68e251295 0xf6a6b4cd6907ad 0x26c44164e3f8562 0x39061a28308905b)) (q (w 0x33164d486ff1989 0x3002721c55d11b9 0x156427d4c0182ba 0x146c02c851e9c8b) (w 0x10f621e851c9c8f 0x5a41ed40f381e6 0x1ea43f44e49873a 0x1fa639785cc8f53)))) (q (q (q (w 0x5a725c4b10d1d 0x196c2f04e4d894a 0x394602b85209c9f 0x177a729c1790b69) (w 0x37c0814e558832 0xb8438082fc9caf 0x1bcc3a383089cb3 0xbf272dcc4309f6)) (q (w 0x10645c64e5d86aa 0x397e37b86fb1352 0x32b2730c595002d 0x398e2758cad8e0e) (w 0x14f6394853d0249 0x482732c4eb1535 0x398c28e85391cc2 0x39c54d8013086e))) (q (q (w 0x10dc54f4e6189d6 0x14e458181049ccf 0x4c21b80690a3a 0x38444d44e6981ce) (w 0x229c55b87170c16 0x26b42b786f914ba 0x3984524851d1376 0x13ac07389b1086e)) (q (w 0x25e405f8e69131a 0x39a61d783169cc3 0x37f270fc53b1c3d 0x1a407f4e619cc2) (w 0x5fc736c0df1cd7 0x2fc1cf8d7f11f6 0x39be73089a512f2 0x47c29c81850b69))))))))) (q (q (q (q (q (q (q (q (w 0x1dbc3a9833d024a 0x156c3838e6f131a 0x4c29e8e61134a 0x1c146cd411f817e) (w 0x16d42458e4c824b 0x23ea29ec74f0b72 0x26341cf8d7f1cda 0x3664375853d0ede)) (q (w 0x62c383853b09fa 0x158c4bc80bf1362 0x47e73089a5023e 0x48229ec6eb0ea5) (w 0x17c26cdc5390b1e 0x393633a87171a5e 0x5160a287a9062d 0x1ea60098e651b35))) (q (q (w 0xe7c50286c30e2d 0x1dbc0ca85b49b37 0x39c3d48a589cdf 0x269405f811f1342) (w 0x39c55f411f9cc2 0x16cc26b87748f53 0x20ac47d817f0b6a 0x14d429c89bb079a)) (q (w 0x27d453389b29057 0x5fc0c588fb11ba 0x1ea441589a094b3 0x20ae2c78cbe8f53) (w 0x1ea40098cc11b89 0x2fc73089a5023e 0xb8417e411f92f2 0x33060ca81068f53)))) (q (q (q (w 0x13342d94e7180d2 0x133420a84549ce7 0x47c738898c9ceb 0x2fe05f8e61134a) (w 0x376208fc41909f5 0x5c4164e6189d6 0x39c666589a0905b 0x215c73bc8830e2d)) (q (w 0x26b44a58e251cf3 0x39ee37d86230c5e 0x263445e82b11249 0x5fc0ca819311f6) (w 0x297273ec94b02ba 0x26344dd8883141e 0x15bc3b8876b0e2e 0x1bec73e85b30b72))) (q (q (w 0x25344b28a569cff 0x16463549659246 0x30a740c41b0206 0x3a0e06e82ef09e6) (w 0x1f422e8e8108b5 0x25e44918e7b1cfe 0x39ee26b811f1352 0x252c03e896508b9)) (q (w 0x181c3058619135a 0x47c4d484d71cf6 0x148c55f801692cb 0x39ee27784fc957f) (w 0x3542228c01708a1 0x26c44164d518cb6 0x1442416c4850992 0x16444d088fb01a6))))) (q (q (q (q (w 0x15bc201840117a6 0x11464d884509cff 0x20b42288e7f0b6d 0x26b431186b69cff) (w 0x216c2e68e250c8a 0x209441484b1109e 0x10141ff8e7f08a2 0x20b42db8619026e)) (q (w 0x25942ac88258a9e 0x20a60ca877112f2 0x252c30c81371cf9 0xd74721482d9352) (w 0x221438d89ff0e72 0x20943b587171376 0x186409b8541105a 0x1e2a412c9a91296))) (q (q (w 0x26ec46e882d86ba 0x2634412855f0ac2 0x25e44a586191052 0x26a44b281370a82) (w 0x20a603e8c50904b 0x2374721c35d112d 0x15042ad855d1376 0x31440358e069cfb)) (q (w 0x263434484ad1696 0x156473e8b3908a2 0x18bc2ad870f0a9e 0x57409b89b11246) (w 0x20945bf85af0b5a 0x10f22d7c97912ca 0x1cc205443d81ce 0x114c0278e1109de)))) (q (q (q (w 0x135c49189a30832 0x1cc4d548258c52 0x16be41285ae92cb 0x39c21b8e75157d) (w 0x130c654482580d2 0x153c2ac841908a2 0x19ba55fc069023e 0x74401d85e704de)) (q (w 0x310c37784ef0816 0x47c2ac84190ab6 0x16bc55f89230e1a 0x381e2778e109953) (w 0x2afc654807307fa 0x32a62c885b2957f 0xe7c6bf88fb02fe 0x5c3b784c3131a))) (q (q (w 0x36644bd8b990826 0x268470289bb0ab6 0x26c449184eb09da 0x26ea6bfc9a9136e) (w 0x26dc6bf8ae11c0a 0x2afc4bc870f1352 0x1dbc54245af8b5e 0x2afe3828bde950b)) (q (w 0x252a5efc39f07a9 0x100c22f4d7f8c5e 0x1bf4170845f880a 0x114a73ac55b1376) (w 0x26b420c8e7d8862 0x26a473a86070c1e 0x11442ad89bb1c0a 0x252a73ac5590a9e)))))) (q (q (q (q (q (w 0x182c30989a9136a 0x252a4dac431135a 0x10644d4861900fa 0x11444da845308b6) (w 0x26d630385590a9e 0x117a73fc8110fc5 0x26ec73a89b7136a 0x26d637e82e10ab6)) (q (w 0x12142a784c308a1 0x1f422d49b5936a 0x26843038e19085e 0x23ec1aa8a591576) (w 0x6540bf88dd131a 0x258c37e82e10316 0x258c4da84c30b66 0x34c5828c4494b3))) (q (q (w 0x163447d89a1160b 0x100452c856f0b22 0x2c1252cc9630806 0x1142582c4030802) (w 0x258c4da858b14da 0x39d64bc85af14b2 0x258c73a8b0511f5 0x2c162b789790b5e)) (q (w 0x100c38d8d9113f1 0x398c4dd4d91880a 0x162447d84511b22 0x15bc58289a10b1e) (w 0x29644b186fd05c2 0x1d3a582c9790b5e 0x120c24384f90dd6 0x13b456544838e0e)))) (q (q (q (w 0x1b6427e4acb88a2 0x26326c8c4ed0a7e 0x134c58085b1109a 0x213637e8e05136e) (w 0x21344d4841f09f5 0x29645828d9108a2 0x25e42d78963136a 0x26d4536484d817e)) (q (w 0x2c1442689bb1596 0x258c4da80bf14b2 0x11522d7c9790b5e 0x10d4301484d80e6) (w 0x1a422149b58e22 0x2b2e0bf859894b3 0x37b2580c35b1675 0x18246574b0585c2))) (q (q (w 0x364627684fc9677 0x33144dd4e758a9e 0x3a0615986a2998b 0x2922742c35705f5) (w 0x1f44d34e8789e6 0x1b0425386b89d13 0x3a3620c84529d17 0x3a3e21784c50c52)) (q (w 0x181c31786231c79 0x3a46218845a9c7b 0x285a749c16f07ad 0x29246558e95875e) (w 0x26dc65789ad0e22 0x1fac42b8a0f1c7a 0x26a420d888f1106 0x397c70884ff0e2e))))) (q (q (q (q (w 0x268427589790802 0x1a42354caf8c0e 0x1b9c22d80c31c7b 0x10bc28e8521094a) (w 0x39c06e83fc9cbf 0x32bc20d8e5f1d2f 0x268421784eb09fe 0x15542b284510a4a)) (q (w 0x269405f89230e0e 0x38947114caf8b5e 0x182c38b888310ae 0x106c74b8a49135a) (w 0x25e470884ff1352 0x13ac65789bb0df2 0x16bc4d285251342 0x30c21b83fc9c47))) (q (q (w 0x2fe05f8e970a42 0xb8437c860b08bd 0x188c706445f92f2 0x2fc039845f135a) (w 0x13dc7028963136e 0x26a436b86df0e1e 0x26842758e111c46 0x26ec2d789a50a4a)) (q (w 0x149473844f7995e 0x25e627b85af134a 0x13f420d86df017d 0x2fe27584f709f6) (w 0x26b420c845f1351 0x2fc36b871109f2 0x25e44b184f709d6 0x16bc4d28dfd1376)))) (q (q (q (w 0x16bc29289a4817f 0x16be3838a8c88bf 0x117c4d080bf09ee 0x2eb471e8458817f) (w 0x26c44918d3308a2 0x1f4448445f817e 0x25e60748a4909ef 0x14e41fe82f30185)) (q (w 0x117c278851f1a76 0x117e05f80e90e2a 0xca4082814f0b2d 0x1c5428f846708c6) (w 0xcba0a7c0bf01d2 0x13cc0a74caf872a 0x133421b83fd05e6 0x117c05f845d08b2))) (q (q (w 0x117e0b28924829f 0xff417984f312f1 0x53e05f814f00d2 0x40a4bcc4f10a3d) (w 0x3a40a78e0d80e6 0x3a45bd414f817e 0x1bbc2ef4e238e2a 0x179470b85de9c4b)) (q (w 0x117270bc6dd0dde 0x130c22e4e3d89ae 0x39c629289a51cbf 0x37f64d2814f1bf9) (w 0x13fc1fe86ef1b49 0x1c2c05f804b01b6 0x3a5e0fc82309b4b 0x1cc0348e0708d5))))))) (q (q (q (q (q (q (w 0x153c2ac845d08a2 0x16b649184fb0b5a 0x16b47388da50201 0x53e6fe814f1342) (w 0x29b22d6c0e51cd5 0x39d42288a6d8ab2 0x53e6fe870b029e 0x3932228c0e51b4d)) (q (w 0x369620284010dfa 0x310c08180691781 0x2fc4918da512c6 0x160c2884bc1935a) (w 0x1bf438b88831046 0x38443798bff12c6 0x39407083fd11f6 0x10047038bc10196))) (q (q (w 0x268430380bf0806 0x26dc30f862d171a 0x53e385814f0c52 0x13da1fec715065d) (w 0x292427f81030dbe 0x268405f80e909d6 0x14c42cb44f78a4a 0x2f060bf81009047)) (q (w 0x1f422e4da581c2 0x18644db894b09ae 0x26940a789a90c2a 0x38544a54da789ee) (w 0x53c4d486fb00fa 0x13dc4d28e3d1bfb 0x26a470289b71b4e 0x35fc4db4e15829e)))) (q (q (q (w 0x23746268e050562 0x64c0c5898d117a 0x37f4083815d032a 0x26a437d84f7134a) (w 0x35fe70a8607029e 0x313a6d3c6071b4d 0x263446e8e0586aa 0x26940ae81950316)) (q (w 0x53c4d486fb09ee 0x37f66d38dfc9c2b 0x39362ad870709f1 0x41450f8e1511f5) (w 0x369c27b89a51bfa 0x37f4072897a9bfb 0x13dc4d280bf1246 0xcaa27bcd7f1376))) (q (q (w 0x1c3c1854d7f83f2 0x37f40d681089bfb 0x13dc4b182eb1b4e 0xffc0a789a90df6) (w 0x26ea084c0bf080a 0x26842a08137142a 0x1c541d18a5715c2 0x26345fc88fb0dca)) (q (w 0x26bc080819502fe 0x37f41848039068a 0x4244d889230e1e 0x40a09bc0bf05d6) (w 0x13c6db414f8892 0x31321ffc715009a 0x38644c688dd0562 0x6540c588bd1296))))) (q (q (q (q (w 0x40403c807d02ba 0x1bf420d89af0206 0x2fc491813712c6 0x53c29041378212) (w 0x1c5407484eb029f 0x4dc4d285251342 0x40a084c109017e 0x1c545bd4137935e)) (q (w 0xbac386830a89ef 0x1c340e4830a917b 0x23ee03e810491bb 0x2f1a4c6ce890205) (w 0x74a4d4c4050802 0x1b0c5c849bb84ce 0x22f60e488bc942b 0x11524d4c9a9136d))) (q (q (w 0x11046be4da780de 0x35f6388851d0a3e 0xc1a70ac28d0d1d 0x29aa70cc1c905da) (w 0xb041194a6b857a 0x1c4c1934e7183ea 0x11742568a589ceb 0x1c4468d4a5988a6)) (q (w 0xe9c1d68a7c9a37 0x3a6601c81d29d13 0x3a6e0b88169115d 0x5a74ec6c7062d) (w 0x93274fc4c3099a 0x446b343398672 0x1c2c7304d6793da 0x3a8606f8a949cc3)))) (q (q (q (w 0x2bb2751c6d709fd 0x1472576c71b06c6 0x15645284ea581d2 0x35465a81be94a3) (w 0x1f2c3e387850f5e 0xbec12c873e9d4f 0x3aa64ff8aa306c2 0x3a160ce81a11d09)) (q (w 0x3fa755cb271235 0x7244974ead82ba 0x3a163808e849d5f 0x205a758c17f020d) (w 0x2ffc40b4eb381b6 0x3ad617580e501b6 0x191c65d8ba10e69 0x30641264eb7925e))) (q (q (w 0xc3c60283b51696 0x23442a48eb71d6a 0xbac49b819b0eb2 0x2fe260cc71b0df2) (w 0x24dc0cd8eb71d6a 0x3ade60c871b0df2 0x2fe427d8039135d 0x306475b85411bfa)) (q (w 0x306617589370336 0x306438a8525124d 0x3a42904c198e1e 0x18a4387898c9d6f) (w 0x24f4292892701d2 0x306630382eb1832 0x13ac10f81491121 0xbac074832b1bfa)))))) (q (q (q (q (q (w 0x313c48d41498e2a 0x23bc5df815d032a 0x39407080db102e 0xc241a28607131a) (w 0x306449582eb0e1e 0x1a440b4c198df2 0x381c5ff81031d73 0x30661758c191d6a)) (q (w 0x312a75ac70f18ad 0x249a75dc35d02c2 0x1c5a0a4c5250292 0x366275ec77d1116) (w 0xbac6fe8b4f0bb6 0x24ac60c89410e12 0x17ca0a4c20d0292 0x19d42edc7171a5e))) (q (q (w 0x189c49789330df6 0x181c0d1819f0c5a 0x18bc0a4890f127a 0x3aca0a4c149121e) (w 0xbac4c64c1981ca 0x22f645e8d2f8dae 0x1b5c45e8c571831 0x3ad460c48bd85d6)) (q (w 0x98419c4eb385d6 0x71c0388305046a 0x37f219cc9370336 0x1b740614ebf85d6) (w 0x9341da833f17f2 0xce440b8ebf0386 0x30140a489370336 0x3acc19581f7061e)))) (q (q (q (w 0x221219cc8bd05d6 0x36c6af433f975e 0x1b5c18586e501ca 0x34ba45ec32505d6) (w 0x2cbe36b86e5165e 0x5841eb4d2f8646 0x22f41908b2e9abf 0x62c1c843219a5e)) (q (w 0x2f5c4bd870f032a 0x3a449385251256 0xbac0cd80e51832 0xc8460282450476) (w 0xe4626b86ba8643 0x2c4245ec4eb1c21 0x381c40b4b118a82 0x13740c980b2965f))) (q (q (w 0x3ace07481029a5f 0xcac40b8d930411 0xbac074807300d2 0x3acc38a83210672) (w 0x1cc72f80108643 0x1b942778451102e 0x362c2a785591886 0x1c3c6fe8b4f1ba6)) (q (w 0xc8449385251256 0xce40a482eb126e 0xc861ff81048293 0xce630d82b31925) (w 0x23bc46883450625 0x32c071818b1be6 0x135c081810708ba 0x245c0d0819f00fa))))) (q (q (q (q (w 0x156c5464c938292 0x67c5094d938e12 0x27ec73b4e5f8342 0xc2a761ce5f1d83) (w 0x66c5de4ec58de6 0x287c4774bbd8e12 0xc62763c0cb01a6 0x24bc37d8ec71d82)) (q (w 0x67c5de807d0c5a 0x245c6c989270342 0x23ba763c6070292 0x245c06580d31782) (w 0x17447574ec98292 0x1bcc20786451bfa 0x156c5708d99104e 0x67c18c87e3109e))) (q (q (w 0x1c240d1819d0342 0x2ef47648149122e 0x37ca2e8cd93124e 0x253422e8bbd962a) (w 0x24f426b807d1ce2 0x66c30586151266 0x17447638709126e 0x196c5f585e09d5f)) (q (w 0x2ef2765c1c90e12 0x8c42f281f503f6 0x183c499807d0b82 0x24bc0e48ecb127a) (w 0x1c2449b819b1d5e 0x2ef2757c5d11d8e 0x196c35b85df0d0e 0x24f426b85c1129a)))) (q (q (q (w 0x186430d8933125e 0x1744757890f0c26 0x1c2449b819b1d8e 0x9343a28e188ba3) (w 0x8c45aa85e103ea 0x24bc03e85c10392 0x181c30786151266 0x1d1638489370336)) (q (w 0x17040e48621160d 0x366c37d8933125e 0xce448787450e2e 0x1fac3be88831156) (w 0x246c50987e713f6 0x17443b5876f127a 0x52448b81a1033e 0x5c00d88168ba3))) (q (q (w 0x7d411747458022 0x72470c824d14d6 0x186c307890f1266 0x66c32d8669127a) (w 0x181c1be8709126e 0xfd443f83b696ab 0x24dc0cd817d07f6 0xebc477487f86fa)) (q (w 0x24ba43fc91b10fe 0x35925dec60b1d96 0x1c2449b819b06fa 0x39c06e88169acb) (w 0x249c757cd1b1ad6 0x3b2e4958ec78a4a 0x182c2e94ecd8ba2 0x3844207892f0df6)))))))) (q (q (q (q (q (q (q (w 0x149449384eb17de 0x379c767c7e3109e 0x68c0ce8d65072a 0x17444958149122e) (w 0x397a6b2cecd1266 0x24cc6b2891b1d9e 0x245c0d1819d1d9a 0x35962e8892b0292)) (q (w 0x24bc766c41917dd 0x1c5c29286fb124e 0x183c76389329d9f 0x24ac6b2893d1d9e) (w 0x397c43f4d658ba2 0x245c6f38149122e 0x359444787eb0292 0x19141a2875690ff))) (q (q (w 0x7243168be89acb 0x341e2e08d0697d3 0x2fa2768c7cf09d1 0x1854487892f16aa) (w 0xdf43b6893d0c36 0x24ca5aac87f0e12 0x21fc7638779177a 0x17444958b550c0e)) (q (w 0x3b1c309893290ff 0x1744495887f121e 0x213c37d85d290ff 0x103c20c8885125e) (w 0x14944938bef1d9e 0x174449581a3033a 0x1f943b145d190fe 0x16543a2487f873e)))) (q (q (q (w 0xfe25aac9370b26 0x67c5f14bbd832a 0x1fac72f4be38346 0xd741894be9911e) (w 0x5fc0c588ef11a2 0x6840cf8ec916fe 0x52448b85d11282 0x2cba189c5251256)) (q (w 0x24cc497894d12ca 0x1c5c30986191876 0x17444a086f9126e 0x243c292892b0e1e) (w 0x52448b8be90626 0x15bc38d8b288627 0x17444a081a1033e 0x3b0a594c149122e))) (q (q (w 0x245c2e889410df2 0x20946494b2f8292 0x1c341898927126e 0x182c487893d125e) (w 0x2cbc30386130c1e 0x2a7c5aa8198965f 0x10dc1b981050a3a 0x9341058e1901ce)) (q (w 0x8d416582d50582 0x72403e870d0462 0x182c487893d125e 0x66c30386130c1e) (w 0x249c1e68149126e 0xdce4998b2f0626 0x24ac1b98be91d9d 0x52448b8933165e))))) (q (q (q (q (w 0x293a597cecb06e7 0xdcc5f4c71109d6 0x2cbe5978313124e 0x1bbc6ba8c57102d) (w 0x39c06e86dd0de6 0xdcc388851d0a36 0x181c5948313124e 0x379c4fd88830e2e)) (q (w 0x1be459788ef073a 0x52448b85d11282 0xc4c4938373086a 0x37403888168293) (w 0x250437c87168627 0x12c400b43738ba2 0x1c5c2fc8cba9653 0x24bc30a86470bf3))) (q (q (w 0x2cbe2e889410df2 0x24ac61dc19516fd 0x249c0a4891b0a4a 0x13bc60d4c939d5e) (w 0x6545eb88171837 0x324c292892b129a 0x249c0a4891b0336 0x123c08f4c939d5e)) (q (w 0x24dc20c8b130bbe 0x24f4597870d0ba2 0x24f459785c10c3e 0xdb470c4b2f9926) (w 0x215c5f14c938e1a 0x1be45f1c7171106 0x24cc30785d11282 0x2f9c40b4cbb965e)))) (q (q (q (w 0x1343868c4717d6 0x24f4315822f046a 0x66c6498a6b1976 0x7240a4891b126e) (w 0x17c75e821497cf 0x3ae2623c19d033e 0x306c0ca810717ae 0x3b3449385251256)) (q (w 0x2f9c0a4891b0336 0x24bc30583728293 0xdce59789330292 0x2f9e2e8871b1281) (w 0x2f9c40884e11885 0x221442785d3081e 0x524497860b06e6 0x250437c8b2f1266))) (q (q (w 0x68c0ce81a10ba2 0x173c32884108293 0x68c0ce80030ba6 0xdce0a489130e02) (w 0xdcc30c8b7f121d 0xbfc064879f100a 0xd8c48d88d10312 0x1c00181a106ae)) (q (w 0x5244898701033a 0x24bc17d8aa3109e 0x1c040ce81a11c22 0xe55181491226) (w 0x244c380881109c2 0x1e0d081a30292 0xdce0a48e851225 0x13860fd84390c01)))))) (q (q (q (q (q (w 0x1a2e8c1c50469 0x185449740078e36 0x1c5a3cfc419127a 0x149449548058c36) (w 0x197c0e98965165f 0x1c2c20c8b070bbe 0x1864499892f0b82 0x181c0a4890f0c26)) (q (w 0x2f9e18c89168cbf 0x106c08180cb1832 0x197c03e84d708ba 0x1f8c30381a1033e) (w 0x1c5c00385251256 0x22140a489130e02 0x121c22e465f800e 0x170403e8b130bbe))) (q (q (w 0x24bc499870b0832 0x181c30a860f121e 0x1cac49b8717100a 0x22140a489130e02) (w 0x1e32f893d000e 0x197e248826f0cd9 0x120c2c8858b0e89 0x24dc2ad85b90b6a)) (q (w 0x246c0be8b2f1833 0x23bc00389411cbe 0x6840cf831901a6 0x25043b78b2e9927) (w 0x67c6498eab000e 0x3662649c1491226 0x1494495876b0f3e 0x1bf400389410e2e)))) (q (q (q (w 0x2b823cfc1491226 0x14f6383855b0a7a 0xbec1a2879f165e 0x1f8c4fd8aa31106) (w 0x25040ce81a11926 0x52448986fd000e 0x2b8625285b88f3f 0x2e52649c3450a79)) (q (w 0x166427687271bb2 0x16e463b8483094a 0x66c0ca8e6f1b3a 0x120e2ad8707126e) (w 0x306263bc3a307ad 0x13644584c1982fe 0x31dc0ae81650b72 0x120c48d8c1911de))) (q (q (w 0x324c17d8aa30fee 0x684292892b0ab6 0x1c4a08505033a 0x245c0a489130dfa) (w 0x3af419c44838f3e 0x52448986fd0c36 0xd5415b8aa88673 0x62c0c988d11162)) (q (w 0xce44878b7f02ba 0x1dbc3b5891b127a 0x1c4a0819d0342 0x120c0a489130dfa) (w 0x182c4994007965e 0xbc41a14339925e 0x1b7436f88908687 0x1e7e0c883fa8907))))) (q (q (q (q (w 0x2f9a3a2c9370e89 0x1162554c0cb01d2 0x2f9e20e8b2f80e6 0x2ca260cc0dd1d0d) (w 0x292428e8a9f09e2 0x306440b80e717ca 0x170421a85fb17ce 0x1c49389370e22)) (q (w 0x244c37e8be29653 0x24cc5f1c60f0292 0x243a65dcb2917cf 0x67c02f807d042a) (w 0x67c5544d9d833a 0x2aa600389270342 0x147427884a50e89 0x116c54f8aa91492))) (q (q (w 0x10d43f587c11b3a 0x3ae26cec007124e 0x174c207845900e6 0x10d460c8d9d10aa) (w 0x24bc30a8be31266 0x249c0d1819d1976 0x52448986fd000e 0x367637e87169977)) (q (w 0x10ec50183b90d1d 0x7e46db832b064a 0x24f2501c0e90e2a 0x129c3484cbb9976) (w 0x13fa70cc6b90d82 0x249c38a84eb029e 0x2ca4497414f800e 0x1c1c0a74b298c32)))) (q (q (q (w 0x244c37e8ec0829f 0x311c07f4e5f8292 0x311e1d788ef02fa 0x244c37e8e5f1bce) (w 0x53c48b8b290292 0x1484255801a9cbf 0x38ec2aa88171afa 0x19c03884eb09fa)) (q (w 0x1c4472f890f0206 0x1c49389370336 0x1bf4623419b8e0e 0x24de30981491226) (w 0x184c49b8ec11635 0x66c4998e21121e 0x1bf40cf814f122e 0x23420a7c1491226))) (q (q (w 0xbec1aa819b9cca 0x1c493819d0342 0x24de0a489130dfa 0x2a6c46883551d25) (w 0x249c0a4891309d6 0x13745e84c47800e 0x5ac0b088b111de 0x244c1aa83d702ba)) (q (w 0x66c00389270292 0x2a8c3fb8c471256 0x246c0038927126e 0x2952458ccbb029e) (w 0x2344551829b02de 0x12142b582fb0d82 0x6843a8874f068a 0x52448986fd033a))))))) (q (q (q (q (q (q (w 0x1bb4194456b8cc2 0x2d5438a892b0ad6 0xe7c47789170b1e 0x1c1c00389270746) (w 0x246c45883951976 0x13dc48b456b829e 0x246c458856b073e 0x53e0038927029e)) (q (w 0x249c27bc4eb1431 0x37440b856b800e 0x249c383814f01ce 0x1bf42fc414f800e) (w 0x249a2fcc1491226 0x15aa458c0071a36 0x39c06e88170e0e 0x15ae00389271162))) (q (q (w 0x15ac4998be31279 0x127c400842c8ad7 0x338c2fa85f310c2 0x24cc10985d308fe) (w 0x188c487892f0bf2 0x213c42b862f0c52 0x223c44288830f82 0x674002819f0e2e)) (q (w 0x244c37e80070346 0x1a4c0a786070292 0xce2002c9410ad6 0x2aa42758d1b1c22) (w 0x1bf400389270e2e 0x1f8c44281491226 0x1c49384eb0006 0x19ba002c0050007)))) (q (q (q (w 0x280c5f3414f891e 0x1c493876d127a 0xc4a041a3800a 0x191c2fc40038346) (w 0x3a471941a3925e 0x38ec2aa87450673 0x249c275871509fa 0xc922b5c707000e)) (q (w 0x18bc3b945f987ce 0x1d162b580050b36 0x1dc449e86070345 0x18845f341a3800a) (w 0x24f42b589410346 0x143a2892b0ee2 0x39c18940038006 0x1c4938101020e))) (q (q (w 0xef20d1c195000b 0x27ec477807d1552 0x29d451d87d7075e 0xc48b819d033e) (w 0x23ba189c1491226 0xc641d780cb1bea 0x6840cf89fb1bce 0x5120cfc003122e)) (q (w 0x32c0958579075e 0x5f408188d111de 0x1403e815d0312 0xc4c0cf87d705f6) (w 0xc48b81a31256 0x244c37e819d0342 0x66c4a040038292 0x2a8c17d837306aa))))) (q (q (q (q (w 0x6740d08aa90fc6 0x244c37e8007124e 0xc48d8e210292 0x184c59489328007) (w 0x16001890f0c0e 0x17c3f58aa90205 0x1c5c44787c119de 0x244c37e8003121e)) (q (w 0x16fa001c0050292 0x182c60b4005880a 0x5263058c06800f 0x37620cdc60b1a11) (w 0x1c146a8419d8e16 0x68638a8de0833f 0x39c20d1c7091509 0x184464443138c4a))) (q (q (w 0x15ae38188de86e7 0x336a2dfc0191835 0x1bfc686469d8d3a 0x1dce38a8db68e8b) (w 0x2ed2400c70115d9 0x18d464c48178016 0x23460b78b329163 0x35ea46fc6d714d1)) (q (w 0x1c3c72d48ef82d2 0x244e3078d9a921f 0x224a48bc6fd1899 0x1b8463d48938e06) (w 0x249e3848d529237 0x3082495c6ff1a21 0x18345a6492f8c1a 0x24de37f8bb09267)))) (q (q (q (w 0x1cb213cc25104f1 0x2d3c6e9472d8e62 0x17fc37186028e63 0x180e17788dc8bff) (w 0x205a46ec60d1919 0x1bf4545406b80d6 0x24de23c8936902f 0x1f8213cc6ff04f1)) (q (w 0x1c3c39847e18e02 0x184c30c89d88e63 0x6d438185d2927b 0x1bac06049418b7a) (w 0x3063a9875519f6 0x2a4a501c01b1aa9 0x295638385690a06 0x1d5432fc65f0281))) (q (q (w 0x2dc67887de94d3 0xbfc17d82770662 0x1e4c58d83190426 0x78c17087eb0f82) (w 0x94c17d47df8006 0x1f043c987df0426 0x84a3efc1e305c2 0x183467982850f2a)) (q (w 0x1e123cac8dd03c6 0xc640158cf1016e 0x213c4fd82ff0ba6 0x1c0c3dd87b91546) (w 0x16f418880bf05c2 0xc0f1860d036a 0x1e4c52687de950b 0x1f7e18880bf05c2)))))) (q (q (q (q (q (w 0x173c012847f0821 0x8543ef88550ba6 0x1c0c3e58807150a 0x1e542de81e30c1a) (w 0x237431b81b505c2 0x139c36a47958006 0x200c20844e78e4a 0x1c9623f86d5902a)) (q (w 0x1e5439284e719c9 0x174c2e7847f04aa 0x2fc38187df10aa 0x237431b8d450622) (w 0x17d410a80410426 0xc2de81e30c1a 0x139e0dd82fe8083 0x1c0c17f8e310ba5))) (q (q (w 0x200e53885f28e4b 0x254213bc27b04ee 0x201e4bf89cf11ba 0x1d5242ac9dd1a31) (w 0x16e2526c663070e 0x1dc426b855d031e 0x19c0fb823094e3 0x33c1748318950b)) (q (w 0x2a4e06e81009517 0x334a554c70f1b95 0x1402576ceb50de6 0x119423884070ada) (w 0x2cce0f9822c9653 0x2d8258ccb190125 0x26fc4bf8b4d8df2 0x26344eb8e8301b6)))) (q (q (q (w 0x15041a2837d1c3e 0xbbc3018c6b0612 0x2404496870f0026 0x2d565768b7f02fa) (w 0x228e2e988a30ecd 0x2b8c4e78ab113a9 0x29ac303840f15a6 0x2f40d686fb09fe)) (q (w 0xc144e686f305da 0x274c3878e090612 0x26fc2c18057125a 0x5f448083af01ce) (w 0x40c072897f16fe 0x2bb45aa886b00ce 0x4b457189d49563 0x275c11681c9139a))) (q (q (w 0x574558837d07d2 0x5f4480818911c6 0x39c4df805716fe 0x19c08180e512fe) (w 0x4b65768b5510d6 0x41a558cdc31bc5 0x8ca112c3e9044a 0x137a5aac22500fa)) (q (w 0x2ccc12644df8886 0x2ca4239806714d6 0x6a437982ef1a5a 0xde41be836d06f6) (w 0x2bb438783050616 0x2ca62058b289667 0xa4c0fa8b3f09bd 0x34b4239846d049a))))) (q (q (q (q (w 0xfb459484ef01ba 0x2bb4387837d06da 0x86c0e181c9034a 0x41c0c884f5043e) (w 0x2ccc10e810300ae 0x37cc5f78c3e8437 0x5f402b821b0612 0x1c3c10e81070206)) (q (w 0x12fc50d421b9666 0x27244e589c31182 0x319c0c885251382 0x191c5d78870843b) (w 0x14944e488c1097e 0x2b4c303821c843f 0x34b42398a6b017a 0x295c2a082ed025a))) (q (q (w 0x62410d81c915c6 0x40c0738dc502fa 0x1bcc27f840700ce 0x694576830905de) (w 0x287205ec70f1666 0x230425f8675075e 0x27dc4e488ff1386 0x15d41f78ad30a4a)) (q (w 0x19b407380bd0ea2 0x5740c8817d0206 0x15046e2806715c6 0x38ec27f8a57080e) (w 0x2ea437686f305de 0x4b4576870f0612 0x2ccc0e181c9034a 0x19cc14c40bd8436)))) (q (q (q (w 0x271c4e5824d043e 0x272a10ec5251382 0x87429288e10a92 0x4b4073805115c6) (w 0xdb40e181ad034a 0x7241be822506f6 0x41c1f081910c0e 0x2f45aa82290206)) (q (w 0x87210fcb330436 0x34b4571846d014a 0x2ca42a084ef01ba 0x5f41f0821f18d6) (w 0x8a408381030322 0xdec1128b550c0e 0x86c05e837d06da 0x6940d681c90386))) (q (q (w 0x1c3c576812d1666 0x4b617085a2817b 0x5c008801b10f9 0x2b842da421b9192) (w 0x87e2b18756843b 0x1a8a112c3bb0649 0x35a114c2750502 0x137e18b83150086)) (q (w 0x168e02b805b0a39 0x21c6025804f0a39 0x27e450eca230e2d 0x163c0768d7c95a7) (w 0x29f2570c019001a 0x174c2e7847f0c96 0x10d45d54b298006 0x34c18d4b338e22)))))))))) (q (q (q (w 0x106c6d34b3f875e 0x1c842bd876096ab 0x2ec61d1878c96c3 0xc2bd858114f9) (w 0x227c3ff83d4976b 0x2f9e58082af17c7 0x2e72048c0030121 0xc5dd4b9d8006)) (q (w 0x1dee001877a9777 0x1e1a004c0030011 0xc3bf47878006 0x1e1600187848eff) (w 0x1f323e5c0030f95 0xc3e347cd8006 0x1e0e00187828f8f 0x8e23e1c0030f85))) (w 0xc6a042398006 0x29f60018a7c982f 0xdaa15dc0030575 0x36b8006)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,35),(2,222108194734179),(3,1612345298226036774),(4,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(23,515044718053547161499015979150),(32,59488956659663841706005026728650768388),(53,1040456870329131143),(66,544759511306622051278887469189),(72,389300641935207681905832873525591345864708),(73,14020088513050473963580),(74,370272078236985594391291418254612587675654),(76,38884340957047103400135936313234882695),(85,1720442134375030846),(94,123158255804585),(95,1491011),(96,77380587606841782139584693),(121,999917328669073543),(132,67),(133,1135024764445753439),(136,3189390417520020448685580660267959151621275666),(140,9224371956933029240979),(141,12953297046),(143,1876188),(146,9445872513900143747292),(147,66498963579883554308505740),(150,4612122903329062166566),(155,887309742778679428),(162,232751467765222564116929134614),(164,1612349146651205670),(167,1135039063399309484),(205,1612345298225651719),(206,15369732306),(207,9445872508951535780027),(208,118210789040263),(209,9335178524913699397813),(222,10773132750418941878276),(223,10773348923201055662084),(224,10773348927599370608644),(233,810742502202318980),(234,1026915284316102788),(235,1026919682362613892),(236,1026919682631049348),(245,10846928735012546469894),(246,10847144907794660253702),(247,10847144912193109417990),(258,819750800968704134),(259,1035927981531660455),(260,1035923583082487942),(261,1035927981531652230),(269,981897982155816976),(270,1153045214430617760),(271,76473782561670216627486877),(274,869295344537821334),(276,13577312602188096593959),(284,1806001728584532012),(302,130870204740245898366582796),(315,886458763716739078921877053478),(316,114861087508177387602190381),(321,1396146124410445839),(323,128452426897000134244352014),(325,8855301951524280041616),(330,549707643026093256057979797638),(349,277330607695589446404865884176),(378,837769598330101906),(380,1387141674136010772),(384,37783101322570959992520752),(386,12617949348),(391,1107989974220185750),(393,1085494515534733448),(400,968374535937245319),(402,104465886920854),(406,210015110283326),(411,126035017979635242799349786),(412,1108003719927685303),(415,113945870671143168243367972),(416,67103094659984316997820566),(417,75564874335441879613825181),(435,117268165960611931365933084),(437,307041168527758110209454997532),(439,633898146528692003996467200157),(441,13208377720165559099433),(443,9335106447525364908189),(450,3481969),(455,9298023808193998979227),(456,8892402629997261234352),(475,8633945526239057166495),(478,106113543618696),(481,549703412597448901392638066830),(482,105565935550622),(484,1035950524204638342),(489,279805582186631672750512930848),(492,14130498728526183006240),(507,77378373754336014173986961),(510,7932955736241568268438),(511,118209782030471),(515,887298196832829572),(516,896305396087570564),(517,950348591616016516),(518,124804368744580),(520,178125984538628),(523,1044949476517675141),(532,108202698242201285713911815),(534,1468220762757849094),(542,122060220784775),(545,1035945575865442438),(552,135252212596871),(559,4280113035199211888657),(560,15053020595190753755202),(562,923326993851793540),(565,932334193106534532),(568,986377388634980484),(570,119860593524899),(577,1103508366972870824),(582,108313439240333),(587,13208337187768711651407),(623,767606847874518221259964399634),(624,9076843046387410346119),(627,93091568209844249846513669),(628,1801489334743490578),(634,12953297032),(635,16376324229),(637,1802436),(641,16846323932),(654,122060220711062),(657,123709488226454),(663,126941712488478997090025498),(669,16376357019),(670,140754468741308),(693,107598382910851808959569961),(696,980563968031295383031058628674),(698,117658348167263),(721,122060220457095),(726,12282232967),(727,16980345047),(735,12148080787),(737,15436906723),(744,8560081978854747472005),(749,4280140078241144389670),(753,1062977070777794724),(756,3456759802112509794809503356636015011421011972),(764,9482495749231247368342),(767,1071984270166769830),(769,125906229469331),(810,13429734148748914294828),(811,13429788193594314162220),(812,13429788191944442740780),(815,72544293960510362747142301),(819,76473561146694288360972484),(822,1080994217999302828),(823,1135039063399170220),(824,1135037413527748780),(833,13503521126143398363182),(838,131957436235982),(839,131957436039342),(840,131407076245678),(846,37480722203630075017445425),(869,210013029818430),(874,32039854985043497856811012),(914,257522057164172478927826354196),(918,1022576255403432186992226877477),(920,120958427218088),(925,1711436585126035516),(926,2535603289261842429467073706270749),(930,14020088513049668231213),(938,1153060608667254972),(940,1098984424098644125),(948,1720506457483100222),(953,118210789040294),(955,210021687205950),(957,1751936540138848260),(958,3481897),(959,1787965337157812228),(960,1153027620096827559),(961,1751958533056086060),(962,1823994134176776196),(963,1842008532686258180),(964,609140252437304072374580404374),(965,563013732075798588),(966,1544786353395785750),(967,35063018228438044953411632),(968,8302039248048467902494),(969,3547445),(970,886396201694690895436865437737),(971,3318031),(972,3547409),(974,3219733),(975,1153027620096835729),(976,3252503),(978,3350807),(980,11363716799950899027988),(981,3547423),(983,3252517),(986,3252519),(990,3449129),(991,869299192425062449),(992,3547433),(993,1769972931565568044),(994,14352044320389790793794),(995,1783483730447679532),(996,14499618272979467206722),(997,1819512527466643500),(998,1842030525603495980),(999,14794766178158820032578),(1000,14942340130748496445506),(1001,170428262178854),(1004,35061247115800046077214740),(1005,3449141),(1007,4828598639107266825844091419660092787478790153),(1008,4612122919272450531357),(1010,3137847),(1012,7220847341088565082198787138027581),(1013,3547447),(1014,126035018123768025208995866),(1015,1711436585663029340),(1023,3547457),(1024,1711436584387518493),(1025,886458763938104537795170590758),(1026,206715971575849),(1027,886434589627921210525738639456),(1029,3252569),(1032,15385134060406556999730),(1033,129202415255684),(1034,14610298737421724516418),(1035,468407350286786580),(1036,80273342496875),(1037,756685010740740136),(1040,1026900988382969956),(1041,1008928926910234782),(1042,1053968221987332231),(1043,140754468831452),(1044,132506252263593),(1045,123709487833223),(1046,4612208493164942073885),(1048,864771401797632064),(1049,1134987379439861884),(1050,1080944183911415920),(1053,12950091770787864870978),(1054,963850593599782998),(1059,3514721),(1060,819735405523927094),(1061,1035908187637710950),(1062,114362498449541),(1063,3416421),(1064,4612194980714980483113),(1065,1605725),(1066,1026940575633997924),(1067,3383655),(1068,3449191),(1069,3481959),(1077,1008886589873487968),(1080,122060220211335),(1082,89464680070542517336350758),(1083,810728206269186100),(1085,15237560107816880586802),(1086,657604719426961424),(1087,1400686561704026167),(1088,8634116662475879710870),(1091,3121529),(1092,14429905059),(1096,8486470663287281696936),(1097,881506399244266231986032812052),(1099,37783211921949166198513696),(1100,864791743903596608),(1104,3137845),(1105,2353031892268034546526051921018916),(1112,307042076661112988414421516332),(1113,114856402354971225879380028),(1117,8855301925678172479529),(1118,1876183),(1119,4280113035200017334304),(1128,37783433390982034291671069),(1134,13208364209366676987945),(1135,16577429685),(1143,495449289687171103),(1149,11342708886),(1150,711649014467035166),(1159,141304224317621),(1161,14095005887903308455991),(1163,3837215530447645442077),(1165,14094443002827449352254),(1167,1013431976714305617),(1168,126034354072493372836585513),(1170,4280113035199211896863),(1171,5192923331761462141452026243301538),(1173,940942028867007175288410374204),(1175,33249260523596730044178473),(1177,287233222680611878381157646344),(1179,114861087508177387602452557),(1182,126459138875433),(1184,107598235332395619655786537),(1190,132506655137927),(1202,132506520920197),(1212,1108007568822427798),(1213,139103321735302),(1222,1099003665552130198),(1223,1134992872366907445),(1233,132506520920200),(1235,9003038028203050729609),(1236,1612420614974136387),(1237,1085493419378278533),(1239,887309742778802308),(1241,11437373174605322534943),(1242,1071984270166909094),(1244,8560329705973257527462),(1245,810740302977540228),(1246,8560329705973257527465),(1274,11806208974138932191261),(1275,123159665098806),(1276,1720443783440949279),(1277,3383607),(1278,1720443783642275871),(1279,3416445),(1280,14056855885013754445856),(1281,8634058124478226407589),(1282,1720442135448969278),(1283,1396183508611162134),(1284,14094708639879789994006),(1285,1396149973036736534),(1286,11437373172956055117855),(1287,3383679),(1288,3137917),(1289,1396151622304153638),(1290,1720439384924758047),(1291,83021986971678),(1292,16376283269),(1293,309520072839546484622080311376),(1294,25703645288),(1295,123705729663112),(1296,13208364209916567396422),(1297,3137913),(1298,309521886338974364513270726688),(1299,936835043887792261),(1300,106113677393950),(1301,675614717339238430),(1302,1153054010859307228),(1303,309514329740872984489537830943),(1304,176479804309566),(1305,13577312605488175251504),(1306,25233784931),(1307,7932847631706153353351),(1308,2548021),(1309,2287643992259098345492),(1310,1049444273005002792),(1311,76473561187228334476247236),(1312,9003074083391570215081),(1313,197370525368382),(1314,9076843046387410722982),(1315,2629941),(1316,127008023134358),(1317,210015110414430),(1318,9445872508950931742893),(1319,1108009217821393055),(1320,134155519803597),(1321,210015110414398),(1322,140754468380829),(1323,14765670581),(1324,8818588628804915822788),(1325,1720442134173589559),(1326,1720443783441031223),(1327,3137857),(1328,1026943867390058592),(1329,4612077867332318527519),(1330,869283249371987996),(1331,2629943),(1332,633901773527669423098173849757),(1333,8633945523490613698722),(1334,1843405),(1335,9445818439364976648352),(1336,132506252222621),(1337,1153054010859290784),(1338,1387138925356941332),(1339,210014103388211),(1340,1153060608666992819),(1341,1657386792192180272),(1342,262470492037476332793191841836),(1343,134153036538003),(1344,9445818439365111021737),(1345,968383332164452484),(1346,1044935730206638215),(1347,9445872513898734166197),(1348,9445872513900344999997),(1349,1396163716931960851),(1350,16376365271),(1351,855784545856962695),(1352,562997785868541983),(1353,14429716627),(1354,87421711728776),(1355,1720437186975481918),(1356,16980345042),(1357,16980263069),(1358,756693258620698654),(1359,127557107761288),(1360,1053947328648847525),(1361,3416373),(1362,139100503318685),(1363,4058707070319363227680),(1364,1026920232789540996),(1365,810736450055700532),(1366,963858837386477632),(1367,1860048775423967294),(1368,2535588436701712375976671587041316),(1369,88521222914078),(1370,127554691555464),(1371,3449209),(1372,3088705),(1373,35062685984358542472372253),(1374,35063018201395003960590353),(1375,9445872513900143747260),(1376,123705595445384),(1377,1013428126947205270),(1378,210013029883966),(1379,116010759012502),(1380,210013029646387),(1381,8302039255747332260001),(1382,1153045213624926301),(1383,4169428083102393548848),(1384,860291444891771038),(1385,4612208493165076209695),(1386,4280153589040026353712),(1387,131407076188334),(1388,77380144857964063808397509),(1389,77379886544987041975279776),(1390,9445872513899808129203),(1391,118207634505758),(1392,1040455223410417811),(1393,1085473624411127944),(1394,2398346975799809458208),(1395,37783433305389451108974621),(1396,103366240837765),(1397,11806353092075787296797),(1398,12148088965),(1399,1679517),(1400,10738647185),(1401,1711436585662906428),(1402,106389051217826614903808017),(1403,1711436585663037500),(1404,14020520895449146540148),(1405,134155788238981),(1406,37783433390988083551780924),(1407,1860055372090761247),(1408,114852565098911132782436397),(1409,981890832444645522),(1410,1396151622304178198),(1411,127558718603428),(1412,13540387581146570522690),(1413,2271904730338006202848682145497134),(1414,1441205211434975263),(1415,4501428926438655279142),(1416,14020592970635370512500),(1417,5111771407403575510474127448834244),(1418,9335106447525834768546),(1419,11363716799950899028004),(1420,63145550647122476797166260155119534116),(1421,1396149973036736550),(1422,1044949475913769093),(1423,89464348029142593159110694),(1424,89464680070535919931039782),(1425,76171218997795045942567068),(1426,1711436585663037532),(1427,1396151622304178214),(1428,32519705027659348935003224510071125509804759826468),(1429,4612122897831168360479),(1430,13577312604388730921008),(1431,127556637982853),(1432,8855464076159572877366),(1433,127008694296791),(1434,287221736446443471758726299680),(1435,287221736446443471758726266900),(1436,5192920853161189796119410466488524),(1437,1612350795918647366),(1438,7748821340808228381947603509018673),(1439,1396163716931960863),(1440,114852565098911131373248581),(1441,1098981675453816996),(1442,129204898652212),(1443,70730683680981960566825122),(1444,107598936367221066481573956),(1445,8633945525140149616802),(1446,4612100397425888780319),(1447,134152566751405),(1448,1860038327513047062),(1449,1098981675319459891),(1450,114362498031749),(1451,9224227824150620070042),(1452,11437373174605322436639),(1453,1396146124611698710),(1454,16376283229),(1455,1044961022799282309),(1456,210014103625815),(1457,14020088509750529458227),(1458,15369732229),(1459,9224480056518695641235),(1460,7748434239113395355795),(1461,824246153520529555),(1462,113260906021007),(1463,8892267485169968095374),(1464,139102315258013),(1465,8117553784115428581533),(1466,87421241925768),(1467,11437274089915827929119),(1468,114852565098911132782731356),(1469,135254830145686),(1470,114852565098911132782338093),(1471,1384608),(1472,11806208974137992675345),(1473,7084252354570109820981),(1474,76171329511625752231428252),(1475,37783101313563761341874224),(1476,9003056068993060806820),(1477,1802309),(1478,16376324292),(1479,1720442134173589535),(1480,1720442133703827487),(1481,107598678076773038303895588),(1482,633901773896676373164203933900),(1483,13577312602189640368176),(1484,1153060608935756001),(1485,1720442135448969310),(1486,2150128559605231334346751075393563),(1487,1153045213624926303),(1488,3121509),(1489,13171538285660035973180),(1490,9076811512392852299974),(1491,42540407589468783513700220804445634732),(1492,134153036554421),(1493,1108009218089869510),(1494,118210789040275),(1495,126035128867289459990429732),(1496,12654889808667544379414),(1497,869298644079460476),(1498,262472003526792244406432153644),(1499,12147204133),(1500,131957435981998),(1501,33551491928950896100589612),(1502,1153045212618539184),(1503,1098977826827403397),(1504,15100797078),(1505,91819959566471),(1506,1720443782971187231),(1507,13208377720715449483334),(1508,13208422760010325221446),(1509,1153045214430601376),(1510,1153060607928934560),(1511,633898146528692006745246269599),(1512,9445746393866908729503),(1513,9445818456958974943392),(1514,9445746396066401747101),(1515,1310853),(1516,9445602264932722991264),(1517,633898146528692006746655572128),(1518,1040435979809603759),(1519,1441187618913443888),(1520,77380476926381189179605116),(1521,1715907196317302832),(1522,9076843046387410083975),(1523,309521886338996882511407579181),(1524,127008694263967),(1525,15235195044),(1526,8781690634858913120422),(1527,14430011573),(1528,1013430327111630998),(1529,633898146528692003997742284960),(1530,131956697014313),(1531,9445818439364506919072),(1532,609140252437344605872013459606),(1533,37783211921961261162004511),(1534,9298023808193663434908),(1535,125906229543045),(1536,1153045214563803169),(1537,1108016912255041711),(1538,1107986125795221654),(1539,13208364209916567396390),(1540,1044962121102721159),(1541,963870386419851397),(1542,100615380787239),(1543,1080943079768596521),(1544,1107986125593821247),(1545,9445602261084432236694),(1546,8117414159882596360325),(1547,63472786966907651102848931733105393708),(1548,15503909011),(1550,1085494518890414216),(1551,633896030576466281221019943071),(1553,1153045214430232671),(1554,9335106449725394895010),(1555,1135011022027219100),(1556,9076870068535266418886),(1557,945860547475350514149565907006),(1558,134154512572549),(1559,12282232991),(1560,1085494518889906311),(1561,1720443782971269151),(1562,9297978754048064987190),(1563,9297978755151536250903),(1564,140754468823260),(1565,15101075625),(1566,8486322015906839584791),(1567,7896021713497137275014),(1568,1720443782971244575),(1569,14094467253),(1570,1396163716932083743),(1572,16376283205),(1573,4280113035200151650336),(1575,4280113035200017203231),(1576,1085491218543353992),(1577,1080990366486618164),(1578,8560113498003617153156),(1579,1098977826827477125),(1580,1098978926540431493),(1581,1080989266974941236),(1582,1080989267109158966),(1583,1135039062794535017),(1584,131956831232101),(1585,810733703222796349),(1586,63777589254200074196631684),(1587,16913301621),(1588,950367834143244420),(1589,990891434696556676),(1590,15302295669),(1591,824251100920053800),(1592,824257697989820468),(1593,11806208971390018904093),(1594,210022760923198),(1595,1441187618913255455),(1596,134155184259141),(1598,1950157049103310870),(1599,1071983720075550886),(1600,107600485893721058859302980),(1601,1080994217999302821),(1602,141303352131649),(1603,134153036587189),(1605,210013231210558),(1607,11806425149670160670752),(1608,1657386792460812336),(1609,140754468741181),(1610,968371787091099795),(1611,968373436358566035),(1613,1396149973036482579),(1614,9445872510600199241915),(1615,62871780364728738858016908),(1616,1026918033095172228),(1617,115461677146725808306569278),(1618,108202698242201285109932073),(1619,1720435537305067551),(1620,8302025739450421870751),(1621,945879890841817137430963666999),(1622,16980263117),(1623,9076622340864584368191),(1624,981897982156210240),(1625,1396183508611162150),(1626,11437229051169969717255),(1627,1720442134173540383),(1628,1657386792460812368),(1630,968383331761438748),(1631,122060220391559),(1632,15101075592),(1633,107599010140684363347304516),(1634,13135216812939207835715),(1635,1711506404651393084),(1636,1711436585461653564),(1637,14765711541),(1638,968387732626989206),(1639,14020088509750529450013),(1640,127557308579973),(1641,14094344325),(1642,1711436585461653596),(1643,210014908588079),(1644,9076766473646994022559),(1646,10921215642751927107592),(1647,1720545485649223727),(1648,127008492937426),(1651,2804215866271247515654),(1652,13134604256868827963428),(1653,13208337187766832357414),(1654,11437229051170506792998),(1656,13208337187768711176199),(1658,139101174423733),(1659,107598678076773038438522948),(1660,107598678058756989990314020),(1662,1071984270166999255),(1663,25636462686),(1664,210014103691358),(1665,210013029646395),(1666,210013029670971),(1667,9076870068535266418903),(1669,9445872513900345000045),(1671,1441220604597854240),(1673,108312969494662),(1674,76473450488747290592059524),(1675,89464347758918367367462917),(1677,15503909014),(1678,968378385771700374),(1679,134155184300228),(1680,210019539697758),(1681,122060220710935),(1682,118207567093831),(1683,107600485893723258083909700),(1684,118203875909655),(1685,210014103388219),(1686,9298258014618626179228),(1687,8892344050210917433480),(1688,9076653868811560337447),(1689,70730204196258027511496836),(1690,15053047628335000698926),(1691,74357830281905344559374511),(1692,981902380337037398),(1693,118211594346631),(1694,1950094376940568608),(1695,4501428928088392564768),(1697,1891547581784752160),(1699,15503966423),(1700,1044962121573073032),(1701,122060220317767),(1702,122060219670551),(1703,1085494518219407496),(1707,2941239),(1708,14942340134597927993410),(1709,9076883579334148350118),(1710,8228216242957416915008),(1711,11806208975238779363357),(1712,8892384591956164354210),(1713,134153036538019),(1714,9335178535359059173437),(1715,1080983771162443888),(1716,19647332235249081641074710),(1717,14429888645),(1718,127008492937366),(1719,1108003719927685279),(1720,1044949476047986823),(1721,1085495066833854597),(1722,609136625549358428175966994566),(1723,1085495066833854599),(1724,127557309087877),(1726,8523395679379461947524),(1727,9076838516396282683542),(1728,1468220762757849127),(1729,11437445232199360462895),(1730,11437445226701466550279),(1731,7674638256168252850309),(1732,114852565098911132446892085),(1733,108313439436965),(1734,1153045214564835488),(1735,1153045213557817503),(1736,16376365275),(1737,139103322169525),(1738,756692158707171368),(1739,76473782561672966145056988),(1740,16980385988),(1742,25233784885),(1743,7708197100478707247403394881036341),(1744,14429905056),(1745,13154820275),(1746,15100993695),(1748,9297915703655429546024),(1749,7932856639454627004456),(1750,1108007568553951415),(1751,1080989266169634856),(1752,855784546259615879),(1753,76473450475217251263070368),(1754,10738606213),(1756,7342560826347343609896),(1757,950348591616041092),(1758,14093821435703349223455),(1759,118208238518407),(1760,14429520007),(1762,1310855),(1763,1157533419083047045),(1764,9003056068991047344292),(1766,12617949362),(1767,9003074085041173471396),(1768,135254360244374),(1770,1035923583082487959),(1771,1720442135448895567),(1772,134155788320978),(1773,69520245214845237038596230),(1774,1153060608667295932),(1775,9445818463007429894320),(1778,1153054010859307168),(1780,1802373),(1781,3088695),(1782,1396151622304153622),(1783,134153036537990),(1784,11342708869),(1785,1098986623591686278),(1786,12953313430),(1787,9076870068535266394319),(1788,16577691858),(1789,999920077985431702),(1790,12148162724),(1791,4280131071041755430980),(1792,62129655554115),(1793,1013431976714305681),(1794,35062685984354692638171165),(1795,1876115),(1796,125906699329705),(1797,1040449725517054102),(1798,1228933),(1799,27918237800),(1800,1876178),(1801,23958814824),(1802,131957436039345),(1803,70126147096801536703266948),(1804,77380144848956866029813934),(1805,14020556910502270107708),(1806,9445872506202152771741),(1807,134153371984027),(1808,1384598),(1809,14899929271),(1810,9003074085041039106244),(1811,77380587633871626241056925),(1812,1139548160517439645),(1813,127558852845732),(1814,16980386002),(1815,16979828869),(1817,1108003719927685270),(1818,15101075606),(1819,10671538321),(1820,92919404085393),(1821,16376283341),(1822,1085495068646211720),(1823,11806208975237504303121),(1824,134152566751293),(1825,37783211921949165862780957),(1826,15101173956),(1827,1108007568553951367),(1828,11806353092075787255839),(1829,131957436178606),(1830,139103322128580),(1831,76473561187228334476247204),(1832,9076766473646993891463),(1833,9445746397716004724893),(1834,1099008067021611234),(1835,10671423623),(1836,11363757332347545362452),(1838,93091568047714663261249556),(1840,15369732311),(1841,16980304077),(1842,16980304029),(1843,1044953324808372359),(1844,1396146124410314774),(1845,10738647175),(1846,10738720903),(1847,1139534415682830529),(1849,1013431976714674336),(1850,1040435979809603750),(1851,27649802344),(1852,24093032552),(1853,16376365203),(1854,1044962121103302852),(1855,11474424316780132057138),(1856,111225344864159681416273961),(1857,118209647952019),(1860,2150158270771006118244576951369762),(1861,9445818463007429746864),(1862,127558718456006),(1863,132506520838351),(1864,1044962121103302792),(1866,680116117272256567),(1867,8560329682331811217544),(1868,887308094182588581),(1869,711647912471830561),(1870,1396180210076278806),(1871,1053966022494265479),(1872,87421711614087),(1873,16577609924),(1874,122060220711095),(1875,231979223440663917566649080893901694027242964015792132),(1876,126035128903311656718057517),(1878,10067443745),(1880,15100797064),(1881,14429905032),(1882,99517749076101),(1883,1108003719927611575),(1885,37783211975992361860980765),(1886,19932282984),(1887,12282405028),(1888,20871807080),(1890,134154580041892),(1896,262470492332655769768214151186)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2690459,get4 s2690459 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2690459 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a2260dc00319cd 0xc7534c218006 0x13ac20c8e4c8007 0x198c01c81d8988f) (w 0x1aec11a845d0cb6 0x39944734c4d8c5e 0x322620d845898f7 0x1b0c5648169166d)) (q (w 0x32361d185790eca 0x1ede3c287b703d9 0x2dc06882810bda 0x27ec2bc8b51164e) (w 0x32ee2d789f69933 0x336e4c0860b1305 0x2ad422e841b18a9 0x662671c07d0206))) (q (q (w 0x2dfc03e8c4d05aa 0x338c4fb89891cca 0x19cc2cd84b90d32 0x37a462a46998c0e) (w 0x32ec03e8103156a 0x166c34c85a50a82 0x1f475946998c0e 0x326434c898b1396)) (q (w 0xf3408487170a4a 0xcb43b3814305ee 0x8342bc87650d86 0x1fe455b87f50052) (w 0x32341eb87fd108e 0xbea34cc1690746 0x1d9436186990fb6 0x350c1d185791592)))) (q (q (q (w 0x208a34cc3a302d2 0x1ff629087db8956 0x13ac3838b7b09fa 0x253c4a380e90e2a) (w 0x257438b85251932 0x3136084859b0286 0x13ac28f87db09f9 0x38ac4e147db8e2a)) (q (w 0x1f6c2904c999382 0x1c1c64c871509d6 0x1f6e2cd8c9901d2 0x32ee4fb88bd1301) (w 0x166c65d86070fb5 0x1f6c70889e08fb7 0x84458d8c9909d6 0x1c5c29286070c26))) (q (q (w 0x341a108c1b5035a 0x84462647db8c3e 0x1b0c19687670286 0x27ec1d185790eca) (w 0xa43fc8ab70fea 0xf5c3fb8aa305f6 0x1b0c56481690d32 0x32341d185790eca)) (q (w 0x1a663c287ca8423 0x21a2405c80b1029 0x253a434c6830efe 0x22aa626c9c1036a) (w 0xe8c1088c8d9a7a 0x11fc32b421182d2 0x1c0c2de89410b9e 0x97c35d4657836a))))) (q (q (q (q (w 0x1e143d84c9984d2 0x1e9c08847b1837e 0x4463c2877f0f96 0x7ae3e387b503d5) (w 0x6c008801710d5 0x3bc28f47a793a6 0xbfa65dc4f30e2a 0x121422a4ce3836a)) (q (w 0x2b763768adc99cb 0x17f2673c1950b71 0x33be37886e70c4e 0x3fa5a3c1a7168d) (w 0x28da679c0e710e2 0x168e07385a310e2 0x1bcc37280e90651 0x1f1441b854c99f7))) (q (q (w 0xbf401487b0906f 0x126434f47b185f6 0x220c507867b0ec2 0xe32683c88b070a) (w 0x1a0a122c23b048a 0x9bc046438d84f6 0xc5c53389f49a13 0x1c4c6bf4a67873a)) (q (w 0x344638785009a1b 0x34664f682d312b1 0x1ada69ec6150c32 0x350631e863f09ae) (w 0x18f432187050ea1 0x1c2c30f8e549a87 0x346a6a2c6410c7a 0x1fac18b8d518196)))) (q (q (q (w 0x1bf41708717111e 0xeec2cb8d469aa7 0x261a6aac47308de 0x149469c8d551aa6) (w 0x11a423787a7072a 0x1c1c3a84d5388e6 0x351a6aac63d0c86 0x1c5c4418a0f0eee)) (q (w 0x23a23bbc6fd072a 0x15744ff873906c6 0x31042da88a50a82 0xeec48485990e36) (w 0x271c1ca847308de 0x17f422586049af7 0x24240ed80cb143e 0x1fac5068b1b062e))) (q (q (w 0x261c1708717111e 0x1b5c3bb89c71af6 0x1bf41ca86410c7e 0x35fe06581008eef) (w 0x1c5c44787eb062e 0x35ec4c38d9b85c2 0x35ee37e83950a0a 0x91c17a8ae10795)) (q (w 0xc7468d42f58496 0x1c4427586f505ea 0x190c3bb8d7b1a72 0x1904239846f08d2) (w 0x27c41f18d5305ee 0xbd61f283df1aaa 0x34f418ecd4513b9 0x32c07e42f585ea)))))) (q (q (q (q (q (w 0x17c170831707cb 0xeec62089088eef 0x1c3c6e28dee95c3 0x35161ef83e31a7b) (w 0x1d4217ac2f512e2 0x354e31e86430e12 0xb846bdcec1062d 0xf8c6e24da7930e)) (q (w 0x183c37e8d9a9b6f 0x36c0804dc393ca 0x27b46e189871b97 0xbd41f1839505a6) (w 0x36dc4098d4512e2 0x374e02f81069b87 0x2c6c3f3877d042e 0x184c6e5898703c6))) (q (q (w 0x36dc4098dc312b2 0x27941f183950536 0xbd66a2897105ea 0x351606d80e51025) (w 0xbd61f18bd705e9 0x34626dbc1e31635 0x281268cc60f0c26 0x2adc38b4dc38e36)) (q (w 0x106438585de9bc3 0x1d426f1c6410c7a 0x1bf44f8897106fa 0x379e31e86430df2) (w 0x8626f7c6291bc5 0x18a42ef4e2b9d7a 0x395656989869c63 0x76c0f18327130d)))) (q (q (q (w 0x397e38589dc9cb7 0x6b4738c4190bcd 0xa6c72f8dd30432 0x27b430886410c7a) (w 0xfbc4ac89dd1bde 0x1bf469e89709ba7 0x1df44458e5f8e2e 0x37bc4f686111ba6)) (q (w 0xfbc1f5895913ba 0x352e6a585f69ba7 0x1a8c3b084b9173d 0x190431e8e709d0b) (w 0x1dfc2b84e878e16 0x79406286cd0976 0x84c17c82fb0d46 0x1f043c98a0f070a))) (q (q (w 0x1c5c44788831116 0x74c2ad801f0f4e 0x1d3c1a288e912e2 0x9046a1838306fa) (w 0x11cc23784690c86 0x18444d8863d0c66 0x6b43858de712b2 0x167c35145718cea)) (q (w 0x222c50783850ec2 0x1c6c33a86111106 0x283c1c28e848b3f 0x65c38b88831116) (w 0x1c6c4f6870b1bce 0x167c38b4e8593e2 0x15c44f88e850f4e 0x1c2c6f38e870cea))))) (q (q (q (q (w 0x11cc23784690536 0x1844123824105b6 0x25644ee8def13da 0x193c53e45719ba6) (w 0x15e47118e548b3f 0x3554484859713e2 0x11bc1f783e902fa 0x204a6aac59b08e6)) (q (w 0x41c03980691526 0xebc18d4d559aaa 0x3a4484898703c6 0x85a6e9c0cb01c6) (w 0x18346aa4def83c6 0x34e42b886fb12b2 0x3556234846f08e6 0x395638a82eb1cb5))) (q (q (w 0x25c472a8def130d 0x183410c8217036a 0x396e02f8cc09cab 0x274c72d8ebd1ca9) (w 0x183417a829b1aaa 0x11bc2398d3912b2 0x35562b886fb08d2 0xbec1d3825b0f29)) (q (w 0x27ec55182e11b6e 0x213c2e787b910ae 0x18342de81b50f76 0xc9c6ea83288f2b) (w 0xc3c6ea83268f77 0x37144094dd585d6 0x274c0ca85bf17ae 0x2aa272acd550a4a)))) (q (q (q (w 0x1cc6604e5b99a6 0x8241928d451d0b 0x14944e981950b5a 0x35542f582f5048e) (w 0x78c3ca82129aab 0x1c0c0da8d55130e 0x183414d8e5512e2 0x378a2b8c9590ae2)) (q (w 0x1bdc6f34d558c5a 0xfd43a585b89bcf 0x12e425f89d3032a 0x274a3a5cde70f1e) (w 0xe1451984bf0ab6 0x1d2c3a787171116 0x18f4321829b1bce 0x11bc168821b05ea))) (q (q (w 0x27c433a846908e6 0x15c416989ed1a32 0x21cc55b8e5e85eb 0x1dbc3d384bf1466) (w 0x346417a83eb07de 0x11bc168821b0536 0x27b433a846908e6 0x86e4f8857105a6)) (q (w 0x191c17acd5513b9 0xfae4458385165a 0x190c27587150de9 0x1c3c1f7c2eb0c82) (w 0x1d2e61d80bc88d3 0x1be468c83eb0e2d 0xa6c2b882d313da 0x378c4ee421b8436))))))) (q (q (q (q (q (q (w 0x189c31182da87d7 0x27c471488e88ae3 0x91c5d98d528f1f 0x3a642ef4bb393e2) (w 0x3640804c3b8bc2 0x354e22581069a33 0x1e416d87711a81 0x9046a9810700fa)) (q (w 0x274a16dc195048e 0x10d44e382db0a4a 0x274a16dc21b13ca 0x354e03485251982) (w 0x1e410285710bfd 0x274c0ca810700fa 0x18fc12087130a4a 0x86c4f282db048e))) (q (q (w 0x6440834d539aa6 0x354c2fd857100f2 0x1904123863f0482 0x15c616d821b13ca) (w 0x88c07480570409 0x13ac30285fb0a42 0x18fc2b889c70e22 0x86c4f28641048e)) (q (w 0x15c5e1421b85b6 0x188c31382d880af 0xb6e10d82470482 0x274c2b8c19316fd) (w 0x2f0e21a89c70a4a 0x5740bf8a631211 0x35043b589f1020e 0x266c14d852513a6)))) (q (q (q (w 0x3740814d418436 0x350421a89c69aa7 0x9041108bc305ba 0x17ec2fe821b048e) (w 0x379e320863f05b6 0x395619686f91439 0x271c72fc0791a81 0x379c16b82d9086a)) (q (w 0x18fc12082db0bf6 0x379e10d8641048e 0x90416b8e5f05b1 0x271c16d821b048e) (w 0x350272fcde70e22 0x2f0c16e4d4180fa 0x86c12382411a82 0x1c444e38e5f05b6))) (q (q (w 0x136416e4bc39bce 0x1f45e18c1d08b6 0x14944e982db1cbe 0x9046f38711138e) (w 0x41216dc21b048e 0x1541e14bc381d2 0x61c07f405580b2 0x379e1758aa89a83)) (q (w 0x1fac5078ac90629 0x23a272fc88f1106 0xd5c1aa89f1043e 0x13ac7264e8792e2) (w 0x3a4e563851e9d13 0x3a6603e80e1143d 0x27c43ab85a70ea1 0x190c1ea832d068a))))) (q (q (q (q (w 0x86c4cd829b0c7a 0x370c5f04ea78ade 0x232416a89ed0ef2 0x18f432189d302e2) (w 0xb6c4f2821b1336 0x125c6c18a7c97c3 0x1b24390847b04b6 0x2cb43518d2b0d9a)) (q (w 0x18cc3078675140a 0xb6c4f2829b1362 0xe7c507885713f6 0x25c2755c21b1336) (w 0x87c18489f106ae 0xb54464816b11d2 0xd145f08eab13da 0x190c1cf8bdf07b6))) (q (q (w 0x86c4cd829b0c7a 0x1ffc50786e70dae 0x3abe4458385111e 0xd141aa83570f1d) (w 0x110a3c7c63d0c86 0x3744094eb980b2 0x143c18d4ebd81ce 0x95c12d85ce9d87)) (q (w 0x96e2ae8cca84af 0x3b1e6a98dc11025 0x64c16e8eb918a1 0x14944e98b7f0206) (w 0x8c40e38ec7138e 0x11bc123824100fa 0x41a75cc2db0436 0x277430588bf02ba)))) (q (q (q (w 0xa6c03e878f1bc6 0x25c437e82db13ca 0x3ae610d899b1d72 0xc92764c60b07d5) (w 0x291c1ea4ecb81ea 0x1c40e38230948f 0x3b3e36f83269d9b 0x284a769c07908b5)) (q (w 0x223c3f581e319d6 0x2422675c88310ae 0x388c527856f171e 0x203a5c7c4eb0e2a) (w 0x143c24f842d0f0e 0x1d8c01e802305d2 0x284c67582130636 0x78c1cf8a5d1bde))) (q (q (w 0x223c3e087eb0e36 0x1be438b8883141e 0x35dc203449f8c26 0x143e2298d73175a) (w 0xbcc2c783c7065d 0x92c12380ef1976 0x106c4094d738e2a 0x35cc4098b1d086e)) (q (w 0x261c49d850f086e 0x1adc3b589f1093e 0x18fc31e82d709ba 0x274c123824105b2) (w 0xb6c4f28eb912b2 0x26c414d821b1336 0x1bc221845a8a1f 0x1be16d846f0016)))))) (q (q (q (q (q (w 0xb6c23784431da5 0x25046f38970963b 0x38f42078de313ba 0x143c0378b1d00ca) (w 0x2214427849f130e 0x1dac4f886f90e2e 0x18fc4e984dd0d6e 0xb5c14d89b10c7a)) (q (w 0x184c123824105b2 0xb6c4f28eb912b2 0x271a037c21b1336 0x143e037849f8a4a) (w 0xe5448b8b4507f9 0x5740ba83db11d2 0x3d410d899b0536 0x261c0bac0f515e2))) (q (q (w 0x184c4478ceb0ffe 0x266c16d89e512b2 0x86c1208eb905ae 0xfaa1fec50f048e) (w 0x109476943eb8df6 0x1ffc586890907fa 0x136c1f58717111e 0x90416c82d70536)) (q (w 0x3ae44ac8613048e 0x86c4cd82db13ca 0xd74474406f80de 0x143e37d871687fb) (w 0xe7c4848ecb130d 0x147258ec3950746 0x18bc4f64b4581c6 0x279414d8aa70cea)))) (q (q (q (w 0x266c1cf806f05b6 0x8ac2b78ead0436 0x3abc441422b80de 0x1bf418589709ae7) (w 0x1b5c3738d730e2e 0x181c113822b16f6 0x1bec4ee422780de 0x109467587170c52)) (q (w 0xb6c4f2806f0c0e 0x90416c89591336 0x89c28e82470436 0x1b1c3618b0e8457) (w 0x15bc587ce5f0e2e 0x89c4ac81e30456 0xb6c4f2806f0c0e 0x38c10d899b073e))) (q (q (w 0x15bc0f18e5e844f 0x1ad416a85b712b2 0x274c4f688c90d66 0x2c34755815d02ca) (w 0x1ffc1c28bdf07b6 0xa6c44788831116 0xe7c16d89e500de 0x2562115c21b1336)) (q (w 0x244c0f189ed0c56 0x1fd44fd8a0f1426 0x2dc4474816107b6 0x27c44b889dd09d6) (w 0x1b1c37c86fd0df6 0x181c14d822b0e2e 0xe7c16d89e500de 0x397a115c21b1336))))) (q (q (q (q (w 0x89c4844d739a4a 0x1c5474942278456 0x14842258d408457 0xcb44f887510dba) (w 0x5bc474822b0ade 0x190c07a8bd113a6 0x89c4c387150c7a 0x1acc16b8883141e)) (q (w 0x91c12082d90d6a 0xd141ed815d00de 0x86c4cd829b07aa 0x3a9a749c88f0ffe) (w 0x3a4115832f0dbe 0x24241e38b0d13a6 0x266c14d824b1d26 0x1ffc11389870e2a))) (q (q (w 0x86c4418a0f111e 0x5d44844e93848e 0x90416b8e930746 0x266c0378607048e) (w 0x1ffc11389870436 0x3a1c5f04175911e 0x18f432186df05d6 0x2f861a2821b1336)) (q (w 0xcac19380f5078d 0x2c741ed83d517c2 0x220c3ff8a0f02ea 0xa6c1258247111e) (w 0x261c38a821b1336 0xfbc4b84175844e 0x1c5a1f7c6f70dfa 0xfbc037860702ea)))) (q (q (q (w 0x3b0a0bac227130e 0x223c6758e5f0fd6 0x20b2113c1e3073e 0x156c47489f118ce) (w 0x16e431485410aba 0x181c29289d30326 0xb6435986b5105b 0x1bc123824105ae)) (q (w 0x5d44e3821b1336 0x18bc2b882dc8d6b 0x271c35a852513a6 0x91c120806f02ea) (w 0x3a4105406f8436 0x27720bac10500ae 0x220c6f18857180e 0x1bc0ed83eb0e2e))) (q (q (w 0x19d411182db13ca 0x9044f682d90c1e 0x1bc16d89e5048e 0x1e3c45f42dd8436) (w 0x20b40d089c68d6b 0xb7426d8d770d66 0x86c4cd824105ae 0x91c104805b040e)) (q (w 0x3b1a16bc06f05b6 0x25c2359c4eb19a6 0x5d40ae86b30d6a 0x86c4cd829b048e) (w 0x110a0bac2db00de 0x14944e98c5100b6 0xb7416d846f138e 0x86e03782d70442)))))))) (q (q (q (q (q (q (q (w 0xb6c4f28ec902e9 0x88c110821b07d6 0x822037c06f05ae 0x6820bac04d0442) (w 0x686104820700b6 0x204a10dc05b1ca1 0x78c096422180d2 0x9045d383f28447)) (q (w 0x232216bc06f0496 0x1e408342db80ee 0x192c3248a7c85bb 0x1ad6071810087d7) (w 0x20b60da870305f5 0xf5258ecbe30125 0x24225d3cdc314be 0xb8c17d4be18af2))) (q (q (w 0x35de3c1886098a3 0x13bc17980eb16d1 0x794215800696d3 0x39461cc8d2a9bc7) (w 0x190c3848389043d 0x19ec3514e878c7a 0x3a1c4b844998932 0x7843bf4e8791d2)) (q (w 0xacc1ea4e938f8e 0x1c7429487349d4f 0xd4c1ac8e869d57 0x30e62ad8c389d0f) (w 0x94c53e4ead8ede 0x3ae638d8b9a9d5f 0x1eca18ec31d13c9 0x11e43524ec38f86)))) (q (q (q (w 0x1cd423c869e9d8f 0xe1444289ff0c9a 0x3b0c0f644799116 0x1f2a769c67d1d97) (w 0x263276ac3a10732 0x156c08f8de91a8a 0x2eca76bc2eb0e12 0x1d5a5d9c9f10ede)) (q (w 0x190c1ea83450ab6 0x1dc50f4ed98c7a 0x204c16f8c569db7 0x32c06c80df062e) (w 0xadc4ac88c91db6 0x1ffc3f58ed90566 0x2ecc4cd89f10e12 0x244c37d831c98af))) (q (q (w 0xc7644788ab0e2e 0x34c5a88e9d1ced 0x1fac62b89090b06 0x3b5c4c3839f063a) (w 0xc765d9899b13e2 0x27b45d9c76b1871 0xc764f8831d1873 0x27c418e8d93138d)) (q (w 0x30cc6d28908863b 0x1be438b8883141e 0x3b5e4cd831d18af 0x3a41878bc1078d) (w 0x91c76b89c70e2a 0x3b1c39a4ed78496 0xf541a58bb50c9a 0x223c3ff89b10c66))))) (q (q (q (q (w 0x27fc580888b070a 0x1c6c3b1867d110a 0x1be438b8883141e 0x1cd42a085b49d8f) (w 0x1a4c3ba8ec70d2e 0x266c44289ff0e56 0x220c507871b0ec6 0x3b1e2b786f90e2e)) (q (w 0x3fc0248079014d 0x91c1e1846f048e 0x7c434404982fe 0x204c17481dd03c2) (w 0x36406f83170636 0x26c411380490196 0x12842b7888f0fd6 0x5fc763871b0ec6))) (q (q (w 0x283c52e8bc51212 0xe7c37c87171106 0xc744cd8ed7130e 0x3f403380a68093) (w 0xf0c23782471c72 0x71c1164869848e 0xc6c40981db00e2 0x21a406580d901be)) (q (w 0x24240bf804912b2 0x223c3f5806f178a 0x261c52e856f073e 0x220c507899b1dae) (w 0x12618e86f90e2e 0x279407f806d1af9 0x109402a8ceb014e 0xf0c434851d12b2)))) (q (q (q (w 0x91c49d80e302fe 0x261c52e856f08de 0x220c507899b1dae 0x271c18e86f90e2e) (w 0xd6c5f340558092 0x1dfc43687c70d06 0x18cc6e981e10f0e 0xb9c38d86f91362)) (q (w 0xc6c140831705d2 0x204c00f839f0196 0x25621e1c0e701ba 0x37440983c31be2) (w 0x223c3f5810101ce 0xe7c3b18a5d0942 0x1c6c4cd8ed7130e 0x1be438b8883141e))) (q (q (w 0x12602489c7063a 0x5740c583fd18ed 0x266c02a89090092 0x1be438b888f0ffe) (w 0xe545704049863a 0x24c5ff89dc80ab 0x1dc41a28d4513da 0x1541fc83f11c6a)) (q (w 0xbac0ca871b00de 0xff66d089c68787 0x375a1e1c1950786 0x19343278c21176a) (w 0x1ce439b88e90a8e 0x1dc41a2837b13da 0xe9c1d683f907e2 0x1bc4d88633072a)))))) (q (q (q (q (q (w 0x21a60ca871b0df2 0x18cc5948bb70125 0x1af249dc6f91362 0x24ec4f6877109ae) (w 0xb9c1408bff13ba 0xc6c40982df0da2 0x32c06c80df062e 0x1d8c250857b1c6a)) (q (w 0x2f1448488691caa 0x1c6c037863d0c7e 0x261c427888f0fd6 0x220c50780490786) (w 0x1be438b888513fe 0x371c5f74869863a 0x39c1e5881307f2 0x271c549810101c6))) (q (q (w 0x1240ca83c310d2 0x221444189ff141e 0x91c18e86f90e2e 0x27c2024c06f0496) (w 0xcc083424b9766 0x4046a2855b09f6 0x249218ec9d313e2 0x64c48488c9056e)) (q (w 0x25c437e815d02fe 0xb6c07f43c38092 0x32c3ff8bdf056e 0x223c3f5839f062e) (w 0xb6e17086fd0e2e 0x92c4f683c30f1e 0x21a64e9804912e2 0xd1c0d981b50bd1)))) (q (q (q (w 0x1ddc5ef82191d0e 0x33c43489590566 0xb841cf831701aa 0x27b41e1831d130e) (w 0x1ffc4d886330496 0x1c5c44787c10fd6 0x1244b886fd1336 0x402125c9f113a6)) (q (w 0x30e4074899b0786 0x2cec7698766863b 0x147c4ee84250ade 0x1b5c36e87051956) (w 0xd541a388e9043e 0x83416d83451d0e 0x215c31e86330c86 0x10c0658883141e))) (q (q (w 0x2c9c170839f062e 0x1bf438b888f0fd6 0x87e1e1804912e2 0x2564159878f17bd) (w 0x1c5c44787ff043e 0xc744c386fd1336 0x271c61c804912e2 0x87e4e989f10496)) (q (w 0x87a125c03309f5 0xb6e4e9899b18ae 0x283c16d8b8f138d 0x1bf438b871b1106) (w 0x266c4e9804912e2 0x4c441b42db843e 0x1d8c1eb84a10a52 0x261c1cf8a5d102e))))) (q (q (q (q (w 0x1cdc579848105b6 0x283c10f871b06ae 0x221444187ff13fe 0x18cc4cd8717111e) (w 0x1244b886fd1362 0x2d946a2421f93a6 0x24c2a089dd0202 0x1dc41a289ed0e72)) (q (w 0x1bc02a82d707e2 0x22144ff871b032a 0x27c438b8883141e 0x1244b886fd1d5a) (w 0x277202ac19507fa 0xb5e2a081b5023e 0x41c06c80711025 0xb5c4ac8df51b8a))) (q (q (w 0x1c6c0ca873905f6 0x22144ff888f0f26 0x242417086fd0e2e 0x25c475689f11522) (w 0xb5e02a89870092 0x123440980631d41 0x4f40a08113006e 0x23a4120855d09f6)) (q (w 0x242416b834506c6 0x3ab44f881951522 0x1544c3804912e2 0xc5c1d7890885af) (w 0x40416dc0cb01c6 0x261c17082d7138e 0x1c5c44787eb00aa 0x25c437e821f032a)))) (q (q (q (w 0xe42024c9d30092 0x274c037863d0c7e 0x27b202ac0490c0e 0x18f431f861b0722) (w 0x12430389d300de 0x256430a82f4843f 0x27b2024c049043e 0x1494024c04900aa)) (q (w 0x87e4d380fc80ab 0x17ca16bc2b1122d 0x19d45cd82f58d92 0xe460b78916863b) (w 0x8d411686250415 0x9f414285f28417 0xff616f8d308787 0x1b7c1798a191025))) (q (q (w 0xe542758d3b0652 0x1544e3871501d2 0x57457888c88c7b 0x1ffc1ea83d70562) (w 0xfbc4ac8717111e 0x266c02a89c701d2 0x271c0748e210c7a 0x2b7c57843ef80aa)) (q (w 0xac40ae81691192 0x223c3ff83d507ae 0x10644ee86fb0e2e 0xe7c0248bef1ad6) (w 0xfbc4c38055138e 0x83c17d46439336 0x1fac3c983d51636 0x1c5c44787778ffe))))))) (q (q (q (q (q (q (w 0x190c4b886fd05c2 0x266c1f78987073e 0x137c00487a28c87 0x21a60718e3689bf) (w 0x5a40b889091192 0x1c5c44787ff07ae 0x25646aa89dd0df6 0xfbc4c3839f0c86)) (q (w 0x1544e380491336 0x86c21a820887df 0x1c5467d83250a42 0x1544e3824701d2) (w 0xb6e16d89868c87 0x35ac35985bf0441 0x2772110c055138e 0x1e4c17d81b5117a))) (q (q (w 0x1bf41708717111e 0x190c4c3822112e2 0x256402a89c7072a 0x1242cd80bc8d67) (w 0x8b2464c3ef0d66 0xc6440981db00e2 0x1bc06580e701ba 0x1e4c17d81ad1c42)) (q (w 0xb8438b888f0fd6 0x1544e3863d130e 0x23244b886fd0d66 0x166c05e822080df) (w 0x18f61f782218092 0x76c359cc7f13c9 0x223c3f58b1b1b6e 0x271c320863f0e2e)))) (q (q (q (w 0x350a464c6fd00aa 0x277408083e107ce 0x283c56482fb036a 0x27c444788830f26) (w 0x261c3218e550e2e 0x1bf403783ef1192 0xfbe31e897112b2 0xfbc07488c9130d)) (q (w 0x1bc02a89c712b2 0xfbe710863d12e2 0xfbc06580e91b4d 0x1bf40378055138e) (w 0x1aca037c63d12e2 0x190431f81db03c6 0xc546c58b5287df 0x9041f78bef0e1e))) (q (q (w 0x11a44c3839f12b2 0x1544e3888f0fd6 0x9064b8806f068a 0x11a6708850f13b9) (w 0x1544e3824109d6 0x71c75e8e208483 0xd1402a89c7060a 0x9064b8824100de)) (q (w 0x90231ec39f1b6d 0x906037899b0f1e 0xeec2cb42218442 0x11cc2378e23064a) (w 0x852237c0490b36 0x11ce0da85bd0fbe 0x1f0442b8e1113ba 0x261c447888307de))))) (q (q (q (q (w 0x27940d0846f0e2e 0x90431982471492 0x13ac11089710dfa 0x68602a89c712b2) (w 0xb8476080e905b5 0x271c0d080e9130e 0x8844b886fd00aa 0x2862123ce210343)) (q (w 0x23a41b189f10e0e 0x1c427581070312 0x91c07380dd1026 0x90411089710342) (w 0x1be02a89c700de 0x11a20d0c1711c7d 0x261c275899b19d6 0x1544e3856f1c46))) (q (q (w 0x88603789e5084a 0x1b5c27f844901fd 0x147c388822102fa 0x15e448489590a3a) (w 0x1544e3856f09d6 0x122110c04900de 0x882037c06f17c2 0x38c03742219c42)) (q (w 0x15602a89c70442 0x279467e849f0091 0x190402a86071d92 0x6c43e540498c7e) (w 0x194c39b40558fa2 0x88638f873680df 0x2d62120c39f0ec5 0xd5417c424783c6)))) (q (q (q (w 0x8e43f842db836a 0xd6c037423986d2 0xda63b58a7280df 0x114a1f7c20f180d) (w 0x20ca234c62309ae 0xad4260446f80d2 0xdf43b783fa893f 0x18fe1598c908c67)) (q (w 0x190621381df14f9 0x2a5a321c171117d 0x1c7e18e86b3981a 0x1b8438c8d210651) (w 0xee40d3824c8f1f 0x124194832b076a 0x1fc60108d168fbf 0x204e0bf8193115d))) (q (q (w 0x32da319c1950c65 0x18a422948c98e46 0xeec1fa48e989ae 0x24ee33e87669213) (w 0x17a24acc3a71a05 0x17a60da82e1035e 0x1d924b8c09700b9 0x21ea4c3c7230662)) (q (w 0x62c5394005800a 0x26c61a78c509337 0x51e13e827f028d 0x179a13fc49f0d3d) (w 0x266a24fc7050e9a 0x5fc46745638ac6 0x1dac3b689928d3f 0x179c01a89ba9337)))))) (q (q (q (q (q (w 0x6a40d38326806b 0x6bc1af82f89377 0x21ee171887a938f 0x22fa2fbc1e30bed) (w 0x277615889d382d6 0x27964b4876b12e5 0x163ad86750009 0x177a3adc0e51065)) (q (w 0x33c64d49ed8c3a 0x2b8633481d293e3 0x9324f6c5c113d9 0x12404c424d8092) (w 0x2b6e0248ada8133 0x22021dbc049076d 0x1243c448818092 0xdde02483768f13))) (q (q (w 0x2d2a589c0491625 0x12459c4b4b8092 0x2d4e0248bce9673 0x2a825c7c04917e5) (w 0x1245ed4aa18092 0x2ede0248c1e9767 0x2c525e7c0491849 0x1245fc4b158092)) (q (w 0x46024801097b7 0x6a00bc049002d 0x124493401b8092 0x2f860248d60924f) (w 0xdba5f3c0491b65 0x124699436f8092 0x2096024882497e7 0x3a7a535c04914d5)))) (q (q (q (w 0x1245014bf98092 0x1260248b469407 0x20ca0e0c2590381 0x37140808b4781b2) (w 0x6240ca88e2981b 0x2e3e3b88b8e983f 0x1d62612c01110ed 0x1c345d447598e1a)) (q (w 0x1a9261cc9cd12fe 0x1e0c1b34c518566 0x4400d884886cf 0x31fe00d883298af) (w 0x4400d80171095 0x1ee03d84549923 0x38f264dc62708a5 0x3722655c07d0c5e))) (q (q (w 0x32de0e4862b0e1a 0x309600d80171849 0x33f6008801b1035 0x173a532c17d14c9) (w 0x1f41164d038b7a 0x345e36682fa845b 0x31fe008801718fd 0xbec3d8825107a9)) (q (w 0xd1c1a987ca9a43 0x34ce1ae88d49a63 0xc2a68bcd170e71 0x174a6a1c1a9034a) (w 0x1a7c47145d38b7a 0x18bc6ef469f9566 0x6400788fc9567 0x64c55e88ac9a8b))))) (q (q (q (q (w 0x235255ec15d0316 0x1cc40d4a9d953a 0x175e32385d69aab 0x2a3a6b0cc6f0201) (w 0xb2c1264a8f81ca 0x5cc47c4da78582 0x62c46d4a6594ca 0xefc1264db3832a)) (q (w 0x5c00e43bf8782 0x1fb26e3c0110036 0x18bc35f47ed8e3a 0x1d6c4c54dc989ae) (w 0xd4c0dc82fa8eb7 0x375e1798d0c9ba7 0x235445a818b15e1 0x33f600b8cfc95e3))) (q (q (w 0x93262bc01718ad 0x1bc44de4e35876a 0x245a71cc6271a1a 0x19142e74e87856e) (w 0x25fc67a89d69d3f 0x38d61dc8e349d5b 0x21aa75ecc4f11e5 0x1d8a075c0eb01e2)) (q (w 0x16446124ec78cfa 0x96417d4ec98b16 0x1d8c1c683d49da7 0xdbe3b8836e9daf) (w 0x1a8276cccd707a9 0x8946a24edb8cfa 0x1e22112c015034e 0x2ee42fe478981c2)))) (q (q (q (w 0xc9414b8bb89a8b 0x7e471c8d0d19de 0x2d3c3ef8bda852f 0x1a1c2fe4cef85d6) (w 0x18bc16082349c73 0xb040f982329dbb 0x3b7e34486bc83e7 0x21225e4c6751791)) (q (w 0x2d245bc4ee181b2 0x208406c89029dc7 0x1d8c33985fc9dcb 0x3ba666b8eda9dcf) (w 0xc5a775c2510d41 0x70c1264a7794ee 0x3bb6184830505da 0x3bbe33c81e70be5))) (q (q (w 0x21da2cfc64d0b3d 0x194c5da4ef181b2 0x154c2b0801a9de7 0x3bde3648b289deb) (w 0x178a77cc7eb1d39 0x30922f1c65d082a 0x3b6277dc5510abe 0x37c5a34ed98742)) (q (w 0x11742518442968f 0x37c7704efd88b2 0x3bfe5218c069dc3 0x1152780c67b14f9) (w 0x35dc32a4f03895e 0x20a456d8caa9aef 0x134c2dc4adb89ae 0x3c1e26786c09e0b))))))))) (q (q (q (q (q (q (q (q (w 0x26f2784c1170275 0xadc1ed4bb99772 0xe143524f0b82e2 0x3a5e3138e969e1b) (w 0xf4a787c3a3152d 0x37c41843d3856e 0x1fac5824f1181b2 0x17a60d985e89e27)) (q (w 0x3b0a78ac4310c01 0x1eea761c1ed0372 0x17fa78bc3270f02 0x30445644f198d0a) (w 0x6144794c1185be 0x3c7634286be9e37 0x3bda484c17d1211 0x1d9c3b2867d0cf6))) (q (q (w 0x2b842f24ef79192 0x280a570c7050bbe 0x1c9c5f084151d16 0x2732501c5e10bbe) (w 0x393a745c9510c32 0x244430c89310e0a 0x393e30381a50356 0x39d26d7cbf51b5d)) (q (w 0x29ac1194f1f85e2 0x1ba45014f21956a 0x196c3828abf033e 0x275430a89cc833f) (w 0x2ad603e8ab49407 0x3c8e4b586191289 0x3c964b9861b1289 0x3c9e71a80db1101)))) (q (q (q (w 0x3ca64aa861b13cd 0x12603e80491e41 0xc7642b8a0f0639 0x304e0be80e11825) (w 0x24fa0cfc629033d 0x393e30d820d1c9e 0x3cae4ef860f13b1 0x199a78cc4311e31)) (q (w 0x131478e4667882a 0x3cb6331824c9e3b 0x1ae26fbc6851bed 0xd0c1264f2f8512) (w 0x340e3068d028687 0x2b22797c2931e5d 0xe7c57283d714be 0x3cc6070832e94bf))) (q (q (w 0x1d943b083991775 0x19cc0ed85fe9e67 0x3cde07080fe9e6b 0x38da6e7c61d1b9d) (w 0x1e146984f3981c2 0x3c0633e8f009a63 0x1d5c33483bf0685 0x3b563e88ed48687)) (q (w 0x3cee3a784871729 0x308a79ec7191511 0x6bc17d4c238316 0x3d0603980fe9e7f) (w 0x34220bac28902e9 0x1c443ed44918922 0x2ffe1758bfe8fb7 0x3b82532c12914c9))))) (q (q (q (q (w 0x18a42f14d0981c2 0x3b863118f188bc7 0x2c924a0c60d1281 0x1dac2b14b258df2) (w 0x18fe30d863e8ac7 0x34da3d4c6fd0f51 0x188c6fb4d378e26 0x3c6637c88049bef)) (q (w 0x2cb2273c70309cd 0x184c6f74b2d8c1e 0x2df63808b7c9bdf 0x374a5bcc6fb16f1) (w 0x1bfc2eb4dd38e06 0xdbe0c7836e8baf 0x3c9a6c4c7011b11 0x189c0244f278032))) (q (q (w 0x358e6b18eec8093 0x167a754c7011d51 0x18d41f5459f8c6a 0x2f6e6a18bda87d7) (w 0x9da569c6fd15a5 0x183432b427783ce 0x1e3e376878e8caf 0x1902020c1b50081)) (q (w 0x1c141a144018802 0x19066748b288687 0x2ca618486f309f9 0x3bb61c487090ad2) (w 0xd0a3cac7030f29 0x5fc6c7434386ee 0x3d0e25185fa9b1f 0x1d4c3aa87291e59)))) (q (q (q (w 0x131434486be9e5b 0x3c3e2c18f0e8d13 0x10252cca590d6d 0x28fa7a2c8570efa) (w 0x1a422d4a3f8c52 0x133426180109e8f 0xc546ab85f49e93 0x3c7414482049e97)) (q (w 0x321a7a6c6231dc2 0x3fa7a7c70906ea 0x38410f4f5180da 0x2c546b1421f85d6) (w 0x23cc30c89029ea7 0x254c30589549eab 0x184c4e74f57927a 0x184c4ad4f5992a2))) (q (q (w 0x186c4ea4f5b8c1e 0x393c4884f5d92a2 0x32a62618ca89c9f 0x3d7e37186f10651) (w 0x17046e782651875 0x3d8621c84089b9f 0x3d8e4b5860b12d9 0x2b6a530ca61139d)) (q (w 0x1c247a94f6582fe 0x2c5464e824c9ea7 0x182c49a4c9d8e12 0x31847954f679262) (w 0x1ba436d87529e57 0x24fc30a89309ed3 0x25cc307896c9ed7 0x3bc606f8ef09edb)))))) (q (q (q (q (q (w 0x2e520f7c03f03dd 0x1c9c3a74f6f8e4e 0x3dce20c8d989ee3 0x33f27bac4cb0b65) (w 0x2a6a7bbc5550aca 0x1944b84f7989de 0x38762b48e1c92e3 0x25c6101843912e1)) (q (w 0x2c1a763c3a11d8d 0x2e427bdc5c10c3e 0x72c5af4f7d8e32 0x2ee42fe4b5f8b82) (w 0x103420489bc9773 0x6ac1218bb8937b 0x14ba5dcc1f90e26 0x14be2bd84e30e42))) (q (q (w 0x1c861a6835f0f95 0x198465686eb1b2d 0x3e06178832e9eff 0x11727c1c2e305f9) (w 0x338a7c2c41909b2 0x1c647734ce38e06 0x101a773c6e10dd2 0x107c23a80170036)) (q (w 0x6bc0014f878846 0x13b47c34003836a 0x2fc17080029f13 0x46400d40038622) (w 0x15542b28c248233 0xacc15287b69f17 0x2c145ef8b2701aa 0x322152c7eb0ffe)))) (q (q (q (w 0x1dee084877b0f36 0x1e6e1d681dd1635 0x2af21c8c2b30721 0x19c5478105072a) (w 0x3cdc0934a8f81ca 0x22d2093c0370066 0x375a55ec2b3056e 0x12d402e4dd781b6)) (q (w 0x5c7c6c43f0c0a 0x1c4c10180690826 0x25e04b80ac9f1f 0x242c4098e870d3d) (w 0x3e1a056c17f02ba 0x20c43b78b99043a 0x36642ad80ff0066 0x1a471684ed09de))) (q (q (w 0xd54471481381fe 0x1ea406382a49d0f 0x2c14067879306aa 0xa41524f918fd6) (w 0xb8437e87a905f6 0x1fac58280cf0f26 0x3b9c2ec8500819f 0x1d4c3aa8a690dd6)) (q (w 0x1a7c2b480cf068a 0x1de40ed8f9111c6 0x17ac1e68b27073e 0x31144ea87070212) (w 0x35465a40cf8fd6 0x1d942868004854b 0xe9c3918d2b062e 0xa9450785e90f0a))))) (q (q (q (q (w 0x3df434f400585c2 0x14361a283550ea6 0x11d420584071c99 0x5c2ecc0110036) (w 0x1dac2ad8a7294d3 0x6d45c9882c996b 0x1d3c4e686451727 0x31e44904125824a)) (q (w 0x6d42e74e4d8e0e 0x191432d89cd1dcf 0x3e4e5c589209efb 0x3e564a889cd1d16) (w 0x220269ac7cd1a69 0x31c3c24f979c6a 0xff45904f99818a 0x3e643904f9b905a))) (q (q (w 0x291e523882c8e43 0x338a7ccc2e11059 0x5143f1812b1546 0x3e7606982e1141a) (w 0x36c65e783e11b61 0x2f3c3a683e91dbd 0x334c11d81d49f3f 0x3d3c37686f3124e)) (q (w 0xdf40cf83050612 0x396a493c707017a 0x384272dc6e50dce 0x196c20c86291c4a) (w 0x31c2734e258e0e 0xb961728c1a89cf 0x13b427c4f4f85f2 0x2b8a7d0c7070aaa)))) (q (q (q (w 0x1c1c6c84fa380fa 0x196c30e8dce9f4b 0x1b9437983269b9f 0x31e42b54fa789fe) (w 0x8ec11f83ca98f3 0x11d427686f49f53 0x389a7d5c1a90356 0x1d42713c7070ad2)) (q (w 0x3eb618286ed1906 0x4927d7c1951969 0x1e4c3838e4d0dd6 0x496442884f111e) (w 0x31e27d8c40f0ad5 0x1d547d9c6eb0c8a 0x213c09283450ea6 0x1c82092c707110a))) (q (q (w 0xb843cd8a75054a 0x1b4474f8d969f6b 0x1c1c726882d0dd6 0x365e0da884f0ab6) (w 0xd146ee8fb30ea5 0x213c2ad87071b2e 0xbec51c8c449b2f 0xedc17089011473)) (q (w 0xd145f383f912fe 0x24b41b88be10702 0x28e61708a389d3f 0x3e7a7d9c6eb09f1) (w 0x6d44968e9f098a 0x25fc62289009d3f 0x3e7e4968be716a6 0x2a8c671812f1f39))))))) (q (q (q (q (q (q (w 0x1f8c1708a390b06 0x3e7c4bf8901072a 0x24b45f38b5307ea 0x3e7451c412f836a) (w 0x160c0da897f075e 0x3e763898df69473 0x3c5c35e83950ed1 0x1c643948df717c2)) (q (w 0x1d4437086e90dda 0x16ec7ce89ce8ed3 0x6d43228f7d1a06 0x283c26287691f3b) (w 0x24b44428883109e 0x28a451c85831d16 0x2734636812f02ba 0x365a097c96912a2))) (q (q (w 0x1da644788850f26 0x3b7a51cc4b10d79 0x3b7e1b88bcf17c2 0x365e3818aa31b2d) (w 0x37f2493c92d124d 0xbac6f38d990072 0x38b437987309f3f 0x18bc34447318ab6)) (q (w 0x3e9433087a71f6f 0x3cb27d2c2d3104e 0x24b47d28f2d979e 0xb4c7db4fa58e0e) (w 0x3ede2b285550f4e 0x3c7422d8ad70d7d 0x3edc317807d098a 0xb4c2b285550f4e)))) (q (q (q (w 0x3ee6262845a9f6f 0x181c530843100fa 0x15542b287a69f77 0x5fc6c885989f7b) (w 0x3efe0ca821c9b23 0x1a2c100843f0c09 0x10fe26185b08403 0x265a345c4cd0b61)) (q (w 0x1a4435e4fc19f5e 0x3f1623a840a9f87 0x3f1e26485910b6d 0x11ca526ca4d1939) (w 0x2f3a239c7c103c6 0x65456d4c9d858a 0x6d467484729f93 0x3f3614e83da9f97))) (q (q (w 0x313a10fc17b043d 0x36ea7e7c2eb1c82 0x37a427e80ff09de 0x37c06c84069fa3) (w 0x3f4e6f48fd109f6 0x5227eacde91bcd 0x52637d8d03041e 0x3f4a107cb671035)) (q (w 0x188c78e4b678ad2 0xf6c4e7829b1e3b 0x223c3ff839f044e 0x3f361d08fcc9faf) (w 0x238c0b08fd31201 0x1c1c092896914aa 0x273a7ecc15d125a 0x3a7c0974fdb844e))))) (q (q (q (q (w 0x4942b48fbd11c6 0x1c1c38b892712d2 0x273437d8e8b12a2 0x104c3d3412f8a4a) (w 0x25fc27d84ed1fae 0x37a44b48de714ae 0x4964e68951024a 0x5ec71b8d8701d5)) (q (w 0x1af44618901096a 0x3e7414d82b1189e 0x2214427891706aa 0x12d626286fb0e2e) (w 0x1cc48bc0e10205 0x25a47e78de71202 0x238c7eb897f096a 0x1c1c09285691f7a))) (q (q (w 0x1bec745871712a2 0x14940978993139a 0x25fc7a68fda824b 0x1e407f80e101be) (w 0x5ac0b088c31202 0x3f642b48fbd11c6 0x264c38b812502ba 0x273474586fb025e)) (q (w 0xba092c52512a2 0x932017c0b104d6 0x389409240b1858e 0x25fc075832e824b) (w 0x84a075c395073e 0x19d40a4412f83de 0x215c442884f165a 0x52644583851106)))) (q (q (q (w 0x7be427870718f1 0x1172130c26105b1 0x6441fc42c780f2 0x368c18442c38586) (w 0x12d632285de85b3 0x249e3838fb30ea5 0xc7263cc201002d 0x1c1c0604d8783c6)) (q (w 0x2e6c5ee89ce8183 0x192c4bf8bb51c6a 0xb7c36682e105c6 0x24844168b9308fe) (w 0x9cc49689d1134a 0x1bac6ec4273909e 0x1c1c59686450e9e 0x37a40e98f7a85c7))) (q (q (w 0x2a5c1ca82c28e9f 0x6041fc42c38b06 0x230c1618901076e 0x273c171829b056a) (w 0x273444583850e9e 0x1e4c4418a0f04e6 0x1bf438b8885111e 0x24b45e7837d12d2)) (q (w 0x3d744ea83450702 0x368e2928951024a 0x31406381e50f0d 0x22c40d789c70426) (w 0x2d84351847b08c2 0x1e4c3e08675165a 0xe144418a0f111e 0x6be37e87171116)))))) (q (q (q (q (q (w 0x1c1c2e0861f1875 0x604263802e8f0f 0x230c161809d1202 0x273c0d7829b056a) (w 0x3ef43a684950f0e 0x9cc4e68da30aca 0x22144418793141e 0x25a437e8717111e)) (q (w 0xe041be8bcf11c6 0x27444d2872b0706 0x27547ae8951125a 0x2761a281250a4a) (w 0x25a472686e51f35 0x25fc1ca80e1043e 0x1f043c98bdf07aa 0x221446189010ffe))) (q (q (w 0x1c5c0b58161111e 0x1c1c4e686fb117e 0x3d7408f89510566 0x275404e8993068a) (w 0x342a0c0c525024a 0x1c1c7268b930dd6 0xb8c4e74273909e 0xe1413989cd0e9e)) (q (w 0x223c442888b0f26 0xe2c4b486fd0e2e 0x3d740c088e314aa 0x2744c982b3068a) (w 0x14944a8812513aa 0x1294130802e8303 0x38410f815b048a 0x2f7c1ea897f072a)))) (q (q (q (w 0x230c48087ff0136 0x5740b58161111e 0x273437d88bf0e2e 0x264c15983451eba) (w 0xbe471895113aa 0x273c3c382651ef5 0x26943958969035e 0x264c1598f5d13a2)) (q (w 0x238c3a6895113aa 0x3ef401785c5092a 0x2740c085690aca 0x56e38381250a4a) (w 0xe8c0ae8c2f1201 0x2f7c1ea83dd12fe 0x76c0758a04843f 0x74430f8213139e))) (q (q (w 0x1bbc24f85df035a 0x310c48086e50de6 0x1c5c36184191722 0x1fe45078ab70f7a) (w 0xbc0ad821f0fea 0x15a42b28fbd0e9a 0x2744c982b30302 0x3d744a88707068a)) (q (w 0xbe092852513aa 0x5844618c9f1201 0x25a204ec15d02d6 0x1bac37681ef0612) (w 0x1c1c3aa87530c8a 0x1c5c442802f12a2 0x14947ae89cd0df6 0x192417240eb824a))))) (q (q (q (q (w 0x2e4c416892105f2 0xfc442884f0f26 0x223c3e082191642 0x56e0da86fb0e2e) (w 0x6064498edb0e41 0x16f40ef8b610c81 0xe5448d421f8cea 0x87c4e78431064e)) (q (w 0x19143a886e10dda 0x3ed41a6897f0302 0x8640ed803f02b6 0x27444d287071642) (w 0x223c3c987c10fd6 0x220c5078885109e 0x1bec38b888b070a 0x230a0c0c1b5092a))) (q (q (w 0x87e14d82b50f3e 0xc220c0c9930302 0x1812122c7071f5a 0x98637486e10862) (w 0x3ef40c0824512d1 0x25444e680eb0aca 0xbc09289d51eba 0xfdc48041818a4a)) (q (w 0xad42c183951186 0xb8c5cd87630536 0x1c643a789cf0cea 0x1c1c3aa87530cd2) (w 0x49429289d512a2 0x2cbc5704245805e 0x170420c861f0862 0x273c10f81ae84e7)))) (q (q (q (w 0x9147de849504e6 0x220c4458a0f070a 0x1cac17b86fd0e2e 0x3d744a889d1134a) (w 0xbc092852513aa 0x1774621421f8b8a 0xc1437686f30ea2 0x87c4b487070612)) (q (w 0x14944c9802f0302 0xe1412289cc8303 0x220c44581ef141e 0x1bac37e8717110a) (w 0x2954713864512d2 0x60447185691c3a 0x14947ae89511326 0x1bac0f74181824a))) (q (q (w 0x15a43aa87530c8a 0x1c1c0ad835511c6 0x27540c082b3005e 0x1bec38b888512a2) (w 0x7be09285251eba 0x98c13784b90139 0x2754322866d18a2 0x84c0ed8260813b)) (q (w 0xc343b181ad0ce6 0x2743a886ed0e32 0xe7c1b983db139e 0x25444ea82b30e0e) (w 0x27652a88e3139a 0x87e33682691685 0x1c645c887891201 0x25fc10f87510dc2)))))))) (q (q (q (q (q (q (w 0x3ac2b28fbd013a 0x283c1c281ef12d2 0x222c3ff87c110ae 0x1bec38b888f1106) (w 0x3d744968707139a 0x14940928181005e 0x1d3c1398fbc813b 0x19143348b2d139e)) (q (w 0x25444ea81810566 0x222c1c282f7013a 0x14947ae86fd0e2e 0x6bc4e740eb824a) (w 0x1d547de849504e6 0x269439582f701d6 0xacc0178f5d13a2 0x254409289d50302))) (q (q (w 0x7be04e85c50a4a 0x273c20c861f1cf9 0xacc6288b2d0972 0x3a742848a5a843f) (w 0x283c55b87170d86 0x21e443788730fd6 0x30e4322839f043e 0x1bac708421f8b8a)) (q (w 0x3047de821f0ea2 0x3d7438381ef12d2 0x4944ea8181005e 0x27604e852512a2) (w 0x29543aa80eb12d1 0x149404e88e30ad2 0x1bac54d402f805e 0x15a40c4865f1c52)))) (q (q (q (w 0x3d3c490409d8706 0x2882060c1b5105a 0x27aa075c677084e 0xa9c1ee41818c7e) (w 0xa1434141ef86b2 0x6247e8421f8ec2 0x25243b6895a848b 0x13442638cfc84c3)) (q (w 0x176101805c84c7 0x205a139c1a71f45 0x31aa099c1330262 0x1f43178de903e6) (w 0xa9e47a88f1149a 0x31aa161c70716cd 0x1f44b98de91cae 0x4dc27d42e3927e))) (q (q (w 0x1f41c1cde905cb 0xfde49f89890717 0x247447c82c311b5 0x1f4316845c884f) (w 0x3c44081449f8832 0x177647c807d1bd2 0xb0a32fc6ef0ccd 0x106422b42c382e6)) (q (w 0x142c2f846698c5a 0x18b4583450b8d9e 0x10647b084588cdb 0x6945af807d1c0e) (w 0x36420446779ef6 0xafc2ff81990872 0x7d47668233051a 0x2dfc7768f530206))))) (q (q (q (q (w 0x182c4ca428d80fa 0x197c65642bf932e 0x11642518443002e 0x1c1c03e849f1f42) (w 0x183c475465f8832 0x197c79546cf91ce 0x4420546e98c0e 0x3c841da8f1e8e9f)) (q (w 0x267430a89948f0f 0x25243b489948f3f 0x266c65a8faf1556 0x25a2437cc6d0e2e) (w 0x25444bf89cd08e6 0x1c5a43cc9d1139e 0x246e37d88b1844e 0x14944cd886f0249))) (q (q (w 0x1c9c344859895c3 0x2a1e54382c5030a 0x1c5c47c83af1cbd 0x26540f186fb02fe) (w 0x2a1c4a48977132e 0x28b42b78ae1149a 0x266c092855b14e6 0x4967ab85250a0a)) (q (w 0x251446a8c7311e5 0xb844d98902950f 0x1dac44787eb0ed2 0x25b412388f495c3) (w 0x1fac3ff8a8715c2 0x365c4af4247911e 0x2cbe3b589471302 0x29cc2b1817f048d)))) (q (q (q (w 0x21e4597855b0ed6 0x223c442888310ae 0x3d5c2928c6d0e2e 0x25fc48d89cc848f) (w 0x3d5c29289cf12a2 0x3d1c219859890f3 0x295c0bf897b09da 0x156c5168a7309ae)) (q (w 0x49412388790ed6 0x2aa448a41258a0a 0x1dac37d87170ed2 0x3c49689111262) (w 0x3d5c29281250352 0xbc43c899a824b 0x397c38b47698a4a 0x78c37d83af10f3))) (q (q (w 0x25244bb899511f2 0x29cc7d7817f1f82 0x1dac2ad8a2d0ade 0x313a597cf570ed2) (w 0x297c4c088f70df6 0x1664259829903b6 0xf141a286a70d5e 0x5fc29e882709da)) (q (w 0x15bc0ae850514ae 0x156c3b58a4d079a 0x156c5168a731eae 0x1dac0928b2f048e) (w 0x246c49a41258ed2 0x49448889311232 0x4967128f57165e 0x1e0c1d086810ec5)))))) (q (q (q (q (q (w 0x195c71488610e32 0xd541a3835311c6 0x340c23f80c1068a 0x6d44a08de31efa) (w 0x2744349872b0b7a 0x213c44787930a4a 0x220c5078857110a 0x2732123c6fd0e2e)) (q (w 0x25444b482471c4a 0x91e292802f1336 0x37f44878b4f1b15 0x3d6412382eb0e0e) (w 0x49429289cf005e 0x22dc6cb88c4824b 0x3c6c4a442478ed6 0x14947ab886e878b))) (q (q (w 0x18a452c447f824a 0x11fa29ec65b0832 0x1dac26b853d0e62 0x3af223fc505024a) (w 0x283c0ae817f0a1a 0x1c1c4a287171106 0x156c3b58a730a4a 0x324c45f465798da)) (q (w 0x1dac0c982470562 0x31b438b888502ba 0x156c3b58a730cae 0x156c3838f7e8caf) (w 0x31dc79e8b908d4f 0x11fc39886568d5f 0x1dac26b853d1eae 0x1002092c505024a)))) (q (q (q (w 0x10647d0447f9ca2 0x3efc5e68cfd1732 0x14f62ad876f032a 0x23cc32bc17f1fa5) (w 0x1c5c4418a0f1e1e 0x3d6c38389530df6 0x25242ad895b1222 0x49429289510a7a)) (q (w 0x14944a8855b023e 0x34ac19880c08a7b 0x192467a840112d2 0x201c6038b610c96) (w 0x264c33a81491676 0x1e4c44289d513a2 0x215c6f18a0f111e 0x3d6c29287171106))) (q (q (w 0x321429e86fb024a 0xbc0928525139a 0x125c3648b9a8e63 0x215c0d786a30b02) (w 0x222c1c28883141e 0x6be33a86fd0e2e 0x131c22a84af0165 0xad446180790322)) (q (w 0xb644b481af0536 0x2694383872b1326 0x238c642852513a2 0x47c2b48fbd0e8e) (w 0x3d6c39885c50832 0x4944ea802f0a7a 0x1dbc5cc44978a4a 0x25823b4c99d0e63))))) (q (q (q (q (w 0x3e7c69583310182 0x301c5b089770802 0x19246f18b3b06e6 0x1e4c42b8a0f0c96) (w 0x223c44288830292 0x265433a86fb0e2e 0x1da45cc876f1332 0x2fe47a347699eb6)) (q (w 0x25cc5c58940900f 0x89c42789891f3e 0x277c37d8717110a 0x209e3b4855b1eb6) (w 0x2d84325864908fd 0x19d45968b3b180e 0x215c50783850302 0x1bec38b88831116))) (q (q (w 0x14f415981251eb6 0x26044d78fd08303 0x2394113818b09f6 0xacc37e81af0e2e) (w 0x6be6f489db1262 0x104c7a3843310a9 0x31ac6cc84ed17f2 0x37a40d7896b14ae)) (q (w 0x1da441381811262 0x3d6c383872b0212 0x18c424b855b0a7a 0x13c2294181824a) (w 0x3dcc0c041af88ba 0x10cc6484181892e 0x13b42098bf91e8e 0x24d47168d9912f6)))) (q (q (q (w 0x125e026832e88ff 0x273c092863108fd 0x273c7b985250302 0x3e92092c5250302) (w 0x14944c9899b1f6e 0x25fc6228a288303 0x1fac49682e5020e 0x264c05e8969111e)) (q (w 0x1bec6f487170a4a 0x11fe03e8525139a 0x9f40f581b90c81 0x2d8454b88c90856) (w 0x160c6228b3b180e 0x1fac2de86fb0cea 0x215c442884f111e 0x1c5c29ec883141e))) (q (w 0x264c5148b7e8c63 0x3ef424a86310ed3 0x25a40c089d508fe 0x27344c986fb017a) (w 0x83429289d114c2 0xc0c109024a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,421967749017621098016838501415330152333316),(2,309071608111263740474642383307061949402243750525288452),(3,1612345298226036774),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(23,1153060607861522519),(26,604186074244249544311061151885),(32,7261835529744121302002566739337220),(36,1040437629278322857),(42,17614319690372888063741565640026431525),(43,11208491143),(46,69822771817639228533178503),(53,1040456870329131143),(55,114852565098911131977130029),(61,936857587298934929),(66,544759511306622051278887469189),(72,389300641935207681905832873525591345864708),(73,14020088513050473963580),(74,370272078236985594391291418254612587675654),(75,62870046294216368882516103),(76,4422080338314117699579800034803847),(78,1139542662422470813),(85,1720442134375030846),(86,594279226874655873719299645470),(88,8892168410377017901201),(94,123158255804585),(95,1491011),(96,8458527407222744255625150104674310),(103,589432535275908059217956233132811147993141),(117,108203030288100962368938063),(121,999917328669073543),(132,67),(133,1135024764445753439),(136,1753254225954763819422961832527388271059811970501207703556),(140,75566055071188231870718099),(141,12953297046),(143,1876188),(146,139103657328727),(147,544759511011577729990475792517),(150,4612122903329062166566),(151,49187399129987718660769329979488239625),(153,3837341632337058996253),(155,887309742778679428),(162,232751467765222564116929134614),(163,86441664302022468498087962),(164,13909353997715435724841),(167,1135039063399309484),(173,34155991781777157042602025),(186,126455716831369),(192,76473044619843068949618752),(205,1612345298225651719),(206,15369732306),(207,77380587593330981445533858),(208,11806353092076256960529),(209,9335178524913699397813),(215,127557309071495),(222,10773132750418941878276),(223,10773348923201055662084),(224,10773389486384832880644),(233,810742502202318980),(234,1026915284316102788),(235,1026919682362613892),(236,1026919682631049348),(245,262460819745340580137078677510),(246,10847144907794660253702),(247,11806208965891655467037),(249,8892375574860163776647),(256,9076838540037728886919),(258,819750800968704134),(259,1035927981531660455),(260,1035923583082487942),(261,596742111554383391329491157126),(263,5071211541165059762146859344232488),(264,436884902009806879),(269,1108003719927357575),(270,1153045214430617760),(271,945896811228035281817214500927),(272,14020088509751603200059),(273,37782732329121247551463465),(274,869295344336420894),(275,113945095885364726040289321),(276,13577312602188096593959),(277,999917327058518166),(278,96768366002340),(284,307041168638452088749129302044),(288,1720442135247331383),(290,9003002006002027700374),(291,69291141326674479756845088310066225168),(293,14765072517),(294,102266259734690),(299,107598678058756990325727277),(301,123709488013469),(302,130870204740245898366582796),(304,9482765956958927716392),(305,981899629007347752),(313,132504104542371),(315,108210298305266000844955695),(316,114861087508177387602190381),(319,500951473975629049350865408353381369913385),(321,1396146124410445839),(323,128452426897000134244352014),(325,8855301951524280041616),(326,626467786099344741526698008738),(330,549707643026093256057979797638),(331,1080990916444233878),(338,11437373169107428777991),(339,633901773564526854409013329950),(349,277330607695589446404865884176),(351,1035953271506542656),(353,139099093852317),(355,127557309071505),(363,31434469625423263170797585),(364,134153573466293),(365,93091014645392451370721300),(366,1310865),(369,8855428040218010058804),(370,990892534208200836),(378,13208422760010325221414),(380,1387141674136010772),(384,37783101322570959992520752),(386,12617949348),(391,1107989974220185750),(393,1085494515534733448),(398,15237519568823500128294),(400,968374535937245319),(402,104465886920854),(406,210015110283326),(411,126035017979635242799349786),(412,1108003719927685303),(415,113945870671143168243367972),(416,67103094659984316997820566),(417,5132068668962635871980456785469597),(435,262462633392378466706752110620),(436,1139543211977179296),(437,307041168527758110209454997532),(439,8892344059559316570269),(441,13208377720165559099433),(443,1139514621251829917),(449,120958561304712),(450,3481969),(453,120958561362082),(454,13503521126143398363185),(455,9298023808193998979227),(456,34155991763765507312132125),(475,869299742987010207),(478,106113543618696),(479,860288145685758111),(481,13208337187768711503919),(482,8301791526421677801502),(484,1035950524204638342),(489,279805582186631672750512799761),(492,14130498728526183006240),(498,10738532375),(501,279807395833728110513388732462),(503,886398317425758372751909134373),(507,1080984868190289974),(510,9076653868809680478247),(511,118209782030471),(512,17614360255194815450199064448174727207),(515,887298196832829572),(516,896305396087570564),(517,950348591616016516),(518,124804368744580),(520,178125984538628),(523,1044949476517675141),(531,9334917280390713688092),(532,108202698242201285713911815),(534,1468220762757849094),(542,122060220784775),(543,1153045214564942031),(545,1035945575865442438),(552,135252212596871),(559,4280113035199211888657),(560,15053020595190753755202),(562,923326993851793540),(564,1085494518890414276),(565,932334193106534532),(567,1134987379641188476),(568,986377388634980484),(569,71951726661730808404745035325595099177),(570,119860593524899),(572,933444573054567718107344601165),(577,1103508366972870824),(582,108313439240333),(584,130302598054029),(587,74355948493304302285168775),(588,13577312602189103489072),(591,15369633961),(602,9003056068993060733037),(623,51509329287318229683920250671667920900),(624,9076843046387410346119),(627,11363649242107862032389),(628,1801489334743490578),(634,12953297032),(635,16376324229),(637,1802436),(641,16846323932),(645,108202919607636519708975187),(646,519993997083112900439873567604212576526389),(647,25233784933),(654,122060220711062),(657,123709488226454),(663,1891562427138105370),(669,16376357019),(670,4203844295167251296160060109234701265675812895),(689,139104395993245),(693,107598382910851808959569961),(696,15100878993),(698,117658348167263),(719,309519165997544756919495245870),(721,122060220252295),(726,12282232967),(727,16980345047),(735,12148080787),(737,15436906723),(744,8560081978854747472005),(745,107598678058758090038738980),(747,107599010140684363212816420),(748,9335065931073785004166),(749,4280140078241144389670),(750,990897482479697950),(753,132506520756388),(756,51509734935509093791522631834990166022),(763,108202919607636518030991401),(764,9482495749231247368342),(767,1071984270166769830),(769,125906229469331),(793,1139534413736353968),(798,11437445232199360487465),(799,1657386792460492841),(800,3969690555134157295794631275832246199942234148),(801,35062686128476479662981137),(810,13429734148748914294828),(811,1099002018901803167),(812,13429788191944442740780),(815,9335097462869789950121),(819,9335151507164830122189),(820,1031438677166071944),(822,125909249368228),(823,1135039063399170220),(824,1135037413527748780),(827,127558852845737),(833,13503521126143398363182),(836,9445818460806728515759),(837,1153045214564942029),(838,131957436235982),(839,131957436039342),(840,131407076245678),(844,262463237744553761983627837444),(846,37480722203630075017445425),(847,88517128732700),(851,139104395993293),(855,63477127803704675140899724013850591263),(857,115459167957130137305858087),(858,14429716639),(869,210013029818430),(871,1080990364875956252),(874,32039854985043497856811012),(884,9335133491665801912425),(911,945894395627069972385255710814),(912,262463237855265752723526688774),(914,257522057164172478927826354196),(918,1022576255403432186992226877477),(920,1139542662422732993),(925,1711436585126035516),(926,2535603289261842429467073706270749),(930,14020088513049668231213),(933,12953493673),(935,65894242622850079749456006),(938,1153060608667254972),(940,1031430429688086685),(941,9297839136966555172918),(948,1008899231706513438),(953,118210789040294),(955,8782570580117619737042018246213673),(957,126112335646474244),(958,3481897),(959,1787965337157812228),(960,1153027620096827559),(961,1751958533056086060),(962,1823994134176776196),(963,70126220802705890685010056),(964,9076897063191639769247),(965,563013732075798588),(966,1544786353395785750),(967,1720513058646966366),(968,8302039248048467902494),(969,3547445),(970,10957829906074121445417),(971,3318031),(972,3547409),(973,1396146124611772457),(974,3219733),(975,1080989267780247616),(976,3252503),(978,3350807),(979,1008926177124515936),(980,1387141674270367764),(981,3547423),(983,3252517),(984,419247151880939454853230208444748456411142),(986,3252519),(987,252559716987521837668862312452),(989,74357424264358147099312296),(990,3449129),(991,869299192425062449),(992,3547433),(993,1769972931565568044),(994,14352044320389790793794),(995,1783483730447679532),(996,14499618272979467206722),(997,1819512527466643500),(998,1842030525603495980),(999,14794766178158820032578),(1000,14942340130748496445506),(1001,170428262178854),(1004,35061247115800046077214740),(1005,130857387729111),(1007,9076667379610442629270),(1008,4612122919272450531357),(1010,3137847),(1012,7220847341088565082198787138027581),(1013,3547447),(1014,126035128804232467466305562),(1015,1711436585663029340),(1016,10920940888539839766533),(1022,609134207402548785087855706262),(1023,3547457),(1024,1711436584387518493),(1025,886458763938104537795170590758),(1026,206715971575849),(1027,1044958823239434375),(1029,12728730841903350251586),(1032,15385134060406556999730),(1033,9335133488913398808640),(1034,14610298737421724516418),(1035,468407350286786580),(1036,80273342496875),(1037,756685010740740136),(1040,1026900988382969956),(1041,1008928926910234782),(1042,125909182636167),(1044,132506252263593),(1045,123709487833223),(1046,11363649245956354228265),(1048,864771401797632064),(1049,1134987379439861884),(1050,1080944183911415920),(1051,262472305979671133941301526556),(1053,12950091770787864870978),(1054,963850593599782998),(1059,3514721),(1060,819735405523927094),(1061,1035908187637710950),(1062,114362498449541),(1063,3416421),(1064,4612194980714980483113),(1065,1605725),(1066,1026940575633997924),(1067,3383655),(1068,3449191),(1069,3481959),(1076,14429708433),(1077,1008886589873487968),(1079,5132046385739881734158487093248064),(1080,122060220211335),(1082,89464680070542517336350758),(1083,810728206269186100),(1084,4280113051143070212134),(1085,124826092403235885767155765),(1086,657604719426961424),(1087,1400686561704026167),(1088,1040435979809554582),(1091,3121529),(1092,14429905059),(1096,8486470663287281696936),(1097,881506399244266231986032812052),(1099,37783211921949166198513696),(1100,864791743903596608),(1104,3137845),(1105,2353031892268034546526051921018916),(1112,35062686155510172390711337),(1113,114856402354971225879380028),(1117,8855301925678172479529),(1118,1876183),(1119,4280113035200017334304),(1124,210013029621791),(1128,37783433390982034291671069),(1134,13208364209366676987945),(1135,16577429685),(1140,1085493419378786500),(1143,495449289687171103),(1149,11342708886),(1150,711649014467035166),(1156,1153027620096893087),(1159,141304224317621),(1161,14095005887903308455991),(1163,12282224776),(1167,1013431976714305617),(1168,126034354072493372836585513),(1170,4280113035199211896863),(1171,1153060607593316540),(1173,940942028867007175288410374204),(1175,33249260523596730044178473),(1177,287233222680611878381157646344),(1179,114861087508177387602452557),(1181,1720437186371239983),(1182,126459138875433),(1184,13134545706772720951337),(1190,132506655137927),(1196,210013029621815),(1202,132506520920197),(1208,8523220008206863573127),(1212,1108007568822427798),(1213,139103321735302),(1219,210013029638203),(1222,1099003665552130198),(1223,1134992872366907445),(1229,1157564208629153856),(1233,132506520920200),(1235,9003038028203050729609),(1236,1612420614974136387),(1237,1085493419378278533),(1239,887309742778802308),(1240,11363757363134139375652),(1241,11437373174605322534943),(1242,1071984270166909094),(1244,8560329705973257527462),(1245,135252682399907),(1246,574474000446768720772995268740),(1251,11363433064927097757716),(1257,35062685984358542002593809),(1262,35062685984358541532831761),(1266,9482765963555997745204),(1270,9003096605238333579460),(1272,1396163717401862163),(1274,11806208974138932191261),(1275,123159665098806),(1276,1720443783440949279),(1277,3383607),(1278,1720443783642275871),(1279,3416445),(1280,14056855885013754445856),(1281,1080989269927731296),(1282,1720442135448969278),(1283,1396183508611162134),(1284,14094708639879789994006),(1285,1396149973036736534),(1286,11437373172956055117855),(1287,3383679),(1288,3137917),(1289,1396151622304153638),(1290,1720439384924758047),(1291,83021986971678),(1292,16376283269),(1293,309520072839546484622080311376),(1294,25703645288),(1295,123705729663112),(1296,13208364209916567396422),(1297,3137913),(1298,309521886338974364513270726688),(1299,936835043887792261),(1300,106113677393950),(1301,675614717339238430),(1302,1153054010859307228),(1303,309514329740872984489537830943),(1304,176479804309566),(1305,13577312605488175251504),(1306,25233784931),(1307,7932847631706153353351),(1308,77380144848951916751347888),(1309,2287643992259098345492),(1310,1049444273005002792),(1311,9335151512112632447172),(1312,9003074083391570215081),(1313,197370525368382),(1314,9076843046387410722982),(1315,250083535267882063511752671273),(1316,127008023134358),(1317,210015110414430),(1319,1108009217821393055),(1320,134155519803597),(1321,210015110414398),(1322,140754468380829),(1323,14765670581),(1325,1720442134173589559),(1326,1720443783441031223),(1327,3468280652822214918176),(1328,1035953273654026336),(1329,4612077867332318527519),(1330,88521222651934),(1331,19647258425752038611853334),(1332,1139534415414280396),(1333,869296994543542434),(1334,1843405),(1335,9445818439364976648352),(1336,132506252222621),(1337,1153054010859290784),(1338,1387138925356941332),(1339,14094708648675883016214),(1340,1153060608666992819),(1341,1657386792192180272),(1342,262470492037476332793191841836),(1343,134153036538003),(1344,9445818439365111021737),(1345,968383332164452484),(1346,1044935730206638215),(1347,792336033003343697522104655912),(1348,9445872513900344999997),(1349,1396163716931960851),(1350,16376365271),(1351,4563995297958101316666414990893084),(1352,562997785868541983),(1353,14429716627),(1354,87421711728776),(1355,1720437186975481918),(1356,16980345042),(1357,16980263069),(1358,756693250768879644),(1359,127557107761288),(1360,105015844151461),(1361,3416373),(1362,139100503318685),(1363,4058707070319363227680),(1364,1026920232789540996),(1365,810736450055700532),(1366,963858837386477632),(1367,1860048775423967294),(1368,2535588436701712375976671587041316),(1369,9445818463006959730857),(1370,15570641059),(1371,3449209),(1372,3088705),(1373,35062685984358542472372253),(1374,756683909819277361),(1375,9445872513900143747260),(1376,123705595445384),(1377,1013428126947205270),(1378,210013029883966),(1379,116010759012502),(1380,210013029646387),(1381,8302039255747332260001),(1382,1153045213624926301),(1383,4169428083102393548848),(1384,860291444891771038),(1385,4612154444469372362783),(1386,4280153589040026353712),(1387,131407076188334),(1388,77380144857964063808397509),(1389,1153054010858872992),(1390,1153060608667254963),(1391,118207634505758),(1392,34439453701947103407599661957035897729298679111721),(1393,1085473624411127944),(1394,2398346975799809458208),(1395,37783433305389451108974621),(1396,103366240837765),(1397,11806353092075787296797),(1398,12148088965),(1399,1679517),(1400,8301791520372753137680),(1401,1711436585662906428),(1402,106389051217826614903808017),(1403,1711436585663037500),(1404,14020520895449146540148),(1405,134155788238981),(1406,37783433390988083551780924),(1407,1860055372090761247),(1408,114852565098911132782436397),(1409,981890832444645522),(1410,1396151622304178198),(1411,127558718603428),(1412,13540387581146570522690),(1413,2271904730338006202848682145497134),(1414,1441205211434975263),(1415,468426042454237222),(1416,14020592970635370512500),(1417,623995533130310267332200071364),(1418,1139514621721690274),(1419,11363716799950899028004),(1420,63145550647122476797166260155119534116),(1421,1396149973036736550),(1422,309521886228262374873621823536),(1423,89464348029142593159110694),(1424,89464680070535919931039782),(1425,76171218997795045942567068),(1426,208915598770268),(1427,1396151622304178214),(1428,134155184079029),(1429,4612122897831168360479),(1430,1657386792527913008),(1432,8855464076159572877366),(1433,127008694296791),(1434,287221736446443471758726299680),(1435,287221736446443471758726266900),(1436,633901471333153050184327495884),(1437,1612350795918647366),(1438,7748821340808228381947603509018673),(1439,1396163716931960863),(1440,114852565098911131373248581),(1441,1098981675453816996),(1442,122060220711071),(1443,1134994527406293116),(1444,107598936367221066481573956),(1445,869298644079460514),(1446,4612100397425888780319),(1447,134152566751405),(1448,1860038327513047062),(1449,77380144655277888233537695),(1450,114362498031749),(1451,9224227824150620070042),(1452,11437373174605322436639),(1453,1396146124611698710),(1454,16376283229),(1455,1044962122512277637),(1456,210014103625815),(1457,14020088509750529458227),(1458,15369732229),(1460,100615985537171),(1461,824246153520529555),(1462,113260906021007),(1463,8892267485169968095374),(1464,139102315258013),(1465,8117553784115428581533),(1466,87421241925768),(1467,11437274089915827929119),(1468,14020088513050473963612),(1469,135254830145686),(1470,14020088513050473570349),(1471,1384608),(1472,11806208974137992675345),(1473,7084252354570109820981),(1474,76171329511625752231428252),(1475,37783101313563761341874224),(1476,9003056068993060806820),(1478,16376324292),(1479,72846082535909922618753184),(1480,1720442133703827487),(1482,633901773896676373164203933900),(1483,13577312602189640368176),(1485,1720442135448969310),(1486,2150128559605231334346751075393563),(1487,1153045213624926303),(1488,3121509),(1489,13171538285660035973180),(1490,9076811512392852299974),(1491,37783101291024319976538160),(1492,134153036554421),(1493,1108009218089869510),(1494,118210789040275),(1495,126035128867289459990429732),(1496,12654889808667544379414),(1497,77380144655277889642840224),(1498,262472003526792244406432153644),(1499,77379554359460933129224351),(1500,8855482117500010045603),(1501,33551491928950896100589612),(1502,1153045212618539184),(1503,1098977826827403397),(1504,15100797078),(1505,118209782218888),(1506,1720443782971187231),(1507,13208377720715449483334),(1508,13208422761659592663110),(1509,1153045214430601376),(1510,1153060607928934560),(1511,1139516821281816738),(1512,9445746393866908729503),(1513,9445818456958974943392),(1514,9445746396066401747101),(1515,1310853),(1516,9445602264932722991264),(1517,9076897068139576467606),(1518,1040435979809603759),(1519,1441187618913443888),(1520,1085473625552068770),(1521,1715907196317302832),(1522,9076843046387410083975),(1523,9335137974922383736992),(1524,127008694263967),(1525,15235195044),(1526,8781690634858913120422),(1527,14430011573),(1528,1013430327111630998),(1529,8043748802220791185540),(1530,131956697014313),(1531,9445818439364506919072),(1532,123709689569415),(1533,37783211921961261162004511),(1534,9298023808193663434908),(1535,125906363785349),(1536,1153045214563803169),(1537,1108016912255041711),(1538,1107986125795221654),(1539,13208364209916567396390),(1540,1044962121102721159),(1541,963870386419851397),(1542,1134995077698977916),(1543,1080943079768596521),(1544,14094420458438885359667),(1545,1153027619761283231),(1546,8117414159882596360325),(1547,63472786966907651102848931733105393708),(1548,15503909011),(1549,342311506240749574),(1550,1085494518890414216),(1551,106113677393948),(1552,262470492037476332793527459884),(1553,1153045214430208095),(1554,981897982156111924),(1555,1135011022027219100),(1556,9076870068535266418886),(1557,945860547475350514149565907006),(1558,134154512572549),(1559,12282232991),(1560,1085494518889906311),(1561,1720443782971269151),(1562,9297978754048064987190),(1563,9297978755151536250903),(1565,604186074354943536044875022504),(1566,8486322015906839584791),(1567,7896021713497137275014),(1568,1720443782971244575),(1569,14094467253),(1570,1396163716932083743),(1571,139103590686935),(1572,16376283205),(1573,4280113035200151650336),(1574,8412679160296561352741),(1575,4280113035200017203231),(1576,111225344855152482161532969),(1577,1080990366486618164),(1578,8560113498003617153156),(1579,981897982156128310),(1580,1098978926540431493),(1581,1080989266974941236),(1582,1080989267109158966),(1583,1135039062794535017),(1584,131956831232101),(1585,810733703222796349),(1586,63777589254200074196631684),(1587,16913301621),(1588,950367834143244420),(1589,990891434696556676),(1590,15302295669),(1591,824251100920053800),(1592,824257697989820468),(1594,210022760923198),(1595,1441187618913255455),(1596,74357461319995124302078087),(1597,1139537163991171100),(1598,1950157049103310870),(1599,1135026966690889852),(1600,107600485893721058859302980),(1601,1080994217999302821),(1603,134153036587189),(1604,127556637491333),(1605,210013231210558),(1606,1724914395572043808),(1607,11806425149670160670752),(1608,1035947774888738918),(1610,968371787091099795),(1611,968373436358566035),(1612,8892402627796626940069),(1613,1040445876421034153),(1614,9335137974922786513058),(1616,1026918033095172228),(1617,115461677146725808306569278),(1618,108202698242201285109932073),(1619,1720435537305067551),(1620,1013430876330262687),(1621,132506252247209),(1622,16980263117),(1623,9076622340864584368191),(1624,981897982156210240),(1625,1396183508611162150),(1626,139104395993248),(1627,1085493417432490153),(1628,1657386792460812368),(1629,122060220588179),(1630,968383331761438748),(1631,122060220391559),(1632,15101075592),(1633,107599010140684363347304516),(1634,13135216812939207835715),(1635,1711506404651393084),(1636,1711436585461653564),(1637,14765711541),(1638,968387732626989206),(1639,14020088509750529450013),(1640,127557308579973),(1641,14094344325),(1642,1711436585461653596),(1643,210014908588079),(1644,9076766473646994022559),(1645,1035953270835454006),(1646,10921215642751927107592),(1647,1720545485649223727),(1648,127008492937426),(1649,11363649242107862130708),(1650,995408230879887496),(1651,1153045214430625985),(1652,13134604256868827963428),(1653,113945095885355380191453225),(1654,11437229051170506792998),(1655,9076897063191639769238),(1656,13208337187768711176199),(1657,122060220399751),(1658,139101174423733),(1659,107598678076773038438522948),(1660,107598678058756989990314020),(1661,118211661512887),(1662,981897982156013608),(1663,25636462686),(1664,210014103691358),(1665,107598678076772488547999780),(1666,210013029670971),(1667,13909394532861196697679),(1668,87421308928054),(1670,1040432131183288470),(1671,1441220604597854240),(1672,120960373522613),(1673,108312969494662),(1674,76473450488747290592059524),(1675,940927521757207821935511511076),(1676,10738720915),(1677,15503909014),(1678,968378385771700374),(1679,134155184300228),(1680,29233467219286267020100236437038163127508077264902),(1681,122060220710935),(1682,118207567093831),(1683,107600485893723258083909700),(1684,118203875909655),(1685,210014103388219),(1686,9298258014618626179228),(1687,8892344050210917433480),(1688,2150098845719558045365482201071620),(1689,6198808639032118452264),(1690,277332120402588641210264829996),(1691,8892375605650314944687),(1692,981902380337037398),(1693,118211594346631),(1694,12617949344),(1695,4501428928088392564768),(1696,86321730297992),(1697,16376045731),(1698,609139043437913678974176051366),(1699,15503966423),(1700,1044962121573073032),(1701,886432171444096440866301599782),(1702,122060219670551),(1703,1085494518219407496),(1704,15503908887),(1705,14429610120),(1706,756685010942083112),(1707,2941239),(1708,14942340134597927993410),(1709,9076883579334148350118),(1710,8228216242957416915008),(1711,11806208975238779363357),(1712,824251101524033576),(1713,1098981675319541929),(1714,9335178535359059173437),(1715,1080983771162443888),(1716,19647332235249081641074710),(1717,14429888645),(1718,127008492937366),(1719,1108003719927685279),(1720,1044949476047986823),(1721,113949191274209475752812582),(1722,609136625549358428175966994566),(1723,277331515939669825596911108140),(1724,127557309087877),(1725,4280113033550414364694),(1726,8523395679379461947524),(1727,1310743),(1728,1468220762757849127),(1729,11437445232199360462895),(1730,11437445226701466550279),(1731,124825760307802113051123753),(1732,14020088513050138124341),(1733,108313439436965),(1734,1153045214564835488),(1735,140752589545631),(1736,73752777035749226500964513),(1737,139103322169525),(1738,756692158707171368),(1740,16980385988),(1741,5903480578322597339189),(1742,25233784885),(1743,7708197100478707247403394881036341),(1744,14429905056),(1746,15100993695),(1747,1085469776657326242),(1748,9297915703655429546024),(1749,7932856639454627004456),(1750,1108007568553951415),(1751,131956697530473),(1752,626455997522892332621903347847),(1753,123705863176220),(1754,10738606213),(1755,11437445230550093045801),(1756,7342560826347343609896),(1757,950348591616041092),(1758,14093821435703349223455),(1759,118208238518407),(1760,14429520007),(1761,1720443784716410942),(1762,1310855),(1763,981897982155915292),(1764,9445818464106471358633),(1765,12282232979),(1766,12617949362),(1767,626471413245770012427306827944),(1768,135254360244374),(1769,11363649248705133297709),(1770,74357424264358147300638888),(1771,127005875314835),(1772,134155788320978),(1773,69520245214845237038596230),(1774,1153060608667295932),(1775,9445818463007429894320),(1776,28253782120),(1777,13208332683068834127879),(1778,1153054010859307168),(1779,1026921332502495364),(1780,1802373),(1781,3088695),(1782,1396151622304153622),(1783,10920936392637465042952),(1784,11342708869),(1785,1098986623591686278),(1786,12953313430),(1787,1108018014988288207),(1788,16577691858),(1789,999920077985431702),(1790,12148162724),(1791,4280131071041755430980),(1792,62129655554115),(1793,1013431976714305681),(1794,35062685984354692638171165),(1795,1876115),(1796,125906699329705),(1797,1040449725517054102),(1798,1228933),(1799,27918237800),(1800,1876178),(1801,23958814824),(1802,131957436039345),(1803,70126147096801536703266948),(1804,77380144848956866029813934),(1805,14020556910502270107708),(1807,134153371984027),(1808,1384598),(1809,14899929271),(1810,16980517093),(1812,1139548160517439645),(1813,4280113025852893331464),(1814,16980386002),(1815,16979828869),(1816,9003096605238199337156),(1817,1108003719927685270),(1818,869299743725289634),(1819,10671538321),(1820,74357830281905344559308966),(1821,16376283341),(1822,1085495068646211720),(1823,11806208975237504303121),(1824,134152566751293),(1825,37783211921949165862780957),(1826,15101173956),(1827,1108007568553951367),(1828,11806353092075787255839),(1829,131957436178606),(1831,139099496538217),(1832,210014103412795),(1833,9445746397716004724893),(1834,68726456827966),(1836,11363757332347545362452),(1837,135804988334248),(1838,93091568047714663261249556),(1839,1697908740726382630),(1840,15369732311),(1841,16980304077),(1842,16980304029),(1843,1044953324808372359),(1844,1396146124410314774),(1845,10738647175),(1846,10738720903),(1847,1139534415682830529),(1848,1099008066820260004),(1849,1013431976714674336),(1850,1040435979809603750),(1851,27649802344),(1852,24093032552),(1853,16376365203),(1854,1044962121103302852),(1855,11474424316780132057138),(1856,111225344864159681416273961),(1857,118209647952019),(1858,15101075589),(1859,8264843959344669630517),(1860,139103322169540),(1861,1026943871617933408),(1862,127558718456006),(1863,132506520838351),(1864,1044962121103302792),(1865,17613609726801645310645872814238875652),(1866,680116117272256567),(1867,1040432130579267720),(1868,123707340431519),(1869,711647912471830561),(1870,1396180210076278806),(1872,87421711614087),(1873,16577609924),(1874,122060220711095),(1875,11806425149670295044137),(1876,15385147558008279416877),(1877,14020088509751603486811),(1878,8265010639264086229046),(1879,2150158270771006118243477641109550),(1880,15100797064),(1881,14429905032),(1882,99517749076101),(1883,1108003719927611575),(1884,1720443784716410974),(1885,37783211975992361860980765),(1887,12282405028),(1888,20871807080),(1889,17614340000011127101951973209923690502),(1890,134154580041892),(1891,1720442135448657967),(1892,8302039248048468779060),(1893,262474118076930293647676858374),(1894,1044934630695026821),(1895,1108020211259728038),(1896,262470492332655769768214151186),(1897,93091568245876895357747245),(1898,262470492037476332793661743148),(1899,63478060952963170955203656505872597052),(1900,14094753691269427855407),(1901,13577312604388730470447),(1902,1085463728806461576),(1903,5192923329041194462796328870584482),(1904,132506654990502),(1905,63145550647122476797166260155119796292),(1906,8412395414831426732062),(1907,881448370804924729788666912809),(1908,115465993126336620609208367),(1909,111225344864161882049978405),(1911,108203030288100962167349295),(1912,810735354235617332),(1913,20771398479259925756917312190813782062),(1914,1013431426018943123),(1915,34897321281830441369981017766758135176786583257119),(1916,1950122964242849814),(1917,9335065932723052249140),(1918,8560325195776425787526),(1919,36876296250373398803759142),(1920,279808000481105357465559973932),(1921,936862535101046920),(1922,9445818456959310471328),(1923,9445818463007429730480),(1924,8117553768722198667404),(1925,11806425167262682431505),(1926,15680241428791619616816),(1927,14093821435702678134815),(1928,864778549764063296),(1929,1950094376470749206),(1930,9076843046387410657446),(1931,5192905994554511962466671706652840),(1932,206716575555625),(1934,1153054011261837488),(1936,8560158547195238596744),(1937,1026919682362122292),(1938,1080962877890568244),(1939,1040437629076996243),(1940,1080990365681262694),(1941,131956832239721),(1942,633901773675301922483341738146),(1943,9445818463007429484711),(1944,9076653868811560468639),(1945,7748182557097831983063236356874284),(1946,1044962120431427623),(1947,100616052662408),(1948,12282224785),(1949,633901773896676373164203933905),(1951,93091568025196665124528169),(1952,10738647173),(1953,74357719601440902302277839),(1954,8621046651157975999391358970568708),(1955,127557309087879),(1956,123709689569413),(1957,257522661627091298389806432294),(1960,87970997739653),(1961,1139510223205376162),(1962,1026913084621266974),(1963,126459139391593),(1965,131952670482535),(1967,124807321936022),(1969,1035953270701236276),(1970,1153054010858872991),(1971,126459139350633),(1972,1153060608063275196),(1973,131956697489513),(1974,1080990366486569012),(1975,633901773675297423283573186764),(1976,9445872510601273245915),(1977,16980418785),(1978,8302034753246746378385),(1979,1139532215585407016),(1980,16979828883),(1981,15504023716),(1984,9076653871010919268502),(1985,11363716799951167463444),(1986,1044961022732017800),(1987,125908712800453),(1988,125908243038405),(1989,1139532215585505332),(1990,609136323133350497794323972231),(1991,69823804992959184500867207),(1992,8782563163660870220426469651685405),(1993,126038633730647414276530217),(1994,1032510909800857412434148163637),(1995,8523265057398753345686),(1996,11363649245956488470569),(1999,9335079445719414120616),(2000,16980336836),(2001,132504104542374),(2003,1098986073970106534),(2004,105015575683230),(2005,9224480056517353636003),(2008,107601666449312979251273769),(2010,422001312409952253459130805038947722625053),(2012,1085495067438268552),(2013,72846193355999146658308192),(2014,1139533865859792992),(2015,1153045214430617793),(2016,9335137995266166931520),(2017,633898146602645627224366383278),(2018,65894242622850078675615876),(2019,9445818456958437687455),(2020,1153054010859069609),(2021,71951727255945049576276603850111492137),(2022,1441187618040913952),(2023,604170054205756772854115074079),(2024,1098999266230403222),(2025,1098999266230403231),(2026,1026941673601933480)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2690459 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28b441484ab1b21 0x1c1c282847f996a 0x18c6292899b0ab6 0x23ea413c181024a) (w 0x14f447c817f1e22 0x1c5c441885701d6 0x26642ad8de9041a 0x1cc44ca899d0df6)) (q (w 0xebc0d688a28a7b 0x1bcc20789771bfa 0x295c27d858305ca 0x19d429e89610bba) (w 0x26744ca86fb0b7a 0x1f46f48731123a 0x6042ad8109024a 0x31aa0c0c8271e56))) (q (q (w 0x7cc76e8fbd038e 0xb04317807d0d12 0x1a620f9c92d1ea6 0x1a7c6e984e71a0a) (w 0x27c4065850901fe 0x311417081e703d2 0x27441cf8b27160a 0x1f449683828583)) (q (w 0x117420d81368a7b 0x14f409bcfbd098a 0x1e4c50782c112fe 0x1c5c44788830fd6) (w 0x7cc317807d12d2 0x14944e686fb125a 0x103c6408edc83e7 0xb044b4890f1ea6)))) (q (q (q (w 0x1fac3c9884f141e 0x1c5c44788851106 0x14942de86fb125a 0x24b409b42c180fa) (w 0x1f4160897f0a7a 0x14944e681f30c5e 0x7ce1aa8d5e826f 0x32c59d850716a1)) (q (w 0x1f409b89d50206 0x1bec38b888310ae 0x1aca160c525139a 0x2404603850701c2) (w 0x283c78786751676 0x1bec38b888310ae 0xb044bf852513aa 0x149453089cd026e))) (q (q (w 0x4de0848181024a 0x1ffc507850d07ad 0x1bf438b888f1106 0x3be445542c182ba) (w 0x1fd444186af0e2e 0xa9c2c180d316a2 0x5740bf839f0582 0x1494383876b196a)) (q (w 0x23ea153c55b024a 0x283458280ad0196 0x1bf438b888f0fd6 0x2d42160c39f0a4a) (w 0x2a5a286c58301a6 0x242a283cb3b0a0e 0x283c286850705c6 0x1bec38b888310ae))))) (q (q (q (q (w 0x160c1e942e3873e 0xc2448188c5068a 0x1bcc0ae817f0326 0x25ac4ef8a5716fe) (w 0xa9c1cf82c105c6 0x156c0c081250e0e 0xf2441442a7826e 0x10cc6c842c1945a)) (q (w 0x1c1c51688290582 0xb0665a876b0ab6 0xb8e09b81250a0a 0x19040f582511659) (w 0x301c5b0842b07d6 0x261433a8b3b01d6 0x213c2de86fb1312 0x220c5078857110a))) (q (q (w 0xb921e9c88b070a 0x37a41e98e9911e2 0xe641d083a300fa 0x156c37d8717041a) (w 0x283c28383f687a7 0x156c38b888310ae 0xe2a1e9c3d30df6 0x156c1e989811262)) (q (w 0x60409282a705c6 0x3caa0c0c1370212 0x141409b81810582 0x133c0084137824a) (w 0x18b432f4181898a 0x4dc0928505054f 0xd4c7698b2c826f 0xa9c39842e3855e)))) (q (q (q (w 0x49428289971f82 0xe2e09b8525139e 0x62c7bc8df11095 0x30f21e9c8e7151e) (w 0x3e4458288e70586 0x4dc49a89ad0622 0x7ca1fbc7eb0716 0x3a641e989050746)) (q (w 0x223c3ff83f71306 0x276437d838b0e2e 0x14944e782c113ce 0xf4e09b8505024a) (w 0xc244828345189d 0x2dfc379815d02fe 0x1bec1e9896d14ae 0x156c092870713b2))) (q (q (w 0xe2c2928137139e 0xa9e2828125054e 0x49428282c10dd1 0xa9c09b8525139e) (w 0x4de73d886a824b 0x80c2d680e50bf1 0x3e547da897f026e 0x22146f487eb0f26)) (q (w 0x1c1c0da8717111e 0x1bec4e889a5024a 0x2744718951139a 0xa9e292802f0eda) (w 0xa9c4b4837d1651 0x21aa153c5250e0e 0x40408380db00e6 0x51c39042c18b5a)))))) (q (q (q (q (q (w 0xfc6088ce30256 0x2c840ad821903b6 0x5740c888c3056a 0x31144bf87130582) (w 0x27444d281250b06 0x1f043f581b50a4a 0x283c44787930f56 0x51e37d87171106)) (q (w 0x25fc1708fb51059 0x1e4c0a38a290582 0x6d438b888f0fd6 0x254437d89d1134a) (w 0x1494017876d13aa 0x28a40698e68828f 0x1c5c44787eb1a7a 0x25a41848ead05be))) (q (q (w 0x238c1538747028e 0x1bec383872b013a 0xbc3b68525139a 0x2d5a04ec5251326) (w 0x1ca41b88147876a 0x31120adc1f91e42 0x387c0ad897f1d82 0x25a4313807d0ed2)) (q (w 0x1bec0928707017a 0x2742928993139a 0x95c0b0836a813b 0x349c186415b87aa) (w 0x13ec32286f3081e 0xa9e383875714ae 0xb9c0ee815b07b5 0x26cc5ac839d0da2)))) (q (q (q (w 0x1e426d8e9082b7 0x5ac7e988c31f7a 0x188c496870702ba 0x3f4c04d8fbc8583) (w 0x1e40bd84db0166 0xf6c14d82b11186 0xb0c47140b38582 0x2cc480892d06d7)) (q (w 0x1c1c1cf850d1202 0x220c4a8892d024a 0x1bec38b888f0ffe 0xbc3bc8525139a) (w 0x39f2059c09d079a 0x24847de840f098a 0x188c4a889cd1f2a 0x104c6fb801686e3))) (q (q (w 0x37a437784ed0816 0x15a454d8f7909f6 0x25a41b8835511c6 0x1bec38b8885125a) (w 0xf340178779139a 0x2cc4bf8713013a 0x3f3a1b8c1250a4a 0x2a9448088e302c2)) (q (w 0x25fc38983710f12 0x24b409287070166 0x27429289cd0df6 0xf5c16089008167) (w 0x1494067839f0a1a 0xd5450787ff024a 0x11642188fbc819f 0x1ac4de8d131bd2))))) (q (q (q (q (w 0x189c4968dd71d2e 0xdac480406b80fa 0x1ac4bf850d019e 0x274496812512d2) (w 0x1c5c441888f0166 0x1ae29289cd0df6 0x24b409286270519 0x2741e6806b0a4a)) (q (w 0x1aa47b8406b8166 0x116c2ff87a70d56 0x4dc21c81fb153e 0x3eec03e8fbd1bd2) (w 0x280c74586070e0e 0x1ae092852500d6 0x31147da869f084d 0x42429282e1105a))) (q (q (w 0x26544b081b51332 0x3e3a04ec06b0e62 0x36644bd86ef09da 0x25dc6f488991c5a) (w 0x1cc44a4891d013a 0x4942ad852510de 0x1c5c44787930fd6 0x1e4204ecc6d00d6)) (q (w 0x2b84158896b02b6 0x15bc543824719fe 0x62c0bf81930d4e 0x1cac3b58cb5145a) (w 0x2744418a0f0ab6 0x1ffc3f58885109e 0x1ac6368717111e 0x2c140568d7e8167)))) (q (q (q (w 0x245432b88f4819f 0x2cc28680cf026f 0x220c2ad85250e0e 0x1ac38b888f0fd6) (w 0x15aa04ec09d18da 0x1bac20789211aca 0x156c3838e2d1b32 0x3947c640b3909e)) (q (w 0x251c067c20300d2 0x26020adccfd1036 0x2cc42a8821019e 0x13bc276841302b6) (w 0x38b46cc86e50dde 0x221404e855b1bd2 0x4940358c6d0e2e 0x1a47c68c248167))) (q (q (w 0x1bbc27684130406 0x24547168d9912f6 0x156c6f48c710e26 0x49404e80b312be) (w 0x3c44409409d80d6 0x37a462288f902fe 0xa5a059c55b12c2 0x33e03e862718aa)) (q (w 0x25dc38b8deb0165 0x1cc448e8de9019e 0x494636855b0c62 0x2a22059c09d00d6) (w 0xe7c2cc83d70e4e 0x3d94414815d0956 0x14143b58cb5145a 0x33e035855b0e0e))))))) (q (q (q (q (q (q (w 0x1fac58280ad07c9 0x1c5c441850d111e 0x1f4067850d026e 0x1c5c44788830ffe) (w 0x31b42ad85250e0e 0x2b6059809d00d6 0x156c383876b08fd 0x1b9431384e08167)) (q (w 0x2ee442440cf8dde 0x38b427780cf12f6 0x2b46f480b30c4e 0x156c0928505013a) (w 0x804658409d80d6 0xa9c58a841312f6 0x1bec38b8885109e 0x3664092891d132a))) (q (q (w 0x68c27686ef0dca 0x2742ad8a570dd6 0x37dc56540ad80d6 0x156c3b58cb5145a) (w 0x4de21c88068167 0x31ac6ba84311f55 0x1bbc37586e5026e 0x4de6f48a5709da)) (q (w 0x56e3ab8c830619 0x68e4bd8c791629 0x12c445f815d0b65 0x3eac30282b30df6) (w 0x69c49f89111262 0x11340ad83450346 0x104c0598137088e 0x1bcc37784ed015a)))) (q (q (q (w 0x3e7c6cc86e50dd6 0x494383850514ae 0x2b6035809d0ab6 0x38b40678d4312f5) (w 0x3c547d540b38e0e 0x33c209897b034e 0x366437286eb0dde 0x33e31387071c5a)) (q (w 0x49404e80b30159 0x25344bd409d80d6 0x4940678e4f1b5e 0x1dea035c06b013a) (w 0x108c2f3409d816e 0x1d0c01740ad83a2 0x10642ef8f73023e 0x187c33b85c10e0e))) (q (q (w 0x20b2017c06b024a 0x3bda035cce30e42 0x14343fa40b3958a 0x33e1cf8946816f) (w 0x1bcc714848b02b5 0xe245b884fb0dd6 0xbea092c7070ad2 0x1ecc0dd87c3068e)) (q (w 0x374c38181ed0f6e 0x2c6c4f8831701aa 0x35617087eb0f26 0x276a09bc0e91491) (w 0x189c300415b9dce 0x221c38b41a3886a 0x806275851a83db 0x91e4b78d891331))))) (q (q (q (q (w 0x184c146ce2112ad 0x3a431c86370be6 0xe542b78766852f 0x278a115c3250456) (w 0x2adc38b86131492 0x147c2b78cff114e 0x18dc30985da854f 0x13ac15342c18c72)) (q (w 0xa9e07487150dfa 0x216414b8d1b13c5 0xe540ed8763114e 0x18ec175830f0656) (w 0xa5e07487150c6e 0xa5c4b782a70519 0x30a2146c98501d2 0x1b7428d42978d0a))) (q (q (w 0xdae07a8b7a854f 0x27121b8cd79080d 0x19742b6428d851a 0x13ec37784ed0bbe) (w 0x32621c5c4191c22 0x8ec23184cf0d22 0xf960ee8e9287a7 0x1dfc40a85470ef5)) (q (w 0x43419b43f78212 0x162c2a785b2821b 0x109e2c88f74866f 0xd062c883410b65) (w 0x2782215c0e9065d 0x1a82223c9d71346 0x3bfa23fc6470c2e 0x2f82245c3ad03ce)))) (q (q (q (w 0x2fdc5a98bb706da 0x141e1478bd889c3 0x1c9c26b819d1e75 0x14f638384ed0aa2) (w 0x147a2edc5510b62 0xbc4c845dd8dae 0xb5e0b582d68bf3 0x3b3a2edc5890bb5)) (q (w 0xbc49446318dae 0x154429e85b88c83 0x146a29ec1950ede 0x163421f4657885e) (w 0x195e2c68656887f 0x11a232fc58d1b19 0x359c648840717e6 0x1a2600b801b0022))) (q (q (w 0x1a664a786191381 0x1762354c7151d6d 0x16b45e6855b043a 0x14f60ca853d0ede) (w 0x1c4428d86ef0c09 0x1aae0da89328bb3 0xa9a357c4071d11 0x2f3453442a78dae)) (q (w 0x1dbc0ca865f0bb6 0x148429b85968d67 0x3bc20346e98a3a 0x191c3d8473181ee) (w 0xd2c5da47438c9e 0x263c4ba476986b6 0x173a3bdc8bf18c6 0x229c427885907de)))))) (q (q (q (q (q (w 0x3ae433a8b87114a 0xfbe32386ff0b7a 0x13ec27f85330ad9 0x1e445b45338e1e) (w 0x22bc06c887c8f63 0x4046e2807900e6 0xe041db47b3820e 0x3e1c2ac84f88f6f)) (q (w 0x204e1b08f3e900f 0x205637086eb1945 0x13cc17980ef0185 0x1b9c379851a904f) (w 0x1024205851a90c3 0x221e2b78e5490df 0x228e1cf871b1639 0x24aa487c6fb1bc1))) (q (q (w 0x243c44d86fb1c26 0x2adc74e87169233 0x246e3fa87f913f6 0x19663e688650cb1) (w 0x842432c3550421 0xbc45f0421186ae 0x24ce3dd83f9123b 0x26f24bdc35707a9)) (q (w 0x7e41188a8500e2 0x6ac300499b9bae 0x1c4421a89ad834e 0x86c1b849bd9252) (w 0x10d43888c1908a6 0x276e017896686e3 0x212a506c55308e9 0x9cc024893f0cea)))) (q (q (q (w 0x540078019047a 0x69c5f64a4d8492 0xe7c4244a598356 0x641ca842b14d3) (w 0x10ae00a800f0352 0x1d8a506c5611419 0x2a1637c871b143a 0xc32543cc6315e5)) (q (w 0xd141ab89150e1e 0x20da544c1a50352 0x20ec2c34a8f8902 0x10ae0d3842a8b0f) (w 0xacc23f890f10e5 0x189c410893f1036 0x3c00c861f0c46 0x1204779483b802a))) (q (q (w 0x292c1cc83a10e6e 0x283c542871b15e6 0x2084442888313fe 0x26f45448f7b0e2e) (w 0x5400780191076 0x1be449c8923034a 0x186455a89109077 0x64439cf7b1042)) (q (w 0x181c0d28015001e 0x1c4c798483b9076 0xe7c1d1884911e2 0x3c0d48019072a) (w 0x24d2487c1a7002a 0x64418883b9076 0x20f2552c015001e 0x5400c800f0856))))) (q (q (q (q (w 0x283c53b88488857 0x220c06580e90fd6 0x12c438b851d111e 0x208437d842b0d1e) (w 0x10d4303861f0c46 0xbc41e89bd0e22 0x90c3398aa51286 0x5400780191062)) (q (w 0x10d452c442b926a 0x2a2415988a294b3 0x189c410893f1036 0xbc4a1861f0c46) (w 0x228e0078019002a 0x24c1c686511611 0x27fc41083d50e6e 0x223c4428f7b0ffe))) (q (q (w 0x1c5c54485810af6 0x24e449181a51caa 0x24d4487883b0df2 0x5401789430e36) (w 0x24c21c6c00f0032 0x21cc1c6483b9ef6 0x296449481a51146 0x24d40078019002a)) (q (w 0xe36303838c90e7 0x17f438988731091 0x540078019071a 0x296449481ab034e) (w 0x150439d438d926a 0x10ac1c6487389f6 0x5400780191062 0x10ae6f38914871b)))) (q (q (q (w 0x206c11389411092 0x103c04988350c5e 0x150470d84fb1042 0x221442789ff15e6) (w 0x69430387171512 0xbc4a1871b0df2 0x228e0078019002a 0x378c42480c10855)) (q (w 0x1e4c410881b044e 0x12044418857111e 0x22144ff873715e6 0x1be42f58f670e2e) (w 0xbc4a18a890e36 0x2ad40078019002a 0x228c0d581a5160e 0x6400a838d1062))) (q (q (w 0x172c43940c1801e 0x10a43e7442b881e 0x14ac05c84e90012 0x16f449c89230e5a) (w 0x24643288af310ae 0xb8458b81bb0856 0x27fc44787931512 0x182c38b8883110a)) (q (w 0x222442444298dfa 0x3c41e842909d3 0x13a2214c0150032 0x540078019102e) (w 0x3c41e8a890852 0x10a630580150032 0x21944788a171999 0x15544968475085e)))))))) (q (q (q (q (q (q (q (w 0x398c27585af1c5a 0x5441e8e65003a 0x10a44a1800f0032 0x640078831071a) (w 0x181c583438d802a 0x24c2214c1ab034a 0x6441e838d117a 0x24521c6c015001e)) (q (w 0x6a41c684e99bfa 0x33ac38b438d834a 0x35cc38b452b8c26 0x14ae0f1839f0a56) (w 0x39ca060c0c10719 0x127453e438d8ac2 0x7a40cd83188b97 0x1f1c3d7877f037e))) (q (q (w 0x5520cdc9391246 0x55628e8295095e 0x6fe2f584291ecd 0x2c1a14acdf50181) (w 0x10a60d581a50c52 0x3aa466780c50335 0xd8c2a487a9162e 0x66e4ff82e109ce)) (q (w 0x72257cdb71035 0x624777892d0336 0x1f45bf893f1982 0x16f47e5891104e6) (w 0x3c00c88bd1042 0x6fc37e80c1002a 0x66e42787930fd6 0x329a396c3af1b6d)))) (q (q (q (w 0x397c0f18911149a 0x283c06083af0af2 0x285c14a47af9106 0x6fc38b87af11e2) (w 0xbc41e86b3125a 0x30400a800f0032 0x215c0cd42958dfa 0x1c5c44788851106)) (q (w 0xa544a186fd037e 0x29343f584ae8337 0x6fc38b8a85111e 0x30400a800f0032) (w 0x130c23a44af8dfa 0x16d42db854f0ab2 0x228e2ac8bca90e7 0x243e2ac877114e5))) (q (q (w 0x164475c8475106a 0x3c00c856f0b16 0x29360608195002a 0x2df423c8b611841) (w 0x21cc3b8893f0cea 0x220c4ff8a0f149a 0x12bc4788717110a 0x6fc0ca8a910e36)) (q (w 0x66c4948525125a 0x248c37e82951286 0x39520cdc0c11272 0xe5447e82958b06) (w 0x8f43ef89bb1a12 0x24a401789430352 0x5442480c11112 0x8b2257c00f0032))))) (q (q (q (q (w 0xfbc5c389110536 0x8b60d381a50c8e 0x22144278c491281 0x6fc37e881b0e2e) (w 0xfbe00a8019001e 0x160c4788d090449 0xfbc139893f045a 0x1b9436b802f1286)) (q (w 0x222449481bf095e 0x5400c800f1092 0x53c2f342258182 0x24c421484191bb2) (w 0x12bc36b86e5044a 0xbc0d581a5047a 0x21244448929037e 0x53e00a8019001e))) (q (q (w 0x6946fe419b8336 0x8b648a82258352 0x6940d4819b09d1 0x78c47d89108337) (w 0x1b2401785f3142e 0x292c3b0817d1286 0x1ebc42b8a0f11e2 0x53c37e87171106)) (q (w 0x15dc33f80c1001e 0x6a60df822d0336 0x17dc2f9849d1a01 0xc5a1f7c67f03c6) (w 0x32c41080eb1d2a 0x9cc47d862d127e 0x283c1f78911156a 0x223c44187eb10ae)))) (q (q (q (w 0x8b40a782e11b3a 0x6a449681950336 0x6400781bf0182 0x6945c440eb802a) (w 0x53e2f0866f0356 0x53a0cdc6471e19 0x53e0d581a5047a 0x24d452c8e4b1a8d)) (q (w 0x1a4c29280eb107a 0x90c00a800f0032 0x6fe33a88ee8353 0xfbe2f98d810be1) (w 0x15ac5d7840f10a5 0x12440d861b036a 0x8f406080eb126a 0x6400a800f0492))) (q (q (w 0x2c92024c84f0c8e 0x1f72124c88513fe 0x12be17087d71e8a 0x13ea274c56f1d71) (w 0x6145e845778aba 0x1ebe2c682008bc3 0x53e303814f1ed5 0x16243eec54f0b69)) (q (w 0x21ce3228b2490a7 0x24d448887110345 0x6ac0d3860f0c36 0xe7c59e8bde8347) (w 0x26b2477c6f90e36 0x53c49a86d71a8a 0x69c34986070c1e 0x39c20a7c2430356)))))) (q (q (q (q (q (w 0x1cdc49886450e16 0x1c5c44289ff0126 0x21dc37e81ab034a 0x53c4a1871b044a) (w 0x5400c800f005e 0x24d4024883a8357 0x1bf438b8885034a 0x250c1128877029e)) (q (w 0x3c00c8015005e 0x335c48f8a328093 0x3ae423c856f176a 0x63c2ae80490cea) (w 0xd3c507838511a6 0x220c445836106c6 0x1c6c0a787170356 0x6a449689391246))) (q (q (w 0x250c11288770dfa 0x5400c800f005e 0x153c23a40498182 0xebc6bd414f8ab2) (w 0x388c065884905c2 0x293c47e86fd16f6 0x2b4c47e41ab89d6 0x6ac527856f0487)) (q (w 0x163c12141ab89d6 0x6ac42442438ade 0x24d44a187111112 0x6a449680eb0d66) (w 0x20f40d1822510ee 0x5400c800f0092 0x68e2a7819c8093 0x2b0a024c0490181)))) (q (q (q (w 0x12435741a981c6 0x896388884a8357 0x1abe30786751509 0x102428d87111096) (w 0x6ac41980490816 0x1be43078de09077 0x1c44196884b114e 0x23c65f7887691a7)) (q (w 0x297445587eb160a 0x148406580e91092 0x20cc41d856f11a6 0x102c20484070356) (w 0x102429041ab8092 0x20ca41dc0490816 0x183c33a8a851cca 0x285c41d87111096))) (q (q (w 0x1e9c0b4816f1b8e 0x119423584710356 0x29a20d5c5050092 0x336447e49238e2a) (w 0x10241cf83a31092 0x6ac49180490816 0x741aa88768357 0x35a2498ce6517de)) (q (w 0x1ea49cc2e106ae 0xacc43e881b09b2 0x2d443fa83db056e 0x6ac0248409080e) (w 0x38c07485971092 0x102c20485210196 0x15bc024847108d6 0x1ffc49883d680f7))))) (q (q (q (q (w 0x20cc54b887d9156 0x1ec38888d31096 0x1240d584070ade 0x234e691831680f7) (w 0x281444786cd0fd6 0x2a14419887d1226 0x1024203860f0cea 0x212c03d80490356)) (q (w 0x21bc38a87111092 0x148203dc04900f6 0x1ec49183a3142e 0x1414024840b0812) (w 0x285c1d7884880f7 0x23c20d5c50501d2 0x206a437c7170dfa 0x21bc4418d8711f6))) (q (q (w 0xebc30788fd02fa 0x1c5438888491096 0x102c20484070a42 0x11c4235807b1962) (w 0x15bc0d5804908ca 0x12420481ab0a3a 0x21f638584fe80f7 0x18042fd82930d1d)) (q (w 0x18463088d8691e3 0x248e1fa8aa107f5 0x24c6024840717dd 0x181c30788f11095) (w 0x11ac204840d0d26 0x89630782250092 0x1d8c2b786cd11a5 0x220c3f58a0f152e)))) (q (q (q (w 0x212c33a886f111e 0x101c38a87111092 0x89403d80490812 0x212407a883a91a7) (w 0x19cc30281db1636 0x2a5c3b388771096 0x165c3f58a0f1262 0x21bc744888f1106)) (q (w 0x10342b78e551066 0x11c42358409080e 0x12403d822511a6 0x102c20488d30a36) (w 0x92438b407b8092 0x12420384fa844b 0xd8c0f6873a8493 0x18162a0855d003a))) (q (q (w 0x191c30285250f4d 0x1c1c41088330c2a 0x1ec69c86f70e16 0x124232846b08e2) (w 0x101c27f407b8492 0x1ee024807b0816 0x12420584071885 0x29f203dc07b10ee)) (q (w 0x151c1a883651dd2 0x163472342498a96 0x18162c48e4686a3 0x115a37bc16514c5) (w 0x9a424381d30062 0x292a22bcb130bbe 0x1cda24cc4990cf6 0x20ee3e6859f06ca))))))) (q (q (q (q (q (q (w 0x391c06e8afb0819 0x1bbc36d86e30a3e 0x341c124809290df 0x27fc323871b164a) (w 0xe144418a0f110a 0x39441e40939116 0x1c441e424981b6 0x19404b48d380ce)) (q (w 0x27fc5b1882c80cb 0x5c45c040979546 0x2a8c4ff8d1682e3 0xac40b283dc91e3) (w 0x222c51a85f49263 0x1df63dc877d10ae 0x67214bc43b052d 0x2d6a3dcc4191c2e))) (q (q (w 0xe427d49ad83c6 0x384420c8e169377 0x28ce2c98978940b 0x28d638083571669) (w 0x9324bdc2b312f5 0x1c5a3efc7df05e2 0x155c0084a4d8c0e 0x10ec5d24a598ace)) (q (w 0x153c6fd4a698e22 0x3c1253bc4eb0b12 0x17044dc4a898ab2 0x2a962778c429373) (w 0xe3e09d838f0281 0xf761ae816b07b9 0x11a255ac58912f1 0x155c27e4ac3886a)))) (q (q (q (w 0x1fa636487e8958b 0x39ea565c55d0b65 0x12843b14ae18e1e 0x10c50783f714ba) (w 0x152c3fa8029018a 0xf5c51a8b371ad2 0x1c6c1708ae5112e 0xfde1ae8701073e)) (q (w 0x41c27e803318d1 0x62c2ae85771b8a 0x2c1e0b28e3e95f7 0x148258ec6651e0d) (w 0x11b42b64b2181ba 0x10bc0084b2988c6 0x12146124b2f97e6 0x391259ac531094a))) (q (q (w 0x132c6124b37883e 0x1f9459f44d589aa 0x293e3798a4e967b 0x21623385610109) (w 0x2de2521ca4311b9 0x2d5e38d89f91422 0x1bda5acc5591849 0x37443b4b638562)) (q (w 0x3c0c5134b6781ce 0x33925c0c073098e 0x139473f4b878886 0x290a272c2e91516) (w 0x217c3f581e31966 0x2cbc290485f91ba 0x13ac7318b7b0b26 0x2d443fa48dd81ea))))) (q (q (q (q (w 0x1fac42c88029487 0x3bec7828c249007 0x309242cc5db17a6 0x1624545c4c909a6) (w 0x2d625c4c5b50b72 0x2e242a78b8917a6 0x52632381489713 0x1a8c26a82b5116d)) (q (w 0x16dc2da84b90a9e 0x25cc6298eb90ade 0x222c1c28883141e 0x1be44b686130e2e) (w 0x135628289db12ea 0x276c4ba8b9f1495 0x283c35b86730a0a 0x25d437c87171106))) (q (q (w 0x2514309850513b6 0x19145668b249717 0x65426a84d71716 0x184c38b888513fe) (w 0x25d437c896d128a 0x3f2426ac50513b6 0x276c54289749717 0x12a40534b938a0a)) (q (w 0x23d40ac815700a2 0xcf4180856f0b06 0xa6c15e82d114d6 0x12e448a83f907ea) (w 0x27fc5668738814f 0x16dc2b78a4b114a 0xe541fa80a7068a 0x25cc6298f6d1726)))) (q (q (q (w 0x25d437c871b1716 0x65426a850513b6 0x1f45558106814f 0x5662cd8157879a) (w 0x17cc40883350801 0x193c2ef85bb0be2 0x9fc59642d18c8a 0x1be438d841905a2)) (q (w 0x20740a4896b0e16 0x3ae42c0850b0f92 0x215c507838516c2 0x2214441888b08f2) (w 0x5644a28f19150a 0x1dc44b98c531eda 0x25d438d86f9014e 0x25bc4b1850513b6))) (q (q (w 0x1cd2053c59b12da 0xea441d859f0a9a 0x1f3c2c388390762 0xdaa0acc71b08c2) (w 0x17dc4af827f8e2a 0x15bc2c2849d11ea 0x17dc21281a885a3 0x15fc47a827f12be)) (q (w 0x25bc4b182d102b2 0x1be423c89670b36 0x27fc3098a850e36 0x3ae42b78857110a) (w 0x251478c8883141e 0x25cc629896d014e 0x564623897482b3 0x2e220acc0a712ce)))))) (q (q (q (q (q (w 0x1a420d4c771032a 0x56213fc6b7058a 0x56605389670352 0xb462ad843f1849) (w 0x6a605381a912cd 0x25d41b9853d12bd 0x1c5c441814910ae 0x25ac63681a912e6)) (q (w 0x25b44a2861302b2 0x2d5c2a08de88293 0x3a447a895f0af2 0x25b20acc0e316ce) (w 0x6a621284351676 0xfca180c2e707c9 0x9fc3604335923a 0x22ac40188a684ff))) (q (q (w 0xed47c0436b8ec6 0x2d9c52443738e2a 0x25a420c85768803 0xf6419644a98a4a) (w 0x1c2c4038c2487b3 0xa5e388829689ab 0x353a2a6c65d13d9 0x37a45b3458780fa)) (q (w 0x29242c38b350b77 0x316c7b18f231a8e 0x14822c3c4eb117a 0x1c4443b844116ce) (w 0x1b0626b8f6c8be7 0x23d2227c44f09f5 0x72c3364735968a 0xa9c27b8b668cdb)))) (q (q (q (w 0x128c4ed8b350a3a 0x200e38a8dac8f9f 0x30923e7c7cf1f15 0x201e242854f0986) (w 0x201c40ec52512d1 0x2c4a41cc58712ce 0x20ee20c870b0b82 0x207248ec60718b6)) (q (w 0x259c2428c250986 0x20724f6cb351a8e 0x351c4b389ed0a9e 0x1c44100481d966a) (w 0x22f40ac896a8403 0x2cbc262851d12e6 0x121459a8915184a 0x286c4b5415992ea))) (q (q (w 0x150425c8973117a 0x20e43e789750df2 0x28ba40ec81d12da 0x257c07188f50af2) (w 0x3a8c5bd48399c46 0x150425c84451072 0x22dc0b684eb166a 0x235c4ba881d09b6)) (q (w 0x5663e781590aae 0x14741538a1916cd 0x14944b384eb02b2 0x201c4b44159966a) (w 0xebc542415982b2 0x1f3e292896682db 0x1e2a403c2b708bd 0x15e439a478b8df2))))) (q (q (q (q (w 0x12fc57a47358ade 0x20e60f18878903b 0x5642dd8df90a41 0x287454b487989d6) (w 0x116c317897313db 0x31b42c3807d10f2 0xebc28a8a1b92da 0x25b441c89448a2b)) (q (w 0x33c46c24a2f8c5e 0x1db45e7819e94d7 0x15e41d18766833f 0x164c2ca8c24959b) (w 0x25a44f285da95eb 0x161c4ed4b3593b6 0x2d1621285f09677 0x170430f82930c01))) (q (q (w 0x1a343478711086a 0x180603484548527 0x276a346c8bd13b5 0x281c120468f9d4a) (w 0x1a3c4af839f140f 0x147406589fb141e 0x31b459d8e7713b6 0x6a2347c56f0d1a)) (q (w 0x276c34781a99cf2 0x1a34636896b1676 0x2cec0d489da8d1f 0x6a63468c6d12d6) (w 0x23d438a891511b9 0x220c50787670746 0x1a346368b3b0e2e 0x346a5c4c9db0d1e)))) (q (q (q (w 0x288c3b34b8b81ea 0x2e244af839f0e2e 0x1a346368b3b0d1e 0x314c6a88b508d1f) (w 0x220c4af89db0d1e 0x31b43498b3b0e2e 0x35b46294a238d1a 0x15bc34989db0d1e)) (q (w 0x76c2ec4b899446 0x15bc5c480cb0636 0x1c5c44787eb1446 0x31b459d895f073e) (w 0x314c21a86730d1a 0x17664ed86930d1e 0x276c3478d1b18a5 0x276c2ec80e90d26))) (q (q (w 0x1a3e68984588bb3 0x276a511c0731b75 0x398c4ed4b8989d6 0x258435989da9727) (w 0x2bd428e45d98bb2 0x24bc4a24b9981c6 0x1c544af83af0a2a 0x25b4629851d0a42)) (q (w 0x25ac4ed840116ce 0x15e45c486930d1a 0x11522ecc5d912d2 0x21e42ec80730836) (w 0x3e2c2d745d993b6 0x276c2ec892f885e 0x276c7318b988bb3 0x6a60d485d911ea))))))))) (q (q (q (q (q (q (q (q (w 0x276a2ecc5af13b5 0x2e4c168492f925e 0x25a40d489e5166a 0x286c4a242d193b6) (w 0x3e2c2ec49e59072 0xb4449787348bb3 0x2e644ed42d193b6 0x1cd62ec8463125e)) (q (w 0x2d9c3888a2f1af1 0x2cec1d7851d0a36 0x1314497868d18da 0x276c0d489730bb2) (w 0xb4639a88f505a2 0xb444af87150a35 0xce2168c92f13b6 0xce62ec89db0e2a))) (q (q (w 0x24bc59d89e512d9 0xce44af83af0ade 0x165447a868d18da 0xb464ed85d905a2) (w 0x1c4431183711ab5 0x13144ed891505a2 0x13ac0d489730bb2 0x187414b41a993b6)) (q (w 0x87e10f8764852f 0xb461e68aab00ad 0x86c2b786690a29 0x259c27585a310f2) (w 0x23d402d80530a4a 0x257c168805702fa 0x14e03381fb03ee 0x19c6df87cf02ad)))) (q (q (q (w 0x16dc0ac85b480af 0x2b3c1d7895e80b7 0x8cc790829b06e6 0x10dc3168a1a82af) (w 0x55c69d895f075e 0x13ac2f9896d097e 0x259c07380130016 0x5f447a85790a4a)) (q (w 0xf345558191116e 0x15e033805300ae 0x19c02b8ae312e5 0x2e4768405380a6) (w 0x110470540578a5a 0xbcc077832a8173 0x161c72a41578e2a 0x23d41d789e483ef))) (q (q (w 0x104c3038af50df2 0x11547a3856f0832 0x39c43c896d0a3a 0x10dc4af80690802) (w 0x6a44ba800b1a76 0x161c443421b89d6 0x25d2168c1a912ea 0x11520fbc1a903ee)) (q (w 0x106c0ac854f165e 0x2cba19cc9151bd2 0xce45b3851d14ee 0x16ec2ee4339922a) (w 0x25a419c855914a2 0xb4427581f70af2 0x5244b441f7875e 0x14742bc89610896))))) (q (q (q (q (w 0x25145b388390a56 0x25b40fb807d00e6 0x25d437c82d11a8e 0x5261d785870352) (w 0x2d9a0fbc3af1ca9 0x2bfc44142d180e6 0x2e6436b8e3a8673 0x215c2fa84251642)) (q (w 0x1c5c4b588830b7a 0x21dc4b68e0703c6 0x1f40398a49128a 0x6a44ba86f90436) (w 0x161c16884eb11ea 0xdc64af814912be 0x21dc1b882f31121 0x86c03e80731492))) (q (q (w 0x257a10dc2d109d6 0x38c07488f50292 0xb460d489748293 0x5260a4821b0205) (w 0x17da10dca9511ad 0x3c221b8cd871a4a 0x1be457b43738aae 0x112e7af85de8803)) (q (w 0x68228ac54f16b1 0x27fc49541a1873e 0x34042452b909e 0x39c73540858316) (w 0x1a421c805c8a5b 0x2cb43df840080bb 0x306421a868e8b0f 0xef607183bc8b47)))) (q (q (q (w 0x1cfc3648a6b0e85 0x1e4c4ff88570e72 0x221444180c50fd6 0x183c38b8817111e) (w 0x16ee1b182e10df2 0x1c0458086cd1025 0x22144ff888f0f26 0x19626880648bb3)) (q (w 0x4541978b6d02a5 0xd4249411585e2 0x54e0128410806b 0x1c5a223c44713e5) (w 0x1fe45078ab7142a 0x149443544d18fea 0x124214893e8bbb 0x17ce03d88348853))) (q (q (w 0x179a024c049127d 0x108638681d10842 0x38d45a581cd1685 0x303c45d45f58e1a) (w 0x230c0b289008c3b 0x1c2c315844a8cd3 0x101443d444b8832 0x219c3e487c30806)) (q (w 0x1a6c24082550d06 0x331c250852904f6 0xf5438b8af31b12 0x221444f87650ec6) (w 0x2a8c3c98a0f0fee 0x1c6c37c872b0fae 0x14a4585440586ae 0x1d8c13d86970942)))))) (q (q (q (q (q (w 0x223c3ff83d50eca 0x1cac6638883141e 0x2bcc38d8d890902 0x22144ff86f906ae) (w 0x13bc08e80c28c57 0x106c209840719fa 0xf7455e895a823b 0x38dc59488b508d2)) (q (w 0x4a4218895d09f6 0x2dac039846a8d07 0x23cc54e88d501fe 0x2adc52684528d1b) (w 0x1a0c59487f90986 0x10c427d868d0252 0xbc4ae86f911e6 0x33f2341cd1b129e))) (q (q (w 0x2542346c54f0ab2 0x13ec346868f8a4a 0x3fc5b58d548d37 0x1cd64798a9d11aa) (w 0x106c20382f30239 0x274a08ec8f30d36 0x106445a8abd1b5e 0x1cd43418e3706ba)) (q (w 0xbc4ae86f911e6 0x1a0e4ad8d1b129e 0x3b84341809f00b9 0xd5c48c405d91e6) (w 0x36bc6f38647128a 0x256c207841912a6 0x254c0cd888a813f 0x12e4303861f0e2e)))) (q (q (q (w 0x2af404f845508b2 0x1a3a04fc6f912b6 0x25c4034809f129a 0xbc4ae800b0872) (w 0x17408e8d1b129e 0x3044798d1b129e 0xbc4550405d879a 0x34341928233013f)) (q (w 0x66e313899b00fa 0x1e2234dc2b107b9 0x52c194473f8e1e 0x52e27782f30186) (w 0x102420384690bb9 0x312a3a1ce0d0be6 0xe5447a8f5506ae 0x404194815d0296))) (q (q (w 0x1be42df8e0705e6 0x1d0c03481028297 0x52e10687130296 0xd741ab821b11e9) (w 0x1d0e0bf83368437 0x86c5b5807310ed 0x116210dc35718c6 0x102420385f30c46)) (q (w 0x1efe267845c8f13 0x277446047cf8826 0x1be410688e10d32 0x86c71b814b0faf) (w 0x50c0098e0716d6 0x1c4c070873f1a36 0x52a10dc3cd0182 0xf3406080e10286))))) (q (q (q (q (w 0x3fc0b987d68297 0x259c1ab80731c6e 0x25c475087d6906b 0xd5c41a883d00d2) (w 0x1cfc68d814b12ce 0xf34060871301c2 0x5cc1c5414b8436 0x74c03989ab1e82)) (q (w 0x177c24782691626 0x187c7bd841909f6 0x8340a5870b0b82 0x1c4c39f80e10e56) (w 0x66a0a5c3cd0182 0x2f04696419b83f2 0x37dc09486db0dde 0x47439a846d0d06))) (q (q (w 0x66c02e894f0406 0x1cac3898d1b0296 0xf3406080e10286 0x1b0c7608a1280bb) (w 0x1204584411d8d9a 0x1be43c587371dae 0x1c6c39c85290e36 0x22144ff888f0ffe)) (q (w 0x1be438b8883141e 0x52e5428e550942 0xd6c1ea82550e6d 0xcb41428a4a8407) (w 0x9560b08a628437 0x3ef2142cf5b1e51 0x18845af438b8ab6 0x9ce13980488d07)))) (q (q (q (w 0x29fa124c0e90491 0x1c1433347358e1e 0x1a2e2ac868a8ccf 0x19da39fc7711f91) (w 0x1c3405646778c5a 0x18162788604815b 0x21f23ebc4f31641 0xee42fa483589d6)) (q (w 0x21e60be8f368beb 0x3cb243dc7051b9d 0x47c7ea487d8eda 0xb6638782d89177) (w 0x204a32cc6350cb1 0x1b0c3f448138e02 0x6ae07381aa8fd3 0x34d2190c0e50641))) (q (q (w 0xb84020492b8c6e 0x24be6a18cee8083 0x36c249fc76d1dbd 0x1dc42704971802a) (w 0x1a2623a868889c3 0x25a478c70111e1 0x18347e540978dfe 0x11ce30684729357)) (q (w 0x20e2049c6150125 0x33a4059460d8c26 0x20e620a845c8167 0x3b3401c8e3d18b5) (w 0x66c4cd81f918aa 0x240a4e9c07d0c0e 0x27824eec9050c16 0x27ca4f2c9e90c16))))))) (q (q (q (q (q (q (w 0x27a250ac95d0c36 0x183c4854a1b8c1e 0x12341c74a2f920a 0x286e50d89f2891b) (w 0x1dc4526c1951bc9 0x91e31a824694c7 0x29ca2a6c4150a99 0x29fe0ca8a630a62)) (q (w 0x2a564f0861912b9 0x12da550cad91671 0x442f94abd8992 0x10041b28836959f) (w 0x10543444365964a 0x17ac56182971666 0x8ec5fe42978d26 0x102c354884895b3))) (q (q (w 0x3b1c2cf46a98812 0x1c6c2c0857b0802 0x220c507888513fe 0x290e5218c7695eb) (w 0x21e04386650925 0xc9a249c17d020d 0x33b41094af79c6a 0x374073886a95ff)) (q (w 0xccc19883169613 0x170430f8a448667 0x20c0324a458e22 0x94010872480cb) (w 0x1e5458b8215095e 0x6d42de82e103c6 0x963b58ddc8043 0x8742d984c90ee9)))) (q (q (q (w 0x283c63a86ba8107 0x28943fa86070c8a 0x1be438d83d71896 0x1aee01789c2895f) (w 0x1c961d18a3118ed 0x3ae2518ce650d75 0xe644418af5141e 0x2bd637c8ba70e2e)) (q (w 0x1f72590c02f12b9 0x157470147dd8b16 0x2cee2ae8e52966b 0x217a5acc1b707c9) (w 0x216c020485f8cea 0x216e2ae8de88083 0x20d663384231069 0x2d7e08b85530a7d))) (q (q (w 0x272a0d1c4ed0345 0x17425b3c5251ad6 0x72c11a45d180ea 0x2db6613878096d7) (w 0x1d6a237c07308dd 0x262c62c8b8981b6 0xd1416f8dcc9727 0x223c3f58abb1366)) (q (w 0x38246334b998e2e 0x13444fa8b99068a 0x317c33b8a1a9733 0x2bb45a3890d1732) (w 0x1d2c710899f1726 0x2dc4fa46778e1e 0x1f41898d63068a 0x2e4c4cf8b9913ca))))) (q (q (q (q (w 0x23b433b8b230e1e 0x369c10540b7921a 0x3ad418282ed15b2 0x2d1c06f8071038e) (w 0x2e4c188874b016e 0x23b433b870f1286 0x82e1a28c4a816f 0x275a05bc0b71c41)) (q (w 0x1bcc5df43138a4a 0x286e5a38677985a 0x20ca56ccb891315 0x2bb62df8bd71b8a) (w 0x1bf458b872114e9 0x31fc2768e10968f 0x381c237845d098a 0x27a4385854d0832))) (q (q (w 0x285454a895d0c26 0x106422b4a158c0e 0x115e38585c11ef6 0x2a5607380dd1065) (w 0x2e26276854f14ad 0x37f45a780b71b15 0x13ec387894315f6 0x332c4e58a570de6)) (q (w 0x1b147a5494393ae 0x78c67587170d8e 0xc6c41a8ec08d8b 0x109428e80cb152a) (w 0x1b1e4f481e30d8a 0x5fc7588a1b0201 0x262a41ac9d70e1e 0x388c2758a690d8e)))) (q (q (q (w 0xe8c58384d11396 0x64c2d4899f119a 0x257450a8aed032a 0x275c5c48a6d18fe) (w 0x134641a890d1286 0x2c8c63389e5189d 0x283c55b891313e6 0x27a463b87f50ff2)) (q (w 0x57c5348195133e 0x262c4768571119a 0x2dc4e5858d1006 0x10f46f98b7f068a) (w 0x272c5f784eb0b1a 0x20d448684d1016e 0x29b463f89430aba 0x2de38789d71712))) (q (q (w 0x40c71085bf08dd 0x2dc5b38a9482bf 0x11bc29289ca88df 0x3b1205bc0b702be) (w 0x57e3878c2d0062 0x2822237c6dd1d89 0x1f046f744d1875e 0x1c5c55c8b068b53)) (q (w 0x10cc22d46c7873a 0x182c2de8dfe906b 0x6b455849138df6 0x191c184830b068a) (w 0x1e1e0fc87869287 0x14ba504c14912cd 0x1cf43288bbb173a 0x1c6c5928a4b0436)))))) (q (q (q (q (q (w 0x15bc3c88ccf092a 0x243c46b85410a2a 0x6545388a7300b6 0x25bc3b8814912ce) (w 0x181c0d4897512c6 0x25b42de862f128a 0x22144ff8ab70c46 0x1002297c883141e)) (q (w 0x27fc427865304ae 0x28562928a088e7b 0x136445b82b70ef5 0x136602d85b102ba) (w 0x1dee2ae8de90f71 0xd2c1cc8be30441 0x185c0f68b008443 0x25a23dcc71b0dfe))) (q (q (w 0x1b543f44a1b942a 0x2de439d81b70e3a 0x213c3238617175e 0x5e42dc471d93fe) (w 0x25a472a83a311ea 0x24dc53e85431d56 0x314476d85410972 0x27fc1c288d719aa)) (q (w 0x222c0498d07109e 0x1ee41108f19110a 0x258c4b787750e36 0x1bfc39586170d26) (w 0xacc16883cd0c8e 0x150e21c8d708443 0x3324049898706cd 0x24c59a88d68e77)))) (q (q (q (w 0x15bc4b4896312de 0xad445b82d11e32 0x16cc2a08b248f73 0x1c723f4c9691556) (w 0x25bc2b787e90b3a 0x24dc25c864712c6 0x213c16889ff0442 0x103c2eb459d8c2e)) (q (w 0xd9c2bb81b10e3b 0x24c76d898711ae 0x167450a89691992 0xe1423f86a50936) (w 0x222c42789ff141e 0x25bc78c88851106 0x884323861712c6 0x1ee439d447f85a2))) (q (q (w 0x220c4ff8a0f142a 0x22dc0c88f19110a 0x11fc15a82a10556 0x258c4b7822112c2) (w 0xa864b5822185a2 0xcbc08a81fd0499 0x3c62cc80f1077e 0x2c208acc030f75)) (q (w 0x1d420b40b1859e 0xb3e03c8d408557 0x29ca20bc49f1289 0x3a9223fc771030a) (w 0x3e1224dc43b0b1a 0x395445b86070f62 0x16762c183a316c6 0x25d42ce805d11e9))))) (q (q (q (q (w 0x31c4080459d8352 0x16744b08aab1d0a 0x16764b4814912ce 0x1504638824b1981) (w 0xd1416687391f2e 0xe543b88bb307f2 0x30cc62089611556 0x1c6c37c8969122a)) (q (w 0x1e2a125c14912ce 0x369447a473b8a82 0x25ac11089730496 0x220c507888513fe) (w 0x8342ce8f230e2e 0x25a40d489750df2 0x1c4081424b942a 0x1dcc22088770b3b))) (q (q (w 0x25140fc8dd701d2 0x24540cd44418496 0x2423b9c24b128a 0x1eac42789ff04f2) (w 0x318c45588a507b2 0x62c61983a311ae 0x160c45b896102ba 0x25ac2b88cc1020e)) (q (w 0x7c038868311ea 0x1dcc0658c7101c2 0x11044b389db12ea 0x258c4b78a1512d2) (w 0x286a048c24b128a 0x266c63881cb13a6 0x251448a80910c0e 0x92c4a2819b0496)))) (q (q (q (w 0x5e402d4091922a 0x318c39d84d88337 0x276c4ba86f90336 0x28745cd41cb8292) (w 0x1be44b681cb0ade 0x3db44b989750e36 0xf340a489db0eea 0x23d41d182948397)) (q (w 0x3db450a89690396 0x5244ed897512ce 0x184c20b8f628397 0x2444b684d70e2e) (w 0x5244ed89750df2 0x112c2a088728497 0x184c7b18945033a 0x276c4ba809112da))) (q (q (w 0xff440842798292 0x215c44285bd180e 0x150454342959106 0x18a40ce877b07b3) (w 0x142c74c829512d6 0x22144ff86f904f2 0x259c61988f510ae 0x283c3b183951496)) (q (w 0x25b40e5824b1106 0x276c4ba871b0122 0xf642d942798292 0xcb42b7817f1596) (w 0x25d461988f50df2 0xa560a4896713b6 0x67460b806f12d5 0x2bcc2a085470a96)))))))) (q (q (q (q (q (q (w 0x258c4b788d718c6 0x276c4ba871b0df2 0x21c07843d98292 0x294420980650dbe) (w 0xcdc1a088770f22 0x2da40bc8de91596 0xe543af83d90aba 0x1a0433f84d7052a)) (q (w 0x283c61988f504f2 0x92c442888313fe 0x25d44b3896d122a 0x2440e5814913b6) (w 0x235c2ae84fc80cb 0x28544b480650dae 0x19436b8a50810f 0x16ca032ca1512d2))) (q (q (w 0x1943c880f189ae 0xd74579854102fe 0x283c61988f5010e 0x92c442888313fe) (w 0x2440e58a1512d2 0x276c4ba86f912ce 0x3d8c38b40658292 0x30cc4538ab71c22)) (q (w 0x259c04880e111ea 0x5244ed89750df2 0x1b04746406580ca 0x3192043c6071ec6) (w 0x13bc48a89450b3a 0x318c57a41cb80ca 0x884159896b0952 0x25d44b3896d12c6)))) (q (q (q (w 0x25cc03284eb13b6 0x2fea125c0911eda 0x37a442d854118c6 0x3a6413ccc7111ea) (w 0x259c12589450396 0x13ac4ed89750df2 0x56422a424b80ca 0x22da0accde90836)) (q (w 0x1ffc46b81930d36 0x21dc4478ac11cd6 0x25140ac871718e2 0x109404388291446) (w 0x1be42778091122a 0x92c27589db12ea 0xe5414a408780ca 0x25ac00381db065e))) (q (q (w 0x1b9448a8a231346 0x92c54584ef0de6 0x22144ff808709da 0x1c5c4418a0f10ae) (w 0x2444b681cb0c26 0x13ac4ed89750df2 0x38413c408780ca 0x25d437c8967010e)) (q (w 0x286c03284eb13b6 0x21e67d880280cb 0x258203ac07516d5 0x184c4a280650e7e) (w 0xc920acc09112da 0x38450f83f902ea 0x18a44b541758776 0x24438b80a70a5e))))) (q (q (q (q (w 0x258429e89750df2 0x28544b4815900ca 0x31c447d40a79412 0x25140accaab1d0a) (w 0x25840ce896b0442 0x25cc50a896900ca 0x5644b041cb814e 0x56650a896900ca)) (q (w 0x19ac0ca8e350b0d 0xd44ff83850c8a 0x1c5c4b588851116 0x25b448a89450442) (w 0x258429e89750df2 0x29c7b6897300ca 0x133437786dd0122 0x72c2768c250826))) (q (q (w 0x56450a89690a2a 0x25b427485b2806b 0x258429e89750122 0x130c053897300ca) (w 0x72e50a8969006a 0x85c10980230381 0x29f43d68cd704fa 0x11e43278ccf0f8a)) (q (w 0x2d846e18b2511ae 0x15042ae871b18a6 0x27fc50781950396 0x223c44288830f82) (w 0x5644a282210e2e 0x5244b38035092a 0x1be405389731eda 0x28544b4853d12ea)))) (q (q (q (w 0x2444b6896312de 0x115a011c06512c2 0x318c52140358c3e 0x276c069858312ea) (w 0x62c47a814912ce 0x286c4af815d02fe 0x3c2032c9610046 0x1fd4507832d0ade)) (q (w 0x286c44b83d70a82 0x1be4011895f073e 0x54407f409198c6 0x26c50d85150b66) (w 0x22dc26e807716de 0x2440b0816b11ea 0x2162048c8d71436 0x26e50d89db0ed6))) (q (q (w 0x14443f586d31365 0x32c52e8bb11156 0x23ec212856f0f22 0x135c4148acb15de) (w 0x5244b3802312be 0x26c4ba80911436 0x21da032c96100ca 0x25b47038965129a)) (q (w 0x286c38b86131e46 0xa52048c6f9128a 0x257c1cf8a1b09ae 0x220c4ff8a0f0046) (w 0x276c4ba8091110a 0x1964b080650292 0x184c6758d4d0635 0x223c3f5839f03c6)))))) (q (q (q (w 0x2adc56d8090814f 0x259c3c88bc5114e 0x8c4af8149121e 0x26c4ba877100b6) (w 0x166c03283cd1556 0xd4150405b9436 0x13342098c9b128a 0x1cac02d89731436)) (q (w 0x286c764806585a2 0x220c5078bc511ea 0x5244b3802312be 0x14c01a409185a2) (w 0x14e168805b0e56 0x381c43b8df10069 0x23d40c2872b00a6 0x1c5c4418a0f178a))) (q (q (w 0x16c011895f0df2 0x5244b38a1b05a2 0xccc0658df480a7 0x12e4352874506ce) (w 0x2de404985410b66 0x14c4b58cc90c8e 0x2f1447a81850122 0x1fac4ff8a0f070a)) (q (w 0x223c44288831116 0x257c4b1896f0e2e 0xb4438d86f90046 0x16c4b9867d12c2) (w 0x14e50d814912ce 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,421967749017621098016838501415330152333316),(2,309071608111263740474642383307061949402243750525288452),(3,1612345298226036774),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,287233524986002379870711488553),(17,12282396724),(18,1139543212715417788),(23,2072663),(26,76171182113334439884259496),(32,1052338497703708889209842769924),(36,1966243),(41,69822771804106986623598644),(42,17614319690372888063741565640026431525),(43,262472003489930288054682533909),(45,16174710836),(46,1040432129907859521),(50,1040444227153461300),(53,51177428023221085351112044226535464966),(55,114852565098911131977130029),(58,1044961019443880069),(61,80273342496881),(65,76170628670474884753129632),(66,1013422626704695429),(67,122060220645559),(73,113945870693662265891635229),(74,370272078236985594391291418254612587675654),(75,126035128835757662777286697),(76,4422080338314117699579800034803847),(78,126113435359428612),(79,860288146155643045),(83,113949449821378075852988457),(85,1720442134375030846),(86,1062975421308903557),(88,1085469776657268881),(89,520010609654045720836650860347833543065631),(91,16912916604),(92,1040449725516660871),(94,123158255804585),(95,1491011),(96,1573027),(103,819747495520755752),(106,4828255632155160073100154185134072239816556584),(117,1335399),(120,1085491220154384544),(121,999917328669073543),(132,67),(133,1135024764445753439),(134,1032478867289171909012273487901),(136,1753254225954763819422961832527388271059811970501207703556),(138,74357756485899307592335528),(140,75566055071188231870718099),(141,12953297046),(142,553999933133742118),(143,1876188),(146,1139542662422372509),(147,544759511011577729990475792517),(150,4612122903329062166566),(151,49187399129987718660769329979488239625),(153,3837341632337058996253),(155,127008023134391),(162,232751467765222564116929134614),(163,9224241334949502181530),(164,14429880372),(165,2535578531065630330133438769119292),(167,123709890871459),(169,178125984538633),(170,549710363109187388973622886534),(171,118209782268051),(173,7221102354620742551817084098486313),(175,12147826821),(182,563010433540612127),(184,11806353092076122742801),(186,77379738971026204887613599),(192,132505782591621),(205,77379554490067520473767988),(206,15369732306),(207,9335137994714264223906),(208,11806353092075787198481),(209,15369773275),(212,16980017204),(213,968356942811529279),(215,127557309071495),(222,10773132750418941878276),(223,4169428084750654242847),(233,810742502202318980),(234,1026915284316102788),(235,1026919682362613892),(236,1026919682631049348),(245,262460819745340580137078677510),(246,25569427560),(247,11806208965891655467037),(249,11806208975238309601309),(251,563007134334640159),(256,127008492937414),(257,940931148534693700615275003949),(258,819750800968704134),(259,1035927981531660455),(260,1035923583082487942),(261,6973391734597952716832),(263,5071211541165059762146859344232488),(264,563003284097769503),(269,210015110283311),(270,1153045214430617760),(271,115465919339359775612452942),(273,37782732329121247551463465),(274,563013732344332380),(275,113945095885364726040289321),(276,13577312602188096593959),(277,14094280846850437333102),(278,1335348),(284,307041168638452088749129302044),(288,1720442135247331383),(289,37389060891150720877375521610350911541),(290,9003002006002027700374),(291,14020390286112150470763),(292,100615448461398),(294,102266259734690),(298,4612077867332318519325),(299,107598678058756990325727277),(301,123709488013469),(302,130870204740245898366582796),(304,9482765956958927716392),(305,981899629007347752),(313,12953395363),(315,108210298305266000844955695),(319,633898146602654646518383493313),(321,1396146124410445839),(322,131956831748201),(323,128452426897000134244352014),(325,8855301951524280041616),(326,7181353014),(329,1080995317578129614),(331,1085494519159070935),(338,11437373169107428777991),(339,134705074331846),(341,1044949476517945477),(349,277330607695589446404865884176),(351,1035953271506542656),(352,522476387559612454),(353,139099093852317),(355,127557309071505),(359,10537320593),(360,12080611380),(363,3837215530447175655441),(364,13154877621),(365,93091014645392451370721300),(366,1310865),(369,7464689340271032707153330063163437),(370,990892534208200836),(378,13208422760010325221414),(380,1387141674136010772),(384,2150098842696874520912291057254404),(386,12617949348),(391,1107989974220185750),(393,138553498501207),(398,15237519568823500128294),(400,118209782218887),(402,104465886920854),(406,210015110283326),(410,633898145016045481903590367394),(411,1013430326641557663),(412,1697925785505423391),(415,113945870671143168243367972),(417,5132068668962635871980456785469597),(424,9076811512392852299911),(434,63140865368411048983775984825819217965),(436,1139543211977179296),(437,36876296250373396186456102),(439,8892344059559316570269),(440,68628656917393945017079493202494808105),(441,986376289995956364),(443,1139514621251829917),(449,120958561304712),(450,3481969),(453,139103053660256),(454,1013431975707672733),(455,623988277804270929959900651660),(456,34155991763765507312132125),(475,869299742987010207),(478,118210453299336),(479,860288145685758111),(481,13208337187768711503919),(482,8301791526421677801502),(484,1035950524204638342),(489,8892375605099149762725),(494,11806479192864883712017),(498,2150098843603716459575852614696964),(501,279807395833728110513388732462),(503,886463599641382996314285588558),(507,37782842865465004040388637),(511,118209782030471),(512,208915598770236),(514,11400650843585379811381),(515,887298196832829572),(516,896305396087570564),(517,950348591616016516),(518,124804368744580),(520,178125984538628),(528,8707894651364148945029),(531,8302025738897511932049),(532,1876131),(533,14020088501502648746021),(534,1468220762757849094),(542,122060220784775),(543,1153045214430683343),(545,1035945575865442438),(547,9297771570876174336096),(551,14765662345),(552,135252212596871),(559,4280113035199211888657),(560,15053020595190753755202),(562,923326993851793540),(564,1085494518890414276),(565,932334193106534532),(567,14161453220),(568,986377388634980484),(569,8783169758512061568340150718996521),(570,119860593524899),(572,933444573054567718107344601165),(575,1085491220019945631),(577,1103508366972870824),(581,36876296250373398803701807),(582,5111711973284187490642955926216848),(584,130302598054029),(585,12953313416),(587,74355948493304302285168775),(588,115465993139847419222679600),(589,1040455223410811063),(591,15369633961),(599,596749969571990152855935221792),(602,9003056068993060733037),(616,14094708639879320035350),(618,69219305189670870863740980),(623,51509329287318229683920250671667920900),(624,72846082535908821832040607),(626,36876517584271886373928979),(627,11363649242107862032389),(634,12953297032),(635,16376324229),(637,1802436),(641,16846323932),(643,1153027619224346784),(646,1860034479222349855),(647,25233784933),(650,1013431426019131444),(654,122060220711062),(657,123709488226454),(661,126035128867289459990233148),(662,14429716615),(665,9298167931629485858972),(669,16376357019),(670,139103321989303),(673,1044962121102794887),(678,1099010815733571789),(689,139104395993245),(693,107598382910851808959569961),(698,117658348167263),(699,15101100189),(719,309519165997544756919495245870),(721,8560329699923728597126),(724,15975344268833882185736),(726,12282232967),(727,16980345047),(733,2535581006038571652189612952322077),(735,12148080787),(737,15436906723),(741,2150170653798176453410861072367660),(744,1044931882184417413),(745,107598678058758090038738980),(747,107599010140684363212816420),(748,113945870693639722681868329),(749,1153060607929049303),(750,1008886589873487959),(752,9445746393866908999839),(753,132506520756388),(756,51509734935509093791522631834990166022),(761,131951194325124),(762,8449478085502700003490),(763,108202919607636518030991401),(764,139102583783488),(767,1071984270166769830),(768,114362498449543),(769,125906229469331),(770,1108009218089869447),(774,4280108547543442841641),(776,15237519568273140015145),(782,1080969473349263401),(789,113945870644100677342052405),(792,134702926586022),(793,1139534413736353968),(798,11437445232199360487465),(799,1657386792460492841),(800,16980295843),(801,35062686128476479662981137),(810,13429734148748914294828),(811,1108009217821393103),(812,37480722248663321169739820),(815,1153045214095073440),(819,1139538264443338957),(820,8264852992934283845665),(822,125909249368197),(823,1135039063399170220),(824,1135037413527748780),(827,1098977825619255429),(833,127008962322565),(836,68010121102126211715170406),(837,140752589668557),(838,1013431426019033128),(839,123156577312808),(840,131407076245678),(844,1026938374059794518),(846,37480722203630075017445425),(847,88517128732700),(851,139104395993293),(852,7932829615108083712054),(853,287233222680611878381962993672),(855,68727060881470),(857,139103322169537),(858,14429716639),(861,139103657705574),(866,31435871654547254915031081),(867,35062685984355792753778705),(869,210013029818430),(871,1080990364875956252),(874,32039854985043497856811012),(884,74357203016031898994720918),(891,4612077867332318519313),(910,107601666525879120920616996),(911,945894395627069972385255710814),(912,262463237855265752723526688774),(914,4501428928088258117663),(918,11437445226701668032543),(920,7932987261437885997188),(922,12617949331),(925,121504424329276),(926,126035128903318257009442861),(927,132506252222633),(929,123709756670111),(933,12953493673),(935,65894242622850079749456006),(938,1153060608667254972),(940,1031430429688086685),(941,9297839136966555172918),(948,2535563672459985595237813312790574),(955,8782570580117619737042018246213673),(958,1337626270846468134),(959,1787965337157812228),(960,1153027620096827559),(961,1751958533056086060),(962,1823994134176776196),(963,8560329687830308921480),(964,8523125425466923597956),(965,68726456811580),(966,1544786353395785750),(967,1720513058646966366),(969,3547445),(970,10957829906074121445417),(971,3318031),(972,3547409),(973,1396146124611772457),(974,3219733),(975,1080989267780247616),(976,3252503),(978,3350807),(979,1008926177124515936),(980,1387141674270367764),(981,3547423),(983,1108009217821368518),(985,10737664016),(986,3252519),(987,9334921801041160978591),(989,74357424264358147099312296),(990,3449129),(991,1085495067304034440),(992,3547433),(993,1769972931565568044),(995,1783483730447679532),(996,14499618272979467206722),(997,1819512527466643500),(998,1842030525603495980),(999,132506722082952),(1000,14942340130748496445506),(1001,170428262178854),(1003,135254360244371),(1004,35061247115800046077214740),(1005,130857387729111),(1006,1153045214363123871),(1007,74356059173766546995822742),(1008,4612122919272450531357),(1010,3137847),(1013,3547447),(1014,126035128804232467466305562),(1015,1711436585663029340),(1016,10920940888539839766533),(1022,609134207402548785087855706262),(1023,3547457),(1024,1711436584387518493),(1025,122060220809399),(1026,206715971575849),(1027,4280153589037475815441),(1029,12728730841903350251586),(1032,15385134060406556999730),(1033,11363757328498919055401),(1034,1720513060794449982),(1035,468407350286786580),(1036,80273342496875),(1037,756685010740740136),(1038,106389641527148872808505361),(1040,1026900988382969956),(1041,1008928926910234782),(1042,125909182636167),(1043,118209782169747),(1045,123709487833223),(1046,11363649245956354228265),(1048,864771401797632064),(1049,1134987379439861884),(1050,1044949476651892871),(1051,262472305979671133941301526556),(1052,1044961021591658632),(1053,9298240004619035779276),(1054,963850593599782998),(1059,3514721),(1060,819735405523927094),(1061,1035908187637710950),(1062,114362498449541),(1063,3416421),(1064,4612194980714980483113),(1065,1153045214363574432),(1066,1026940575633997924),(1067,3383655),(1069,15100780677),(1071,4169428086949476229161),(1072,122060220711091),(1074,436884901539864605),(1076,14429708433),(1077,1008886589873487968),(1079,125909316911319),(1080,122060220211335),(1082,89464680070542517336350758),(1083,810728206269186100),(1084,106115154305160),(1085,76473450461726243993059496),(1086,76473561187221734990135458),(1087,1400686561704026167),(1088,1040435979809554582),(1091,122603935957054),(1092,14429905059),(1096,8486470663287281696936),(1097,881506399244266231986032812052),(1099,37783211921949166198513696),(1100,864791743903596608),(1104,3137845),(1105,140752589529248),(1112,35062686155510172390711337),(1113,114856402354971225879380028),(1117,120958561460392),(1118,1876183),(1119,4280113035200017334304),(1124,210013029621791),(1128,37783433390982034291671069),(1129,963863238788849750),(1134,9335160505015148495007),(1135,16577429685),(1140,1085493419378786500),(1143,945901049773373139048831877175),(1144,15385147558008749203492),(1149,11342708886),(1150,711649014467035166),(1156,1153027620096893087),(1159,1085491219013312672),(1161,59380540940356),(1163,12282224776),(1164,4612172464368527114300),(1165,1445712659151773718),(1166,76171182113320694780338228),(1167,1013431976714305617),(1168,126034354072493372836585513),(1169,9445602263833949544608),(1170,4280113035199211896863),(1171,1153060607593316540),(1173,33854018585804027250196524),(1175,1108019661034135702),(1176,11806208974137992667153),(1177,348490022376541597985392620583243331420320),(1180,37781330218940160975044630),(1181,1720437186371239983),(1182,126459138875433),(1183,626470506366834265832541364386),(1184,13134545706772720951337),(1185,4949356131387040072451754554073180),(1190,132506655137927),(1196,210013029621815),(1202,132506520920197),(1208,76471679385118692879810695),(1212,1108007568822427798),(1213,96718677764131257546350633),(1222,1099003665552130198),(1223,1134992872366907445),(1229,8560329682331811217570),(1233,132506520920200),(1235,9003038028203050729609),(1236,1612420614974136387),(1237,8783169831047979680099375392399401),(1238,11437445226701668032534),(1239,887309742778802308),(1240,11363757363134139375652),(1241,11437373174605322534943),(1242,1071984270166909094),(1244,8560329707622524969126),(1245,14765301893),(1246,127558852304982),(1251,11363433064927097757716),(1262,1035953269224841246),(1266,1135033565236396137),(1270,4280153589040026468414),(1272,1396163717401862163),(1274,11806208974138932191261),(1275,123159665098806),(1276,1720443783440949279),(1277,3383607),(1278,1720443783642275871),(1279,3416445),(1280,14056855885013754445856),(1281,1080989269927731296),(1282,1044961019712307332),(1283,115463853249954483406299158),(1285,1396149973036736534),(1286,1013431426018992285),(1287,3383679),(1288,3137917),(1289,1396151622304153638),(1291,83021986971678),(1292,16376283269),(1293,15033860148),(1296,13208364209916567396422),(1297,116009349562505),(1298,309521886338974364513270726688),(1299,936835043887792261),(1300,106113677393950),(1301,675614717339238430),(1302,1153054010859307228),(1303,1080990365010173982),(1304,139103657238630),(1305,1108005919286091926),(1306,37781330218939061262123040),(1307,7932847631706153353351),(1308,77380144848951916751347888),(1309,2287643992259098345492),(1310,1049444273005002792),(1311,9335151512112632447172),(1312,9003074083391570215081),(1313,28412155107919584207036438),(1314,127008962699430),(1315,250083535267882063511752671273),(1316,127008023134358),(1317,210015110414430),(1318,1153054010859307201),(1319,1108009217821139103),(1321,210015110414398),(1322,140754468380829),(1323,14765670581),(1324,121509860581509),(1325,1720442134173589559),(1326,1720443783441031223),(1327,3468280652822214918176),(1328,1035953273654026336),(1329,132506252460225),(1330,88521222651934),(1331,19647258425752038611853334),(1332,1040455223410835663),(1333,886458763716739102561779728391),(1334,1843405),(1335,9445818439364976648352),(1336,132506252222621),(1337,1153054010859290784),(1338,1387138925356941332),(1339,123709756727446),(1340,1153060608666992819),(1341,1657386792192180272),(1342,262470492037476332793191841836),(1343,1153054010859282625),(1344,9445818439365111021737),(1345,968383332164452484),(1346,68726859563070),(1348,1153054010859167904),(1350,16376365271),(1351,269902968640626434001976442908),(1352,562997785868541983),(1353,14429716627),(1355,1720437186975481918),(1356,16980345042),(1357,16980263069),(1358,756693250768879644),(1359,127557107761288),(1360,633901471333153050184327495877),(1361,3416373),(1362,13154820243),(1363,4058707070319363227680),(1364,1026920232789540996),(1366,963858837386477632),(1367,1860048775423967294),(1369,9445818463006959730857),(1370,1108009218089869462),(1371,3449209),(1373,35062685984358542472372253),(1374,72846562295392469364818062),(1375,9445872513900143747260),(1376,123705595445384),(1377,1085494518890553540),(1378,134155117150365),(1379,116010759012502),(1380,210013029646387),(1382,1720435537305149471),(1383,8855419053362740609158),(1384,860291444891771038),(1385,4612154444469372362783),(1386,4280153589040026353712),(1387,131407076188334),(1388,1134990128084647990),(1390,1153060608667254963),(1391,118207634505758),(1392,14765432979),(1393,1085473624411127944),(1394,2398346975799809458208),(1395,37783433305389451108974621),(1396,103366240837765),(1397,11806353092075787296797),(1399,1679517),(1400,8301791520372753137680),(1401,1711436585662906428),(1403,74356059173768746019111074),(1404,14020520895449146540148),(1405,134155519410333),(1406,37783433390988083551780924),(1407,6288279869069375453580677416796196),(1408,114852565098911132782436397),(1409,981890832444645522),(1410,1396151622304178198),(1412,1008924524165496928),(1413,2271904730338006202848682145497134),(1414,1441205211434975263),(1415,468426042454237222),(1416,14020592970635370512500),(1417,623995533130310267332200071364),(1418,1139514621721690274),(1419,11363716799950899028004),(1420,63145550647122476797166260155119534116),(1421,1396149973036736550),(1422,9445818460806594298029),(1423,89464348029142593159110694),(1424,92367298945064),(1426,208915598770268),(1427,1396151622304178214),(1428,1135030266232430748),(1429,4612122897831168360479),(1430,1657386792527913008),(1431,981902929958592674),(1432,8855464076159572877366),(1433,127008694296791),(1435,15369773261),(1436,633901471333153050184327495884),(1437,1153045214564442269),(1438,1724926489730007071),(1439,1396163716931960863),(1440,114852565098911131373248581),(1441,1098981675453816996),(1442,13208765033582005379170),(1443,6247244621162348395399592877989894),(1444,107598936367221066481573956),(1445,869298644079460514),(1446,4612100397425888780319),(1447,134152566751405),(1448,1860038327513047062),(1449,77380144655277888233537695),(1450,114362498031749),(1451,37783101282033065653624863),(1452,17614319630945720774082899665072988178),(1453,1396146124611698710),(1454,16376283229),(1455,75566165760667020611018909),(1456,210014103625815),(1457,4612077867331848757265),(1458,15369732229),(1460,100615985537171),(1462,77380550483643112669634716),(1464,139102315258013),(1465,8117553784115428581533),(1466,87421241925768),(1467,11437274089915827929119),(1469,135254830145686),(1470,14020088513050473570349),(1471,1384608),(1472,932352885542494341),(1473,7084252354570109820981),(1474,76171329511625752231428252),(1475,569519219118942952499522371718),(1476,15101288629),(1477,127008022913183),(1478,16376324292),(1479,72846082535909922618753184),(1480,1720442133703827487),(1482,633901773896676373164203933900),(1483,13577312602189640368176),(1485,1720442135448969310),(1488,3121509),(1489,13171538285660035973180),(1492,134153036554421),(1493,1108009218089869510),(1494,118210789040275),(1495,126035128867289459990429732),(1497,77380144655277889642840224),(1498,262472003526792244406432153644),(1501,33551491928950896100589612),(1502,1153045212618539184),(1504,15100797078),(1505,118209782218888),(1506,1720443782971187231),(1507,13208377720715449483334),(1508,13208422761659592663110),(1510,1153060607928934560),(1511,1139516821281816738),(1513,9445818456958974943392),(1514,9445746396066401747101),(1515,1310853),(1517,9076897068139576467606),(1518,1040435979809603759),(1519,1441187618913443888),(1520,1085473625552068770),(1522,9076843046387410083975),(1523,9335137974922383736992),(1524,127008694263967),(1525,15235195044),(1527,14430011573),(1528,1013430327111630998),(1530,131956697014313),(1532,123709689569415),(1533,37783211921961261162004511),(1535,125906363785349),(1536,1153045214563803169),(1537,1108016912255041711),(1538,1107986125795221654),(1540,1044962121102721159),(1541,963870386419851397),(1542,1134995077698977916),(1545,1153027619761283231),(1546,8117414159882596360325),(1548,15503909011),(1549,342311506240749574),(1550,1085494518890414216),(1551,106113677393948),(1553,1153045214430208095),(1555,1135011022027219100),(1557,945860547475350514149565907006),(1559,12282232991),(1560,1085494518889906311),(1561,1720443782971269151),(1562,9297978754048064987190),(1563,9297978755151536250903),(1565,604186074354943536044875022504),(1567,7896021713497137275014),(1568,1720443782971244575),(1569,14094467253),(1570,1396163716932083743),(1573,4280113035200151650336),(1574,8412679160296561352741),(1575,4280113035200017203231),(1576,111225344855152482161532969),(1577,1080990366486618164),(1578,8560113498003617153156),(1579,981897982156128310),(1581,1080989266974941236),(1582,1080989267109158966),(1583,1135039062794535017),(1584,131956831232101),(1585,810733703222796349),(1587,16913301621),(1589,990891434696556676),(1591,824251100920053800),(1595,1441187618913255455),(1597,1139537163991171100),(1598,1950157049103310870),(1599,1135026966690889852),(1603,134153036587189),(1604,127556637491333),(1605,210013231210558),(1606,1724914395572043808),(1607,11806425149670160670752),(1610,968371787091099795),(1611,968373436358566035),(1614,9335137974922786513058),(1616,1026918033095172228),(1618,108202698242201285109932073),(1619,1720435537305067551),(1620,1013430876330262687),(1621,132506252247209),(1622,16980263117),(1623,9076622340864584368191),(1624,981897982156210240),(1626,139104395993248),(1627,1085493417432490153),(1628,1657386792460812368),(1629,122060220588179),(1630,968383331761438748),(1631,122060220391559),(1632,15101075592),(1633,107599010140684363347304516),(1634,13135216812939207835715),(1635,1711506404651393084),(1636,1711436585461653564),(1637,14765711541),(1638,968387732626989206),(1640,127557308579973),(1641,14094344325),(1642,1711436585461653596),(1643,210014908588079),(1645,1035953270835454006),(1646,10921215642751927107592),(1647,1720545485649223727),(1648,127008492937426),(1649,11363649242107862130708),(1650,995408230879887496),(1651,1153045214430625985),(1652,13134604256868827963428),(1653,113945095885355380191453225),(1656,13208337187768711176199),(1657,122060220399751),(1658,139101174423733),(1659,107598678076773038438522948),(1660,107598678058756989990314020),(1661,118211661512887),(1662,981897982156013608),(1663,25636462686),(1665,107598678076772488547999780),(1666,210013029670971),(1667,13909394532861196697679),(1668,87421308928054),(1671,1441220604597854240),(1672,120960373522613),(1673,108312969494662),(1674,76473450488747290592059524),(1676,10738720915),(1677,15503909014),(1678,968378385771700374),(1679,134155184300228),(1680,29233467219286267020100236437038163127508077264902),(1684,118203875909655),(1685,210014103388219),(1686,9298258014618626179228),(1687,8892344050210917433480),(1688,2150098845719558045365482201071620),(1689,6198808639032118452264),(1691,8892375605650314944687),(1692,981902380337037398),(1693,118211594346631),(1694,12617949344),(1695,4501428928088392564768),(1699,15503966423),(1700,1044962121573073032),(1701,886432171444096440866301599782),(1703,1085494518219407496),(1705,14429610120),(1707,2941239),(1708,14942340134597927993410),(1709,9076883579334148350118),(1710,8228216242957416915008),(1712,824251101524033576),(1715,1080983771162443888),(1716,19647332235249081641074710),(1717,14429888645),(1718,127008492937366),(1719,1108003719927685279),(1723,277331515939669825596911108140),(1724,127557309087877),(1726,8523395679379461947524),(1727,1310743),(1729,11437445232199360462895),(1732,14020088513050138124341),(1733,108313439436965),(1735,140752589545631),(1737,139103322169525),(1738,756692158707171368),(1740,16980385988),(1741,5903480578322597339189),(1743,7708197100478707247403394881036341),(1744,14429905056),(1746,15100993695),(1747,1085469776657326242),(1748,9297915703655429546024),(1749,7932856639454627004456),(1751,131956697530473),(1753,123705863176220),(1754,10738606213),(1755,11437445230550093045801),(1756,7342560826347343609896),(1758,14093821435703349223455),(1760,14429520007),(1761,1720443784716410942),(1762,1310855),(1763,981897982155915292),(1764,9445818464106471358633),(1765,12282232979),(1766,12617949362),(1768,135254360244374),(1769,11363649248705133297709),(1770,74357424264358147300638888),(1773,69520245214845237038596230),(1775,9445818463007429894320),(1777,13208332683068834127879),(1779,1026921332502495364),(1780,1802373),(1782,1396151622304153622),(1784,11342708869),(1785,1098986623591686278),(1786,12953313430),(1787,1108018014988288207),(1788,16577691858),(1792,62129655554115),(1794,35062685984354692638171165),(1795,1876115),(1796,125906699329705),(1798,1228933),(1799,27918237800),(1800,1876178),(1802,131957436039345),(1803,70126147096801536703266948),(1804,77380144848956866029813934),(1808,1384598),(1809,14899929271),(1810,16980517093),(1812,1139548160517439645),(1813,4280113025852893331464),(1814,16980386002),(1815,16979828869),(1816,9003096605238199337156),(1817,1108003719927685270),(1818,869299743725289634),(1819,10671538321),(1820,74357830281905344559308966),(1821,16376283341),(1822,1085495068646211720),(1824,134152566751293),(1825,37783211921949165862780957),(1828,11806353092075787255839),(1832,210014103412795),(1834,68726456827966),(1836,11363757332347545362452),(1837,135804988334248),(1838,93091568047714663261249556),(1839,1697908740726382630),(1840,15369732311),(1841,16980304077),(1842,16980304029),(1843,1044953324808372359),(1846,10738720903),(1847,1139534415682830529),(1850,1040435979809603750),(1851,27649802344),(1853,16376365203),(1856,111225344864159681416273961),(1857,118209647952019),(1858,15101075589),(1859,8264843959344669630517),(1862,127558718456006),(1863,132506520838351),(1869,711647912471830561),(1872,87421711614087),(1875,11806425149670295044137),(1877,14020088509751603486811),(1879,2150158270771006118243477641109550),(1881,14429905032),(1884,1720443784716410974),(1885,37783211975992361860980765),(1887,12282405028),(1888,20871807080),(1889,17614340000011127101951973209923690502),(1893,262474118076930293647676858374),(1898,262470492037476332793661743148),(1900,14094753691269427855407),(1904,132506654990502),(1905,63145550647122476797166260155119796292),(1906,8412395414831426732062),(1908,115465993126336620609208367),(1909,111225344864161882049978405),(1912,810735354235617332),(1914,1013431426018943123),(1918,8560325195776425787526),(1920,279808000481105357465559973932),(1925,11806425167262682431505),(1928,864778549764063296),(1929,1950094376470749206),(1931,5192905994554511962466671706652840),(1932,206716575555625),(1934,1153054011261837488),(1938,1080962877890568244),(1939,1040437629076996243),(1941,131956832239721),(1943,9445818463007429484711),(1945,7748182557097831983063236356874284),(1946,1044962120431427623),(1948,12282224785),(1952,10738647173),(1953,74357719601440902302277839),(1955,127557309087879),(1956,123709689569413),(1960,87970997739653),(1963,126459139391593),(1965,131952670482535),(1971,126459139350633),(1972,1153060608063275196),(1974,1080990366486569012),(1975,633901773675297423283573186764),(1979,1139532215585407016),(1980,16979828883),(1981,15504023716),(1985,11363716799951167463444),(1988,125908243038405),(1993,126038633730647414276530217),(1996,11363649245956488470569),(2000,16980336836),(2001,132504104542374),(2003,1098986073970106534),(2004,105015575683230),(2008,107601666449312979251273769),(2012,1085495067438268552),(2015,1153045214430617793),(2017,633898146602645627224366383278),(2018,65894242622850078675615876),(2019,9445818456958437687455),(2022,1441187618040913952),(2024,1098999266230403222),(2025,1098999266230403231),(2026,1026941673601933480)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2690459 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c032c0651239 0x14e168872b00b6 0x16c168872b00c9 0x1604327836480cb) (w 0x5244b38bb516c2 0x27fc5078a4b0123 0x221444183a7075a 0x19438b8a8508f2)) (q (w 0x257c4b1896f00a6 0x25cc50d859b0046 0xb4438d86f900b6 0x258c4b7809080a7) (w 0x1c6c23c8a1b0b36 0x27fc54283ad074e 0x220c5078a4b110a 0x25cc37c8f6d0e2e))) (q (q (w 0x8c4af805b18a6 0x14e16880530123 0x16c6298f6d1509 0x257c029839f05a2) (w 0x66c47a409b8046 0x259c4778bc518c6 0x15bc3ff89ff141e 0x223c44288830292)) (q (w 0x26c03287171caa 0x14c1e6839f0eea 0x257c168872b0df2 0x16c4b98a1b0046) (w 0x1dd459d8c6280a7 0x1cac50d83cd11de 0x22144ff888f0ffe 0x257c38b8883141e)))) (q (q (q (w 0x1be402d89730046 0x26e22284fa80cb 0x10c428a81518b66 0x25840c28a1b00a6) (w 0x259c62088f500ca 0x1c5c4418a0f1436 0x19672a856f0df2 0x1920acc0e301fd)) (q (w 0x3bc46fa40658292 0x286c21885151bd2 0xebc4b088f500a6 0x8c4af8065073e) (w 0x135427788768047 0x10c421c86830346 0x16c50d8f2518b6 0x8e168802300a6))) (q (q (w 0x8c0d4809112e9 0x14e6438be08047 0x16e384837d0c66 0x14e1be870900a5) (w 0x1bcc55f8cd303a9 0x37341828fa90dda 0xfcc1fd817d19ea 0x24a43b6837d00a6)) (q (w 0x16e494805b017a 0x29bc032c1950179 0x1942838fa28123 0x19649480911696) (w 0x19603287710179 0xc3a048c6e51c21 0x34e20a4cbff0492 0x290422c84870946))))) (q (q (q (q (w 0x1064385849f0c5a 0x1fac3e08afe8337 0x24fc3a841a983ba 0x72e1b187a88383) (w 0x17c210bcb4b0045 0x157c69c4221893a 0xdf4011424b8aa2 0xa5623e8b4084f3)) (q (w 0x8742588b110d6d 0x4741b542a18992 0x5a08ec39f03c6 0x2f6a168c60506a2) (w 0x3b92199c6dd0dca 0x2dca1a0c14301be 0xd0471b43518aae 0x2e42f940818102))) (q (q (w 0xd965e48b9a8683 0x2e21b3c6470ad5 0x3ec33b436b81ce 0xba4180437d8e1e) (w 0x39b406c85f28603 0xf666e285f28777 0x2bf21fec40f1281 0x162c5af44178e36)) (q (w 0x2dec3738c948883 0x2962225c0ed0226 0x28646f486d71ade 0x13ac65f844b0be6) (w 0x79c13b82868897 0x9de1d682830d02 0x1a040f38cdf050d 0x277a0f3c3ad0506)))) (q (q (q (w 0x22f44ad82850042 0x346c4f386fd11f6 0xa0e0be80e30043 0x62450580cb0041) (w 0x1f8445588eb0fd6 0x242c1d7857913fa 0x27cc29289c90506 0x143c04b88848507)) (q (w 0x277c4ad8daf0a82 0x17cc45e8df11bd2 0x256a143c0dd01ce 0x221404b83ad9c42) (w 0x22f44ef8f2b0a1e 0x3ec427d44579a36 0x359a23ec5410e66 0x242c10f8351092a))) (q (q (w 0x26dc4f589fd1ab2 0x11f45d7872f0ca2 0x1f2c3e6847310da 0x220c0d48857141e) (w 0x36bc0da8717111e 0xb8437e89eb0b8a 0x2bbc1b0834f068a 0x23ac0c48b7f12b6)) (q (w 0x213c4f9828306c6 0x12a629289c8893b 0x127470744d5917a 0x2dfc26a89df1b5e) (w 0xd8c47581890dfa 0x17ca141c9f30506 0x127660c84350c02 0x39c06e84f70be5)))))) (q (q (q (q (q (w 0x213c4a083ac89ab 0x3cac2078717110a 0x1bf445e8b8d13be 0x1c1c26a8d1b13ce) (w 0xa0e141802f1392 0x6542c4854f02a1 0xd8c143802082a3 0x242c1428ad28043)) (q (w 0x41c2b7858f00fa 0x2cbc01088eb071a 0x1acc21a89f302a2 0x864ea81950092) (w 0x32a422283371acd 0x5462ae857715de 0x26e2a7809b066d 0x2dfc39c8f5b03d9))) (q (q (w 0x32a4218854113ce 0x29b46b34287832a 0xd8c04d8287066f 0x2a44485815111d6) (w 0x27cc0ca86fd0e36 0x275401089c9005e 0x2ec06f85f28043 0x113c36c80ff0a7e)) (q (w 0x37a427680491fa6 0x54615384d48137 0x242c54889c917e2 0x39bc2d989f30136) (w 0x27ca04dc54f032a 0x272401782879522 0x26c2c585891216 0x242c2ad82868137)))) (q (q (q (w 0x197c6c7821d1392 0x277c01a8284850f 0x1e4c55b882d0e2e 0x2dfc44f889b12b6) (w 0x157447583630e72 0x1bf417b8ca90a82 0x148a1d6c9f3032a 0x2a444e4858d02a2)) (q (w 0x27cc38d83ad1216 0x65417082870ede 0x2754010809b066e 0x14b42f940218506) (w 0xf6204dcbd71526 0x6545eb874b0b7e 0x27520a8c0210046 0x27240a882838a4a))) (q (q (w 0xcde25489d4850f 0xeb6143817d0135 0x11163878df31719 0x86010874b0045) (w 0x78c0658d1b13cd 0x15e45648315062e 0x220c3f58a0f075e 0x2fd437d8717111e)) (q (w 0x844ad88bd13be 0x275414383ad1216 0xf846e6402182a2 0xbac0748715061e) (w 0x844c484a90046 0x3a422b415193aa 0xd8c2a485251392 0xbcc2f9428793e6))))) (q (q (q (q (w 0x346c70688911a76 0x27241d6c0e909d6 0x6244758287005e 0x5444ea80211312) (w 0x383469d85f282a3 0xcdc07484eb1aa6 0x844c4815100fa 0x26246d0833682a3)) (q (w 0x27ca0a8c1510042 0x3bc2f94287805e 0x36c2f9433781ee 0x6542d681011d0a) (w 0x86010898902a2 0x1d415585d10ce1 0x14f4169862f1bbe 0x1f7a03ac4d70ee2))) (q (q (w 0x1c5468e832516da 0xcec3dd41519c6a 0x3c5a155cc270726 0x7b42004335866a) (w 0xcd466982aa8677 0x144c28b8d790c46 0x38d403a871509ae 0x1dc4007836f02a2)) (q (w 0x123c33843938a7a 0x45417582aa889f 0xfa46ef86bd0c46 0x115e26b87710a7a) (w 0x12a631184351af1 0x13663488ad70f5d 0x12de217858d096d 0x442c4854f0b61)))) (q (q (q (w 0x136435e8665096e 0xf8c71a83b90146 0x2c5d98335032e 0x3c3b885e10e2a) (w 0x28e03a84d70952 0xf7c13684d90d79 0x135c3b88e350772 0xfa449941978e2a)) (q (w 0x8ec26c43df858a 0x1c5426b86bd08ae 0x28b222bc77107f2 0x1dc4136844f0726) (w 0xf7c22b43938a7a 0xdbc38a8771032e 0xe4c5ff82aa87bf 0x14f419a83df04da))) (q (q (w 0x12a4007836f0e2a 0x1d63b8807509ae 0x3c03a81970145 0xcea03ac4d70952) (w 0x1662051c6fd06c6 0x65e345855908fe 0x1d43b8846308ce 0x442a78de88557)) (q (w 0xf7e21884688727 0x298a1f1c3e31bb5 0xe4c1ef800b0792 0x135c20d884d0836) (w 0x16dc29885b88727 0x1d415583928793 0x5d42cc40758042 0x11a43b8819514c6))))))) (q (q (q (q (q (q (w 0x5c00d84070812 0x1a147ab417588ea 0xd141fa42ab9672 0xe5444289ff0e72) (w 0x1c6c37c8e550e2e 0x181c74682aa8727 0xe4c56c81008557 0x15042b784ab0556)) (q (w 0xc440ca8a730b6e 0x1cfc26b87710a7a 0x5d63b88a7f02ea 0x82155c6731509) (w 0x2cba0bac07502ea 0x1c540778bad156a 0x181429180168727 0x1aa222bc71501ee))) (q (q (w 0x115e22b83110726 0x11d40a785891459 0x1c5422b84eb0cae 0x1d4010877102ea) (w 0x115e31189bc82eb 0xee45f086651f85 0x11a623183b51c6a 0x2c7433286231f85)) (q (w 0xdbc0a8823b059a 0x118c26b87710a7a 0x3bc23241519112 0x65c444815101ee) (w 0x1d40ba846308ce 0xbe203ac0210ee2 0xec453e40f784b2 0x26ec20541518752)))) (q (q (q (w 0x5d638784fd15c2 0x22246028b4b1b99 0x65e175871501d2 0x383449780911bcd) (w 0x65c29280650e1e 0x3152032c0210046 0x9cc03e8235038e 0x373212cc2d30c5e)) (q (w 0x60435e427385d6 0x334c22784ed05f3 0x300c41e81491176 0x3941758323063e) (w 0x24a41938b4b01b6 0x20f41f08bff1cb6 0xde41f6852507d2 0x3940cb82eb04e6))) (q (q (w 0x2f5c41e414981b6 0x52406d80e50a4a 0x840cb806504b2 0x38346f340658046) (w 0x17d4048830e8293 0x2463a5892d0292 0x13b42278c0305f1 0x2d3c1f683e91696)) (q (w 0x22ec72d8cd317ae 0x21ac5ff870f1b9a 0x24407280db04b2 0x84032892d05d6) (w 0x11a2032c02300ea 0x2462678b1d0c46 0x1960118cf500c9 0xe60eb803909fd))))) (q (q (q (q (w 0x9c450c81910111 0x2f8471a80910072 0x67c5f386eb076a 0x1d542b487510772) (w 0xe63b68e350cc6 0x2262cb84c51471 0x19417b87070071 0x1f43c340398042)) (q (w 0x198c01c862f1c32 0x843b68e3517c2 0x24a201cc3b9076a 0xe2048c02f1112) (w 0xe61dc8091179e 0x23720a4c02f137d 0x36c1f141978e2a 0x21f429a8b030026))) (q (q (w 0x2f8436b86e1028e 0x2a045f383f3066a 0x4e010876d0072 0x3ec62a85351bd1) (w 0x3c9c44081470242 0x6241f982cd17c2 0x188c3b6890917ce 0x1ca45f083f281f7)) (q (w 0x1db401c801301f6 0x136c05240138042 0x1afc197814d00a2 0x7fc78e86f10532) (w 0x188c3898d370d0e 0x4c16283f2814b 0x4e01c80210eda 0xb143b680a517cd)))) (q (q (q (w 0x27046268d02814b 0x22144278525129e 0x1bf435d81490e2e 0x383423840fb9eae) (w 0x1d2437a82f3165e 0x14842e186610e82 0x2b72090c71501d2 0x22604483290a62)) (q (w 0x33ec07489710242 0x2f9c07d8715010e 0x294162876d1826 0x3a404440fb979e) (w 0xb143b68c13010e 0x3e8469c40898e2a 0x1314267844d0a4a 0x4860a486b90d7a))) (q (q (w 0x20b20a3c02f1381 0x14944a787610d9a 0x283c0908673028e 0x1c5c44788830f26) (w 0x304c04481490aea 0x2947ab80fb0c8a 0xe43b686fd00ea 0x4c5e782c5068a)) (q (w 0x452044c0650042 0x30ec35c86e30de2 0x18a4382865b10f6 0x1db403282f70112) (w 0x2f3c16283810072 0x3e8a01cc0210026 0x4c5e7803903e2 0xeca009c0910042)))))) (q (q (q (q (q (w 0x315a01cc7c30fe6 0x1b346c440899952 0x2960bc838e8123 0x6d4427847d175d) (w 0x4560b288b881f7 0xbf2090c35b0f99 0x104c67e40918122 0x239442888da829b)) (q (w 0x3e4c2a08096833f 0x75e1dc8bdc812f 0x1ea0ffc3370681 0x41c6e280db00da) (w 0x27fc58c42598202 0x9c632386ff109e 0x9ce2b085530021 0xa66342843b0bfd))) (q (q (w 0x102a17cc2ef0619 0x18e07f8f5100c6 0x1bfc42789ff1dc5 0x9d406a430d8c8e) (w 0xc7e5d08cd4861f 0x2fc18b83010635 0xb843bb43018622 0xa7452386548647)) (q (w 0x1f445858863046e 0x1d8c29484810942 0x2bcc6638d8914ba 0x1c6c191889f1156) (w 0xd5c1708311017e 0xa9403542378e02 0x2fc3f587930352 0x1ae0da82e10622)))) (q (q (q (w 0x3332193c4450045 0x13b4562433581c6 0x14ac2158270866f 0x8da138c9ff0c8e) (w 0x2f946044237873e 0x8de39582368683 0x1a942e784bb00a9 0x25641f586c30d92)) (q (w 0x213c1c28c8b14b6 0x18dc33e867b141e 0x2a9c3fa87f70ff6 0xacc18880bf07b6) (w 0x15a44704055873e 0x9cc77a840886df 0xe3e7a48d7884e7 0x13342618bf90e9d))) (q (q (w 0xece0088fc48753 0xed64a48d3312b9 0xf864c8835d11c1 0xf8e00d8017159d) (w 0x284a1d9c0170765 0xd1c76543e99d96 0x15542b283e287d7 0x1c6c43f8b048857)) (q (w 0x113626683e2888b 0x113e2b584770d49 0x11a675c8a111991 0xfdc579813105f9) (w 0xfde1ae870105c2 0x24e223ec55d1cf5 0x13bc1d4447f873e 0x10640d1819d08ba))))) (q (q (q (q (w 0xf8c5fc88348977 0x149445e894e89b3 0x106c77e44e99eae 0x142e2c48cfc8a0f) (w 0x2a62289c2851509 0xdec01145158aaa 0x243c7e38cfc86f7 0xf3447983c50fba)) (q (w 0x145e2338f6e878b 0x330a294cd3d0045 0x155428b452b8c12 0x14be0718df48a2f) (w 0x14f638b8e611ead 0x251c0c48de91ac1 0xc2618480228aa3 0x133426181a319f9))) (q (q (w 0xa842cc41a39b5e 0x181c0ca8a6314fe 0xebc4528e5513fe 0xf140a18583178a) (w 0x253c59086f90e36 0x1a4c03a89470ee2 0x16240a68ac28543 0x1a340ce8a2d1eae)) (q (w 0x536150877109d6 0x1a9c345888712b9 0x1d44a3814d075e 0x135c2f088f30d26) (w 0x28b20a6c2a10ee2 0x1dc4346814d0a16 0x6545e9414d8542 0x5363b882a1029a)))) (q (q (q (w 0x25440cec525129d 0x35e46d542a1829a 0xa84217843d0a3a 0x3d5a150c607098a) (w 0x1a440d8c191d1e 0x181c2628d7908b6 0x25440ce82a10956 0x16bc4a742a1829a)) (q (w 0xcb41e2c95d1642 0x36a2266c883141e 0xebc4a385510026 0x15e43498541099a) (w 0x282a285c14d12a2 0x11dc36a4553875e 0x16942e785cd005a 0x23540e081630c8a))) (q (q (w 0x1b2413085690e0e 0x322c266895d0e32 0x255c4a5832d0eca 0x125434983cd1222) (w 0x213c37d8579098a 0x211c4418a0f110a 0x2544150850f111a 0x1c546e841c1829a)) (q (w 0x7041d7894701d2 0x3a3c4a9850f0a16 0x2544292894f085e 0xcd20e0c2a1029a) (w 0x23cc0ce8261885e 0x5344a881c10543 0x3746f4881a8383 0x142c29e8d1b01ce)))))))) (q (q (q (q (q (q (q (w 0x150473089530df6 0x3064073881a88ef 0x120c107450b9a36 0x1c5469d8c6f0f1e) (w 0x133450783af128e 0x142c2e1853d1106 0x5344a885791bd2 0x39844a986fb09d6)) (q (w 0x21bc25a8b24841f 0x3d5c4ff870b0832 0x27f472a88a50c0e 0x200c6a38947075e) (w 0x83c7bb895d1046 0x50c0e084eb08ee 0x6740a689510af2 0x26d20e0c14d12a2))) (q (q (w 0x32741fa420f8c46 0x2a4c40d43f587f2 0x11de0be8bd71cda 0x1a408b80c31035) (w 0x3fc67e86dd0dbe 0x13ec6ca84131fa2 0x22a061c9111bd2 0x5dc1a8837306fe)) (q (w 0x11dc4a7408b88ce 0x70447981178a4a 0x2b4a0a6c14d12a2 0x36bc47981778af2) (w 0x384406185510046 0x33f4276855714ae 0x7065778189029a 0x47c1d78daf1ca9)))) (q (q (q (w 0xa121b9c14d0aa2 0x39544a986071076 0x5344ad83af16ae 0xeb44a7437f8e56) (w 0x15041bf89470a4a 0x2bbc0a6857906e6 0x254a0e0c1c10542 0x251c5ab82a1917a)) (q (w 0x23cc2bc819d075a 0x70446a8549022e 0x358208bc14d12b6 0x45c4a881951d0a) (w 0x5340ca809a833b 0x235204dc11712a2 0x1b6447980a30882 0x36bc27e8a910c8e))) (q (q (w 0x47c276802312a6 0x1a3467e8de918d6 0x251c0a6895b1222 0x29b404d894f033a) (w 0x1c5a0e0c11712a2 0x2adc21880351b5e 0x1ce42dd889b12aa 0xd8c4798ca90a82)) (q (w 0x256c4a580231522 0x1c6c37c872b029a 0x6744a3811712a2 0x206a1b9c09b129e) (w 0x32a21bfcbd70b7e 0x2a4446a88f30aba 0x7041bf802306e6 0x26c4a7819d128e))))) (q (q (q (q (w 0x70608b8951032a 0x15045e28ca911e5 0x2214441830d141e 0x103c20c871712a6) (w 0x10cc26c84550c0e 0x256c231846d0986 0x6744a386f9029a 0x25440ca809b129e)) (q (w 0xdce0e08069022e 0xdfe30384bb1b5d 0x283c5e28e6d11e5 0x1a341bf87171106) (w 0x6540e0806906e6 0x254437c814d1222 0x253c0ce8947022e 0x2b840e9409b8136))) (q (q (w 0xc433585591036 0x170422e85df1626 0x68c38584191ef6 0x45e3038daf050a) (w 0x1dbc21f85db19f9 0x2c844a78e630ab6 0xf120cec09b12ba 0x3b428e41c18136)) (q (w 0x220c557895486e7 0x15e41d7850f0a16 0x13fc47989530836 0xeb41308947117a) (w 0x13ac383814d12b6 0x6744a88b21129e 0x26c4ae81c11eee 0x67445e8dae833b)))) (q (q (q (w 0x53404d8b21129e 0x536599838e8137 0x6763258eeb0b9d 0x114c22e8b651b71) (w 0x1c2c20c84f909de 0x5fc34680f08383 0x29b467e40f192a2 0x3c64a880f10b16)) (q (w 0x36bc2878b511105 0x252434988bd12a6 0x1cec27d437f8136 0x8c1ab8919081e) (w 0x191c04d89490e1e 0x36bc4a9870712ba 0x251a1c7c6930e16 0x2e3420d873106fe))) (q (q (w 0x146c2b7838f1222 0xdfe6e880cb09d6 0x10f41318b551035 0x254478588b501ba) (w 0x2a347bb855b0aaa 0xe3c06585191236 0x144c4ae8285128e 0x1a4c38889550cea)) (q (w 0x25241bf8715019e 0x143c15042638136 0x15bc54b88a7156e 0x255414282630a3a) (w 0xdfc38a8711019e 0x33e04d89490d26 0x281a131ca570045 0x223c44187eb141e)))))) (q (q (q (q (q (w 0x3d5c28742a1873e 0x13a438b437f92a6 0x3ddc4a8895d0df2 0x33c4ad438f8d1a) (w 0x39841c7842f1d1e 0x36e447440cf86fe 0xa1471e89651c0e 0x1be44a887170c0e)) (q (w 0x33c4a78b210a4a 0x8a067c37f0832 0x250c011425b84b6 0xe3e2758e3a850b) (w 0x8a1d6c59519f9 0x284440042ef85de 0xbc4f743c59d72 0x119e0738d1a887f))) (q (q (w 0x8a0e1c1c30045 0xc2c0114307860e 0xdb61b680228617 0x8a1bcc3790045) (w 0x1c240114305860a 0x120e387802288ef 0x8a25ac70d0045 0xbac01141c7838e)) (q (w 0xc0e181802285d7 0x8a176c2ed0045 0x724011437586ea 0x7360e680228393) (w 0x74a0e8c1d10045 0xbdc0ec41d385ee 0xe261c4802283b3 0x8a1c3c3870045)))) (q (q (q (w 0x2ba401144bb9686 0x13666218022899b 0x8a274cbef0045 0x2e140114513969e) (w 0x14f658a80228a33 0x8a2a8cbdb0045 0x2dc4011455f97d6 0x15c664b80228ad7)) (q (w 0x8a2c3cc6b0045 0x269c011458b987e 0x16ee67a80228b3b 0x8a2e1cba90045) (w 0x334c01145bf8b7e 0x176e70480228ba3 0x8a2f0cdf30045 0x364c01145f59d06))) (q (q (w 0x18164c680228c03 0x8a319c2f71c2d 0x332c01146559ad6 0x180e30180228cc3) (w 0x8a05ec0bd0045 0x2aa4011466394aa 0x19de6ea80228cd7 0x8a33dcd110045)) (q (w 0x24bc011468397fe 0x1a2e3ac80228d0f 0x8a34dccb70045 0x237c01146b9971e) (w 0x1b0e6e680228d83 0x8a369ce5b0045 0x2b401142d985b2 0x1b567208022815b))))) (q (q (q (q (w 0x8a270c4e10045 0x49401145338a66 0x1b7e5708022824b 0x8a375caa50045) (w 0xbdc12346f58e6a 0x10862108022848f 0x8a246c2f70919 0x2dc01147099712)) (q (w 0xd617b8034816f 0x8a237c46f0045 0x3afc011415f82be 0x16e02d80228e1b) (w 0x8a199c3330045 0xdf401142f985f2 0x5d60ba802286fb 0x292029c0530045))) (q (q (w 0xbdc50240a585ee 0x8e7ea802285ef 0xfba387c6131ca9 0x54238cc5bd0cea) (w 0x12620a8c5850afe 0x222c1c28883141e 0xe941d587ca8933 0x243c287a301ae)) (q (w 0xcc466b8eae8013 0xcec68386a11d56 0x222c1c2888513fe 0x220c5078a4b150a) (w 0x1c6c37c871708f2 0xe9674289be8663 0x2ab41d282490201 0x371441e43ab879a)))) (q (q (q (w 0x1ca637e8e048d43 0x48a226c4c30899 0x123c2f341238a6a 0x107c37983030a02) (w 0x4861a58120883f 0x127621a884d0939 0x130e2a48a011001 0x1c0455189ff0121)) (q (w 0x28942e48a348123 0x1c6c37f839f05c2 0x182c4cb853586ae 0x11fc0658a768e5f) (w 0x5744f2872f132a 0x28b42d985150ee2 0x11c42a785890dbe 0x3d9c2098437165e))) (q (q (w 0x352471e845b19b6 0x135c30384eb1346 0x19d432383308dbf 0x1d46f4807a8e5f) (w 0xe4a399c4eb1a76 0x1ccc1c9c01914da 0x37a406086a88e67 0x1ccc2758d3b0622)) (q (w 0x1a4c1f143938726 0x11fc4cb46898d12 0x28b42d9877102ba 0x2ccc4c1858909ae) (w 0x112c482447f8726 0x282c05183af197a 0x191c287888f0fd6 0x27a423f8f2b13ce))))))) (q (q (q (q (q (q (w 0x25e413185150196 0x39844ec84eb1756 0xe4c59989830b12 0x195a1c9c4eb1bf2) (w 0x1a22225c4eb1bf2 0xe4e536844b0726 0x1f2442b880d0e31 0x1c5c31a86491106)) (q (w 0x112e2c2857f1226 0x10dc2918bf1002d 0xe4c075840688ff 0x1b5c16884fb0836) (w 0xb4653684eb09fa 0x16244bc80bb0a7d 0x1b6432b82d10036 0x13ac53684fd0dae))) (q (q (w 0x1dc41698ab28177 0x191c795822485a3 0x27a44ec89e70dfe 0x262c18f852a8727) (w 0x148a18fc9811312 0x15642a7801b01ba 0x5b4481452b8176 0x844ce416d93c2)) (q (w 0x244c15086470a7f 0x112c4f645898e2e 0x162448689f3075e 0x3cac18f8c6702da) (w 0x103c45e80bf0a0a 0xe4c27582a709fe 0x20ac02884b70ce6 0x22f427f841b0be6)))) (q (q (q (w 0x195c06582a70e2a 0x2cbc291858d14d2 0x13ac02483e3089a 0x15642a7855b0a82) (w 0xaaa024c52b0176 0x241436f84b7075e 0x212c415804b00a2 0x27a44c184ff0836)) (q (w 0x135c29580bb0ab6 0xa9c53485230092 0x195c38a842f0b1a 0x2864235404b89d6) (w 0x3ac21782a709d6 0x14ac2c6804b087a 0x1ce41b184e88097 0x1c6c38b888513fe))) (q (q (w 0x101c37c84530c0e 0x4463f8dc70812 0x135c0258017029e 0x15642ae852b0092) (w 0x2ec2a0855b0a9e 0xc543688ca48093 0x223c44187eb10ae 0x2ee1dd81008097)) (q (w 0x2320a7c17d17ae 0x6441bc84910842 0xc1401d855f0312 0x7445eb8073083a) (w 0x1c5c478888482db 0x25f2155c6f906c6 0x153c658431f8092 0xa5c4ca43938ab2))))) (q (q (q (q (w 0x12e0f1804a852f 0xc660f080d10631 0x108620a865d1c61 0x35a2225cbd70491) (w 0x272a248c2e106aa 0xdbe1ab835506de 0x384225bc39f10bd 0x1c2c295c3090de6)) (q (w 0x16262a082628ab3 0x330402c8ce50a65 0x384441e8a230206 0x106408f8e0702da) (w 0x24a42ac837b04f2 0x1fac5ad416d9322 0x1c5c4e1888f03c6 0xbdc37e86070c3e))) (q (q (w 0x66c4be80cb129e 0x13b451184510206 0x20f437286f30dde 0x5b44948e071c22) (w 0x210c55b88048337 0x18a40c0845c85ef 0xbdc2ba85a48caf 0x230432b89c9097e)) (q (w 0x253c0ae817d0322 0x1504039866d020e 0x13fc27686ef16ca 0xe9437e870b0846) (w 0x66e0cd816d1322 0x1db41fa87b716a5 0xe961aa88e085ef 0x38421facc0b0201)))) (q (q (q (w 0x381c350465788de 0x197434183f48cbb 0x153429943f58286 0x27244e184191c4a) (w 0x1ef410c861b0c26 0x23040b882b10ff2 0x5cc0bd805f137e 0x12d4080810302fe)) (q (w 0x285c2ac834502da 0x195c47f81ad03a2 0x15363a6866e8433 0x2b433d869b04da) (w 0xc2c20f846f0846 0x72625a81c90abe 0x234c0e48a170205 0x8644a785db0c06))) (q (q (w 0x1164303891a8393 0x25f402c839d13ea 0x86608180cb08a2 0x238410c81d11079) (w 0x384409c86e51446 0xc0c20c8e07023e 0x5b449483450cae 0x12d429581c907ea)) (q (w 0x11417480d682db 0x184c0258a130636 0x1f1c49587a103c6 0x1161cf888f0fd6) (w 0x7264e086990a1d 0xea0c2c18509c1 0x73e0e785e704de 0x252459083570f15)))))) (q (q (q (q (q (w 0x1b445e34219929e 0x23c417d844713d2 0x149433785e7035a 0x221438585c5005e) (w 0x220c42b888f0f26 0x1962136c6fd0e2e 0x2cb41d0847b05c6 0x1e2c7408e510da2)) (q (w 0x19d42f882b31d4e 0x9b44e189c91322 0x223c3c987ff0b8a 0xe144418a0f10ae) (w 0x9b637e87171116 0x275a137c36f1321 0xb8e1ab898f0aba 0x267c2bb82ab11b5))) (q (q (w 0x179c0d682e31326 0x9bc01785250cde 0x8642a0870b04da 0x109431486070a82) (w 0x1bbc0e7811f08c6 0x187c21984090e16 0x127c20c845508ba 0x10a42758e071446)) (q (w 0x6240178b288433 0xf340cd81071d0a 0x102408f84eb0432 0x10a451184550866) (w 0xc1a0cdc4191c0e 0x66c0e880ad0a9a 0x10cc204811f039e 0x1bbc379870b08c6)))) (q (q (q (w 0x288c22e862908aa 0x2b620c8e070852 0x2b422180590205 0x115422e861f09d6) (w 0x381c2148a230832 0x2b6366873680b3 0x66e46c83631315 0x420e8c4850ad9)) (q (w 0x187453d42198946 0x13d429f8a3d132e 0x222c478838506ae 0x181c37e8717110a) (w 0xc4c4e5426d835a 0x19bc2f3826d04df 0x12e451185c5039e 0x10a41d481d10a82))) (q (q (w 0x10643778b13098e 0x131425180350e16 0x381c27684850766 0x26c20e7c4eb00b2) (w 0x15cc2f38a7d035a 0x1914327864d0cf2 0x59c35286a30b4a 0x253c4e188ff056a)) (q (w 0x223c3c981090a4a 0x222c1c2888d108e 0x1c5c44289ff0fde 0xd5c0b841678dfa) (w 0x1ffc0b3853f12b6 0x59e37e8717111e 0x59e0b385251181 0x9b64458385172d))))) (q (q (q (q (w 0x275446182b51e32 0x9bc0b38951139e 0x181c0e7840b1d42 0x131c2518b13006a) (w 0x7441d98495098a 0x10643858541090a 0x12e451184eb0dde 0x13b421480590752)) (q (w 0xeca01ac11f1c0e 0x290422c84870946 0x1bbc20c870b0c5a 0x381c2148a2309da) (w 0x199c10c416780b2 0x73e37784590c66 0x9b210cc42b09f5 0x27244608717056a))) (q (q (w 0x1bf401786bb129e 0x187c10c84c709d6 0xd40e786070c52 0x16425c8a230832) (w 0x59c70384ed0852 0x275430e8ad4806b 0x1a2c2928951139e 0xbc05b81d10df2)) (q (w 0x181c30f816d0972 0x131426384a308b2 0xd408f84850766 0x288c02c83a902ce) (w 0x10a437984ed09d6 0xd67088e070832 0xeca02cc55b0291 0x2bda0b3c4ef09da)))) (q (q (q (w 0x73e175867703fa 0x23ca0e8c0351ead 0x31bc6ca8947178a 0x1be438b8883141e) (w 0x36d44a781011642 0x3b520fec1930092 0xab43c5854b0a8e 0xed40b583dd07ae)) (q (w 0x12544a589571292 0x1ffc017809b11aa 0x2c8437c8717111e 0x7f445a8049129e) (w 0x16440bc808283fb 0x252438d8b9111e6 0x7f42ae809b0433 0xbc38b8883141e))) (q (q (w 0x1244a78b210df2 0xd141ab852883fb 0x1ffc1d1816507ae 0x8642c888ab11e6) (w 0xbc590818b0106 0x25242ae8049129e 0x251c6378af08107 0x1fac51381db167e)) (q (w 0x30cc0e888ab0bfe 0x23cc25884b30956 0x132c0c684270b66 0x2c844a48083116a) (w 0x7f43038049129e 0x20e04d855d0252 0x9541d1829b095d 0x6340bf88f2831b))))))))) (q (q (q (q (q (q (q (q (w 0x63210ccb2102ba 0x16cc2c888f302c2 0x26c4a483b50432 0x253c0178b210992) (w 0x86604188d50092 0x8646d781a30381 0x6ba0e0c1fd0c0e 0x45c6d781a30832)) (q (w 0x181c024894f005e 0x28402e8204822f 0x169c5fd8abd11e6 0x25241da8aa1009a) (w 0x10c41ef8c1d1dc2 0x1be4017809b006a 0x181c024894f1642 0x13240e085410106))) (q (q (w 0x7f408b81d10d0a 0x2861da8af28107 0x41c13580790919 0x14e4384813b027a) (w 0x62c2d980c30b32 0x253c01784d70aee 0x26c041868d0092 0x58426b818c8187)) (q (w 0x2354024894f1642 0x20c2cd80f08277 0xbc1da813b11e6 0x25240618049129e) (w 0x367c24140c38136 0x59c207895309fa 0x1a3453684fb023e 0x256c041809b1292)))) (q (q (q (w 0x1c5c44289ff109e 0x2c8437c80c3022e 0x1a3c041c049129e 0x3c62c983ac8187) (w 0x2e3208bc5791191 0x2a7435a411f881e 0x26c4a4821111e6 0x253c04189511002)) (q (w 0x3a42a8413b8186 0x344a09ec4830e2a 0x15bc4798cf30ae2 0xc1c5078a5b13fa) (w 0x2bcc06783451106 0x63637387110e36 0x39c06e85d11035 0x68e061894f09d6))) (q (q (w 0x63454e8339019d 0x251c0d18e330e22 0x4a419b8cfd027a 0x25445ae84e90df2) (w 0x253c2758e3b0106 0x252409d84830186 0x2d7437c872b0142 0x253c275813b0906)) (q (w 0xdfa050c09b0186 0xd4061894f1a8e 0x36bc254850a819f 0x169425c871706fe) (w 0x25240b780cf0ade 0x25442a4809b006a 0x1be4061894f0106 0x2274423889b156e))))) (q (q (q (q (w 0xe8c479413b8142 0x26c19680f11292 0x253c067856f15de 0x2adc44a8a0f0186) (w 0x4ec46a80a11136 0x33e37e8e5c8143 0x2844ae82611eed 0x1692078c0c3129e)) (q (w 0x283c4238c8b0d3a 0x244c441888d124a 0x25541bf8f57081e 0x15e432a850b09d2) (w 0x3c447988650746 0x5bc01a89530df6 0x15a47bb88d5092a 0x20c4a8894b0a82))) (q (q (w 0x2844ae80c3129e 0x25742d7809b1292 0x20e061894f0142 0x323204dc17f0b6d) (w 0x584050cc330746 0x11e02381ea8187 0x2c5a078c3a11275 0x1614230413b84a2)) (q (w 0x20341f7413d8afe 0x34ac3b187c30d92 0x2c6c0218a0a831b 0x32d428b83e28347) (w 0x2f342ad80351f7e 0x6be383876f032a 0x1d420e0c4a71e85 0xc120e8cabf1a2a)))) (q (q (q (w 0x26bc19941eb838e 0x1c3413189bb09f6 0x39441d08bb483fb 0x19d46e18eb908f2) (w 0x27fc5808883141e 0x3aea10cc71b110a 0x15045fd42518df2 0x9ae1cf862a84ab)) (q (w 0x1ce2052c24f0149 0xdd2127c54106c6 0x37247658da71ba6 0x1d9c02186730502) (w 0x2d445518d051592 0x18643058699141e 0x312c52f87f50fee 0x24a44e2834507ae))) (q (q (w 0x6bc4c8839f0ed6 0x1aea136c9c10df6 0x103c69c89131bee 0x249c32286e10e4e) (w 0x9b40128f690ea6 0x1a9c516815d0ade 0x1c1c2ad89c114e6 0x9601a897d0ed6)) (q (w 0x158c470835518ed 0x9b60bf88ff02ba 0x9be35d860b0a1d 0x7241a285e11955) (w 0x23fc136847718ee 0x25343fb815d02fe 0xd44e0888504de 0x1b9471641c9996a)))))) (q (q (q (q (q (w 0x6b44cd802484db 0x19cc35b86450baa 0x1d943b3840f0d92 0x1a6450786bb1956) (w 0x313c3fa86070c16 0x270437d892918ee 0x5740e4884f006a 0x135c3b585b10ade)) (q (w 0xda40bf88ff0746 0xd5423b87528393 0x166439381c9068a 0x92c1b485b102fe) (w 0x158c47084d70ed6 0x7f430587288393 0x37dc35d8059004a 0x38b447f86ef02c2))) (q (q (w 0x238413681c91b1e 0x1dac01a89c10ac6 0x1661e689290b36 0x38d41428bdd1385) (w 0x144c4e58541042e 0xbac2dd80230b86 0x5b44e086fb1252 0x6c45ac40238906)) (q (w 0x397c26880b3019a 0x283c2bc83af022e 0x221444187eb109e 0x8c4be8717111e) (w 0x2714349814f11fe 0x20c4e086fb1342 0x5b42cd80bd0d32 0x2f5c50b40239322)))) (q (q (q (w 0x23fc0be814f8202 0x1c5c4418a0f13fa 0x19402d897d1396 0x2f434c80231392) (w 0x26440b689c10df6 0x19aa011c3cd0b36 0x57c0a1858b16fe 0x33040a781011b8a)) (q (w 0x5b401189bf155a 0x48c2fa4023879a 0x1784203837b06da 0x13a43308483045a) (w 0x9e42b6405b8a5e 0x21c46e885310d82 0x40c08d8195009e 0x13a424480e71b8a))) (q (q (w 0xcfc78c40658cc2 0x60422a411b8c8e 0x5b611a8082829f 0x6c623b82790611) (w 0x72636d86f10611 0x8d646781f711b1 0x196032815f00b5 0x92e36e86f30611)) (q (w 0x1c5a075c0eb1269 0x8a136c6f90672 0x1954011406580ca 0x8e01180e700b6) (w 0x16e3c484570be5 0x8e03280230205 0x1482032cd571949 0x39c081804f0496))))) (q (q (q (q (w 0x92e0be8528809f 0xc22142c4cd020d 0x2732171c6d90dda 0x1c7428043038a4a) (w 0x46c4428541109e 0x36bc18182830e2e 0x6b40e681c30106 0x362c16c411b8df2)) (q (w 0xbc01141cd841a 0xbac36142d9816e 0x1bcc08d81cc8607 0x120c05e86c30106) (w 0x46e01182d9060a 0x32840ea8fa907e1 0x17cc18480db096a 0x41c08080310b16))) (q (q (w 0xc1401185051b8a 0xf620e6c11b032a 0x7340f586c305de 0x2ea08dc11b032a) (w 0x5f4142811b02fa 0x149401140bb8236 0x1b0c63e88aa8237 0x160c1d780d30eca)) (q (w 0x46c480897f0e36 0x34e12580230606 0x1e047d185d103a1 0xfcc37982ed0796) (w 0x1db402985bb0362 0x92c06980b708ee 0x2ec18281a505c6 0x248c17686c280a7)))) (q (q (q (w 0x2ec02981950ee2 0x16fc07c4053860a 0x61205dc0230a0a 0x17ca05dc0bb045a) (w 0x3a1408080bb0b7e 0x2ee0ca8b7f1b8a 0x13ec27e8d8b08dd 0xd44e640d38906)) (q (w 0x186c19d864701f3 0x46c05e80830df2 0x2ec13c80b7068a 0xb14141418580a6) (w 0x8b410b83b707f2 0x14c1bc802302fa 0x34a0c2c1850176 0x6c65a680bd0a82))) (q (q (w 0x8c292897f1202 0x9e405b8379068a 0x61602980bb030a 0xde41a281b10045) (w 0x25fc0298279016e 0x8c29280bb1202 0x16fc5eb886a8363 0x6141f680bd1cda)) (q (w 0x2ec08d80530362 0x73c5948b868177 0x34c6c585330b3a 0x8c28280350da6) (w 0x2f4241837b04f2 0x75c1bc8e350e1a 0xbac029822d042e 0xdf466040238176))))))) (q (q (q (q (q (q (w 0x1ae406d80e50be6 0x8c05d8195045a 0x8e01181950202 0x130a029c0670105) (w 0x134c67340678af2 0xd44c040bb8ac2 0x34e0c88258817b 0x354c0758dc10d51)) (q (w 0x212444486a88237 0x6141b5811a830b 0x8c4041411b9aa6 0x73657180828363) (w 0x11c45c68597054d 0x3ac203846b0812 0x1246a98dc100b6 0x16a0e7c3bd0a0a))) (q (q (w 0x2c6a02dc5051832 0x29820e8c7eb061e 0x29144e741d7806a 0x7ae4ea860f1406) (w 0x1e9a10bc6d104ad 0x14dc5118df7153e 0x8b6311892d0dde 0x8c62ca85930f4d)) (q (w 0x13ac7318515165d 0x95e250892a8497 0x4bc71542598482 0xa6014809c825f) (w 0x26bc2bb409d8346 0x9e606d80e5003a 0xa0e0b78169119d 0x23f40b5806d115d)))) (q (q (q (w 0x1b44564285919e 0xa140b08165003a 0x4046e2810701b6 0x402036cda502ba) (w 0xdf413c428582ba 0x4a41e680c1050a 0x1b60ae810700da 0x4a6435816911f9)) (q (w 0x36d4142ce9b0cd1 0x38407280db0252 0x574080806d02ba 0x4a601788e080db) (w 0x13fa153c02f12f9 0xb16203840b0e0e 0x101a16cc705147d 0x1ac01142e38852))) (q (q (w 0x1d42878849111e 0xb4400e80830c32 0xb8c410867114e2 0x206403d85f3035e) (w 0x12441e8407047a 0x1ee20380c10826 0x101c2f9845701d5 0x8f403d85dc847b)) (q (w 0x8f638a8cae80f7 0xb462f9862301d5 0x190414c8fa108e9 0x69c03d85f301d6) (w 0x159468f86408533 0x1ec38382d10532 0xa6641982c51066 0x1132162c62f0105))))) (q (q (q (q (w 0x120c17c42d189ae 0x3ce2ca80f285c7 0x6aa118c58f0461 0x18ec12341ab81ba) (w 0xbb60118332848f 0x9ca177c7011361 0x60c2134273941a 0x1be37f806e8307)) (q (w 0x35da0bac1a502e9 0xd5c36a42f98c6a 0xc4e340848a861f 0x1cf202bc40300ad) (w 0x18dc58543338df6 0xcfe0b087288673 0x7f2048c3570121 0x3409341fd8046))) (q (q (w 0xda638189aa824f 0x4721b6c16709b1 0x1c6c76c411d8c26 0x18e0c3806286f3) (w 0x113a001c1b30005 0x42400441b38c92 0x90e12182988013 0x20a07dc0fb012d)) (q (w 0xb2c04142c98592 0x7160e280828597 0x20a0e1c1c30105 0xb4c04142bd857a) (w 0xdee310808285a7 0x20a1bec6250105 0xb54041437f8c4e 0x1de03b808285ab)))) (q (q (q (w 0x20a03ec07d0105 0x71c041407180e2 0x7c60f88082838f 0x20a0fac1f50105) (w 0x7e404141fb83f6 0x8be117808283f3 0x81a041c2330105 0x8341024207841a)) (q (w 0x8261068208840b 0x74a0eac20d03a9 0xb9c02241d3841a 0x177c13481d2808b) (w 0xb4c041420d8bca 0x9a603e84588467 0x11621d0c0351329 0x8ba1d4c07d058a))) (q (q (w 0x6940d380eb06fa 0xea2075c0c105a6 0x1ec2f980eb0812 0x37dc071882281d7) (w 0x13ec6a38a490e22 0x213c42b83691096 0x1c5c44788851106 0x17cc01a80491042)) (q (w 0xa6437c840d00f6 0x20f40c284eb01d6 0x186401a8820834b 0x208404b8884834f) (w 0x20c41ab80350e2e 0x3ac0d381a48753 0xa6437c83a8834b 0xaaa1d4c0eb034e)))))) (q (q (q (q (q (w 0x1dc400e8a730a82 0x17cc14c8577032a 0x6d41d481a700f6 0x177407580351042) (w 0x11ac1b6401d834a 0x7401180c108ca 0x144c0ea401d80f6 0x1c40ab801c80f7)) (q (w 0x38416a81988183 0x20c71e810714b2 0x8cc20d8de91c1a 0x69603e81b081d7) (w 0x38d20d3c4d71a91 0x7160d88e75038a 0xd9214cc483060d 0x3aca155c8a910ba))) (q (q (w 0xd5c72c436580fa 0x2e005850686db 0xea603e82c508b5 0x167a1d6c33b1395) (w 0x1c466043b38a8e 0x41c029801c876b 0xf2e32380fa876f 0x15bc3648b450a39)) (q (w 0x282c4f687630196 0x215c44787eb075e 0x1bf438b8883141e 0x14c6e043d98cea) (w 0xf7e03b810487bb 0x10d414984a71af1 0x273c3ed81fb00b6 0x183c50181eb00fa)))) (q (q (q (w 0x7ae34986070c36 0x129c1a08d790039 0x1f6c30f85c10526 0x25fa149c4350e22) (w 0xf8e06580e90aa6 0x346c1f6c6fd1d82 0x4fa1f7c9d503d6 0x264c0f988e306ee)) (q (w 0x17ec0fa86db10fa 0x1d9c30c8673041e 0x1d9438d89d707da 0x14e41d787f51156) (w 0x27ec3f5856f1046 0xf8c28d89cd12fe 0x13c420e803701d2 0x13140c084590dd2))) (q (q (w 0x24b40a184a900e6 0xfbc31184350e22 0x29241168d7c806f 0x30641f780371612) (w 0xde4968711086a 0x370209fc6fd0c19 0x7dc480418180d2 0x1954375886a83ef)) (q (w 0x2cbc29c8826841f 0x1cc428f886b1ba2 0x1c54496841b0826 0x37a2116c4eb1a76) (w 0x36400e437794b2 0x25c70740df81be 0xf8e30c86fb06ae 0x18641e588851e31))))) (q (q (q (q (w 0x10e40fd85fe87db 0xfbe0e3870c83f7 0x40c08080770331 0xfd6038810287e3) (w 0xfe628782711109 0x120c27e8af90611 0x15bc11881f68807 0x83e116820e83ef)) (q (w 0x38c5248a2301fd 0xdc60c89011452 0x101e4c98023125a 0xdc4204c07d1455) (w 0x19d41ec890101c6 0x220c42b8407139e 0x7ac01186fd0e2e 0x352a1b8c99313aa))) (q (q (w 0x1c7c115856f03b6 0x39dc33a8857141e 0x36845148037139e 0x7ac1b8897f01d2) (w 0x264c01186fd13aa 0x19941f386bc83d7 0x41434882cd099e 0x288c1dc8e35165e)) (q (w 0x200c04389791976 0x10bc21a80e90e2a 0x208c11684fa810f 0x7ac043842f02fa) (w 0x37446d0892d1326 0x3702043c0e90e2a 0x28a40ac422b87fe 0xb4c0b641599202)))) (q (q (q (w 0xb360398c88845b 0xebc09f807d039d 0x264c011808712fe 0x14742b78407139e) (w 0x1aaa09fc2cd1612 0x114c02f89cd081e 0x8c42678a9f0842 0x1b8c09f89010812)) (q (w 0x21ac28e87d70dae 0x7ac37e82cd1612 0x264c011808712fe 0x4fe20389cf0302) (w 0x28ec3f387f10081 0x17c0ac83af1b6e 0x27340da8795042a 0x181c162862903c6))) (q (q (w 0x8c043897f03d6 0x10620389cf1326 0x1a032c0651b6d 0x20c0ed83151aae) (w 0x182c2de806505a6 0x1c5a032c02305c2 0x3e2166c6130096 0x21c4bf81eb00ca)) (q (w 0x109420389cf1326 0x1f2032c041027e 0x25fc37e8065059a 0x273c4c98023010e) (w 0x10409f8425080e 0x1df466e85e280cb 0x1b5c4eb851f03ee 0x8c0f5820d05b2)))))))) (q (q (q (q (q (q (w 0x10240f18613084a 0x1941d7890101c6 0x25fc20389cf1326 0x4fc224805f010e) (w 0x1cc43584f30082 0xf4c0e941818302 0x28cc59785e303a7 0x24b403981810dc6)) (q (w 0x4fc20381eb0046 0x240407184090082 0x21c4bf8065075e 0x1941d781591326) (w 0x1064c9808712fe 0x1e5410a805f02b1 0x78c02089cd036a 0x240407184090c26))) (q (q (w 0x101c4e78065075e 0x264c011808712fe 0x22c77087a68083 0xebc2398901139e) (w 0x2bbc6e5832d12fe 0x76c4718c1f176a 0x85417783630ca2 0x25c07d8857141e)) (q (w 0xaa414f87c10f26 0x38ac44788851106 0x230c43589d50e2e 0x1cc1f68619036a) (w 0x17c03e807900d2 0x8c37e89d1134a 0xd44e6814913ae 0x1964c98041137e)))) (q (q (q (w 0x8c5488a29020d 0x1044df814913ae 0x8ca043c0651326 0x18645018a6103f2) (w 0x71209fc9cd0c0e 0xaf40ec824d05e2 0x7e404181b10592 0x3154081415986fe)) (q (w 0x1cbc4ea82c50016 0x24b44d28159139e 0x5244eb802313a2 0x21c4bf813f139a) (w 0x264c020803500ca 0xd8c60f81068303 0x60438b8885012e 0x194043897f027e))) (q (q (w 0x52401a89d7139a 0x264c01186fd0082 0x1e2c2a083828083 0xbc4eb8357125a) (w 0xb5414240658082 0x7e448080830142 0x181c5018a6100ba 0x275c1ab83e300ca)) (q (w 0x19602089cd005e 0x21e09b81f9158d 0x3a44e6861914c2 0x21e0748086827f) (w 0xe2c54d8e871f25 0x1c5c44283e313ae 0x26fa0c0c0410df6 0x72032c0651d66))))) (q (q (q (q (w 0x40c06d80e507de 0x240461989d681cb 0x3a407089bf0292 0x220c50781030082) (w 0x19407286190e2e 0x19601a89cd0df6 0x39620a86290f7d 0x57434f83551895)) (q (w 0x2cbc7dc41c58dfa 0xa4a0f5c92d0f4e 0xd1418241f79832 0x24041428a43006e) (w 0x32c071856f0b46 0x13c45248ce106d6 0x353c26d84cf03d6 0x1043038a0314c2))) (q (q (w 0xde01a806512fe 0xe7c1508f350635 0x1e9a0f5c88f0fd6 0x292428e84f1094a) (w 0x2a7c22d81eb0196 0xc020f5c4350082 0x4140658ded042e 0xacc75383db02ba)) (q (w 0x7ac1bf862313aa 0x1ffc37d839f13a2 0x2214427888f0fd6 0x1944bf80370a1e) (w 0x7c0208035139a 0xc140ae820a820b 0x34c20f5c1c7020e 0x5740e28c4b019a)))) (q (q (q (w 0x68c13b80cb01fe 0x27444d282e1160a 0x1fac44586fb073e 0x143c4418857111e) (w 0xd44e6806512fe 0x15bc72f41c58082 0x7140f581e3014e 0xe7c00f8105139e)) (q (w 0x25fc01b850f0df6 0x10401a89cd00ca 0xdc5848102806f 0x194414a85cc806f) (w 0x1b441738281176a 0x27fc6f6831b0406 0x14243ff87eb109e 0x3954542888f110a))) (q (q (w 0x1c6c37d839f0a1e 0x225c0b38588820b 0xb7c0ed830f1dc2 0x120c1cf8ded0636) (w 0x2f141ae869e838b 0x1fac3fa88ab07ae 0x32c0ae81c513f6 0x7161cf8103020e)) (q (w 0x36240658f13113d 0x2c5c0ae85c901fe 0x714202853506ae 0x280c530860b0f9e) (w 0x275c38d81050c0e 0x1bec01b89bf0292 0x25fc1cf8035139a 0x1044e889a500ca)))))) (q (q (q (q (w 0x1960e38304806f 0x7162758d3b041d 0x306444785a9139d 0x21ac37d87170562) (w 0x1cc4e686191186 0x10401a807d00f2 0x6020f5c03700be 0x1f44e6813f1c66)) (q (w 0x13ac01b803501d2 0x7ac4bf81c50e2a 0x3060fc80c0827f 0xda0c0c4830d0d) (w 0x82209fc13f00d2 0x3bc0ab8329051e 0x4fc0a441c585e6 0xbac03d870c8293))) (q (q (w 0x1041f180730906 0x275c07c85c5006e 0x1864082407b8292 0x5244eb807b12fe) (w 0x1044e889a501f2 0xda020c13f137e 0x10403e407b80fa 0x1c40834037806e)) (q (w 0xcac04f80828083 0xb2c0b6409f864a 0x360c0e88d2081f3 0xc8c0d183d513e2) (w 0x1fac3ff839b05c2 0x186458f41058f26 0xb40158a74827f 0xb61a78f828057)))) (q (q (w 0x5260fc837b1371 0x172a04fc09f0361 0x1d8c5108a4b0786 0x6c638d85bd1776) (w 0x1c0432981b90b9d 0x1c041b086531746 0x85403082ba83a3 0x2d1c06283e5163e)) (q (w 0x338c0d4835f069a 0x139c3e08f99036a 0x762030c2e10f26 0xd44f241eb84ca) (w 0xfcc0be8fa88413 0x73a105c38107f6 0x73e275807d1432 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,51509734987502575441508606129801043986),(2,309071608111263740474642383307061949402243750525288452),(3,1612345298226036774),(4,2150148362716445149295238034014212),(5,1044961571749560453),(8,119860593524869),(9,139101174423664),(11,119860593524871),(13,119860593524883),(14,9798992004),(16,16107708528),(17,1581108),(18,9335137992516650319958),(20,166648580919173126),(21,1387146622072692741),(22,11363757363134139375636),(23,2072663),(26,229),(27,1835104),(28,262462633466165444101101944862),(32,10738507816),(34,34437881322443502653391441991401104179193775988766),(35,262464748901864310168371920935),(36,1843415),(37,113945095885355379990126633),(39,1108003718450700340),(41,9195020328),(42,2292169807269766153997007519555616),(43,32040039488516880866050069),(44,9335137992516649533505),(45,1040449720550473860),(46,1040432129907859521),(48,589387670849199347583846101153986721947677),(49,7785255668566795108497),(50,103363018915880),(51,37782510891624570758094877),(53,8782545833105299738314094001070109),(54,100609676443681),(55,14020088513049668362285),(56,9195003944),(58,123708011634800),(59,9731907624),(61,15033172008),(62,1122344),(64,8412431456273702166628),(65,1044931881714384936),(66,1013422626704695429),(67,127008022913064),(68,557139516642199178836859674678),(69,8080543186434577793156),(72,15385147566805177770004),(73,113945870693662265891635229),(74,370272078236985594391291418254612587675654),(75,126035128849273409461723177),(76,4422080338314117699579800034803847),(77,1153045214564843679),(78,767541564736520356420810629141),(79,74357498019799896817729576),(80,4612077867333123833887),(81,563009334028967965),(82,5111724359635903712645982817001517),(83,113949449821378075852988457),(85,1720442134375030846),(86,14020088509751603200051),(88,1085469776657268881),(89,520010609654045720836650860347833543065631),(91,16912449588),(92,1040449725516660871),(93,9445818456958303740061),(94,12214632502),(95,1491011),(96,8523364136588206456872),(97,4612077867333123825693),(103,11363487112521276694548),(105,106115154190449),(106,4828255632155160073100154185134072239816556584),(111,10671546500),(114,132506520756360),(117,596757224233973749362247901224),(120,1720437186371264559),(121,118211392823431),(123,11363685274753373151252),(124,8892375573760316604456),(125,126035128867289459990110249),(130,71946818293842180115027956176467173423),(132,67),(133,1135024764445753439),(134,1032478867289171909012273487901),(136,1753254225954763819422961832527388271059811970501207703556),(138,6715263396914370191391),(139,210013230948383),(140,75566055071188231870718099),(141,968389377733460022),(142,495452588222111785),(143,16376324165),(144,15089999660526313381934),(145,995397782834741403),(146,1139542662422175796),(147,66498963746530484617977989),(148,139102583488540),(150,4612122903329062166566),(151,49187399159698885837442717665382965284),(153,3837341632337058996253),(155,127008023134391),(157,93091568025197764837515309),(158,15053020597939398524959),(159,10920927384338698674214),(162,232751467765222564116929134614),(163,139103523487844),(164,1040457421293019176),(165,2535578531065630330133438769119292),(166,8560329705424642687109),(167,8892312537111576248453),(168,32040039443471537736613919),(169,178125984538633),(170,549710363109187388973622886534),(171,118209782268051),(172,571997214042831181119618457640),(173,7221102354620742551817084098486313),(175,9195003956),(179,14161658060),(182,1044931881580167208),(184,11806353092076122742801),(186,120957353115700),(187,4612154446118639804447),(192,135252212367412),(193,1013430876330254481),(194,968354193227153462),(198,520010941839332878283232819386161406787628),(203,1139528915506970783),(205,9297978754047796494389),(206,7464808182514804135206361469042733),(207,564558692109422070631152033820),(208,11806353092075787198481),(209,1396149973036736519),(210,127554490236968),(211,8892375605650248097928),(212,130870057143776410199203876),(213,118207634505791),(215,16980385985),(216,4259929638040117430992961071562445587168575532),(217,7464808181607777688554819541139497),(222,10773132750418941878276),(223,4169428084750654242847),(224,9076843046387410673871),(225,95118829191208),(226,74357424376948135702872105),(227,90718635196456),(228,15235252276),(229,11363757329598631878676),(230,1085473624209555496),(231,134154848575528),(232,37783433336941040000999469),(233,596757225119516543542083625001),(234,1026915284114505769),(235,126458870440032),(236,1026915284114505781),(243,128462463042699176935047215),(245,1026924629963341877),(246,25569427560),(247,11806208965891655467037),(248,100617059360808),(249,11806208975238309601309),(250,127005338427432),(251,131956899356887),(252,127005875298344),(253,1071984270166253608),(254,120958561304628),(255,72544072541029185182908548),(256,127008492937414),(257,940931148534693700615275003949),(258,819750800901324841),(259,1035927981531652137),(260,138553901154409),(261,9445872482560102498477),(262,604184865318429929678664278057),(264,563003284097769503),(268,62642404889800862149185412791263576129),(269,210015110283311),(270,1153045214430617760),(271,115465919339359775612452942),(272,108202919607636519910367311),(273,37782732329121247551463465),(274,563013732344332380),(275,113945095885364726040289321),(276,13577312602188096593959),(277,14429905031),(278,8892375584755432882216),(279,1044931881714614312),(280,1004420928095117408),(282,55011954666223187994066972),(283,37783064393032572460245033),(284,307041168638452088749129302044),(286,7932924208294592167999),(288,1720442135247331383),(289,4564094347064296982101502693138485),(290,9003002006002027700374),(291,1711473419906539573),(292,100615448461398),(293,139102650949794),(295,114856106887287382634569757),(296,4612154428526923341853),(298,66797763742192079183773727),(299,33854018585813373099032620),(300,63473111530030778348448003184524640300),(301,123709487816756),(302,130870204740245898366582796),(304,14430101663),(305,14765670452),(308,127556637982760),(309,113945870644100677341995061),(310,563007134535966751),(311,1693492563549012069),(312,15385147569556574478396),(313,8302030241950000717958),(316,8301859080971683397660),(319,633898146602654646518383493313),(321,711654509541597217),(323,131949717749847),(325,8855301951524280041616),(326,7181353014),(330,14020088513050675093573),(331,72846304040971588132962368),(332,103366039732276),(338,11437373169107428777991),(339,139102583701558),(341,15790921891034786676806),(351,1035953271506542656),(352,522476387559612454),(353,139099093852317),(354,16175145000),(355,127557309071505),(359,10537320593),(360,15101280465),(361,132504104607784),(362,132503030603816),(363,3837215530447175655441),(365,93091014645392451370721300),(366,1310865),(369,103365100068916),(370,990892534208200836),(373,12282388532),(374,116010758881332),(375,1387177408666705956),(378,13208422760010325221414),(379,9335137974920974434463),(380,33853944789819433645621292),(385,12617965620),(387,1098981675118133300),(388,134153036513332),(389,134152365310004),(390,126035128889807458127282244),(391,1098976174002413629),(393,4501473984978004402223),(396,11437229051169969790983),(398,15237519568823500128294),(399,123707272642614),(400,118209782218887),(401,1072091135268264128056886992937),(402,104465886920854),(403,118210117550132),(406,210015110283326),(408,37783101322573159821279298),(409,15385147564608570802221),(410,118211393142943),(411,16376357021),(412,277332120254960645426268094510),(413,563013732344332348),(415,468410098931458077),(416,9076843046387410665607),(417,5132068668962635871980456785469597),(424,986391683225870493),(434,14429904936),(435,881451091072486303439392251945),(436,1072164286016540534145626316841),(437,127008023134343),(438,11363757335096324431892),(439,8154424698183241670709),(441,999917328065093779),(442,139100906020916),(443,13825712261),(444,14094753692918695297071),(445,128108608659496),(446,132506789404712),(447,15638257704),(450,3481969),(451,139100905906228),(452,139100905775156),(454,1013431975707672733),(455,16376324301),(456,34155991763765507312132125),(457,1013431426019229760),(464,12885721152),(466,7895909072372920459317),(468,132505111412776),(469,963876435411075158),(470,76170222364662123077484604),(473,2535581007851997329148947311476765),(474,123708011225128),(475,87970729197608),(477,1080951882170687620),(478,118210453299336),(479,860288145685758111),(482,37783101291041914310008861),(484,1153045214363517088),(485,126035128889807458126962729),(492,64983932236877966285905951),(494,14429511720),(495,87970997739560),(496,7896071240446439505981),(497,563005483121025065),(500,421967749321874574138931722802801987092486),(501,17614339910880350967769306588158156806),(502,563012082606710825),(503,100614239846440),(504,8265006123022223065128),(506,10067419176),(507,940927521757162771095495286813),(508,563012082808430652),(510,13134969046239419998249),(512,208915598770236),(513,114855701297610190945681460),(514,11400650843585379811381),(516,675592724959002654),(517,950348591616016516),(520,178125984538628),(523,4612208495364099522620),(528,1099010815599329485),(533,139104328851662),(534,1468220762757849094),(542,122060220784775),(543,8322375767),(544,9224385467181551575197),(546,4612181450124217982998),(549,100616052596822),(559,4280113035199211888657),(563,15503908999),(564,4612194981816908365884),(565,932334193106534532),(571,16980549684),(572,933444573054567718107344601165),(574,134155519369363),(575,1013428127349784711),(577,2007092),(582,5111711973284187454607561636053045),(584,19647332212729982784610326),(585,12953313416),(587,74355948493304302285168775),(588,13909408043659810168880),(589,1040455223410811063),(590,1080990918592037060),(596,1085494518219407493),(603,4169428086949677555753),(605,1098981675453677620),(616,14094708639879320035350),(618,134156526477463),(623,51509329287318229683920250671667920900),(626,36876517584271886373928979),(627,11363649242107862032389),(628,14430011444),(634,12953297032),(635,16376324229),(637,1802436),(641,16846323932),(646,1860034479222349855),(647,25233784933),(649,134152365383732),(652,76171329511625752029921332),(654,122060220711062),(657,123709488226454),(662,14429716615),(663,14429986975),(666,37782806134111940899151904),(669,16376357019),(670,1139514621251829812),(671,16107044928),(673,1044962121102794887),(680,9076897068139576213556),(693,139102315061300),(696,968361341596360756),(698,117658348167263),(699,15101100189),(707,990880987457028148),(719,309519165997544756919495245870),(726,12282232967),(727,16980345047),(745,107598678058758090038738980),(747,107599010140684363212816420),(748,113945870693639722681868329),(752,1098986623591301172),(753,132506520756388),(756,51509734935509093791522631834990166022),(762,118207835955252),(763,108202919607636518030991401),(764,139102583783488),(768,139103322169396),(770,1099003665350574132),(776,15237519568273140015145),(789,113945870644100677342052405),(792,134702926586022),(798,11437445232199360487465),(799,1657386792460492841),(801,35062686128476479662981137),(810,14429495348),(815,1153045214095073440),(816,14765711412),(817,140754468184116),(847,88517128732700),(855,68727060881470),(857,139103322169537),(858,14429716639),(861,139103657705574),(864,16577429556),(865,12617924660),(866,31435871654547254915031081),(867,35062685984355792753778705),(869,210013029818430),(871,1080990364875956252),(884,74357203016031898994720918),(890,12617670708),(891,4612077867332318519313),(900,15101288500),(902,12282265652),(903,563006584578883625),(912,262463237855265752723526688774),(914,4501428928088258117663),(918,11437445226701668032543),(925,121504424329276),(929,123709756670111),(941,9297839136966555172918),(948,2535563672459985595237813312790574),(959,1787965337157812228),(961,1751958533056086060),(962,1823994134176776196),(965,68726456811580),(966,1544786353395785750),(969,3547445),(971,3318031),(972,3547409),(973,1396146124611772457),(974,3219733),(975,1080989267780247616),(978,3350807),(981,3547423),(985,10737664016),(986,3252519),(992,3547433),(993,1769972931565568044),(995,1783483730447679532),(997,1819512527466643500),(998,1842030525603495980),(999,132506722082952),(1000,14942340130748496445506),(1001,170428262178854),(1003,135254360244371),(1004,35061247115800046077214740),(1005,130857387729111),(1006,1153045214363123871),(1008,4612122919272450531357),(1010,3137847),(1013,3547447),(1014,126035128804232467466305562),(1015,1711436585663029340),(1022,609134207402548785087855706262),(1023,3547457),(1024,1711436584387518493),(1027,4280153589037475815441),(1029,12728730841903350251586),(1032,15385134060406556999730),(1033,11363757328498919055401),(1034,1720513060794449982),(1035,468407350286786580),(1038,106389641527148872808505361),(1041,1008928926910234782),(1042,125909182636167),(1043,118209782169747),(1051,262472305979671133941301526556),(1052,1044961021591658632),(1054,963850593599782998),(1059,3514721),(1063,3416421),(1065,1153045214363574432),(1066,1026940575633997924),(1067,3383655),(1069,15100780677),(1072,122060220711091),(1074,436884901539864605),(1076,14429708433),(1082,89464680070542517336350758),(1084,106115154305160),(1097,881506399244266231986032812052),(1099,37783211921949166198513696),(1100,864791743903596608),(1104,3137845),(1105,140752589529248),(1112,35062686155510172390711337),(1113,114856402354971225879380028),(1118,1876183),(1119,4280113035200017334304),(1124,210013029621791),(1128,37783433390982034291671069),(1159,1085491219013312672),(1161,59380540940356),(1163,12282224776),(1167,1013431976714305617),(1168,126034354072493372836585513),(1170,4280113035199211896863),(1173,33854018585804027250196524),(1176,11806208974137992667153),(1182,126459138875433),(1184,13134545706772720951337),(1190,132506655137927),(1202,132506520920197),(1213,96718677764131257546350633),(1223,1134992872366907445),(1236,1612420614974136387),(1238,11437445226701668032534),(1239,887309742778802308),(1241,11437373174605322534943),(1251,11363433064927097757716),(1262,1035953269224841246),(1275,123159665098806),(1276,1720443783440949279),(1277,3383607),(1278,1720443783642275871),(1279,3416445),(1281,1080989269927731296),(1285,1396149973036736534),(1287,3383679),(1289,1396151622304153638),(1291,83021986971678),(1292,16376283269),(1297,116009349562505),(1298,309521886338974364513270726688),(1300,106113677393950),(1303,1080990365010173982),(1304,139103657238630),(1305,1108005919286091926),(1307,7932847631706153353351),(1309,2287643992259098345492),(1313,28412155107919584207036438),(1314,127008962699430),(1316,127008023134358),(1317,210015110414430),(1318,1153054010859307201),(1319,1108009217821139103),(1321,210015110414398),(1326,1720443783441031223),(1329,132506252460225),(1330,88521222651934),(1331,19647258425752038611853334),(1333,886458763716739102561779728391),(1334,1843405),(1336,132506252222621),(1337,1153054010859290784),(1340,1153060608666992819),(1345,968383332164452484),(1346,68726859563070),(1348,1153054010859167904),(1351,269902968640626434001976442908),(1352,562997785868541983),(1357,16980263069),(1359,127557107761288),(1361,3416373),(1370,1108009218089869462),(1373,35062685984358542472372253),(1374,72846562295392469364818062),(1376,123705595445384),(1379,116010759012502),(1380,210013029646387),(1382,1720435537305149471),(1384,860291444891771038),(1385,4612154444469372362783),(1391,118207634505758),(1394,2398346975799809458208),(1395,37783433305389451108974621),(1397,11806353092075787296797),(1399,1679517),(1401,1711436585662906428),(1405,134155519410333),(1410,1396151622304178198),(1414,1441205211434975263),(1415,468426042454237222),(1419,11363716799950899028004),(1421,1396149973036736550),(1426,208915598770268),(1427,1396151622304178214),(1429,4612122897831168360479),(1431,981902929958592674),(1432,8855464076159572877366),(1433,127008694296791),(1435,15369773261),(1436,633901471333153050184327495884),(1438,1724926489730007071),(1443,6247244621162348395399592877989894),(1444,107598936367221066481573956),(1446,4612100397425888780319),(1448,1860038327513047062),(1453,1396146124611698710),(1457,4612077867331848757265),(1460,100615985537171),(1466,87421241925768),(1467,11437274089915827929119),(1469,135254830145686),(1470,14020088513050473570349),(1472,932352885542494341),(1473,7084252354570109820981),(1477,127008022913183),(1478,16376324292),(1480,1720442133703827487),(1482,633901773896676373164203933900),(1485,1720442135448969310),(1498,262472003526792244406432153644),(1501,33551491928950896100589612),(1502,1153045212618539184),(1504,15100797078),(1505,118209782218888),(1506,1720443782971187231),(1513,9445818456958974943392),(1514,9445746396066401747101),(1515,1310853),(1519,1441187618913443888),(1524,127008694263967),(1530,131956697014313),(1536,1153045214563803169),(1541,963870386419851397),(1542,1134995077698977916),(1546,8117414159882596360325),(1548,15503909011),(1549,342311506240749574),(1550,1085494518890414216),(1553,1153045214430208095),(1557,945860547475350514149565907006),(1559,12282232991),(1560,1085494518889906311),(1561,1720443782971269151),(1562,9297978754048064987190),(1563,9297978755151536250903),(1568,1720443782971244575),(1570,1396163716932083743),(1573,4280113035200151650336),(1575,4280113035200017203231),(1576,111225344855152482161532969),(1578,8560113498003617153156),(1582,1080989267109158966),(1583,1135039062794535017),(1584,131956831232101),(1587,16913301621),(1595,1441187618913255455),(1597,1139537163991171100),(1605,210013231210558),(1607,11806425149670160670752),(1619,1720435537305067551),(1620,1013430876330262687),(1622,16980263117),(1628,1657386792460812368),(1629,122060220588179),(1631,122060220391559),(1632,15101075592),(1634,13135216812939207835715),(1636,1711436585461653564),(1640,127557308579973),(1643,210014908588079),(1645,1035953270835454006),(1649,11363649242107862130708),(1652,13134604256868827963428),(1653,113945095885355380191453225),(1656,13208337187768711176199),(1659,107598678076773038438522948),(1660,107598678058756989990314020),(1663,25636462686),(1666,210013029670971),(1667,13909394532861196697679),(1668,87421308928054),(1671,1441220604597854240),(1673,108312969494662),(1676,10738720915),(1677,15503909014),(1684,118203875909655),(1686,9298258014618626179228),(1687,8892344050210917433480),(1692,981902380337037398),(1693,118211594346631),(1695,4501428928088392564768),(1699,15503966423),(1700,1044962121573073032),(1708,14942340134597927993410),(1709,9076883579334148350118),(1710,8228216242957416915008),(1718,127008492937366),(1719,1108003719927685279),(1727,1310743),(1732,14020088513050138124341),(1740,16980385988),(1741,5903480578322597339189),(1746,15100993695),(1753,123705863176220),(1755,11437445230550093045801),(1758,14093821435703349223455),(1762,1310855),(1765,12282232979),(1768,135254360244374),(1777,13208332683068834127879),(1780,1802373),(1786,12953313430),(1787,1108018014988288207),(1792,62129655554115),(1798,1228933),(1799,27918237800),(1802,131957436039345),(1804,77380144848956866029813934),(1809,14899929271),(1812,1139548160517439645),(1813,4280113025852893331464),(1814,16980386002),(1815,16979828869),(1817,1108003719927685270),(1819,10671538321),(1820,74357830281905344559308966),(1822,1085495068646211720),(1825,37783211921949165862780957),(1828,11806353092075787255839),(1834,68726456827966),(1839,1697908740726382630),(1841,16980304077),(1842,16980304029),(1843,1044953324808372359),(1850,1040435979809603750),(1875,11806425149670295044137),(1884,1720443784716410974),(1888,20871807080),(1889,17614340000011127101951973209923690502),(1893,262474118076930293647676858374),(1904,132506654990502),(1908,115465993126336620609208367),(1920,279808000481105357465559973932),(1925,11806425167262682431505),(1928,864778549764063296),(1932,206716575555625),(1941,131956832239721),(1943,9445818463007429484711),(1945,7748182557097831983063236356874284),(1948,12282224785),(1952,10738647173),(1955,127557309087879),(1980,16979828883),(1981,15504023716),(1988,125908243038405),(1993,126038633730647414276530217),(1996,11363649245956488470569),(2000,16980336836),(2003,1098986073970106534),(2008,107601666449312979251273769),(2022,1441187618040913952),(2024,1098999266230403222),(2025,1098999266230403231)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2690459 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7d61be81f51c71 0x83e4b288250039 0x7210bc19507f5 0x46008801b002e) (w 0x27a44c5872d1219 0x6e5448010802f 0x6546e583b5076d 0x2f4c429801a8467)) (q (w 0x1f742c880108037 0x2f5405d8010849b 0x2ef205dc19517a6 0x85c119822f15a2) (w 0x2a24126837d05a6 0xb42117c195149a 0x9962db85b50a9e 0xf242dc848f0021))) (q (q (w 0x12c42cc42778cbe 0x16dc1e48b39049a 0x1c400e4285921e 0xa3e179805380a6) (w 0x11dc1c381c30975 0xa7e0b58c4a8527 0x24601682f90121 0xa860c5807d020d)) (q (w 0x330207cc1c301f1 0x94c1f541c380fa 0x392413a83d70346 0x9d65bb8169073a) (w 0x36608380d900a5 0x2d1a154cc15060d 0x223c3c982e10352 0x323a0d4c6fd0e2e)))) (q (q (q (w 0x1ffc2ec835b00da 0x8c4bb42bb911e 0x2601e8008857b 0x265201ec2e11025) (w 0xd5c19142c98046 0x1d1c02783268597 0xd5455d404f8cc2 0xb3637e890b11d6)) (q (w 0x262c138c35704e1 0xb664c48977017a 0x72173c5550021 0x3e00c800f002a) (w 0x236a00ac483071d 0x5a40b1899f1cca 0xb1403e87ce8033 0xbce1ab8b8285e3))) (q (q (w 0xa0c46d816311f1 0x3c0be82f68507 0x18dc120828c85ef 0x8f456443018c76) (w 0x8a4023423d85be 0x9ee13d892a808f 0x81a182c1730201 0xd44f043078512)) (q (w 0xdc60248036869f 0x6c21c0c19307bd 0x11a1c1c857141e 0xc741558117033a) (w 0x283c2bc86750b7a 0x1dc400d40478c12 0x2ee3b880ba8037 0x6762b385570021))))) (q (q (q (q (w 0x106c236842f029d 0x72038c37700e2 0x2da469d8d6f06ee 0x420a7c4eb0e2a) (w 0x16ac22e42ab9466 0x148c55a8010863b 0xe2e007853c870f 0x102a1c7c00f18a9)) (q (w 0x3c4d743b7801e 0xf0e007846a8773 0xefa1e4c00f165d 0x3c1a143bf801e) (w 0xb0e00782c28687 0xb921e9c00f1fa5 0x3c12242e5801e 0xf560078fd0848b))) (q (q (w 0x2c21ebc00f1445 0x3c0cb40b1801e 0x18e0078062832f 0x2bea1efc00f0b0d) (w 0x3c54143e5801e 0x9e6007827887cf 0x7f2125c00f0495 0x3c0ac41fd801e)) (q (w 0x53621a814c801f 0x338a033c16300cd 0x65400d415985c2 0x31406384de8037) (w 0x1cc0e9416385c2 0x39631480e50bc6 0x4dc37486ef1bed 0x4de21a871101d2)))) (q (q (q (w 0x40406e805309e9 0x5cc35a41d38312 0x131421783a887d7 0x344066877e87e7) (w 0xf0e07983c287f7 0x8521ffce6511d5 0x1244ea40098012 0x15e40b48054880f)) (q (w 0x6fe0df88f680ab 0x27a2205c21111ed 0x140a206c983046e 0xdec2fe44158db2) (w 0xa121bdc5c103f2 0xa163b884d7006a 0x1c6c5798a8f0e6d 0x976325825c8833))) (q (q (w 0x82c0ec8c0b07e9 0x3f602980fc83b3 0x6cc35185451e01 0x185c15a84bf103a) (w 0x59c2198f468417 0x27a1fac2c505e2 0xdf40fc832b051e 0x2da407e428f8e26)) (q (w 0xb9207ec0e102e6 0x1fb2172c5691c5e 0x14a087c57d021e 0x64c16e432b81b6) (w 0xbec39082fe85bb 0x1de03b810685ff 0x1da20ec03513b1 0x369448140778326)))))) (q (q (q (q (q (w 0x36606c8100883f 0x27a21bdc71306f5 0x4a447644278d76 0x272c0d789908253) (w 0x1bf405682fc835f 0x18d431c815a815b 0x194c200415b8dfa 0xa9c4c5442986c2)) (q (w 0x10ce2fc899e854f 0x2b61b080f70159 0xd4c37e813b17bd 0xbbc04e831681ef) (w 0x2c5a09dc2e1074e 0x2c141fb836d013a 0x2761ab86fd073e 0x2a120e8c5bd03a1))) (q (q (w 0x335c09f828104fa 0x220c507888f0f82 0x4fe38d86fd0e2e 0x239a13ec56505cd) (w 0x2042140c9e91462 0x221437e82fb0b8e 0x26fa173c88f0f26 0x22f44ec4361835e)) (q (w 0xb446a443a7884e 0x25f221ccb3307ef 0x2782009c9910026 0x2c5c7cc81ad1ef6) (w 0x10fc4e244438dfa 0xff61fe84f8888f 0x882226c02f06c1 0x9040c687670d92)))) (q (q (q (w 0x1d820c6c39f0602 0x77e34081df05ea 0x88613288a30499 0x27fc44787930159) (w 0x110400840ad910a 0x29b4654841502ce 0x194467b42418aba 0x18540514265852a)) (q (w 0x5445cd44418c8e 0x215c5078b7d1352 0x2214441847913fe 0x19d430786af0e2e) (w 0x54638d86fd0d26 0xe0a0bcc1790481 0x151c2a588830732 0x1e2c38b8c4b03a2))) (q (q (w 0x1c6c1ab86fd0c16 0x186414b899683a3 0x2e2c4c042418c26 0xa5e30c893d1206) (w 0x4fc19682ef0071 0x2dec472856f036a 0x223c3c980f5029e 0x1c5414b8883141e)) (q (w 0x322c05587d08707 0xbbc01c87cb0ca2 0xe60da813f01f6 0x221438d83831206) (w 0x220c507888f0f26 0xe44c040ab852e 0x1e4c442871b0156 0xa5c4418a0f111e))))) (q (q (q (q (w 0x1bf405680908073 0x2464478793110a 0x2ae481817911c9 0x72056c3fb0f8d) (w 0xf242ca80f306e6 0x13fc2aa827d0836 0x3ce38384eb0b5e 0x3b608980ed02a9)) (q (w 0x76c65387e51635 0xebc3ed8a450ce6 0x30c420d801c8227 0x14e16280531c7a) (w 0x17da09fca290509 0x55630889ad1a52 0x27241248d5b01d5 0x1c4c03e8087013e))) (q (q (w 0xa1630380eb83f2 0xa5e4e780491385 0x21c4e04285850a 0xbbe30a86931e56) (w 0x12b403e8e150105 0x5260fc837b0292 0x2ad41c382d11071 0x270c074871500fa)) (q (w 0x1a4c1778149139e 0x3220a4c607050a 0x32c50b879d14ce 0xbf407f882f0376) (w 0x10140ae852705f6 0x2d41ab839f0a6a 0x14c17089910836 0x27044be81c31c7a)))) (q (q (q (w 0x52430386fd006e 0x208c6f440c980fa 0x69c1f9805b0462 0x6ee03e84671a8e) (w 0xdc01280c91395 0x52430382f10376 0x272c02c83608193 0x101c4e44059806e)) (q (w 0xb5469740c98192 0xd406482968293 0x46613981188193 0x10e200dc01b132d) (w 0x181c50189c100fa 0x2c120ddc6150d26 0xd40dd42319afe 0x185420e41bb8192))) (q (q (w 0x1c5a064c1bb0192 0x23fa0ddc97d04d6 0xa3c070814b0746 0x27244e189c50212) (w 0x42437e81bb06ae 0x85c0f5822e8377 0x7ae1698771076a 0x272402c81bb1322)) (q (w 0x6ee06480371386 0x69e1be807d034d 0x42419f8163019d 0xe7c0d182e10f26) (w 0x1bf438b888f0fd6 0x262c3598976819f 0xe8c5f4890a842f 0x23aa117c1090c56))))))) (q (q (q (q (q (q (w 0x7fc00881f3010a 0x55c55a890b072a 0x3a45f48ac7064a 0x216388849b03f2) (w 0x55e03e837f07ed 0x2144c480cf07fd 0x223c3ff822f13e6 0x2f0a042c6fd0e2e)) (q (w 0x366a060c3210182 0x242c0608989075e 0x2144ce819517d2 0x6ec06486fd034e) (w 0xca45278904810b 0x1c5407483950746 0xa041aa829e8183 0xe0446380c10c56))) (q (q (w 0x1bf438b810901d2 0x27406782808183 0x1e4c4ff80c11306 0x1c5c44788850fd6) (w 0x3064f180c90dfa 0x6ec04289e70036 0x70c4c8401b806e 0x21638d86471b12)) (q (w 0x69e19f8da511fd 0x62c08080410491 0x2141b081a711c2 0x1bf438b888513fe) (w 0x8c20d3c0371382 0x25f406788e10316 0x27fc0428361034e 0x1c5c44788850fd6)))) (q (q (q (w 0x3244e080370dfa 0x2ccc0ab401b8036 0x30600d80c1010b 0x72042c0850035) (w 0x40406e80e7076a 0x3040428997032a 0x6e01a80370036 0x452042c3b9051d)) (q (w 0x23dc05480a10292 0x1b6c0fa80850e86 0x442a784fd0dae 0x38f4218800d09de) (w 0x135c60e82f100a6 0xd5c1be807d129a 0x14a006c01b006e 0x262c042c28f01b6))) (q (q (w 0x6c0178037001a 0x242c0b280a0801b 0x1dc6d283571196 0xbc006898913e6) (w 0xda006c01b006e 0x7ac4bb4085810a 0x2672042c037010a 0xdc04289890466)) (q (w 0x41406a400d801a 0x241c2e48d89113e 0xd5c08486fd1206 0x5fc68c8052810b) (w 0x1c5c58b808500a7 0x9ac1ab8a91080a 0xdc08486fd0e36 0x1b2a054c39f0036))))) (q (q (q (q (w 0x1e3428887eb1156 0x14c61b810b160a 0x141403e8c1d084a 0x2a41cf802f0622) (w 0x23e2054c01b006e 0x2932029c1c300a6 0x6543b8890f049a 0x267c54880528183)) (q (w 0x3401b80a903d6 0x882029c01b005e 0x5fc1e680a98eea 0x2a44485853f0193) (w 0xdc017805313e6 0x1bda006c00d0036 0x36944628903056e 0x1a4c62e861500ee))) (q (q (w 0x2cc41d1841e80a7 0x1c5c19d862b0c8e 0x42437e835700a6 0x14e349801b006e) (w 0x369446688071219 0x14c62f898b00ee 0xdc01786930dfa 0x21458b40538036)) (q (w 0xd5c06484050e2e 0x1bf438d8a9104d6 0x6c01780370212 0x15bc04d4085873e) (w 0x8a4078890d0972 0x283c2868385164e 0x220c44587eb01aa 0x278421f8717111e)))) (q (q (q (w 0x14c1cf808518be 0x42437e83cd0eea 0x6c01b802f0d26 0x8cc6d288f880a7) (w 0x26e6848100810b 0xa2c20d86311f4d 0x27c041825f1132 0x7e41198077034a)) (q (w 0x3261bf807d0e26 0x1f40648cc112ed 0x2a2064c693006e 0x1022054c17f0d26) (w 0x5fc05483b50776 0x6c01b802f0d26 0x70c47c40a980a6 0x2a602980370152))) (q (q (w 0x2a446228c5f1d81 0xbc02980c90152 0x34349801b0dfa 0x37a420d831c801b) (w 0x31741388e0e80a7 0x141437e82a71302 0xd400640a98d26 0x241406188e6801b)) (q (w 0xd5c01b8da50542 0x6c282800d084e 0x35606f81008193 0x2a44482810582fe) (w 0x2c4c18505084e 0xdc282800d058a 0xfe2085c07d0036 0x32408589e71e56)))))) (q (q (q (q (q (w 0x6c282842706ae 0x32601a800d13b2 0x260c06f8a911209 0x6541da82330202) (w 0x3421380c9132e 0x3600d8505006e 0xa6c070892511fd 0x20c04f861502ba)) (q (w 0x1c4c0fc80eb020e 0x1f437e897d1382 0x106c02d409f86fe 0x1f421a846704d2) (w 0xd404f80c986fe 0x26e0b9809a813f 0x17ac0068525013d 0x3ae13a800c813f))) (q (q (w 0x1bf417d802905f9 0x17242d084168053 0x27ec0b1410b8a6a 0x2b943ec87f50086) (w 0xd544328aeb0922 0xb8408486fd02de 0x7041a04043873e 0x1b943778167076e)) (q (w 0x2bbc54d8f791c5e 0x1c5a08ac9cb0252 0x18ac20282fb0216 0x2704021811506ae) (w 0x17ac00681090dfa 0xdfc064803505c2 0x34292809f073e 0x1494006409f8bd6)))) (q (q (q (w 0x3244c8410b8bd6 0x8208ac10b013e 0x2b9c22081ad045a 0xdfc4e084f511c2) (w 0x45401a80c900fa 0x42c2f5800d0e36 0x7640b6414985c2 0x55e169876d05ee)) (q (w 0x68c72f867d1d85 0xebc65381170166 0x283c24988ff0aea 0x221444187eb109e) (w 0x8430a8717111e 0x27044e289cb02ae 0xd4064807d06fe 0x1bf41888149022a))) (q (q (w 0x42c2f5800d0212 0x26440438976822b 0x1f4007897c810f 0x45404380350192) (w 0xaaa007c09f0216 0x402043c0e304c2 0x20da04fc1070656 0x12042c0857b0266)) (q (w 0x1e2c72a8c4b0c6a 0xd5c08486fd0676 0xb1402940c9873e 0x40411080df0eea) (w 0xbc06488f902fe 0x14e548852500fa 0x181c4ee800b0209 0xdc03e8a9100a6))))) (q (q (q (q (w 0x14e00780350a4a 0x23dc0bf87430111 0x220c2a08a0f1866 0x1c5c3c582f109ae) (w 0x2a466d83571312 0x149401b805312ee 0x14e01a800f0dfa 0x14c29281c3006d)) (q (w 0x32c5e0803680a7 0x24344cf8b050a4a 0x1c5c44787eb188a 0x124c01782a70dfa) (w 0x223c3f58c45121a 0x14c10482a70e2e 0xbc00786fd00fa 0x2c1c7810280a7))) (q (q (w 0x11a44ce800b858a 0x1f404283a10b06 0xdc15082f3001a 0x216029800f0a4a) (w 0x151c5da8a0f1e65 0xab41cc88830ca2 0x1c5c19d878b0546 0x42437e88bf1896)) (q (w 0x22bc48189dd0e36 0x2140508907119e 0xa8403b8da505e6 0x574292800d006e) (w 0x14c0078035013e 0x1de2928036801b 0x14c00680858466 0x23b419f890c801b)))) (q (q (q (w 0x149401b82a11b4a 0x341048053133e 0x14c042802f001e 0xb9c2508056801b) (w 0x205c72a8a850ca2 0x270430587170676 0x1bf4170839f006a 0x14e1ab871b138a)) (q (w 0x313c47f80fd11c1 0x27040ae860b03a2 0x14c4be8035013e 0x271408486fd06ae) (w 0x14e007800d1386 0x205c328805705cd 0x28c38b8ad30b0a 0x238430588ff06c6))) (q (q (w 0x1f427a89c10926 0x271437e82e1006a 0x264438d800f1386 0x272202bc00d00a6) (w 0x23842ba83c50016 0xeac03e84f510f2 0x14c4c8805712fa 0x2e007800d1386)) (q (w 0x7469c84c507e9 0x3de454d83371392 0x4a433a8e2f15de 0x1c1c06780f7031a) (w 0x215c3c987ff0c16 0x283c44787eb03ce 0x222c4e182e11106 0x272c01a89c104de)))))))) (q (q (q (q (q (q (q (w 0x14e007800d0016 0x45c26881b90159 0x23fc2ba8b4709ce 0xd8427a849311c2) (w 0x79c53580531322 0x1fac3c98857141e 0x9bc44788831116 0x1f44e0860b0b7a)) (q (w 0x271408482e1006a 0x2c4e5800f1386 0x245c47f4053801a 0x272c17288e1067e) (w 0x2c02982a700fa 0x270c01a89c10c16 0x11a02bc00f001a 0x2114423884f070a))) (q (q (w 0x15042d28841107e 0x12fc08182491bd2 0x64447f85751182 0x26441b0801310f2) (w 0x27c4e0815d00ae 0x14c153803500fa 0x27144e1800b1396 0x2e00786fd001a)) (q (w 0x4244c1826b132d 0x3574125851c801b 0x243418288ec808f 0x2c140658505019e) (w 0x1bf438b888f0fd6 0x299435a40538016 0x20044fe88db11f2 0x220c507888513fe)))) (q (q (q (w 0x2b7c023405792ee 0x1c1c50c8cad11f2 0x2b4268404789d6 0x6e40238579022e) (w 0x399446d84e7168e 0x16f45358057133e 0x25dc1d082e103ce 0x222c08489971332)) (q (w 0x215c44787930fd6 0x1bf438b8883141e 0x26a042c00f0016 0xb6446c88f700e2) (w 0x1cac04e88010422 0x27fc44787930fd6 0x283c0428301110a 0x141437e87171106))) (q (q (w 0x3cc46740718016 0x13ac0298e65195a 0x21428280cf00e2 0x196c47240538016) (w 0x1c1c7328757059a 0x15042408913069e 0x1f5415c84bd0b4a 0x4445dd87c30056)) (q (w 0x15e465380cd03ce 0x6407583d91c92 0xd141a380530286 0x322c0658029102a) (w 0x33c07b8b050346 0x222c08482e1073e 0x1e4c3d587eb0ffe 0xc044468847111e))))) (q (q (q (q (w 0x1c5c4418a0f010a 0x1c400585050dfa 0x219407988f68033 0x262c7328cad11b2) (w 0x13ac04280710032 0x6600583710016 0x82401a8a9b11c9 0x182c005800f09d6)) (q (w 0x14e63d89e88057 0x2c28280430055 0x1414007804300a6 0x1ea029c0190016) (w 0x14c038c00b0092 0x1ee01a8cda80a7 0x14e029800f0032 0x2164cb860b0741))) (q (q (w 0x14e00c8053001e 0x111452988a10051 0xb841ab81e90bda 0xfac4734029873e) (w 0x8440218029120a 0x3c0058505025a 0x1ec03880530032 0x3c0428019001e)) (q (w 0x76c0e640198032 0xebc1ec8b1b0a7e 0x1c5c44787eb079a 0xa603e800b0dfa) (w 0x14e0058707039d 0x1f41de8029121a 0x14c4f440718016 0x64007807100a7)))) (q (q (q (w 0x514095802a80e3 0x40c58b815d0196 0x28ec3f18aa3020e 0x5b40ed81ad1636) (w 0x183c29f82d30106 0x181c17083cd0dfa 0xae2bc83af00fa 0x14a03dc1d30015)) (q (w 0x20a015c00f0056 0xb4c3b68e191e5e 0x24344ee8a2f0cb6 0x3c03e83bd0056) (w 0x6403886070016 0x14bc03d88ce8057 0x27fc507880113fa 0x14e00588851106))) (q (q (w 0x1f8404182d30d9d 0xebc595857903b6 0x1bf438b860705c2 0x1c6007805300f6) (w 0xef4038803513b9 0x14c37e871700fa 0x64015800f0016 0xef402489008057)) (q (w 0x141400d807d0052 0x70c0eb401b8016 0x64015801b001e 0x1c1c50c811a8037) (w 0x2c00d807d09d6 0xb14668811a8053 0x12e41e2898909d6 0x236447b80670af2)))))) (q (q (q (q (q (w 0x6403e807b077a 0x262c00789830016 0x612007c01b0052 0xf741da810101ba) (w 0x3c4bf8019032a 0x2c1b2800b0036 0x236c31e88e68017 0x25da007c00b11b2)) (q (w 0x660058997135a 0x84446c8e2f002d 0x1fac58288f7067e 0x2c37e8717111e) (w 0x39c00e80e30196 0x223c3f5801901ba 0x6606586fd0e2e 0x37a422a84a51045))) (q (q (w 0x6e21a8d470836 0x39c071801d0032 0x102a00cc10301ba 0x5c00680570446) (w 0x1fac00581731ef2 0x3740808c19111e 0xd540b888b8801b 0x267a014c00b15d6)) (q (w 0x20040a18029008e 0x404006800f0332 0x27fc44787eb0ffe 0x1c5c06e8c19110a) (w 0x1a400e80790dfa 0x3601b801900e6 0x14e46f4882707cd 0x3e71185971046)))) (q (q (q (w 0x5c446283e31199 0x65c0a78869131e 0x37440058035001e 0x1c5407484eb1c66) (w 0x1bf438b888f0ffe 0xbfc46d4019801a 0x76c0f2814f047a 0x6d400381df001e)) (q (w 0x42468d83a1132e 0x1e4c2828311051a 0x220c5078857111e 0x38cc00586fd0e2e) (w 0x1094711856f09d6 0x3407487151ba2 0x1e02480370032 0x432006c2d70015))) (q (q (w 0x3342f48723069a 0xebc18c83170352 0x1fac442810905c2 0x2c37e8717111e) (w 0x7460c81c4801f 0x6638a800b00e6 0x129437487110839 0x181c21b851d08b6)) (q (w 0x39c00586130c32 0x2e420e402980d2 0x2c309861909d6 0x186c206402b81ce) (w 0x1c00d800b0c26 0x11c38384f6808f 0x24f410789e6808f 0x184c30d8607029a))))) (q (q (q (q (w 0x37400e80470016 0x11e003802b0206 0x1cc00e8c190839 0x14e00586130c32) (w 0x11e003802b008e 0x273c4c1804311cd 0x306400e40438a0a 0x5cc021805780e6)) (q (w 0x38c081810102fe 0x2c0158613008e 0x53402d402b800e 0x186420e404380ae) (w 0x16e00580478c26 0x35b422d84a50dd1 0xa4029805b086a 0x1a473340298c0e))) (q (q (w 0x3944f340538c0e 0x14c021805b927a 0x184c30d8607070e 0x19e07487150016) (w 0x2c309861b00b5 0x15c21a8a9e80b7 0xa4043805300b6 0x3a438a860700ce)) (q (w 0x25da014c02b000e 0x265447c81370226 0x264c30989970c32 0x1c30d899d0482) (w 0x1082015c0290016 0x38c0438a490dba 0x265c2e087110056 0x184c014899d132a)))) (q (q (q (w 0x2c003861b0c32 0x25fc3968900800f 0x2602014c00b139e 0xae00589410c22) (w 0x36dc1b483af1205 0x213c44787eb0016 0x14e4418857110a 0x38cc22a80730355)) (q (w 0x1b5c72a842f098a 0x13ec5c68017033a 0x223c3f584eb1536 0x15e400586fd0e2e) (w 0x1c1c5c6405b91ee 0x16c46c8801002e 0x14c4c08941081e 0x213c44787eb006a))) (q (q (w 0x1bf438b888513fe 0x1fac0aa40538016 0x1c5c4418857111e 0x16e33a800b0dfa) (w 0xd4383811f0055 0x23dc2bc8151002e 0x14c010805b130a 0x213c44787eb000e)) (q (w 0x1bf438b8883110a 0x17c715402b8016 0x2c5c11c80ff04a6 0x32c06681890bd2) (w 0x1e6c26888e70346 0x45c4fe800f075e 0x24144c189e30af2 0xf3408480290056))))))) (q (q (q (q (q (q (w 0x223c3c987eb000e 0x1bf438b8883141e 0x6c00e40298016 0x6e23380571832) (w 0x93c11a40298052 0x298c3b8856f14e6 0x1c5c44289ff0176 0x1c01481950dfa)) (q (w 0xf9c37081188057 0x3d04291838708fe 0x15bc065838d0a3a 0xebc4fc88e71416) (w 0x16c48289e3001e 0x840ca8883141e 0x1fac00b871b0056 0x2c37e8717111e))) (q (q (w 0x14e00380290d66 0x261447b81511305 0x1c6c015802100a6 0x1c5c44787eb002e) (w 0xa4359800b0dfa 0x12a41214017800e 0x30640038a63129a 0x30aa029cb3305a2)) (q (w 0x35b4524856f0dde 0x2c6c50581db0196 0x243202bc4350e22 0x15c1d7890306ce) (w 0x840fb849d081e 0x213c44787eb00a6 0x1c5c4418a0f110a 0x1c359800b0dfa)))) (q (q (q (w 0xa400b8b3305a2 0x26045988fb080a7 0x1c6c01581f7093a 0x1c1e68053042e) (w 0x1bf438b8885109e 0x5c59982d10016 0x6408d40178052 0xc44275822b1c1a)) (q (w 0x11c00bc01701d2 0x10a00cc01b0016 0x163413b827f129a 0x654531877109ae) (w 0x181c30d80210032 0x5e003800b002e 0xddc0088e370115 0xda44f0401995de))) (q (q (w 0x213c447800b13d2 0x6e4418857110a 0x6c014ce6301e5 0x2392015c035002e) (w 0xac40088e706d2 0x1c00580350032 0x223c00b826101c6 0x215c44289ff109e)) (q (w 0x11241de40199106 0x164c7a0851d041a 0x21c00886d70dc6 0x38c00580e50c52) (w 0x5c130800702fa 0x1bf400c87168057 0x3e8473180108087 0xe2023c01704c2))))) (q (q (q (q (w 0x11c4c588010852 0x26044c18941081e 0x1c1e681090086 0x56c4ff80170286) (w 0x1c5c442884f0056 0x273201cc00b0dfa 0xe44bf89cf06d2 0x2214427888f0056)) (q (w 0x1bf438b888310ae 0x644e740398016 0x8437e871700b6 0x1c1c1fe4019800e) (w 0x2c27580bd0856 0x213c4c5801704c2 0x10e37e8717110a 0x32fc16780ed0039))) (q (q (w 0x3ae446c856f1e82 0x260c4bf80431002 0x38c01c80210032 0x27fc003801702fa) (w 0x1c5c4418a0f110a 0x5c0718d1b0dfa 0xac49e40198092 0x1c005861b0042)) (q (w 0x21c1eb8a9e8057 0x1c4460c84351492 0x5c07186070056 0xac61780188057) (w 0x1e003801702fa 0x243200bc061119d 0x6600388ff005e 0x6c2138369028d)))) (q (q (q (w 0x213c44780070016 0x6e4418857110a 0xf52015c0070865 0x4a40658707030e) (w 0x282c460836f1396 0x1b1c19189b303e6 0x223c3f587ff073a 0x1c00586fd0e2e)) (q (w 0xe947cc403985c2 0x2c4e589c10586 0x3032021c035000e 0x110c4c7817317ae) (w 0xd400d8043005e 0x6444787930016 0x1c5c153802b0072 0x91200dc6fd000e))) (q (q (w 0x4a438385690196 0xebc00789cb1416 0x1c5c44787eb188a 0x3e00384470dfa) (w 0x68c0f0800916b5 0x139c17f835f018a 0x23840da8f9902b2 0x1bf401a82c3028e)) (q (w 0x1fac003800b0212 0x272c17087930f82 0x223c3f5879b0a4a 0x111c00586fd0e2e) (w 0xa9c0078019000e 0x4a2004c01b000e 0xd3a007c00702f2 0x311400c800f00d6)))))) (q (q (q (q (q (w 0xd842268037088e 0x223c3f58007079a 0x2400586fd0e2e 0x2600382a70036) (w 0x1fac003809d1321 0x27fc123888f0f26 0x1c5c292800f910a 0x166c4fb80090dfa)) (q (w 0x3c38b401b800e 0x22cc472400f8dfa 0x41c00e80330aee 0x2d4062869f1b8a) (w 0xe5c58b81ad0006 0xd5c1b683e30736 0x1e4c3f582cb1366 0x1c5c44289ff111e))) (q (q (w 0xb8401b800b0dfa 0x41c0398f108007 0x311447c817f0202 0x223c3f5800f0006) (w 0x1c5c44289ff048e 0x6c01b80090dfa 0x3416e88b88007 0x260438583e511b2)) (q (w 0xdc001897707c6 0xe004800b0036 0x3e37e813b0059 0x356469c8495043d) (w 0x3ec1a2865106a2 0x27041b48f9907da 0x213c084803515de 0x1c6c4418a0f10ae)))) (q (q (q (w 0x1f0c43387cb11c2 0x22144ff8801001e 0x1c4e287eb0f36 0x1c5c4478793007a) (w 0x5dc47f800b0dfa 0xf2c4e0400f800e 0x6e003800b006a 0x5dc47f817d001d)) (q (w 0xd4481400f800e 0x3e292800e8057 0x27240308a7111c1 0x42401a801b1382) (w 0x1bf438b8885111e 0x3c01b83cd0016 0x5a00dc007138a 0x84060802b14e2))) (q (q (w 0x1bf438b888f0212 0x3c01b83cd0016 0x1c5c44787eb188a 0x27aa00bc01b0dfa) (w 0xdc00b89070182 0x223c3f58c45001e 0x5e00d86fd0e2e 0x12010c0350155)) (q (w 0x72c0d480c5018e 0x1e4c44181090dfa 0x1fac00582e1054a 0x1fac6228021111e) (w 0x2c44283cb111e 0x15bc48f4005806e 0x1fbc67f8cb90a82 0x22144ff8017000a))))) (q (q (q (q (w 0x222c1c28883141e 0xdc0ca86fd0e2e 0xc004801b001e 0x3e00389f7000b) (w 0x2f4538819b012d 0x1bf438b8885001e 0xc004872b0016 0x2f2001c0051312)) (q (w 0x2400280030796 0x2c37e8717110a 0x1c02c89c88007 0x12544a0827a800b) (w 0x2b345868353081e 0x3e4c27d8167022e 0x15a454d8aef0032 0x213c44787ff0586))) (q (q (w 0x1c5c4418a0f110a 0x62004c00b0dfa 0x3419f88c11e72 0xc44009800911c2) (w 0x51c00389cb0006 0x1c01b89cb006a 0x2e5412287788013 0x38bc57784150492)) (q (w 0x3e01a87070ad2 0x1d843da8697025d 0x224c36687c71736 0xc1888ce3138e) (w 0x213c44787930f82 0x1c5c4418a0f110a 0x4e00581b50dfa 0xad403f813504b9)))) (q (q (q (w 0x34c460881d0416 0x15e405983b10026 0x27140018109022e 0x283c442884f111e) (w 0xe1444688471106 0x6d437e87171116 0x1c00583911322 0x640708df48027)) (q (w 0x23841c889910026 0x2c01a8147001e 0x1c01b89cb0006 0xd40a3400f8d26) (w 0x2600780088027 0x6d41e08343028d 0x1bf422f8e2b0032 0xcbc00180070016))) (q (q (w 0x2b04460805f009a 0x1bcc124801d00c6 0xcdc20a81270dca 0x62c2bb847d1536) (w 0x272c2ad87070006 0x2c00381af0566 0x16004859b000a 0x51c6cc8f891c59)) (q (w 0x221446081831f26 0xcfc38b800d0032 0x272c2ad800b0dfa 0x6bc00288e106aa) (w 0x190a002c0070012 0xd5c00586fd0562 0x2e041bb4009800a 0x3fc124800f8836))))))))) (q (q (q (q (q (q (q (q (w 0x24460818700f2 0x2600388e10006 0xc0c4844b0201 0x1c00488e11322) (w 0x16441e34009806e 0x16cc11d823f065e 0x2b04264848d009a 0x1bcc0b3883d00c6)) (q (w 0x13f423e82490dca 0x62c3858b370846 0x15dc003859b0756 0xf8c00540178aba) (w 0x59c3ba821c8037 0x1c2c59b801709fa 0x1cac2ae801b1382 0x2644470818b000a))) (q (q (w 0xc004859b0756 0xf8c4e04009800e 0x14003800b006a 0x1bf40f68800802f) (w 0x26441d58009000a 0x1600b80070006 0x3fc06d800f0eb5 0x260c3831100f2)) (q (w 0x62007c0770009 0xac437e817908be 0x1401788cd0016 0xbc001800f0012) (w 0x260038129000a 0x231400bc9310041 0x1bf438b888f0ffe 0x2c1f1803506ae)))) (q (q (q (w 0x29200dc00f0012 0x240c24082f90102 0x2e443c583791a0a 0x16cc2b7871b0802) (w 0x62c2ae801b09ba 0x1ffc01a88e513be 0x283c44289ff111e 0xbc37e87171106)) (q (w 0x3c1f18357079a 0x6e004800b000a 0x1b9437984971581 0x11f427e8279003a) (w 0x15742bb870b0846 0xf8c1ab80168043 0x1bf438b888f0ffe 0x5e007800b0012))) (q (q (w 0x216c03c82791581 0x8400b88c5005b 0xe5400783e30006 0x223c3ff801b12f6) (w 0x2c00486fd0e2e 0x5c01a819e802f 0x2c1e680090036 0x16b4039801c8013)) (q (w 0x36cc00bcdcb020e 0x260018009001e 0x3fc070833f0031 0x34466819300f2) (w 0x24002802f133e 0x36007800300ea 0x4c40f78d0f05f1 0x1e2c1bc854b0122))))) (q (q (q (q (w 0x283c44787ff0146 0x2c37e87171106 0x25c03a83a106c6 0x240068363001e) (w 0x2c37e8717110a 0x31460d400d8006 0x24840d98e2b007e 0xd54159887505b6)) (q (w 0x213c44787930f82 0x1c5c4458385110a 0x6600581b50dfa 0x267c00bc195002d) (w 0xbc001834f0032 0x340078009000a 0x12641cc83b2800b 0x424051878b06f2))) (q (q (w 0x25ec1b18883141e 0x1bf438b888f0ffe 0x14006800b0566 0x5c1d0400d8012) (w 0x141b18097001a 0x1bf438b88850006 0xe00780090016 0xc30c80070025)) (q (w 0xd44e040058016 0x2c0018619000e 0xe82006c5250013 0x2fd411b8a91027e) (w 0x184c30d8607006a 0xc30c8005069e 0x3401b80090016 0xb44724007800e)))) (q (q (q (w 0xac5b180c3118a 0xd5c01a893d00ba 0x1c05e80750742 0xd3c004800d006e) (w 0xc30c861b000a 0x15bc05340038016 0xac2bc8b0e800b 0x78c3628425066a)) (q (w 0x9f405e83a7073e 0x1e00180b70cc2 0xdac21d87d70039 0x3a40c040098e22) (w 0xc1c48e288017 0x15ac3798298801b 0x32007c0030712 0xa62006c569082a))) (q (q (w 0x284c10982df035a 0xd2c13d892b03ba 0x27fc0a58203068a 0x89c3ff87eb0f82) (w 0x1c5c31b888f110a 0x1c6c18880bf150a 0x4e00186f9073e 0x43a00bc0030045)) (q (w 0x272200cc4e30a8e 0x96452e401b8092 0x8638d8fcd1a1e 0x1cea015c54b1649) (w 0x1cac15e8263186a 0x1c54005402d8006 0x167c628400b8006 0xe61a2873a8067)))))) (q (q (q (q (q (w 0x67201ec5790e49 0x13ac13185710786 0x1574131403f8006 0x1472a40438006) (w 0x161cf86130e2e 0x10b406b87a5101d 0x19fc2f782e919e2 0x4746758a130636)) (q (w 0x215c44787eb03c6 0xc52023c883073e 0x13636682f50eba 0x8e00180231321) (w 0xa2455e85a70d7d 0x10c477082050522 0x14e34284c9129a 0xc2202bc0030615))) (q (q (w 0xc0de405b8006 0x17e001848280bb 0xdd2030c00305d5 0xc13140638006) (w 0x1ae00184ba80cf 0x144a038c00309d1 0xc28c40738006 0x1ee001838a80ef)) (q (w 0x17d203fc0030bc1 0xc30240818006 0x21600186548107 0x198a044c0030cc1) (w 0xc360408b8006 0x25e001825a8123 0x1b0a04dc0030249 0xc37a409d8006)))) (q (q (q (w 0x28e0018550813f 0x57a052c003016d 0xc38640a78006 0x2ae00183268153) (w 0xb8a056c00305d9 0xc0ba40b38006 0x2de0018600816b 0xf7a05cc0030e11)) (q (w 0xc0e440bb8006 0x30600181c6817b 0x7f2036c00300d9 0xc18140c58006) (w 0x1960018064818f 0x3e2064c0030525 0xc20140cd8006 0x34e0018298819f))) (q (q (w 0xb2206bc00307dd 0xc15e40db8006 0x3a600182a881cb 0x52027c003009d) (w 0x2cf462040038006 0x3565eb80d4802b 0x2a141a5835b04ad 0x12a075c14b1caa)) (q (w 0x283c3b2831b1a52 0x223c3f581e3009a 0x1aba025c88310ae 0x244c4e0404d873e) (w 0x1ac420783411386 0x1bbc27586450d5a 0x3427d80b50dca 0x15a4045800f1536))))) (q (q (q (q (w 0x8ec04c400d806a 0x28dc0cc8207060e 0x2ca007c52d00d2 0x48c11f833d03aa) (w 0x1a601a80890102 0x39c21e84b3001d 0x2142628069003a 0x2242aa827d0006)) (q (w 0x2241f9827c801f 0x15e4387400f801e 0x1bfc00240698746 0x1a401a890311ee) (w 0xebc025850e800b 0x265407288f9057e 0x9b2002c005006a 0x27644c189050c32))) (q (q (w 0x41a002c035000a 0xfcc0ce404b8272 0x218418740698112 0x17c01e808507ce) (w 0x1bec721408b8e36 0x22c48188f7119e 0x20401a80890a82 0xa0c696853b0a62)) (q (w 0x22e04484eb00be 0x2405580a70095 0x674034800506d6 0x2182025c08909d6) (w 0x27fc067808507ce 0x20437d89fd114a 0x14c44ca80e511f2 0x12c696808b0a76)))) (q (q (q (w 0x13ac02f80a50e36 0x662025c0350112 0x41c25286bd0162 0x29c10080630e9a) (w 0x1a1421d804f0156 0x3c388836b0012 0x2240258a9b04fa 0x29e404e400989d6)) (q (w 0x313c32280a5068a 0x279c63089131caa 0x15e420784d51a36 0x1bec1cf807102d2) (w 0x26244ce87791216 0xd402f800913be 0x3e6fb80108013 0x270c19b8091017a))) (q (q (w 0x182c470834505e2 0x3954468803d0c32 0x270437d805f0e36 0x2ea01ec03502d2) (w 0x150c770801f04fa 0x1f1c4e183fb0c46 0x76c0f184db16a2 0x220c1ac8349053a)) (q (w 0x313c4928b0f1182 0xe7c30c86c70a1e 0x27144e086fb02d2 0x27c689401f806a) (w 0xd140b682c700a2 0x290c16a84db015e 0x32c6058199011e 0xbc40818107019a))))))) (q (q (q (q (q (q (w 0x4a400f807d058a 0x5a401e80a5001a 0x272447f8575073e 0x2fc004897d1322) (w 0xfc4734009806e 0x38c27580851492 0x21c3738082801b 0xd402f800301c6)) (q (w 0x117420d80de8007 0x1e431184db1c6e 0x1ffc4e181a11182 0x1864287888f008e) (w 0x30420d803a803f 0x5cc0bd80df011a 0xbc406a8103019a 0x7c01dc07d058a))) (q (q (w 0xc4be89c91382 0x264200fc0350286 0xdc004801f0006 0x3bc3fe8cba8013) (w 0x21469d801d09fa 0x7e275805f0e2a 0x28cc0cb814f1a59 0x13ac02f80f50e2a)) (q (w 0x30402b401f803e 0x2c004403d80be 0xee01d88fe807f 0x1c4c4e1860b189e) (w 0x1b406b82490146 0x270437d805f1392 0x11e01a80c7068a 0xac40708b751181)))) (q (q (q (w 0x313c45f803111fe 0xd14023861903aa 0x18405480c700e6 0x270437d805f00da) (w 0x1ec04e4031806a 0x3241df832503e2 0xfc018404780c2 0x2c4c840318012)) (q (w 0x72004c0090062 0xc607380dd010a 0x24201fc00307e2 0x12e0808e330272) (w 0x1fc00e81390081 0x67402580e701ba 0x1c404484eb00be 0xa0c492403f807e))) (q (q (w 0x12dc37d8e65120a 0x186c0028007014a 0x1ff46b640058566 0x1e04484eb0e22) (w 0x1c00281bf1305 0x16004803f0566 0x1c6c468804d0019 0xe7c01480a518ce)) (q (w 0xb40524007806a 0x13ac00383eb0052 0x1c0188004800f 0x16004803f0c36) (w 0x3c415780d11d95 0x134408b8dbd161e 0xe7c2bc8055161a 0x283c44787eb0ffe))))) (q (q (q (q (w 0x352003c50f1106 0x271400388ff02f6 0x223c3ff8f0b1182 0xe7c4e086150a1e) (w 0x24002897d006a 0x1a545a44005806e 0x329c1d787650b4a 0x265447c82830af2)) (q (w 0x2947328003006a 0x213c1868a0f108e 0x26544428883111a 0x1c420780890a82) (w 0x264c4bb850f006a 0x265437d86930f3e 0x240028991006a 0x11a002c01f0007))) (q (q (w 0x35c05288ff0492 0xd146478cc918ee 0x223c3ff806d018e 0x1854287888513fe) (w 0x2644003c0351382 0xe0048003000a 0x1604f80650039 0xe29280170005)) (q (w 0x1840fc80771ce9 0x3a004c8d911ce 0x13ec37784ed0826 0xbc052400d80ce) (w 0xd40a389e0801f 0xe0018036803b 0xd44e0801f8092 0xa4282801c8053)))) (q (q (q (w 0xc60bf80d8803b 0x23941ae80c31206 0xc06d805f07ca 0x184c4584037806a) (w 0x3b845368010807f 0xc05c801503b6 0xf4c0298854802b 0x2e402f862314da)) (q (w 0x54481803502fe 0xc441cf803f13b2 0xdc06d86f913be 0xd400e80290006) (w 0x36940508902802b 0x2604030806d061e 0x36c02f801d002a 0x5601a80290006))) (q (q (w 0x272200ec0490049 0x7600e8025816e 0xa630586fb04c9 0x15fc09e81210831) (w 0x3954001859b04a2 0x22144ff8a850c6e 0x17c1f2403f8e2e 0x11e02488e08083)) (q (w 0x18d42c2880b0a4d 0x289469f854b0a8e 0x11c1ae8161112e 0xe7c37d81090b36) (w 0x11e00180410e36 0x6c00180490075 0xc4400e80a5008e 0x11200dc003002a)))))) (q (q (q (q (q (w 0xc4c0148a13007e 0x128431b810903c6 0x1fac1cf8e55150a 0x27fc037884f111e) (w 0x1bec30c8717110a 0x34a01dc0150e36 0x84c50981ad05be 0x3ac1e8834503ba)) (q (w 0x1bc01d80210296 0x1fac3e089ff141e 0x221444186370ffe 0x186438b8a85111e) (w 0x74052871b0036 0x4240018311073e 0x16200dc0150df6 0x166c05280250092))) (q (q (w 0x25f4275802c803b 0xf412480828043 0x17c001831f00c2 0x25c0104025806a) (w 0xc3c39d402192fa 0x18640108061018a 0x17c00d801d004a 0x8a00dc0150006)) (q (w 0x4200dc01b003e 0x104001401d8862 0x5740b587b28043 0x233c486835d1896) (w 0x220c1cf850d005e 0x6c00a86fb0e2e 0x23dc61982a68047 0xe405240258a0a)))) (q (q (q (w 0x9401780c5018e 0x1c5c4418a0f0046 0x8e00d80150df6 0x8600180210062) (w 0x35c06788990159 0x23e45e280e500c2 0x17e405280310e36 0xb62828003002e)) (q (w 0x220c4ff8a0f0042 0x5437d8717110a 0x29b400e40218036 0x277400ec4d70752) (w 0x239a01cc0350172 0x30c3728541001a 0xb7c18780cf169a 0x22ac44a87eb1366))) (q (q (w 0x1c6c01c8c330a1a 0x10402f802f014a 0xd74061400d8006 0xe405280090077) (w 0x1041e6805f005e 0xc018800d0006 0xafc05c801c8013 0x8430580170012)) (q (w 0x6c00a80030df6 0xd1402d4009806a 0x1604009400d80be 0x1c5c4418a0f14ba) (w 0x6c00a86fb0c32 0xc02080228027 0x860bf80d4803b 0x2430c8003003a))))) (q (q (q (q (w 0x1134052401d802a 0x6c00185050b36 0x5c47c4023803a 0x8540a985d2805f) (w 0x1f2c4048785036e 0xb0427287d30f9a 0xc4c01481e30666 0x1f043f585bd1bc6)) (q (w 0x22144ff884f111e 0x186438b888310ae 0x1c6c00d80150df6 0xe600b88da8053) (w 0x188c1e980530021 0x2e40bf899714da 0xaa008c05f002e 0x5c4cc402b8ca2))) (q (q (w 0xbc0148010802f 0x283c00180e5178a 0x2430c87171106 0x8c00d80150df6) (w 0x6c2008c01d0212 0x312014c5bd0666 0xce424a80750726 0x232452580190052)) (q (w 0x215c00185830436 0x5c0848883141e 0x1c5c44289ff0056 0x5400d86fb0c32) (w 0x64010802e8033 0xc00880410072 0x26011801d0012 0x3a4069826703a9)))) (q (q (q (w 0x4601a805f0282 0xf94485803b11d5 0x17c14380130062 0x4e004801b0006) (w 0x31418782551215 0x4c4c480610042 0x17c00a86fb050e 0x14fc004801b0006)) (q (w 0x3462740098012 0x185437d86f302c2 0x26c4e0806711c2 0x1a4c00180490ab6) (w 0xa006c0350012 0x340524013863e 0xc05b88fe801b 0xa006c00d014a))) (q (q (w 0x308a006c00d0042 0x89472a83e10a82 0x1bec3238615075a 0x1dd41cf801f1382) (w 0x24349800d0e56 0x4c01a8003079a 0x340038008801b 0x6ba003c00d0016)) (q (w 0x2e00180070092 0x363c187ad00b9 0x16002837f03f5 0x1400886f30085) (w 0x24c4e188e1031e 0x15041a286730cea 0x89419d83310e2e 0x27144d080030c2a)))))))) (q (q (q (q (w 0x191c37f80071322 0x2c004801f1382 0x1e0078005806a 0x2e00380370009) (w 0x34368800107d1 0x27fc14a8cf90b9a 0x19f45da87eb109e 0xd6c44788850c6e)) (q (w 0x1c5c5428e550696 0x191c30a82250676 0x13437c871b000a 0x2c1cf80070012) (w 0xd2c6008032801b 0x1ffc1c28ea707b6 0x126433e856f0af6 0x2a1472a888f1116))) (q (q (w 0x3430d8f190566 0x1dd40028003073e 0x1cac0048693079a 0x5e4012400d800e) (w 0xcec4418c35141e 0x3462e8b310e2e 0x1be40028003017e 0x1c39580090d26)) (q (w 0x17c035400d806a 0x40138094801f 0x1a94260841102a6 0x207c3cb832d079e) (w 0x4843e587691012 0x166c2eb8ce919f2 0xd6c1a586f90006 0x191c38d8ee91866)))) (q (q (q (w 0x2430a8005000e 0x3e0d6800e8003 0x213c50783850002 0x222c68383450f32) (w 0xcec44788851106 0x18541128e010e2e 0x1c6c004800b0c8e 0x3403680070df2)) (q (w 0x1ed4007812e8003 0x331431f82190f8e 0xe141a2834b1f9a 0x22fc3ff87c1109e) (w 0x223c442888b0576 0x430d8f190566 0x24006831100da 0x1c37c872b000a))) (q (q (w 0xd406d8001806a 0x1be401680048017 0x283c44289ff000e 0x2c30a87171106) (w 0x400386f90012 0xe40bc802e801b 0x5c0728093178a 0x283c05f80050006)) (q (w 0x2c00480071106 0x3400380091e32 0xd1406340018002 0x22144ff800b1992) (w 0x1c004800d1e32 0x2 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  intro h28 h44 h59 h60 h63 h64 h74 h76 h92 h100 h106
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u124 := (R u60 Z3052 60)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2690459 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R u1 Z3 1),(R u1 Z3 1)⟩,Z981,(R u37 (R u1 Z1672 1) 37),Z2644⟩,⟨⟨Z284,Z3854,Z284,Z284⟩,(R u21 Z1142 21),(R u37 Z1913 37),(R u63 Z2824 63)⟩,⟨⟨(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),Z3972,(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108)⟩,(R Z1314 u28 28),(R u106 (R Z2168 u74 74) 106),(R u57 Z2953 57)⟩,⟨⟨Z811,Z4057,Z811,Z811⟩,Z1541,(R u63 Z2399 63),Z3322⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3703,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1021,Z1757,Z2677⟩,⟨⟨Z346,Z3880,Z346,Z346⟩,Z1189,(R u37 Z1972 37),(R Z2881 u64 64)⟩,⟨⟨(R Z666 u69 69),Z3990,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1386,(R Z2220 u108 108),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4083,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u63 Z1562 63),(R u44 Z2442 44),Z3425⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3759,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1064 85),Z1811,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z450 65),Z3908,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1215,(R Z2033 u36 36),Z2911⟩,⟨⟨(R Z723 u74 74),Z4013,(R Z723 u74 74),(R Z723 u74 74)⟩,(R u85 Z1490 85),Z2329,Z3193⟩,⟨⟨Z908,Z4125,Z908,Z908⟩,Z1596,(R u121 Z2516 121),Z3515⟩⟩,⟨⟨⟨Z147,Z3810,Z147,Z147⟩,(R u85 Z1104 85),(R u37 (R Z1888 u5 5) 37),Z2793⟩,⟨⟨(R u76 Z544 76),Z3951,(R u76 Z544 76),(R u76 Z544 76)⟩,(R u57 Z1239 57),Z2064,(R u121 Z2935 121)⟩,⟨⟨Z780,Z4035,Z780,Z780⟩,Z1518,Z2370,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z944,Z4146,Z944,Z944⟩,Z1635,Z2589,Z3572⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3641,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z985,(R u101 (R u65 Z1698 65) 101),Z2648⟩,⟨⟨(R Z295 u69 69),Z3861,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1156 85),(R u101 Z1936 101),Z2842⟩,⟨⟨Z618,Z3976,Z618,Z618⟩,(R (R Z1337 u74 74) u92 92),(R u44 Z2177 44),(R u121 Z2979 121)⟩,⟨⟨(R u76 Z815 76),Z4061,(R u76 Z815 76),(R u76 Z815 76)⟩,Z1545,Z2409,Z3328⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3721,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1031,Z1784,(R u100 Z2685 100)⟩,⟨⟨(R Z352 u69 69),Z3885,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1194,(R u101 Z1988 101),Z2888⟩,⟨⟨Z671,Z3998,Z671,Z671⟩,(R Z1390 u92 92),(R u37 Z2278 37),(R u121 Z3138 121)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4087,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u63 Z1569 63),Z2465,Z3465⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1069 85),(R u100 Z1848 100),Z2765⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3913,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,Z1219,Z2045,(R u57 Z2923 57)⟩,⟨⟨Z749,Z4019,Z749,Z749⟩,Z1503,Z2345,Z3202⟩,⟨⟨Z924,Z4129,Z924,Z924⟩,(R Z1604 u127 127),Z2554,Z3522⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3821,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u85 Z1109 85),(R u101 Z1892 101),Z2797⟩,⟨⟨(R u76 Z548 76),Z3956,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u57 Z1251 57),(R Z2086 u42 42),(R u121 Z2939 121)⟩,⟨⟨Z787,Z4041,Z787,Z787⟩,Z1524,(R u106 Z2374 106),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z956,Z4152,Z956,Z956⟩,Z1646,Z2593,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,(R u65 Z23 65),(R u65 Z23 65)⟩,Z993,(R (R Z1734 u36 36) u42 42),Z2654⟩,⟨⟨Z305,Z3866,Z305,Z305⟩,(R u85 Z1167 85),(R u101 Z1941 101),(R Z2858 u127 127)⟩,⟨⟨(R Z643 u5 5),Z3982,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1341,(R Z2196 u59 59),(R u121 Z3039 121)⟩,⟨⟨(R u76 Z820 76),Z4069,(R u76 Z820 76),(R u76 Z820 76)⟩,Z1550,Z2417,Z3337⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3727,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1039 u92 92),(R u100 Z1797 100),(R Z2695 u124 124)⟩,⟨⟨Z403,Z3898,Z403,Z403⟩,Z1199,(R u101 Z1998 101),Z2899⟩,⟨⟨Z684,Z4002,Z684,Z684⟩,(R u21 Z1449 21),(R u101 Z2304 101),Z3175⟩,⟨⟨Z896,Z4092,Z896,Z896⟩,(R u63 Z1573 63),(R Z2482 u108 108),Z3495⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3778,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1077 21),(R u100 Z1860 100),Z2770⟩,⟨⟨Z529,Z3941,Z529,Z529⟩,Z1225,(R u100 Z2050 100),(R u57 Z2927 57)⟩,⟨⟨Z768,Z4025,Z768,Z768⟩,Z1510,Z2358,Z3206⟩,⟨⟨Z929,Z4135,Z929,Z929⟩,Z1620,Z2564,Z3540⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3827,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1128,(R u101 Z1898 101),Z2804⟩,⟨⟨Z555,Z3962,Z555,Z555⟩,(R u121 Z1274 121),(R u121 Z2102 121),(R u121 Z2943 121)⟩,⟨⟨Z797,Z4045,Z797,Z797⟩,Z1530,(R u63 Z2385 63),Z3310⟩,⟨⟨Z967,Z4159,Z967,Z967⟩,(R Z1653 u92 92),(R Z2615 u59 59),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3668,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1015 u28 28),(R u106 (R u100 Z1752 100) 106),(R u60 Z2662 60)⟩,⟨⟨Z333,Z3875,Z333,Z333⟩,Z1180,(R u37 Z1960 37),Z2865⟩,⟨⟨Z651,Z3986,Z651,Z651⟩,(R (R Z1365 u28 28) u59 59),Z2215,Z3105⟩,⟨⟨Z827,Z4073,Z827,Z827⟩,(R u63 Z1557 63),(R Z2434 u127 127),Z3399⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3746,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u100 Z1801 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u1 Z415 1),Z3902,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1205,Z2011,Z2907⟩,⟨⟨Z713,Z4007,Z713,Z713⟩,(R u85 Z1475 85),(R u101 Z2317 101),(R Z3181 u64 64)⟩,⟨⟨Z901,Z4096,Z901,Z901⟩,Z1584,(R Z2487 u108 108),Z3508⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3787,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1083 21),(R (R u100 Z1868 100) u108 108),Z2778⟩,⟨⟨(R u76 Z539 76),Z3945,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1230,(R u100 Z2055 100),(R u121 Z2931 121)⟩,⟨⟨Z774,Z4029,Z774,Z774⟩,Z1514,(R u106 Z2366 106),Z3210⟩,⟨⟨Z934,Z4141,Z934,Z934⟩,(R Z1630 u64 64),Z2579,Z3564⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3832,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u21 Z1132 21),(R u37 Z1907 37),Z2813⟩,⟨⟨Z564,Z3966,Z564,Z564⟩,(R Z1309 u28 28),(R (R u106 Z2164 106) u108 108),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z807,Z4051,Z807,Z807⟩,Z1537,(R u63 Z2392 63),(R (R Z3315 u124 124) u127 127)⟩,⟨Z971,(R Z1657 u92 92),Z2630,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3635,(R u1 Z6 1),(R u1 Z6 1)⟩,Z982,(R u37 (R u1 Z1677 1) 37),Z2645⟩,⟨⟨Z288,Z3858,Z288,Z288⟩,(R u21 Z1143 21),(R u101 Z1932 101),Z2829⟩,⟨⟨(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),Z3973,(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108)⟩,Z1319,(R (R u106 (R Z2169 u74 74) 106) u108 108),(R u57 Z2955 57)⟩,⟨⟨Z812,Z4058,Z812,Z812⟩,Z1542,(R u63 Z2401 63),Z3323⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1022,(R u106 Z1758 106),(R u100 Z2679 100)⟩,⟨⟨(R Z347 u69 69),Z3881,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1190,(R u101 Z1985 101),(R Z2884 u64 64)⟩,⟨⟨(R Z668 u69 69),Z3991,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1387,(R Z2221 u108 108),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4084,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u63 Z1563 63),(R u44 Z2448 44),Z3427⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3760,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1065 85),Z1817,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z455 u74 74),Z3909,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1216,(R u100 Z2042 100),(R u57 Z2915 57)⟩,⟨⟨Z724,Z4014,Z724,Z724⟩,Z1496,Z2332,Z3198⟩,⟨⟨Z920,Z4126,Z920,Z920⟩,(R Z1601 u127 127),Z2537,Z3517⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3816,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1106 85),(R u101 Z1889 101),Z2794⟩,⟨⟨(R u76 Z545 76),Z3952,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u57 Z1242 57),(R u57 Z2076 57),(R u121 Z2936 121)⟩,⟨⟨Z781,Z4036,Z781,Z781⟩,Z1519,Z2371,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z945,Z4148,Z945,Z945⟩,Z1640,Z2590,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R u65 Z19 65),(R u65 Z19 65)⟩,Z988,(R u101 (R u65 Z1703 65) 101),(R u60 Z2649 60)⟩,⟨⟨(R Z296 u69 69),Z3862,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1157 85),(R u101 Z1937 101),Z2851⟩,⟨⟨Z619,Z3977,Z619,Z619⟩,(R (R Z1338 u74 74) u92 92),Z2181,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u76 Z816 76),Z4063,(R u76 Z816 76),(R u76 Z816 76)⟩,Z1546,Z2412,Z3331⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1034,Z1785,Z2686⟩,⟨⟨Z374,Z3886,Z374,Z374⟩,Z1195,(R u101 Z1995 101),Z2893⟩,⟨⟨Z677,Z3999,Z677,Z677⟩,(R Z1391 u92 92),(R u37 Z2281 37),Z3158⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4088,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1570,Z2475,Z3467⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3773,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1073 85),(R u100 Z1854 100),Z2766⟩,⟨⟨Z512,Z3914,Z512,Z512⟩,Z1221,Z2046,(R u57 Z2924 57)⟩,⟨⟨Z753,Z4020,Z753,Z753⟩,Z1504,Z2349,Z3203⟩,⟨⟨Z925,Z4131,Z925,Z925⟩,(R Z1605 u127 127),Z2560,Z3524⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3823,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1110 85),(R u101 Z1894 101),Z2798⟩,⟨⟨Z550,Z3957,Z550,Z550⟩,(R u121 Z1265 121),(R u121 (R u106 Z2093 106) 121),(R u121 Z2940 121)⟩,⟨⟨Z791,Z4042,Z791,Z791⟩,Z1525,Z2375,Z3304⟩,⟨⟨Z957,Z4154,Z957,Z957⟩,Z1647,Z2594,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3663,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1011 u28 28),(R u106 (R u100 Z1749 100) 106),(R u60 Z2656 60)⟩,⟨⟨Z308,Z3868,Z308,Z308⟩,(R u85 Z1168 85),Z1957,Z2859⟩,⟨⟨Z645,Z3983,Z645,Z645⟩,(R Z1362 u28 28),Z2209,(R u121 Z3040 121)⟩,⟨⟨(R u76 Z821 76),Z4070,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1551,Z2421,Z3339⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1040 u92 92),(R u100 Z1798 100),Z2700⟩,⟨⟨Z404,Z3899,Z404,Z404⟩,Z1200,(R u101 Z1999 101),Z2903⟩,⟨⟨Z687,Z4003,Z687,Z687⟩,(R u21 Z1452 21),(R u101 Z2307 101),Z3178⟩,⟨⟨Z897,Z4093,Z897,Z897⟩,Z1574,(R Z2483 u108 108),Z3500⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3780,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1078 21),(R (R u100 Z1865 100) u108 108),Z2771⟩,⟨⟨Z531,Z3942,Z531,Z531⟩,Z1226,Z2051,(R u57 Z2928 57)⟩,⟨⟨Z771,Z4026,Z771,Z771⟩,Z1511,Z2359,Z3207⟩,⟨⟨Z930,Z4136,Z930,Z930⟩,(R Z1627 u28 28),Z2565,Z3545⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3828,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z1129,(R u101 Z1901 101),Z2806⟩,⟨⟨Z556,Z3963,Z556,Z556⟩,(R u121 Z1277 121),(R u121 Z2106 121),(R u121 Z2944 121)⟩,⟨⟨(R u76 Z804 76),Z4046,(R u76 Z804 76),(R u76 Z804 76)⟩,Z1532,Z2386,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z968,Z4163,Z968,Z968⟩,(R Z1654 u92 92),(R Z2616 u59 59),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3670,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1016,(R u106 (R u100 Z1753 100) 106),(R u60 Z2665 60)⟩,⟨⟨Z335,Z3876,Z335,Z335⟩,Z1182,(R u37 Z1961 37),Z2866⟩,⟨⟨Z656,Z3987,Z656,Z656⟩,(R (R Z1366 u28 28) u59 59),(R Z2217 u108 108),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z830,Z4074,Z830,Z830⟩,Z1558,Z2435,Z3412⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3752,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1060 85),Z1808,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z443 65),Z3903,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1206,Z2025,Z2908⟩,⟨⟨(R Z719 u74 74),Z4008,(R Z719 u74 74),(R Z719 u74 74)⟩,(R u85 Z1478 85),(R u101 Z2320 101),(R Z3182 u64 64)⟩,⟨⟨Z903,Z4099,Z903,Z903⟩,Z1585,Z2488,Z3509⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3789,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1085 21),(R (R u100 Z1869 100) u108 108),Z2790⟩,⟨⟨(R u76 Z541 76),Z3946,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1231,(R u100 Z2056 100),(R u121 Z2932 121)⟩,⟨⟨Z775,Z4030,Z775,Z775⟩,Z1515,(R u106 Z2367 106),(R u63 Z3225 63)⟩,⟨⟨Z936,Z4142,Z936,Z936⟩,(R (R Z1631 u28 28) u64 64),Z2583,Z3566⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3833,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1133 21),(R u37 Z1908 37),(R u63 Z2814 63)⟩,⟨⟨(R u76 Z596 76),Z3967,(R u76 Z596 76),(R u76 Z596 76)⟩,(R Z1310 u28 28),(R (R u106 (R Z2165 u74 74) 106) u108 108),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R u76 Z808 76),Z4052,(R u76 Z808 76),(R u76 Z808 76)⟩,Z1538,(R u63 Z2394 63),Z3317⟩,⟨Z972,(R Z1658 u92 92),Z2641,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3637,(R u1 Z10 1),(R u1 Z10 1)⟩,Z983,(R u37 (R u1 Z1678 1) 37),Z2646⟩,⟨⟨Z291,Z3859,Z291,Z291⟩,(R u21 Z1144 21),(R u101 Z1933 101),Z2838⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z3974,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,(R (R Z1335 u74 74) u92 92),Z2170,(R u121 Z2977 121)⟩,⟨⟨Z813,Z4059,Z813,Z813⟩,Z1543,(R u63 Z2402 63),Z3325⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1027,Z1765,Z2680⟩,⟨⟨(R Z348 u69 69),Z3882,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1191,(R u101 Z1986 101),(R Z2885 u64 64)⟩,⟨⟨(R Z669 u69 69),Z3992,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1388 u92 92),(R u60 (R u44 Z2229 44) 60),(R u57 Z3124 57)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4085,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1565,(R Z2459 u64 64),Z3430⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3761,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1066 85),(R u100 Z1845 100),Z2753⟩,⟨⟨Z465,Z3910,Z465,Z465⟩,Z1217,(R u100 Z2043 100),(R u57 Z2916 57)⟩,⟨⟨Z747,Z4017,Z747,Z747⟩,Z1500,Z2333,Z3199⟩,⟨⟨Z921,Z4127,Z921,Z921⟩,(R Z1602 u127 127),Z2541,Z3519⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3817,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1107 85),(R u101 Z1890 101),Z2795⟩,⟨⟨(R u76 Z546 76),Z3953,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u57 Z1245 57),(R u57 Z2080 57),(R u121 Z2937 121)⟩,⟨⟨Z785,Z4037,Z785,Z785⟩,Z1520,(R u106 Z2372 106),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z946,Z4149,Z946,Z946⟩,Z1641,Z2591,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,Z989,(R u101 (R u65 Z1704 65) 101),Z2651⟩,⟨⟨(R Z297 u69 69),Z3863,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1159 85),(R u101 Z1938 101),(R Z2853 u127 127)⟩,⟨⟨Z621,Z3979,Z621,Z621⟩,(R Z1339 u74 74),Z2183,(R u121 Z2981 121)⟩,⟨⟨Z818,Z4065,Z818,Z818⟩,Z1547,Z2413,Z3333⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3724,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1036 u92 92),(R Z1787 u36 36),(R u100 Z2689 100)⟩,⟨⟨Z401,Z3896,Z401,Z401⟩,Z1196,(R u101 Z1996 101),Z2896⟩,⟨⟨Z681,Z4000,Z681,Z681⟩,(R Z1392 u92 92),(R u37 Z2287 37),Z3166⟩,⟨⟨Z883,Z4089,Z883,Z883⟩,(R u63 Z1571 63),Z2476,Z3488⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3775,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z1856 100),Z2767⟩,⟨⟨Z524,Z3916,Z524,Z524⟩,Z1223,(R u100 Z2048 100),(R u57 Z2925 57)⟩,⟨⟨Z755,Z4021,Z755,Z755⟩,Z1506,(R Z2351 u42 42),Z3204⟩,⟨⟨Z927,Z4133,Z927,Z927⟩,Z1606,Z2562,Z3525⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3825,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1111 85),(R u101 Z1895 101),Z2802⟩,⟨⟨Z551,Z3959,Z551,Z551⟩,(R u121 Z1268 121),(R u121 (R u106 Z2096 106) 121),(R u121 Z2941 121)⟩,⟨⟨Z792,Z4043,Z792,Z792⟩,Z1527,Z2379,Z3305⟩,⟨⟨Z959,Z4155,Z959,Z959⟩,Z1648,Z2601,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3665,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1013 u28 28),(R u100 Z1750 100),(R u60 Z2658 60)⟩,⟨⟨(R Z326 u5 5),Z3873,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1169 85),Z1958,Z2862⟩,⟨⟨Z647,Z3984,Z647,Z647⟩,(R (R Z1363 u28 28) u59 59),Z2213,(R u121 Z3041 121)⟩,⟨⟨(R u76 Z822 76),Z4071,(R u76 Z822 76),(R u76 Z822 76)⟩,Z1553,Z2426,Z3341⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3737,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1041 u92 92),(R u100 Z1799 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z406,Z3900,Z406,Z406⟩,Z1201,(R u101 Z2000 101),Z2904⟩,⟨⟨Z690,Z4004,Z690,Z690⟩,(R u21 Z1458 21),(R u101 Z2311 101),(R Z3179 u64 64)⟩,⟨⟨Z898,Z4094,Z898,Z898⟩,Z1580,(R Z2484 u108 108),Z3501⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3783,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1080 21),(R (R u100 Z1866 100) u108 108),Z2776⟩,⟨⟨Z532,Z3943,Z532,Z532⟩,Z1227,Z2052,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z772,Z4027,Z772,Z772⟩,Z1512,(R u106 Z2361 106),Z3208⟩,⟨⟨Z932,Z4137,Z932,Z932⟩,(R (R Z1628 u28 28) u64 64),Z2566,Z3546⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3829,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1130 21),(R u101 (R Z1904 u69 69) 101),(R u63 Z2811 63)⟩,⟨⟨Z557,Z3964,Z557,Z557⟩,Z1282,(R u121 Z2109 121),(R u121 Z2945 121)⟩,⟨⟨Z805,Z4048,Z805,Z805⟩,Z1533,(R u63 Z2388 63),(R (R Z3312 u124 124) u127 127)⟩,⟨Z969,(R Z1655 u92 92),(R Z2618 u59 59),Z3614⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3690,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1018,(R u100 Z1754 100),Z2674⟩,⟨⟨Z336,Z3878,Z336,Z336⟩,Z1187,(R u37 Z1969 37),Z2875⟩,⟨⟨Z657,Z3988,Z657,Z657⟩,Z1379,(R Z2218 u108 108),(R u57 Z3111 57)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4075,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1559,Z2437,Z3413⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3756,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1061 85),Z1809,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z446 65),Z3904,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1213,Z2026,Z2909⟩,⟨⟨(R Z720 u74 74),Z4009,(R Z720 u74 74),(R Z720 u74 74)⟩,(R u85 Z1481 85),(R u101 Z2322 101),Z3183⟩,⟨⟨Z904,Z4100,Z904,Z904⟩,Z1587,(R u57 Z2490 57),Z3510⟩⟩,⟨⟨⟨Z139,Z3791,Z139,Z139⟩,Z1102,(R (R u100 Z1870 100) u108 108),Z2791⟩,⟨⟨(R u76 Z542 76),Z3947,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1232,Z2057,(R u121 Z2933 121)⟩,⟨⟨Z777,Z4032,Z777,Z777⟩,Z1516,(R u106 Z2368 106),(R u63 Z3226 63)⟩,⟨⟨Z941,Z4143,Z941,Z941⟩,(R (R Z1632 u28 28) u64 64),Z2586,Z3568⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3835,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u21 Z1140 21),(R u37 Z1910 37),(R u63 Z2815 63)⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),Z3968,(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,(R Z1311 u28 28),(R (R u106 (R Z2166 u74 74) 106) u108 108),(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R u76 Z809 76),Z4055,(R u76 Z809 76),(R u76 Z809 76)⟩,Z1539,Z2395,Z3318⟩,⟨Z979,Z1659,Z2642,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3639,(R u1 Z15 1),(R u1 Z15 1)⟩,Z984,(R u101 (R u65 Z1692 65) 101),Z2647⟩,⟨⟨Z293,Z3860,Z293,Z293⟩,Z1154,(R u101 Z1934 101),Z2839⟩,⟨⟨(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),Z3975,(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108)⟩,(R Z1336 u92 92),(R u44 Z2175 44),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u76 Z814 76),Z4060,(R u76 Z814 76),(R u76 Z814 76)⟩,Z1544,Z2404,Z3327⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1028,Z1782,(R u100 Z2683 100)⟩,⟨⟨(R Z349 u69 69),Z3883,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1193,(R u101 Z1987 101),Z2886⟩,⟨⟨(R Z670 u69 69),Z3997,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1389 u92 92),(R u44 (R (R (R Z2245 u12 12) u36 36) u42 42) 44),(R u121 Z3137 121)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4086,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u63 Z1566 63),Z2464,Z3445⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1068 85),(R u100 Z1847 100),Z2764⟩,⟨⟨Z476,Z3911,Z476,Z476⟩,Z1218,(R u100 Z2044 100),(R u57 Z2918 57)⟩,⟨⟨Z748,Z4018,Z748,Z748⟩,Z1501,Z2339,Z3200⟩,⟨⟨Z923,Z4128,Z923,Z923⟩,(R Z1603 u127 127),Z2548,Z3521⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3820,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1108 85),(R u101 Z1891 101),Z2796⟩,⟨⟨(R u76 Z547 76),Z3954,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u57 Z1248 57),(R u57 Z2083 57),(R u121 Z2938 121)⟩,⟨⟨Z786,Z4040,Z786,Z786⟩,Z1521,(R u106 Z2373 106),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z954,Z4150,Z954,Z954⟩,Z1642,Z2592,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,Z990,Z1712,(R u60 Z2652 60)⟩,⟨⟨(R Z298 u69 69),Z3864,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1166 85),(R u101 Z1939 101),(R Z2856 u127 127)⟩,⟨⟨Z622,Z3981,Z622,Z622⟩,(R (R Z1340 u74 74) u92 92),Z2188,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z819,Z4066,Z819,Z819⟩,Z1548,Z2415,Z3335⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3726,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1037 u92 92),(R u100 Z1796 100),(R u100 Z2692 100)⟩,⟨⟨Z402,Z3897,Z402,Z402⟩,Z1197,(R u101 Z1997 101),Z2898⟩,⟨⟨Z683,Z4001,Z683,Z683⟩,Z1393,Z2299,Z3167⟩,⟨⟨Z894,Z4090,Z894,Z894⟩,(R u63 Z1572 63),Z2477,Z3491⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3776,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1076,(R u100 Z1857 100),Z2768⟩,⟨⟨Z528,Z3940,Z528,Z528⟩,Z1224,(R u100 Z2049 100),(R u57 Z2926 57)⟩,⟨⟨Z760,Z4024,Z760,Z760⟩,Z1507,(R u106 Z2356 106),Z3205⟩,⟨⟨Z928,Z4134,Z928,Z928⟩,Z1608,Z2563,Z3534⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3826,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1112 85),(R u101 Z1896 101),Z2803⟩,⟨⟨Z554,Z3961,Z554,Z554⟩,(R u121 Z1271 121),(R u121 (R u106 Z2100 106) 121),(R u121 Z2942 121)⟩,⟨⟨Z793,Z4044,Z793,Z793⟩,Z1529,Z2382,Z3306⟩,⟨⟨Z962,Z4158,Z962,Z962⟩,Z1652,Z2606,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3666,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1014 u28 28),(R u100 Z1751 100),Z2660⟩,⟨⟨Z331,Z3874,Z331,Z331⟩,(R u85 Z1170 85),(R u37 Z1959 37),Z2863⟩,⟨⟨Z648,Z3985,Z648,Z648⟩,(R (R Z1364 u28 28) u59 59),Z2214,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z823,Z4072,Z823,Z823⟩,Z1554,(R Z2432 u127 127),Z3388⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3742,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1044 21),(R u100 Z1800 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u1 Z408 1),Z3901,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1202,Z2009,Z2906⟩,⟨⟨Z701,Z4006,Z701,Z701⟩,Z1470,(R u101 Z2313 101),(R Z3180 u64 64)⟩,⟨⟨Z899,Z4095,Z899,Z899⟩,Z1582,(R Z2486 u108 108),Z3505⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3784,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1081 21),(R u100 Z1867 100),Z2777⟩,⟨⟨(R Z534 u12 12),Z3944,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1229,(R u100 Z2054 100),(R u121 Z2930 121)⟩,⟨⟨Z773,Z4028,Z773,Z773⟩,Z1513,(R u106 Z2362 106),Z3209⟩,⟨⟨Z933,Z4139,Z933,Z933⟩,(R (R Z1629 u28 28) u64 64),Z2567,Z3563⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3830,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1131 21),(R u37 Z1906 37),Z2812⟩,⟨⟨Z558,Z3965,Z558,Z558⟩,Z1288,(R u106 Z2160 106),Z2946⟩,⟨⟨Z806,Z4050,Z806,Z806⟩,Z1536,(R u63 Z2390 63),(R (R Z3313 u124 124) u127 127)⟩,⟨Z970,Z1656,(R Z2619 u59 59),Z3615⟩⟩⟩,⟨⟨⟨⟨Z35,Z3696,Z35,Z35⟩,Z1019,(R u106 Z1755 106),(R u100 Z2676 100)⟩,⟨⟨Z344,Z3879,Z344,Z344⟩,Z1188,(R u37 Z1970 37),(R Z2880 u64 64)⟩,⟨⟨(R Z665 u69 69),Z3989,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1384,(R Z2219 u108 108),(R u57 Z3112 57)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4077,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u63 Z1560 63),(R u44 Z2440 44),Z3417⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1062 85),Z1810,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z449 65),Z3905,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1214,Z2031,Z2910⟩,⟨⟨(R Z722 u74 74),Z4010,(R Z722 u74 74),(R Z722 u74 74)⟩,(R u85 Z1487 85),Z2325,(R Z3184 u64 64)⟩,⟨⟨Z906,Z4124,Z906,Z906⟩,Z1591,Z2511,Z3512⟩⟩,⟨⟨⟨Z141,Z3792,Z141,Z141⟩,(R u85 Z1103 85),(R u37 Z1874 37),Z2792⟩,⟨⟨(R u76 Z543 76),Z3948,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1235,Z2061,(R u121 Z2934 121)⟩,⟨⟨Z779,Z4034,Z779,Z779⟩,Z1517,Z2369,(R u63 Z3231 63)⟩,⟨⟨Z943,Z4144,Z943,Z943⟩,Z1634,Z2588,Z3570⟩⟩,⟨⟨⟨Z261,Z3841,Z261,Z261⟩,(R u21 Z1141 21),(R u37 Z1911 37),(R u63 Z2823 63)⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z3971,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,(R Z1312 u28 28),(R (R u106 (R Z2167 u74 74) 106) u108 108),(R u57 Z2951 57)⟩,⟨⟨(R u76 Z810 76),Z4056,(R u76 Z810 76),(R u76 Z810 76)⟩,Z1540,(R u63 Z2398 63),Z3321⟩,⟨Z980,(R u37 (R u1 Z1666 1) 37),Z2643,Z3619⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
