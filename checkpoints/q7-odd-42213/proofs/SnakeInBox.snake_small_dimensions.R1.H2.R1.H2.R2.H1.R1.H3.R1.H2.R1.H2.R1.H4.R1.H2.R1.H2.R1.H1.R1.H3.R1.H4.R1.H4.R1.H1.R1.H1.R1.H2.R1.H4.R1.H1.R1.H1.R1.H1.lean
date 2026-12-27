import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s2611882 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 138552693194836) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1450033) (lf 12544308434414017740820) (lf 9335178535360133824700)) (node (lf 7674638256168252850316) (lf 4362543129) (lf 53332690001951) (lf 3227961)) (node (lf 84122774184073) (lf 1581121) (lf 2056427) (lf 126453501706256)) (node (lf 123705863954589) (lf 1925325) (lf 2056439) (lf 1597480))) (node (node (node (lf 11074183301) (lf 138553901154406) (lf 11074183301) (lf 11074183301)) (lf 12282405043) (lf 15101272277) (lf 141304359002337)) (node (lf 29139004497941) (lf 68723570810909) (lf 1843297) (lf 3342667)) (node (lf 120407194837147) (lf 1153027620231151776) (lf 69826572574767) (lf 126454038577176)) (node (lf 8265006124671624741008) (lf 14832738445) (lf 8389566517) (lf 123157382692916))) (node (node (lf 1122313) (lf 1098977826827436180) (lf 53332555767885) (lf 3252619)) (node (lf 99516071190661) (lf 9298023808194401697964) (lf 9445746397715736690848) (lf 3490145)) (node (lf 8117414157133615939732) (lf 13758931077) (lf 7584211053) (lf 15771861020)) (node (lf 3825606697) (lf 1712209) (lf 7986798679) (lf 139650191573046))) (node (node (lf 112710479126669) (lf 1107986125593821334) (lf 139103322218701) (lf 3522841)) (node (lf 47832446984199) (lf 106115691372719) (lf 1108016365720846502) (lf 3359103)) (node (lf 53328528793625) (lf 14564335815) (lf 974965) (lf 139648580960286)) (node (lf 11611185293) (lf 15101206673) (lf 17114816699) (lf 15033983072)))) (node (node (node (node (lf 1204359) (lf 1925206) (lf 1204359) (lf 1204359)) (lf 35737416572945) (lf 121510330671253) (lf 14093884496544902398014)) (node (lf 1543675923) (lf 12819341499) (lf 140202833862875) (lf 3375425)) (node (lf 88520954912905) (lf 11806208975238511067168) (lf 13429734148749316948012) (lf 85772107743256)) (node (lf 106113677910161) (lf 1794243) (lf 2056419) (lf 15435874344))) (node (node (node (lf 4764917767) (lf 16913358972) (lf 4764917767) (lf 4764917767)) (lf 12282388627) (lf 104576584825608357357961242) (lf 141304358772929)) (node (lf 46732801187861) (lf 139101174472891) (lf 1585320401457250336) (lf 3424597)) (node (lf 981886983952629915) (lf 1597507) (lf 132507192058031) (lf 139648178307096)) (node (lf 12148056197) (lf 7449747535) (lf 16980549813) (lf 138550545711156))) (node (node (lf 84122371432583) (lf 93694038668630720082395158) (lf 68725987057693) (lf 3350935)) (node (lf 117110136348821) (lf 9298023808193998979228) (lf 15906414757) (lf 3285391)) (node (lf 122606352326807) (lf 14295867589) (lf 7583965233) (lf 10603528222)) (node (lf 1925293) (lf 15101206735) (lf 17114783927) (lf 12885606464))) (node (node (lf 918828892453707908) (lf 35737953558553) (lf 121510330736797) (lf 3244331)) (node (lf 87421443301511) (lf 140200686117039) (lf 9076870067985174806694) (lf 3506559)) (node (lf 18143888220177) (lf 14564335753) (lf 1007735) (lf 12885426211)) (node (lf 15906218125) (lf 5839167571) (lf 14020088513050675347548) (lf 1925315)))) (node (node (node (node (lf 1089541) (lf 126458870415456) (lf 1089541) (lf 1089541)) (lf 132503030849681) (lf 9002984002601856041108) (lf 140204578824383)) (node (lf 14161191059) (lf 12819325083) (lf 140202833862815) (lf 3522881)) (node (lf 720660063086346376) (lf 141300197744829) (lf 139104396091597) (lf 98966247473176)) (node (lf 123705863938201) (lf 7315497029) (lf 1859763) (lf 16912449576))) (node (node (node (lf 13355786375) (lf 139654889193596) (lf 13355786375) (lf 13355786375)) (lf 33538930286613) (lf 14967070931) (lf 141303419248833)) (node (lf 99516071190675) (lf 106115557138589) (lf 123710025179297) (lf 3424599)) (node (lf 33537051025429) (lf 1614019) (lf 140203773452495) (lf 100066027552796)) (node (lf 127005875364007) (lf 16040730831) (lf 2023543) (lf 13087719478))) (node (node (lf 9731907717) (lf 93696104730989123407757334) (lf 139103322218715) (lf 3547567)) (node (lf 1237015) (lf 69823350956087) (lf 134155586797732) (lf 3449251)) (node (lf 8191210140627843104918) (lf 15503843527) (lf 141303419347121) (lf 13087522846)) (node (lf 128655344124076) (lf 123709085573265) (lf 2056315) (lf 131954281152576))) (node (node (lf 113810124972175) (lf 3825655833) (lf 8265136760400524181660) (lf 3391797)) (node (lf 100615985488007) (lf 140200551866527) (lf 925737) (lf 86871082516496)) (node (lf 53330676293661) (lf 118760544960648) (lf 1007667) (lf 15435874339)) (node (lf 16040468655) (lf 14698586323) (lf 141304224653533) (lf 16913031292)))) (node (node (node (node (lf 11074084997) (lf 139653010145376) (lf 11074084997) (lf 11074084997)) (lf 132504104607889) (lf 12617996332616565440534) (lf 9445881521099197104318)) (node (lf 1220629) (lf 68723570860085) (lf 1008928926708908190) (lf 3342663)) (node (lf 972865490711134344) (lf 141300197728433) (lf 16980484269) (lf 13087473688)) (node (lf 123708011454617) (lf 14832738501) (lf 1024117) (lf 12080144436))) (node (node (lf 11208417415) (lf 103915996881045) (lf 1810525) (lf 3162371)) (node (lf 117110136283283) (lf 139101174472861) (lf 9445746397716005191888) (lf 3318163)) (node (lf 121506840682645) (lf 1613893) (lf 8855513644349823500462) (lf 116558702215196)) (node (lf 126455515504774) (lf 16040845519) (lf 974903) (lf 126456051843126))) (node (node (lf 86321394720901) (lf 135801968320663) (lf 139103053766813) (lf 3211543)) (node (lf 47832447000599) (lf 96111964126363120197550110) (lf 7449927751) (lf 3391869)) (node (lf 18144022470673) (lf 1035941177349128326) (lf 1085498367919390896) (lf 126454441230366)) (node (lf 12685025453) (lf 132506252353741) (lf 17114833147) (lf 14228676692))) (node (node (lf 927837191354310790) (lf 3825639465) (lf 9298167940976408625308) (lf 3424567)) (node (lf 10330428900450345598996) (lf 140200551768223) (lf 1007723) (lf 9664225296)) (node (lf 53330676293649) (lf 12175328519692063703106) (lf 2056437) (lf 12080021544)) (node (lf 12819226767) (lf 1744981) (lf 9445872513900345131228) (lf 123159530176596))))) (node (node (node (node (node (lf 1106053) (lf 139652204838996) (lf 1106053) (lf 1106053)) (lf 35737416622121) (lf 119311307530389) (lf 9445872510601273245884)) (node (lf 7674638256168252850312) (lf 3825541145) (lf 69825498701903) (lf 3309881)) (node (lf 119307280507029) (lf 35738356260897) (lf 1941613) (lf 131951059927056)) (node (lf 88521357598865) (lf 1695939) (lf 2023651) (lf 14227767336))) (node (node (node (lf 13221666949) (lf 139653412798566) (lf 13221666949) (lf 13221666949)) (lf 12550840499) (lf 123709622493337) (lf 141304359002305)) (node (lf 46731190542357) (lf 95507501207548606221221916) (lf 1585320401457348688) (lf 3178833)) (node (lf 120407060603027) (lf 9445602264933595480224) (lf 110620845065368920025317422) (lf 15771828248)) (node (lf 811043) (lf 15906480269) (lf 7852433461) (lf 126455917625396))) (node (node (lf 22541666164743) (lf 9002857884217955877012) (lf 68725987057749) (lf 3260675)) (node (lf 117108257235077) (lf 9298023808194401697948) (lf 9445746396616225063072) (lf 3514795)) (node (lf 8117414157133615890572) (lf 1745093) (lf 62129856946257) (lf 131951865233436)) (node (lf 10994736881380318609442) (lf 53331750395921) (lf 7986798647) (lf 12885450816))) (node (node (lf 95118293049477) (lf 1107989974220062870) (lf 123709890863261) (lf 3522845)) (node (lf 84022336846697872777953286) (lf 106115691372703) (lf 1071983720075411622) (lf 3383707)) (node (lf 35736342749201) (lf 14564253833) (lf 1007733) (lf 327715)) (node (lf 15906218149) (lf 16174948497) (lf 16846119099) (lf 15435874371)))) (node (node (node (node (lf 1597575) (lf 16107044950) (lf 1597575) (lf 1597575)) (lf 91882494649641645491191848) (lf 9003002018649834406084) (lf 14093884496544365527102)) (node (lf 10134659219) (lf 12685107379) (lf 123710025195679) (lf 3408193)) (node (lf 119307817394325) (lf 11806208974138999439392) (lf 16980517101) (lf 86871619387416)) (node (lf 123708011454623) (lf 1925339) (lf 2056403) (lf 876584))) (node (node (node (lf 9597689991) (lf 17047576702) (lf 9597689991) (lf 9597689991)) (lf 837769598330101906) (lf 14967087323) (lf 141304224686305)) (node (lf 46732801122309) (lf 139100906021045) (lf 1585320401323032608) (lf 3490133)) (node (lf 981886983818403986) (lf 565315) (lf 140203907735759) (lf 86871887822876)) (node (lf 98967590576260) (lf 7449731143) (lf 2007253) (lf 139650057355316))) (node (node (lf 9731907719) (lf 93696104730989123407855654) (lf 68725718556749) (lf 3416479)) (node (lf 117110136283269) (lf 1564735) (lf 134156258132164) (lf 3342703)) (node (lf 105014031999119) (lf 14295801989) (lf 132507192107217) (lf 98966650126366)) (node (lf 1532079) (lf 16174948559) (lf 16577781943) (lf 123158187999296))) (node (node (lf 87420906365063) (lf 4362543159) (lf 139103053717661) (lf 3309867)) (node (lf 100615985504407) (lf 140200686117023) (lf 925799) (lf 3539327)) (node (lf 35736342732825) (lf 118761216065732) (lf 974931) (lf 1597475)) (node (lf 7449600047) (lf 6107603027) (lf 14020088513050675216444) (lf 16107044931)))) (node (node (node (node (lf 4630683653) (lf 15772418144) (lf 4630683653) (lf 4630683653)) (lf 106114751766673) (lf 9003002017000365523092) (lf 9445881521099734106334)) (node (lf 14161207443) (lf 16845889723) (lf 140202699612319) (lf 3547567)) (node (lf 7969714099905612644488) (lf 106115691323553) (lf 139104396091565) (lf 100065759117336)) (node (lf 123708011454621) (lf 7315496973) (lf 1728691) (lf 17046683688))) (node (node (lf 10134610055) (lf 93091568025198314593337380) (lf 16846151899) (lf 1157564759124345056)) (node (lf 117108257235091) (lf 139101174472885) (lf 123709890896033) (lf 3490135)) (node (lf 33537319477269) (lf 1630403) (lf 140203773452463) (lf 105563585773596)) (node (lf 127005338427527) (lf 14966972615) (lf 1040503) (lf 116560447045686))) (node (node (lf 10268778629) (lf 105015642742935) (lf 123709890977949) (lf 3383707)) (node (lf 47830433718291) (lf 69823350956079) (lf 1099008066618687652) (lf 3187075)) (node (lf 8191210140627843072142) (lf 13893165191) (lf 132507057660081) (lf 116558836432926)) (node (lf 1417261) (lf 132505178595473) (lf 8523849851) (lf 138551351017536))) (node (node (lf 96217938911367) (lf 35737953542185) (lf 9298167940976811344028) (lf 3424565)) (node (lf 711652314142883974) (lf 105015642808479) (lf 1925227) (lf 9664004112)) (node (lf 35736342700049) (lf 118761216065672) (lf 679987) (lf 1925155)) (node (lf 12819226791) (lf 14295916691) (lf 141304224653501) (lf 17046683715)))) (node (node (node (node (lf 13221568645) (lf 15435915366) (lf 13221568645) (lf 13221568645)) (lf 864788446912544912) (lf 12618104422856248672278) (lf 9445881518900173848766)) (node (lf 15944596496403) (lf 68723839311925) (lf 1144037465621479582) (lf 3162443)) (node (lf 972865490711117960) (lf 141300197728417) (lf 9298240007368015970476) (lf 116558433779736)) (node (lf 123708011454609) (lf 15906480325) (lf 958549) (lf 13087703092))) (node (node (lf 13355901063) (lf 846776247694688404) (lf 53332555817045) (lf 3187075)) (node (lf 86321931657349) (lf 139100905971885) (lf 8302034753247350751392) (lf 3375457)) (node (lf 121508719763613) (lf 1459208065340948484) (lf 9372026984762365821102) (lf 10469687324)) (node (lf 3288670247) (lf 14966972559) (lf 8523800679) (lf 15772074038))) (node (node (lf 95117487743109) (lf 855784546461073558) (lf 123709890928845) (lf 3277079)) (node (lf 47830836371475) (lf 106115691405495) (lf 61029808136231) (lf 3416479)) (node (lf 35736342749213) (lf 14027382981) (lf 9445818464107209818288) (lf 15771877406)) (node (lf 11879686285) (lf 123709085556881) (lf 16980599003) (lf 704579))) (node (node (lf 1187857) (lf 3825639449) (lf 1826911) (lf 3506487)) (node (lf 10330428900450345598984) (lf 9371810785588751548590) (lf 1941739) (lf 116557896908816)) (node (lf 88521357631641) (lf 1695949) (lf 2007267) (lf 12214255656)) (node (lf 16040583343) (lf 51132995510293) (lf 9445872513900345131196) (lf 126458065109076))))) (node (node (node (node (node (lf 1204357) (lf 15033172054) (lf 1204357) (lf 1204357)) (lf 35737416605737) (lf 117112149942421) (lf 2089087)) (node (lf 7674638256168252833928) (lf 94298575369917379513745432) (lf 69825498701855) (lf 3178813)) (node (lf 88520954929289) (lf 11806208975238779568176) (lf 68727060930637) (lf 138548129792016)) (node (lf 106113677910169) (lf 1794255) (lf 2023635) (lf 704552))) (node (node (node (lf 13221798021) (lf 16108052592) (lf 13221798021) (lf 13221798021)) (lf 12148170899) (lf 14564368537) (lf 141304358904033)) (node (lf 46732801155093) (lf 106115557187765) (lf 1585320401457348640) (lf 3375445)) (node (lf 120407194820755) (lf 1153027620231053472) (lf 140203907735783) (lf 131951596797976)) (node (lf 1351717) (lf 8707854109071898083468) (lf 2072821) (lf 15772057652))) (node (node (lf 22541666164741) (lf 1098981675319459988) (lf 53332555767837) (lf 3293443)) (node (lf 117110136316053) (lf 9298023808194401632412) (lf 1892579) (lf 3539297)) (node (lf 1302559) (lf 14295801989) (lf 7584211025) (lf 138548935098396)) (node (lf 1433773) (lf 62128917192721) (lf 7986667575) (lf 13087801408))) (node (node (lf 774704907479523460) (lf 9076653868811560468630) (lf 139103322218653) (lf 3162411)) (node (lf 87421443301523) (lf 140200686117047) (lf 1108012517094375590) (lf 3408255)) (node (lf 53328528793617) (lf 14564335813) (lf 958547) (lf 12080021539)) (node (lf 12684992653) (lf 132506252353681) (lf 9372081034554964132026) (lf 15436636262)))) (node (node (node (node (lf 1597587) (lf 16912449622) (lf 1597587) (lf 1597587)) (lf 106114751783057) (lf 8117540287063797563540) (lf 14093884494345342271550)) (node (lf 10403094675) (lf 12685107355) (lf 140202833862863) (lf 3440961)) (node (lf 119307280490633) (lf 106115691421873) (lf 16175177933) (lf 10200834072)) (node (lf 88521223381137) (lf 1053962173398220994) (lf 2056371) (lf 1925160))) (node (node (node (lf 10134560903) (lf 138554572243056) (lf 10134560903) (lf 10134560903)) (lf 1482805) (lf 16846135515) (lf 141304224686273)) (node (lf 83417800140907063963435012) (lf 139100906021021) (lf 141302345490653) (lf 3359063)) (node (lf 981886983952621714) (lf 581699) (lf 140203907735727) (lf 10469310492)) (node (lf 1368103) (lf 14027448519) (lf 2007221) (lf 105565330604086))) (node (node (lf 10268778631) (lf 93696104730989123407855638) (lf 68725718556701) (lf 3449251)) (node (lf 6641530511650192507012) (lf 69823350956091) (lf 134156258132132) (lf 3506547)) (node (lf 7010483411371519295630) (lf 1630279) (lf 132507192107185) (lf 100066161770526)) (node (lf 1925295) (lf 14027448465) (lf 974905) (lf 126456722931776))) (node (node (lf 96216999387271) (lf 31339772715033) (lf 139103053652125) (lf 3326251)) (node (lf 100615582834823) (lf 105015911309471) (lf 7584145449) (lf 83572547584016)) (node (lf 53328528777241) (lf 972891882010476680) (lf 974899) (lf 14227767331)) (node (lf 11879702695) (lf 6107619411) (lf 14020088509751603462204) (lf 16107724912)))) (node (node (node (node (lf 9463472261) (lf 131956428636256) (lf 9463472261) (lf 9463472261)) (lf 132504104607917) (lf 9003002018649834291348) (lf 9445881521099734106302)) (node (lf 14161240211) (lf 9224227824150620029082) (lf 140202699514015) (lf 3178821)) (node (lf 972865490711134356) (lf 141300197744817) (lf 132507057627309) (lf 105563317338136)) (node (lf 106113677861009) (lf 14832771277) (lf 9224480056518695862450) (lf 100067638165556))) (node (node (lf 11208351879) (lf 93091568025198314593337364) (lf 14967070875) (lf 1157564759124213952)) (node (lf 99516339626131) (lf 106115557073053) (lf 141302345441489) (lf 3539287)) (node (lf 51131384569877) (lf 1728707) (lf 131407143362735) (lf 10469531676)) (node (lf 127005875298439) (lf 16040714439) (lf 974951) (lf 12214517814))) (node (node (lf 10268844169) (lf 135802505322663) (lf 139103053766869) (lf 3522833)) (node (lf 47830836387863) (lf 69823350956063) (lf 134156257886372) (lf 3219847)) (node (lf 8191210140077751713934) (lf 15503777927) (lf 1153054011731837136) (lf 10603905054)) (node (lf 7315365933) (lf 15101206733) (lf 8389615707) (lf 139650862661696))) (node (node (lf 113811198828687) (lf 35737953542169) (lf 9298167940976811278492) (lf 3506485)) (node (lf 819742003734659206) (lf 140200551833775) (lf 893035) (lf 98965710602256)) (node (lf 53328528744465) (lf 118761216049288) (lf 111830139851395718072385586) (lf 16107044899)) (node (lf 11745419407) (lf 14698569875) (lf 141304224522429) (lf 17047249022)))) (node (node (node (node (lf 10000375941) (lf 15772467302) (lf 10000375941) (lf 10000375941)) (lf 1080969475564880044) (lf 12618104419007622332438) (lf 9408965512754617893054)) (node (lf 46731190509587) (lf 35738221912093) (lf 1144037465621381278) (lf 3244363)) (node (lf 87421711769747) (lf 869299194305052832) (lf 1957999) (lf 10201251864)) (node (lf 8264866511433774596240) (lf 13758931085) (lf 958517) (lf 116560312827956))) (node (node (lf 13356032135) (lf 1098981675319574692) (lf 53332555816989) (lf 3195139)) (node (lf 99516339658901) (lf 139100905971869) (lf 9445746397716005191840) (lf 3408225)) (node (lf 121506572181645) (lf 14295867589) (lf 9372022478413690945710) (lf 123155772080156)) (node (lf 2751782921) (lf 16040714383) (lf 8523800663) (lf 131953610063926))) (node (node (lf 112709673787525) (lf 1107989974220161190) (lf 139103322218709) (lf 3375385)) (node (lf 47830836371463) (lf 106115691405471) (lf 131407143297191) (lf 3441021)) (node (lf 53328528793629) (lf 14564253893) (lf 1153054011731607728) (lf 131951999451166)) (node (lf 15906250925) (lf 132505178579089) (lf 16980598971) (lf 1597526))) (node (node (lf 82209907429036952849072140) (lf 35737953443865) (lf 69825498701915) (lf 3522871)) (node (lf 10330428900450345582600) (lf 9371810785588751483038) (lf 1958123) (lf 9664380944)) (node (lf 88521357631633) (lf 1679555) (lf 2007251) (lf 12885426216)) (node (lf 16040452239) (lf 12544308438262509879364) (lf 9445872513900345000124) (lf 15772319828))))) (node (node (node (node (node (lf 1597573) (lf 15435874390) (lf 1597573) (lf 1597573)) (lf 35737416605713) (lf 121510599237781) (lf 14093884496544902529118)) (node (lf 1204243) (lf 4228358203) (lf 69825364418591) (lf 3211583)) (node (lf 119307817394327) (lf 11806208975238779568160) (lf 68727060930605) (lf 139647641436176)) (node (lf 123705863954585) (lf 1925327) (lf 2023603) (lf 15033172008))) (node (node (node (lf 7231862348606289805445) (lf 16912449643) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12550856883) (lf 15101272217) (lf 141304358904001)) (node (lf 46731190509573) (lf 106115557187741) (lf 12986944728738600452128) (lf 3391829)) (node (lf 981871590655615122) (lf 1153027620096835744) (lf 132507192058063) (lf 138548666662936)) (node (lf 12148121765) (lf 5436465223) (lf 16980549845) (lf 131953475846196))) (node (node (lf 22541666230281) (lf 1499191) (lf 53332555702301) (lf 3326211)) (node (lf 117108525670533) (lf 9298010295745849426076) (lf 15906660549) (lf 3178861)) (node (lf 34636696870927) (lf 1613957) (lf 7584194641) (lf 139648446742556)) (node (lf 1532077) (lf 12396716465226540220432) (lf 17114783975) (lf 116561118134336))) (node (node (lf 918828891648401540) (lf 3825655861) (lf 139103053717709) (lf 3195179)) (node (lf 100615582834835) (lf 106115691307167) (lf 1108016365720617126) (lf 3441023)) (node (lf 53330676293663) (lf 14564237449) (lf 958515) (lf 12214255651)) (node (lf 15906349229) (lf 1728595) (lf 2072701) (lf 1925187)))) (node (node (node (node (lf 106662426886276) (lf 17046683734) (lf 106662426886276) (lf 106662426886276)) (lf 132504104607919) (lf 9003002018649834406036) (lf 141304358887615)) (node (lf 12013707411) (lf 16845873339) (lf 123710025097375) (lf 3506497)) (node (lf 119307817394313) (lf 106115691421857) (lf 16175177901) (lf 10200875032)) (node (lf 106113677893785) (lf 6241787981) (lf 1859795) (lf 16107044904))) (node (node (node (lf 11208302727) (lf 139654083887216) (lf 11208302727) (lf 11208302727)) (lf 33538661834773) (lf 14832853147) (lf 141304224555201)) (node (lf 86321931657363) (lf 106115557138605) (lf 123710025212065) (lf 3408215)) (node (lf 1286173) (lf 680003) (lf 132507191861423) (lf 98966515908636)) (node (lf 100617059360903) (lf 14966989007) (lf 16443416757) (lf 12214362166))) (node (node (lf 84122371432581) (lf 93696104703966975552176150) (lf 123709890978005) (lf 3514795)) (node (lf 7822122132367603810436) (lf 35738356211743) (lf 129757540286628) (lf 3252619)) (node (lf 8191075032088930599054) (lf 12027736546106338197510) (lf 141303419347153) (lf 10603749406)) (node (lf 1925307) (lf 132506252353743) (lf 7919796280) (lf 15772155968))) (node (node (lf 96217938927759) (lf 3825655849) (lf 9298167940976811344076) (lf 3211569)) (node (lf 100615985488019) (lf 140200551866551) (lf 843817) (lf 85771570872336)) (node (lf 53328528777233) (lf 114362498449544) (lf 1007699) (lf 704547)) (node (lf 12819243183) (lf 5839151123) (lf 139105067180253) (lf 16912449603)))) (node (node (node (node (lf 10000343173) (lf 138553498501216) (lf 10000343173) (lf 10000343173)) (lf 132503030833297) (lf 12618104422856248672326) (lf 9445881521099733975230)) (node (lf 7748434236364146507923) (lf 1548349) (lf 1144037465621479630) (lf 3211591)) (node (lf 972861642219094152) (lf 141300197744801) (lf 16980484301) (lf 10201096216)) (node (lf 123705863905425) (lf 15906513101) (lf 2007157) (lf 105565196386356))) (node (node (lf 13355835527) (lf 99517816152213) (lf 14698569883) (lf 1157564758318907584)) (node (lf 117108525670547) (lf 139101174472877) (lf 141302345375905) (lf 3391835)) (node (lf 85837127537679366701088780) (lf 1859779) (lf 140203773255855) (lf 13087506460)) (node (lf 100067236438150) (lf 13893165199) (lf 974935) (lf 123157516910646))) (node (node (lf 684626317392527492) (lf 135802505322647) (lf 121510733455517) (lf 3178773)) (node (lf 47830433718279) (lf 69823216672799) (lf 1892455) (lf 3375485)) (node (lf 1318945) (lf 127007486173319) (lf 1153054011731837104) (lf 123155906297886)) (node (lf 11879686309) (lf 16174948557) (lf 8523833403) (lf 14227767363))) (node (node (lf 927837190414786694) (lf 4362543157) (lf 9298154428528259072156) (lf 3359031)) (node (lf 1253401) (lf 140200551833759) (lf 909419) (lf 100065222246416)) (node (lf 53330676293657) (lf 647245) (lf 2023669) (lf 16912449571)) (node (lf 16040452263) (lf 981901281160872082) (lf 139104127525053) (lf 14227783764)))) (node (node (node (node (lf 11074117765) (lf 131956831289446) (lf 11074117765) (lf 11074117765)) (lf 1080961229026328720) (lf 12618104422856248573974) (lf 141304359002353)) (node (lf 15944596496389) (lf 68723839311901) (lf 1144036915530023070) (lf 3293515)) (node (lf 102815008792731) (lf 1153027620231151792) (lf 69826572574799) (lf 123155503644696)) (node (lf 8265006124671624773776) (lf 15906611405) (lf 8389566549) (lf 12080300084))) (node (node (lf 7305658333200028598407) (lf 1098981675319574676) (lf 68725718605909) (lf 3227907)) (node (lf 117108525703317) (lf 139100905906333) (lf 9445746397716005126304) (lf 3440993)) (node (lf 8117288054694580748428) (lf 1679557) (lf 1974385) (lf 126454307012636)) (node (lf 3288670245) (lf 8781650092566125265038) (lf 8523800631) (lf 138550679928886))) (node (node (lf 95118293082253) (lf 1107989974220161174) (lf 123709890928797) (lf 3424537)) (node (lf 47832447049751) (lf 140200686117051) (lf 1108016365720846534) (lf 3506557)) (node (lf 18144022437905) (lf 13356277897) (lf 1153054011597390000) (lf 138549069316126)) (node (lf 12684992677) (lf 16175079633) (lf 17114816731) (lf 15033172035))) (node (node (lf 7674566190327676371080) (lf 4362543145) (lf 69825498701911) (lf 3211577)) (node (lf 88520954929301) (lf 9371806279240076607646) (lf 1925347) (lf 123154966773776)) (node (lf 106113677910173) (lf 1794253) (lf 2007219) (lf 548904)) (node (lf 8781505959783715618958) (lf 12544308438262509879316) (lf 9445872513899808129212) (lf 131955623329876))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ce13f826b0ef5 0x3a41ac59b0b9d 0x98a41bc049009e 0x1afa12dc25b0b0e) (w 0x912131c65f0da2 0x97a11dc23b0afe 0x174c30448398442 0x20f62df82d71077)) (q (w 0x74241fc3e90835 0x182216fc2df05d2 0x3a420c56b0ade 0x130a421c04d00a6) (w 0x15ac20c48458c52 0x194c3568419883e 0x15ae07d841f8cba 0x15e42ff48478902))) (q (q (w 0xac411f45ff8c06 0x212637186ac8c07 0x197433bc6e30ced 0x2136242883c9097) (w 0x1af4427c6db0db1 0x214e25285e910a3 0x133e267857b09a9 0x184a26ac1fd00ed)) (q (w 0x4b242ac5850b16 0x4b609f8143051a 0x215e20d88490cb9 0x19ec30485710499) (w 0x1acc326864f0dce 0x15cc20d48598d62 0x12241c6485b8ada 0x15f4206485d891a)))) (q (q (q (w 0x17642fc440d882a 0x30400744158b4e 0x1b8c370485f8162 0x17ac30486d710c3) (w 0x218e2e985bd090e 0x219607280e9001d 0x32c433c3450821 0x1e9c28587a890d3)) (q (w 0x1ffc285880090d7 0xb7417381d090db 0x21be0c2811885bb 0x17f2438c5990b9d) (w 0x103a439c5d90c46 0x1b8c3524875818a 0x1b6c34548778d5a 0x21ee2ec85fc90f3))) (q (q (w 0x21f615985a910e5 0x1b8443fc6e30d75 0x105c43b84009103 0x1fe2441c3e90b36) (w 0x19ca442c427084a 0x16742e748878da2 0x222e17b825a9113 0x22362e482f704bd)) (q (w 0x1af4447c6db0d4d 0x224e28584ca9123 0x21fc35648958686 0x1b0244bc41710ff) (w 0x226634786c18d86 0x1aa244dc5d30c0d 0x15bc303489d8da2 0x192c35e84aa913f))))) (q (q (q (q (w 0xcf420548a18d4e 0x229621387ca9147 0x21d2453c5d90bf5 0xb4430448758b5e) (w 0x220e2db88829153 0x1a22455c5670b9d 0xf7c1b948ad8dc6 0x63c39548af8f1e)) (q (w 0x22ce0bd814c9163 0x22d639780c50e71 0x173a45bc587047d 0xcf420648b984ce) (w 0x22f61ef84c29177 0x22fe3c180c50ef1 0x23063ca80c50f65 0x1ffa461c50b0bfd))) (q (q (w 0x1a7a462c7a7018a 0x70c1bc866b0d72 0x232629681d0918f 0xaa415b88cb89fa) (w 0x233e112823e919b 0x142c468c52d0aad 0x16a415985fc91a7 0x614175832491ab)) (q (w 0x70c324866c91af 0x23662e4825e8cdb 0x17f245cc5b91171 0x74246dc2bd0b52) (w 0x167445c48dd8bba 0x2f405f879c9173 0x169c20748b5916a 0x75c0e848df88d6)))) (q (q (q (w 0x19c636d867091c3 0x238e23685110bfd 0x239623585d911b5 0x239e2ce82770b9d) (w 0x742474c2bd047d 0x22b437048eb85de 0x1aaa456c3090dc3 0x6643cb48ed8d86)) (q (w 0x142c2aa48ef8f42 0x982478c62b07be 0x20d2479c5850b26 0x142c2ab48f58b6e) (w 0x19ae33581c291ef 0x14e246dc46511b5 0x177c309861703f6 0x23e62bf85f88a73))) (q (q (w 0xf541c6885d0a71 0x210420d45398792 0x63c05e811a91f7 0x1d463a8800e91fb) (w 0x23fe3ec88650ea5 0x23a611085a911d1 0x240607680e7001d 0x1b72481c7f50f82)) (q (w 0x17ac11a8887910e 0x168405084490542 0x241e44385ea920b 0x44a45dc4691175) (w 0x15408c490980aa 0x2436168824a9217 0x243e0f981ed0639 0x21e618388790db1)))))) (q (q (q (q (q (w 0x46a443c8870465 0x240442189118176 0x2bc421491381ce 0x244e4898119022a) (w 0x134221ac435092d 0x178c2ca49158686 0x241e4838232922f 0x1b9c48cc6d10d61)) (q (w 0x24762ec86129237 0x92c37386d10cf1 0x78c28d424b8c12 0x165233cc4cb09a2) (w 0xaec0e8491f8bca 0x248e11f89218556 0x249632586d90bd5 0x105a493c8510bd5))) (q (q (w 0x24ae2de892988fe 0x742496c5170995 0x1822156c2ad057e 0xa4417d492f9102) (w 0x191a148c153029e 0x77c0e846478c92 0x20e4120823f05da 0x89c2ca46498442)) (q (w 0x24ce36186b29263 0x2d446749358cf6 0x24de11381d0919f 0x12942f583031075) (w 0x193435d86d70dce 0x105c35686b10ca6 0x167c2e983e90b7a 0x174c2f443038886)))) (q (q (q (w 0x111405483fe8ca7 0x174c2f549398b46 0x214642884aa9277 0xc1a49ec2db0641) (w 0x129249fc4a51132 0x14541c64897912e 0xccc2ae8557075a 0x25061f483fe8a2b)) (q (w 0x1552493c9270949 0x12924a1c55d03ba 0x17840e8494590fe 0x24d649a824e928f) (w 0x1982423c0d5108d 0x227436e46618ca2 0x17ac2b783fe9293 0x193432786dd0d56))) (q (q (w 0x2327c6730cea 0x193a31fc6410c7e 0x1aa41ff46418b3e 0x8d436e85730c9a) (w 0x19362cf86410bd6 0x16f41ff88771251 0x7b418f464f87d2 0x11c07d467383e6)) (q (w 0x1aa614d864c8ceb 0x17a2355c66d0d95 0xf042ac49298722 0x6c449b825e9297) (w 0x2536110823c926f 0x24dc11382930b29 0x1aa24a7c1b103a2 0x19f2354c0a504ea))))) (q (q (q (q (w 0x89400746518ca2 0x25460d3894c8cfb 0x15c411ac6410469 0x167c35482750536) (w 0x167c11a40a5814a 0x190633481c284eb 0xde2334c94907fd 0xa940e8469d8d3a)) (q (w 0xff42b785ea8d53 0x192e32586a70db2 0x50a4a9c1df047d 0x1464266495580b2) (w 0x5dc0b6873292af 0x18ec31c80008e67 0x18ee22284a48c73 0x18524acc9350839))) (q (q (w 0x11fc181495b85ca 0x251e28089468607 0x25762ef84930c39 0x197a423c161108d) (w 0x257e346865f8da2 0x9424b0c2270529 0x24aa4b1c5c5059e 0x18524b2c47f128a)) (q (w 0xfa449549678bb2 0x9442b6824892d3 0x148c16686aa8493 0x946303860903d6) (w 0x248a4b5c6890615 0x1342491c1b70442 0xbdc30e496d8696 0x25be08e814085ef)))) (q (q (q (w 0x25c620c887f0951 0x1e4a4b9c34b0819 0x16524bac78508fe 0x25a4bbc3f30452) (w 0x187208ec0b7023a 0x1114327497985e2 0x25f600c81aa92f7 0x1fa4bdc5a312f5)) (q (w 0x2a44bd497f809e 0x25662e2895892f7 0xfa422288a11271 0xa8405482349143) (w 0x540a142358b42 0x260e0ae89269303 0x1aaa4c2c5a10542 0x7ac2ba85230346))) (q (q (w 0x150c14c822f0752 0x181c41d84f503aa 0x1b342f485eb0946 0x1b0c36b86bb0dce) (w 0x1ac435986e30da2 0xfa44b4864f0d5a 0x110c2e985a10b7a 0xa3416041a388fe)) (q (w 0xa662f08978845f 0x1aa2160c1f500ed 0x24c1fb4543855e 0xb0c0e382c88aeb) (w 0xb260b789268587 0x182211ac44d0469 0x155a327c48705aa 0x1e2354c55d072e))))))) (q (q (q (q (q (q (w 0x15d42ca46ab83ea 0x14041c584ff0fd2 0xc8410685428aeb 0x146416f46ad864a) (w 0x176415985fb0642 0x16340eb823c8d63 0x20a359c1dd0bf6 0x11341ff46c380de)) (q (w 0x1400180f28d9b 0xc9c0eb823a8da3 0x20fc43b83fe8daf 0xacc41485428dc7) (w 0xa9c15a81d090ef 0xad62488616854f 0x174c22686690bd5 0x982248c0a30b3e))) (q (q (w 0x14ea334c03b007a 0x13142704979876a 0x46c00c8240930f 0x121c41e49898182) (w 0x262e1078324907b 0xc9419382e1054d 0x744153893c931b 0x24f64c68215041e)) (q (w 0x11844c6c3d50985 0xc9c10a82dc931f 0x3b40dc49918642 0x264e12e825f03da) (w 0x218a488c0531221 0x265e1508995889a 0x266608c80170229 0x46408a80b1106d)))) (q (q (q (w 0x7b41924197832e 0xabc2a182dd106f 0xc9c10982dc9337 0x1bc0ff499d8642) (w 0x150c4cd82dd041a 0x7420ffc99d055e 0xc9c16d82e1042a 0x6c412e499b8642)) (q (w 0x186c2588324933f 0x18a412e81f703da 0x1c82258c2e10b92 0x9740d889a189de) (w 0x172c4d049a38442 0x150c4d1c2e11346 0x1c4413787130e46 0x268c38949a584f2))) (q (q (w 0x268e13c871104de 0x17f422e8465019d 0x269e00180090c5e 0x69c4d4c2db03a1) (w 0x26b608f82949357 0x20ec48dc91b107d 0x16a42d787270e36 0x1c7424389510b66)) (q (w 0xb6c068870b03a2 0x97413082cb05c6 0x1c8c27787210b96 0x1c4413787130442) (w 0x9724d7c9a304f2 0x1ca24d8c5c905ca 0x1c4c11089b1135e 0x26be13c871104de))))) (q (q (q (q (w 0xb6c0e885ad12a1 0x268c391826f0e26 0x25464d282790e22 0x26ce00b80190475) (w 0x5024dac51d09bd 0x16b438849b7823e 0x22c41c49b984f2 0x6e400789bb8b96)) (q (w 0x26f40da89a0937b 0x26e44a6823f0042 0x26944d189af12a2 0x9bc38887130442) (w 0xa0c38c871504f2 0xe741d184ca92a3 0x65c25a807f00d2 0x3b401a802f0b06))) (q (q (w 0x8840dc89930016 0x13c43f644b5843e 0x12d40da885f1347 0x8fc0eb80bd0182) (w 0x1ef225ac221129a 0x26be13789a589e2 0xc741908631096a 0x209225ac199121e)) (q (w 0x217c0d7854309e2 0x18c413789a51346 0x26e6277881c9347 0x217c13787bb036a) (w 0xc940f685430fd2 0x268e25a81991346 0xcd419b8389123d 0x24042138988923f)))) (q (q (q (w 0x8840cc81cd123e 0x108c4c449bd84b2 0x150c3f485751202 0xacc0cc8259137a) (w 0x20024dec221054a 0x4524dfc5990b36 0x18524e0c199084e 0x7b42a1894709fa)) (q (w 0x9644de8629064a 0x9664e082af0332 0x7b419286311349 0x9bc12c87bb0a86) (w 0x96625a89a30332 0x444110802f036d 0xe40db44b5847e 0x17ea129c1f304a6))) (q (q (w 0x109c08c49a38a16 0x6640db89bd805e 0x20a24e0c25303e6 0x74428084fb0bf6) (w 0x21dc4a6832703ae 0x1fa41fb859490ef 0x270e280838b09fe 0x2c406281d703a2)) (q (w 0x66425a894d064e 0x265440449c58442 0x217a4cac4230ffa 0x265408a8119005e) (w 0x1fa43a0882b0eb6 0x271414b82b10a86 0x1d060cc88770b32 0x265606280b11385)))))) (q (q (q (q (q (w 0x270e3fd83e9100d 0x265448f89bd10bd 0x1d043178311096a 0xb8c17282db04aa) (w 0x7cc12989c10442 0x94e0cc82590596 0x236a12ac26f0f75 0x7bc47042598c5e)) (q (w 0x121c48d883c8623 0xc4225ac5c501be 0xc9c11f82450446 0x1d063f28842848b) (w 0xb6c2f3862f10ed 0x13bc3a0483d85c2 0x45408c85cb0162 0x1d060cc822104c2))) (q (q (w 0x240412b87e9123d 0x26c416d883d0e82 0x95e0cc82211312 0x1f923a0c0c50821) (w 0x97448085cb09de 0x8844c4825704b6 0xf4403f42578332 0x1a4019850b043e)) (q (w 0x774080885f071a 0x914230845103de 0x17f42fd83270642 0x66431782b304b2) (w 0x142c0cb821e84b3 0x74414982590bf6 0xc9c06081ef0d66 0x1efc1598321048a)))) (q (q (q (w 0x109c13781990f62 0x9bc3df419784aa 0x65e0cb862f04b3 0xf4611f89b30cf9) (w 0x26ba33ec3190d85 0x162430a46c38c62 0x11da41ec5c709d2 0x130c1b6842b0732)) (q (w 0x8f243bc3df0982 0x14e246dc57b0b22 0x14e61b684d30b06 0x217426685890c31) (w 0x211229cc539067e 0x14e428d83d5073e 0xb7c19281f1107a 0x16b415785430472))) (q (q (w 0x77446d84cc8a73 0xc8419382df034e 0x14e62d688770a72 0x20f62bd85910481) (w 0x1852422c1f10649 0x20f4268487783e2 0x246e1ef855c91c3 0x246a48fc3a300d1)) (q (w 0x2656107832503f6 0x24d7c2d710c5 0x171c27046478c8e 0x14e43e049bd898a) (w 0x1b6c357883f090e 0x16dc1f486cd0d4e 0xe401d87b50e9a 0x314460885f10ca))))) (q (q (q (q (w 0x34439880990182 0x8b408c88fd0236 0x1ec42cc85e70332 0x150c4ca89a48a73) (w 0x66408a802d07a2 0xf462d685390f62 0x210a353c20f0a85 0x14e41e888438162)) (q (w 0x1b0c13784270f62 0x16a412c43d184aa 0x9720cbc3d1032e 0x95a12cc2e1106e) (w 0x256a0cbc19704a6 0x65a129c5790aee 0x9820cbc4270b5a 0xb842a14257836a))) (q (q (w 0x1d721e8c327064a 0x20a29cc7bd01be 0x16f432746c380d6 0x219614482fc906f) (w 0x97429685250371 0xa3c4adc5c90c2a 0xb5443142ef85de 0x23ae17a88ea90c7)) (q (w 0x9024cac5ad047d 0x9724e0c5ad0352 0xbd430a89c583ee 0x9824e3c5c90bb2) (w 0x2726110883903e6 0x3c018802b077d 0x4a41c680970a5e 0x118422884b3095e)))) (q (q (q (w 0x90400c850b0bf2 0x7440c88187022e 0x17744e481d09397 0x172c4cf49cd8b02) (w 0x240442f89c0939f 0x274611087c501da 0x65c13f826f0f5a 0x27562e5883893a7)) (q (w 0x219641c89c910c9 0x275e2e584ef0f99 0x1f3c15581d11392 0x88411f824103be) (w 0x20e42c2809693b3 0x27641628289051a 0x8fc12081df0322 0x13ac3e8428d8442))) (q (q (w 0x172c16287cd1396 0x98447982890b02 0xa34007802f04b6 0x90411f81df0032) (w 0x1f1411087cf022e 0x13c43e8428d8322 0xf7c1aa8372858b 0x13bc3e887cd1397)) (q (w 0x42442f89d989e2 0x9bc3d687c5051a 0x16b40cb827f13a6 0x254e4a98240851b) (w 0xa3408a88430231 0x65c13f87c513a6 0x8fc4eb8864851b 0x2652421c6050442)))))))) (q (q (q (q (q (q (q (w 0x61c421857710ca 0x27443028221022a 0x98401789d89087 0x210c42f89d70442) (w 0xb12421c7c513a2 0x9fc42187d50c4a 0x1eb2146c28d032e 0x218a162c27f04de)) (q (w 0x1a42421c44d053e 0xa3416246918d26 0x1284452428d832e 0x20e20cbc197051a) (w 0x7c0a1428d91d6 0x174355897e803f 0x97430b885d091a 0x1924432405d8b92))) (q (q (w 0x1926110823f1392 0x65a146c5c90519 0x172441c419784fe 0x65c4a846ab85ca) (w 0x8844e38920832f 0x22964a3861490bf 0x12424a8c3430821 0xb74192449187d2)) (q (w 0x9fc0cb497f8316 0x16641f486cc832f 0x274e27887a6932b 0x7441708325041e) (w 0x1e5c31782b70552 0x1e9413f84a111de 0x132a4ebc19704f2 0x11dc4ecc50d067e)))) (q (q (q (w 0x244c26184c10856 0x1e8c21383df098a 0x23bc27884ef0f4e 0x9e43cd827f0942) (w 0x3b412f4913832e 0x83c0e8822705de 0x244a177c1d905ca 0x274a489c3f913ae)) (q (w 0x1e5c48989d78c62 0x244e13c819704fe 0xd0c0ef897d06e9 0x1e8c1ef84c5122a) (w 0x108c27884ef0f4e 0x9e40cb89130f3a 0xadc15481d09227 0x181c1a689b492fb))) (q (q (w 0x1abc372847b082e 0x109c1ef86db0982 0x17ac3d387a30db2 0x174c22684f109de) (w 0xa9c397897d0f52 0x1284477879704b2 0x65c13c87a504fe 0x15ec2bb85b7052e)) (q (w 0xfa448985970afe 0x9fc13c879713ae 0xf6c02e46d9832e 0x7641778901043e) (w 0xc9412f885d0072 0xad430b89b104b2 0x15e42bb862905ca 0x16ac3ce405d8afe))))) (q (q (q (q (w 0x244c02e87ab0db2 0x9fc25088ef0f2e 0x65c13c87a50f36 0x1760cb82790f3e) (w 0x23bc3cb899b13a5 0x9e43d2827f0942 0x1e5c4eb805d032e 0x1760cb827904fe)) (q (w 0x1b3215ac4ef0f45 0xb1a177c5a30152 0x259a163c1c50396 0x18521edc97d03e2) (w 0xfa437146d98b1a 0x21762d089968dc7 0x240613c826f0f29 0x1c4202ec19700ba))) (q (q (w 0x174489c2790506 0x174c327405d832e 0x185c2968946832f 0xb54456464f8c36) (w 0x3ac44648ad832e 0x1a9c4cd49978442 0x85419343d187a2 0x162426946a7855e)) (q (w 0x13ec2fd49b58bf2 0xc8411f82450b1a 0x160430d42458566 0x121c41d46198c32) (w 0x13561de84d48c37 0x14f22f2c5010bc9 0xccc1ac453d89fa 0xfde19a83f686b3)))) (q (q (q (w 0x146a29dc4fd0a75 0x13f44bc451b89f6 0x180e05e860292f3 0xcea284c4f50a11) (w 0xcb41a7433b8656 0x148e27b8522869f 0x255a48ac5ab1229 0x16ac4b649578b4a)) (q (w 0x1d062d7874092db 0x22a24e9c5b30c11 0x16fc48648a98b7e 0x258e06f8962921b) (w 0x1b324dac5a51369 0x16f40cb46cd8b3e 0x1ace15d86b2832f 0x216230dc5bd0c35))) (q (q (w 0x172c49b48598b7e 0x14560e48514926f 0x92a4cec1891339 0x11244c2424b8b7e) (w 0x248e2d48922930b 0x22b218cc31907b5 0x16cc2e743db8b7a 0x7fe0c481fe915b)) (q (w 0x1ac24a7c5cb129d 0x191400046b18b4a 0x18f631e80008c8b 0x70a000c6430001) (w 0x199c0e146438cca 0x199634d83788387 0xde2333c69f06f1 0x1adc21443798d42)))))) (q (q (q (q (q (w 0x1a4c33144298db6 0x195634986548cc7 0x1992321c6d30c85 0x1b5431e46658da6) (w 0x70e36a81c28c7b 0x2340c6cf0d01 0x1ae432240018d92 0x199e35c86668c8b)) (q (w 0x3a349c7e9001d 0xcd400743838706 0xcc6198800e866b 0x3a34dc76b001d) (w 0xccc00743298652 0xcde19b800e8667 0x3a1bec37d001d 0x1e0400743898712))) (q (q (w 0x1a863ec800e8d3f 0x3a35bc7c5001d 0x1fd400746b98fe2 0x1b3e3f6800e8d93) (w 0x3a369c7dd001d 0x1f9400746d58f62 0x1c6638c800e8db7 0x3a3b5c7e1001d)) (q (w 0x1cdc00747818f36 0x36006838c801f 0xe32003c0070719 0x16a4359400b8016) (w 0x1ace49b825a871b 0x1ac218cc30d0631 0x39c35b46b18c46 0x1344e5473781da)))) (q (q (q (w 0x1ec61a183748f37 0xd1c1ba47c587be 0xcc23eec3df0fb3 0x9323f0c0ed01ce) (w 0x1392167c2cf01be 0x194412647e58b96 0x23ac46c47e98dd6 0x2cc061869e8fdb)) (q (w 0x1fd62db883e8fe3 0x236607680e70d3d 0x1e0249bc859107d 0xc924ebc0ed01ce) (w 0xc664be831905d2 0xc8410682131351 0xb8419249a9864e 0x26a44be820d13b7))) (q (q (w 0xc6618c832093bb 0x23724efc0210479 0x23762ff85fd03ba 0x9d6326857104e9) (w 0x742326c5d90c2d 0x3f24f0c213041a 0x220425249e3813e 0x100604c840093cb)) (q (w 0x1d3223ec47d0949 0x1d824f3c7c105d6 0x279e4f382e305ca 0x223c430884107fd) (w 0x27a625286bd0d76 0x17f24f5c5730499 0x10f423e49ed8bba 0xe74109806888fb))))) (q (q (q (q (w 0x26e04d8644873b 0x1c005800d0d6d 0x1c00586c893df 0x12c36149f19056) (w 0x27ce171831c8d87 0x18ca4fac6850545 0x27de193831d05ca 0x27e6020834506e9)) (q (w 0xff2434c5af10d1 0x229a4fdc32f0656 0x199435149fd8c46 0x88411f43c7878e) (w 0xc7c157864e8ccb 0x1d12351c62705ca 0x19924ffc2b30562 0x1572500c5a90566))) (q (q (w 0xacc4a64a038a4a 0x18b43de4a058b52 0x17f2503c7bf0f5a 0x181a504c2430b1a) (w 0x1f4227cc4f909ee 0x20ba505c61f0c46 0x282e50587d50c5a 0x20b43e986271061)) (q (w 0x16a45044a0b9416 0x283629286189413 0x181a507c5af1001 0xea624184a90752) (w 0x1872241c0250661 0x16a45074a118a4a 0x27be3e789ee941f 0x284e3de82190ded)))) (q (q (q (w 0x28563838219105d 0x285e208839908e9 0x2866377846b0e09 0x21ee2d4861f10f5) (w 0x138250dc6cb0a45 0x6c42704a1d8a4a 0x8543274a1f8a52 0x189c2e482e50d46)) (q (w 0x1c00586d28d47 0x1872510c809001a 0x2e44a84a238b12 0xcf41b64a258b5e) (w 0x257e4af80fc867b 0x182e30685690c15 0x15c4454460d90c2 0x289e33b8861049a))) (q (q (w 0x28a631382df0c9d 0x85410782df1149 0x32433248a58c4e 0x28b62d78a2b8562) (w 0x149445285250d51 0x21e449d4a2f8c4e 0x28c62ee85fa90f3 0xc224f2c9e51075)) (q (w 0x144c2fd495f92be 0x249a519c1d11242 0x28de2428a358ba6 0x92251cc00b0905) (w 0x27c2124c0fb1096 0x1aea425c82b001a 0x2264252460d8c1a 0x27c60f1894c9133))))))) (q (q (q (q (q (q (w 0x7fc35681fb0a85 0x7420ffc189133a 0x18624cec215041e 0xabc2a182df0a66) (w 0x3f413184a89477 0x1d4c0ff86fa84c7 0x2c3674a3d8ffa 0x289a51fc825001a)) (q (w 0x2e41994a278b7e 0x290e36284aa9483 0xdaa513c2d1144d 0xc2200dc3730036) (w 0x289e1688a270d12 0xffa522c0b90821 0x8fa523c4a51122 0x1b0425249df93be))) (q (q (w 0x129444086069493 0x144423384149103 0x267e179899e882b 0x1f5a204c4090485) (w 0x81c1854a4b93f6 0x293628185ec840f 0x1b8a527c5b50b9d 0x151c2514a518b36)) (q (w 0x294e36e86bf0bda 0x11ca52ac481124d 0x1d22239c47906fe 0x10944a844798902) (w 0x3142c2857714af 0x296e240878494b3 0x29761f48a590f05 0xa5c3c888630509)))) (q (q (q (w 0x191411f850b0d06 0xce400980990996 0x1dfc3b183fd07fe 0x8b42c385830aee) (w 0x1cb405e88e88c8b 0x191422184450f22 0x296427587830f1e 0x37444e85b10b9e)) (q (w 0x172c3c48a5d01b6 0x35438780df0ef6 0x1e0c45f8a568c8b 0x35438786450b36) (w 0x1a0e11685850aee 0x224000865b01c5 0x1e0c1fe83ff0026 0x1dfc3b180f714b2))) (q (q (w 0x20c00a80688003 0x7e403b40158102 0xe142458151029e 0x7e401980788cb7) (w 0x4f403440338776 0x20c0ed801d0742 0x46c08c803300fe 0xf8402a84c10986)) (q (w 0xecc1ac401d884e 0x1a6026869e8067 0x4f608a81190162 0x8842d4898911b2) (w 0x76e13b88330ef2 0x74428582930bf5 0xc9c0f7838d043e 0xe362d2878d0566))))) (q (q (q (q (w 0x75c2fd85890999 0x25f40e883270a32 0x99c3bd82e105b6 0x742d2838d0ef2) (w 0x1e340ed877d0c5e 0x2bc034401d884e 0x244446c81150232 0x1e0c42e878480d3)) (q (w 0x45408c804d0fe2 0x1e0a1c6c0690e5a 0x1e1408d885d0186 0x1cb41c688d900a6) (w 0x1df4172879300d2 0xb2c13382770ef6 0x14c060811a871b 0x133209ec13d0743))) (q (q (w 0x7740eb88db0b5a 0x18a416f82af064e 0x1e1437184870f26 0x22fc05e872d089a) (w 0x3442cc878d0132 0x4f446c877b0b72 0x217621387790742 0x18a416f82af0dad)) (q (w 0x1b5c25a87928daf 0x24c51287850f06 0x217408d804d0d3e 0x23643bd88330efa) (w 0xe343bc83a1027a 0x109c3c6801d0f22 0x16a4122401d8e92 0x1e221c6c62f048b)))) (q (q (q (w 0x7b43c784eb137a 0x150c15281f1133a 0x1e4c3148321064a 0x1e0c1c68791096a) (w 0x1df43c28779144a 0x1dec419809304ce 0x14c02688d90d3e 0x109c3c681150236)) (q (w 0x150a36bc01d0e92 0x1864190832503e2 0x29443c9847b0c52 0x16e43be8785096a) (w 0x1cb43bd8833089a 0x4f405e88d901a2 0x1e343bc88bf0742 0x26400e8749084e))) (q (q (w 0x13741b8485d8dae 0x236430a89930046 0x1fb42e489b10202 0x113437144dd8f1a) (w 0x30c3c28783090e 0x166404c80d111b2 0x1340dc48db8b66 0x236c08c825b0d66)) (q (w 0xa3c14584dd0f26 0xc9416381d903a2 0x1cb42f3878d0642 0xb1c487428b80d2) (w 0x8a412f85cb0372 0x46412d804d0d3e 0x18a43c988db1332 0x1df4034872d0516)))))) (q (q (q (q (q (w 0x8b413382770ef6 0x1d2421385e710ba 0x261a145c6d7003a 0xb1e27587890b96) (w 0x1dea26ec5c912cd 0x1de43c78267058e 0xacc4ce81ed03e2 0xc8419282a912fa)) (q (w 0x1e440ed877d0c5e 0x109c3c6801d0516 0x5441dd82c0803b 0x1df4171814d04b6) (w 0x1de434f8277011a 0x46409e804d00aa 0x76e0758999022a 0x4f407280e90d3d))) (q (q (w 0x1dec13387790742 0x76213801d03b6 0x236209ec3df06e9 0x3fc145c2211382) (w 0x1e2427588ae8583 0x30434f8669036a 0x9844a981090162 0x8843c685c90fda)) (q (w 0x109c3bc82c10b5a 0x1e0c21c8874858f 0x16143c2884310c6 0x210c3c243bb853e) (w 0x1e4c1dd8649117e 0x1df43c68599058e 0x1d240c8872d0332 0xb042d68427030e)))) (q (q (q (w 0x13241ba42c78ef2 0xeee2fe8601096e 0x19a41dd84b306e5 0xbf44a6869f0526) (w 0x219408480b10182 0x1e3432489c904be 0x1de416085ad0442 0x61c30282c70f22)) (q (w 0x17ea17ec199084e 0x13ac3c7850b0c56 0x1e3c0fd88f086e7 0x1a7c0d784eb04b6) (w 0xeee3bc80b10182 0x142c25bc62b0bf1 0x4a422884eb0f1e 0x14c026869f012e))) (q (q (w 0x248415583bb022e 0x16142e5878906e6 0x6443c682fd0b02 0x16b41108427030e) (w 0xb1c3c887790582 0x217c4f885fa812f 0x1e4c31087ed0bb2 0xb041638791012e)) (q (w 0x9dc3bc82210b5a 0x740cc877d1066 0xbc34f401d8f1a 0x4a622e840c812f) (w 0xc62160c50b0bf1 0x276a163c2e50b92 0x266c154897d133a 0xc66419877c85fb))))) (q (q (q (q (w 0x236212bc5cb04ad 0x1dea1b9c2211312 0x149445243bb84ce 0x8a404b46d78b8e) (w 0x1fb600c896c812f 0x462421c2770ef9 0x1dec46c885d809a 0x218e06187f104ce)) (q (w 0x99c3bd805311b1 0x218e43181150236 0x2196130802f022d 0x21fc20d48a591b2) (w 0xc3c2fe48af894a 0x10e4224825f0f22 0x1b0420d84a501a2 0x17ea46dc1571266))) (q (q (w 0x186c3c889118a32 0xb6c17281d10f26 0x23cc165830f03e6 0x162c2c2878d04be) (w 0x25ca30dc5930afa 0x3fc46c88af0872 0x186a479c15701a2 0x97c18b88db0dd2)) (q (w 0x16140c7872d11e6 0xf9c2c9857d0b16 0x1d243c284810b6e 0x15344fe461b830a) (w 0x259c296897d063e 0x12142e989848a9b 0xdc401e825a91b7 0x104408480ff0fe2)))) (q (q (q (w 0x186c084c5ab0686 0x23ce49286e48fe3 0x1124150883b0ba6 0x1e3c289855e9327) (w 0x24424dec3c1078a 0x1aec43086090ba2 0x16cc4c98791094e 0x14642ff44a78b3a)) (q (w 0x169c4de84a70872 0x16cc24289930f22 0xb6c17281d10f26 0xb2c187831305c2) (w 0x6143a4878d0fe2 0x63c39681950de6 0x9dc3be82670ef6 0x1e1c43181570b3a))) (q (q (w 0xc5c084430f803a 0x1df43bd861b061e 0x1e1c431827704ce 0x15bc4c24109803a) (w 0x614396874905de 0x15bc493430f831e 0x223c2d182ef0542 0xbbe22184a50d7a)) (q (w 0xbbc18bc0690e59 0x129435e888f061e 0x296c3a442ef8886 0xc3a253c185061f) (w 0x1e1c17784a703b6 0x76e0848783003a 0x1e344ba8623058d 0x188c4b344a7894e))))))))) (q (q (q (q (q (q (q (q (w 0x1fc61f487848c37 0x18ec35e888f1272 0x1e1c253818f0e5a 0xf14450831690c7) (w 0xbf631682fc9143 0x218c3c288a10f1e 0x1e1c3c681db0f22 0x76e0848783003a)) (q (w 0x264068844514a1 0x1a408d81190e5a 0x1e142db84a700aa 0x266404b4069832a) (w 0x3ac446888b0232 0xbbc4ba84810e92 0x6543c280690f22 0x743c381db0de6))) (q (q (w 0x46a034c1090f06 0x1cb437980bb009e 0x3ac3a4815d02ca 0x53204bc15711b2) (w 0x1d2437981b900de 0x97c0ae816f0b96 0x2bc046808f0e5a 0x266412d802f0d3e)) (q (w 0x55c04b8119022a 0x1a600e878700d2 0x25d41f485bd115d 0x76e3c980d10f0a) (w 0x168c493823113d1 0x1a7a118c5d30886 0xbbe3798049015e 0x59408c81151332)))) (q (q (q (w 0x8c43968157012e 0x1d2424282cb11b6 0x1e1c084878305c6 0x1a41728793003a) (w 0x594177872c8463 0x111418b42ef82ba 0x266404c82ef13d2 0xbbe2428119022a)) (q (w 0x1cb4054844513d1 0xc5e2d18157031e 0x1cb403180bb0285 0x25c0ed8439088a) (w 0x25f418b82ef11b2 0x1d2424282310f22 0xb9417181d10f26 0x1a416582e105b6))) (q (q (w 0x168c00e87870f1a 0x18e42181090f06 0xeea034c04d0669 0x16b4301406380c6) (w 0x26cc34f82250177 0x23f41588115005a 0x22ba084c0bd031e 0x1d241f485b70902)) (q (w 0x34407580970f0a 0xb44d9869e83b7 0x2f414588328463 0x18c3bc81090efa) (w 0x110c51b87928517 0x8fc3c8828d052e 0x166c11088e912a6 0x4540bd87491066))))) (q (q (q (q (w 0x1e1c3c681790516 0x1df405e8783003a 0x18c3bc85ad0212 0x4541b988328517) (w 0x16b414586f3031a 0x1de405e81090efa 0x13c34f418d80c6 0x45408d80e501d2)) (q (w 0x3a408c428b8306 0x1a7a024c0490306 0x12414580c10162 0x67c02781168093) (w 0x25d2027c9990182 0x20ec3c8428b932e 0x1aec04c88611246 0xb2c145863b13d2))) (q (q (w 0x1e3412f82611392 0x11140ed82210b36 0xa2e4cb87930b66 0x1af4014888f0001) (w 0xfa431d8897115e 0x166c222878512ea 0x265c3c985b3028a 0x2644ba89e88003)) (q (w 0xa2c1658003114a 0x265c3c9800104be 0x11140ed82210b36 0xa2e3f883fe8003) (w 0x67a177c8a50132 0x2c408a811700aa 0x1af444782ef0d3e 0x166c0b88a5b0c76)))) (q (q (q (w 0x76c02787490442 0xc043c3872d088a 0x1afc34188ae809f 0x1e4c3c2863b07d2) (w 0x173402785c914b6 0x20cc13580010e92 0x1e0c22280630ef2 0x1cb400e878702e2)) (q (w 0x7c410f4001831a 0xb7c0ca831f0c32 0x1e3428c850b0d62 0x188c2d482b313fa) (w 0x21f41cf84710856 0x13e2d482b313fa 0x76e35382df0641 0x5bc3a480490de5))) (q (q (w 0x12043fa404982ba 0x394177c7490f0a 0x37c3fa431781a2 0x1d2452d878506e7) (w 0x1aac08a877b030a 0x29321ddc69f062e 0x164411d84cd052e 0x11c62d689c10352)) (q (w 0x1e0c2cd872d088a 0x1df43c3804f0f22 0x63403187790002 0x129e35e884f003a) (w 0xbbe06880e905dd 0xbbc2d1c04d022d 0x1aec42484a70776 0x1de43c180010efa)))))) (q (q (q (q (q (w 0xeee00e878700c6 0x264253c9950f09 0x1cb435e888f0776 0x1df402787910f06) (w 0x18c3bc818d0002 0x21bc18743bb803a 0x1a0e17785cd809a 0x296c08a81850e91)) (q (w 0x14c08b47f18162 0x210e3f8869f0182 0x1a7c1e081050fb1 0x12ac3418843062e) (w 0x1241dd863b088a 0x18c3bc818d0e5a 0x1e1c3c180010efa 0xc5c34f83a1003a))) (q (q (w 0xeec31d86831086 0x1e0c0c6872d0092 0x18c3bc80010efa 0x11c2082c01d0f0e) (w 0x39418743178182 0x1a7c074830e8743 0x166c22283170742 0xeec31d804f0f22)) (q (w 0x63439680490f06 0x18c3bc80010efa 0x1abc427801d0f0e 0x1734421404f820a) (w 0x1df41dd863b009e 0x63439680490002 0x743c380630ef2 0x6144cc404f8f06)))) (q (q (q (w 0x12143f887490d3e 0xacc49d8790820b 0x26cc08b430f852e 0x20e43bd43178182) (w 0x1e4441d884d0596 0x6142bb85a90e92 0x2c41128115047e 0x218418783170d3e)) (q (w 0x18ec35e86bb109e 0x166c0248445020a 0x223c14541058b66 0x2642cd863b0d7a) (w 0x111402481050b46 0x22ba082c79312ea 0x3443c2897507d2 0x13c3c985b3020a))) (q (q (w 0x43be8783088a 0x1de40c6872d0092 0x600e878700c6 0x16bc062858512a1) (w 0x12603187790002 0x13e1f38439115d 0x1e144ba8741081a 0x34446c85b3004a)) (q (w 0x271c4e482410f26 0x1cb40b888330442 0xacc15e89210efa 0x31400e87870f1a) (w 0x1de400085af0092 0x13243a0410580c6 0x8ec2c685930bf6 0x16bc0628105047e))))) (q (q (q (q (w 0x41603187790002 0x164c0c6c3430e81 0x42d780c5047e 0x20ca145c0630ef2) (w 0xc5e0128483114a 0x10342c983f30482 0xacc2fa877d10ea 0x31402481050516)) (q (w 0x18c3bc80010b5e 0x10342db804e820b 0x943c284810e82 0x34404b88d90e92) (w 0x254c31a828d132e 0x1e3418c82210482 0x16bc062801d0f0e 0x41403187790002))) (q (q (w 0x46c016869e809f 0x8fc18d81151312 0x16bc062859307e6 0x18c0c68778812f) (w 0x189c3c9418d8002 0x454016811a8633 0x13c04b818c8637 0x13e03187790002)) (q (w 0x25e493856f115d 0xeee3be89971065 0x11ec2408a3b0e92 0x13c00e87870f1a) (w 0x1df2027c0630ef2 0xfcc0848241062e 0x21d4206872d0b26 0x743c384390892)))) (q (q (q (w 0x1240828791018a 0x18c3bc80010b5e 0x55c23c88ae8093 0x45c08d80d101d2) (w 0xd641b64109809a 0xdec1ca8975009e 0x4ec0688475115e 0x644c4811702ae)) (q (w 0xd0c20681090d3e 0xfcc12087850b6e 0x6342c983e707e2 0x16bc08280490516) (w 0x18c3bc8001018a 0x146a000c01d0f0e 0x20f401384d30746 0x14c2d681a9068e))) (q (q (w 0x20cc3be82b3055e 0x1e142408749132e 0x9e00e878712ea 0x9c107862711ad) (w 0x20cc3be878d0a86 0x1e142408749132e 0x9e00e878712ea 0x9c024c1a90475)) (q (w 0x16b40d488e0804f 0x1abc44783fd0672 0xfa42cd85b70836 0x1e0c08880d1004e) (w 0x14c0008785084a 0xa141b98748804f 0x1e0c07b8301030a 0x13e0008785084a))))))) (q (q (q (q (q (q (w 0x20cc031c2211381 0x18f433f804f0efa 0x223c42483ff0112 0x225c35e86bb0052) (w 0x1dfc3b188af094a 0x10943c183e90b36 0x411687850b6e 0x55c008801d0f0e)) (q (w 0x6141dd4011804e 0x444ba84810e92 0x1e1400e8787004e 0x1cb415e80488023) (w 0x4422184450f22 0x10943c1801d0f0e 0x13ac3c440118002 0xe401d84e5004f))) (q (q (w 0x18b402681110f1e 0x1df42fe869f031e 0x161c2c68591044a 0x23a415e823f1066) (w 0x11143c8872d0b52 0x10943c184390886 0x4400e87870002 0xce41e0836e8093)) (q (w 0x223c35d83fd0946 0x1d2435788490902 0x444074803b05de 0x13e1f4859b009a) (w 0xc3c3c7831903fd 0x213c52987490de6 0x1abc48c815d02de 0x166c3c6841b115e)))) (q (q (q (w 0x1e4414b85b707d2 0x1a5419d41058566 0x29c1c881098c72 0x213c32583ff0bda) (w 0x5bc25286bd111e 0x38408880550de6 0x1dfc3b1810501a2 0x1e4414b83e90b36)) (q (w 0x21442f640e18566 0x1e3c28183c5020b 0x340b78627074a 0x49437980650c32) (w 0xda402a84d500ea 0x4440a9815106ce 0x12041d082df0e92 0x11cc070847b12ea))) (q (q (w 0xacc2a1872d0f22 0x8fc3018953052e 0x21c2cd878d0b5a 0x1e14027869f044a) (w 0x1dec3c384250f06 0x4400e80010092 0xa5c164872c80cb 0x28043c886650c06)) (q (w 0x1542e986f30b5a 0x4443c8879312ea 0x1940738a010d56 0x166c027869f044a) (w 0x43c284250f06 0x124008801d0f0e 0xffc009863c80cb 0xa14447867f07fa))))) (q (q (q (q (w 0x37c06d80dd0d7a 0x1d2424088af094a 0xc040328157030a 0x166c07b877f0ec6) (w 0x16dc212878307d2 0x1e1c000822d0f0a 0xd3a032c049003a 0x1e3c275833b06ee)) (q (w 0x514097819f07c6 0x195c34a80e3015a 0x18e41b786590d2e 0xce400980890c7a) (w 0xa444783fd07fe 0x129444b86bd069a 0x1e1c3bf8763115e 0x55c2db83e90b36))) (q (q (w 0x12044cb874881b7 0x36a070c78512ea 0x10943c180f7021e 0x16b44a940db8f0a) (w 0x43e110878d051a 0x19143c885a90c91 0x38c0878793032e 0xffc009863d0cb2)) (q (w 0xa4447886107fa 0x225c35e86bb0d7e 0x1bcc0bc88af094a 0x44434f8055010e) (w 0x236407080db009e 0x1943be883304d6 0x1d8c3c680110092 0xfa42cd80f70efe)))) (q (q (q (w 0x1e142db84250f06 0x743c38001045a 0x5c407084a48023 0xffc44786bd1066) (w 0x1e1c05e872d088a 0x1e141f4859b003a 0x4404c84250f06 0xe7403f40498002)) (q (w 0x1d241b7806b0106 0x5bc0ae83c10de6 0x105c25284a3069a 0xf143c740658e5a) (w 0x5bc19084ab0c4e 0x1ac03986f30a86 0x12043a482eb02a6 0x1df4032847b12ea))) (q (q (w 0x223c42486bd0092 0x1a7c22283ff0d4a 0x30405e80b10e5a 0x2640858103021a) (w 0x743c3878d0022 0x10943c183e90b36 0x4600087850b6e 0x79c0ef836509a5)) (q (w 0x16c02989f7010a 0x149426a86230426 0x185c0e8869f0372 0x8a401a81f50c3a) (w 0x16342bf8591044e 0x3ac446888b02a6 0x279c2e48749030a 0x11ec23f89750902)))))) (q (q (q (q (q (w 0x1dec3c287870f1a 0x7d42e581b88093 0x96c0a6825f00b7 0x1cb40ae874905c6) (w 0x1a7c057808d011e 0x13ac4ce878e80d7 0xa9c3c4811f063a 0xd40d781b51166)) (q (w 0x1ce3c682e304b6 0x36e3c484eb0f1d 0xfc04181b50432 0x278402f8084807f) (w 0x1b412d82db03a2 0x594379803f006a 0x1ac03280730e92 0xd341e0836f0046))) (q (q (w 0x1af420b84a50946 0xffc352888f1092 0x1e3404c8103021a 0x10943c183e90b36) (w 0xd3a01fc7850b6e 0x18f430586970756 0xa435d80ab10c2 0x259445784a513d2)) (q (w 0xb943a4879302ca 0x172c12f82cb05c6 0xfa43bf876309ae 0x15dc2c184d080bf) (w 0x71417081ab04be 0x19634f82290372 0x1aec43084d90c15 0x1d240b284a5112e)))) (q (q (q (w 0x26c416582e30f26 0x17c3c4806504b6 0x8a41b380550de6 0x236434f8111010e) (w 0x1de42db83e90b36 0x1e0c3c2803f009e 0xedc03c405f884a 0x1fc042836f041a)) (q (w 0x128c02c83390782 0x1aec39686f307fa 0x21240548165111e 0x294445787490d5e) (w 0x44406880eb0836 0xfc027805f00a6 0x10943c183e90b36 0xfe3bc87850b6e))) (q (q (w 0x1cb435e888f1271 0xfc0ab818f094a 0x1e141f487870092 0x1dec3bc84250f06) (w 0x1acc28c8600807f 0x13ac12f87890b1a 0x1aec42487f501a2 0x255446c40498f1a)) (q (w 0x2784113825f0206 0x13e0c7831d0f1a 0x163410f81dd0c01 0x3ac12d825f121e) (w 0x12425481650e92 0x1e3c37983c5063a 0x13c2d283210c5a 0x9a024c18f0572))))) (q (q (q (q (w 0x25d4024804f8b96 0xc8431686230f1e 0x12615c818f0f0a 0xeac29085d7118d) (w 0x218420b860b0c12 0x10040a140599092 0x255c26581e10672 0x13ac3c48519098a)) (q (w 0x1dfc3b180590d4a 0x16dc1f4859b0f16 0xbf43c785a503a6 0xb940e8879312ea) (w 0x12416582e105b6 0x1e44396818f0572 0x110c22084450876 0x1df43bd803f0872))) (q (q (w 0x443bc827704ce 0x1e3421287830f0a 0x6000801d0f0e 0x1822008c3f10825) (w 0x16bc11f403f8ac6 0x143c0d384cc8093 0x17e26284cc80b3 0x2712032c5bd1075)) (q (w 0x3c434f406b83f6 0x15bc52a406d81de 0x1d242e088af0aca 0x1ce06880ef0f0a) (w 0x103203fc0b50d3d 0x2e434f40878686 0xa0438740ab8196 0x9ec3bc40b58002)))) (q (q (q (w 0x7744f0821e81c3 0x1e3430d831f03e2 0x42e138877a81c7 0x9c43bc8a2d0ef5) (w 0x43e000870f04f6 0x6c429986d91361 0x1e0c087872c823f 0x6e209dc4430892)) (q (w 0x1cc3c4418d8072 0xa5c2a1869f0362 0x1cb433289c102da 0x16b43c6810f0156) (w 0x1de4138877b0442 0xe4000870f04f6 0x1ce05a877d0276 0x28c35e888f094d))) (q (q (w 0x4387816d0c76 0x19944ef807e821f 0x1e0c087872d0562 0x8844d8803900e6) (w 0x1de43bd85ad0d56 0x4387827b04e2 0x49a039c0b50efa 0xa5404581390856)) (q (w 0x19342a680e30292 0x8841638a0113fa 0x21f417285c90d56 0x1de43bd85a90566) (w 0x188c2ec827b04e2 0x1c3c3c680730f22 0x1ce05a877d0002 0x97404580390d3d)))))))) (q (q (q (q (q (q (q (w 0x38e027807f84be 0x277c05a877d1402 0x9c43bd82210b52 0x4387827b0ef2) (w 0x4e649784a4821f 0x17fc2fd84390ba2 0x1d240e8816103c6 0xb2c17182e105b6)) (q (w 0x268c3c7419f8f1a 0x67c03f810f0b02 0x280403987930b66 0x277c05a877d140a) (w 0x9c43bd82210b52 0x4387827b0ef2 0x67e11080e2821f 0x26aa0e9c1a703a1))) (q (q (w 0x1e3c0cf81dd85c2 0x28144ef810f0c5a 0x1df43c685a91402 0x9c43bd8221016a) (w 0x4387827b0ef2 0x1ba40b08a48821f 0xb2c171883b0e92 0x1bcc10c878e833f)) (q (w 0x55c0ba8547063a 0x1b042f484a50946 0x174c37286e9109e 0x1e4409d819f0b32) (w 0x16cc138877b021e 0x2d43be80730f26 0x18ca0f0c0010e1e 0xc8418e86f30432)))) (q (q (q (w 0x67c250815702ea 0x1dec08787910276 0x1cc3c985b304e2 0x438780b50efa) (w 0x15041e1850883e3 0x2640a381368427 0x16b41c9866500fa 0x86437982130a12)) (q (w 0x9c43bd827b0ef2 0x15043c780010e1e 0x15641f1819c80fb 0x1e3c105807d063a) (w 0xa8c2a08145025e 0x1a1c34286c705b2 0x190c33186550cde 0x75414386c50386))) (q (q (w 0x214c49384a50a06 0x181c0f5851d03e2 0x4ec0cf81e11076 0x43c3c885d30b32) (w 0x1df4250878b0ec6 0x1e4c2d9827b016a 0x1c3c138877b00e6 0x5b4493407d8002)) (q (w 0x1cb42e985990276 0xa5c15982b10f22 0x1c3c13d877900fa 0x1e4c05a877d0002) (w 0x16f4371407380e6 0x2d6140877c80fb 0x186430b806b128d 0x2d4387410f91d6))))) (q (q (q (q (w 0x278418e41378002 0x12143a4413b8312 0x51617282e30f26 0x1c3c13d85ad0ef1) (w 0x6c401341478002 0x1a8c3c7878d0a86 0x1cc4ba89b108f6 0x9c43bd8221026e)) (q (w 0x4387827b0ef2 0x277c03f8664804f 0x9c0a3819f8442 0x1dec0a289750b92) (w 0x4dc13d82710ef2 0x9e000870f00e6 0x1e0c22680a30dc5 0x3cc2c5808b081e))) (q (q (w 0x12bc30a85b50f0a 0x6bc3c4818b08f6 0x96408780d100d6 0x1aac2e489b1023e) (w 0x9c3c386290962 0xac439682af0b5a 0x88415987910b32 0x1c3c138877b05c2)) (q (w 0x1ce3c685430002 0xac439680a3094d 0x1b7444e80010e1e 0x1cc3c985d30bd6) (w 0xa5c15987910b32 0x13ac48d878e821f 0x9740d881ed0f12 0x1dec013878700d6)))) (q (q (q (w 0x4de000870f04e2 0x10844a882391229 0x1e0c09b85830b0a 0x16b40138787021e) (w 0x9c43bd82e10442 0x1e342a180010e1e 0x10841a1840a821f 0x9c3c38585028b)) (q (w 0x11343c184390b5a 0x1cb41598791021e 0x1084043410f8562 0x8840878136828f) (w 0x1c3c138877b05c2 0x43e3c685430002 0x8840a380cb01c5 0x438782710ef6))) (q (q (w 0x19e2071c0270f0e 0x13ac3c484c50686 0x1e1c3c680e308b6 0x1e12071c78f004e) (w 0x18c407187830922 0x16b40138787021e 0x1e44158872d052e 0x9c43bd82e10566)) (q (w 0x1e342a180010e1e 0xc42039c0730f26 0xb840e940e385b6 0x13e027819e821f) (w 0x1dec318878f05b6 0x1c3c013878704e2 0x4de2d680730002 0x1dec318804f0f1d)))))) (q (q (q (q (q (w 0x1c3c013878704e2 0x43c03985ad0002 0x9c43bd894d026e 0x4387878d009f) (w 0x772087c0730b5a 0x1cc2d6894d0f1a 0x74e0f681b8826f 0x2404581e184b6)) (q (w 0xc7c2e58193019e 0x277c09b819f0642 0x1e1c00082210cca 0x43c03985ad004e) (w 0x43e000870f0216 0xc9c08580e31299 0x4387878d0642 0x1c3a071c0730b5a))) (q (q (w 0x2532085c0010216 0x16b43c6810b03ba 0x8c412d410b80e6 0xd4c0e8836d0ce6) (w 0x12cc093800b052a 0x10841a1844f08b6 0x2e42c08585028a 0x19940cf81d70156)) (q (w 0x9c43bd8221129a 0x16b4000870f0f1a 0x38c0c58193021e 0x42c18f80270f0e) (w 0x16b4039804f00e6 0x9e000870f0f1a 0x382027c19b13b9 0x2d4000870f004e)))) (q (q (q (w 0x22b2000c0010e1e 0xf7c26040278b32 0x2d606c841c80e7 0x16dc070c2710b9d) (w 0x166c13d85ce81c7 0x43e14180008217 0x27ea093c4c50b29 0x186209bc4430b3e)) (q (w 0x16e42e7419b8a5a 0x12040ae88ae833f 0x1eba0f8c0df03bb 0x16e441a420b9172) (w 0x382118c2710427 0x31c4b942598b72 0xa2e2dc887084ef 0x1f5a146c4f10efd))) (q (q (w 0xd0c20942a3906a 0xb1e135819e854f 0xb1a164c1450fad 0xc3e3e182ef8b32) (w 0x1cd414f844d10f1 0x284218bc1570322 0xd4426f43198b8e 0xd9e2e385310677)) (q (w 0x14943094369898a 0xfc2e743918b8e 0x24ac23f89330dd2 0x1fba01fc32f065a) (w 0x9ac2e7439390e2 0x14ac2468618873b 0x3400383288743 0x84a1d2c3cf0747))))) (q (q (q (q (w 0xe743e1421384d6 0x11743eb439d8b72 0xeee2cc859b0fde 0x225a1e1c4f10fd5) (w 0x22e43cc43c58902 0x10060f181aa87cf 0x292a21dc2b90bfd 0xae42fe4441888a)) (q (w 0xe961ec83a488e3 0x1eba23cc0991105 0x13242094491833e 0x96612c87ae894f) (w 0x12be29584950c31 0x12c62d3846b0c01 0x16942ec82b70bf5 0x131448a44b38a32))) (q (q (w 0x135628587ea8993 0x2422284c2310e2d 0x285c20745418306 0xe963f383a48a8f) (w 0x132a2a6c45b0819 0x16ac4a845a38686 0x1736455824c8b83 0x38a2ebc2dd0639)) (q (w 0x8c43eb40e38b36 0x1f5c08587988463 0xdc2085c5a70b52 0x169416045e986aa) (w 0x1ebc21082308583 0x8c421387168463 0x1ebc0cc839c8463 0x314043439d8b36)))) (q (q (q (w 0x8c41ce87d7010f 0xfcc01883348beb 0x51448a801906d6 0xa8c1ef87c50686) (w 0x17d438b82710b72 0xa8e2d687af0462 0x16e4261862b0725 0xe9600583a48727)) (q (w 0x18ac28585f90bb6 0xf641e788710fde 0x16e43f382710726 0xf641e783a48beb) (w 0x142c2fc84c30bb6 0x1f5a31ac7e70c56 0x1fcc3a78875096a 0x122424584310fb6))) (q (q (w 0x12f41ec83cf074a 0xc3a1d2c7e70986 0x18d43f783a50c62 0xa8c2d685f50e2e) (w 0x130a151c2310f5e 0x163c43a87d7073a 0xc3e151823107be 0x9ac16883170725)) (q (w 0x18c431287c30fe6 0x131c25b87ef061e 0x166c2c485ad0f5e 0x163c11888750fae) (w 0x12ea187c3df0546 0xc41ce83590766 0xf7c187836b06ea 0x8c443a87d7098a))))))) (q (q (q (w 0x1ebc28482a30b1e 0x16b4151858f0592 0x8c41dd819e8463 0x8c63d7877f04de) (w 0x28c2151c00b0745 0x1f9c15142c98a16 0xc3e02987dc8547 0x8c4146c28d0fd5)) (q (w 0xc5e1f985c08463 0x12ea12cc59b04b1 0x16944d14393891e 0x1ebc11883e6873b) (w 0xe8e16883048463 0xe961d783b10c31 0xdaa1ddc35106d5 0x162c2fc43d98686))) (q (q (w 0x12d62c784ca8863 0x255a263c0b30651 0xb4442c450983ae 0x18404245f588fe) (w 0xf2c2ae43dd87ba 0x157c1d885568c6b 0x18f626284ca8c77 0x13bc3f186458686)) (w 0x16643f7850b0efe 0x1ebc13885b90b9e 0xf9c12c87d70b5e 0x12cc28d0f5e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,466984),(3,1053962173398220933),(5,1053962173398220935),(6,1053962173398220947),(7,702641815212294172),(8,9003002020299101733012),(10,515044718053547161499015979150),(13,118761216065669),(14,123705326247976),(15,66497856797758229383905413),(19,8523849784),(25,126458804101254),(31,38387748641262868858650680),(36,959370086871089300),(39,77380587561803585030643857),(44,1099010815397634221),(45,1112489724482805894),(46,15099961385),(47,134156258173092),(49,100617461858437),(50,14093884498192559169598),(52,950343643813716100),(53,1108016912255041711),(54,824246153117728808),(57,9445818456959444779168),(62,314471832295657678928018063380),(63,74355948493304302218018856),(67,990910679572979865),(75,20771581045703950444968154482511970326),(77,1002751380351690879196421210116),(82,4612100396326712680473),(85,959366236432547880),(90,103367511400510442147602457),(93,869294245831483545),(109,16108011560),(112,64878971117593),(113,47834460512281),(130,309520072655047512638869700640),(132,22972136520616394549673988),(133,1139545403818532889),(135,466969),(142,64383048328718116948459667),(143,633902378211953655252885364911),(147,9224480056519031406770),(148,9335065929974743072916),(150,544759509646406076895413289100),(155,1531292599292960835),(156,314473646569853338256736239648),(157,70729281746455554384191633),(158,1085491219751534728),(162,1099002018902221010),(163,123709823819924),(198,126455515504791),(203,14093884498192089227295),(205,9445881516150320775343),(207,7785087031),(209,314474552673922235021151223861),(225,14499618255385133416482),(233,126455716831366),(237,633902378027499725314537726112),(238,292183169117068167445876023318),(240,8486358058452787576966),(248,292183169117068167447486652445),(255,9445786914167115210897),(259,96716463916146683206172689),(261,12214362165),(265,5704785975),(279,9298023808193998979227),(280,15100985411),(282,4612068855185597153309),(285,103366241058964),(290,9445872482560035258516),(292,153521491862174761383691993096),(293,314473645684251975838515740710),(296,4259615216634865394156568640973637368391499810),(297,9445881518350417797303),(298,129204830543913),(299,1040432131183132807),(300,12214362137),(301,104465886920854),(305,240188780329855988082560630792),(314,37782326446705681700921364),(315,990910679572783237),(325,8389066807),(326,1966147),(328,5152281742740121736583994464714894),(332,9408947493956987871391),(337,119860593524803),(339,1098999269653364884),(342,1139539361270186141),(346,126455917215785),(352,1153060609606951132),(353,1135012671898681500),(354,105565330546729),(355,7785160759),(356,9445872510601608528059),(359,767558490878640635589368889375),(366,1053948428495978655),(367,1148546560793501868),(375,8389140535),(379,77078245480485829779841183),(382,9335137997463043367072),(385,38388006895679902000398401),(391,1085491219751182469),(392,1053947328648847525),(395,118761551200403),(396,9408965510005369061566),(397,972865490711117959),(404,80273342496835),(408,108311694327940),(409,109411205955716),(410,116008275722372),(411,124804368744580),(413,1108016365720846543),(414,7969952820926124441736),(423,1468229558850871302),(428,126457663250566),(435,140203236540623),(436,17114652879),(441,12617996332616766644255),(444,15053020595190753755202),(446,112709740839044),(449,113809252466820),(452,120406322233476),(454,9335065917328211574932),(456,9445881521099398504670),(457,68010194893607205894095007),(462,1153060609606951100),(464,9445881516150522241214),(465,96718751334932021089067056),(466,1153061706366836926),(468,945892580172179116144766607392),(477,1040450275138724036),(481,16106676265),(482,292183169117068167448493293599),(483,277330608654923736974124138512),(488,77380144839928223144255648),(492,118761551691974),(493,314474552120375780576875249695),(494,72845344589573134576918664),(507,119860996235410),(512,130304208838788),(516,604181540181999570305777287332),(518,990910679573102740),(522,9445881522748665798861),(524,1540282755446259734),(527,1265563178176659478),(532,126035018123768025208995866),(536,9445872510601273245907),(538,1144037465621381275),(541,9445872506202152771741),(544,102766516609201621493637149),(568,77380587633871626241056925),(569,1135030266232471708),(572,5497553120164879843396),(574,12987079838376621506589),(577,108312969494662),(584,100063343304760),(595,73753219744092348088623252),(599,9445881516149314142367),(600,9335178530960543547549),(601,1153061709319512237),(602,134156258009284),(603,76473782561672966145056988),(611,7859002108065866612803),(612,15503892644),(615,15839297700),(618,139104126632003),(622,9445881522748464283831),(636,1720444884563615838),(644,139103388967085),(650,77380144857956366622785709),(653,1135039063399170220),(657,13503521126143398363182),(668,8855256897381701705751),(669,1144046262788145326),(670,1144045712428351662),(672,7969709596305985274001),(673,1053948428361834670),(675,5111771402567281864138860839272596),(678,8302007727800557535380),(693,232759024105024499357919133704),(698,9076897091781022597271),(721,134156258132181),(736,118761551708308),(742,11437512784544570728470),(747,70729281737441757120168095),(754,1144052860663316666),(756,1040450274332835975),(762,849265253923603832262216835094),(767,1153060608667254972),(769,9002880402216092672153),(773,1720444884026638398),(774,1589840494832894014),(780,1153061708313116862),(781,9408979023553499766974),(794,1153054011731599536),(796,14351864145614343290884),(797,1153054011597381808),(798,134156258173124),(799,14647012050793696116740),(800,14610298719827390726178),(801,14352044302795457003554),(802,134156258173141),(803,15089733908562725355524),(804,5152341179579961632288473840009364),(805,126035128903311658865688636),(806,9445881522749001416894),(807,77380661402831873436532908),(808,3547447),(809,14020097521899197530204),(813,557139212270719285252192338054),(815,3449113),(816,3547417),(818,1098981675453816980),(819,14942340130748496445506),(820,1107994922022486151),(821,14905446625006743552034),(822,15089914065743839068194),(824,3416373),(825,1153027620096827559),(826,84626873593025476285349905),(827,3383607),(828,76171329727822176865321156),(830,5213094309532466471032427897823368),(832,3252537),(840,3547457),(841,129202415255684),(845,80273342496803),(846,14610298737421724516418),(847,80273342496808),(848,954843394345042004),(849,9408924967160811806901),(851,9445818439364506919072),(852,1153054011731583152),(853,1148524020133961878),(854,77379886400861957086511249),(856,9408979016953410003104),(857,8634116662475879710870),(859,864771401797632064),(860,1134987379439861884),(864,3514721),(865,7674638256169192398983),(868,1143994578694602878),(870,12544348966810663755796),(871,1080944183911415920),(872,86871620378757),(873,80273342496854),(874,819735405523927094),(875,9408924973760431792305),(877,1035908187637710950),(880,3137857),(908,684627416702812184),(921,864776896871931929),(923,7084373967159050666048),(928,7969952822025031950489),(936,711649014467035166),(949,1008886589873487968),(960,810728206269186100),(973,8892371098751481356423),(984,118761551691912),(994,1085491219751673992),(1006,1085491219751043205),(1008,887309742174822532),(1010,1040455772025577638),(1012,115759000938956105846243350),(1014,124259109249157),(1050,7919542328),(1051,14093884496542821785631),(1052,1107989974220185750),(1055,12618104422856248696854),(1056,1720444882952806462),(1058,9445809432165856174240),(1059,29319661174406345270697992),(1060,3383639),(1061,1144034165945630846),(1062,14093884498192760234015),(1063,3416445),(1065,309521886338974382107604516896),(1066,1153061708313116883),(1067,10367601645863683375126),(1068,103670074928321627548999702),(1069,1540282755446104086),(1070,972865490711134343),(1071,77380661434353220322779317),(1072,3383679),(1074,609131788074976341059878158471),(1075,9002984002601855647877),(1076,972894631594729605),(1077,1067452076055724084),(1078,1067469668241768532),(1079,7969862721992052097160),(1080,8389574712),(1081,9408979022452780179644),(1083,77380661420849018577494191),(1085,9408979020803512697013),(1086,1148557007965921461),(1087,2892119),(1088,314473646569911886701293961248),(1089,3468379745758919294996),(1090,119307280056404),(1091,115154464233165297031725092),(1092,7919304757),(1095,3416405),(1096,2892117),(1097,1139544862318411972),(1098,1139544862318411989),(1099,292183169190877664491053039648),(1100,1445708813008863264),(1101,14093884498194169970782),(1103,14093884494345342271571),(1105,9003002018649834406093),(1107,9445881522748867313852),(1108,14093884496543291547703),(1110,8523776056),(1111,292183169190877664491052728342),(1112,7121168378863580069916),(1114,689132662241525788),(1115,1112523260997050516),(1117,972894631258988692),(1118,9445818456959310561440),(1119,689132662241525800),(1120,6715303975492518330420),(1121,1153060609002799292),(1122,8855126288044705611828),(1123,2150158270771006118241827568320546),(1124,9408924976509412130988),(1125,1148550412171165868),(1126,9408979020804787806397),(1127,1098981675319402643),(1128,9445881516151260184751),(1129,9445881522748665495727),(1130,9445872513898734166197),(1131,9445881489758954447001),(1134,633901773675270397285614624942),(1135,9335025395928627650708),(1137,9445872508949925167261),(1138,9445881522746786488477),(1139,7919378485),(1140,1139511323186667668),(1141,1148546560659218604),(1142,3514709),(1143,6641553030194527731764),(1144,139104396099809),(1145,14130768977492932526140),(1146,5839167544),(1147,1153060609002946736),(1148,9445872513899808129203),(1149,945889557857612051978509598742),(1151,7822108621017824526366),(1152,100067638190121),(1153,9371635123209427206198),(1154,309521885637763895933809172505),(1155,2535603292888287675761057946026020),(1157,972865490711134353),(1158,93696436785893249061896230),(1161,98966247514153),(1162,15168348324),(1163,74357940935341590908985522),(1164,3449175),(1166,9445881522749001547998),(1167,1067447680156934276),(1168,1139539361270243502),(1170,15385147574505182036028),(1171,309521886338924840862301519904),(1172,114852565098911131373248581),(1173,12618144956902162448454),(1174,1139544861311606980),(1175,13023973340269748404286),(1176,75566940623001156505264311),(1177,3514711),(1178,103669742715787666243502102),(1179,2576158201926000370838845119717398),(1180,12544222866021097578525),(1182,77380144839928223144083613),(1183,240188780772618394743259725856),(1184,12544308438262644121620),(1185,1153054011731607725),(1186,1544788004811014176),(1187,140204578291884),(1188,3121493),(1189,1085498367919128657),(1190,1098981675453816996),(1191,4949487369053198098334472266375318),(1193,1098977826827509908),(1195,139103388934308),(1196,215426352397754669868924583958),(1197,633902378359572642189098238086),(1198,9408947493956786569375),(1199,160950945523554989120541589512),(1200,9224227824150620070042),(1201,93694961046367352297668639),(1202,38386973855493775927328800),(1203,9445881522749001547966),(1204,12618144956902162473030),(1205,15200409883701556936736),(1206,124259109470341),(1207,66497856775239681491239059),(1208,29319919505397767626555414),(1211,75566940623001156706558099),(1212,1144046262788087982),(1213,38386973832974677473402909),(1214,1139539361538744494),(1215,77379886544978794094362783),(1216,66497856775238581375541381),(1217,2535603292888472296343974051045405),(1219,135255904018598),(1221,9445818439365110915232),(1222,9445746396616225038496),(1223,9445872500154570481824),(1224,77380144839928223479627935),(1227,1148518522441425049),(1229,77380144839928223479816352),(1230,1085496166010273969),(1231,9076838516396282732703),(1232,126454038077464),(1234,131953609588777),(1235,5132068673496292208019745470062727),(1236,77379886400860857709101201),(1237,70729281750956404897071269),(1238,75564874335441879278280861),(1239,314474553190408551085203972127),(1240,1148524020133937318),(1242,9445872506202152796324),(1243,66497856896837421320347796),(1244,15772467241),(1245,8523251546600475107475),(1247,16913170549),(1248,99517748904069),(1249,126458065109075),(1252,1107986125795221654),(1253,8892371098751481217159),(1254,76473819410093227761827990),(1255,1040435979809603759),(1256,7084373982552347828288),(1257,1720444884831944766),(1258,1040435979809628310),(1259,6752319063033396625460),(1260,134156593676493),(1263,1098981675319574661),(1264,1053948428160475281),(1265,84626873552491430371459077),(1266,314474553264218049228617269280),(1267,869299739899117598),(1269,93696104825568014184669206),(1270,9445872510600199241915),(1271,981897982156210240),(1273,7121289989798958989471),(1274,117268165960611931365933084),(1276,972894631460118537),(1278,9408979022453853921468),(1279,869298644079050780),(1280,1139516820879220884),(1281,9445881516150924902576),(1282,1139516820879220900),(1283,9482446177196128600118),(1284,77380587498732848476881044),(1285,1157494381789184064),(1286,9445881516150925017278),(1287,134702322122836),(1289,7121262964898364047376),(1290,9371815281487770419216),(1292,8154420226473410658320),(1293,15053047628335000698926),(1294,9408947495606859612326),(1295,9076883578784056795311),(1296,119860593524822),(1297,9408947493957323702462),(1298,972894631594729619),(1299,314465182133576495011148857366),(1300,77078097884013042943402156),(1301,9002970480806045589661),(1302,959372835784401053),(1303,77078097884013043547480257),(1305,5192923331761572853468054506873006),(1306,314474553190431072933779046432),(1307,314474553190431071832119705631),(1308,70730204155725630730969234),(1310,77379074744117759553290256),(1311,8855419053362740494448),(1312,7859209291241918349444),(1313,1945608371512672288),(1314,73752444949314404689027219),(1315,287231409033736142291944603668),(1317,1531340429323894851),(1319,7785472056),(1320,35666780080896418227863572)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611882,get4 s2611882 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611882 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17021f3c1a5099d 0xd4c00c8655898e 0x133c1b583750b1e 0x196621283430996) (w 0x131a331c171060d 0xdc42e08019009a 0x132c26783ad0b1e 0x131e1a184250cb2)) (q (w 0x13402988550ca9 0xdac1b883af0762 0x24521d8c343084a 0x1d042c180530356) (w 0xeb442a861306ea 0x17641d883b3076a 0x131c28c8343084a 0xf341ba43b18b4e))) (q (q (w 0x25940b786f900aa 0x131c2f883b10fe6 0x10e4197832d0686 0x1cd43ed84250b4e) (w 0x119c22a82a308d6 0x96438b82310fbe 0xa8e06188668463 0x12421d8c04d0651)) (q (w 0x8c611887ef0b32 0x1dfa1e6c4810949 0x1ebc118849184de 0x131e1d2855a8463) (w 0x1f5c2cd84910b9d 0x8c63d785b90462 0x1f5c043c425010d 0x196613788708cab)))) (q (q (q (w 0x1f5a337c1b709c1 0x166c32a44418882 0x1c5c3d785b90b9e 0x8c4105879904b2) (w 0xca2105c7af0922 0x8a401784d10032 0x97c12d857f0b22 0x100426542318416)) (q (w 0x9662be858f09a2 0x1d3a200c5b711cd 0x11fc24087f3132e 0x9fc3bf44918416) (w 0x15fe3ed85b70b9e 0x1034265839f08e9 0x3142c783f11402 0x16b411086030e82))) (q (q (w 0x105c357888f0882 0x16b430184910e6a 0x82c197832d0442 0x21ba220c7df0fb6) (w 0x1d3c06882318462 0xb944248481083a 0x1fcc35288830b92 0xcb44bd89390152)) (q (w 0x16dc105832b065e 0x3ac11844918fb6 0x1fcc3a789e70b92 0x82c123847f0902) (w 0xae44c042318fb6 0x39c21c87ef0652 0x46c1fe8137005a 0x63c4418099022a))))) (q (q (q (q (w 0x82c19584910e6a 0x1abc44784410f32 0x15fc3e18231082e 0x1f6c3ef832d0b6e) (w 0x163c3f64441865e 0xb407384110652 0x4062d5820b0202 0x45421c8157112d)) (q (w 0x16dc197832d081a 0x30c1d844918fb6 0x8c408084910166 0x1f5c3ef857f0f86) (w 0xf041ba41018882 0xca21d8c1570952 0x46405980c301da 0x1f5c08083b10236))) (q (q (w 0x105c42486bb0882 0x1f7c2bf87c30462 0x16dc105832f065a 0x17400e41018fb6) (w 0x4043ed85b70b9e 0x4060598316803b 0x12d2118c0ed10b9 0x1d0420683b18bee)) (q (w 0x1e6411080c5047e 0x166c2ce87ef0fae 0x82c00e85970b32 0x11060768864803b) (w 0x1f5c3cc80c300c5 0x18e105859b0b3a 0x3b407383290b9e 0x9e43bf44918416)))) (q (q (q (w 0x1fbc39a88e90f32 0x1f5c5258137088a 0x40c21384250fbe 0xcbc20e86af111e) (w 0x18c068832d0fb6 0x82c07680e70652 0x1f6c2db801d0922 0x1f9c47586b280c7)) (q (w 0x16dc3ed41038416 0x1e6435587c2826f 0x224a20ec27904fe 0x13543f744918b4a) (w 0x165c2cc84f10996 0x107409b84c50b9e 0x1076031820b0efe 0x1943f7850b0519))) (q (q (w 0x24ac23f89330dd2 0x1fcc3ed832f065a 0x109c3ef428d883a 0x1acc165828d09ab) (w 0x82c031801d0fce 0x131426584d103c6 0x1f6c0d184d480c7 0x16b43f787d70f32)) (q (w 0xcb403185a50b56 0x10743f984d7003a 0x142c30f85f8803b 0x1dfa031c5a50bb2) (w 0xa363f181a389de 0x16dc2e7401d803a 0x102a26ac59d083b 0x722bfc45d0b4e)))))) (q (q (q (q (q (w 0x31450046558686 0xf0e29283c28cff 0x1f0c29489ab1071 0x9e413f87eb0f32) (w 0x1fcc2d985cf09e2 0x1f5c2cd87e70786 0xf0e10585cb0caa 0x1f6c08b847f08f1)) (q (w 0xcac196835d06be 0xcae32a87d7003a 0x19543eb88f50fb5 0x1f0c3cc827306bf) (w 0x1fcc08182e5034e 0xca4114825f0656 0xf0c26f84e1036a 0x82c3f084c50b96))) (q (q (w 0x1741af4103803a 0x150a081c1030fbe 0x1f0c2d6894d1392 0xd7c13c827f0f32) (w 0x1f842e587e70206 0xd1c3bf801d0416 0xbda00ec28d003a 0x22543f541038b92)) (q (w 0x1f5c262877f09e2 0x165c2cc859b0fde 0x7438b82810b9e 0x1f8a0d1c1a30fc6) (w 0x3e406884ef0d66 0xfc35a82cb0cc2 0x1f7c0b687f31256 0x10843ed873510fa)))) (q (q (q (w 0x20d43eb8a2b080e 0x69c04c877f0506 0x1f9c1968a051402 0x68c3e1820b065e) (w 0xfe00e87170216 0x1e64085c27b1111 0xfe00e8717007e 0x1c5c3bf82830b9d)) (q (w 0xfc3f78599003a 0x216c127403f826e 0x1c00686a0826f 0x1a820d1c7fd0016) (w 0x972105c0b10182 0x171c26f424f8b96 0xa362e5893084e7 0x167c22185d310a5))) (q (q (w 0x9601281aa85ef 0xca622185d31101 0xcae0bc81670de1 0x9362b385610499) (w 0x1c62197c4430c95 0x1c8c003800b001a 0xf241ea800a86bf 0x101e47584dc8787)) (q (w 0x17e40f3828903a1 0x1c51f44798bfa 0x109408d44dd904a 0x195602a81108c97) (w 0x23ea341c45b1145 0x20da342c2d108fe 0x24cc37485cf0ac6 0x15942e746958b66))))) (q (q (q (q (w 0xa0434a841b0d2f 0x270234ac4870b66 0x39c34d86b58182 0x257a35fc22101da) (w 0x1b1e13e80470412 0x1a6e05880c10d35 0x156234ac0d50d29 0x6c44c346d987be)) (q (w 0x1b8e27787628dbb 0x13c43ba85290db9 0x1d8c37187710b96 0x1ddc44a876c8dc7) (w 0x1dba37cc5990b36 0x1be42e747358b6e 0x1dc426287350b5a 0x1d8c278877509de))) (q (q (w 0x9840da869a8df3 0x1da435f85430cca 0x1be4141827f0e1a 0x13bc3b885cb0b5a) (w 0x1b8c3b182210ee6 0x1afe44f841a8d37 0x902371c04701f9 0x69c4ab42418b26)) (q (w 0x14942e389668e1b 0x1d3e13787628e6b 0x1da62e9847f0c0d 0x28923b6c4431281) (w 0x6142eb477187e6 0x1d9c3a786f88baf 0xb7c4c5469b8d36 0x76e0ed86a70a86)))) (q (q (q (w 0xa9a37cc4250b81 0x14ac31a42a78b56 0x1d3e21388bc8c6b 0x1d9e34d88890ec9) (w 0x12923b9c3af0985 0x130a3bac47f02ee 0x24aa3bbc3df0842 0x15be1d483a70ade)) (q (w 0x1d8a36ec5cb0db9 0x1a6c3b2876704f2 0x252a34dc76f0b6e 0x7438b47638a3a) (w 0x12ce31184b2803b 0x82a38bc61f0e69 0x1094080420b818a 0x1cd621087c48203))) (q (q (w 0x267a3b2c4270f35 0x16ac0a247678b96 0xb262d282c8828b 0xb3a187c427061d) (w 0x171405a42cf8b8a 0x1dbe2e38a2e816b 0x76a3bfc5b714a1 0x172c08f41db8c4e)) (q (w 0x13e317804e823f 0x28ca363c1730d8d 0x171409b478b8b52 0x1afe2de86be826f) (w 0x12722dfc5bf0d09 0x139a24dc49b070a 0x224ec4e30b06 0x16f43b444e384fe))))))) (q (q (q (q (q (q (w 0x1a161c0876e89cf 0x26a08fc2f5023d 0x129a04dc69b013e 0x17f42ff8a090b16) (w 0x32415e846b05eb 0x1da60068a38894f 0x2472084c69b0211 0xe6c2ff46218c42)) (q (w 0x19dc42481368737 0x17ac4a486cc826f 0x15ce2cf85710ae6 0x1b362ec85c90b29) (w 0xaee28982bb0bfd 0x130a3b7c0d30835 0xf7c210845f0326 0x32c520445f8c62))) (q (q (w 0xde421f83fc8987 0x42634d86470212 0x223c225892907f9 0x195c056444b909e) (w 0x46a056c69b0c72 0x203a08dc4230332 0x1d82242c4850902 0x1216242875508fe)) (q (w 0x18e62d985b90f81 0x195e2db85b90f69 0x1e6e378816f0e55 0x1e6c0ae81650ddd) (w 0x12f63b984bc8ddf 0x110c251887f107d 0x81e0b982068ee7 0x104a1a7c699069d)))) (q (q (q (w 0x129234cc57b0b1e 0x9421c7c4a9071e 0x1a6c32342518d36 0x18fe34d863e8c8f) (w 0x19b2335c69b0cd5 0x1a6c320466d8d36 0x190e34d86428c83 0x231a0e1c69b0385)) (q (w 0x10ac24c469b8d36 0x78c0eb85588f37 0x1c005876a8f5f 0xd7a3e1c813001a) (w 0x186c32685310856 0x21f41cf86230b8e 0x1f1615985a913fa 0xacc2ec86230739))) (q (q (w 0x1f1427587208faf 0xb7a3e2c7d70e4a 0x1f1639187c50966 0x1f5e1ef850b0abd) (w 0x23e21cdc3990735 0x5a439547d98b1a 0x244c000415f82be 0x1f6e04480ac82d3)) (q (w 0x103230ec8eb0c39 0xd1406187df884a 0x103400b836c8fd7 0x9e43c6436d868a) (w 0x167440485b70b9e 0x13ec2d585a28fdf 0x169c2fd47f189fe 0x1ff22fdc4fb0a02))))) (q (q (q (q (w 0x15dc26f47f38fe2 0x15541b283610996 0x13f43c684f1104a 0xc541b2c4ff09f6) (w 0x20ce137878c8feb 0x137a41bc5930e81 0x120c41dc4e1007a 0x161c2c982250822)) (q (w 0x13fc27e823b047e 0x13f441d44118b5e 0x20ee2c3859389fe 0x16642dc88330b9d) (w 0xc3418a85fb1052 0x6d433484e88bf7 0x17ec3dd82210b96 0x104406580b90d26))) (q (q (w 0xc3427f84fd0fea 0x1a4a065c7ef0f4a 0x277c11f85950122 0x164c2d684ff0a02) (w 0x10463f787a5061a 0xe0405880e106bd 0xd7e2cd838b070e 0x21ba280c59b01c1)) (q (w 0x1c8c0748365009a 0xbfc1af86930a02 0x171c4ef823f0f76 0x10442bb85b10b96) (w 0xc3418a81cf039a 0x32c3fe87ef0f4a 0x884337883b0197 0x1fbc3d280cb0b0e)))) (q (q (q (w 0x32e27f81cd09fa 0x207417fc4ef0f19 0x141c34d40cb8196 0x9740c6825e861b) (w 0x20e40c6825c862b 0x30c08d418d8442 0x171c30a411b80a6 0xd9606c841886bf)) (q (w 0x20e21a7c647069d 0x1e942d682210aea 0x1e3412a82790b96 0x1fc43fe859b0b9e) (w 0x16dc17f881d0196 0xe1c1c58a208197 0x132a065c0cb0702 0x186a12ac4cd004a))) (q (q (w 0x17400042ff8b8e 0xec01b82908703 0x20a4013882a8523 0xf942aa862b0c4a) (w 0x87427184fb09fa 0x1f3c0e681c90436 0x165c26544118196 0x13fc27d835d0b9e)) (q (w 0x1f3c271882b0b66 0x21c4414435d8196 0x15542db85018c3e 0x13f41ae83e31012) (w 0x86c10e84e309f6 0x32c3e781cd0392 0x37c0b38a2686bb 0x5f4095450788fe)))))) (q (q (q (q (q (w 0x1d6c0a9812b82aa 0x2401c80350a0e 0xbec0db8809092e 0x9cc2e5882b0f76) (w 0x73c27e84df093a 0x80427f838b070e 0x86c208881309c6 0x32c3e781cd0392)) (q (w 0xdc095829082ab 0xbec1c580090076 0x1c8a01bc1cd039e 0x55c0c18a2701b2) (w 0x4ae06587cf0402 0x236011808d0665 0x11fc0bb80d9144d 0x11fc2fa841882fb))) (q (q (w 0x54404685408523 0x1541ba829101a2 0xf8c095817d0e46 0x141c24b875b006e) (w 0x8041c5838708fe 0x874208881309c6 0xd343e781c90436 0x1eec415815506ba)) (q (w 0x32c0e681cf05f6 0x60c08c40379012 0x1e92046c05501d6 0x1ff208cc83911ce) (w 0x23d42b5833313f2 0x4ae1a680d101de 0x1a242b1886113a5 0x5f62d983090b9e)))) (q (q (q (w 0xb2c06581190f9d 0x1c8c0bb812b02fa 0x1f3c2718201011a 0x86c1f1847f0b66) (w 0x73406581c9043a 0xb540b3817c811b 0x202423f808d0eb6 0x20ac01b85cb0b26)) (q (w 0x104440984e30402 0x5541ae80cb0f9e 0xf8c2808554806f 0x202427e84fb0b6e) (w 0x86c3e784e3006e 0x73406581c9043a 0x2364f580b4806f 0x129205ac26b0745))) (q (q (w 0xdc4dc40cb8886 0x110c05240378f1a 0x216c3f4860a814b 0x11fc06c82d10bea) (w 0x216c26d824a8233 0x46423f85f50522 0x46606c82d104d2 0xc2a095c47f0945)) (q (w 0x216c3f441559132 0x73601081aa8393 0x3820e7c47f06c9 0x107440440e18b66) (w 0x8a4077811c8437 0x35c32340ef87e6 0xb34335411d81a6 0xfa4225421d85a6))))) (q (q (q (q (w 0x13c436c88248523 0x204c01b84fb09fa 0x15404142fb8f1a 0x37c42d82ce86bb) (w 0x138c10d42cf8902 0xeac084421b8b36 0x139c04480130052 0x21841fe83ff1256)) (q (w 0x1aec44782911092 0x11fc25187730d7a 0x20a441585d30886 0x155c1e0862d0c4e) (w 0x13f427888250ab2 0xdc3f384fb09e6 0xfa42db82fb0b36 0x20243c6821b0f9e))) (q (q (w 0x8406740378fe6 0xdaa067ca01140a 0x13435c410987be 0xa462ec82c08437) (w 0xc9a17dc4270a81 0x1ca21b2c2b30c5e 0xe1e38887270f8a 0x13921c5c0371399)) (q (w 0xb840e843a3836a 0x104601b825f05b6 0xc821b2c19906c9 0x1314139444b85c6) (w 0x172413244978a4a 0x101e01b840689b7 0x1f42279c50b099d 0x2322148c7d30522)))) (q (q (q (w 0x160c327891d0512 0x169427984cb03be 0xdc2ec839d0a16 0x1ce213807289f7) (w 0x287227ec52506bd 0x185a27fc5c7098a 0x16a280c5c905ca 0x14640d54035806a)) (q (w 0x21ac2d2863c80b7 0xdc16f45078f46 0x74601b81d085bf 0x1aca16ec03705b9) (w 0xdc4a74541806e 0xab601b82ac8ad7 0x150a2bac0370cf1 0xdc3584543806e))) (q (q (w 0x165e01b89908b27 0xc421e8c03707a1 0xdc4754311806e 0x17ee01b899a8b63) (w 0x25f230dc03712fd 0xdc4904647806e 0x192601b86488c9f 0x1ab2335c03710bd)) (q (w 0xdc003466f806e 0x19e601b89a8800f 0x2782349c03711b9 0xdc00546ad806e) (w 0x3601b800c8017 0x28a2358c0370f15 0xdc0ff46b3806e 0x1b6601b899c83ff)))))))) (q (q (q (q (q (q (q (w 0x1b5a0edc03703b5 0xdc17e46d7806e 0x1c8e01b893c85fb 0x13a09dc0370275) (w 0xdc23c404f806e 0xf0e01b83c288f3 0x1da22ebc0370bad 0xdc30e475b806e)) (q (w 0x187631883d0806f 0x54a3b4c0070f01 0xb8c12d825f006a 0x9ca01ac22101d6) (w 0x190c4fa42738a4a 0x1dce00686b88c87 0x18a631486271029 0x1da6006800b0ed1))) (q (q (w 0x1e2e003800d0d3d 0x66a3c6c1851161 0x1eee32787a585f2 0x22da3e2c2f903a1) (w 0xa6c2f647cf8aee 0x15c62b882328bdb 0x1dce003800b0ee5 0x18622b8c5710bd5)) (q (w 0x187c27d47e785f2 0xa04135871289f7 0x187c3dd887a8fd3 0x1fbe14088f48f77) (w 0xbb617982ed03a1 0x1c52179c0d10efd 0xee424c4387870e 0x3a3f8c64d12ce)))) (q (q (q (w 0x1fce003800d0016 0x1e2a214c5d50851 0xb6c0e845d58016 0xab44db81d085b7) (w 0x1fd614a81d08f17 0x8c216dc2e105b5 0xf3c25f4231884e 0x57451b42e18c56)) (q (w 0x254c2088648897f 0x75432146498442 0xb8624782e08c87 0x24da092c1250cb5) (w 0xb02247c0df090e 0x14640e8465b8c56 0x7c62e281f08a33 0xc323fec161115d))) (q (q (w 0x12043fe430d8a0a 0x1ff64e4864e8a0b 0x1882404c48700f9 0x2022298c5310b8e) (w 0xcfc26746218872 0x147424e48098a1a 0x19a633483329027 0xc7a409c34d1025)) (q (w 0xb74190481d85b6 0x15740fd8646904b 0x55c1e08327064a 0x106a414ca470946) (w 0x7bc349482b926a 0x6b41a689589067 0xb7a41dc4e109be 0xee432644b38966))))) (q (q (q (q (w 0x123a41ec5d90c2a 0x19d2247c5bd05ae 0x5d4371467582ea 0xc9415486ac9087) (w 0x1ab617181890cf2 0x1272412c18b1049 0x144c2d848518a4e 0x61422548558e2e)) (q (w 0x142628482da8897 0x216e0c780bd0489 0x14261908509064d 0x191c16d88450db9) (w 0x14262628509056e 0x1272088c04d0221 0x6cc272484583da 0x134242ec1d106aa))) (q (q (w 0x16e2d284cb00b6 0x217e1a381a909a1 0x1d6a2a2c5450c0d 0xe742ab85db0a4e) (w 0xcfc01282b7042a 0x131428584cd0996 0x14742ab40258b4a 0xcfc31d875a842b)) (q (w 0x133426585db0db2 0x1d6e13c80008c77 0x13c43a1486391ea 0x14a447b48658e5a) (w 0x162431d48678c8e 0x142c2d2839d0592 0x1e4c278882e8c77 0x1c198805a90d7)))) (q (q (q (w 0x20f4215800b001a 0x229c1cf84b30c9a 0x131443585c710e6 0x219a437c63b0b4a) (w 0x21d615488678db2 0x12cc323853305fd 0xbfe437887510d6 0x21cc326842b0fe1)) (q (w 0x1fc62d285c70966 0xaa432386d911a1 0x13c440f850b073a 0x21be41187890bb2) (w 0x1c3c43ac4f10e49 0x1e9c278877890f3 0xb7429c807c90f7 0x91419085090132))) (q (q (w 0x280203ec4c50e1a 0x291c29c887f8132 0x1f40ab8185115e 0x173a03ec47f07d2) (w 0x1f427888838002 0x21942cd85b7088a 0x1884349407d90b6 0x7bc3ae80990a72)) (q (w 0x20941c683210a12 0x169440a819906ca 0x1dea1b2c4c50e1a 0x20942848749091e) (w 0x13c400087870332 0x1c342cd807d06ca 0x18ec43c887b098a 0x219c43d407d90c6)))))) (q (q (q (q (q (w 0x218c03e82a90566 0x291c43f87bc80fb 0x1d0c222815d03e2 0x207a1b2c3e90eba) (w 0xacc3c484f10c76 0x1f6431807d0f46 0x20f40cc81850f35 0x171c43e85930c9a)) (q (w 0xbfc31d886b0966 0xe1c43782ff0566 0x1f62f3886300fa 0x161c111885d0d9d) (w 0x275217fc603119e 0x9bc503838781d6 0xbfc1b282dd0b9e 0x179c3c7881508fe))) (q (q (w 0x21ac317859b0b6e 0x131442f870d0c46 0x220a17fc62d0b4a 0xbfa1b2c59b0b6e) (w 0x218c43d836509e2 0x13c440f42ff8c5a 0x17cc12a438d8f12 0x131417f82b70566)) (q (w 0x18b443c85a5071a 0x18ec3c7407d80fa 0x123e316878e85ff 0x1f427784eb05fe) (w 0x142615c872c85ff 0x111449c88911051 0x2a42cd83e908fe 0x14e43eb87868a73)))) (q (q (q (w 0x1424154878f0db2 0x1f427584ef05fe 0x1b6446987928a13 0xaa4323878f09de) (w 0xbfc28484eb09de 0xbfc159877900fa 0x13ac247807d09de 0x150203ec07d09de)) (q (w 0xa0c47a42ff8116 0x1c3416d807e891f 0x172c500822110be 0x16a41c6877b098a) (w 0x1426247836480ff 0x1f229cc5d90739 0x13ac03f407d8a12 0xb2436c407f8f1e))) (q (q (w 0x176c29389ee8a13 0x75c1cd839d0aae 0x133412a84cb03be 0x1f342d2850b098a) (w 0xe6e27884ef0fa2 0x24b22c9c35110a1 0xf2c2aa45f3867e 0x27bc310c5290c07)) (q (w 0xe7416485db03a2 0xd6c42246478a16 0x193c29485550aae 0x1c34265833f0c8e) (w 0x16a427787cd098a 0x13c43be435b8a16 0x218c3cb46478fa2 0x9bc2e7464d80fa))))) (q (q (q (q (w 0x20962cd85b70f37 0x98405881b50d6d 0x172c1108737047e 0x123c38a87370ffa) (w 0x217c41287ad0b96 0x1f427787cd098a 0x1f43be864d0b52 0xcee293833a80fb)) (q (w 0x11662ed84590c01 0x1f12326c1ad1025 0x287c0e8473785e2 0x15023e2c5890bba) (w 0x177428c47fd85da 0x145c23685f88a33 0x1776333821c88db 0x17fa021c04301f5))) (q (q (w 0xab615685fd0a32 0x134228cc5330db9 0x14c1a381130042 0x25421b83f6868f) (w 0x89c1468295012b 0x10de11086b4852b 0x194a253c5ad094d 0x16b442f45ff8b32)) (q (w 0x1ad631587d68ca7 0x11b23ebc5cb143d 0x74056446d8b4a 0xde2e48036815b) (w 0x141a3edc01d0fb5 0xcb41a745078bce 0xd3e2d085ec865b 0xab2092c0090249)))) (q (q (q (w 0x167c19742ad8b4a 0x15ce2268572865f 0x462186c4f50619 0x171441541198b86) (w 0xd6e1ad839a8b87 0x21c2128c4f904a1 0x61401a439b8b6e 0x13e606a8504806b)) (q (w 0x1802178c2f10d61 0x69c1c545058b12 0x8842d4839d047a 0x48609081508bdb) (w 0x5460b881770e11 0x1e1c300c4ef1021 0x20964d0870e8d63 0x20a603e84e311e9))) (q (q (w 0x20ae27584ef0f1d 0x1e1e3c384f11029 0x1e4c40ac4ef1045 0x1d742788748908b) (w 0xe4e1e4839290a3 0x97e2c1859104bd 0x131402f81df04a9 0x994165860a83bf)) (q (w 0x139424e85910a3a 0x24ac20d834d01a2 0x11fc2e5884910c2 0x136626c841690b7) (w 0x16a432789ed03a1 0x1e9c27587a290bb 0x34c42b80f890bf 0x107c07c40d387de))))))) (q (q (q (q (q (q (w 0x16c010812881f3 0x13141a189150842 0x115423385d48253 0x2dc1f988de883f) (w 0xae40b7870890af 0xb8c35683210dda 0xae433c46ad82ae 0x5740b287090dda)) (q (w 0xae60ab86ad0e16 0x7a21dc46b0875 0xd0c48a805b0042 0x103200fc4c508d6) (w 0x1ab61a5896d0042 0xc8e191820d0d25 0x167428383430f39 0x135c41486938b9e))) (q (q (w 0x1bb60b484f10b6e 0x1bb4384c8890ef1 0x1a4a376c1690b6e 0x1c40a9469389e2) (w 0x114423081a280e3 0xc8441983268e17 0x218e0f781d09067 0x2124430851d0d7d)) (q (w 0x12a41a686bb093a 0x1fca433c47f12e2 0x216a437c45508ce 0x1a5e2db86bb0d2e) (w 0x15942a4885b12d5 0x11fc25485b70b9e 0x1ce22a4c1770d2e 0x1732232c45d08ca)))) (q (q (q (w 0x9c406c85c50cee 0xd0c1f083748b9b 0x193435f43e18842 0x25ba09bc1cf026e) (w 0x218409b464d816e 0x4de23f80d91092 0xcc242dc58b0289 0xd2c1a4800b001a)) (q (w 0x10e06b804290ff 0x1afc1d583ed078d 0x16f420c86750836 0x3642df40d788fe) (w 0x10662de88fa87db 0x3ea191c2e70645 0x9ec26a45bf8cba 0x6b4409892a8d7f))) (q (q (w 0x218448688410c16 0xb4423f86771092 0x19b63368a1a8c17 0x2222409c2db0a81) (w 0x220e2db88418eb6 0x170202fc5a500bd 0x169c2858343096a 0x11541f8840a896b)) (q (w 0x233430c488b8b4e 0x175420f849310e6 0xbac25784150b4e 0x17dc2638498911b) (w 0x14b4031861908aa 0x17de28581de898f 0x5360a6843502a5 0xb7c36c84c703a1))))) (q (q (q (q (w 0x14e425082b70552 0x159c2b285c282a7 0x131e159863a886b 0xe942aa48918f56) (w 0x11544f7850b0a5a 0x7bc2ab4893882a 0x179c148850b1126 0x1f443cb864f0a5a)) (q (w 0xa463e885d9073a 0x1da40e884930f49 0x12bc15982b70552 0xaa620a853905d6) (w 0x171c29cc82b103d 0x1374449c83d103f 0x1e9c43e845508ce 0x19d2154c2eb0552))) (q (q (w 0x102426942eb81b2 0x19dc42482ce8813 0x6140628244859f 0x144c0ec855a8ceb) (w 0x3342094513875e 0x34003800b066a 0x21f62d3851710fe 0xbe62ec82f908f1)) (q (w 0x11c62d3846b08e1 0x1ac223cc58b0815 0x73420948958bee 0x144c48e41cd89a6) (w 0x101e29585c9080e 0x8fa1c8c4890721 0x12543d244d3818a 0x115423387c28a27)))) (q (q (q (w 0x6cc1ab84e88f4b 0xf2425c41b38a6a 0x22c06643578842 0x10841ea84b889d3) (w 0x21f4218857e9133 0x10c622e85a710fe 0x11b443ec00b0669 0x15fc42b82770b16)) (q (w 0x10c622e887f0862 0x14c2236c19905f9 0xd340464531891a 0x197424e86771092) (w 0x171412480fb035a 0xaec42e408d81b2 0x92629385290e16 0x16c2288c5110345))) (q (q (w 0xaa40a946779286 0x1eee24987ba90af 0x472101c2030611 0x22340a9409f813e) (w 0x1a20a9c77d0f26 0x44e207811307e6 0xa4242bc53f10ad 0xa4611688570a7e)) (q (w 0x44e21287eb0225 0x103407480e50661 0x3963f584250226 0x106204fc09f1085) (w 0xb5c06f88590392 0x4dc0de85be8227 0x144c17841c98b86 0x1eea16bc5d9095e)))))) (q (q (q (q (q (w 0x105416b85d5083e 0xb5e3c987790e92 0x81a178c1670799 0x81e1e3869b053a) (w 0x3921e6c5b70add 0x6ec12540e5916a 0x5f420e85670ac6 0x80a20cc47f05a2)) (q (w 0xacc384420385a6 0x144e2db88c3095f 0xacc44085090429 0x22242e787790ac6) (w 0x220c3bc456f8a16 0x57438787490cea 0x144c21c856f02da 0x10ec396815308fe))) (q (q (w 0x54e28585b70efa 0x8b414888910fa9 0x2040f280148523 0xadc1598254802b) (w 0x142c16088c30b12 0xacc0ef87a28103 0xd6c26a863b0a16 0x54e2d3815309de)) (q (w 0x24041a587e10821 0xadc15981cd02d2 0xe2a0e6c0010b4e 0xb1438a82bb13a2) (w 0x16242c581cd0f2e 0xb0446187d90b02 0xad20e6c0010a16 0x1d6c15981df8bee)))) (q (q (q (w 0xa443d542558002 0x1294165892e8523 0xbf436c8157063e 0x1c4a15ac0011202) (w 0x134c0d386d9103a 0xa4423f82b50812 0x229c2c4858d0ba2 0x169c12a839d0592)) (q (w 0x10e4137850b0b6e 0x1d6c0008283039a 0x54e0a9800106b6 0x169c4da82390825) (w 0x142c3bc81cd8686 0x100446182c10b16 0x230c2d381de84ab 0x162c0e682550802))) (q (q (w 0x95628582c11186 0xbc43bd82cf0d75 0x1e4c16b841f080e 0xcdc26542918872) (w 0x21fc0058007001a 0x193a15ac50b0b4e 0x127442242b78a5e 0x7bc0f683ad074a)) (q (w 0xadc2ab85550c9e 0x142c2d381df056a 0x1004148846708aa 0x21120efc4e304aa) (w 0x10240d381d10c42 0x16242c6884b0f56 0x77c1ce82c9114e 0x119c22a850b0b4e))))) (q (q (q (q (w 0x181a0efc40104aa 0x218420e8563042a 0x12940aa86bb0402 0x520aac47f0b6e) (w 0x193c03a83d30422 0x1cbc437872b1432 0x55c0b3817102f2 0x10e42f3829702aa)) (q (w 0x168a03ac46708d6 0x77c03a839d0b12 0x54c27182550802 0x225203ac50b0b4e) (w 0x54e03a85a7045a 0x162c0a981cd0f41 0x54e03a850b0582 0x180a0aac0c50969))) (q (q (w 0x1e9444a864f0a5e 0x1d428585a702a6 0x1ac4293860282a7 0x1d40a988c30f4a) (w 0x12bc3be40758a16 0x1e9a0a9c5b70002 0x16dc3e882b31082 0x54e0a984f100ea)) (q (w 0x107c41e85c701b5 0x1df43c984b310e6 0x1fc429c40db8b4e 0x54c03a87d10552) (w 0x54c06d84f11106 0x36e03a886b00ea 0x736212805506e9 0x20da0efc1950649)))) (q (q (q (w 0x219a0f7c4d3084a 0x24cc0d686e90a8a 0x15941c6841b0b86 0x173c41585670ac6) (w 0x11fc3c785b701b2 0x1c3c03fc07f0423 0xd0c26a877903de 0x109420542158b4e)) (q (w 0xd0c0f742558686 0x7be2d388890f4e 0x72623f80d90391 0x974148c1b50d9d) (w 0x8842e582db0172 0x7243de8a010553 0xe34262870d0ca6 0x173c41585670aca))) (q (q (w 0x7bc39284d50f4e 0x36c0a982150b6e 0x1d410a84f100ea 0x1ef20e4c15301b6) (w 0x7be3d387250cfe 0x7ba10ac1b5049d 0x4141826f09e2 0x72603a81c90eb6)) (q (w 0x19e4225846b0ddd 0x93e0ab85a71066 0x13543ae86750f4d 0x16dc12787bd0226) (w 0xc8c15642b788fe 0x1d0c38182ad88d6 0x5840b681750eba 0x55c2d382b70e4a))))))))) (q (q (q (q (q (q (q (q (w 0x169c23c85fc856f 0x1de445f82448577 0x55c41484d509e2 0x1cb415686f28583) (w 0x5840b681750e92 0xab60ab85a70e1e 0xab2167c1b30015 0x1d415b82c109e2)) (q (w 0x36e0e4815301b6 0x93c48088c10489 0xae4389424582ae 0x4141826f048a) (w 0x20a40e480db0eb6 0x36e03a864702a6 0x138c26a80870f4d 0x224a0a9c07501b6))) (q (q (w 0x119c49f84dd0596 0x1d40a9843908aa 0x54e14b80db09c6 0x169c17c881f0c2d) (w 0x14dc3f341c98bb2 0x137426a87a70c9e 0x1d740e4845508ce 0x138c0a9847b0902)) (q (w 0x54e03a882f01b6 0x23940e4c8890f4d 0x138c2db81710e86 0x138c2db81c8848b) (w 0x171c299883a849f 0x159c2b2838d098a 0x138c06c841d1056 0xab433587bc855b)))) (q (q (q (w 0x54c392824f0c9e 0x1d406d882f048a 0x40422086ce82a7 0x8844628437084a) (w 0x1ac36e42458f4e 0x884415838d0b96 0x1ef426a87a70c9e 0x93e3c784e30832)) (q (w 0x5c43a184a70391 0x1d42db8153049e 0x1c220a9c0db09c6 0x93e27181c98b6e) (w 0x14cc1af81f309c1 0x20ac1c684c50b8e 0x1e4c2ec824f0c9e 0x1d02127c0db00ea))) (q (q (w 0x10043bc80870762 0x13c41a185a7084a 0x138c27881c8855b 0xe340d885488393) (w 0x193c108877b1056 0x93c156870f0392 0x36c271807509e2 0x1c220e4c153052e)) (q (w 0x138c2db872d094e 0x54c0e4817109e2 0xda41c6415381b6 0x145c22a84dd1056) (w 0x20bc2ec88a70bfa 0x135412241c98b4e 0x14d426e42119052 0x17f442e85db0dba))))) (q (q (q (q (w 0x25dc1488696848b 0x91421c85ef0eea 0x84439286ed0ca6 0x17cc20c87bd0b96) (w 0x131426584c903c6 0x7a108c3430b4e 0x5c43a1801f894e 0x20ac1c6821102ae)) (q (w 0x138c03a878f0392 0xbd20e4c15301b6 0xd9c20f42118b4e 0x17641c685fd098a) (w 0x169c278886b1056 0x9160e4815300ea 0x176c05581b30ba9 0x17f4108885d0b02))) (q (q (w 0x137a055c4c50b4e 0x22043bd851d0b96 0x10742b385630c16 0x107c25283510d76) (w 0x13543bc80ab0872 0x17cc23f84e30b6e 0x131426584c903c6 0x2192055c3430b4e)) (q (w 0x2ac0ab8171003e 0x914278882b071a 0x1d406d81530392 0x192200fc0750f0e) (w 0xf1a03ac0c501d6 0xf341bc80d7013e 0x5b423e838f0952 0x71c09d409f88fe)))) (q (q (q (w 0x11602289e28157 0x2124430865f013d 0xb4c10386890d1a 0xf1c104817d059a) (w 0x5dc23f847d0952 0x148c08e86ca813f 0x158c2b286070836 0x21841018045083a)) (q (w 0x1aec34886611092 0x11fc2db809f0d8a 0x24aa04fc4ef02ee 0xea41d386e71232) (w 0x35e23f85b70952 0x218420b83ab0c0d 0x159406b86bb1092 0x11fc2db841d0ac6))) (q (q (w 0x814185409f813e 0x158c12880d7853a 0x1a44430841d09de 0x5c41c786c50d76) (w 0x36e1bb847f0b6e 0xd0c04387eb00b5 0x1c3c03f86ec823b 0x131426585f1023a)) (q (w 0x1e4c2d3882b071a 0x1df431686230686 0x73203fc4a1003e 0x17c408e413b8686) (w 0xe341a184c50996 0x19143e641538b4e 0x5de2d3862d0a16 0x10d20d9c2a90cc9)))))) (q (q (q (q (q (w 0x197407d85cf037a 0x6cc3de80d9026e 0x21e415986530e1a 0xe340a984c50dda) (w 0x282c23f81770fa2 0x179c03f84f109de 0x128400f85b70b4e 0xb8c055854080ff)) (q (w 0xfc416783348157 0x324209878b0b0a 0x219442885f10c9a 0x17cc159870d0ca6) (w 0x1bb40b681610996 0xe341a18879098a 0x169c316882b02a6 0x5860ab84a1003e))) (q (q (w 0x13c427781770fa1 0x7c03f81610efa 0xd0c3ef407f8942 0x12d444488be82c3) (w 0x6ce2db8829084a 0x20a421281550d25 0x5560d984ef0b6e 0x7c0aa882b02a5)) (q (w 0xbb412f41538942 0x1e2408c877b00da 0x132c0d481a7098a 0x1de42b1834309e6) (w 0x1a54444841d0e92 0x16dc2d3870f0f26 0x7c30f815300fe 0x27a036c50b0942)))) (q (q (q (w 0x1c8439f881b01b6 0x132c26288450fc6 0x1b40a884ef0686 0x14fc0a9807f0b4e) (w 0x142c250801f0c3e 0x32415f81aa80db 0x162434c84b1018e 0x11ac1a184f30996)) (q (w 0x1b62d3850b00da 0x27e2ca8237054d 0x27c1f983f110f9 0x132c1b386530be2) (w 0x171c26486ed0be6 0xe341a185d9098a 0x54c036882b0c6e 0xc04250801f0b4e))) (q (q (w 0x13bc0bb406d80fe 0x427184a1003e 0x7bc3e8407f80da 0xa0c137807f09e2) (w 0x1b43ad84e30002 0x1fe003833480db 0x12da04fc06d0d61 0x142c04f845d10b6)) (q (w 0x30c12c409f8b4e 0xdd4018836a81b7 0xe3404f882a8063 0xf5c003409f813e) (w 0xfbc3b741198796 0x54e16885cc82a3 0x7a0aac2791111 0x1bb4094811d0be2))))) (q (q (q (q (w 0x13142d383430996 0x1b43c3401f813e 0x169c1a184cb0a16 0xdaa036c09f098a) (w 0x2e419a83c306aa 0x10840a381451116 0x7c0d4806d08ba 0x7e04f84c90686)) (q (w 0x742036c4870225 0x17843eb84df0a2a 0x1b5c1af85890bbe 0x27e17286270a4a) (w 0x11d2089c5b30215 0x163c1f884cb0a1a 0x4761a185c1081a 0x36e20680db0815))) (q (q (w 0x4a640b87351001 0x138426f803d036d 0x16042c389ac82ef 0x186c15286d88367) (w 0x5120dec6a70b2e 0x1e0a0e3c3f108a2 0x1e120e4c7ff09e2 0x20a440581cd89e2)) (q (w 0x7be22884b907be 0x81613d82670e25 0xf7c0f781c70391 0x202a0e3c4510972) (w 0x10843fb41ef8cb6 0x1e72108c1c7040f 0x16dc00f871b0216 0x1a22108c211048b)))) (q (q (q (w 0x13c4436415382a6 0x283c00f85f90f06 0x8442ed84510bce 0x71c21381c7040e) (w 0x81e278880a838f 0x1e7a108c03d04c9 0x1c72127c79d1052 0x13bc403425184f6)) (q (w 0x1fec27787828523 0x1bb4414801f0553 0xa461488784855b 0x7ba15bc4890a01) (w 0x1e142ed845109e2 0x11b427887fe83df 0x7c15682b98f06 0x114446a81ef1052))) (q (q (w 0xc820f7c62f0bb6 0x281415981a705b6 0xdb2122c62f048a 0x13b43fd42bf8766) (w 0x69c2f688130ffe 0x33c50282b30116 0x7c3c182ad1402 0x33e31782450326)) (q (w 0x160404589a70da5 0x87c339825d04b6 0x69c16d831f0a12 0x8411082b30c5e) (w 0x13e0278a01140a 0x202a0c9c0cf0fed 0x1e142d284f10102 0x33c0c9862f08ba))))))) (q (q (q (q (q (q (w 0x20a42d4804e8103 0x94403404f8102 0x1e1427884ef1016 0x16cc40740259052) (w 0x13c3178024819f 0x13e15c80258102 0x1e14278846d1015 0x11740278829004a)) (q (w 0x68c4148a20809f 0xcc419a857f0103 0x13c25e800d000e 0x18bc2138231131e) (w 0x96012819903de 0x13e2cd859d0f39 0x13fa0c9c0550de9 0x1eca01ec497007a))) (q (q (w 0x71a0f7c7b51052 0x22c07941c78916 0x20a400f87f8843f 0x1e7c00f824e848b) (w 0x17e285805e849f 0x96e2ec861f0739 0x1b8a12ec45b1319 0x7dc29d417382e6)) (q (w 0x1fca156c4e509be 0x264051823f0562 0xc8418883268147 0xb062d7840a8573) (w 0xf6a167c4f10d3d 0x16bc008416382c6 0x1aac01c89b08023 0x3b436940398442)))) (q (q (q (w 0x31402442d381ce 0x19c442785708093 0x20a4221883085af 0x17041a1825885e3) (w 0xbe6141879285eb 0x20c217ec5af1489 0x203c188c01f0736 0xbe640182f90647)) (q (w 0xd2e42281a71025 0xdba17ec3f305f9 0xd6e1f183550096 0x50a191c3231005) (w 0xc8a09fc13f045e 0xd2c3e0414389c6 0xc443ad826f0f56 0x200c3c981430faa))) (q (q (w 0x10dc4814143901e 0x1d6c13787ab0f82 0xbe439481430646 0x115c20741438f26) (w 0x840478332845f 0xbe60298374811f 0x11d2188c6251405 0x28d2191c37b070a)) (q (w 0xe543b4434b88fe 0x15321b4c42b075e 0x7f403c43498692 0x58e104816286ef) (w 0x1de21bcc0030199 0x291a1c5c7a309de 0xe3e221859f07d2 0x11fc3d088ef00e5))))) (q (q (q (q (w 0x17443843a788f6 0x86417181de80bb 0x5bc0ae86f50e96 0x17ec39782970696) (w 0x37419641df8e46 0x1cbc053809d0756 0xca44b288af0e96 0x55c0c2818f071e)) (q (w 0x1743d0844303be 0x172c04f87ab074e 0xfa42db859b0602 0x13bc3d188290f52) (w 0x1ea202ec48f0e22 0x376414809d8516 0x77e17485df0c29 0x1743ca890101b9))) (q (q (w 0x1a2c2b4892480bb 0xcb6286863c81bb 0x6ac21c80210825 0x1ea4281850f0bfe) (w 0x16ac283863d09a2 0xe9e29f84c509ae 0x173a1bbc3bd06ed 0x93c3d4859902d2)) (q (w 0xebe2db879e8753 0x125c43d43a98752 0x1d2c19583c48763 0x149404f81030f2e) (w 0xec41a6887b07c6 0x17243d083690872 0xebc3cf83e90716 0x4c01487da8657)))) (q (q (q (w 0xffc1fe8417107e 0x1af435d888f1092 0x1e7c1f4847f0946 0xf0419587ab06d3) (w 0x93c3d485990872 0xebc07b812f0f42 0x10e41e083688657 0x4bc3d087a90b32)) (q (w 0x11cc1d483af01ee 0x1de2097c79d049e 0xb1c3cb862700ba 0x4bc3d5879f10f6) (w 0x10b41d4832b0f2a 0x16641ca846f08e6 0x1763ce824f0f52 0x17602e83df10f5))) (q (q (w 0xe5422783c90ed1 0x13142ba412f80ba 0x1eaa195c3430b56 0x1e5c2e5809f074e) (w 0x1de427189010686 0x12ac35e884f0b9e 0xcac1f186f502de 0x16641ca84390782)) (q (w 0x1e8412787a90b6e 0x1cbc1f8879f025e 0x1aca097c05d08ae 0x4bc1c543698b92) (w 0xf2c195885e825f 0xe5402e812f0ed2 0x143c31e405d849e 0x6240378014825f)))))) (q (q (q (q (q (w 0x14c0344015841a 0x110c1f484f880d3 0x65410c808480df 0x260048378810b) (w 0x10520c4c6271419 0x232c01b420d8c3e 0x7e60fc80788657 0xc2616882690611)) (q (w 0xf32183c6e1060d 0x11fc25488611092 0x3b407386a086f3 0xa240ec8862874f) (w 0x33e2db80ce83b3 0xe8e2e583550745 0xea641684f10f21 0x13140d384cd0a1e))) (q (q (w 0xfd448b43af8b5a 0xcec3eb877303a2 0x15021d8c5cb0a36 0x24404986650512) (w 0xf1611085cb0b2a 0xa3c14982ff0cc9 0x99217fc1d1078a 0x17940fd85950126)) (q (w 0x72c0d885190dba 0x172c1d8837f05fe 0x194c35c85ad0442 0x72e1d784c50746) (w 0x6c436e81fb04c9 0xa2433242ff8b96 0xa2404989d48513 0x1992048c5ad0122)))) (q (q (q (w 0x165414782931376 0x88426285cb0122 0xa7c39c40918b5a 0x79c11e40938f8e) (w 0x6c40e881a7099a 0x2442d68221098a 0x8840458260847b 0x90a130c5cb047a)) (q (w 0x16b40d384cd03ce 0x79c03581d083cf 0x24411e84e104c2 0x1ae11084c50b96) (w 0x139415681b50705 0x13142e586530cd2 0x1daa048c06b0442 0x1adc35c86c90606))) (q (q (w 0x194c1d186a10da6 0xe8a11ec4c500d6 0xcc42654243898a 0x194c04882430a16) (w 0x98603585ad098a 0x9fc013423d847a 0x1ae435b869f0d92 0xd3427281b50ca6)) (q (w 0x1ac26285cb047a 0xb6c10a423d84c2 0x194c03583af0d72 0xbca144c4c50442) (w 0x2642b584870886 0x1b243b58751034e 0x199435086d3066a 0x13942a181b5129a))))) (q (q (q (q (w 0x172c04886690fae 0x884329806b0b5a 0x8f41308289098a 0x110c051877e847b) (w 0x1c6403e877308fe 0xe24364876b01a2 0xe0c350837d0da6 0x8544ea83870ca6)) (q (w 0x884262830105c6 0x107203ec06b0b5a 0x1a7c2cf80a384fe 0x6d435b86a10da6) (w 0x172c329866909ca 0x1f40358221098a 0x1f1414a407d847a 0x1d9c048864f03a2))) (q (q (w 0xbb42d682210b96 0x1ff2048c4c50e1a 0x194c1d786b901e2 0x131411e807d0122) (w 0x194c199407d80d6 0x138426f81b50123 0x3c603584c50b96 0x16c404a864f0fe9)) (q (w 0x98436685d90a66 0x16b411084c50e1a 0xe8c241409581e2 0xdfc28d8575099a) (w 0x172c4a3859507ee 0x1ac2d68221098a 0x8560788525012a 0x134401183a30661)))) (q (q (q (w 0x88426281a703ce 0x173a011c06b0b5a 0x16f403e823d8702 0x1b4c36486b90b3e) (w 0x25403582430d42 0x13143298023042a 0x1f9401d80908047 0x131401181b105fe)) (q (w 0x162011c06b0442 0x25b419840598b5a 0xb3c367407d89a2 0x16b403e81a90123) (w 0x79c20284d080fb 0x18442d88595034e 0xec17f826512f2 0x131403e81b50fca))) (q (q (w 0x8c03585ad0442 0xe6a03ec0f10b96 0xdac21287190506 0x1a7c285854b0396) (w 0xd0c19986d30996 0x3c403e83a30ca6 0x1ac2d684c50046 0x1ae27187148047)) (q (w 0x1c7203ec0ed04ad 0x15ca04ac71b1052 0x10a2054c2350152 0x21c2078c3eb087e) (w 0x7c3c885b70002 0x265c03a41b18f0a 0xd0c09740758b5e 0xbe40d5412f8b56)))))))) (q (q (q (q (q (q (q (w 0x10942648343025e 0xd1c0bd811c836b 0x6ac06180530fba 0x132c1cf81e30aea) (w 0x1314264834301b6 0x3ac2f384250b56 0x190a03ac5cb00ea 0x80435a40db850e)) (q (w 0x68a08ec16b0612 0xaf40c082e111c6 0x4740e3873908ca 0x7c34a81530ea6) (w 0x3dc376862b1052 0x1bb431584c6823b 0x14442fc415381ee 0x14c4309870b0912))) (q (q (w 0x47440185d90b8e 0x92450781530f8e 0x20a42f380f70dda 0xc7208ec62b003e) (w 0x9b41754153830a 0x114021863e8303 0x49e2d58126838f 0x22620e5c82b0719)) (q (w 0x16ac12a41e388b6 0x856210868283cf 0x18ea11ac5df056d 0x16f403642438c5a) (w 0x27e2e4809e80db 0x2a20b9c27d02e5 0x13d406d40a98542 0x92627b866c81b7)))) (q (q (q (w 0x6f2055c0eb0155 0x168416b41bd8c62 0x9861c088f484ab 0xd3c12a850307cd) (w 0xa6c427833907f6 0x18c40cc807284ab 0x9b619f832c80e7 0xa3e31285df0721)) (q (w 0x664039842b0e9d 0xa5626c889a8527 0x138214fc6d70621 0x171c2c4894703da) (w 0xab61e783be8543 0xc3215bc0070121 0x36c143813101e2 0x148409c834b0d7a))) (q (q (w 0x110c1c780cb0a3e 0x174c2de82f70652 0x4c6060823a81e3 0xaf6414801f0ff5) (w 0x31432542d7900e 0x11244c142e180aa 0x12439f829705d7 0x922179c221145a)) (q (w 0x7ac1d581d5050e 0xca44298a370272 0x174c23f85bd01e2 0x2f432a40f18886) (w 0x5740b2873f0e02 0x225a17cc81102ae 0x110c17c80f11386 0x174c2cc82f30ff6))))) (q (q (q (q (w 0x8b43f182bd1042 0x208c23f85bd0602 0x1e0a179c8110d56 0x1dca17cc791003e) (w 0xbfe2bc85df04da 0x486249817b0241 0x5120bdc0470e09 0xde2181c3f1089e)) (q (w 0xc2632e86610d8a 0x22b2186c59b1159 0x20c42cd832d89c6 0xc341378790867f) (w 0x1d6c45643478f7e 0x208414487a9069f 0x1f4c1a3879109de 0xa26418859b067e))) (q (q (w 0x1a140db81df0ee5 0x14942e38627013e 0xcfe27185ce83bf 0x13fc1b381df0fa6) (w 0x13bc41084c5007a 0x16dc14487910752 0x5ec13141df8b36 0x86a0bdc3c107c6)) (q (w 0x189c501421b80a6 0x6b42c9877284c7 0x15943a285c308ae 0x3ec456816d0ace) (w 0x20c423f81370cba 0x203440b849701b2 0xa9c21083630f7e 0xfcc05c83170046)))) (q (q (q (w 0x10402886b90356 0x9b409784c90506 0xea41a1835b0b56 0x1463c884ef1042) (w 0x20c423f8945039d 0x1d14093816d0b8e 0x10e422b842d044a 0x130c00887bf0d72)) (q (w 0xd0c26280230ca6 0xc6205cc3f1069a 0x11fc3af88310e6e 0x1ff43af40fb8902) (w 0x34406c80d50f7e 0x5b405080fb01f2 0x115c216842b0e8a 0x1ea40d58021054e))) (q (q (w 0x20343b983f10172 0x4a41b7834d06a2 0x4bc136835b00a2 0xfe42d584c90686) (w 0xea41f184ef1042 0x2032028c7910506 0x14406ac80103be 0x4ec40040518e4e)) (q (w 0xf8c028880d03be 0x842e040518752 0xd543b986b907e2 0x86c1ba83710796) (w 0xd0c26484250202 0x5ea07cc5ab04da 0x10ac3a280fb0142 0xa9c3d48457085a)))))) (q (q (q (q (q (w 0x4bc26480210352 0xfc41ef88170506 0x16ac13683cb0ee6 0x1852050c1df1002) (w 0x4dc41885c705fe 0x604046865d0596 0x2840d580230f7e 0x152c2a7881702ea)) (q (w 0x4bc26483df0796 0xa0c1a185ab0c7a 0x1c9c0288705008e 0x20840ef880101f2) (w 0x2361d4879109de 0x124c14c81030455 0x6ac093875f000a 0xd3405c83f1108e))) (q (q (w 0x125c29282ff0ee6 0x13141b385c7007a 0x16ac136812f0992 0x14438280470506) (w 0x77c40080f90e4e 0xea43c884ef1042 0x60409b865c800b 0xfc409340a18506)) (q (w 0x7443b982270bc6 0x13142e587d70676 0x2e62d5826d025e 0x1c1400280a11061) (w 0x1efc07c872700a2 0x20840ef88010172 0x161d4879109de 0xc0c21083bb0ee5)))) (q (q (q (w 0x9b40468005102e 0x77c40085ab0686 0x1e4427788210752 0x15f41204005901a) (w 0x158423f841a80a3 0x8c403408d8aca 0x2e6277879f0143 0x65448540f984f2)) (q (w 0x163c3f6825881f7 0x1a3c36083788207 0x5a41cd41298d12 0x4de07b86ed0f52) (w 0x4ee318818b0eed 0x1ea209bc1370f3d 0x1c443ce824f00ea 0x64c1f04075826e))) (q (q (w 0x1e741c081630dea 0x1d43a5416384c2 0x93c3d487ab02c6 0x1d609b871104c2) (w 0x45405982310f01 0x4dc388842313ae 0x1d43cb88ef0236 0x1c443cf82610f3a)) (q (w 0x22b203ac7a1026e 0x2ce02787ab04fe 0x110c0b280f112c9 0xb8c0a640f187d2) (w 0x3c43a580eb030a 0x12843cc86f500ee 0x1de3cf87970f56 0x3ac3fe81e50155))))) (q (q (q (q (w 0x154042808300f2 0x1dc1f181950432 0x172c26b833b0fae 0x1e5c027879d00ea) (w 0xe8c09b87110166 0x21ec12787a9098a 0x13c097887a809f 0x1740b040759026)) (q (w 0x275c061887b036a 0x4dc388804f00ea 0x1760518796809f 0x93c3d48599009e) (w 0xa32027c7790f3e 0x17203ac1d1128e 0x1de4027887b013e 0x93c3d485990f3e))) (q (q (w 0xf8c361404f8716 0x93c04e405d8432 0x13c3ca87791202 0x1de0f4891e809f) (w 0x28203cc67d0a85 0x156a04ec6570b6a 0x14ac1e7861903b2 0x11442308a21091a)) (q (w 0x176432d850b073a 0x28e0ed804e8143 0x171c29284c502ed 0x2ce2a1804e8157) (w 0xa7a061c717100d 0xacc02740f187be 0x150c0d3823a8237 0x16209bc2e705ba)))) (q (q (q (w 0x110c4ff4059898a 0x1114400414d8e72 0x5360a6844902c3 0xe3a0b1c023009d) (w 0x1594457416d88fe 0xa5c158814d0696 0x1ffa0a6c47f01aa 0x1ffa0bac01f1052)) (q (w 0x9a0bbc80b04c2 0xd4c1b5417b84e2 0x64e24083728303 0x202c0ba839b1059) (w 0x6d4137878e836b 0x796137839a839f 0x1ef402780230395 0x1d6c0da41cf839e))) (q (q (w 0x16741a741b5839e 0x16dc2da8806839f 0x86e06785ce83d3 0xf7c1b7835901e2) (w 0x6413d859906f6 0x35440483410006 0x98438e4227804a 0x4f2118c71b0457)) (q (w 0x14e1a0842700a6 0x62c36886ab0435 0x8c4113804f0c3a 0xe0401280d50b32) (w 0x1a141ac405380a6 0x116c09d836d093e 0xdfc029842103c6 0xc1ef863106f6))))))) (q (q (q (q (w 0x8d41d0800680a7 0x4f2113c63105ca 0x1c227840d002e 0x42209ec3450842) (w 0xc4c0f0410986a2 0x13040c586d10aba 0x18c401983b500e6 0x4f4084800307be)) (q (w 0x108400d8421068a 0x166410d401b87be 0x3541138381027b 0x98440141e1804a) (w 0x6c0f0421b901e 0x86a00dc1b500a6 0x14e01280d5004e 0x68e51082610345))) (q (q (w 0x14c17282350742 0xe6c00241e18c62 0x201a118c025044f 0x1e141ec84ef06a2) (w 0xc0c510842107be 0xe040da81e10462 0x8c6210834883c3 0x8d640382610ff5)) (q (w 0x3c4029c38100a5 0x9060458231046a 0x10841c0813d01a9 0x3c601280f11396) (w 0x3c411a84210679 0x9041be803b005a 0xe407940f187be 0x66404584e9093e)))) (q (q (q (w 0x116c12e82310276 0x18c4210845f03c6 0x293a045c37f06f6 0x9406a85990702) (w 0x8d2045c08b01e2 0x9406a8599149e 0x14e02986850702 0x8540dc81f704a5)) (q (w 0x8a41f9868509b6 0xb9435580cd0012 0x8c409d8199093e 0x117c0f1845b04ba) (w 0xdfc04580530842 0x18c400d81e106f6 0xfa40ee401b836a 0x22e22484be80a7))) (q (w 0x42c2b685691209 0x43c01340f184f6 0xac40bf89f281e7 0x1b640d9818c8277) (w 0xb8c158813b041e 0x1cfc277872c8277 0x4ee02780230276 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,466984),(2,2064508),(3,119860593524869),(4,810733705035423879),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(8,8117553797861740028052),(10,515044718680813029445344657553),(13,123708011634800),(14,548888),(15,16980287575),(17,15503646901),(18,139103321989303),(19,8523849784),(24,118761216049287),(25,126458804101254),(26,8191223664072585371801),(27,9408965508355497320620),(28,1148524020133961863),(30,140203907670151),(31,1777731),(33,84628017358716988960219143),(34,84626873593025476553809925),(36,959370086871089305),(39,1474612),(40,116010624778388),(41,292183169117068169095143464982),(44,132506654777517),(45,1139534963693486212),(46,8892199926227688104071),(47,139104396042404),(49,140204713058524),(50,14093884498192559169598),(52,116008745582729),(53,105563317280792),(54,572004985190408223),(55,37783285731455555479003161),(56,67103020796430335752716433),(57,1085491220154163353),(58,631423173033954123608812273836),(59,130302598029444),(60,5213094309532466498054025662046344),(62,1040432131183157383),(63,8043730788922128744582),(64,1139530566720929996),(66,72845455346594921403482248),(67,120960574726297),(69,38388006981253790800535581),(70,12618144967897949855766),(71,896314743211597958),(72,131951194325124),(73,7822284264151601283133),(74,139102449238040),(75,20771581045703950444968154482511970326),(77,14942159953224739758086),(78,12147679318),(79,1148550411634352311),(80,9445881522748665897046),(81,1148550409083945012),(82,4612122914324849532953),(84,562996686424023069),(85,1148550411634262190),(86,15717068780756244143063044),(89,106115557081140),(90,11806488200064943972400),(92,100611085729833),(93,869294245831483545),(97,9408979020801498726486),(101,12987070831177568526368),(103,2080887),(105,292182262238096376660257570835),(106,16913170556),(107,96716463898126237114302493),(109,32945590051500394952376348),(110,11843372710703680684092),(112,69826773442585),(113,47834460512281),(114,4949452701289496719503134567071772),(119,959367336615452819),(120,563003283292266521),(121,8523849753),(124,100611085770793),(125,972883632652992657),(128,14295441555),(129,959382732261458057),(130,309520072655047512638869700640),(132,8892371098751481798852),(133,7919280153),(135,466969),(136,720660063086346375),(137,8523259929),(140,132505782591621),(141,139101174472756),(142,76473450461724038123675673),(143,9445881510650816422063),(144,77077101530108245583274134),(146,68010157747890537482051728),(147,9224480049370997866674),(148,11843381705806361255968),(149,12987079838376689066064),(150,544759509646406076895413289100),(151,132506655039661),(152,846776246755074181),(155,869299743590965396),(156,314473646569853338256736239648),(157,8892199938872071061532),(159,5111711971772587458231506138464396),(161,139649050722388),(162,123709823819986),(163,123709823819924),(166,343039854313167320989915162778831717400598),(168,12618104422856248205331),(169,7121298999746992791705),(170,7919280169),(175,711654505246302225),(176,9298113844446847803421),(177,15503646772),(180,12080840761),(182,38388006895679902000087060),(185,10330469437794794242065),(186,139104327958615),(187,131956496564336),(189,69827377422361),(190,38386863053418398090657824),(192,972891882614456455),(196,9408924972110560370878),(201,12618009843415648755743),(203,14093884498192089227295),(205,9445881516150320775343),(207,7785087031),(209,1013429777154556108),(216,1744936),(218,1966192),(222,8892344059559182336159),(225,1769972931565568044),(227,65968618580936988838469941244926828562),(228,16107864148),(229,1966310),(230,925782),(231,1040437),(232,12483674284),(233,126455716831366),(236,12819341489),(237,1148550409084117152),(239,138546787311701),(242,68725315657769),(243,120960574963865),(244,1884279),(247,139102449483830),(248,29319845718422571293335581),(252,927846537203146886),(255,1153027619626934417),(257,96718751334929821461717024),(258,100065759141941),(259,16106831913),(261,815235655193903188),(262,1148557009375371469),(264,74356280566225577106915463),(265,5704785975),(269,139653077958782),(270,14905541226988472623148),(271,711652314142908550),(275,16912146488),(277,123705259368472),(279,73752555643291296035217556),(282,126458938425446),(285,103366241058964),(286,15100461172),(289,139104395731132),(290,139103254085719),(292,33854018585804027250196524),(293,314473645684251975838515740710),(294,11437508280944943357974),(296,83568655540277),(297,9445881518350417797303),(298,1032479774832127383070377943061),(299,1040432131183132807),(300,116011631542404),(301,140204713058492),(303,124807321936022),(304,15100207189),(305,9408924972109620846768),(310,134156593717453),(313,1148550411634622662),(314,37782326446705681700921364),(315,990910679572783237),(325,8389066807),(327,1148550411634614491),(328,1884246),(329,9445818456959243264153),(330,7748727257969816292320171864547410),(336,9408970011955728621740),(337,9002984002601855688837),(339,120960574963860),(340,15436775508),(342,72846562295392469364818062),(346,9335137988668292710604),(347,8855419053362740609158),(348,9445602263833949544608),(349,77380587498748243787415740),(350,139103656788055),(351,67405731983802640153305221),(352,8117540287063797563573),(353,1135012671898681500),(354,105565330546729),(355,7785160759),(356,1153060609002537147),(359,80273342496881),(361,824242854582845526),(363,16980426854),(365,106115691372716),(366,106115691282591),(367,140200686117036),(368,959366237170901137),(373,309521886338924840860153798685),(374,105015642783903),(375,8389140535),(376,9371513496330056687701),(377,38219848616467719518974060459216003103),(378,972894629581193348),(379,38388006945224996063715360),(380,68175560081448),(381,8301750989632757203089),(382,972894630655205523),(385,15101288661),(387,14130498728526183071776),(388,10367642179909597126688),(390,8523522104),(391,132506251894917),(392,9408924972110761820336),(394,9076834016645281628334),(397,972865490711117959),(401,1135030266232430748),(404,314474553264276597673174933536),(405,77078245457959033134047404),(406,8523776065),(407,15385147560759206117436),(408,108311694327940),(409,109411205955716),(410,116008275722372),(411,124804368744580),(413,1108018014988288207),(415,7919796289),(421,314474553190431071833931874336),(427,9445746397716005167311),(428,126457663250566),(430,7674638256168789745806),(431,9445881521099197178046),(434,5839167528),(436,9408924967160811806892),(443,131402243891334),(446,112709740839044),(449,113809252466820),(451,8523251546600475189401),(452,120406322233476),(457,8302025743848468381855),(461,8389320760),(462,1153060609606951100),(466,1153061706366836926),(467,7822243730107432730708),(468,16913399932),(481,123709689569415),(488,9445818439364641202336),(494,72845344589573134576918664),(502,945889557857517472536567668761),(512,5839003701),(518,990910679573102740),(526,7785340984),(536,5192923324204827137583255054090392),(539,100617461899397),(556,9335151509363181977757),(568,9445872513898264404125),(578,139648580722783),(584,139104396001476),(587,140203907670214),(589,139653010940062),(590,130857387475110),(606,9445746396616225054880),(612,15503892644),(615,15839297700),(618,5838929973),(625,532537),(627,14093884498193632993367),(633,139104395755684),(637,1148557009375445188),(638,9445881521099398504638),(639,140203907670182),(642,9335151509363719110844),(652,140203236188335),(670,1144045712428351662),(673,106115557138606),(675,5111771402567281864138860839272596),(713,132506654990502),(728,140200551833772),(736,118761551708308),(747,7121289985950399848601),(750,2576128490155799620174094575067180),(756,1040450274332835975),(762,849265253923603832262216835094),(767,1711437685778645084),(768,126458870366249),(774,1589840494832894014),(788,1157565304919687264),(794,1153061708514320560),(796,17047142519),(798,134156258173124),(799,1787965337157812228),(800,1783483730447679532),(808,3547447),(809,15168086149),(810,720660063086346385),(811,1491063),(812,68727396032553),(815,3449113),(816,3547417),(817,96717644530288698296041501),(818,1098981675453816980),(819,14942340130748496445506),(820,9076694401208206639236),(823,9445602264933125587089),(824,3416373),(827,77380661380312225092722871),(832,3252537),(834,1148550411634450625),(840,3547457),(844,1022438075987951764),(846,14610298737421724516418),(849,9408924967160811806901),(852,1153054011731583152),(853,1148524020133961878),(854,1017934476562047109),(856,15436873824),(859,864771401797632064),(860,1134987379439861884),(863,5838905369),(864,3514721),(867,2398355975300804935697),(868,1143994578694602878),(873,80273342496854),(874,819735405523927094),(875,1148550411634352305),(876,132504104681649),(877,1035908187637710950),(886,1139537711398584407),(887,711654512695975969),(892,117112082473108),(907,1148557009375518910),(908,684627416702812184),(921,864776896871931929),(922,132506252386440),(928,7969952822025031950489),(936,711649014467035166),(941,466997),(945,1085497264380436561),(946,1085494518890045575),(950,102763306875732796166021140),(952,118761551470739),(963,16107962464),(966,869283249036443676),(973,64878971117609),(983,1085498366040055973),(984,118761551691912),(993,1008926177124515936),(999,135802303979668),(1012,100065759207481),(1015,47834460594201),(1034,139653412798505),(1042,15436283928),(1044,16979255381),(1050,7919542328),(1052,1107989974220185750),(1055,12618104422856248696854),(1056,966709),(1058,17047535742),(1060,3383639),(1062,14093884498192760234015),(1063,3416445),(1065,309521886338974382107604516896),(1066,9408979020804653899959),(1072,3383679),(1076,972894631594729605),(1082,131951596216344),(1083,77380661420849018577494191),(1088,314473646569911886701293961248),(1089,712757),(1090,119307280056404),(1091,115154464233165297031725092),(1092,7919304757),(1093,1139531116745236676),(1095,3416405),(1107,9445881522748867313852),(1108,14093884496543291547703),(1110,8523776056),(1111,292183169190877664491052728342),(1114,689132662241525788),(1117,972894631258988692),(1122,8855126288044705611828),(1131,9445881489758954447001),(1139,7919378485),(1142,3514709),(1144,139104396099809),(1145,14130768977492932526140),(1146,5839167544),(1151,7822108621017824526366),(1155,2535603292888287675761057946026020),(1162,15168348324),(1164,3449175),(1171,309521886338924840862301519904),(1177,3514711),(1185,1153054011731607725),(1197,633902378359572642189098238086),(1198,9408947493956786569375),(1200,9224227824150620070042),(1201,93694961046367352297668639),(1202,38386973855493775927328800),(1203,9445881522749001547966),(1204,12618144956902162473030),(1234,131953609588777),(1239,314474553190408551085203972127),(1240,1148524020133937318),(1247,16913170549),(1255,1040435979809603759),(1257,1720444884831944766),(1258,1040435979809628310),(1260,134156593676493),(1266,314474553264218049228617269280),(1289,7121262964898364047376),(1290,9371815281487770419216),(1296,119860593524822),(1297,9408947493957323702462),(1310,77379074744117759553290256),(1313,1945608371512672288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2611882 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2092079c0f30009 0x45209ec04f0046 0x5fe0ab86ef017a 0xb6407c84ef05e5) (w 0x9c3408687050a 0x7544ea86410386 0xb2c14384f703d6 0x4e44408853124e)) (q (w 0x16cc02782470602 0x4f407cc5d30b32 0x63c0438738831b 0x110c22488b5022a) (w 0x3ec0bf818d0872 0x1814027813d090a 0x112405d873881f7 0x1bba0bfc04f0886))) (q (q (w 0x55c11086550176 0xef412b853c831b 0x1dc2ac81fd06ee 0x8641f180850106) (w 0x30405e810d0dde 0x5fc07c8157031a 0x88424280fb084a 0x1de027813d0c0a)) (q (w 0xf8c02a807902a5 0x1c0203cc1850432 0x4ec0b786f309de 0x3940bf4083836a) (w 0x61421c84430892 0xe1c04180f8810b 0x2140c283d100f2 0x1dc17188390aee)))) (q (q (q (w 0x13c11081b5027a 0x11ec01a40798036 0x13c09e807700f2 0x14a01ac1b50036) (w 0xe9c3a8800f0886 0x3b407580d105a6 0x112439c400f81ce 0x16b433240538886)) (q (w 0x53421c808680ef 0xa5c2cc85b30696 0x1e421b86d280f3 0x3440ab80ff00ee) (w 0x1cea041c0e701da 0xac414b875505d6 0xb8421b800e810b 0xac404280790dde))) (q (q (w 0x3442e985990b66 0x1e630280eb090a 0x16cc00780c100ed 0x1e405d82210092) (w 0x1409e80350106 0x3e027822101e6 0x6c00780230d61 0x1b5c0e9400f809e)) (q (w 0x47c3584035863e 0xe44d880350a86 0x88440c82e50c52 0x151c02989268093) (w 0x1407f81070b32 0xf8c2ae407782ae 0x17442198077033a 0x94c23d81490b16))))) (q (q (q (q (w 0x76c35186ab12b6 0xac414b82210c4e 0xa9436c82af05b6 0x21142a181f7035e) (w 0x8842a182db139e 0x2112024c2af0092 0xb6c4e782211362 0x88415780490a86)) (q (w 0x8e01188448093 0x189c01c80351361 0x3c024802305ca 0x13c110801b036a) (w 0x8e1598242801f 0x3e0da804f001e 0x1d201ac2451009 0x5440e340398a32))) (q (q (w 0x1ce4414873a8093 0x77c2cf876c80eb 0xfc411740779052 0x20e017849c80f3) (w 0xf541e483c300fd 0x3400582b6810b 0x1f1c41487c8810f 0x1fe005807e81a3)) (q (w 0x21a072c60d0949 0x218414a408787aa 0xff2073c5bb1092 0x13a076c3e90886) (w 0xd943c240f38562 0xbe207cc1b10f06 0x42e7839b0b36 0x125403840fb8b6e)))) (q (q (q (w 0x326064804e80e3 0x9d205ec0bd009d 0x89402740ff8536 0x8e011804e820f) (w 0x20a43c1826f1112 0x20a4154410d8b8a 0xacc12181c8823f 0x3dc08f86ed1052)) (q (w 0x1ffc27882f88277 0x1bac1f68035023a 0x93433d86511266 0x4ec06882d101c2) (w 0x20a413880d90bce 0x8fc02740d1823e 0x476152804e81c3 0x13a08fc2af009d))) (q (q (w 0x8ec02740c5818a 0x33611680cc8277 0x13a058c0b1009d 0x16b402740c18182) (w 0x526110804e827b 0x13a0a6c237009d 0xaac02741518446 0x5fe0d3804e82a7)) (q (w 0x6aa0c6c1a9009d 0x8b4161418f845a 0x69e11c804e833b 0x13a0d4c741009d) (w 0x1dc402741ab8cde 0x6c6434804e835f 0x13a0d9ca3d009d 0x82c02741b983fe)))))) (q (q (q (q (q (w 0x71e11682588387 0x13a0b4c22d02d1 0x1f3c02740bb8176 0x16e116805a83a7) (w 0x10c20edc653009d 0x6f402741dd845a 0x4fe116813e837b 0x13a0f0c2c1009d)) (q (w 0x4402741e385fa 0x2611680088023 0x40a0fbc2e1009d 0x1440274103845a) (w 0x4c6098804e80a3 0x13a04ec09d009d 0x8b417a4137826e 0x13e02c804e83fb))) (q (q (w 0x7e202cc6570b9d 0x2ac403414b8296 0x1fdc2cd823c83f3 0x166c02c41ff8cae) (w 0x73400d40598fee 0xf24043401b83fe 0x5600a80b2810f 0x5cc36383090bb9)) (q (w 0x10f40b5829d026a 0x197c0244135888e 0x126344868d1092 0x12433180d70439) (w 0x9f40b886670d3a 0x126223843d08fe 0x10c31f809b01a5 0x114166821d0c82)))) (q (q (q (w 0xc2433180d70406 0x9f40b880490252 0x4340e4404388fe 0x20a40ef40458fee) (w 0xe1423b84bc8093 0x4641ba409b86f6 0x259c0ec855681a7 0x133c1cc813e81af)) (q (w 0xf742868061042e 0xa6c12a832e80c3 0x202a07fc44301fe 0x1e1427884ef03f2) (w 0x31402886f8821b 0x45c01d837080a3 0x45c0c686d2822f 0xd0c08086f900d2))) (q (q (w 0x1460628051084a 0x173a083c10701c1 0x1443fb859b013a 0x2e43da411789c6) (w 0x201c275800e8173 0x45e08b87c902c6 0x2742e7826f0f09 0x1ed402887f70b36)) (q (w 0x13bc3c24051822e 0x202c04f8290813b 0xe9451041178f92 0xd7c2ef82630d52) (w 0x13bc40386d70a4a 0x43208cc7850c4e 0x45c3e4811905d2 0x62c0de410d9016))))) (q (q (q (q (w 0x2fe05f86f8822f 0x40403484250f61 0xe5c1d6807e8233 0xd0c2d584cb06e2) (w 0x1a41f8858f084a 0x72a034c1190202 0x404048804d0bd2 0x1a42d584250546)) (q (w 0x13419941198686 0x2222094c37506d6 0x17a43ad813f83d2 0x109403481a9009a) (w 0x16c23a404d8686 0xf7c0268389066e 0xa8c08c8129072a 0x1a40d480bf03ce))) (q (q (w 0xd0c2d58101084a 0x16e15a8474809b 0x1cec40680f10e39 0x170400b805680d3) (w 0xf8c1e5805b07e2 0xdc41b5839507be 0x22b205fc04d0686 0x171c2e58143040a)) (q (w 0x10b42e0808f024e 0x1324136847507e2 0xfe400f832306b2 0x167405f804d0b56) (w 0x7a408540f18942 0x1a438e850b0c7a 0x1341a185ab01e2 0x40622e803481e3)))) (q (q (q (w 0x9c09385c71031 0xfc421685c1011e 0xd64264826d08ea 0x205c38f832304f6) (w 0x40405f804d0b56 0x424148408f81e2 0x1afc18183431442 0x1702078c08f08b6)) (q (w 0x4061a180170206 0x3c400681091049 0xc0c22d81010666 0x1341a1808f0e6a) (w 0x9b41ac408f817e 0x240fe40bf86f6 0x26026808f0006 0x163c1f986ad0199))) (q (q (w 0x16ac004840b081a 0x71a004c04d0686 0xd0c2d5840b04ee 0xd0c0e3408f8012) (w 0x2c1e5818081e3 0xdac1f180568207 0x170405b833306e2 0x115c081804d01e2)) (q (w 0xd0c004808f08d2 0x15c08080d280af 0xd0c004808f08ae 0x40c0ed83828013) (w 0x170403c858f00fe 0x78c2d580c91176 0x16a02bc3430012 0xcd41b581e107be))))))) (q (q (q (q (q (q (w 0x78c199837d0706 0x1e602b83430012 0x23e08183d70061 0x2de0ed858f0361) (w 0x2dc1a1808f00f1 0x9c00240798012 0x173c2cc8004811f 0x34e412810f0193)) (q (w 0x222c02686690cae 0x2dc2c184c50b22 0x1e41a1800903c6 0x57c37786fe8203) (w 0x1ac2081c157029e 0x3f607e86611486 0x15c02688250206 0x10bc21c80990606))) (q (q (w 0x10ac26283e30782 0xfc42e0803103c2 0xdc4015802d0082 0x2dc03c83890202) (w 0x1061a1800903c6 0x10400082831049 0x1c82020c04d098a 0x50c27782830b8e)) (q (w 0x213c2ff80fb0736 0xfe400284ab0d7a 0xd5404185e881f7 0x55c19387328107) (w 0x1bf402380fc8203 0x1ac408080fb0f0a 0x16540418825021e 0x140c2a9854b0a9e)))) (q (q (q (w 0x2454265814d034e 0xc41e083e30082 0x78404c8439085a 0xfc444583890b82) (w 0x15c05b80790606 0xd0c2d5800903c6 0x7a40694009809a 0x27416b4031809a)) (q (w 0xc60188041803e 0x413782830e25 0x16642e585cf0003 0x142c2a5800509be) (w 0x131424b863d019e 0x1341a185ab0062 0x2222023c00906c2 0x115402d4057819e))) (q (q (w 0xfc403f405b88d6 0x9c40c407987e6 0xbc016826480ff 0xec108402d86de) (w 0xd41cd8816805f 0x1c7c402810f0107 0x27602680090842 0x2de287817f099d)) (q (w 0x91c000850b011d 0x9c41040d3809a 0xa4400f80f909de 0x16ac069863d0002) (w 0x34e123804d0686 0x407dc28b0009 0x3f600f804d048e 0x16a080c0010515))))) (q (q (q (q (w 0x187c03185550772 0xd0c285820d09f6 0x288a02dc0090842 0x40440640638b06) (w 0x203c026804700b6 0x34e07e824701a6 0xda4195819d12c1 0x177c22b842b085e)) (q (w 0x132409f40fd8b62 0x15a080c04d02d2 0x4fa02bc04d02d2 0x15c07e800706a2) (w 0xc00c836f017e 0x11c1a185ab031e 0x15e080804d02d2 0x4fa05fc60f0629))) (q (q (w 0x1340b48057025e 0x7c31e829080af 0xd0c2d580570a16 0x3f61cd87be80af) (w 0x5a402b87b5003e 0x9a02bc0d3009a 0x1f0400f87bf0002 0x6069804d0f6a)) (q (w 0x23c418839b101d 0x1ae087806a811f 0x3c0358041011d 0x14fc026800102c6) (w 0x1ac064400180ae 0x1340b1800f03d2 0x402d80570a7e 0x16c07e4041808e)))) (q (q (q (w 0x34c02087b5008e 0x104389810f0002 0x1c4a000c0d3009a 0xe6c069804d021e) (w 0x34c3da801f0f7e 0xcc29580628083 0x1ebc05f855e80af 0x132c267859103ae)) (q (w 0x16ac0e2812f0a1e 0x1042e480470686 0x222401e81e880c7 0x1a407780c70da6) (w 0x274026888304a2 0x16e023805b0082 0x2452016c02f0059 0xd0c0168591031e))) (q (q (w 0x18c2d885c9008e 0x18c0c7402f8082 0x15e02b835880d3 0x87c034825f1229) (w 0x16c402d804d005e 0xdba017c04100c6 0x8400b891500ae 0x11c1a1802f0006)) (q (w 0x5e02080630b62 0x18c00b84c50071 0x2420180410b56 0x5c0e78728802f) (w 0x5c067810b009a 0xdc4568142802f 0x5a41b78033076a 0x143c19d80030032)))))) (q (q (q (q (q (w 0x16142c5807901e2 0xa9c48a84cb13b2 0xfe42ce80170d32 0x11c02683430b56) (w 0x10a001c0410002 0x1f4c3828745026a 0x1c9c40688270f22 0x1474377802701ca)) (q (w 0x19c0d083bf025a 0x121424d804b0056 0x16c4176836f0286 0xb41a9803f0596) (w 0x1e4035850b066a 0x27640ed858507e6 0xa9c00889150996 0x1342d583f90d32))) (q (q (w 0x404e80470842 0x14fc0078343016e 0xc0b181e90292 0x89a004c0090082) (w 0x1c9c40687d30502 0xc29f800f009a 0x69c28240118082 0x16ac28584f30996)) (q (w 0x2400180010686 0x13403585ce8003 0xc007816303d2 0x442cc80410a7e) (w 0xb5418340018002 0x20a400d4003832e 0x134004c04507f2 0x1c7400f80948023)))) (q (q (q (w 0x13c407c40118022 0x46c1a182ba802f 0x24210845d0c5e 0x108418181dc8033) (w 0x11c415f80cc8043 0x162c1f9808506ae 0x51418181470042 0x2422e84210032)) (q (w 0x26317801101ee 0x1d12008c19506b9 0x203a00cc05302c2 0x1f02010c8031052) (w 0x1ed2015c7bf0bfe 0xb63db87b304c2 0x2600480250f69 0x203c004832d0f91))) (q (q (w 0x1fdc2cd862b0142 0x1e6a004c4a1013a 0x16e432c40258b72 0xc92019c7b7005f) (w 0x4f407040378db2 0xfe13780f88073 0x1062bd859101c1 0x10e383884d0de1)) (q (w 0x41a022c18d0261 0x167c1a5404b8162 0x16e074811080af 0x175c19085510995) (w 0x5fc09b80910662 0x1040c2805b027a 0x4f402540418276 0x382020c0450082))))) (q (q (q (q (w 0xc7a022c5790b1a 0x12e16f81d110ee 0x1140a8862702fe 0x16e09d803903a6) (w 0x1eca031c1e50f79 0x5c0314067805e 0x188c00280f900c7 0x14402281d30096)) (q (w 0x16c01c814902a2 0x6d2025c13b02fe 0x9bc036405b802e 0x1ae3ab87b700d3) (w 0x174c24280190271 0x206403580f88033 0x39c124406b80a2 0x7ac35d82870756))) (q (q (w 0x32c02b896503aa 0x55c4f282f70652 0x18fa03cc44307d2 0x36c0148641014e) (w 0x13d40ea81eb050e 0x15c4b288af0112 0x27940b682f70652 0x1bba042c44307d2)) (q (w 0x1b6410c81510176 0x4cc01480ac811f 0x20fc4b480890026 0x246403b80ed0bd6) (w 0x1b94373888f109e 0x23c18e82cb0c12 0x166c2218079010a 0x14407b801d0602)))) (q (q (q (w 0x1eca009c5d30a7e 0x4c026875300d2 0x1ac24285b701f2 0x144025805b0082) (w 0xec1db814a8027 0x15418e836f0022 0x285419c83c10caa 0x59407684a30086)) (q (w 0x223c35d86e902ae 0x1abc4248933115e 0x166406f819307d2 0x1f040a1876105e2) (w 0x4ec03584850026 0x10402885b70a7e 0x14fc007804b00b6 0x18b41ce401180b6))) (q (q (w 0x16c0228011000a 0xae40a880388023 0x16c00881990c62 0x26c24f40118276) (w 0x46c07a81af0146 0x1cc213819901e6 0x16c08b86310526 0x66418d8011022a)) (q (w 0x14c0824013884e 0xf042ef835f0d62 0x155c2ae84990a06 0xa5c059852d0336) (w 0x235c08d800501e6 0xb7c19281570c6a 0x167c02d86d9023e 0x46c002811d07f2)))))))) (q (q (q (q (q (q (q (w 0x3e200ec0130022 0x46c002800100ce 0x1200ec01d0022 0x7407c811b00c6) (w 0x1bfa00ec0510022 0x1bbc3ab873d02b2 0x1403180508053 0x9a01cc0f90236)) (q (w 0x7c43b0403b84de 0x192020c7c10e8e 0x121402085d311e6 0x10e2cf83e90886) (w 0x1cf43ab844d135d 0x167c02188190f6e 0x6540fb87f88087 0x5742e28018808b))) (q (q (w 0x1ce43d988030366 0x6ac02282cb03ee 0x1407980510372 0x7400980110236) (w 0x10a00cc19500f6 0x6d410c83250596 0x46c00280f3052e 0x5c00e80130022)) (q (w 0x6e40288019032a 0x6d416e80368033 0x5c008811d023e 0x11c0334037830a) (w 0xc940fd855d01f2 0x6d408e80b30db2 0x4408d8005002e 0x110c02b80408087)))) (q (q (q (w 0xa5c02883e900d6 0x10608d800501e6 0x1e34398803f00d9 0x3cc14b834b0892) (w 0x14408d80050b32 0x112406f8096808b 0x1143e087470ec2 0x3cc14b8051090a)) (q (w 0x1ac08d80050b32 0xa400e80410086 0x3cc0098019006e 0x1aa00cc6570022) (w 0x1e1a00ec0130c0a 0x4c00e88190c4e 0x189c01c401d8032 0x1d32014c0110032))) (q (q (w 0x166401d87310116 0xe60f287c0806f 0x7401480f9006e 0x14079829700a2) (w 0x5200ec0110236 0x4ac13686f70782 0x1ee4360813d02de 0x13bc13786df0e62)) (q (w 0xa5c1a580270bd6 0x562cc85d301e6 0x5422481e50e61 0x14079863301f2) (w 0x4400c80130236 0x560288605003a 0x1402880290071 0x5407c80110236))))) (q (q (q (q (w 0x9bc313807e802b 0x543db80f90f0e 0x46c00280130032 0x13c400740118022) (w 0x5b2008c01101f2 0x13bc07c401382de 0x1c040098822802b 0x1d640c2805d0146)) (q (w 0x1cfc3dc805303e2 0x31405e80991022 0xfa402480150022 0x144130853f001e) (w 0x140c50987628027 0x5b40b784e70256 0x1cc424b87c10056 0x1af436f85cf04de))) (q (q (w 0x1a9444788ed10c2 0x167c414807700a6 0x3e429f85b70092 0x2641aa80f90066) (w 0x12400880c5017a 0x144130853f001e 0x173a009c05b0026 0x4c36a8019807e)) (q (w 0x16dc02d853f001e 0x167c00880b10182 0x1f2009c0510092 0x8c07d401d8292) (w 0x5c46280f904de 0x70c3fd801d0f66 0x5400880c50026 0xba417280aa8023)))) (q (q (q (w 0x98c1d287c28027 0x18542ef86d70d52 0x189c29285c70026 0x1bf413086fa8027) (w 0x762718026802f 0x352014c0150469 0x7c0f7402b804e 0x9c36440338f6a)) (q (w 0xcc419b8490806f 0x21a01cc6b90122 0x1bc024403b87be 0x10e30f80d68083) (w 0xde36d8497006d 0x9c435b800f0da9 0x116167828104f6 0xccc13980150db5))) (q (q (w 0x6da023c091066e 0x13bc01b404b83e6 0x1adc19980f904fe 0xde04880390022) (w 0x9e401380470d91 0xde07c8039006e 0xdc38c80450735 0x200201bc6d30072)) (q (w 0x1c6a01cc26102f6 0x1802022c727003e 0x443e5404782c6 0xcfa029c26b04ce) (w 0x20a02bc5990b6e 0x17607c801104f2 0x1f2a029c0530515 0xd440b805d00ae)))))) (q (q (q (q (q (w 0xc444a182a0806b 0x2c003803680af 0xd44024007801a 0x360f488348017) (w 0xa5c14d825b01a9 0x4840388006806b 0x26fc2e7405d8306 0x2e005871e80c7)) (q (w 0x229a032c65711cd 0x171c30f88550086 0x26fc16340438a4a 0x13bc06180d480cf) (w 0x124165805b01f2 0x239c06e830a80d3 0x166c0b3844300d7 0x1004402406d8536))) (q (q (w 0x3e413f806900da 0x1ae14d806a80db 0x1842f581a5110d 0x1542b6856900ba) (w 0x1cec3aa88e701d6 0x166c02d86fd0e3a 0x3e413f83010bce 0x107405284430536)) (q (w 0x1ac0ab817900ca 0x166c22182750132 0x3e413f80a90596 0x15603680690536) (w 0x9fc02a88f51009 0x107405c405581f2 0x1a02ec27f0b36 0x4f44ae835113b2)))) (q (q (q (w 0x171c2928497098a 0x3e43a684ef0f72 0x17407c406180b6 0x44389405580aa) (w 0x1eb2032c2c500bb 0x58c3e6405d80ba 0x9e4032806b801e 0x13bc2db80410736)) (q (w 0x1962db81548083 0x104032806b00c1 0x14fc07c810d09de 0x15403482cb00b6) (w 0x1f2c00986008083 0x16c07c80550082 0x16e42cd80188027 0x38c00540138026))) (q (q (w 0x15c27e4019900a 0x8d41ef86250a4a 0x10602d80f909de 0x12a009c2cb0026) (w 0x1a01ec4ff007a 0x9fc006404b8bbe 0x3fc02f80d4801b 0x16dc1198805034a)) (q (w 0x1a2c33885cf0ada 0x166c02d8035060a 0x4e07c827f0026 0x3e413f841d0f69) (w 0x34009803582c6 0x3a006c0f90b36 0x13bc3dc87cd02aa 0x14fc08685b701f2))))) (q (q (q (q (w 0xecc025401380b6 0x624342849709fa 0x432025c7ad0c4e 0x15602d853f1106) (w 0x1540b1803d0095 0x16c00680130097 0x3607c859b004a 0xec33b40138052)) (q (w 0x4c292828f007a 0x34020805b0c4a 0x7040f485ce801b 0x4e006859b01f2) (w 0x1ed406a85a50085 0x166c024819f00b6 0x3e400681c10026 0x15a414d8906804b))) (q (q (w 0x110c2cd88e70ada 0x704009859b006a 0x9407c800d037e 0xa2c009805b0096) (w 0x3e400681c1004a 0x2c35f80468027 0x4c00c87b7100a 0xc4411a400b81f2)) (q (w 0x82400b83e509de 0x34100805b01f2 0x2c130810d0016 0x58a005c05b0a7e) (w 0x1fdc2db827f1112 0x2c07c84ef0ff6 0xf438b8066801b 0x1fec02d800d0f66)))) (q (q (q (w 0x3600580f909de 0x9e414180110e35 0x5e00582a88027 0x6600b803d00b5) (w 0x4c00c871700c5 0x5c07c800d0f8e 0x2c3fb85b700b6 0x1f1c02d8017013e)) (q (w 0xa005c00b001a 0xcc3df400382b6 0x4e0058020801b 0x203a00bc00b1005) (w 0x410340198016 0x6e00d87c88043 0x13c400c80011015 0x9ec20e811301f2))) (q (q (w 0x9626a871d0b3a 0x92014c0490089 0x502012c0f904f2 0x92019c0af0246) (w 0x122c0d14025809a 0x2c0678840806b 0x2341634025804a 0xea201dc0d90bea)) (q (w 0x8407c403d8002 0xb2200fc03d003e 0x1c72010c02502a6 0x21d201ec02500a2) (w 0x7a000c04d0002 0xfc026871d0736 0x9c4145801e807f 0x407c403f807e))))))) (q (q (q (q (q (w 0x107401f87b48003 0xc200fc01f0b32 0x43c012801f02c6 0xa5c22c40018002) (w 0x2040b880b500ea 0x1bac2c9817d0d22 0x92c45481ad0376 0x9b416385670ac6)) (q (w 0x9fc09e84ef057a 0x35428582d108fe 0x7e012800105de 0x9fc00f80270019) (w 0x4c07d87c0801b 0x2c07c827f001a 0x5d2006c03d0002 0x417780d509e2))) (q (q (w 0xf400680f9134a 0x4e01780f8801b 0x400887c70092 0x4c014401f804a) (w 0x3402e803d003e 0x402c400d804a 0x4e00680f70fd2 0x84c005803b1005)) (q (w 0x7c3f787b2803f 0x400980f70fd2 0xa2c4004013801a 0x94011401f84e2) (w 0x20d400087c7003e 0x2c31c800d04e2 0xc32009c0130002 0x3400fc0f90506)))) (q (q (q (w 0x4c3d9800b0f82 0x40e440138002 0x3413888350026 0x4e000800b0c72) (w 0x4c3d9801f0f81 0x36000800d0016 0x840e8852911e1 0x9402780050c56)) (q (w 0x68c14b8032800b 0x6b40dd8593016a 0xe4c01a40138322 0x194400989630ea6) (w 0x11ec4e986eb0d22 0x9b43fb84bb006e 0x221418783df0eca 0x1f1c168826b027a))) (q (q (w 0x64400b85d30022 0x1fec01280010ff2 0x4e000800d0ffe 0x7b415684ad0ab9) (w 0xd442c981b703ea 0x1c29383cf0eca 0x1fe4009846308a6 0x43ff87fb001a)) (q (w 0x1c23b83928027 0x23fc0c382fb024a 0x70c01b80030ea6 0xc3c3b2826d0fee) (w 0x4c39c8093110a 0x1fec07c80050bce 0x1f1c00b826b002a 0x1c6c3ff87f90022))))) (q (q (q (w 0x940068001027a 0x1601281628007 0xf2003c025001d 0xf2007c0030092) (w 0x46006805304c2 0x34008822b0e3d 0x2062001c00f0006 0xc0058271061a)) (q (w 0x3e00680010ff2 0x2c10d80d10011 0x86c01580098002 0x9a400780010016) (w 0xe400d40118006 0x4005821b0012 0x5dc00780030022 0xb2001c001001e))) (q (q (w 0x13c400680030002 0x14154400381f2 0x2052004c0010006 0x2c07c8003000a) (w 0x1fdc18680188017 0x3e401e827d0002 0x2400e8048801b 0x6000800b001a)) (q (w 0x13c427780070f99 0x407c8003000a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h52 h60 h64 h81 h84 h92 h100 h107 h114 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2611882 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4122,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1182,(R Z2141 u44 44),Z3209⟩,⟨Z403,(R u60 Z1413 60),Z2389,Z3583⟩,⟨Z593,Z1606,(R u101 (R u85 Z2746 85) 101),Z3911⟩,⟨Z807,(R u101 Z1892 101),(R u121 Z2935 121),(R Z4021 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4152,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u121 Z1265 121),(R u100 Z2260 100),Z3293⟩,⟨Z471,Z1519,Z2435,Z3670⟩,⟨Z648,(R Z1655 u92 92),Z2815,Z3933⟩,⟨Z828,(R u101 Z1940 101),(R u57 Z2953 57),Z4041⟩⟩,⟨⟨Z141,(R Z1338 u92 92),Z2340,Z3322⟩,⟨Z499,Z1548,Z2486,Z3762⟩,⟨Z720,(R u100 Z1751 100),(R u52 Z2860 52),Z3956⟩,⟨(R u52 Z1007 52),Z2011,(R u57 Z3013 57),Z4064⟩⟩,⟨⟨Z288,(R Z1391 u92 92),Z2369,Z3439⟩,⟨Z532,Z1584,(R Z2642 u116 116),Z3880⟩,⟨Z784,(R u100 Z1849 100),(R u57 Z2914 57),Z3980⟩,⟨(R u85 Z1108 85),(R u100 Z2055 100),(R u121 Z3144 121),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4128 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1199,Z2161,(R Z3234 u64 64)⟩,⟨(R u1 Z408 1),(R u85 Z1475 85),Z2411,Z3614⟩,⟨Z602,(R Z1631 u64 64),(R Z2776 u50 50),Z3918⟩,⟨Z811,(R u101 Z1898 101),(R u121 Z2939 121),(R Z4027 u84 84)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4159,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u121 Z1277 121),Z2299,Z3300⟩,⟨Z478,Z1530,(R (R Z2460 u44 44) u64 64),Z3710⟩,⟨(R Z668 u69 69),Z1659,Z2839,Z3939⟩,⟨(R u114 Z929 114),(R u37 Z1961 37),(R u121 Z2979 121),Z4048⟩⟩,⟨⟨Z172,Z1362,Z2345,Z3328⟩,⟨Z504,Z1552,(R u114 Z2586 114),Z3823⟩,⟨Z757,(R u114 Z1755 114),(R u52 Z2878 52),(R Z3963 u84 84)⟩,⟨(R u85 Z1064 85),(R u100 Z2042 100),(R u121 Z3038 121),(R Z4069 u107 107)⟩⟩,⟨⟨(R Z298 u69 69),Z1400,Z2373,Z3521⟩,⟨Z543,Z1588,Z2646,Z3885⟩,⟨Z788,(R u100 Z1862 100),(R u57 Z2919 57),Z3987⟩,⟨(R u85 Z1112 85),(R u57 Z2067 57),(R Z3179 u64 64),Z4094⟩⟩⟩,⟨⟨⟨⟨Z35,Z4134,Z35,Z35⟩,Z1218,Z2167,Z3252⟩,⟨(R u65 Z441 65),(R u85 Z1487 85),Z2418,Z3619⟩,⟨(R Z612 u92 92),Z1636,Z2793,Z3923⟩,⟨Z816,(R u37 Z1911 37),(R u121 Z2943 121),(R Z4032 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4167,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1300,(R u101 Z2313 101),Z3310⟩,⟨Z488,Z1538,Z2468,Z3719⟩,⟨Z677,(R u101 (R u65 Z1692 65) 101),Z2849,Z3945⟩,⟨Z980,(R u101 Z1987 101),Z2999,Z4052⟩⟩,⟨⟨(R u100 Z180 100),Z1366,Z2358,Z3339⟩,⟨Z512,Z1560,(R (R u114 Z2591 114) u116 116),Z3861⟩,⟨Z773,(R u100 Z1797 100),Z2900,Z3968⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2046,Z3105,Z4075⟩⟩,⟨⟨Z335,(R u60 Z1404 60),Z2377,Z3564⟩,⟨Z555,Z1595,(R u60 (R u52 Z2665 52) 60),Z3897⟩,⟨Z793,(R (R u100 Z1868 100) u116 116),(R u57 Z2925 57),Z4003⟩,⟨(R u85 Z1159 85),(R u121 Z2096 121),Z3198,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4140,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1228,(R Z2192 u44 44),Z3261⟩,⟨Z459,Z1507,(R Z2430 u107 107),Z3651⟩,⟨(R Z616 u92 92),Z1647,(R u114 Z2797 114),Z3927⟩,⟨Z822,(R u101 Z1936 101),(R u60 (R u57 Z2947 57) 60),Z4036⟩⟩,⟨⟨(R u65 Z128 65),Z1331,Z2329,Z3317⟩,⟨Z495,Z1542,Z2482,Z3756⟩,⟨Z710,Z1712,Z2855,Z3950⟩,⟨(R (R Z985 u81 81) u84 84),(R u101 Z1998 101),(R u60 (R u57 Z3003 57) 60),Z4058⟩⟩,⟨⟨Z284,Z1387,Z2365,Z3424⟩,⟨Z522,Z1574,(R u52 Z2600 52),Z3874⟩,⟨Z779,(R Z1817 u107 107),(R Z2908 u116 116),Z3974⟩,⟨(R u85 Z1104 85),Z2051,(R u121 Z3132 121),Z4082⟩⟩,⟨⟨(R Z352 u69 69),(R u60 Z1409 60),Z2381,Z3575⟩,⟨(R Z588 u44 44),Z1599,(R u37 (R u21 Z2720 21) 37),Z3904⟩,⟨Z797,(R u37 (R Z1888 u5 5) 37),(R u121 Z2931 121),(R Z4017 u84 84)⟩,⟨(R u85 Z1169 85),Z2117,Z3205,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4123,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1187,Z2147,Z3210⟩,⟨Z404,(R u60 Z1414 60),Z2390,Z3586⟩,⟨Z595,Z1609,Z2753,Z3914⟩,⟨Z808,(R u101 Z1894 101),(R u121 Z2936 121),(R Z4023 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4153,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u121 Z1268 121),Z2262,Z3294⟩,⟨Z472,Z1521,(R (R Z2456 u44 44) u64 64),Z3689⟩,⟨Z651,Z1656,Z2829,Z3935⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1941 101),(R u57 Z2956 57),Z4043⟩⟩,⟨⟨Z149,Z1339,Z2341,Z3323⟩,⟨Z500,Z1549,Z2487,Z3763⟩,⟨Z723,(R u114 (R u100 Z1752 100) 114),Z2862,Z3957⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2026,(R u57 Z3014 57),Z4065⟩⟩,⟨⟨Z290,(R Z1392 u92 92),Z2370,Z3458⟩,⟨Z533,Z1585,(R Z2643 u116 116),Z3881⟩,⟨Z785,(R u100 Z1853 100),(R u57 Z2915 57),(R Z3981 u84 84)⟩,⟨(R u85 Z1109 85),(R u100 Z2056 100),(R u121 Z3150 121),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4129 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1204,Z2164,(R Z3235 u64 64)⟩,⟨(R u65 Z434 65),(R u85 Z1478 85),Z2412,Z3615⟩,⟨Z604,(R Z1632 u64 64),(R u114 Z2790 114),Z3919⟩,⟨Z813,(R u101 Z1901 101),(R u121 Z2940 121),(R Z4028 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4161,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1282 u81 81),(R u101 Z2304 101),Z3304⟩,⟨Z479,Z1533,(R (R Z2461 u44 44) u64 64),Z3713⟩,⟨(R Z669 u69 69),(R u37 (R u1 Z1666 1) 37),Z2840,Z3940⟩,⟨(R (R Z930 u81 81) u84 84),(R u37 Z1970 37),(R u121 (R u114 Z2980 114) 121),Z4049⟩⟩,⟨⟨(R u100 Z174 100),Z1363,Z2346,Z3331⟩,⟨Z505,Z1553,(R (R u114 Z2588 114) u116 116),Z3825⟩,⟨Z767,(R u114 Z1758 114),Z2888,Z3964⟩,⟨(R u85 Z1066 85),(R u100 Z2043 100),(R u121 Z3040 121),Z4070⟩⟩,⟨⟨Z331,(R u60 Z1401 60),Z2374,Z3524⟩,⟨Z544,Z1589,(R u60 (R u52 Z2652 52) 60),Z3886⟩,⟨Z789,(R (R u100 Z1865 100) u116 116),(R u57 Z2921 57),Z3990⟩,⟨(R u21 Z1144 21),(R u57 Z2070 57),(R Z3181 u64 64),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4136,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1222,Z2168,Z3258⟩,⟨(R u65 Z447 65),(R u85 Z1488 85),Z2424,Z3620⟩,⟨Z613,Z1640,Z2794,Z3924⟩,⟨Z819,(R u37 Z1915 37),(R u121 Z2944 121),(R Z4033 u84 84)⟩⟩,⟨⟨(R u65 Z125 65),Z1310,(R u101 Z2316 101),(R Z3311 u124 124)⟩,⟨Z489,Z1539,Z2476,Z3722⟩,⟨Z683,(R u101 (R u65 Z1698 65) 101),Z2850,Z3946⟩,⟨Z981,(R u101 Z1995 101),(R u60 (R u57 Z3000 57) 60),Z4054⟩⟩,⟨⟨(R u100 Z182 100),Z1384,Z2359,Z3341⟩,⟨Z516,Z1562,(R u114 Z2592 114),Z3866⟩,⟨Z775,(R u100 Z1798 100),Z2901,Z3970⟩,⟨Z1076,Z2047,(R u57 Z3106 57),Z4077⟩⟩,⟨⟨Z343,Z1405,Z2378,Z3566⟩,⟨(R Z560 u107 107),Z1596,Z2700,(R Z3900 u84 84)⟩,⟨Z794,(R (R u100 Z1869 100) u116 116),(R u57 Z2928 57),Z4006⟩,⟨(R u85 Z1166 85),(R u121 Z2100 121),Z3199,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4148,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1229 u84 84),(R Z2193 u44 44),Z3262⟩,⟨Z460,Z1513,(R Z2431 u107 107),Z3661⟩,⟨(R Z617 u92 92),Z1648,Z2803,Z3929⟩,⟨Z823,(R u101 Z1937 101),(R u60 (R u57 Z2949 57) 60),Z4037⟩⟩,⟨⟨(R u65 Z129 65),(R Z1335 u92 92),Z2330,Z3318⟩,⟨Z496,Z1544,Z2483,Z3758⟩,⟨Z713,(R (R Z1735 u36 36) u50 50),Z2856,(R Z3951 u107 107)⟩,⟨(R u52 Z996 52),(R u101 Z1999 101),(R u57 Z3010 57),Z4060⟩⟩,⟨⟨Z285,(R Z1388 u92 92),Z2366,Z3427⟩,⟨Z525,Z1580,Z2613,Z3875⟩,⟨Z780,(R u100 Z1845 100),Z2909,Z3976⟩,⟨(R u85 Z1105 85),Z2052,(R u121 Z3137 121),(R Z4083 u107 107)⟩⟩,⟨⟨Z353,(R u60 Z1410 60),Z2382,Z3578⟩,⟨(R Z590 u44 44),Z1601,(R u101 (R u85 Z2736 85) 101),Z3907⟩,⟨Z804,(R u101 Z1889 101),(R u121 Z2932 121),(R Z4018 u84 84)⟩,⟨(R u85 Z1170 85),Z2135,Z3206,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4124 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1193,Z2152,Z3211⟩,⟨Z405,Z1415,Z2392,Z3598⟩,⟨Z596,(R Z1628 u64 64),Z2767,Z3916⟩,⟨Z809,(R u101 Z1895 101),(R u121 Z2937 121),(R (R Z4024 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4155,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u121 Z1271 121),(R u100 Z2264 100),Z3298⟩,⟨Z475,Z1527,(R (R Z2458 u44 44) u64 64),Z3707⟩,⟨Z657,(R Z1657 u92 92),Z2837,Z3936⟩,⟨Z883,Z1957,(R u121 (R u114 Z2977 114) 121),Z4045⟩⟩,⟨⟨Z155,(R Z1340 u92 92),Z2342,Z3325⟩,⟨Z501,Z1550,(R u121 (R u114 Z2516 114) 121),Z3764⟩,⟨Z724,(R u100 Z1753 100),(R u52 Z2865 52),Z3959⟩,⟨(R u85 Z1060 85),Z2031,(R u57 Z3015 57),Z4066⟩⟩,⟨⟨(R Z294 u69 69),Z1393,Z2371,Z3517⟩,⟨Z539,Z1586,(R Z2644 u116 116),Z3882⟩,⟨Z786,(R u100 Z1855 100),(R u57 Z2917 57),Z3983⟩,⟨(R u85 Z1110 85),Z2057,Z3155,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4131 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1216,Z2165,(R Z3236 u64 64)⟩,⟨(R u65 Z437 65),(R u85 Z1481 85),Z2416,Z3616⟩,⟨Z606,Z1634,(R u114 Z2791 114),Z3920⟩,⟨Z814,(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121),(R Z4029 u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4163,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1288,(R u101 Z2310 101),Z3305⟩,⟨Z480,Z1536,Z2464,Z3716⟩,⟨(R Z670 u69 69),(R u37 (R u1 Z1672 1) 37),Z2841,(R Z3943 u84 84)⟩,⟨Z936,(R u101 Z1985 101),(R u121 (R u114 Z2981 114) 121),Z4050⟩⟩,⟨⟨(R u100 Z176 100),Z1364,Z2348,Z3333⟩,⟨Z506,Z1557,(R (R u114 Z2589 114) u116 116),Z3840⟩,⟨Z771,Z1765,Z2889,Z3965⟩,⟨(R u85 Z1068 85),(R u100 Z2044 100),(R u60 (R u52 Z3061 52) 60),Z4072⟩⟩,⟨⟨Z332,Z1402,Z2375,Z3525⟩,⟨Z546,Z1591,(R u52 Z2654 52),Z3895⟩,⟨Z790,(R u100 Z1866 100),(R u57 Z2922 57),Z3995⟩,⟨(R u85 Z1156 85),(R u57 Z2076 57),(R Z3184 u64 64),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4137,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1223,Z2169,Z3259⟩,⟨(R u65 Z450 65),Z1496,Z2428,Z3632⟩,⟨(R Z614 u92 92),Z1641,Z2795,Z3925⟩,⟨Z820,(R u101 Z1933 101),(R u121 Z2945 121),Z4034⟩⟩,⟨⟨(R u65 Z126 65),Z1311,(R u101 Z2317 101),(R Z3313 u124 124)⟩,⟨Z491,Z1540,Z2478,Z3724⟩,⟨Z690,(R u101 (R u65 Z1703 65) 101),Z2851,Z3947⟩,⟨Z982,(R u101 Z1996 101),(R u60 (R u57 Z3001 57) 60),(R Z4055 u107 107)⟩⟩,⟨⟨(R u100 Z185 100),Z1385,Z2361,Z3399⟩,⟨Z519,Z1563,(R (R u114 Z2593 114) u116 116),Z3868⟩,⟨Z776,(R u100 Z1801 100),(R Z2906 u116 116),(R Z3971 u107 107)⟩,⟨(R u21 Z1085 21),(R u100 Z2048 100),(R u57 Z3111 57),Z4078⟩⟩,⟨⟨Z346,Z1406,Z2379,Z3569⟩,⟨(R Z564 u107 107),Z1597,(R u37 (R u21 Z2710 21) 37),Z3901⟩,⟨Z795,(R (R u100 Z1870 100) u116 116),(R u57 Z2929 57),Z4009⟩,⟨(R u85 Z1167 85),(R u121 Z2109 121),Z3200,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4149,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1230 u84 84),(R Z2194 u44 44),Z3263⟩,⟨Z466,Z1514,(R Z2433 u107 107),Z3665⟩,⟨Z645,(R Z1653 u92 92),Z2806,(R Z3930 u107 107)⟩,⟨Z825,(R u101 Z1938 101),(R u60 (R u57 Z2950 57) 60),Z4039⟩⟩,⟨⟨(R u65 Z130 65),(R Z1336 u92 92),Z2333,Z3319⟩,⟨Z497,Z1545,Z2484,Z3759⟩,⟨Z715,(R u100 Z1749 100),Z2858,Z3952⟩,⟨(R u52 Z999 52),(R u101 Z2000 101),(R u57 Z3011 57),Z4061⟩⟩,⟨⟨Z286,(R Z1389 u92 92),Z2367,Z3432⟩,⟨Z530,Z1582,Z2639,Z3876⟩,⟨Z781,(R u100 Z1846 100),(R Z2910 u116 116),Z3977⟩,⟨(R u85 Z1106 85),Z2053,(R u121 Z3138 121),(R Z4084 u107 107)⟩⟩,⟨⟨Z377,Z1411,Z2385,Z3579⟩,⟨(R Z591 u44 44),Z1603,(R u101 (R u85 Z2742 85) 101),(R Z3908 u107 107)⟩,⟨Z805,(R u101 Z1890 101),(R u121 Z2933 121),(R Z4019 u84 84)⟩,⟨(R u85 Z1171 85),(R Z2138 u44 44),Z3207,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z4126 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1196,Z2156,(R Z3232 u64 64)⟩,⟨Z406,(R u21 Z1449 21),Z2401,Z3608⟩,⟨Z598,(R Z1629 u64 64),Z2768,Z3917⟩,⟨Z810,(R u101 Z1896 101),(R u121 Z2938 121),(R Z4025 u84 84)⟩⟩,⟨⟨⟨Z87,Z4158,Z87,Z87⟩,(R u121 Z1274 121),(R u100 Z2267 100),Z3299⟩,⟨Z477,Z1529,(R Z2459 u64 64),Z3708⟩,⟨(R Z666 u69 69),(R Z1658 u92 92),Z2838,Z3938⟩,⟨(R u114 Z927 114),(R u37 Z1959 37),(R u121 Z2978 121),Z4046⟩⟩,⟨⟨Z158,Z1341,Z2344,Z3327⟩,⟨Z503,Z1551,(R u114 Z2573 114),Z3810⟩,⟨Z738,(R u114 (R u100 Z1754 100) 114),(R u52 Z2871 52),Z3960⟩,⟨(R u85 Z1062 85),(R Z2034 u36 36),(R u121 Z3036 121),Z4068⟩⟩,⟨⟨(R Z296 u69 69),(R u60 Z1398 60),Z2372,Z3519⟩,⟨Z541,Z1587,(R Z2645 u116 116),Z3883⟩,⟨Z787,(R u100 Z1859 100),(R u57 Z2918 57),Z3985⟩,⟨(R u85 Z1111 85),Z2064,Z3158,Z4092⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4132 u107 107),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1217,Z2166,Z3246⟩,⟨(R u65 Z440 65),(R u85 Z1482 85),Z2417,Z3618⟩,⟨Z609,Z1635,(R u114 Z2792 114),(R Z3922 u84 84)⟩,⟨Z815,(R u37 Z1907 37),(R u121 Z2942 121),(R Z4030 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4164,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1294,(R u101 Z2311 101),Z3306⟩,⟨Z486,Z1537,Z2465,Z3718⟩,⟨Z671,(R u37 (R u1 Z1677 1) 37),Z2842,Z3944⟩,⟨Z979,(R u101 Z1986 101),(R u121 Z2982 121),Z4051⟩⟩,⟨⟨Z178,Z1365,Z2356,Z3337⟩,⟨Z507,Z1559,(R (R u114 Z2590 114) u116 116),Z3854⟩,⟨Z772,(R Z1788 u36 36),Z2899,Z3967⟩,⟨(R u85 Z1073 85),Z2045,(R (R (R u60 (R Z3075 u44 44) 60) u64 64) u188 188),Z4074⟩⟩,⟨⟨Z334,(R u60 Z1403 60),Z2376,Z3546⟩,⟨Z550,Z1592,(R u60 (R u52 Z2656 52) 60),Z3896⟩,⟨Z792,(R (R u100 Z1867 100) u116 116),(R u57 Z2924 57),(R Z3997 u107 107)⟩,⟨(R u85 Z1157 85),(R u57 Z2080 57),Z3192,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4139,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1224,(R Z2191 u44 44),Z3260⟩,⟨Z455,Z1500,(R Z2429 u107 107),Z3644⟩,⟨(R Z615 u92 92),Z1642,(R u114 Z2796 114),Z3926⟩,⟨Z821,(R u101 Z1934 101),Z2946,Z4035⟩⟩,⟨⟨(R u65 Z127 65),Z1322,(R u101 Z2320 101),(R Z3315 u124 124)⟩,⟨Z492,Z1541,Z2481,Z3735⟩,⟨Z693,(R u101 (R u65 Z1704 65) 101),Z2852,Z3948⟩,⟨(R (R Z983 u81 81) u84 84),(R u101 Z1997 101),(R u60 (R u57 Z3002 57) 60),Z4056⟩⟩,⟨⟨(R Z188 u84 84),Z1386,Z2362,Z3412⟩,⟨Z521,Z1572,Z2594,Z3873⟩,⟨Z777,Z1810,(R Z2907 u116 116),Z3972⟩,⟨(R u85 Z1103 85),(R u100 Z2049 100),(R u57 Z3118 57),Z4081⟩⟩,⟨⟨(R Z349 u69 69),(R u60 Z1407 60),Z2380,Z3572⟩,⟨Z565,Z1598,(R u37 (R u21 Z2716 21) 37),Z3902⟩,⟨Z796,(R u37 Z1873 37),(R u121 Z2930 121),Z4013⟩,⟨(R u85 Z1168 85),(R Z2112 u107 107),Z3204,(R Z4114 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4150,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1231 u84 84),(R Z2195 u44 44),Z3292⟩,⟨Z470,Z1516,(R Z2434 u107 107),Z3668⟩,⟨Z647,(R Z1654 u92 92),Z2814,Z3931⟩,⟨Z827,(R u101 Z1939 101),(R u57 Z2952 57),(R Z4040 u107 107)⟩⟩,⟨⟨Z139,(R Z1337 u92 92),Z2335,Z3321⟩,⟨Z498,Z1546,Z2485,Z3760⟩,⟨Z719,(R u114 (R u100 Z1750 100) 114),Z2859,Z3954⟩,⟨(R u52 Z1002 52),Z2009,(R u57 Z3012 57),Z4063⟩⟩,⟨⟨Z287,(R Z1390 u92 92),Z2368,Z3434⟩,⟨Z531,Z1583,(R Z2641 u116 116),Z3878⟩,⟨Z782,(R u100 Z1848 100),(R Z2911 u116 116),Z3979⟩,⟨(R u85 Z1107 85),(R u100 Z2054 100),(R u121 Z3143 121),Z4085⟩⟩,⟨⟨Z401,(R u60 Z1412 60),Z2388,Z3582⟩,⟨Z592,Z1605,(R u101 (R u85 Z2745 85) 101),Z3909⟩,⟨Z806,(R u101 Z1891 101),(R u121 Z2934 121),(R Z4020 u84 84)⟩,⟨Z1180,(R Z2140 u44 44),Z3208,Z4120⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
