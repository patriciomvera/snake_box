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
private def s2601230 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506557) (lf 286725) (lf 286725)) (lf 8265006124671624773776) (lf 1459208065340948484) (lf 1957999)) (node (node (lf 87420906365063) (lf 123155906297886) (lf 87420906365063) (lf 87420906365063)) (lf 4228243495) (lf 5436465167) (lf 1859795)) (node (node (lf 47832446984211) (lf 1597547) (lf 47832446984211) (lf 47832446984211)) (lf 34638441930803) (lf 15101272277) (lf 2089087)) (node (lf 6936696433977169445004) (lf 9298023808194401697964) (lf 123710025097375) (lf 3522869))) (node (node (node (lf 13221568645) (lf 13087408144) (lf 13221568645) (lf 13221568645)) (lf 10847144907794593103878) (lf 15503777927) (lf 140203773255855)) (node (node (lf 7674638256168252850312) (lf 16107044899) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446957) (lf 62128917192783) (lf 16443416757)) (node (node (lf 31337759301653) (lf 15435874390) (lf 31337759301653) (lf 31337759301653)) (lf 1107989974220062870) (lf 53332555817045) (lf 141304358904033)) (node (lf 7010483411371519295630) (lf 106115691405471) (lf 123709890896033) (lf 3260741))) (node (node (node (lf 13355835527) (lf 10201251864) (lf 13355835527) (lf 13355835527)) (lf 11812520100) (lf 118761216049288) (lf 141303419347153)) (node (node (lf 29139004497941) (lf 105565330604086) (lf 29139004497941) (lf 29139004497941)) (lf 16174686353) (lf 16174948497) (lf 958521)) (node (node (lf 972865490711134356) (lf 139653412798566) (lf 972865490711134356) (lf 972865490711134356)) (lf 16845873339) (lf 123709890928845) (lf 3326211)) (node (lf 53330676293663) (lf 9371806279240076607646) (lf 134156257886372) (lf 3359063))) (node (node (node (lf 1122437) (lf 10469687324) (lf 1122437) (lf 1122437)) (lf 7315267629) (lf 6241755205) (lf 1007699)) (node (node (lf 99516071190661) (lf 123158187999296) (lf 99516071190661) (lf 99516071190661)) (lf 93089501971846011145191444) (lf 12544308438262509764628) (lf 14020088513050675347548)) (node (lf 837756402579759250) (lf 106115557187741) (lf 1826911) (lf 3490077)) (node (lf 106113677910169) (lf 869299194305052832) (lf 1007723) (lf 3244399)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (lf 811043) (lf 14295801989) (lf 69826438291535)) (node (node (lf 113810124955783) (lf 131951999451166) (lf 113810124955783) (lf 113810124955783)) (lf 12819243183) (lf 14027448519) (lf 2007157)) (node (node (lf 87421443301523) (lf 16912449603) (lf 87421443301523) (lf 87421443301523)) (lf 93696104730989123407855638) (lf 123159866671256) (lf 14093884496544365527102)) (node (lf 8117414157133615890572) (lf 9298023808193998979228) (lf 1144037465621479630) (lf 3506487))) (node (node (node (lf 13221666949) (lf 126453501706256) (lf 13221666949) (lf 13221666949)) (lf 12282290311) (lf 13356277897) (lf 1974385)) (node (node (lf 10403094675) (lf 105565196386356) (lf 10403094675) (lf 10403094675)) (lf 11879702673) (lf 15101206735) (lf 974935)) (node (node (lf 10330428900450345598996) (lf 16912449622) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3825655861) (lf 68725987057749) (lf 141304224686273)) (node (lf 8191210140627843072142) (lf 140200686117047) (lf 9445746397716005191840) (lf 3293511))) (node (node (node (lf 7305658333200028598407) (lf 15771828248) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11812503688) (lf 1695949) (lf 1153054011731837104)) (node (node (lf 46732801187861) (lf 12214517814) (lf 46732801187861) (lf 46732801187861)) (lf 3691421747) (lf 5839167571) (lf 8389615707)) (node (node (lf 1269787) (lf 16913358972) (lf 1269787) (lf 1269787)) (lf 9224227824150620029082) (lf 123709890863261) (lf 3514795)) (node (lf 35736342732817) (lf 96716463925156082222497824) (lf 61029808136231) (lf 3539287))) (node (node (node (lf 1253513) (lf 15771861020) (lf 1253513) (lf 1253513)) (lf 11879686285) (lf 14832771277) (lf 2023669)) (node (node (lf 117108525670533) (lf 131954281152576) (lf 117108525670533) (lf 117108525670533)) (lf 93091568025196665124454420) (lf 9003002018649834406084) (lf 114852565098911132447113276)) (node (lf 981886983952621714) (lf 139100906021021) (lf 69825498701911) (lf 3227943)) (node (lf 123708011454623) (lf 1153027620231053472) (lf 2056427) (lf 3482023)))) (node (node (node (node (lf 1597587) (lf 83572547584016) (lf 1597587) (lf 1597587)) (lf 1417381) (lf 14295801989) (lf 132507192058063)) (node (node (lf 927837191354310790) (lf 12214255651) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040452263) (lf 14966972615) (lf 8389566549)) (node (node (lf 100615582834823) (lf 14227783764) (lf 100615582834823) (lf 100615582834823)) (lf 105015642841239) (lf 16846135515) (lf 9445881521099734106302)) (node (lf 86441664369572614550798358) (lf 35738356211743) (lf 1585320401457348688) (lf 3375425))) (node (node (node (lf 2617434119) (lf 86871619387416) (lf 2617434119) (lf 2617434119)) (lf 127005875364007) (lf 14027366537) (lf 7584210993)) (node (node (lf 12013723795) (lf 12080300084) (lf 12013723795) (lf 12013723795)) (lf 132503030849681) (lf 123709085573265) (lf 8523800631)) (node (node (lf 88520954929301) (lf 15772418144) (lf 88520954929301) (lf 88520954929301)) (lf 35737953542169) (lf 68725718556701) (lf 1157564759124213952)) (node (lf 18144022470673) (lf 105015911309471) (lf 1892579) (lf 3293515))) (node (node (node (lf 9731907719) (lf 86871887822876) (lf 9731907719) (lf 9731907719)) (lf 1433773) (lf 1695939) (lf 1153054011597390000)) (node (node (lf 99516071190675) (lf 15772074038) (lf 99516071190675) (lf 99516071190675)) (lf 12148170899) (lf 14295916691) (lf 17114833147)) (node (node (lf 102815008792731) (lf 139654083887216) (lf 102815008792731) (lf 102815008792731)) (lf 35738221977629) (lf 139103053717661) (lf 3293455)) (node (lf 53328528744465) (lf 11806208975238511067168) (lf 1108012517094375590) (lf 3408225))) (node (node (node (lf 86321394720901) (lf 10603487262) (lf 86321394720901) (lf 86321394720901)) (lf 15906218149) (lf 13758931085) (lf 2007219)) (node (node (lf 7822122132367603810436) (lf 14228676692) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 134702322458773) (lf 9003002017000365523092) (lf 141304224522429)) (node (lf 51131384569877) (lf 106115557073053) (lf 69825364451415) (lf 3260715)) (node (lf 106113677893777) (lf 581699) (lf 16175177933) (lf 3252619)))) (node (node (node (node (lf 4630683653) (lf 98965710602256) (lf 4630683653) (lf 4630683653)) (lf 99517413499013) (lf 56630687883271) (lf 132507191861423)) (node (node (lf 6493974569610265067656) (lf 704547) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8781505959783715618958) (lf 14966972559) (lf 16980549845)) (node (node (lf 819742003801809042) (lf 131955623329876) (lf 819742003801809042) (lf 819742003801809042)) (lf 855784546461073558) (lf 14698569883) (lf 9408965512754617893054)) (node (lf 88521357615255) (lf 69823216705591) (lf 123710025212113) (lf 3522881))) (node (node (node (lf 11208302727) (lf 105563317338136) (lf 11208302727) (lf 11208302727)) (lf 11208532105) (lf 972891882010476680) (lf 13577312605488510795824)) (node (node (lf 7748434236364146507923) (lf 15772057652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766673) (lf 132506252353741) (lf 17114783975)) (node (node (lf 119307817394327) (lf 15435915366) (lf 119307817394327) (lf 119307817394327)) (lf 4228358203) (lf 123709890977949) (lf 3195139)) (node (lf 35736342749209) (lf 140200551833775) (lf 134156258132164) (lf 3391829))) (node (node (node (lf 84122371432581) (lf 105563585773596) (lf 84122371432581) (lf 84122371432581)) (lf 1925307) (lf 1925339) (lf 958515)) (node (node (lf 117110136283283) (lf 12885450816) (lf 117110136283283) (lf 117110136283283)) (lf 837769598330101906) (lf 12544308438262509879364) (lf 17114816699)) (node (lf 120409073885339) (lf 68723570810925) (lf 9298167940976811344028) (lf 3408153)) (node (lf 88521357631633) (lf 106115691323553) (lf 24160108646) (lf 3539297))) (node (node (node (lf 918828891648401540) (lf 10603749406) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488437388) (lf 8707854109071898083468) (lf 2023603)) (node (node (lf 17044108140551) (lf 15033983072) (lf 17044108140551) (lf 17044108140551)) (lf 1098977826827436180) (lf 12618104422856248672278) (lf 9445872513900345000124)) (node (lf 103914654638235) (lf 139100905971885) (lf 69825364353055) (lf 3375413)) (node (lf 123705863905425) (lf 1630403) (lf 132507057627309) (lf 3375485))))) (node (node (node (node (node (lf 548871) (lf 3539325) (lf 548871) (lf 548871)) (lf 303139) (lf 14295867589) (lf 69826572574823)) (node (node (lf 96217938927759) (lf 126454441230366) (lf 96217938927759) (lf 96217938927759)) (lf 7449468967) (lf 6375989319) (lf 1859763)) (node (node (lf 47832447049751) (lf 1925315) (lf 47832447049751) (lf 47832447049751)) (lf 34638441930775) (lf 123709622493337) (lf 14093884496544902529118)) (node (lf 8117288054694580748428) (lf 9298023808194401697948) (lf 140202833862815) (lf 3359031))) (node (node (node (lf 10000375941) (lf 116557896908816) (lf 10000375941) (lf 10000375941)) (lf 12282355879) (lf 1035941177349128326) (lf 8855513644349823500462)) (node (node (lf 7674638256168252833928) (lf 16912449571) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446929) (lf 62128917192781) (lf 2023543)) (node (node (lf 31338296188949) (lf 876630) (lf 31338296188949) (lf 31338296188949)) (lf 9076653868811560468630) (lf 68725987057755) (lf 141304358904001)) (node (lf 8191075032088930599054) (lf 140200686117051) (lf 141302345441489) (lf 3293509))) (node (node (node (lf 11208417415) (lf 123155503644696) (lf 11208417415) (lf 11208417415)) (lf 96768164659336) (lf 647245) (lf 141303419347121)) (node (node (lf 46731190542357) (lf 12214362166) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607889) (lf 132506252353681) (lf 7919796280)) (node (node (lf 972861642219094152) (lf 16107044971) (lf 972861642219094152) (lf 972861642219094152)) (lf 12819325083) (lf 139103322218709) (lf 3350935)) (node (lf 18143888220177) (lf 1581121) (lf 1892455) (lf 3408215))) (node (node (node (lf 10268844169) (lf 123155772080156) (lf 10268844169) (lf 10268844169)) (lf 7315365933) (lf 7315497029) (lf 1007667)) (node (node (lf 117108257235077) (lf 126456722931776) (lf 117108257235077) (lf 117108257235077)) (lf 93091568025198314593337380) (lf 119311307530389) (lf 14020088513050675347516)) (node (lf 981871590655615122) (lf 139101174472891) (lf 53332690034775) (lf 3522845)) (node (lf 123705863954585) (lf 1153027620231151792) (lf 1941739) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (lf 1351717) (lf 1613957) (lf 69826438291503)) (node (node (lf 783713206245908614) (lf 138549069316126) (lf 783713206245908614) (lf 783713206245908614)) (lf 16040468655) (lf 14966989007) (lf 1024117)) (node (node (lf 100615582834835) (lf 16913031292) (lf 100615582834835) (lf 100615582834835)) (lf 93696104703966975552176150) (lf 6376104027) (lf 14093884494345342271550)) (node (lf 1302559) (lf 1564735) (lf 1008928926708908190) (lf 3522871))) (node (node (node (lf 13221798021) (lf 131951059927056) (lf 13221798021) (lf 13221798021)) (lf 15503646887) (lf 14564335815) (lf 7584211053)) (node (node (lf 12013707411) (lf 12080144436) (lf 12013707411) (lf 12013707411)) (lf 16174686383) (lf 16174948559) (lf 974903)) (node (node (lf 10330428896601853558792) (lf 17046683734) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 35737953558553) (lf 53332555767837) (lf 141304224555201)) (node (lf 8191210140077751713934) (lf 106115691307167) (lf 9445746397716005126304) (lf 3162443))) (node (node (node (lf 1122313) (lf 131951596797976) (lf 1122313) (lf 1122313)) (lf 368675) (lf 1679555) (lf 1085498367919390896)) (node (node (lf 46732801122309) (lf 123157516910646) (lf 46732801122309) (lf 46732801122309)) (lf 3959857203) (lf 6107619411) (lf 8389615675)) (node (node (lf 32437673631771) (lf 17046683755) (lf 32437673631771) (lf 32437673631771)) (lf 1548349) (lf 139103322218653) (lf 3547567)) (node (lf 53328528777233) (lf 11806208975238779568176) (lf 1108016365720846534) (lf 3178845))) (node (node (node (lf 15944059559941) (lf 131951865233436) (lf 15944059559941) (lf 15944059559941)) (lf 15906250925) (lf 15906513101) (lf 2056437)) (node (node (lf 117110136348821) (lf 138551351017536) (lf 117110136348821) (lf 117110136348821)) (lf 93091568025198314593222676) (lf 8117540287063797563540) (lf 14020088509751603462204)) (node (lf 1286173) (lf 106115557138605) (lf 53332690001951) (lf 3309863)) (node (lf 88521223381137) (lf 1153027620096835744) (lf 1941613) (lf 3359091)))) (node (node (node (node (lf 106662426886276) (lf 85771570872336) (lf 106662426886276) (lf 106662426886276)) (lf 12148056197) (lf 1630279) (lf 132507192058031)) (node (node (lf 44533509398543) (lf 12885426211) (lf 44533509398543) (lf 44533509398543)) (lf 12819226767) (lf 16040714439) (lf 8389566517)) (node (node (lf 100615985488019) (lf 123159530176596) (lf 100615985488019) (lf 100615985488019)) (lf 105015642742935) (lf 14832853147) (lf 9445881521099733975230)) (node (lf 86441664369572614550798350) (lf 69823350956087) (lf 1585320401457348640) (lf 3408193))) (node (node (node (lf 4764917767) (lf 10200834072) (lf 4764917767) (lf 4764917767)) (lf 127005875298439) (lf 14564237449) (lf 7584194641)) (node (node (lf 14161207443) (lf 123157382692916) (lf 14161207443) (lf 14161207443)) (lf 12953460909) (lf 15101206733) (lf 7986798679)) (node (node (lf 84122774184073) (lf 131956428636256) (lf 84122774184073) (lf 84122774184073)) (lf 4362543157) (lf 105180088500219139439820828) (lf 1157564758318907584)) (node (lf 35736342749213) (lf 140200551866551) (lf 15906660549) (lf 3342667))) (node (node (node (lf 10268778631) (lf 10469269532) (lf 10268778631) (lf 10268778631)) (lf 1532077) (lf 1794255) (lf 974965)) (node (node (lf 117108257235091) (lf 131953610063926) (lf 117108257235091) (lf 117108257235091)) (lf 12550856883) (lf 14698569875) (lf 16980599003)) (node (node (lf 120407194837147) (lf 139654889193596) (lf 120407194837147) (lf 120407194837147)) (lf 68723839311925) (lf 139103053652125) (lf 3178773)) (node (lf 53330676293657) (lf 11806208974138999439392) (lf 1108016365720617126) (lf 3440993))) (node (node (node (lf 95118293082253) (lf 98966650126366) (lf 95118293082253) (lf 95118293082253)) (lf 12684992653) (lf 15906611405) (lf 2056439)) (node (node (lf 7822230220957683957892) (lf 704579) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 846776247694688404) (lf 9003002018649834291348) (lf 139104127525053)) (node (lf 85837127663781805736280084) (lf 139101174472877) (lf 69825364451359) (lf 3309867)) (node (lf 123705863938193) (lf 680003) (lf 16175177901) (lf 3449251)))) (node (node (node (node (lf 9463472261) (lf 100065222246416) (lf 9463472261) (lf 9463472261)) (lf 12148121765) (lf 12027736546106338197510) (lf 140203773452495)) (node (node (lf 7674566190327676371080) (lf 15033172003) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1450033) (lf 16040714383) (lf 16980549813)) (node (node (lf 819742003801809030) (lf 138552693194836) (lf 819742003801809030) (lf 819742003801809030)) (lf 1107989974220161190) (lf 16846119067) (lf 141304359002353)) (node (lf 105014166282395) (lf 69823216672799) (lf 123710025179297) (lf 3547567))) (node (node (node (lf 13355786375) (lf 10201096216) (lf 13355786375) (lf 13355786375)) (lf 11879637129) (lf 114362498449544) (lf 141303419363565)) (node (node (lf 1220629) (lf 131953475846196) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 123709085556881) (lf 17114783927)) (node (node (lf 119307280507017) (lf 15772467302) (lf 119307280507017) (lf 119307280507017)) (lf 12819341499) (lf 139103053766869) (lf 3227907)) (node (lf 53328528793625) (lf 140200551833759) (lf 134156258132132) (lf 3424597))) (node (node (node (lf 9731907717) (lf 10469531676) (lf 9731907717) (lf 9731907717)) (lf 128655344124076) (lf 1053962173398220994) (lf 1007735)) (node (node (lf 86321931657349) (lf 13087801408) (lf 86321931657349) (lf 86321931657349)) (lf 1482805) (lf 12544308438262509879316) (lf 16846119099)) (node (lf 102815008776339) (lf 68723570810909) (lf 9298167940976811278492) (lf 3424537)) (node (lf 106113677910173) (lf 141300197744817) (lf 893035) (lf 3178857))) (node (node (node (lf 918828892453707908) (lf 13087522846) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433647) (lf 1695823) (lf 2056419)) (node (node (lf 30238650343447) (lf 15435874371) (lf 30238650343447) (lf 30238650343447)) (lf 9002857884217955877012) (lf 12618104419007622332438) (lf 9445872513899808129212)) (node (lf 121506840682651) (lf 139100905971869) (lf 140202833862875) (lf 3391797)) (node (lf 123708011454617) (lf 1728707) (lf 16980484301) (lf 3391869))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359103) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 319523) (lf 1679557) (lf 69826572574799)) (node (node (lf 113810124972175) (lf 10604077086) (lf 113810124972175) (lf 113810124972175)) (lf 7449600047) (lf 7449731143) (lf 1728691)) (node (node (lf 47832446984199) (lf 16107044931) (lf 47832446984199) (lf 47832446984199)) (lf 93694038668630720082395158) (lf 14564368537) (lf 14093884496544902529086)) (node (lf 8117414157133615939732) (lf 9298023808194401632412) (lf 140202699612319) (lf 3408183))) (node (node (node (lf 13221601413) (lf 9664380944) (lf 13221601413) (lf 13221601413)) (lf 11745419399) (lf 14027382981) (lf 9372026984762365821102)) (node (node (lf 1543675923) (lf 17046683683) (lf 1543675923) (lf 1543675923)) (lf 11216124826914795126800) (lf 62128917192721) (lf 1040503)) (node (node (lf 84626873552489231146975240) (lf 1925206) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 35737953558581) (lf 68725718605909) (lf 141304358772929)) (node (lf 8191210140627843104918) (lf 106115691372719) (lf 9445746397716005191888) (lf 3162439))) (node (node (node (lf 13355901063) (lf 126454038577176) (lf 13355901063) (lf 13355901063)) (lf 11141415048) (lf 647235) (lf 132507057660081)) (node (node (lf 46732801155093) (lf 13087719478) (lf 46732801155093) (lf 46732801155093)) (lf 8855301943827497320592) (lf 8855446076609906966672) (lf 2056315)) (node (node (lf 972865490711134344) (lf 16108052592) (lf 972865490711134344) (lf 972865490711134344)) (lf 16845889723) (lf 123709890928797) (lf 3416479)) (node (lf 35736342732825) (lf 35738356260897) (lf 7449927751) (lf 3424599))) (node (node (node (lf 10268844169) (lf 126454307012636) (lf 10268844169) (lf 10268844169)) (lf 11879686309) (lf 7315628109) (lf 679987)) (node (node (lf 117110136316053) (lf 12885778496) (lf 117110136316053) (lf 117110136316053)) (lf 93091568025198314593337364) (lf 121510599237781) (lf 14020088513050675216444)) (node (lf 981886983952629915) (lf 103916399665309) (lf 53332690034719) (lf 3522847)) (node (lf 106113677910161) (lf 1153027620231151776) (lf 1958123) (lf 3342703)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (lf 12148121765) (lf 14295867589) (lf 110620845065368920025317422)) (node (node (lf 927828394321764486) (lf 139648580960286) (lf 927828394321764486) (lf 927828394321764486)) (lf 12819226791) (lf 16040730831) (lf 958549)) (node (node (lf 87421443301511) (lf 17046683715) (lf 87421443301511) (lf 87421443301511)) (lf 93696104730989123407757334) (lf 6376087635) (lf 141304358756543)) (node (lf 34636831121431) (lf 35738356244511) (lf 1144036915530023070) (lf 3277117))) (node (node (node (lf 7231862348606289805445) (lf 138548129792016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15503515783) (lf 14564253833) (lf 62129856946257)) (node (node (lf 14161191059) (lf 13087703092) (lf 14161191059) (lf 14161191059)) (lf 106114751783057) (lf 14027448465) (lf 8523800679)) (node (node (lf 10330428900450345598984) (lf 126458870415456) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 4362543159) (lf 68725987057741) (lf 141303419248833)) (node (lf 1318945) (lf 140200686117039) (lf 9445746397715736690848) (lf 3195211))) (node (node (node (lf 84122371432583) (lf 138548666662936) (lf 84122371432583) (lf 84122371432583)) (lf 483363) (lf 1794253) (lf 9445818464107209818288)) (node (node (lf 83417800140907063963435012) (lf 126456051843126) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12282405043) (lf 5839151123) (lf 8523833435)) (node (node (lf 50029859676187) (lf 17047576702) (lf 50029859676187) (lf 50029859676187)) (lf 68723570860085) (lf 139103053717709) (lf 3383707)) (node (lf 53330676293661) (lf 11806208975238779568160) (lf 1108016365720846502) (lf 3318163))) (node (node (node (lf 24740957921293) (lf 138548935098396) (lf 24740957921293) (lf 24740957921293)) (lf 12684992677) (lf 14832738501) (lf 2007267)) (node (node (lf 117110136283269) (lf 139650862661696) (lf 117110136283269) (lf 117110136283269)) (lf 103915996995749) (lf 9003002018649834406036) (lf 141304224653533)) (node (lf 51131384569883) (lf 106115557138589) (lf 69825498701903) (lf 3195179)) (node (lf 106113677893785) (lf 1597507) (lf 13429734148749316948012) (lf 3391859)))) (node (node (node (node (lf 1089541) (lf 86871082516496) (lf 1089541) (lf 1089541)) (lf 1482917) (lf 56630687948871) (lf 140203907735759)) (node (node (lf 44531361882121) (lf 1597475) (lf 44531361882121) (lf 44531361882121)) (lf 16040583343) (lf 13893165199) (lf 7852433461)) (node (node (lf 100615985488007) (lf 126458065109076) (lf 100615985488007) (lf 100615985488007)) (lf 135802505322663) (lf 14967070931) (lf 9445881521099197104318)) (node (lf 86441664369572614550765582) (lf 35738356146207) (lf 1585320401457250336) (lf 3440961))) (node (node (node (lf 4765048839) (lf 98966247473176) (lf 4765048839) (lf 4765048839)) (lf 1035927981531652230) (lf 14564335753) (lf 7584194609)) (node (node (lf 12013756563) (lf 126455917625396) (lf 12013756563) (lf 12013756563)) (lf 11879686289) (lf 16174948557) (lf 7986798647)) (node (node (lf 119307280507029) (lf 138553498501216) (lf 119307280507029) (lf 119307280507029)) (lf 3825639449) (lf 123709890978005) (lf 3162371)) (node (lf 53328528793629) (lf 140200551866527) (lf 15906660517) (lf 3178833))) (node (node (node (lf 10268778631) (lf 98966515908636) (lf 10268778631) (lf 10268778631)) (lf 1532079) (lf 1925327) (lf 1007733)) (node (node (lf 99516339626131) (lf 138550679928886) (lf 99516339626131) (lf 99516339626131)) (lf 12282388627) (lf 981901281160872082) (lf 16980598971)) (node (lf 102814874558611) (lf 68723839311901) (lf 9298167940976811344076) (lf 3211543)) (node (lf 53330676293649) (lf 106115691421873) (lf 9076870067985174806694) (lf 3490145))) (node (node (node (lf 112710479126669) (lf 100066161770526) (lf 112710479126669) (lf 112710479126669)) (lf 15906349229) (lf 14832738445) (lf 2023651)) (node (node (lf 1237015) (lf 1597526) (lf 1237015) (lf 1237015)) (lf 1098981675319574692) (lf 12618104422856248672326) (lf 9445872513900345131228)) (node (lf 85837127663781805736230924) (lf 139101174472861) (lf 69825364418639) (lf 3326251)) (node (lf 123708011454621) (lf 811075) (lf 139104396091597) (lf 3187075)))) (node (node (node (node (lf 10000343173) (lf 105562780467216) (lf 10000343173) (lf 10000343173)) (lf 12148056197) (lf 15503843527) (lf 140203773452463)) (node (node (lf 7674638247921714299016) (lf 15435874339) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416622097) (lf 8781650092566125265038) (lf 2007253)) (node (node (lf 819742003734659206) (lf 139652204838996) (lf 819742003734659206) (lf 819742003734659206)) (lf 1107989974220161174) (lf 9224371956933029675162) (lf 141304359002337)) (node (lf 88521357582479) (lf 96114251527134608856825886) (lf 123709890961617) (lf 3178821))) (node (node (node (lf 10134610055) (lf 13087473688) (lf 10134610055) (lf 10134610055)) (lf 11879620745) (lf 118760544960648) (lf 132507192107217)) (node (node (lf 46731190509587) (lf 138550545711156) (lf 46731190509587) (lf 46731190509587)) (lf 12953460881) (lf 16175079633) (lf 16577781943)) (node (node (lf 720660063086346376) (lf 131956831289446) (lf 720660063086346376) (lf 720660063086346376)) (lf 12685107379) (lf 121510733455517) (lf 3252619)) (node (lf 35736342749201) (lf 140200551768223) (lf 129757540286628) (lf 3490133))) (node (node (node (lf 10268778629) (lf 13087506460) (lf 10268778629) (lf 10268778629)) (lf 1417261) (lf 6241787981) (lf 974931)) (node (node (lf 99516339658901) (lf 116561118134336) (lf 99516339658901) (lf 99516339658901)) (lf 33538661834773) (lf 12544308434414017740820) (lf 9372081034554964132026)) (node (lf 120407194820755) (lf 95509714830349899919622172) (lf 9298154428528259072156) (lf 3490073)) (node (lf 123705863954589) (lf 106115557105825) (lf 909419) (lf 3309933))) (node (node (node (lf 17043571204103) (lf 116558836432926) (lf 17043571204103) (lf 17043571204103)) (lf 3288719399) (lf 5436465223) (lf 2056403)) (node (node (lf 47830836387863) (lf 15436636262) (lf 47830836387863) (lf 47830836387863)) (lf 1098981675319459988) (lf 12618104422856248573974) (lf 9335178535360133824700)) (node (lf 86322065875085) (lf 139100905906333) (lf 123710025195679) (lf 3424565)) (node (lf 7084274890716363292816) (lf 1859779) (lf 16980484269) (lf 3416479))))) (node (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (lf 417827) (lf 1745093) (lf 69826572574767)) (node (node (lf 96217938911367) (lf 15771877406) (lf 96217938911367) (lf 96217938911367)) (lf 11879702695) (lf 7449862223) (lf 9224480056518695862450)) (node (node (lf 84022336846697872777953286) (lf 16107724912) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 93696104730989123407855654) (lf 15101272217) (lf 14093884496544902398014)) (node (lf 8117414157133615939724) (lf 9298010295745849426076) (lf 140202699514015) (lf 3424567))) (node (node (node (lf 11074183301) (lf 123154966773776) (lf 11074183301) (lf 11074183301)) (lf 15503581351) (lf 14564253893) (lf 9372022478413690945710)) (node (node (lf 10134659219) (lf 100067638165556) (lf 10134659219) (lf 10134659219)) (lf 12953460911) (lf 12396716465226540220432) (lf 974951)) (node (node (lf 10330320810210796666888) (lf 16107044950) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 31339772813337) (lf 53332555767885) (lf 141304224686305)) (node (lf 8191210140627843104910) (lf 106115691372703) (lf 8302034753247350751392) (lf 3227975))) (node (node (node (lf 13356032135) (lf 10201423896) (lf 13356032135) (lf 13356032135)) (lf 11812520072) (lf 12175328519692063703106) (lf 1153054011731837136)) (node (node (lf 46731190509573) (lf 116560447045686) (lf 46731190509573) (lf 46731190509573)) (lf 1466419) (lf 1728595) (lf 8523849851)) (node (node (lf 972865490711117960) (lf 16912449643) (lf 972865490711117960) (lf 972865490711117960)) (lf 12550824091) (lf 139103322218701) (lf 3449251)) (node (lf 53328528777241) (lf 35738356228129) (lf 6912794663) (lf 3490135))) (node (node (node (lf 1187977) (lf 10469859356) (lf 1187977) (lf 1187977)) (lf 12685025453) (lf 14027432133) (lf 111830139851395718072385586)) (node (node (lf 99516339626117) (lf 15772155968) (lf 99516339626117) (lf 99516339626117)) (lf 93091568007182266614972436) (lf 119311307415701) (lf 14020088513050138345532)) (node (lf 981886983818403986) (lf 139100906021045) (lf 53332690001999) (lf 3211559)) (node (lf 123705863954577) (lf 9445602264933595480224) (lf 1925347) (lf 3457393)))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (lf 11611185285) (lf 117111747289221) (lf 140203907735783)) (node (node (lf 927837190414786694) (lf 12080021539) (lf 927837190414786694) (lf 927837190414786694)) (lf 11745419407) (lf 14027448463) (lf 958517)) (node (node (lf 100615985504407) (lf 17047249022) (lf 100615985504407) (lf 100615985504407)) (lf 93696104730988573316399126) (lf 14967087323) (lf 9445881521099734106334)) (node (lf 86441664234464075638292494) (lf 35738356211759) (lf 1843297) (lf 3277119))) (node (node (node (lf 4764852231) (lf 85772107743256) (lf 4764852231) (lf 4764852231)) (lf 100617059360903) (lf 14564335813) (lf 7584211025)) (node (node (lf 10403111059) (lf 116560312827956) (lf 10403111059) (lf 10403111059)) (lf 132504104607919) (lf 132506252353743) (lf 8523800663)) (node (node (lf 10330428900450345582600) (lf 15033262176) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3825655833) (lf 68725987057693) (lf 1157564759124345056)) (node (lf 18144022470681) (lf 140200686117023) (lf 9445746396616225063072) (lf 3244363))) (node (node (node (lf 9731907719) (lf 139648178307096) (lf 9731907719) (lf 9731907719)) (lf 10994736881380318609442) (lf 1925325) (lf 1153054011731607728)) (node (node (lf 86321931657363) (lf 12214689846) (lf 86321931657363) (lf 86321931657363)) (lf 12550840499) (lf 14698586323) (lf 8523833403)) (node (node (lf 87421711769747) (lf 138554572243056) (lf 87421711769747) (lf 87421711769747)) (lf 35738221977645) (lf 121510330736797) (lf 3244303)) (node (lf 35736342700049) (lf 11806208975238779502624) (lf 1071983720075411622) (lf 3375457))) (node (node (node (lf 42333143965709) (lf 139648446742556) (lf 42333143965709) (lf 42333143965709)) (lf 11611185293) (lf 15906480325) (lf 2007251)) (node (node (lf 6641530511650192507012) (lf 14227767363) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103915996881045) (lf 9002984002601856041108) (lf 141304224653501)) (node (lf 51131384602653) (lf 139101174472885) (lf 69825498701855) (lf 3244331)) (node (lf 123705863938201) (lf 565315) (lf 16980517101) (lf 3506547)))) (node (node (node (node (lf 4630585349) (lf 9663963152) (lf 4630585349) (lf 4630585349)) (lf 1351813) (lf 47834057990151) (lf 140203907735727)) (node (node (lf 114910844690577) (lf 14227767331) (lf 114910844690577) (lf 114910844690577)) (lf 16040452239) (lf 16040845519) (lf 2072821)) (node (node (lf 711652314142883974) (lf 15772319828) (lf 711652314142883974) (lf 711652314142883974)) (lf 135801968320663) (lf 14967070875) (lf 9445881518900173848766)) (node (lf 86441664369572064459407374) (lf 69823350956063) (lf 1585320401323032608) (lf 3473729))) (node (node (node (lf 10134560903) (lf 100065759117336) (lf 10134560903) (lf 10134560903)) (lf 11879637157) (lf 118761216065732) (lf 7583965233)) (node (node (lf 14161240211) (lf 12080472116) (lf 14161240211) (lf 14161240211)) (lf 16174686381) (lf 14027432081) (lf 7986667575)) (node (node (lf 88520954929289) (lf 139653010145376) (lf 88520954929289) (lf 88520954929289)) (lf 4362543129) (lf 139103322218715) (lf 3187075)) (node (lf 18144022437905) (lf 105015642808479) (lf 15906414757) (lf 3375445))) (node (node (node (lf 1122439) (lf 100066027552796) (lf 1122439) (lf 1122439)) (lf 1925295) (lf 1794243) (lf 958547)) (node (node (lf 117108525670547) (lf 139650191573046) (lf 117108525670547) (lf 117108525670547)) (lf 12550824083) (lf 1744981) (lf 17114816731)) (node (lf 120407060603027) (lf 33538661785629) (lf 8265136760400524181660) (lf 3375385)) (node (lf 88521357631641) (lf 106115691421857) (lf 925799) (lf 3514795))) (node (node (node (lf 112711552868493) (lf 105563719991326) (lf 112711552868493) (lf 112711552868493)) (lf 15906218125) (lf 15906480269) (lf 2023635)) (node (node (lf 17044108140563) (lf 15033172035) (lf 17044108140563) (lf 17044108140563)) (lf 1098981675319574676) (lf 12617996332616565440534) (lf 9445872513900345131196)) (node (lf 88521223397525) (lf 103915996946589) (lf 69825364418591) (lf 3309873)) (node (lf 106113677861009) (lf 1614019) (lf 139104396091565) (lf 3219847)))) (node (node (node (node (lf 11074084997) (lf 9664225296) (lf 11074084997) (lf 11074084997)) (lf 1368103) (lf 13893165191) (lf 131407143362735)) (node (node (lf 7674638256168252850316) (lf 1925155) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446959) (lf 1712209) (lf 2007221)) (node (node (lf 1253401) (lf 15033172054) (lf 1253401) (lf 1253401)) (lf 1107986125593821334) (lf 1810525) (lf 141304359002305)) (node (lf 122606352326807) (lf 106115691405495) (lf 141302345474257) (lf 3227973))) (node (node (node (lf 11208351879) (lf 116558433779736) (lf 11208351879) (lf 11208351879)) (lf 96768164659336) (lf 118761216065672) (lf 132507192107185)) (node (node (lf 46732801122323) (lf 139650057355316) (lf 46732801122323) (lf 46732801122323)) (lf 16174817457) (lf 15101206673) (lf 974905)) (node (node (lf 7969714099905612644488) (lf 138553901154406) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12685107355) (lf 139103053766813) (lf 3293443)) (node (lf 53328528793617) (lf 9371810785588751483038) (lf 134155586797732) (lf 3539285))) (node (node (node (lf 10268778629) (lf 116558702215196) (lf 10268778629) (lf 10268778629)) (lf 4094042157) (lf 5436448781) (lf 974899)) (node (node (lf 117108525703317) (lf 12885606464) (lf 117108525703317) (lf 117108525703317)) (lf 33538930286613) (lf 102762974726246480931749908) (lf 2072701)) (node (lf 120409073901723) (lf 106115557187765) (lf 9298167940976408625308) (lf 3522841)) (node (lf 88521357598865) (lf 141300197728433) (lf 876643) (lf 3211631))) (node (node (node (lf 9961593105863934074886) (lf 10603905054) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7449485359) (lf 7449747535) (lf 2056371)) (node (node (lf 47832447000599) (lf 1925187) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 103367511432038389123694614) (lf 9445872510601273245884)) (node (lf 121508719730843) (lf 7084401006900703232156) (lf 140202833862863) (lf 3506485)) (node (lf 8264866511433774596240) (lf 1613893) (lf 9298240007368015970476) (lf 3441021))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25560d983910799 0x255e46685d711a5 0xc824acc68d0d85 0x1f4a18cc3190cf2) (w 0xbf2190c75b0fe6 0xddc179c2f30ce2 0xc7210cc0e70432 0x84c17942fd859a)) (q (w 0x1c1a3e9c0e70eb7 0x1ac41cd895b8d8e 0x257e26484f892bb 0xe8e1d183ad04b5) (w 0x258632e86610e0d 0x13de27e865d09ed 0x13f63ab874d0f82 0x1bee37f866b0df5))) (q (q (w 0xb9237fc56b09ed 0x258e1648695018a 0x1f024b2c36d05ed 0x201c3c14967900e) (w 0x4a418487570f07 0x25724b4c0c50592 0x1ff43fd496b8ade 0x1b844b7c7d112db)) (q (w 0x17024b9c59312e3 0x17322dec5bd0cda 0x25d633c85c18d06 0x1c3a4bbc0ff0251) (w 0x5824bcc6770cfa 0x1d5a0bbc1770152 0x198c184497b92ce 0x1d2440587890e0e)))) (q (q (q (w 0x25f63e287c70e8e 0x25fe32f866509f1 0x13ae279866f09d5 0xc22279c67d09d9) (w 0x260e08189818592 0x261634c86d10de9 0x1fe44c3c8071009 0x1abc2bb86e50e0e)) (q (w 0x43400949898d8e 0x40c27d498b8212 0x263e20484ee931b 0x3f437f499181da) (w 0x22ec2f788bc8dff 0x26560f181449327 0xe861d083ab04b5 0x9124cbc1e10289))) (q (q (w 0x8542de4999842a 0x1a2c361499b880e 0x267e28288ae933b 0x2686368871f0df1) (w 0x1eda4d1c0e509d9 0x269e3e089a5900e 0x1eb24d4c7fd0f25 0x78444049ab8fee)) (q (w 0x26be0a289ad83f6 0x26824d8c6d10df1 0x1f3a4d9c36f0d36 0x26de40289b5900e) (w 0x13d44dcc9a709b9 0x199a4ddc4c90d1a 0x244a3f5c74d0fd6 0x1df24dec5070a0a))))) (q (q (q (q (w 0x141c48f49bf8fe6 0x26be4d788e09383 0x26bc0fd81e310ed 0x1a3c36149af828a) (w 0x1aec1dd831c9387 0x271e3fe87b8938b 0x17bc2dc49c98fa2 0x273628288dc9397)) (q (w 0x20dc41889c5109d 0x26d64da87c0939f 0x13d24e8c32905cd 0x1f5c3ea49d3936a) (w 0x27564d4877a8fab 0x23024ebc2e10792 0x1c0a4ecc8ed138a 0x1fcc3dd49db8d8e))) (q (q (w 0x277e330870293bb 0x165a4f0c7491019 0x278e3dc87450fa2 0x23824f2c40309d1) (w 0x141c49b49e78a0e 0x27ae283888093d3 0x268a4f6c6d10ded 0xe4c38349a38d42)) (q (w 0x26ee35489ba93df 0xc1c4f8c6590d85 0x201c3c849f3865a 0x26c638e89b093eb) (w 0x41a4fbc4bd087d 0x1e0c3c841078eaa 0x27e60eb81a08eab 0x19643ca89bf05d5)))) (q (q (q (w 0x217a3cac9d70792 0xbda4ebc85501ca 0xacc12d49fb8cf2 0x245c1d1891c93fb) (w 0x280619486c293ff 0xfaa501c40309d5 0x75c0d14a05857e 0x282625e85ae940f)) (q (w 0xb824e8c2c913a1 0x1bea170c2eb0cb2 0x1d243b042eb8bde 0x282e34c88ae8ec3) (w 0x283645f80e51239 0x1652505c69b1415 0x1f343d84a0f8f9e 0x1ec612784470ee6))) (q (q (w 0x1794508c61704b5 0x285616882f69427 0xbca50bc2bf07c5 0x185c3244a19841a) (w 0xdbc37c4a1b8bde 0x138250fc69b143b 0xebc1f44a218d1a 0x1d0c3ba4a2383c2)) (q (w 0x1aec18e4775849e 0x289e0238244944b 0xe9c514c2290631 0x28b63558a009457) (w 0xf8a517c0cf0279 0x28c61b7820d0746 0x1be2519c2290091 0x96a51ac37b0d36)))))) (q (q (q (q (q (w 0x1a3c5164a378daa 0x37406f88ae9473 0x1a6427649d793ae 0x119c21f4a3b8aa2) (w 0x99412d4a3d887a 0x29063fe877a947f 0x290e2a985f50df5 0x29163de87d70efd)) (q (w 0x291e2a886d11469 0x1b0a524c2d50025 0x29363478a4b8666 0xc62527c37b05ed) (w 0xecc12d4a518446 0x27d64fa880494a7 0x1ef2270c9e309c1 0x14a44264a558fae))) (q (q (w 0x22cc0fd88a894af 0x244c0fd88dc94b3 0x29760fd88de94b7 0x7b44704a5f923e) (w 0x9ac12d4a6183de 0x19dc342831e94c7 0x299e354895894cb 0x19223cac3510f29)) (q (w 0x1aec18f4a698bde 0x1e56199879494d7 0x91a3b9c773049d 0x152c51a4a6d845a) (w 0x29c6249862694df 0x1af42108a49063d 0x11b422d4a498456 0x16b42d784910a1e)))) (q (q (q (w 0x29d615b824894e7 0x29de159820d0491 0x194253cc2bf07d1 0x29f62fb8a7b856e) (w 0x201453fc96109f1 0x16543e7874d0f82 0x10c15382469503 0x2c4167811d04b6)) (q (w 0x3740a34a8394ee 0x21ec0094a8583da 0x23d44c5887e90f7 0x23c44c5887c950f) (w 0xb3434d8a4e9317 0x44408580129513 0x2a062b48a809517 0x235a546c2bf048d))) (q (q (w 0xfaa545c90f1516 0x1ffa547c1ed06ea 0x1b9417289bf937e 0x1a4c060852f06b6) (w 0x26fe4df86e49523 0x280a549c52f0dc9 0x26a43fd4a038a9e 0x51a54ac3cd1353)) (q (w 0x101c2df4a9781b6 0x1b6e36d86869533 0x20c254dc1ab1061 0x26ac3ef4a9d8382) (w 0x1f124d5c60d088e 0x2a864058a9f8fe6 0x1e1a551c6d10e1d 0x1c1c183880b0fe6))))) (q (q (q (q (w 0x2a9608188308f0f 0x16e42df82710bfd 0x9ac1388248954f 0x96a555c5ff1553) (w 0x1bc42784aad86f2 0x2abe17c82f30d0a 0x2ab2558c51f09e1 0x2ace17b8aad86ce)) (q (w 0x1b924b8c9710b21 0x1b9255ac7450ff6 0x2ae62cb8ab792de 0x1eba55dc2c905c5) (w 0x15a427a4abd8fe2 0x922560c6af157f 0x17ec2dc4ac380b6 0x2b1e1648306958b))) (q (q (w 0x2b2e3588ac9864a 0x2b361b4837d04b5 0x1d02567c9b70e0d 0xb4405c47418e86) (w 0xec4136825a8e87 0xb3417e82f905ee 0x2b4e169868695a3 0x15bc40687d50b21)) (q (w 0xffc2dc4ad592d6 0x1f5c3e34ad789b2 0x285256dc78915b3 0xb4c12d4a1581aa) (w 0x1b941e2895a95bb 0x1f3c3fc880b0b26 0x1f043e2874d0e8e 0x1b1c26486af09ea)))) (q (q (q (w 0x1b821e2c5290d22 0xe4c565474d8d8e 0x14ac06484da9597 0x1b1c3724adf8d2a) (w 0x25be4b7859695c3 0x164a571c39f07c9 0x27242c949d393a6 0x132435b84f495cb)) (q (w 0xb944ea83cc95cf 0x2bae26484da95d3 0x191a55bcab70b25 0x164a576c64f04d6) (w 0x1adc4c14aef936a 0x2bc636c825a9307 0xc2a4d4c9a90dc5 0x1d2c3af4af395b6))) (q (q (w 0xfa41b883a08ebf 0x215257ac1db07d6 0x27743ff4af78186 0xffc3708a2113bb) (w 0x1a442dd85bf0bd6 0x1b9433084da95f3 0x1d243ff87bd15f7 0x1d263be877f0e8e)) (q (w 0x1cee39e873b0009 0x136a39ec6910e91 0x1ffc33287470f76 0x1a4439e86e505ca) (w 0x136c4d38abe8e8f 0x1d1a3a4c4c90d5e 0x1dd43f2474786a6 0x1df62f5864a8eeb))))))) (q (q (q (q (q (q (w 0x1eee1188add0639 0x22e23dec2cd05e9 0xcc43a347e5859a 0x1d2c3c54747818a) (w 0x1ffe113825a8f17 0x1ef23a5c74b0f01 0x1cf417247818436 0xcc41a98663157f)) (q (w 0x1d1e06286910e8e 0x136a3b7c76f049d 0x2bfe3708afd93ba 0x96a3d7c7af088d) (w 0xd9412d4b0186be 0x239c42c8b0386ee 0x2c1e33086e4960b 0x1d143dc87fb09b2))) (q (q (w 0x1f9e3f487e68f73 0x1b5c2c281530a39 0x1dec3fe87588fd3 0x2c2e13682f69613) (w 0xcc6198832b114d 0xcc446083271151 0x3ec1cd89688663 0x31457b49698d62)) (q (w 0xb6605a82d895ef 0x2162586c5fd0b75 0x1c1a587c1d3038e 0x271c3ac4b118cc6) (w 0x1258ac4dd1627 0x222a39ac7370e6a 0x14ac26d4737874e 0x25dc4bd84fa962f)))) (q (q (q (w 0x1f1c4f0870292ef 0x2c66295859293c3 0xf1258dcaf309f5 0x3d427b43c58ad2) (w 0x2bc62f48af0963b 0x2c7e26d8b130251 0x1c62590cb1309b5 0x7941f04b238b0a)) (q (w 0x2c9e1698348964b 0x2bbe2b48aef1581 0x2b02594c6d10e21 0x197c1824b2b8992) (w 0x3f443a4305861a 0x2cb63c883d2861b 0x13ea597c4110b7d 0x195c27d4b318cca))) (q (q (w 0xb9433186e49667 0x1d143bd87fb166b 0x13dc4da85948e8b 0x1fee20884ea8ef7) (w 0x2cde26882d50d0d 0x35c59cc14f0171 0x2cf611588c09677 0x1a4c400877f1669)) (q (w 0x1a542958748966b 0x3d409e4b3f8192 0x2d0e03180a09683 0x2c6a5a2c55109d9) (w 0x278c56f4b1b8d6e 0x2afa4f1c4c90a56 0x2afe349835b0192 0x6225a3c3911591))))) (q (q (q (q (w 0x6d455b401b8036 0x1dd25a4c69306b6 0xa14333860d0412 0x18b41a682dd08fe) (w 0x1c0c4ad85db04c6 0x1fbc37086e50b22 0x1f5c3fc87cf1016 0x1f143e388070fe6)) (q (w 0x132459587490f82 0x14a436386930d5e 0xa3c04c42638ad2 0xe0619f838085bb) (w 0x51a047c28f011d 0x2b6c27d447f80d2 0x2c023bac6b7061e 0x9b41c247c186d6))) (q (q (w 0x1f1e1608b428f8b 0xe0e1c182530711 0xc161e887550609 0x1c1a1c4c531157d) (w 0x1b923f7c577072e 0x40c3ba47f393ba 0x11ac32447758736 0xa3c04848078c9e)) (q (w 0xf9415687c08123 0x30c42b4abf87d2 0x19fc13282f495b7 0x49a580c26b0dee) (w 0x20c0504b4392f6 0x2d3629884da9697 0x52e0a5814d0f61 0x5361288253077d)))) (q (q (q (w 0x136a5a7c61d04b5 0x21f25a8c95f134e 0xdc412d4b5381fa 0x160c3894b5586c2) (w 0x2c86590812696af 0x1b924ecc9d910ed 0x1b1c2988afd95fa 0x27625adc69116b3)) (q (w 0x2d6a4ecc0f501fa 0x11c18f4b5d8186 0x124c3124b5f808a 0x182430587b096c3) (w 0x1ec62d885cc8c17 0xbe25b1c0390289 0x2d960708147003e 0xfa25b3c57712b9))) (q (q (w 0xe945aa4b69855e 0x2b8a5b5c3e907d6 0xaec157825b16aa 0x12cc2d74b6d96d6) (w 0x27743744b6f8a8e 0x20164d2880496e3 0xf941f582bb0741 0x2a5e02f8a96934b)) (q (w 0x17525b9c3af10e5 0x5025bac6010826 0x1f125bbc145003a 0x1f1617c82f70676) (w 0xe845bcc28707d1 0xe825bdc36b0f82 0x2df61f283eb0572 0xe8415680830531)))))) (q (q (q (q (q (w 0x2df41b587c116f6 0x1be433f82f696f7 0x136426e851f0176 0xe9415d825a96ff) (w 0x2e061f283eb073e 0x2e0e10f84130ba1 0x96a5c2c2310635 0x5441a44b87873e)) (q (w 0x2e2e550895e9713 0x2e3635d83a90635 0x2e3e00e801f05e5 0xbf25c8c1510309) (w 0x246a5c9c6bd014e 0x5025cac68b0d1a 0x17bc37b4b978a0e 0x253c2eb893e9733))) (q (q (w 0x245426489209737 0x2e7e05d82f2973b 0x2d9a51fc289147d 0x1adc08185771716) (w 0x2e8601d85d09717 0x16fa5d1c0e509dd 0x27743704ba58042 0x1a0c17a4ba789b2)) (q (w 0x1ae42e84ba98cda 0x19b434182f89757 0xfa41458710975b 0x2eb42df4baf8746) (w 0x2ece25e864e9763 0x125dac47700f5 0x1b40a547418e82 0x52e0d8817302ea)))) (q (q (q (w 0xc6a0b9c2af0f81 0xc7a5bcc3a516f2 0xe943e04bb78466 0x22225dcc3eb07d2) (w 0x1fba5ddc8d30206 0xcec1df4bbd8d5e 0x26261cb8988877f 0x1b92529c3b914a5)) (q (w 0x87417c4bbf8a62 0xc6a5e1c69f1783 0xee43888bc58522 0xc7a5e3c6bb0da2) (w 0x2f2616682fd051a 0xbf25e5c6bd1709 0x2f241df4bcd8d7a 0x2c2c17c43bf85fa))) (q (q (w 0x24003811c9617 0x14c434889888013 0x1e6c3cc411d86aa 0xf3e1cb83ce8f33) (w 0xbf25e7c2870631 0x2a8427c4bd194a6 0x1b1c2bb87ef17a7 0x2b441df4bd58d5e)) (q (w 0xefe16682f71792 0xbf2568c6bb17a1 0x1c425e8c3a90d76 0x101c2774bd795e2) (w 0x2d762648b5c97b3 0x46608d800d0231 0x46e0f483a107d1 0x2f6e34584c91699))))) (q (q (q (q (w 0x16e25eec54309d9 0x96a5efc5f1080a 0x2d325f0c37306c6 0xe1a5f1c6950192) (w 0x1c421c3c25104aa 0x2f3c1f44be58cfe 0x13245a84bcf874a 0x2f9e01084ee96a3)) (q (w 0x1fba3b2c79b0ec9 0xd5442b47ef8d8e 0x185c5784be991aa 0x1e7a5f5c7170e26) (w 0x1e7e2008447157a 0x2af6166810f1389 0x2fb6445810311a9 0x5ce5dc81731701))) (q (q (w 0x2ee61b582bb07d5 0x2bc412d83b50e25 0x1c54339871697df 0x1c5e2bb895a8e2b) (w 0x23a048c03f0121 0x17a436e408f807e 0x189e2f286268dbb 0x188a211c3f90845)) (q (w 0xfec26a46238bca 0x18962f2862489ab 0x29c22ffc5e30bfd 0xd1c16c4a718bca) (w 0x2d862f28b6085b3 0x17b24b2c0dd12c9 0x81411045ed8bb6 0x10061f784008443)))) (q (q (q (w 0x183220dc3f10835 0xc9c4b1460d8bba 0x274634789d092c7 0x29b2515c1151455) (w 0x1a7454c4a6d80ae 0x2c3634b8b0c9533 0x2e8a597c69d165d 0x1a943834ba38d42)) (q (w 0x27be35889ee97e3 0x1fba5a6c6911699 0xde458047ef8d5e 0x1c5e35787169603) (w 0x29ca4bec6b112f9 0xc9c4b44a7387ee 0x2abe34d8aae92d3 0x2aaa3ddc6bd0f75))) (q (q (w 0x3fc4ec4aab8bc6 0x2df60f28b7c93b3 0x29224f9c6ab13e5 0x1aa45404a4987f2) (w 0x1e1e35887869503 0x2bfa5a4c52f1691 0x1a943614aff8d22 0x182e2ee860a97e7)) (q (w 0x2dfa5bdc1e516f5 0x1cfc0024b7f8d36 0x1639c80048e7f 0x93a39cc76d049d) (w 0x1eac223424f8ee2 0x1dc63d684468edb 0x199a223c7b3088d 0x1d72333c7fd0fda)))))))) (q (q (q (q (q (q (q (w 0x1e6c3b1475d8fae 0x1e6e3fa87a48ec7 0x123b6c7f50ed9 0x1fdc39c40058fee) (w 0x1dc63fb87708e73 0x1e9a3b4c7f10ed1 0x1f8c3d047a58fe2 0x93e3f1824e8f43)) (q (w 0x1e8a3a8c7cd0ea1 0x1f343d447a38f9a 0x1cfe3e6873e8f4f 0x4a3d4c9030025) (w 0xfec009445188a2 0xfde1fb801287f7 0x4a3d5c8950025 0xfb400947ad9202))) (q (q (w 0xfe61fc801287db 0x4a1fec3fd0025 0x115c009444b8896 0x1ece478801288af) (w 0x4a3e6c8db0025 0x243c00947d79216 0x1fb648380128fc7 0x4a3f8c8f50025)) (q (w 0x23f400947f5918a 0x1ff641e80128fef 0x4a41ec8f90025 0x20840094895915a) (w 0x4e42e80129043 0x116a008c01108b5 0x3c22d400b8016 0x116e34d8b00801f)))) (q (q (q (w 0x2a0a3ddc7bb0631 0x42c3e6485d859a 0x1d541e448ad8222 0xfea1e4c3911306) (w 0x13b427584d10812 0x11023aac6990a86 0x236e25e88c5880e 0x23c625e840b0881)) (q (w 0x23d6088810b07ed 0x23e61c881030611 0x8ac47ec6bd0ba1 0x240e3c583089203) (w 0x2d9c1948907901e 0x1aa408182c90736 0x1b5415b837e9217 0x17bc37d86f50ca2))) (q (q (w 0x17cc1c2490f8d2e 0xbcc17c85bb059e 0x260e10a869f175a 0x2a0e2f884b90c8d) (w 0xb12580c2750df1 0xb4417c42c58512 0x294c5124b67842a 0xcb419988a697eb)) (q (w 0x2fe6307864897ef 0x2fee1cb839111ad 0x44447a83f90879 0x1aa44af4bfd8216) (w 0x299411483fa97ff 0x15fc25785a494cb 0xc6c1d98a3e9803 0x183c4ba8247048a))))) (q (q (q (q (w 0xf22601c22b0d76 0x257a1e4c351064a 0x42c44a4c0592fa 0x89c5784c078222) (w 0x2fe438885cd0be6 0x30262d886b90c1e 0x183c605c22b0b99 0xfa2606c6bb0b62)) (q (w 0xae45c34c0f875a 0x2e1e1f583e5055a 0xbd2608c3a507d1 0x30c2704c13804e) (w 0x2c4c5104c158a56 0x9ac51b4a21825e 0x1c4a51bc6fb0df2 0xab412d4b138da2))) (q (q (w 0x3543d942ad8572 0x15962b285928573 0x21d260bc2cf1711 0x223260cc8d7075e) (w 0x306660c83a70752 0x136a2b2c5210ac9 0x1f3c4e3898712c2 0x1be260dc5930fa2)) (q (w 0x11c403d4c1d8daa 0xe6c2b7870a88e3 0x36407683ec983f 0x308e20f84389843) (w 0x1f324f2c54d13c9 0x3096005800f0022 0x2c4a613c0710145 0x2ec5584c298e3e)))) (q (q (q (w 0x30ae3b281909563 0x251a616c5290b2d 0x251e2ed85e10dc6 0xce41ce824f0f1d) (w 0xce62f086e0849f 0x13621cec6a11321 0x27b23c7c3f307de 0x1db43da49918e3e)) (q (w 0xb3417b44a7894e 0x30be1dd8b128f6b 0x30c62f282911559 0x1ed219cc5db0671) (w 0x1ef2619c69b06de 0xf8a61ac69b06de 0x1ca44694c378752 0x236261cc8d51182))) (q (q (w 0x30ee48489050e52 0x1c0a61ec5f70741 0x23a261fc5e10bba 0x2542620c71b0e3e) (w 0x310662088ed0e52 0x253c475872312a5 0x1a8448d4c419882 0x3116260843a9887)) (q (w 0x310a623c02b07ed 0x3b43eb4c438d36 0x30964738c249893 0xc2a367c6cf0e09) (w 0x11b42ad4c4b81f6 0xaec1f34c4d89de 0x1c8c1d781db17d6 0xf9c61e8650989f)))))) (q (q (q (q (q (w 0x314630785cc987b 0x314e30982310b99 0x44005800f0fe1 0x19ec38c4c55924a) (w 0x1a8406c8bd898af 0x1c2c32d870898b3 0x1c2e36a86fc8e13 0x261c184866313dd)) (q (w 0xe8c5f549ef8f06 0xe8c5eb4c5b8e46 0x2f5e39182bb055e 0x30f262ec9870e0d) (w 0x1ca416184c103ca 0x2f5c3078806987b 0xf8a62fc7230c1e 0x2a545704c618716))) (q (q (w 0x318e36a86f6952b 0x96c55685f70ded 0x319e3638ab698cb 0x3c6234c698ade) (w 0x26a64d483cc98d7 0x2dec55f82950f81 0x96a55fc1e516fa 0x235215dc2bb055e)) (q (w 0x3b40094b7b8a52 0x3c3f64b7d81d6 0xc22636c9450022 0x27ba637c7910f06) (w 0x3645be49ef8d62 0x27be1c989ee96fb 0x31c602884c1087d 0xe4c4f7879107a1)))) (q (q (q (w 0x31ce06c84ee93df 0x164c63ac9c909b5 0x304e60982f698ef 0x26de2c989b70e05) (w 0x31e62fa854d1309 0xac61588083013d 0xbda5c2c3b71709 0x21fa63dc0eb1606)) (q (w 0x12343124c7d81f6 0x32063c788ee98ff 0xc223b4c7690441 0x1f72641c0fb0722) (w 0x17b62f684010f46 0x1baa3d1c2230635 0x1a9c36147dd8bd6 0x1a345a84c8591f6))) (q (q (w 0x32261a986e2990f 0x15662af844d0ab1 0x16b22afc0dd05ed 0x32362c08c8b8952) (w 0x3ca647c4910845 0x3840a34c918012 0x1aec5944c9380be 0x325e25e8440992b)) (q (w 0x13aa64cc7270de9 0x17bc37a4c9b8a86 0x2f8415d8c10993b 0x2eda5c0cb8106c6) (w 0x19843744bb78d7a 0x1ae43078bd68dd3 0x2e8601c8ba0993f 0x2cba650c5f10ca1))))) (q (q (q (q (w 0x1d2c1744ca3803e 0x329e02a8144994b 0x26d62c989b509f1 0x2f841f1863f1321) (w 0x2d22654cb290c2e 0xc62655c56f0d8e 0x2ad4404422f845e 0x14bc1ad895b0d8e)) (q (w 0xd6c3308ab6956b 0x1f444e3869517c6 0x2ca2656c5290b26 0x1ca45c04caf8e3e) (w 0x32c602c81469703 0x1c1a659c52b1835 0x259c4c384f90606 0x2ebc5aa43038d6e))) (q (q (w 0x1541fd4baf86e2 0x32de0868144996b 0xf9265cc6030e11 0x2ffa65dcbb90746) (w 0xd2c3ee4cbd8206 0x87434182f30b76 0x2e823eec69f1786 0x3843ee4cbf8b62)) (q (w 0x50401b81468fbb 0x330e1668bc29983 0x1e7639a879d0801 0x16fa4b7c96f0dd5) (w 0x1c22662c6690cea 0x1c1a663c9870b8a 0x15843894cc98caa 0x17cc10d85ba9997)))) (q (q (q (w 0x333e1d783e4999b 0x33460e0856b0b29 0x256a669c5b10b75 0xa545e24cd58d5e) (w 0x335e359895e978b 0x2e3266cc40709d5 0x336e118861d17ca 0x33761ba85511341)) (q (w 0x1c0a567cacf0b25 0x9ac1f146058c0a 0x33863578b5099bf 0x1c543898bc515e1) (w 0x101c2744ce394a6 0x140466c4ce58a02 0x1ef41cf8a3e99cf 0x33ae2a186fa99d3))) (q (q (w 0x642676c4bd0ca1 0x39c5e1416d82da 0x33be3458bf28323 0x136a678c4bd0b59) (w 0x13ea286c50b0a1a 0xcbc3614cf381fe 0x1b0a67bc6a919eb 0x33ee3468cf9866a)) (q (w 0x1ef412082230f81 0x23fc34f82bf042a 0x28fa67eccfb1156 0x33fe1f583e50686) (w 0x241467e8cf51185 0x16c43434cfd8d1a 0x340e20484e89a03 0x1e3a682c3931219))))))) (q (q (q (q (q (q (w 0x311a683c5290d22 0x342617982f705a2 0x4a2685c0c10251 0x13c2686c32b03a6) (w 0x3ac1b68d0f9a12 0x341668288d89a23 0x13fe2bb897d09fd 0x33ca689c0a907d9)) (q (w 0x345635b83f307e2 0x15a429581cd0b25 0x1a44298878e9a2f 0x346e30b87149a33) (w 0x344a68ec6ab0d85 0x259c5604d1381c6 0x348619489c29a3f 0xbcc168821d07d9))) (q (q (w 0x3841f64d2385ee 0xdbc69180d11a4b 0x349e4848a391156 0x1a6c694ca011155) (w 0x1aac4848d270d12 0x34ae194899c9a4f 0x1a7c4554d2d8d56 0x34b46934d2f9a5a)) (q (w 0xfb40548b669a63 0x14a452a88010fba 0x26d23eec68b1a0e 0x40c699c56b036a) (w 0xfb40ae88791a6b 0x216c20888f30a5e 0x23bc6898d1109e2 0x34bc35583f30fba)))) (q (q (q (w 0x22ac28c85131a4e 0x28e4461415d9a62 0x344628385a88fbb 0x349e0fd85130a2e) (w 0x1c12697c5031345 0x1b0c37083010c56 0x34642988a551002 0x1fac163896510b6)) (q (w 0x1aac1fa83f3130e 0xfb2180c6c70d16 0x216c0ab836d0fa6 0x23bc18087b71a32) (w 0x2414484869f1a5e 0x1c94396872b121a 0x23dc3ee88ab1a4e 0x230c289851902ba))) (q (q (w 0xc06355895882bb 0x1a5c37c4d19865e 0x34c667988f29a4f 0x33d269bccf711e5) (w 0x34ee3478d398d56 0x34da3fdc0e90ff5 0x230a69ec8ab0d1e 0x34fe0ae883b1a76)) (q (w 0xcbc6a0c6ab1339 0x343e6108d0e9a87 0x343c6a2c95911dd 0x350c484836f0d36) (w 0x144c28c8d3f1156 0x20ec461832f0d56 0x2934455415d82ba 0x2424355869b1a1f))))) (q (q (q (q (w 0xcb43558d449a7f 0x352620384f09a8f 0x352461089c31155 0x1aac28985191a8e) (w 0x347269fcd3f065a 0x33944774d47865a 0x3536361868d1a97 0x57446c8d3f1185)) (q (w 0x175c47889049a7f 0x1a2c6a388c29a9f 0x5760ae88d91a7e 0x241269fcd4f11f5) (w 0x1a2c6a34d4f8bae 0x354e69b883a9aa3 0x26361f983f11319 0x2a526aacd5111b1))) (q (q (w 0x216c54ac3550a62 0xbea6abc1ad03de 0x356634788ab043a 0x31926adc6991a91) (w 0x1b4447f871b1a36 0x357620e85ca98cb 0x16c46afc6b90c36 0x442a68d5a9ac3)) (q (w 0x23ba6b1c8ff016e 0xbca6b2c32d14ce 0xdec0b34d67842a 0x359c5b38d69867e) (w 0x344c3558a4d1156 0x33243614d6b8d32 0x2b042b48ad9101a 0x3592664c3f307e2)))) (q (q (q (w 0x230c0ae88d91ad6 0x35ae4ce89089acb 0x230c19686ab1aca 0x30ac3e44d6591b2) (w 0x30ae4c6856b0206 0x1fc15287510eed 0x97c13e80930c6e 0xf444f981930b2a)) (q (w 0x1e2c3b287cf079a 0x11143e489670f32 0x7041c8832d0006 0x64e19686c28127) (w 0x58a12fcd6511e5 0x13fa13ec1ef03c6 0xa9608183f307e2 0x236427fc32d14cd))) (q (q (w 0x1dde11b85cc8ea3 0x18543ccc57f0e29 0x26344d3878e93e7 0x23cc3c7c68d0d56) (w 0x2c1f649a790f2 0x35b62578d658022 0x2362180c32d0601 0x35be35581938326)) (q (w 0x1a34484854311dd 0x1e3c43c4d718d16 0x35d606482e49ae7 0x28026bbc69f16cd) (w 0xdb40b34d798d1a 0xfb43ad8d7b867e 0x14140a0475b9a26 0x259419f816503c2)))))) (q (q (q (q (q (w 0x1d6c05780b505ee 0x274a3adcd130d42 0x22aa689c8f30ad6 0x7840b14d7d9472) (w 0xdd437d416383da 0x288e15f8a229aff 0x50c0a380af02c5 0x360e03481429b03)) (q (w 0x32026c0c0691b01 0x23dc42d8d858a56 0x361e47781fb03da 0x35b26c4c3750df1) (w 0x34744614d6d8972 0x34960548d249b17 0x4f267fccff05e5 0x363e0f08d8d80d2))) (q (q (w 0xdb46bd8165015e 0x14a43c74d7b867e 0x78447988f710f2 0x1a46c0813d0a0e) (w 0xbcc10983ed015e 0x34943ad88ef1af6 0x1a6c1b78d229af7 0x22ac6928d7b1212)) (q (w 0x5744618d8b0652 0x1d6c4554d2384be 0x348c346868f11de 0x13c212fc15d04be) (w 0x30846b3475b8b6e 0x24241b7868d11de 0x34e44614d238d16 0x34e615f82409a4b)))) (q (q (q (w 0x97c41d8d231a6d 0x161c38a4d239186 0xdcc37b4d7b8c2a 0x36462fe86970da2) (w 0x364e19f854d0df1 0x365605480e907d9 0x97c41d8d231a79 0x1a2c69b4d239186)) (q (w 0x230c12f8d3d9076 0x2a45274d979212 0x3532527c69b016a 0xcbc3558cf71ae2) (w 0x240e48187c89a9b 0x33dc67980ff0cb2 0x366e19f82f69b33 0x59605a80a902ca))) (q (q (w 0xcbc1e6834b05ed 0x367646c88c31076 0x2a626cfcd251075 0x368e10a8da18b62) (w 0x319448285d711f6 0xe4c4868d630b0e 0x56c34d80a90716 0x358e20385bc98cb)) (q (w 0x1e446d2c9671a61 0x1a344778c651b3a 0x216c0e281651b3e 0xfcc1f8869b149e) (w 0x97c41d86ab02ba 0x365c69188d91186 0x34c205ac0b50152 0x21e4641878915b2))))) (q (q (q (q (w 0xb241f983f1029e 0xb946d2877882cb 0x59442d83510182 0x59616483f307e2) (w 0x592527c69917b9 0x1aac05a88ab0d1e 0x230c12f883b065e 0x22aa05acd2311b2)) (q (w 0x5963478d591ad2 0xbda5eecd191075 0x1d2c1724c659842 0xcfc6328d0e9907) (w 0x5740b58167068e 0x23bc34c88d90d56 0x97c69180b517ba 0x34da632cd971186))) (q (q (w 0x15446ad868502ca 0x1a64632885b1b2a 0x2d41f68bdd11de 0x230c12f883b1b2e) (w 0xa2453140b582ba 0x57647f83e507d6 0xfcc1f886b709f5 0x97e35b8c2a82cb)) (q (w 0x77c531c0630279 0xfc40e389769857 0x25de07f86b707e6 0x11b6276846d09dd) (w 0xf32626cc4d09d9 0x23fc6b64c6598de 0x348e2a084ea98df 0x34c61c881c107a1)))) (q (q (q (w 0x16ea69bc48b001d 0x4340d44d598bde 0x16e213ec00d04fa 0xb043274d5b880e) (w 0x1a4c19282e49ad3 0x3944554d6d8592 0xcb41c98cc89b2b 0x26ec4774cc98d56)) (q (w 0x4f428280bb1b2f 0xfc408681e1132e 0x1da43a74d9d87de 0x198c03f86030eea) (w 0x65c61d8607037e 0x25ac60f825f0e0e 0x367443c81030736 0x1114197883b00ae))) (q (q (w 0x15a446c86ab0006 0x2b6440687c90eca 0xe1f983f11582 0x23ec11680571331) (w 0x1c0c61d88ab0c06 0x1b0c32a868b0d1e 0x2b0456c880d0006 0x1aac1f983f10ad2)) (q (w 0x96c1a382f48007 0x92453b828707be 0x22ac10a869f048a 0x20ec02a8d410652) (w 0x1c7c484868b19ee 0x23fc46c8003121a 0x1bc417b40038292 0x3945d184eb0d0a))))))))) (q (q (q (q (q (q (q (q (w 0x854557407f8a0a 0x1f243af8d0d0176 0x1fc41d80ff19e6 0x1a3c47788ab080e) (w 0x24246a386890d1a 0x1aac1f983f11aa2 0xe46180b50006 0xc2203fc69d17b1)) (q (w 0x1a644f2419793e2 0x111632a86c284bf 0x146c0b346078d56 0x37c5a2451b8daa) (w 0xe841f046f18d32 0xe00188f28e9f 0x9223b4c4ab0881 0x14c15f8775842a))) (q (q (w 0x1aac36183291156 0x23641b78d2893e3 0x2abe34686ab0602 0x2dfc4868d1f0f6d) (w 0x1b0c19488ab1366 0x1a341f783f307e2 0x1d4655787510d56 0xcb446c8163199d)) (q (w 0x59a0b1c6ab0d86 0x24340b1833f02fe 0x21e43db89671582 0x147c289878f1902) (w 0x341f983f10ea2 0x216a0b1c68d09ae 0x37425284e10396 0x4f4482881f0176)))) (q (q (q (w 0x7844f88abf021a 0x1e3c46c88ab10f2 0x2674294832d0652 0x23fc02a81631212) (w 0x1a3447986ab07de 0x1386029899682c7 0x364c007475191b2 0x3428b858702ce)) (q (w 0x144c276478f8da2 0xd1c6cd4aaf8a32 0x394557800d02ce 0x2afe344868f1156) (w 0x1bc42a8867d1469 0x1a3c48488ab157e 0xcb43a846f18d16 0x43447786f11a3a))) (q (q (w 0x164a378c8ef0a0a 0x26841f2851f035a 0xe2c1cd836f121a 0x1a3c18489091156) (w 0x1aac32c86890d16 0x36023a8c6ab0d86 0x3943508505155e 0x23643a883291156)) (q (w 0x259c049878b0f9e 0x40c2b5898d0f92 0x58c47786f110f2 0x1aac05a814911e6) (w 0x359a049c0031186 0x58e345890906de 0x96c273834705ed 0x10ec63883478f82))))) (q (q (q (q (w 0x130453b8047044a 0x353c02b88ff151a 0x1bc615e8a6d11f6 0x1f3c4b38d1511e5) (w 0x10fc1a3843a8ea3 0x2a3453b8047044a 0x165424f84a5120a 0x1bc440f81d10ea2)) (q (w 0x20ec6be88ff00ae 0x1aac34c8d6a868f 0x2ec0b146f1865e 0x22ac66e885b12ee) (w 0x1a2c347890d1212 0xcbc4798cf70ad2 0x20ec37883470de2 0xd1e3468cf682c7))) (q (q (w 0x22aa378cd1911dd 0x58c378475199f6 0x1d4447741639076 0x35ac3a8c6990d36) (w 0x35aa55fc32f0d56 0x24c41d832f0d56 0x19d454c4b459186 0xe2c3c78b13042a)) (q (w 0x23e41848a4710f2 0x24343c588ef1156 0x1f2432c868d0d1e 0x3fc68a8cf71992) (w 0x236455f8b4511e6 0x24c41d832f02c6 0x1aac05a88ff0006 0x353441d40039186)))) (q (q (q (w 0x59c1bf85191a5e 0x1be437a833f04ea 0xf0c34c85430a36 0xfcc1f88d988127) (w 0x108421e41638d56 0x175c47d84070f1f 0x58c41d850300aa 0x1c9c48689050726)) (q (w 0x3419680930e3a 0xc47b88c3016a 0x1f240608c828127 0x3d408681651076) (w 0x21c28b81e90352 0x1a3c0b381610756 0xcfc5f082c90652 0x287437c88ab0696))) (q (q (w 0x1a6404988d90e56 0x23dc46188ff0a86 0x3428d885b0006 0x26e468a4093816a) (w 0xeae1f783f30186 0x344228bc6971939 0x9f228dc1fb0e56 0x59c00783430112)) (q (w 0x21e428d85130a8e 0x1edc2b08967131a 0x23fc1f884dd1376 0x3435583ef07e6) (w 0x216c34683ab1076 0x22ac1b78cfe8113 0x7ec04480bb0192 0xeac41d88ff0e56)))))) (q (q (q (q (q (w 0x1a346b7885b0d1a 0x230c05a809311de 0x230a044c00311ee 0x8b45d5409389fe) (w 0xf9213ec4210b62 0xdd437d815d0686 0x152c04988d90e56 0xc47b808903de)) (q (w 0x16a42378d368127 0x4fa0aec6f50b5e 0xa9443c810d00aa 0x2364486832d0726) (w 0x19f40ae872b0e3a 0x37c55784ed1936 0x24c47786990a06 0x1aac05a88ff03de))) (q (q (w 0x23dc044854b1186 0x34140b140938006 0x576197872b0e3a 0x22ac4778a471219) (w 0x58c526868d0726 0x574355832f19ee 0x353433e86f882c7 0x23641ba86c30d12)) (q (w 0x20ec197815d02c6 0x1aac044854b0126 0x22600188f71186 0x24e39581fb0b51) (w 0x2422044c08911e5 0x3946cb41639aa2 0x2240b142a58176 0xb2417241639186)))) (q (q (q (w 0xe2c19f83e48757 0x3d4086830902c2 0x2434392800d028a 0x1de43c187eb0d8e) (w 0xb24194835b05ca 0x39406f88ab10b6 0x1aac1fa83f30176 0x141c02a81fb0d16)) (q (w 0x141c02a81fb028e 0x146e51688aa89ff 0x141c02a868b150a 0x51408689a6931b) (w 0x23bc4c6885b0a62 0x7ec02a850709fe 0x23dc0b188d91a7a 0x2d404489090006))) (q (q (w 0x140437840039186 0x6e41e640899186 0x58e15f8650816b 0x22604485071075) (w 0x1a3446181fb1add 0x1bc60728cd889ff 0x263604484ff11de 0x10dc268803b07f5)) (q (w 0x101c6728a99003e 0x4a24d3c4bd11b6 0x26e61f783f3162a 0xcbc35589a71a89) (w 0x230c044898d1076 0x1c9c6b5498d8d3e 0x31ba4d3c6ab0b5e 0x1bd43698a2d801e))))) (q (q (q (q (w 0x267448487270bde 0xcbc4d384b9095e 0x28b2523c6ab11fe 0x16bc36984b9095e) (w 0x23fc39385ef0dea 0x268c5c588ee950b 0x1454479890d10f2 0x12bc516857b0afa)) (q (w 0x23fc2d785a90972 0x14543968d548a2b 0x291c41d8a851212 0x224461898d0d3e) (w 0x23bc27f85ae8a2b 0x22425e86811346 0x355c4d3498d8a2a 0x2364486832d0726))) (q (q (w 0x24244c6872d0e42 0x1a7c46185b31932 0x268c477868d0cf6 0x12f428a86810112) (w 0x108c24885a68b67 0x10dc220803b09fe 0x23bc2d884bd0b66 0x145434080891346)) (q (w 0x1a046a588c317ba 0x13b227fc69f0a2a 0x7ec41d451589a2 0x16ce196832f11b2) (w 0x16cc27f8d711a39 0x3c6b2498d9186 0x193c23984971347 0xafc28788ff0ca2)))) (q (q (q (w 0x166639684ff0b32 0x269e120828d07d1 0x224396859919e1 0x17bc6314599931a) (w 0x1aac2cc8192931b 0x64e27f8d711186 0x23c227fc8ff1345 0x10c122459980be)) (q (w 0x1b0c2d98215028a 0x16ce02a86ab0d1a 0x101c27f84a91845 0x23bc37885350a82) (w 0x17fa2d9c0550b66 0x12a422048f184ee 0x28b610a85be9347 0x10f42118a478b62))) (q (q (w 0x2242d989a30d3e 0x3445b349a39186 0x1a7c4d1840b07da 0x16ce46180890b66) (w 0x16ca4d1c4d100fd 0x1a3469245b380d2 0x2abe2d885be950b 0x230c34685b31aa5)) (q (w 0x57433e8a1c957f 0x71448484e911b2 0x1b0c094868b1ae2 0x3fc67987c90ebe) (w 0x2ec075885b11e6 0xcbc35583f307e2 0x15043408aa682bb 0x574275807f1936))))))) (q (q (q (q (q (q (w 0x20ec55f88ef080e 0x230c47f869f0b66 0x169a044c1930112 0x1cac50e415d8b02) (w 0x16ce34b8b988327 0x22646180891af9 0x337250ec3930795 0x1b5c28e4abf8d32)) (q (w 0x123438a4b158af6 0x19f437a4b458916 0x119c23584e916ff 0x1a042dc44678d32) (w 0x2eae1c983089733 0xb8a5ecc0d307d9 0xe4c4be4bdd86a6 0xdec2d94c3b8ad2))) (q (q (w 0x12ac3274c638da2 0x31c6246864898df 0x350c4614c838ca2 0x32762d885b89937) (w 0x2424664c5ef1335 0xcbc35586c30d16 0x35f454288ef1186 0x107447d4a859186)) (q (w 0x12c24f85d70876 0x1d7c3e7812d0b2e 0x345407f87c912ce 0x13fc42d81c711e6) (w 0x147c29d85510a9a 0x23bc2038c9b1212 0x2a144828d250d1a 0x22447b88c3065e)))) (q (q (q (w 0x35243408a2c825b 0x1aac64d89090ea2 0x23bc203868f1156 0x4b44618d250d1a) (w 0x216c4bb88f2825b 0x22ac09680bb01d6 0x3494346868f11de 0x22447b88c3065e)) (q (w 0x1d4630c8648825b 0x7c4bbcbd900fd 0x10dc2208681083e 0x141420385b90b7a) (w 0x7c02a8bd8945b 0x1224340843d00fe 0x141451685b90b7a 0x25e44bb4a2d880e))) (q (q (w 0x122c246805500be 0x101c2828437087a 0x25e6034844092ef 0x101c28289770912) (w 0x194256844092ef 0x243457781cb103e 0x101c51686ed12ee 0x1a6428f83f307e2)) (q (w 0x154442d88f30a0a 0x23dc2a6853b09fe 0x13fe096883b0112 0xa9c40fc225048d) (w 0x263e071898e92ef 0x1d0a516c05507d9 0x1a2c6c54a8589a2 0xfb25ecc4ff1212))))) (q (q (q (q (w 0x23ca64dc05300ba 0x4f40f088790206 0x22ac072832d11b2 0x4b441d88c30652) (w 0x2a1464d4ccf81ea 0x39400180f5199e 0x20ec46183291156 0x15ac2c94a85825a)) (q (w 0x21e43e781b5199f 0x594084885b12ce 0xb44479874312ca 0x23dc00188c309a2) (w 0x4b441d80e50112 0x25dc1f640038d42 0xbe417b82130f82 0x4b441d8c9b11fe))) (q (q (w 0xf84176824892ef 0x96c1d181e1054e 0x1b1c4868a7710ba 0x23fc0b287c30cce) (w 0x230c35583f507e6 0xb1c345812d1076 0x24244bb88f3059e 0x326c35080e509fe)) (q (w 0xca44558a850006 0x2f6428f832d11b2 0x596096883b1186 0x6b40f08d1310f1) (w 0xc64d8165027a 0x236445580e5150a 0xfc45ec832d0652 0x1aac04488f707e6)))) (q (q (q (w 0x147c096883b1186 0x5965a2864c8007 0xf9447981e11ae5 0x1c7c0348a770746) (w 0xdbc096883b11fe 0xca4455832d11b2 0x23bc346851f0d86 0xb1e46186ab0006)) (q (w 0x259c1f88ac111e5 0xfcc28f84d90f6e 0xc477868d07de 0xb1c486808911ee) (w 0xdb406e8d66858f 0x236445582c70ab2 0x1a34361832d0652 0x1aac044800311de))) (q (q (w 0xe096883b1186 0x23ec163c22d0489 0x27c448285d7042a 0x3440708c9b07da) (w 0x20ec484868b1186 0x13fe6b382ed825a 0x1a7c1248b671935 0x1f0415382ed042a)) (q (w 0x4b441d88ff09fe 0x2364196899c85db 0x242446186ab05da 0x23bc28286f085db) (w 0x1a2c176851a89ff 0x23ba176c8c31212 0x1a3427f451b9b0a 0x20ec46186ab0d86)))))) (q (q (q (q (q (w 0xc3ee88ab025a 0xfbc1f882a489ff 0x24342b4812d1076 0xbb419688d91366) (w 0xc46183291156 0xdbc6b3808911ee 0xcb419488d91156 0x23cc17688c309fe)) (q (w 0x22668788d88007 0xe42df801f07d9 0xc64338868305aa 0xc7a096c003063a) (w 0x1aa452642ed85aa 0x21e23eec8f309ff 0x15a42b5890d157a 0xa9417c485d8006))) (q (q (w 0xb3434f885d042a 0xfbc1f887dd1156 0x156a152c8f30006 0x30cc27585b908e6) (w 0x2e8c0728681099e 0x146c34f82cd12ca 0x216c27a87c3138e 0xb3434f896510ba)) (q (w 0x23cc00183f307e2 0x4b44cb451b91ee 0x13ec43c80f5025b 0x1aec1d489670ad6) (w 0x32448687b71376 0xfcc1f88b3f15be 0x23cc354800307de 0x1aec087812c8fbb)))) (q (q (q (w 0x15ac48688791832 0x23cc00182ff0ad2 0xfb41ba801a825b 0xdc085851f1212) (w 0x5040a384d91a0e 0x216c0f689bb0176 0x22ac00183ef0fba 0x13d43e189c70a36)) (q (w 0x1aa415288d9025a 0xfcc47988f707e2 0xfb43408ca28037 0x4cc01b810b09de) (w 0x274a099c69d0006 0x13ac0a0851f035a 0x23cc35483f307e2 0x34c0718a2c8a37))) (q (q (w 0x236409681330a36 0x6c47788f7054a 0x165424f84408267 0x4441f6451b835a) (w 0x51c0a280d301c6 0x6c47781330a36 0x4b427a89670f9e 0xfc447b82a511b2)) (q (w 0x23cc354800307e6 0x9141158d3e8037 0x44408583ed042e 0x3654477412d8006) (w 0xfcc3db84dd149a 0x16f2099c0bb07de 0x85417a8ad104ea 0x293445582cd0d3e))))) (q (q (q (q (w 0x15dc486800311fe 0x2364099896709ea 0x50c4ca81fb10f2 0xfcc1f8812d028a) (w 0x1a400d88f30d52 0x4b611582448037 0x329a099c0d31345 0x1bcc5cc42a58222)) (q (w 0x39417b8ba309d6 0x242447788ab059a 0x1a24345868d0d1e 0x330a00dc0030036) (w 0x1a3c47788ab01c6 0x23ea28dc0030d1a 0x241412285d70456 0x293446c8b81042e))) (q (q (w 0x242442d8a891156 0x23bc6408d070a56 0x23fc283850511ee 0x271c09d8139026a) (w 0x23cc1f984fb0f86 0xfb428d80f507e2 0x6c00181110216 0x1eea28dc8f30d52)) (q (w 0x1f7600188ff14a6 0x16fa42ec6a911e5 0x230e108831f0ce2 0x1f724b2c6971395) (w 0x1af428d822b1186 0x302a3eec5b10006 0x2b6440687090c02 0xfcc1f88ac10ad2)))) (q (q (q (w 0x23cc2d880030d7a 0x23da461c7dd121a 0xe2c46189778a0e 0x146c00d88ff0f76) (w 0x16e42df82710006 0x98c4bb48c38b62 0x242447788ab11e6 0x230c34b869d0d3e)) (q (w 0x24342e1801b07e2 0xccc45547dd8fba 0x1bd2461c8d9042a 0x1a5c36885ef0e36) (w 0x1c6431d85b892ef 0x19fc33886830e26 0x1aec43c83bb138a 0x13d448685610ad6))) (q (q (w 0xc1f983f11582 0x2a246c380889397 0x2ec484885b027a 0x320426e8d070a56) (w 0x1a44e587c3138e 0x23bc34685d7120a 0x141c28288f711e6 0x6c00183ef07e6)) (q (w 0x1f7447d885d0a36 0x22635486c28037 0xea418c451b8d1e 0x272e25e89788fbb) (w 0x27c62a1869909d1 0x28b62a1871d1309 0xbe2542c22b063d 0x6a5ecc0e50d42)))))))) (q (q (q (q (q (q (q (w 0x337c4f64c33880e 0xb4c14a825a9903 0x8ac108831f0632 0x1bf2651c00311fe) (w 0x326c1224cc38a3e 0x173418f8ca305aa 0x1af400d88f50456 0x6c20585b10006)) (q (w 0xb3434f82f89937 0x504219813c9947 0x1a3464244338036 0x23d2642cc3311de) (w 0x337600d80030816 0x230e1228a8d1185 0x1a7c10a80d105f1 0x2ec0f6843299bf))) (q (q (w 0x15a459f89bb10b6 0x9241088bf5121a 0x22ac19988d9057e 0x8a41f682d519be) (w 0xfc42eb89051186 0x23bc00183ef11fe 0x6c2058c851866 0x326c47d8cdd00d2)) (q (w 0x1a40a2443391e6 0x23640fd885b8a0e 0x99c12448c3949a 0x23dc35388c2990b) (w 0xb5466f88ab0866 0xfb464d88fb0006 0x10ce00d800311ea 0x2362461c40b0035)))) (q (q (q (w 0x28fc455839f1496 0xc641228247042a 0x23d4219822900a6 0x326c47d86a71186) (w 0x1a3400d800311fe 0x4f200dcc3311de 0xcdc361443383de 0x23de00d883b1187)) (q (w 0x24162eb8cc91209 0x30ce35d83bb0645 0x1a34484890511dd 0x293445588f70d16) (w 0x24160ad834891ef 0x2ab264dc22b0005 0x242410a87bd170a 0x23fc36186890d16))) (q (q (w 0xb3400d883b066e 0x23ec35e8a4d1156 0x2aca5c2c00311ee 0x24342d885cd0c3a) (w 0x1a2c5de89091936 0x1b0c05d86890caa 0x2b643af880d0252 0x3f40dc84fb0f92)) (q (w 0x23ec35e8b8510f2 0x293445582cd11ee 0xfcc47f83f111e6 0x6c41d83370006) (w 0x23de10a8ca290f3 0xc486c2151869 0x270a559c87911b2 0x2acc4558b85866a))))) (q (q (q (q (w 0x16fa559c01b1076 0x15c12244e789ce 0x23dc10a8c210452 0xc36183351156) (w 0x2424345801b1076 0x2f142e649099566 0x1f0435e85b10456 0x8542eb87bd11f6)) (q (w 0x33f445582cd0d3e 0x23fc48488ef19f6 0x236400d883b0006 0xc2a42ec85d10f2) (w 0x443d9487992fe 0x22ae48b800f0016 0x1eca477c3b5182d 0x189247dc0d101c2))) (q (q (w 0xb3c17a48ff8516 0xa9c4fe4909842a 0x89c155824693fb 0x305e35e831a9567) (w 0x1104249803b0845 0x6d45724c21886e 0x172a572c52b15be 0x1af45694c9b8d72)) (q (w 0x33761bd885895a7 0xbbc12482870489 0x16c44804cf7955a 0x14a436389b699fb) (w 0x7540e0881499ff 0x2a760e98a9c9a0b 0x341e32c86530611 0x1c2e12d8acd0e15)))) (q (q (q (w 0x1d0605f80cb0e81 0x1ff2687c5290f71 0x2124005800f0022 0x134406c87429a23) (w 0x59e1a181668e87 0x19f433b871d16ad 0x12a4259800e9a27 0x32565298c949a2b)) (q (w 0x3fc35b897f0611 0x96a68ec9670f06 0x1bd413a8d1f8676 0x2c6364d258df2) (w 0x6bc6854c6d928a 0x1b1c1ad8a929a17 0x1a428281469527 0x34be35488c29a53))) (q (q (w 0x16c10782b50485 0x2ebc33f8b789a6f 0xea439283e516aa 0x11f420d4b798d76) (w 0xe4c2b48a7e975f 0x80c1038bdc9a7b 0x1745b387aa97bb 0x1a4c5ee4d3f80a6)) (q (w 0x1b0c32a8bbc97bb 0x2ef63528ad9101a 0x13e46a2c6570d85 0x1a9419b8bbd1a97) (w 0x147c5a84bbd8aee 0xd5455b4d4d8176 0x3845e14d4f8a5e 0x180e301889c9aa7)))))) (q (q (q (q (q (w 0x1e8a6aac267047d 0x3b45e04d57874a 0x44418f4d658d42 0x42c3d54d6b8452) (w 0x14c4cc4d6f8222 0x34407087ab0452 0x3843d54d7191ee 0x2a544514d7381a2)) (q (w 0xbd40dc83370d36 0xcec43888a51126 0xb341d883b3073e 0x1a341c58d711066) (w 0x1f0446188928767 0x1a3410a869f05ea 0x20cc44f80d9112e 0x22743538bc91ae2))) (q (q (w 0x2a56166831f0456 0x96c133869f1825 0x225c42982490766 0x359410980e7003a) (w 0xbf41148a950f56 0xb3444f831f1792 0x84c00e82448767 0x224c5de88a4952b)) (q (w 0xbbc1068ce914a6 0x914123887105e2 0x1eac01b81151132 0x20cc44f8313152a) (w 0xbc605380f51ae2 0x2282674c6a71185 0x33a444982bf0bae 0x7444b82490d1a)))) (q (q (q (w 0x1eac44e8d650426 0xbc418d80430456 0x20cc16683b3014e 0xdc4cc42f19ae2) (w 0x29c18b8a950f56 0xe9452843b385e2 0x85417a87c11333 0xbc433482cd113e)) (q (w 0x26744514a958766 0xcdc351889f155a 0x2a544498d711066 0xb34178866905ea) (w 0x2a56144824085e3 0xecc17882230632 0xece07e8bbc85e3 0x45a178c21505e1))) (q (q (w 0x23da5dec229015e 0x12f432542f185e2 0x1ec611887b099d3 0x21c23f0c7a50fc1) (w 0x7e40504d718ad6 0x277c27c4d7d8986 0x1a2c2f788a293bf 0x361600587aa9b03)) (q (w 0x361e10a85ef19a5 0x34226c5c68505f1 0x33da684caad1ae6 0x16ec5d68ba900d2) (w 0x85434d889f0bde 0x89c1168d0899ef 0x34262d882450b7e 0x85454c8959112d))))) (q (q (q (q (w 0x364e2eb889d0b62 0xf926cac21b1619 0x1a0454c4d9783c2 0x183c35c8b289b33) (w 0x36044cd88969b37 0x224435586c30d1a 0x33dc419499b85e2 0x266c1788891065e)) (q (w 0x22443558d929337 0x33de4cd88a105e2 0x227403482151a11 0x228434d889f0bae) (w 0x33dc19788331336 0x9024cdc2f11122 0x3c6c24cf7841a 0x1b1c2b487029a13))) (q (q (w 0x36162948aea9b03 0xcb44cd8d411145 0x1c4a6c9c2f11122 0x35cc69f4d9d8d72) (w 0x35ce0728d289a7f 0x134462c4d9f83f6 0x36962378aaa98b3 0x24223a7c1e10e9d)) (q (w 0x34fa6d3c69f06be 0x1eaa69fc69f00a6 0x1a7c5b38bad174a 0x27f412082490072) (w 0x364c449889f1b4e 0x17ac3744b67842a 0x271c4b685bd169a 0x4bc510875907fe)))) (q (q (q (w 0x14c403388170386 0x35417a88530696 0x1eac16880d9112e 0xcbc5b380bb003a) (w 0x12c01c8d3f1066 0x369c4fe82490482 0xbc4448889f042a 0x224c4cd88a30d16)) (q (w 0x2da2178c69f1b26 0x32ec5dc87c10746 0xba41ad88528dd3 0x80c10380bb01be) (w 0x266e178888f0d26 0x266c510c50500fd 0x29e25b3c8971482 0x14c09e4a798752))) (q (q (w 0xb543d54b698222 0x2da409e831f00ba 0x2d9a5d2c6bd0456 0x223c3498667098e) (w 0x131e103820905e2 0x33e25b3c00f0f55 0x20cc178888f0d26 0x1a746a444c7898e)) (q (w 0x34fe0dd8cce9977 0x14146a4ccf91065 0xbc4447869300fe 0x223c1998bdc9b27) (w 0x18546374bdd85e2 0x17c410b8b6698df 0x1a0444f86511532 0x2d9e63784d1099e))))))) (q (q (q (q (q (q (w 0x31bc5b384b51a11 0x133c44f82bf0e46 0x10842e84b6789a2 0x85c3d5822d1a13) (w 0x22842eb889d1532 0x19dc34084d116ce 0xb9c19a883296cf 0x2d9c6c980bb1336)) (q (w 0x80c1038bdd1126 0x2294178888f0d26 0x83c12442e78d8e 0x1eac12d805d16cf) (w 0xb4c114822313fa 0x227c512831905aa 0x108c21e4bdd8752 0xb9c2634d9398de))) (q (q (w 0x1b0a173ca41112e 0x131e178888f0d26 0xe9c452871710e1 0x214a6d4c38b0752) (w 0x7b444d88711956 0xbc444781fb03c2 0x20cc06f8d289b57 0x36b6178888f066a)) (q (w 0x43c4cd8c2b102d 0x2adc438874b0396 0x2a4c2978cab1006 0x226c2b48dad10a6) (w 0xfa41f0872d0696 0x224434986c71b56 0xafc19a88330652 0xbc444783331126)))) (q (q (q (w 0x10246018d92902f 0x4446b78139026e 0x22943918bdd07d2 0x20cc15f8da9102e) (w 0xccc19a88911126 0x223c44f84c70652 0xb9c404889705e2 0x16e4235844085cf)) (q (w 0x101c2d88069154e 0x175c44e85050d3a 0xcd441988a1113e 0x223c36f82e7098e) (w 0x223a173c89705e2 0xc6a40bc2f11a56 0x1b644fe499b85a6 0x226c39283e90e26))) (q (q (w 0x257c43885610ad6 0x1f0c5ee80f5021e 0xea435d82e7113e 0x223c26383331126) (w 0x1b6640b889105e2 0x2f746b782170b79 0xb7c37585eb07fe 0x226c29484db09b2)) (q (w 0x25b45f1885316f2 0x1a4c44f86d9138e 0xccc44982e70992 0x205c44882f1111e) (w 0xafc45046d9898e 0x22745aa85d707c2 0x2de644f822b0446 0x43c4af857710e1))))) (q (q (q (q (w 0x214c5bc831901ea 0x20243db8da917c6 0x1b1c33387eb0f86 0x82410386d9114a) (w 0x224c17384c90d26 0x2244178888f0666 0x32b236cc4c7102e 0x226c43888530ad6)) (q (w 0x6b40fd81e103da 0x131c19988930db2 0x352417382f1111e 0xb9e178888f0d26) (w 0x131e1788cfb111d 0x7b436ccae313f9 0xfaa40bc89f151e 0x226c0fd86d98db2))) (q (q (w 0x205c26d88530a56 0x1a5444f834b05be 0x2822571c2f1111e 0x29344494a098a0e) (w 0xbc444781fb16f3 0x136c064885297bb 0x223c34a851f0a96 0x2f3c5f04c0385e2)) (q (w 0x1a5c37c8a4d1126 0x228c178888f113e 0x257c07a88910d8a 0x2f7428385a90ac2) (w 0x223c51c82e71066 0x1cac5bc4bdd85e2 0x81c3f5896717ba 0xbc444786950412)))) (q (q (q (w 0x228c2648c03098e 0xdd440b420985ce 0xca419988911126 0x11fa40bc2f1111e) (w 0x33f444e447f8a0e 0x43c6b88bfe96f3 0x2f76034813d01ea 0xca418580f51b19)) (q (w 0x81c1028bdd1122 0x1e0c44d82f1111e 0x824263883312ce 0x224c1998a66840b) (w 0x2f76178888f03da 0x300e1788a4d111d 0xf6c3848a6d0c05 0x229418c85690716))) (q (q (w 0x1b0c40b871f0452 0x300c4498b811142 0x28e43d588910222 0x2f7410280db019e) (w 0x82444d8adf10a6 0x227c4c384c71066 0x1a5426482e71146 0x1e32102c2f1111e)) (q (w 0x2b7c1ae84010f42 0x1184571872b1136 0x81c26d84dd05d2 0x93412582030002) (w 0x224444986951146 0x223c19a88330652 0x85c6b7400185e2 0x22740348ba5025a)))))) (q (q (q (q (q (w 0x7b439488a10bae 0x2ec0648853102e 0x224c44888330002 0x1b0c5268329066a) (w 0x1a5426482e71146 0x8143bc82f1111e 0x21c42b58b188003 0x6b40fd81e11136)) (q (w 0x227c40b88530db2 0xcd441983291122 0x2de2102c2f1111e 0x228459585d70826) (w 0x1c7c394889b114a 0x32417442098e56 0x205c10288530696 0x224c44888330412))) (q (q (w 0x1b0c5268329066a 0x271c3a589670fa2 0x81c00087bf0f6e 0x1a5417388a30406) (w 0x223a000c2f1111e 0x2f82101c2f11386 0x56c05c42058c2e 0x8261548b4a840f)) (q (w 0x164a125c48b0b5d 0x16ba126c56903a6 0x1ec21aec4bd0a02 0x14ec27444018d7a) (w 0x1c088800f14ca 0x10f422084890846 0x141403484070266 0x225c34c889f0b86)))) (q (q (q (w 0x224417388a30002 0x80c19a88330652 0x1eaa263c2f1111e 0x4cc2108a99042e) (w 0x180e67e85b10a0a 0x17ec2828b9913c9 0x227426386d9881a 0x444b86990c06)) (q (w 0xca444882e71146 0x223c10183351066 0x51a000c6a905e2 0x147c37d420380ba) (w 0x6000889885cf 0x1924328848d0c4d 0x17d425c865085e3 0x131e3528a4c891b))) (q (q (w 0x20ea301c68f17e5 0x11dc478401b8036 0x1e3638f8d9088ef 0x23ea3d0c71b1b35) (w 0x141409947ab81ca 0x1ec628088da8267 0x339240bc7211801 0x11a423348338d3a)) (q (w 0x20ee34b898c88cf 0x64a2ccc5070b31 0x1c6c63141938d36 0x21c634f890890a7) (w 0x1d52447c6b1183d 0x1adc47c47558a02 0xf260d983c89123 0x2a4a449c6b719e5))))) (q (q (q (q (w 0x1c7c51848978d26 0x1ee634887b89133 0x31ea44dc6b918bd 0x1aa4643489d8d42) (w 0x1ba639186e8913f 0x336a450c2a7134d 0x26e400d48a38d7a 0x236e0e38c14914b)) (q (w 0x21e2478c6bb19c5 0x1abc4ef48798d6e 0x23ee38f8ca891f3 0x174a484c6b11a79) (w 0x337a2e7c5cf0cea 0x1abc6c045d385a2 0x226e227889a931b 0x2ad2451c3b91145))) (q (q (w 0x83461a49a78d26 0x148429384469373 0x149e0088c6a888f 0x3d41888ccb12bd) (w 0x43ce43118cfe 0x277e38e8aa28f3b 0xd2c26d8a4505c1 0x279637a86f70a3e)) (q (w 0x21e63c1896710f1 0x257a518c6bb185d 0x2d324bdc12912f6 0x198c33286e513ba) (w 0x3fc09549dd8d22 0x1c7c6ce4a45865e 0xde437d4a658da2 0x14042d24a938bee)))) (q (w 0x8a41224ab5897a 0x1c0794ae380a6 0x1d4c0664b4b801a 0x32c2066c0010e6a) (w 0x7ec0a3473581c2 0x2eb459747538a06 0x2e960728b798426 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,35),(1,1491011),(2,14499438098204019703812),(4,100066162565253),(5,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,702641815212294172),(13,548888),(63,118761551708308),(68,7785340984),(71,113260906021007),(72,113260906135695),(73,76472860125378542650794137),(90,96716463925156082222358553),(102,163423802254450952530827460612),(131,118476722705714804257079302),(140,100066162573463),(141,77379886544978794094362783),(142,38388006850642804872568861),(150,127005875273864),(153,14295441555),(165,25942836127355921462632720756362311845709443399697),(166,1144019871287582878),(174,68010194893607205894095007),(177,1153054011597390017),(178,633902378027517763353822347440),(179,981889732597473426),(182,5801001907481576369783034735730710),(185,77380144839928223144255648),(187,837758051981418645),(200,99517748977797),(201,9335178524913699397813),(203,11437512784544570728470),(257,972865490711117957),(258,77078356138432824461500605),(259,63475505413779753958277267),(260,7674633752569565028488),(268,99517413433477),(272,1324114368627269638),(279,855784546259615879),(293,77379554494593114159308960),(294,106390158035981836829073433),(295,2555846072693576652367855465283614),(303,1139529467276443853),(305,314474552673922235021151223861),(318,17114652807),(338,972878135564640391),(342,1053948428160475281),(344,72845455265533977341075596),(348,64079746868077093224218708),(349,1085496166010273969),(354,8855301951524280041616),(355,127004599976071),(364,100067639189659),(366,53199193175658590463164552),(368,11363464596172608667668),(371,1153060608666992733),(373,1153060609002799292),(374,1107986124788383891),(376,77380624486822979638263982),(377,103366241058964),(382,1107989974220185750),(384,5704785975),(385,1022576860345925811727336153143),(386,160950945523586523114898718742),(390,6715326459403781218327),(392,56829689748087464120031080548154400853),(396,104465886920854),(400,2892057),(408,864791196093325337),(412,1711436585663029340),(419,47834460512281),(430,9445818456959310536864),(448,9298023808193998979227),(449,1135012671898681500),(451,1135011022027219100),(452,4612068855185597153309),(462,972894631594729605),(464,1053948428495978655),(465,1148546560793501868),(469,93091568025198314727579668),(473,572004985794191385),(479,5152341179579961632288473840009364),(482,38388006895679902000398401),(484,26296534901074886576562205),(487,96718751334932020552007711),(502,80273342496835),(507,108311694327940),(508,109411205955716),(509,116008275722372),(510,124804368744580),(512,130857387352239),(525,1468229558850871302),(529,126457663250566),(537,8301741982433502462088),(546,8255356984),(547,123314344747336099095494722),(549,112709740839044),(552,113809252466820),(555,120406322233476),(557,1153060604975915181),(563,9445872495206566863053),(566,9002984002601856114836),(568,887303695062114436),(571,138554573168781),(575,123705796796564),(582,9445872508951267483824),(595,277330608654923736974124138512),(611,8523358261),(618,119860996235410),(624,7969862721992052097159),(627,9003029040797354066069),(629,990910679573102740),(633,9261364524272049627284),(635,1540282755446259734),(638,1265563178176659478),(639,5839003701),(646,12544308439912179998740),(650,9003002018649833898131),(651,1153060609606951132),(653,5838929973),(659,8634058124478226407589),(684,1135030266232471708),(687,9002857884217955819673),(690,12986944727088862855199),(716,132506251894917),(729,1153060609606951100),(734,15839297700),(736,1108016365720461478),(743,130857387475110),(745,12147957907),(758,4132561606656395673604),(767,1135039063399170220),(769,8523284533),(770,115457101795695841719861327),(771,8254849079),(773,2576140873485644109582156943425570),(774,13503521126143398363182),(785,1080995317645164718),(786,1144046262788145326),(787,1144045712428351662),(819,126035018231867610875183154),(871,14093884494345342009403),(876,1139544860439191705),(877,74357940935341590908985522),(878,1144052860663316666),(884,9408924973757881557152),(888,990910679572979865),(893,1153060608667254972),(895,12618009843414641926169),(900,1720444884026638398),(901,626471413061316077540284399773),(906,1153061708313116862),(907,14093884498192089202719),(922,7969808679346279424133),(923,9298028312893338910750),(924,14499618255385133416482),(925,14647012050793696116740),(926,11400650838089163833364),(927,14942159955973048942596),(928,123615801299355078483943430),(929,959366236768223379),(930,1032479775975929095683020595220),(931,4612100396326712680473),(932,314471832406338143370275766292),(933,3547445),(934,14020097521899197530204),(935,70729281737441757120159897),(936,9445818463005751771311),(937,8301994206003069091976),(938,1139534415078260870),(941,73753219744092348088623252),(942,3514649),(943,3547417),(944,3514653),(945,3547421),(946,3547423),(948,1085486271345229960),(950,14352044320389790793794),(951,14610298719827390726178),(952,14499618272979467206722),(953,14905446625006743552034),(954,12148146312),(955,9076870067985174634661),(957,29319919505397767626555414),(958,1085498366040080493),(960,1098981675453817005),(961,3383607),(963,314473645684251975838515740710),(965,3547447),(966,140204712665261),(967,1040450274332835975),(970,160950945412874526877777371156),(972,9445881514501254799550),(973,3187015),(974,2804215883863232135172),(975,32039854985043497856811012),(976,1148557009375518910),(977,1107989974220161199),(978,3252551),(979,3318087),(980,129202415255684),(981,815235655193903188),(982,80273342496875),(983,14610298737421724516418),(984,132506252386440),(985,954843394345042004),(986,1098981675453816980),(988,15385147558010427047996),(989,8634116662475879710870),(990,1098981675453816996),(992,1053948428361834670),(994,623995531359238162279860240532),(995,8892267480221696008334),(998,864771401797632064),(1001,103366241001605),(1002,3514721),(1003,1134987379439861884),(1006,1148524020133838998),(1008,3006791),(1009,1143994578694602878),(1010,129204898652212),(1011,3481969),(1012,9408830389920510238877),(1013,124826092412252981700476978),(1014,1080944183911415920),(1015,14093884498192089227295),(1016,80273342496854),(1017,12581242475301330190396),(1018,819735405523927094),(1019,1035908187637710950),(1021,990910679572783237),(1022,684627416702812184),(1023,1053969318881362087),(1026,3137877),(1027,1153054011731583152),(1035,9408924968811891458255),(1039,96768768409735),(1040,657604719426961424),(1049,123709823819986),(1053,1153060609002537147),(1054,1008886589873487968),(1065,1148557009375109277),(1069,123705796796566),(1070,67),(1080,12617998517),(1084,124825059254940277282226198),(1085,711649014467035166),(1095,14093884489946423025695),(1096,93694961046367352297766943),(1097,12617964804669589348377),(1098,810728206269186100),(1099,14020097521897922011165),(1100,77078356106882334745559205),(1101,1148550411634450625),(1102,8634035592734449189021),(1103,3468402264857574031380),(1104,1153027619224322208),(1105,9445881510650816422063),(1106,35061985017088740197318676),(1109,981901280825409620),(1110,7084373967159050666048),(1121,64878971199513),(1122,118761551691912),(1133,35062427820024499074736153),(1143,77078245219249011094184093),(1144,77380661348778229930279084),(1146,887309742174822532),(1147,12282405012),(1148,115465033918161135642271766),(1149,631425893670531660574887518398),(1150,1040455772025577638),(1151,1144046262788145329),(1152,127008761233591),(1153,103669742742809814099181590),(1154,75564874335441879278280851),(1155,115759000938956105846243350),(1156,945889557857517472536567668758),(1157,4686035992508094652447),(1158,139101174423733),(1159,633901773564526875851772821660),(1187,1711506404651393084),(1194,96716463916146683877253149),(1195,131956831862838),(1196,7919542328),(1197,14093884498194169839678),(1198,14093884498192558907423),(1199,12618104422856248696854),(1200,1720444882952806462),(1201,11363577188362450542617),(1202,139104396001476),(1203,3383639),(1204,38386530966984125631946777),(1205,14093884498192760234015),(1206,3416445),(1207,309520072655047512638869700640),(1208,309521886338974382107604516944),(1209,309521886338974382107604516896),(1210,130857387319462),(1211,140204713058524),(1212,118761216049305),(1213,2393557092255555536847344857432084),(1214,103670074928321627548999702),(1215,1540282755446104086),(1216,93696104730989123407880214),(1217,9298244486225074552980),(1218,9445881522748330311893),(1219,3383679),(1220,314474553190408551085539557407),(1221,7822108621017824526366),(1222,14093884498193632993367),(1223,9002984002601855688837),(1224,9408979022453853921468),(1225,1067452076055724084),(1226,8302007698110253547656),(1227,7969862721992052097160),(1228,106115154436246),(1229,1107989974488637606),(1230,8389574712),(1231,977380085454241844),(1232,9408979022452780179644),(1233,118761551200403),(1234,77380144839928223479627935),(1235,314474553264218049226603929629),(1236,2535603292888877994092713793224736),(1237,2271904730338006202848682145497134),(1238,869283249036984350),(1239,65287639638491247896166430),(1240,9408979022453115945148),(1241,1148557007965921461),(1242,292183169190877664491052728342),(1243,314473646569911886701293961248),(1244,1139516820879220909),(1245,3468379745758919294996),(1246,119307280056404),(1247,11400650854583918886972),(1248,119307280056406),(1249,7919304757),(1250,1148518522240098454),(1251,3416405),(1252,2892117),(1253,1085491219751534745),(1254,977386682524008512),(1255,53802807458658622940364824),(1256,1387138925356941332),(1257,292183169190877664491053039648),(1258,2629941),(1259,689132662241525788),(1260,58035006949893827085934615),(1261,14093884498194169970782),(1262,37782326446705681365180436),(1263,9408979023553500029150),(1264,12655038458795557503070),(1265,29319661241973535297241117),(1266,2854839792710568112406269437613257473673953300),(1267,977386682524106816),(1268,1144033612632408160),(1269,977367990826434590),(1270,9445881522748867313852),(1271,314465182133576495011148857366),(1272,9335065929974743187652),(1273,9445881516150522241214),(1274,3137857),(1275,1085491219751551112),(1276,57429843203460139597349006),(1277,1112523260997050516),(1278,128655813984433),(1279,7822288786995836600404),(1280,64878971117621),(1281,972894631258988692),(1282,1153054008711544992),(1283,67101249760377172994998414),(1284,9445818456959310102681),(1285,139104663273524),(1286,9371635122109512581172),(1287,1855536379099480096),(1288,9408924976509412130988),(1289,1148550412171165868),(1290,1098981675319402643),(1291,1153054008711561404),(1292,103366241132692),(1293,9445881522748665495727),(1294,96718751334932021089067056),(1295,9445872513898734166197),(1296,117112082473108),(1297,9445881516148374364313),(1298,1148522370866495638),(1299,109412413931655),(1300,104465886789767),(1301,106115154305159),(1302,1148557009039925461),(1303,5903665252851260743816),(1304,9445881522747390484639),(1305,7305734894393693896839),(1306,9445872513898734067869),(1307,633901773675270397285614624942),(1308,450613),(1309,9335025395928627650708),(1310,118761014739080),(1311,1053947328648847525),(1312,3416373),(1313,9445872508949925167261),(1314,10330568524683177787400),(1315,134155922342069),(1316,1040440927611699332),(1317,64878971199541),(1318,7919378485),(1319,9335065929974743187604),(1320,104465886994582),(1321,1148546560659218604),(1322,3514709),(1323,9297843613625530097688),(1324,6641553030194527731764),(1325,7822144650911939199040),(1326,1013398437112758336),(1327,725163659089330240),(1328,725165861937872960),(1329,720660063086346385),(1330,9408979015306088816830),(1331,5839167544),(1332,1153060609002946736),(1333,1148518522240155798),(1334,15503589511),(1335,9445872513899069612189),(1336,1144045712428294318),(1337,633896030576569881606447734944),(1338,132502762324104),(1339,106115020202120),(1340,9445881516148374560928),(1341,1153054011597389997),(1342,1153060609002700973),(1343,945889557857612051978509598742),(1344,38386973832971928157290518),(1345,1153054011731747021),(1346,1108012514208530582),(1347,689133764974657566),(1348,1139511323186667668),(1349,9371635123209427206198),(1350,132504104517768),(1351,9445872482559699689625),(1352,309521885637763895933809172505),(1353,9445872508950931742893),(1354,105015105863844),(1355,972865490979594373),(1356,15168348324),(1357,549702807101422341259813699608),(1358,711652310518341665),(1359,3449175),(1360,3137879),(1361,9445881522749001547998),(1362,5829855722268025618455),(1363,76171329727822176865321156),(1364,15906218120),(1365,1135039063399170184),(1366,1139539361270243502),(1367,134155922342052),(1368,9002970490152766119957),(1369,132506654728328),(1370,9445818456959444811989),(1371,309521886338924840862301519904),(1372,309521886338924839761984585760),(1373,93091568025198314727579684),(1374,1148518522441425049),(1375,1148557007496159389),(1376,12618144956902162448454),(1377,96768030285957),(1378,1139544861311606980),(1379,93696104730989123407880230),(1380,93696104744503220824875046),(1381,11437553318590417379366),(1382,1139539361270186141),(1383,314473646569853338256736239648),(1384,9408893420522138075286),(1385,75566866777478066511241399),(1386,38388006895682650443800607),(1387,841872979896936159395604766802),(1388,3514711),(1389,6715317451105014849557),(1390,1053942930132549804),(1391,12544222866021097578525),(1392,14020097521899197399100),(1393,100616321048711),(1394,29319919496391666742583325),(1395,12617996332616766767159),(1396,2352920464969264934159934936055828),(1397,12544308438262644121620),(1398,1153054011731607725),(1399,38386973855493775927328800),(1400,140204578291884),(1401,103669742715787666243502102),(1402,9445786914166779666589),(1403,810733700538114069),(1404,604183049531168873905681768468),(1405,940937193163764738970586939412),(1406,309521886338902317915691253780),(1407,37783433354950489835978772),(1408,77380587633871627382128813),(1409,1053946228801650845),(1410,7084401004151520624668),(1411,14020088509750529646652),(1412,2531609),(1413,1098977826827509908),(1414,139103388934308),(1415,864776896871931929),(1416,14093884494344268267571),(1417,9445881522749001416894),(1418,9408852908469007302810),(1419,102762974748764479068282900),(1420,12986944728738130296861),(1421,215426352397754669868924583958),(1422,1540314091997552710),(1423,2352987320683521464206593913700372),(1424,2352987320683521356116354364768264),(1425,77078245480485829578571935),(1426,7121298999746992791697),(1427,9224227824150620070042),(1428,9445881522749001547966),(1429,12618144956902162473030),(1430,15200409883701556936736),(1431,124259109470341),(1432,12618104419006816870422),(1433,12618104435500632293398),(1434,129359674799147903906914324),(1435,75566940623001156706558099),(1436,63475173286816934754680979),(1437,64383048328718116948459667),(1438,1040437078246555702),(1439,38386973832974677473402909),(1440,720660062952030231),(1441,12654610563498200170504),(1442,1153061706366836926),(1443,93696104744499372399837215),(1444,37783433305411991298629661),(1445,954862087519248519),(1446,12544348966810663755796),(1447,9408915966561176993964),(1448,292188911588520833979833827348),(1449,7822131103828367581207),(1450,1053948428361777309),(1451,77380661420849020926410911),(1452,314474553190377023139033096212),(1453,38388006841633956014825492),(1454,38388006850642804537008153),(1455,1107994922022486151),(1456,1144046262788087982),(1457,7969745628951496278151),(1458,73752444805181622010978437),(1459,96768634192005),(1460,824246703007891591),(1461,77379886400858108460269725),(1462,77380144839928223144083613),(1463,9445872500154570481824),(1464,103065538357668497993728060),(1465,9408708777335394304030),(1466,9076838540034976899143),(1467,972865490711134341),(1468,117110136275077),(1469,9297978721614351212598),(1470,959366236432547868),(1471,9445872510601273245907),(1472,9335137997463043367072),(1473,1108012517093335079),(1474,7919280153),(1475,77379886400860857709101201),(1476,75564874335441879278280861),(1477,4686035992510107934751),(1478,1148524020133937318),(1479,103366240837765),(1480,66497856896837421320347796),(1481,8523251546600475107475),(1482,16913170549),(1483,1013397887357468820),(1484,134156258009284),(1485,138554573111420),(1486,126458065109075),(1487,103366241058837),(1488,1108012517093875847),(1489,7969952822025031950489),(1490,117110136316037),(1491,309521886338974379358221385796),(1492,124807187701924),(1493,767561212105432901075004178454),(1494,124806717800596),(1495,1468229559052197894),(1496,1098986073365971092),(1497,1153054011731746992),(1498,1067447680156934276),(1499,1040432131183132807),(1500,9445818439364506919072),(1501,8855256897381701705751),(1502,6752260518987288477847),(1503,114852565098911130903347229),(1504,1098977826827305093),(1505,99517748904069),(1506,1108016912255041711),(1507,9445881522744773197999),(1508,1107986125795221654),(1509,1040435979809603759),(1510,1040435979809628310),(1511,9445602261084432236694),(1512,1148524020133961878),(1513,14130737436900431904790),(1514,38388006850641155605127190),(1515,77078097884015242771964081),(1516,959366238378950809),(1517,12544348967910376710164),(1519,134156593676493),(1520,1139539361538744494),(1521,12544348966810663952413),(1522,9445881518900173586611),(1523,73752444949314401467441285),(1524,9297978754048064987190),(1525,77380661402831873436532908),(1526,9297978755151536250903),(1527,633902378211967181993612247199),(1528,1720444884831944766),(1529,8523776056),(1530,9408893420521936748694),(1531,100067638255673),(1532,9445881516151260635312),(1533,1144014365272825887),(1534,7969817682697109176452),(1535,1540282755446382614),(1538,2576158201926000370838845119717398),(1539,6752319063033396625460),(1540,9445881516150924755120),(1541,1108016365720846519),(1542,140203907670199),(1543,9445881489758954578080),(1544,9445602261084499468448),(1545,1098981675319574661),(1547,1040435979809603750),(1548,869299739899117598),(1549,2576153251072795879983591515750420),(1550,9445872510600199241915),(1552,1076486769275961540),(1553,7969930302377627287687),(1554,981897982156210240),(1555,62870636594536924620849285),(1556,9408979023552426025150),(1557,716156463458975889),(1558,12987070831176964505632),(1560,1139542110049312935),(1561,9408663734191356371094),(1562,1139516820879220900),(1563,9445881489759759950000),(1564,9482446177196128600118),(1565,849265253923603832262216835094),(1566,76473450475217251598590097),(1567,1720444884563615838),(1568,1157494381789184064),(1569,134702322122836),(1570,1085476375001964680),(1571,108312969494662),(1572,76170185763930494244798588),(1573,767558489734897463723427094553),(1574,5111771402567281864138860839272596),(1575,631423777865780788653567762589),(1576,9408947495606859612326),(1577,9076883578784056795311),(1578,119860593524822),(1579,9408947493957323702462),(1580,118761551470739),(1581,77078097884013042943402156),(1582,15237582629114894598206),(1584,1153027620096835647),(1586,2393485284176568275008928950255638),(1587,314474553190431072933779046432),(1588,314474553190431071832119705631),(1590,1080983771162443888),(1591,1153061708514320560),(1592,9445818463005886242992),(1593,73752444949314404689027219),(1594,13023923784178958221332),(1595,287231409033736142291944603668),(1596,9445881522748665798861),(1598,711616023815725079),(1599,1144046262788169902),(1600,633902378470266619079974944941),(1601,1153054011597381808),(1602,103915460001928),(1604,114852565098911132446892085),(1605,9445746397715736682656),(1606,9445746394416597434527),(1607,126458804101254),(1608,524941589423333223233282547858),(1609,972877036053012613),(1610,77380661434355422365933740),(1611,1085491219751534728),(1612,76473782561672966145056988),(1613,1148548762367180998),(1614,134156258173124),(1615,9408924973760431792305),(1616,1153054009718317232),(1617,100617461989524),(1618,130870499888153826834022420),(1619,972865490711134343),(1621,4686035998005518393373),(1622,37782510954692559136620573),(1623,9408979023553499766974),(1625,2576153251072795848445747727147028),(1626,950343643813716100),(1627,7969714103204348756103),(1628,14093884491596093440062),(1629,120960574963860),(1630,12617996332616766644255),(1631,135255433486471),(1632,972865490711117959),(1633,9335178535360133562461),(1634,16577495204),(1635,15237582618667923333182),(1636,139104395894965),(1638,1099010815397634221),(1639,12986944727638752886815),(1640,12986944724889504325663),(1641,134156258173092),(1642,14093884498192559169598),(1643,12618036868861838139414),(1644,120960776315028),(1646,9334917296341484306460),(1648,314471832295657678928018063380),(1651,123709823819924),(1652,1085498367919530160),(1653,9445872506202488479932),(1654,1153054011597529264),(1655,8523849784),(1656,9445818456959444779168),(1658,64878971117593),(1659,99517614891174),(1660,64878971101209),(1662,15503769783),(1663,314474553264276597673174933536),(1664,9224480056519031406770),(1665,9003002018649834406021),(1666,711647912471830561),(1667,11437508280944943357974),(1668,1108012517094113415),(1669,84626873647068122326442006),(1670,84628386334138555909193748),(1671,126035128903314407644758076),(1672,981897982155882520),(1673,9408979012006815711391),(1674,1053966022494265479),(1675,106390158035979087915786269),(1676,5704704025),(1677,9445881516150320775343),(1678,124825059254943575884357657),(1679,1053947328850149548),(1680,7919296565),(1681,8302007727800557535380),(1682,633901773896676369865131942062),(1683,1153060609606779068),(1684,117108727029908),(1686,8389058613),(1687,63777513414681),(1688,96717644530285399425548319),(1689,292183169117068167445876023318),(1690,292183169117068167447486652445),(1691,95118897062021),(1692,132504104517796),(1693,3691421721),(1695,12986944727638752878617),(1696,8389066807),(1697,8389058585),(1698,7919525944),(1699,7785160759),(1701,12618104422856248459286),(1702,547214534204872797077285543958),(1703,309521886338924840860489351197),(1704,8389140535),(1705,99517748945029),(1706,851275448470241416),(1707,1107991623487602863),(1708,1139544862318411940),(1709,134156258132181),(1710,1108016365720846543),(1711,140203236540623),(1712,17114652879),(1713,15839436964),(1714,117110136520837),(1715,12617949332),(1716,1153054011731607697),(1717,1107986125593714823),(1718,93091900089111838659616788),(1721,117110136373401),(1722,762606126184779812882075762717),(1723,12147916947),(1724,64876890742837),(1725,9445881516149314142367),(1726,72846082459332233862955144),(1727,9445872506202152771741),(1729,118757524684948),(1730,102763306875732796166021140),(1731,1139544862318452917),(1732,77380587633871626241056925),(1733,1098994319703179412),(1734,87971199107220),(1735,869282149525799060),(1738,139103388999853),(1739,9445602264933595340953),(1740,14295916708),(1743,1013427027100213401),(1744,15503892644),(1745,15503892661),(1746,1135039063399112840),(1747,12953542837)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2601230,get4 s2601230 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2601230 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x115c1fb855b09e1 0x15ac4954bdd8896 0x15a44464c018ade 0x235a600cc0110fe) (w 0x2322601c6a50d56 0x1c6260ac6a90d56 0x40c4da4c1f8c3a 0x15dc1cd8a7e985f)) (q (w 0x89411f4c5f8206 0x31ae11e814698c7 0x96a63dc069048d 0x116402989fd18c6) (w 0x1a141688c4d17ba 0xdac1b7835f06da 0x39435082f305f2 0x2e9610a8505174a))) (q (q (w 0x2f7640a81cb10a1 0x2f740da81bf1025 0x2d3e2f28b4e97bb 0xc62125c24b0b51) (w 0x19743024c4d874e 0xebc5ab46058cc2 0x2e361158b8c98c7 0x61414982731a3d)) (q (w 0x281e0d28a070306 0x15c636685710e05 0x23e2366c1e70345 0x1c12643c0fd0aee) (w 0xcb44be4ca98c0e 0x1c745184bfb97f6 0x332e2fe86f49963 0x336e336868109e1)))) (q (q (q (w 0x11762ca845d0b25 0x182a0a5c0010295 0x4002460b8002 0x1cee000873a800b) (w 0x1dca39fc0010e7d 0x43b747738002 0x1ce600087388edf 0x1d02127c001049d)) (q (w 0xe5c05a40018002 0x1d0632f8b10816b 0x2c460298229048d 0x1dca66fcda11241) (w 0x38c1fc473f8e7e 0x338e2d88c0a8ee7 0x19cc33f8223063d 0x96a385c6fd0e16))) (q (q (w 0x19fc36a831f0446 0x15a460d4ce58ce6 0x158c2908c769837 0x1adc07f897a8a43) (w 0x2c007883c99e7 0x191a67dc9310022 0x1ff268fc5f5096a 0x34ae17a8b8f05a2)) (q (w 0x2c4c30d850f1a21 0x11cc38f86b9195e 0xdbc34d89911366 0x1b4438f85b29a7b) (w 0x175c4224d4986de 0x34f66a4884b1a7a 0x212469e878d0745 0x35be0da88309a7b))))) (q (q (q (q (w 0x35c625e85ef0ca1 0x1bdc37d86d30aad 0x8161028cae9b03 0x29b412380610ff9) (w 0x91c00f82409b23 0x1a9435389409b27 0x9dc13a81889b37 0x36a63ff85ce9b3b)) (q (w 0x14ce3b687cb0a65 0xdfa002c005020d 0x332083c25104aa 0x88c56e40a5814a) (w 0x1c62066c31917ea 0xd446ba476d94a6 0x1af454247cb8d2a 0x38c28284ea950b))) (q (q (w 0x7421c4add8812 0xd2221cc40909d6 0xc226bac67b0d06 0xb2435b832701fe) (w 0x36b615f89449b57 0x23446d7c6bd19c5 0x249435486c30652 0x356a6d8c68f0bca)) (q (w 0x356e2f385e30d3a 0x178c2f486990ded 0x36d66ad89169b67 0x172c11b84270b79) (w 0x179c2f185e50b9a 0x8dc21385ce9b6f 0x36dc33485bb0b72 0x109e2f385e30bca)))) (q (q (q (w 0xbca605c6bd1815 0xcbc42480e518d6 0x179c2f2877698d7 0x173402385ca8eef) (w 0xb442778c471b6f 0xbcc17b86790d0a 0x36e635085e70bca 0x36de2f385e51b6d)) (q (w 0x31ac3614dbb8cf2 0x36cc4a4868b0d56 0xf5421383d907b6 0x1752635cdb11172) (w 0xb3435e823316be 0x3643d48c6b11a2 0x17942138db901da 0x36c445c83d50bce))) (q (q (w 0x1a1c05687a896bf 0x179c2f48c1305ee 0x22e41ea8db70d3e 0x33d46884c6b9b62) (w 0x116422a844f01a2 0x1e9420d4db38d1a 0x1a3467a47a58f5e 0x43421384e08f5f)) (q (w 0x36cc3d487af1092 0x304c17b88d10782 0x19a435186bd0d72 0xf5412c825718d6) (w 0x2d7c48b8db11172 0xbca1e0cdbb04b3 0x346442480e10eee 0xb3446883c10f52)))))) (q (q (q (q (q (w 0x245c12c867905a2 0xf546d888b916be 0x514053814684b3 0x42c08887a88783) (w 0x109e2eb8dac87ab 0x245a12cc2591276 0x38c3a944e194ce 0x367c5d2475380be)) (q (w 0x1f963f28c168f5f 0x2d7e19184131639 0x234411583350fc9 0x356c27047e5865e) (w 0x96449287e509c3 0x116468884271276 0x234212cc44f08aa 0x85435e88b90652))) (q (q (w 0xca445c47778eee 0x4b42dd88d10d3e 0x179c2f180690eee 0x356c48b868d0d86) (w 0x1aa412c84271276 0x115422c8c5484b3 0x4f212cc259089e 0x40427c442781b6)) (q (w 0x115635c8cae8203 0x221a3bbc04316c5 0x15842b587190776 0x27ba3f2c5e50bd2) (w 0x245e2b481d301fe 0x27be2b48c3b09ed 0x4fc06d80cf07f1 0x15a44a64b6383d6)))) (q (q (q (w 0x31ae6a388d09827 0x179c2f182150b75 0x179c2f28c0a995f 0x22e43448cae9817) (w 0xcb43558a4d0d86 0x23426adc25911ce 0x26526adcd5b1816 0x1a42838d9f821e)) (q (w 0x36c608783189b5b 0x1a9c12c8a4d11cd 0x287212ccd5b1276 0xb3418d4a1d865a) (w 0x32be34f8cae9ab7 0x22e26d9c5290b25 0x96612c8db7995e 0x8e0c380230309))) (q (q (w 0xc6a4eac9d50795 0x1a346da4db98ce2 0x1ea606787a89b77 0x30ae06781091855) (w 0x149636485250dc1 0x1b26334867905e9 0x36de36183331b6d 0x1b8a3a3c5290e8d)) (q (w 0x241c3844dbd8d8e 0x3fc1c98c3b12fe 0x82c1204dbf8ad2 0x25fc2e487869b83) (w 0x36fc2b48c3b13de 0x1e1e07f83930656 0x1642305c5230c15 0x37c0a049ef8ad2))))) (q (q (q (q (w 0x241e4bf89069b87 0x178c2f287230c91 0x17943244dc584b2 0x371e12c85e3128a) (w 0x22e26e4c6a519e9 0x1a2c3528caf19f2 0x1ca44a48dc5129a 0x1c0a6e2c94511ce)) (q (w 0x371a2b6c56d0c12 0x2492304c8491b8a 0x371634583370112 0x134416a81131675) (w 0x18246e288489677 0xcdc6dd86c29b8b 0x182438d894d0d4a 0x21244a28dc51292))) (q (q (w 0x9642f185e50c92 0x1e7c26e4609928a 0x181427a40018002 0x12fc2d3460588fa) (w 0x36ee34b86fc9093 0x1b2e365834d0dc5 0x18242eb8c0b1275 0x371615083ca8c13)) (q (w 0x23446578a391171 0x1aec3f246098c12 0x16aa3f2c569129a 0x1ce43b3494d897e) (w 0xe9c1f447678442 0x372e338831c9b8f 0x25126e6c4290b79 0x178c2f285d719d2)))) (q (q (q (w 0x1382498c93104b2 0x234465788b90652 0x2494498893b1816 0x24c606e8d8c89c3) (w 0x2242213c05d084d 0x22462b5810312fe 0x2c62674c0e30285 0x2c644344dcf8396)) (q (w 0x138430481ad03da 0xd6c6dd89489ba3 0x113c2f488690aae 0x13842c785e308b2) (w 0x7b46e1444f8696 0x182406d87a888b3 0x17a616a8b388bc7 0x36da3d4c0410345))) (q (q (w 0x1a34605893b0d4e 0x182259cc68d18d6 0x28e446849319262 0x182412c85e31622) (w 0x7b449888b91b1a 0x178e59c88e70c12 0x371c4a487291289 0x37444ee85d7110e)) (q (w 0x1f94174893b15ca 0x2744468844f1816 0x1a3426b82590416 0x1efc3a580c90a56) (w 0x22e456f89c70fa2 0x113e27084c910d2 0x96422780690491 0x24942f18caf0c12))))))) (q (q (q (q (q (q (w 0xf52227cb3911ce 0x13e21eac609042e 0x104c56c8c9b1826 0xb241858b1b0f12) (w 0xf5446882350652 0x87c0218caf1172 0x95c2f282470492 0x3d427082590bce)) (q (w 0x1a426486a9089e 0x95e6da89250c12 0x276a12cc5831961 0xf562ba84f5090a) (w 0x28424a80810845 0x2ebc27a444f8876 0x15d61b78cdc89c3 0x1c0a2f1c3af14c9))) (q (q (w 0x5c3cf45e58d8a 0x143427d812b0906 0x136c26e846112be 0x271445f40178992) (w 0xdc45f5412b90e6 0x12f421b4461989e 0x143602a87d68907 0xfaa2f3c6d10a2d)) (q (w 0x213a304c36f0e56 0x1f9641a884d1a7a 0x1742434c3a90639 0xe9412d42338466) (w 0x221e12b831d073e 0x1faa45cc2cd14d5 0x1822468c5e10bbe 0x141c24148e783f6)))) (q (q (q (w 0x183c2d88c9a924b 0x21a635d88689263 0x16f249dc2571929 0xe543b749458bde) (w 0x1a5c4d0438d871a 0xe5612b884d17c2 0x179e47585e711d1 0x22fc45e89771175)) (q (w 0x2a8c19d8a108edf 0x16e4136867517d6 0x16cc2f78697128a 0x33c24a4c2570da2) (w 0x1ca447049d18a0e 0xea46144a118e4e 0x28c443b4a658d76 0xb2c3f54b399182))) (q (q (w 0x1ae42d88c508597 0x1aec1d487128fd7 0x304e08887d69817 0x2f0c5858ad10216) (w 0x23544a9869f059a 0x30a612b88bd109a 0x277a627c67b0b71 0x3272628c6b90c3a)) (q (w 0x31ae45a89930d2e 0x96a1d1c2570745 0x95c539425b84ae 0xe8612b83a094e7) (w 0x1eea44cc2571131 0x95c57a47bb84ae 0x2b3612b8acc95eb 0x2a9a581c2571605))))) (q (q (q (q (w 0x95c3e04aa784ae 0x2d5612b8b548f83 0x26925b5c25716d5 0x95c0b949a584ae) (w 0x28fe12b8a3e82e7 0x46a529c25714a5 0x95c5f0411b84ae 0x2ab612b8aac97c3)) (q (w 0xefa5f7c25717dd 0x95c56843bf84ae 0x2fd612b8bf495a3 0x2e1a005c2570015) (w 0x95c51b4b8784ae 0xab612b82ac946f 0x42007c257001d 0x95c61e401184ae))) (q (q (w 0x2f5e12b8bd6987b 0x227262dc25718b5 0x95c47d489d84ae 0xaee12b82ba91f7) (w 0x327a374c2570dd1 0x95c5c04c9584ae 0x2db612b8b6c9703 0x3492478c25711e1)) (q (w 0x95c4fe4c9f84ae 0x32be12b8d1493fb 0x1d3a503c257140d 0x95c293474f84ae) (w 0x1c2e12b870a8a4f 0x36a23b6c2570ed9 0x95c3ff4cb184ae 0x81612b82048fff)))) (q (q (q (w 0x3392066c2570199 0x178c45a425784ae 0x178e43988a9117e 0x1f5a66ec1cb0b2d) (w 0x7a44184ce58212 0x5ca4d6c9ad1086 0x2c44a41738e5a 0x345608a831899e3)) (q (w 0x215c4288abd10dd 0x326e3078c9a9a4b 0x1fd26d4c1ed10dd 0x1f5a6dac00b0022) (w 0xb345c64db78022 0x370e30b87c09b77 0x27f26e8c2bf1b8d 0x1c941f483e506be))) (q (q (w 0x20c442189ad075e 0x24ca6e9c839109e 0x22ea6eac7250e46 0xf8a511c8731446) (w 0xdac1d14dc39b86 0xf926ebc3e907d6 0xa9c15987c10746 0x17ac5fc4dd79bae)) (q (w 0x85434f8bb09bb3 0x376e11187c09763 0x33c6008800f19e1 0xf941f582b30745) (w 0x8442f985ba9bbb 0x8442f985bc9bbf 0xe844fe83e09bc3 0x226416789fc9bc7)))))) (q (q (q (q (q (w 0x1a6c1b782f305ee 0x37961b189fc9133 0xe8c6f3c9fd07d1 0x37741b983631bd3) (w 0x37b60fd8deb8e3e 0x1d3c6f7c2110491 0x37ce6d389fc9be3 0xe7c4fe46098c12)) (q (w 0x30426fac3eb07ca 0x37d41b18be113fa 0x37de1de8d1a9823 0x96a6fcc2170489) (w 0x19a44fd4dfb877a 0xb3c509871893f7 0x31441b47198cfe 0x6645de4dfd914e))) (q (q (w 0x96c16983490636 0x28a5dec6bb019a 0x3c6db4dff8982 0x7bc23f4db78016) (w 0x141c03489f69c03 0x38160e788129c07 0x272a703c5fb1a21 0x1c6c4a449cb8a0e)) (q (w 0x212c06288ba9293 0x20bc06488349c13 0xef460f4e0b95ee 0xcb441b4c1f8d72) (w 0x7d46eb4e0d866e 0xb041234e0f8e4a 0x291e34f8a469c23 0x299a6ebc7251bad)))) (q (q (q (w 0x2c0c50c4e13866e 0x29aa1dcc3b914a6 0x141c0a14a6b8452 0xdc46f44e1580d2) (w 0xdc63928ddd06c2 0x20f2514c1111451 0x96a6f4c0cf01b6 0x90c70bc2ab056e)) (q (w 0x1a3407f80169c33 0x3f46854e1b8d52 0x1cc0a8825a9a17 0x38765668189030a) (w 0x387e34f82150f79 0x38861db83b104b5 0x388e0fa83751be9 0x20e26f2cde51b8d))) (q (q (w 0x2f444ec4e258fca 0xa9c1598bbc93b3 0x2e225dec3a907c6 0x124c3874e278ce2) (w 0x162a714c4230922 0x38ae5898b29092e 0x3092066ca530199 0xa2c5564e2d8a7e)) (q (w 0x12d468f86f70ca2 0x309268fc69b0bea 0x122717c5850b0e 0x4a043c225010e) (w 0x38c60058011001e 0x276256dcadb106d 0x2f4441c80f5059a 0x53c50349d981ea))))) (q (q (q (q (w 0x1a6c55686f8940f 0x35407387fc9c67 0xb345354e35905e 0x38de16a889494d7) (w 0x235271cc5071329 0xb545424c139826 0x183c15b86489c77 0x36d60078db49c7b)) (q (w 0x2f6a71fc39f04b5 0x20c04d4e418186 0x39161668a849c87 0x2e465668b9104b5) (w 0x2a14723c6831201 0x392e48087f69c93 0x692726c22b182d 0x378a727c1a7007a))) (q (q (w 0xcbc70d415182a2 0x5441d08e4e9bc7 0x393e0a881849c37 0xf8423a82bd00f1) (w 0x5441d08e4f0302 0xd24111825a88eb 0x2eca626c3a1189a 0x3452727c2bf1842)) (q (w 0x2a40d24d158452 0x37966f28df4834b 0x388a728c34904b5 0x7a46f24e238e56) (w 0x27f41244de58e56 0x395610a8da71ca7 0x395e029810d0279 0x4f2503c109140d)))) (q (q (q (w 0x43c6d883e10476 0xacc1d0423b874e 0x365e6cb83eb1cb3 0xdcc1b189fd0235) (w 0x39763958d971cb7 0x38fa72fc2291519 0x141c1524e3f874a 0x44c08a883c9cc3)) (q (w 0x392e1fe8e4a9cc7 0x36c2732c47f1195 0xedc5284e679c42 0x38e60348e389cd3) (w 0x1af467e8b6119c5 0x39ae72e88c099c7 0x16aa72ec1e31cb9 0x2db2736c727095e))) (q (q (w 0x78c7354b6d8e5a 0x39be70188e89cd7 0x145c2f78697189d 0x39c64e588e8989f) (w 0x39ce4268c4f1095 0x364c73aca491c91 0x39e624f85949cef 0xf9a73dce4911c5)) (q (w 0x3747004e7d8576 0x39fe1538b549c03 0x7b45b5cdf516d6 0x14c41ad8b709d03) (w 0x78c0a04b7197c6 0x2d842e64e83821e 0x16f423b802c9d0b 0x8fc1338a529d0f)))))))) (q (q (q (q (q (q (q (w 0x2d82744c6bb0636 0x2a144ba8319052a 0x1f02724c22b1c92 0x14ac63a4e8b9aae) (w 0x1b2263ac4c91a2e 0x3c26aac20d1aaa 0x3a3605380070222 0x2c32745c2cd1d15)) (q (w 0x19c7084e8f8422 0x1f4c50c84749c23 0x184c2e6447586da 0x96c57888ee9433) (w 0x15ac0e089b491df 0x3a4e155881e9d23 0x1c8c15f8dc30e29 0x39b62c08e6c9b87))) (q (q (w 0x96a74ac7270a2d 0x2c3412d4e978bfa 0x1a45138e02961b 0x21c45d48b0c944f) (w 0x9141248287155a 0x2c3610a806910e3 0x1fd20f8c1f107c1 0x14c3f14e998212)) (q (w 0x143602e850c9d37 0x3a7606e8b0305e5 0x34d274fc3ff0881 0x8544384d358d6e) (w 0x3a8602b82c690e3 0xbcc167820d04b5 0x6ec4da4ea385ee 0x3a9e08488949d4b)))) (q (q (q (w 0x3aa629c85490021 0x1ea2752c56b1d49 0x7d45b547a9808a 0x17402983fc9d57) (w 0x8542e988711ab2 0x186c35c89de9d5b 0x185c1558bb293bf 0x17c420285bc9d5f)) (q (w 0x96c3ff8a189d63 0x14dc2a38cf09d67 0x33960868ce49d6b 0x10f422084890845) (w 0x91c20e88fe9d6f 0x85c20585bc9d73 0x85c2058e869d77 0x1d7452a80169d0f))) (q (q (w 0x5e3bc877f12ce 0x3af610b840b1989 0x8d274cc10d1d31 0x4543eb4ebf850e) (w 0x25d460b4ec18226 0x2162762c22b1d87 0xf7c70d4ec7819e 0x5440c34e1b8566)) (q (w 0x93a0c3c2b307be 0x2ec6c6424f8502 0x26343168afe8503 0x164429484c90d8e) (w 0x1edc4e389870fa2 0x15a429484c909b6 0x27f41ed899a8c5b 0x380c53989ca95ff))))) (q (q (q (q (w 0x1cec1c649cb897a 0x13862708590871b 0x338c39dc3b70645 0x7846e34ec98456) (w 0x136c4e485909b8f 0x3b2e1a589629393 0xdc2766c1b90251 0x2d546ee437183ea)) (q (w 0x7b45aa83ea9bbb 0x37760f68ddc9d9f 0x37741d682a707d1 0x19ec7474ddd83da) (w 0x1c2e34b86fd0e16 0x3b4651483db1621 0x113429f8079030d 0x5444fc84990b12))) (q (q (w 0xacc15e83db1c36 0x7b421383751be2 0xb4c5a78974830f 0x240c4af43db982e) (w 0x240e35e8ec88b13 0x27e616483251755 0xdcc1b183a11bcd 0x35625a7c1e11b2e)) (q (w 0x2eae34b8e950cf6 0xdd46f3c2a7146d 0x5bc0b64e1b951e 0x5be2fe89ec82db) (w 0x1d42764ca531c55 0x3b4e1b48acd1c2e 0x1a0c1698a1904b5 0x3b5635e8e210646)))) (q (q (q (w 0x1b4c25784b90a4d 0x3a545d5890f189e 0x17dc71f83e29757 0x1b445de4ed7857e) (w 0x71c58f4ed99822 0x4343f14edb8a56 0x3b7e033844e9dbb 0x36d2766c0fd1d99)) (q (w 0x1be2770c5850b0e 0x3244374ee3959a 0x38b62a98e2c9dcb 0x1adc0818bd3111d) (w 0x39641f2488f8ad2 0x39660ed8af517a7 0x1f2437c874b1d95 0x13245a884f90a3e))) (q (q (w 0x3b2e35b80c50d2a 0x396c5e9cbd307d5 0x7a45e94ee783d2 0x2bce57984f897a7) (w 0x2b7a774c289146d 0x104c58d4eeb94aa 0x2c6e2e685cb043e 0x2c4a776c78d0745)) (q (w 0x3bbe3688711092e 0x147c40685e50df1 0x1abc4af8ce115b2 0xfa41b182ac8bcb) (w 0x7961d381e5170e 0x3f42bb81af12f5 0xe6c2c442ad8d5e 0x143c6da4ce18aee)))))) (q (q (q (q (q (w 0x2ab40b78bee9de3 0xe8a0b7cb13077a 0x9bc04f4bef8bee 0x201640287089de7) (w 0xe82104c0670411 0x1bde37b83e30bee 0x3bd63d08bef13d9 0x338277bc6110c9d)) (q (w 0x1e92670c2c90206 0x128c302862f0ae2 0x259c4c387d10b22 0x2d443db89c70066) (w 0x13240648adf167e 0x14ac2b486af0d2a 0x1e845f786488ae3 0x386a302cc950c1e))) (q (q (w 0x8742df4c958a96 0x18bc3814e1b8816 0x2b643e7880d0b22 0x33844184ef992ce) (w 0xdcc41b83a10652 0x1aa41f58b8107d2 0x3bf61948a669df7 0x38fc540849f14f9)) (q (w 0x2a1418d80f50716 0x1af41158d9105aa 0x3bec0d68efd106e 0xca46704eff857e) (w 0x2f8476b883719c3 0x26b46768bb30c26 0xafc77d8eff1086 0x1aa46704eff8d52)))) (q (q (q (w 0x3c0615383e299c3 0x338441b8ce31c7e 0xdd472c8f039062 0x2f4c7814f058e02) (w 0xb5460b4f038e02 0x364467088371c7e 0x396c4fe87ff1062 0x15c44218f0306c6)) (q (w 0x16c47478f05105e 0x211400d8eff1096 0x143c70389ec9cb7 0x3bbc30e839517c2) (w 0x1e341d18b1308aa 0x396c42786b90d2e 0x149a1cac6df108a 0x1b4c15d84051906))) (q (q (w 0x3562293c5bb0b72 0x33844654c838d2e 0x2b9443a4d59935a 0x8ac63d4e0790ae) (w 0x299c1948e069cb7 0x396c6ac84c90ad2 0x2d3c54783eb03f6 0x184c5344d59857e)) (q (w 0x29a615f8d5917c2 0x306c140c0f50501 0x12940df851f1502 0xa9c34b881b146e) (w 0x234c43a838b057a 0x1a346fa83e507d6 0xb4c60b4a81969e 0x91c4fe83d91837))))) (q (q (q (q (w 0x2a040f68e070456 0x2a062b484c9169e 0x3566533832900d2 0x2407986971929) (w 0x26bc23f80098782 0x1a45a7888113d6 0x141c004885a9c0f 0x381c67088cb1cca)) (q (w 0x2d3c16d84d71bea 0x85c5fe400980d2 0x392409681391c0f 0x7ec4d68ce11196) (w 0x2638080690012 0x26b61ca8a691ab2 0x1a4534c9fd048d 0xd8c732c7ff1ab3))) (q (q (w 0xe544d68eff86e6 0x20ec33d8526935b 0x149e2f786970b66 0x7ec4328ae51259) (w 0x33844668c111d02 0x26b45a788830aee 0x11524d6c3950992 0x11567768be10c3a)) (q (w 0x1622781c56b15c9 0xe2c19482c90206 0x7b474083e511ae 0x22346008ae510de) (w 0x38aa782c6a90992 0x3bb44d08b130a1e 0x3c14715c6970d72 0x24ca782cb4f0b1e)))) (q (q (q (w 0x32426f6c9511bda 0x216c64a83c11bea 0x27a40fd8c9188fe 0x27a60348b4f126e) (w 0x2d3c6f581fb1c55 0x1a5c78289e9192b 0x17324f4c2db09ae 0x3bfc4f44f058c3a)) (q (w 0x220c781892c93d3 0x37ac5a7886503f6 0x26b44f489411bba 0x229a1cac4c9072a) (w 0x396c4d6c52b1a6a 0xfac439885514b2 0x132441a8b4f151e 0x1a7c6c349e9857e))) (q (q (w 0x27a61ca89e91b0f 0x6fc453851f185d 0xa9c40c8ce3146e 0x26b251bc697057a) (w 0x2a3c1f188551c7e 0x2d3c43984c9146e 0x29642838c90935b 0x3a3c2bb89ad1166)) (q (w 0x1a434b85b110e6 0x1aa426b8835169e 0x1ffc12049ad8e02 0x369c10a8e8f13fa) (w 0x27a44d68a378b62 0x356441a49ad872a 0xdcc1b1836f0ffe 0x22d24d6c395135a))))))) (q (q (q (q (q (q (w 0x26b442289e9961a 0x325445f49ad872a 0x38944f48eff146e 0xe5636f8395135a) (w 0x26b671f810b0f75 0x20d24f4c6a91401 0x2c46c84c2f9dfa 0x392471f831b15fe)) (q (w 0x2aba648c6bd0456 0x20da6acc40b042e 0x3a3c38f8c91185e 0x28dc1ca87290b62) (w 0x3b444d687ec985f 0x324477e8c389923 0x4340c34c919ab2 0x3d466189b4830f))) (q (q (w 0x10ec02481bf0b6e 0x189424d86731036 0xaf4153887518fe 0x29b40c385cf0ba2) (w 0x1ca41638421045a 0x16c434b871f0e56 0x271c56b42c780d2 0x6143e1851f0dda)) (q (w 0x363407a80af17fe 0x1a5c34684c9019e 0x356416387f48937 0xfe467e42c78d2e) (w 0x126c1638ed115af 0x16c435484c90ad2 0xb1e0f686971ab2 0x232c76889ad1079)))) (q (q (q (w 0x3b444d680129987 0x330c2b882c710ae 0x1a5c3958d591dfa 0x3a3c64885b11d1e) (w 0x1ca436f86970b62 0x21cc300888e935b 0x108411681870b9e 0x7b4163849b112a)) (q (w 0x16c4034871f0992 0x356439588b30ad2 0xa0463b41878d2e 0xaf440c81cb136a) (w 0x14ac26481e11be2 0x3d472442819166 0x34d469988a70937 0x2154295828110e6))) (q (q (w 0x22cc0348569030e 0x1a3435484c9135a 0x61e38f872b0e52 0xca446b8a8b1c91) (w 0x22fc34b8d590d86 0x1ca434686a9030e 0x6c6178a370e3e 0x42c6c64187872a)) (q (w 0x6fc5074281819e 0x220c4148967094a 0x3d408782bd17fe 0x1fdc10b84270492) (w 0x3bf44668ed10502 0x22d42b8886503da 0x250403485691caa 0x6c422893d125a))))) (q (q (q (q (w 0x20bc2b888349053 0x6c425884f1086 0xdbc3ff824700d2 0xdcc1ef836306ea) (w 0x1cac3948829030e 0x24ba0c3c3950e3e 0x252c0fd88cf111e 0x2a3430283eb0456)) (q (w 0x221403485dd057e 0x33845404395969e 0x28dc4a588b70012 0x2d3c4428395192a) (w 0x24e442384c900d2 0xb1c4334009830e 0x199c45b8adf0592 0x30fc4048a37138e))) (q (q (w 0x1c7c497894b0ad2 0x178426480090e56 0x1aa449c88470bbe 0x211c77f81870d1a) (w 0x212a004c1871272 0x11a432841878a4e 0x1a5c2f782eb1b02 0x21ac5728932858f)) (q (w 0x234c6088e8103f6 0x2c342bb88bb19c2 0x2d3c26485271112 0xfac0fd82c6872b) (w 0xf7e26b82bf151e 0x227c2878c0b1775 0x14ac23980c90aae 0x21ac4f689a11176)))) (q (q (q (w 0x1a5c586858f0ad6 0x22246f686d11bba 0x2d3c1ca83df12a2 0x3ca1cac4d7030e) (w 0xc740a8815b1d7a 0xacc36a82d3189a 0x43c1d38df113fa 0x2c3403481e10476)) (q (w 0x111c03e800082a3 0x164c22e818f08f6 0x1d944e387cf0aca 0x1f0c4b381bf0016) (w 0x20ac0a481590f92 0x1c44fe818517fe 0x92437685fb01ea 0x3aec21380db005a))) (q (q (w 0x1fb400a840b042e 0x2b9443581ed0502 0x30e476881511112 0x2c342b488bb1af2) (w 0x250c425893300d2 0xe54394872b1882 0x132426b868d0bae 0x24359801b0dbe)) (q (w 0x210c24f89e28003 0x3bec6768651035a 0x212c41789fd0bde 0x29a41488648802b) (w 0x2f8403ec5ef005b 0xd8c43589fd00d2 0x1a403e414986ea 0x33844ab407d8576)))))) (q (q (q (q (q (w 0x2d3c53488890446 0xd8c5f0807d00d2 0xdd41b185c3002a 0x5600485d70002) (w 0x213c5f089fd1435 0x52a0a8c3631096 0x227a037c17500de 0x14ac111856b1776)) (q (w 0x2d3c6f68a691112 0xd8c5f0807d00d2 0x5440a480c90bae 0x242eb8001002a) (w 0x2f844fe802c802b 0x20d445d899300d2 0xdbc1b186df002a 0x5600485d70002))) (q (q (w 0x29a419482231871 0x22ec0348be112b2 0x175c00a87291096 0x1b7c000836306de) (w 0x1002000c0090d66 0x3a142e840098516 0x26e471f8c16802b 0x38fa016c2cd0456)) (q (w 0x3d44bd407d9372 0x304452881ad0293 0x54629388d28297 0xb9a0acc3a11cf9) (w 0x48c45389b51dae 0x3824361832f0242 0x1aa408f84c9018a 0x1aa467c41238d1a)))) (q (q (q (w 0xb9c63b418f8d1a 0xfac45381ad1dae 0x22ec15f8a67065e 0x1a342648123031e) (w 0x21ac15688888247 0xf9a11dce231bca 0x147c1c586971bce 0x33cc44f8589035a)) (q (w 0x8ec46980ff0592 0xcd406285271266 0x149c45d423b8d52 0x3012091c1230476) (w 0x1f40a8832f01fe 0x1aa415f83e30716 0xd1c70f88d280fb 0x3c0203ec12300fa))) (q (q (w 0x37f445a8ce3074a 0x229a091c11f018a 0x392445a423b831e 0xa0607a8a67066a) (w 0x8ea145ccf9114d 0x18042f2423b868e 0xcd445a86971b5e 0xa0434686a912f6)) (q (w 0x48c11d8c11035a 0xd1c2eb86290e02 0xa0651b89568477 0x18a411d82ad9c3e) (w 0x16ca03ec07d068e 0x1a5c765423b8da2 0x353444c42e781fe 0x3fc17388bb1366))))) (q (q (q (q (w 0x25443688ed911a6 0x1a34354811f0a4e 0x3bbc2398ef085cf 0x3bb44d089ed0e26) (w 0x255c36886b90d2e 0xcd40a4439591ae 0x25040918e49035a 0xe5476c8c11117e)) (q (w 0x18a4354811f068e 0x2502091c2e70bae 0xd1c1408ed9146e 0x175c314811f0246) (w 0x29f203ec07d05ce 0x2f4c4444123897a 0x15a42bb85271266 0x1a34145414980fa))) (q (q (w 0x21cc0f488b28503 0xa046088a67066a 0x15a42bb86a9068e 0xd1c156407d80fa) (w 0x524314807d0503 0x5261a3800080fb 0x25041f182a719c5 0xa2e50b83951db2)) (q (w 0x54476c852712a1 0xe94671894082a3 0x175c1ca828b1db2 0x47c0a481510c52) (w 0x31da03ec00100fa 0x21540d681498a56 0x1324533833507d2 0x232a145caf70d1a)))) (q (q (q (w 0x2d0c5ff42ad9ae2 0x91c0d680f50096 0xa2c1568b8114a2 0x17bc32482950522) (w 0x2202145caf7068e 0x29446c98d711cc6 0xd1c1568e3f0446 0xa2e14585770ad2)) (q (w 0x305a0a5ce3f0295 0x364c12380371c6e 0x38fc1118a51116a 0xcd445d88a70bae) (w 0xb82156c34714ce 0xa2c15642e79612 0xd8c1b98be113fa 0x378a145c36f06ea))) (q (q (w 0x259c468875d14aa 0xb244b187790efe 0xab634686a90992 0x22cc2eb8eaf1175) (w 0x215422a8edb116a 0x3fc00182ad117e 0x1a3426482ff065e 0xdbc1ba8af717c2)) (q (w 0x3d476d43958696 0x35c419a893714a2 0xa5445f886f11ae 0x1a342f786490c2e) (w 0x11544ab43df95ee 0x252c00b43e791ae 0x158453282e1114a 0x1a3435483350296))))))))) (q (q (q (q (q (q (q (q (w 0x294407a8c11035a 0xb545e340179c7e 0xdc00b8895117e 0x91c5288d930416) (w 0xf9c71f82230482 0x2f841ca89fd07be 0xd8c1b9834b0992 0xa2c1b7837515ee)) (q (w 0xc6a00bc00100fa 0x10841fc807d85aa 0x33f435e822b074a 0x1a5c45a8d5919c6) (w 0x63c45388bb0bae 0x1c7c3948001068e 0x4140814b802e 0x52c1b780170e52))) (q (q (w 0x5e41d82ba8003 0x31417f80030559 0x477e88a88007 0xb1c2558e2c8297) (w 0xbac70b8d710ca2 0x135c474883b0bde 0x3ae46d742818002 0x175c471822b19fa)) (q (w 0x52c46082810c52 0x4380883900d2 0x40c788a88503 0xcec60b42818502) (w 0x39ea145ce17067a 0x91a156c8e31492 0xb1e56682ab0446 0x39bc25e8a710c8d)))) (q (q (q (w 0xb0432842eb8c52 0x72c2c8881d093e 0x14ac4e38c770fa2 0xbac470856915be) (w 0xb1c42c81070192 0x230445682ad0b86 0x13242f78ebb0296 0xa0438088a90d1a)) (q (w 0xa06000883900d2 0x3bf446088ad1c91 0x23a42eb88e31ab2 0x1c0445488390502) (w 0x1aa467c80010d2e 0xa0600088a90d1a 0xeaa156ced31c59 0x9b464242eb8652))) (q (q (w 0xbac46088ad019a 0x32426d87bf0e96 0x3aec1a582ad10b2 0x179c2f785b30a3e) (w 0x1b7c264883900d2 0x23b436888a90d1a 0xcf631480010502 0x2ce21cac5f71c79)) (q (w 0x1d7c68588771c5e 0xc42c87bf1d62 0xd2c15684db0416 0x17bc2d9851f13ca) (w 0xcd406285e70d2e 0x1b7c2648629067a 0x23b436888a90d1a 0x3c12001c0010502))))) (q (q (q (q (w 0xab635c825b0ffe 0x309419ec4051589 0xeae16b868709a6 0x1f347478d5f055a) (w 0x9f435c85b11ab2 0x23a42eb88e30d2e 0xa0447686d10006 0x12ac77b40038002)) (q (w 0x30c42188e188503 0xd9c15586490ca2 0x16ec33d85b3155a 0x1a6c2f78215128a) (w 0x187c2e643df8006 0x1b54612825b0ffe 0x20e21f3c6730da6 0x33d44604431961a))) (q (q (w 0x117634684479c3e 0xcbc12080091181 0x117455682270d86 0x175c47182150862) (w 0x1aa400183df11d2 0x1382001c0010d1a 0x1f445608bff0066 0x13643db89c712ce)) (q (w 0x15a434686a90992 0x192c2128cb08013 0x2b341b486130556 0x147c29586fd10b2) (w 0x10143cd83e70012 0x3a3c2dc87db07fe 0x1a5c2e185b10bb2 0x18a462085ef1422)))) (q (q (q (w 0x2600086df0006 0x95e33d8e8f04ad 0x96c1fb82d71209 0x6345288a2910ee) (w 0x164c2e287090716 0x261c3e88ac117fe 0x13643db89c712ce 0x15a434684c907fe)) (q (w 0x3b1c05c4369915a 0x1f3443b834315ca 0x88c1148e2104b6 0x1a0c340831f063a) (w 0x13241b485b90cea 0x29d205cc8ad0ad2 0x147c05c83438422 0x230445682570dfa))) (q (q (w 0x1aa403486c30652 0x284434b88a90d1a 0x1b7c00186291882 0x2447185ef1d76) (w 0x9cc23840098002 0xb0426080a30876 0x104c0d681cb103a 0x3242958b3f18ee)) (q (w 0x52c46082c710b2 0x63c41c80690012 0x22a434684c91d76 0x310450885690bde) (w 0x436f80030c52 0xa5403e87cc8013 0x36bc67186bd0842 0x3bf44608b3d19fa)))))) (q (q (q (q (q (w 0x175c4718d590e02 0xeac3e6407d91d2 0x1ae413e8d5f055a 0x3a3c03e88ed0da2) (w 0x175c47185b11ab2 0x22a434b800911d2 0x2c3c0a440098002 0x23dc1bd85750176)) (q (w 0x10c41a388c10f7a 0x1a6c34684c9042a 0x28442b480010012 0x1b7c00186291882) (w 0x16ec377844680fb 0x238c10a84310b62 0x1a6c03e88e90bae 0x1aa434680030012))) (q (q (w 0x17dc12d40018002 0x1b5462986fb0007 0x1922004c6f90cf6 0x357203ec5f704ce) (w 0xa1c32440b98c22 0x52e2558cf08293 0x218a0a4c2910291 0x14fc37e418f838a)) (q (w 0xed46fd43698da6 0xf7e2a589b08757 0x19ec36a8c5304b5 0x24ec30e8acc87cf) (w 0x188c594437d86fa 0x111e36a8e968863 0x11762fd85530de9 0x138663b8655136d)))) (q (q (q (w 0x2b3437c84470df5 0x10c67778430888f 0x1cea29fc33b06fd 0xb243e545658462) (w 0x111e2a584468ae3 0x11e2200c61d0801 0x10142a984b700ea 0x1af42b244798bf6)) (q (w 0x2dc28c84d48aa7 0xe4c4ea82e4816f 0x9423844d58592 0x11c61668d64804b) (w 0x3a622b2c2cd1aa5 0x1c946314575821e 0x1236393848c8b13 0x1d322ecc6a513b5))) (q (q (w 0x1ac44fc45dd8d16 0x178634f8e1a8bbf 0xbaa2f2c7271ae1 0x1af462942eb8d1e) (w 0x117634b845c8c0b 0x1db230fc3ef0f39 0x6c00246238d76 0x29600d80a4800b)) (q (w 0x15b2333c6df18d5 0x2c0c477456d8d5a 0x1cee0fa8b6c8ddb 0x32223a6c72314f1) (w 0x184743476d8d26 0x1e7628389ca8f37 0x343a223c697088d 0x14c44ee47db8d22))))) (q (q (q (q (w 0x219e3578c5e9053 0x1e7a442c32b122d 0xfc43d243ef87de 0x1c6633c871887e3) (w 0x2dc23cfc70113b1 0x7846cb47a58d26 0x148626585209133 0x1e1a452c32b1b7d)) (q (w 0xebc23047878d6a 0x233e35b8af288c3 0x1352468c71f1db1 0x1a9465444d5864a) (w 0x241617f8bfa91df 0x37d2188c6790621 0x1a143ad4917977a 0x154417b867f0dfa))) (q (q (w 0xdec07582f30d36 0x24be354899c8eb7 0x281a49cc6971d59 0x76c23a494b819e) (w 0x258e3958ee688eb 0x1182452c6b11149 0x3f475244618e46 0x2416380890492f7)) (q (w 0x26b65898c51193d 0x32324dcc1d710f5 0x1b5400149cb83c6 0xe56686f90df6) (w 0x186625586190c9d 0x138426d83c71009 0x138620f843a878f 0x13ea402c67b0df9)))) (q (q (q (w 0x18924eac30b0b8e 0x21c21f85cf091e 0x21e210822d0092 0x2ebc3f0c7e10c19) (w 0x27760af834893b3 0x322a4f1c1c50251 0x74c41749e58afe 0x143c38a49f9839a)) (q (w 0x347c32485570512 0x185c42985170bde 0x1c6c36885b3155a 0x214e0ee85aa8aaf) (w 0x822503c0c910ad 0x106400242098982 0x15a42648ac119ae 0x1f3c6638aee800b))) (q (q (w 0x283e5568ea28833 0x12f455686170c8d 0x1b4438d85570b66 0x12a40ae45578bde) (w 0x19d4341831c82bb 0x29e621083f89493 0x1c6c3d0839514a5 0x2fdc19988bf072b)) (q (w 0xc8c1c587088f43 0x17442e786830c02 0x2b0427c841301ea 0x15a435e8967130e) (w 0x2a3e5fb86c29503 0x20d2562c4ff0001 0xcdc41a4af39c26 0x8ac5338e6715ef))))))) (q (q (q (q (q (q (w 0x2ce65fb80889653 0x43468ac51652 0x299a594c5b11d1e 0x39d23d0c0010f42) (w 0x20d45478b3f91ea 0x1e8427f88730766 0x434686a91652 0x16c42dc8cd3042e)) (q (w 0x29d23d0c6970bde 0xd0c0664b2980d2 0x1a459c8343980e 0x2b1445f8ebb15e6) (w 0x2d0e2f780010d1a 0x1d225b6c5c509e9 0x1c2c28f83c70b8a 0x132463a8855058e))) (q (q (w 0x22cc2b4868d0d52 0xcdc41a8069180e 0x2d0c2f78ebb14ce 0x2b143d088b50002) (w 0x1f3c4b38004878f 0x215468b80c7017a 0x1641a818b03ae 0x2f62b484190b25)) (q (w 0x14ac37e82c710a9 0x21cc1cb80bd0a3e 0x2ec6c681ad000a 0x301c0348257078e) (w 0xbfc5338337106a 0x45a186970992 0x1e8445a8ebb1166 0x1a3459c85ef158a)))) (q (q (q (w 0x380c57940058002 0x111c5d58eb50926 0x12f42f286470556 0x17bc0028727158a) (w 0x283a002c0010786 0x1a455940bd8d36 0x29c5e440bd817a 0xdec556802901e2)) (q (w 0x2562063ce1f11ee 0x135c33a80c71c1a 0x320c4a289390002 0x1600286a9042a) (w 0x1a6c5568c1d04b5 0x4400583fc818f 0x19b437c4257801e 0x294c1ed42c78cf6))) (q (q (w 0xa5467143c78456 0x10661998af687b7 0x1aa400084478d86 0x23fc63d466d8d1a) (w 0x22d2385c3c70dfb 0x1e8645d87498bae 0x8ac74784930e15 0x142d88cfd1b5e)) (q (w 0x1c2c52687a08e17 0x435480050cda 0x1a3400086a9151e 0x1c2e16b83488cdb) (w 0x3832507c10d1d4d 0x21c4034842919fa 0x19b40008a4714ce 0x88c54a831a951f))))) (q (q (q (q (w 0x331437786f3018e 0xde416682150b7a 0x1a44254a959c3e 0x175c03488449567) (w 0x1a344388d2f1566 0x2a3c002866d0002 0x1627e81288003 0x13f608a81131129)) (q (w 0x28ea336c4b10b4d 0x3bba547c0d709a2 0x15ac2f14ac58752 0x4a22f1c5610ad2) (w 0x15ac07e85950642 0xdd40e5882e8643 0xe9c0f283e51022 0xdd45c341e5835a))) (q (q (w 0x6d40df882f1022 0x7960d681e51062 0x268257bc5511afd 0x184c3274b3988aa) (w 0x2cbc01384ea9687 0xf745a14b718822 0x12f41ae800917c2 0x2d0e39585430d7a)) (q (w 0x1a643688b011309 0x199c20388ae9603 0x4333c6c30d1e 0x2e1e4b38d4a9703) (w 0x15ac07e81290eae 0x15346884baf8d52 0x6a2562cac50a76 0x22aa042c581010a)))) (q (q (q (w 0xfaa5ddc5370a8e 0x96a5dec3e51dd2 0x180447c42898512 0x1f3c2e78967130e) (w 0x15a43bd85950826 0x8ac0918ed4978f 0x24042a98b608247 0x1be4163867f0b9a)) (q (w 0x2ad22a9c22b0d7a 0x29e25fdc35d033e 0x1a1416a89011a06 0x2f145b04c058d06) (w 0xb1c33f85cd1202 0x307611586bd0df2 0x22bc617ca4d11b9 0x38c2618c6a90002))) (q (q (w 0x2a0261cc53b0a9a 0x22a261fc7cf1a8a 0x1aa461f4c41970a 0x29f41f38516987f) (w 0x9342ca851f093e 0x22fc0e98569187e 0x1aa420c8a4d1166 0xe561ca822b0d7a)) (q (w 0xe561ca86a91881 0x240407a84130009 0x93428f82c70aa6 0x8ac45f8569187e) (w 0x160e98baf10e6 0x11cc2c3858519e1 0x1b444f68a310df2 0x74c5d78873000a)))))) (q (q (q (q (q (w 0x18dc5408b2c800b 0x165435486c30cae 0xb1e0e98c3f0ad2 0x33c42a685fb1309) (w 0x22fc51885870b0a 0x21cc002834b058e 0x22cc45d81d3175e 0x8ac618841909fe)) (q (w 0x163548c41072a 0x170c31486a91701 0x16c410b8b2e872b 0x454089889507cf) (w 0xb4c74782ac88e7 0x21cc2398c330d06 0x22bc45981d3175e 0x10641ca873309fe))) (q (q (w 0x16002822b0002 0x18042e7897516bd 0x19844b087030716 0x259c35e85691502) (w 0x1462042ad930e 0x217a002c6970d52 0x36ba1cac5430a96 0x1c9c09143db87b6)) (q (w 0x48e2a1872717f6 0x11cc48186851065 0x22bc12c85430246 0x2cca091c00109fe) (w 0x259c67e86c30826 0x21cc07e8ecd0eae 0x1aa420c84ff0246 0x1600286a91882)))) (q (q (q (w 0x22fc3ab8577170d 0x150c07e8b390252 0x270c4578a0b10e6 0x6b44b186a90002) (w 0x38da091c72b1822 0x294460b8d93006e 0x2f841eb83dd14d2 0x2d0c59c8c1d06c6)) (q (w 0xcd44578a0b0a86 0x43958c110246 0x115446841238456 0x18044f08ac084b3) (w 0x195c67e8daf0826 0x178c45f86c30caa 0x1aa42e189c31166 0x38da091c1230786))) (q (q (w 0x38fc18c8c17008a 0x16c467e8e8f07ce 0x3d473b44738456 0x11cc4574553857e) (w 0x964091833508e7 0x26b2002c001000a 0x1b4435c871d0b06 0x145c288a68247)) (q (w 0x15c04340058d52 0x10640444087822a 0x1441a868f1072 0x30141eb831a9207) (w 0x305a4b1cc1d1822 0x18041c585d50d06 0x13dc47c89610826 0x1af44b3898709f2))))) (q (q (q (q (w 0x2d0c28089628bab 0x8ac35e872b0a86 0xb543fe48f98d32 0xf9c6718421178a) (w 0x258e35e8cfd1b5e 0x127c18d8a7d1c7d 0x7946c88bc705aa 0x210c4b18729057e)) (q (w 0x1af4000883f11f2 0x79612c884f0456 0xe7c16a89fd1b21 0x79407a8319063e) (w 0x20dc11586bd1206 0x1e0c0cb4005800a 0xcbc07f86b7032f 0x21cc1ca812284b3))) (q (q (w 0x343476689e31166 0x4505832f01fe 0x101c25f844091f3 0x73c45988190a02) (w 0x29140948d0d0096 0x22a41c982590eae 0xcbc07f8a39115e 0x13ec2d88b829207)) (q (w 0x1b0c32c86570616 0x23e43ab878312ce 0x28e445488bf0d72 0x3fc35b80011206) (w 0x3ba47cc005065e 0x13ac33e84d11b12 0x1cac28085431066 0x35c44a4903880e)))) (q (q (q (w 0x19dc2108cbb12c7 0x180442a8b1b0b9e 0x147c0948703038e 0x3be410f875f101a) (w 0x13e446787c915b2 0x356448188b30bc6 0x196432a86570b62 0x3fc35b86c30cce)) (q (w 0x22bc47c83c3065e 0x1451c80011416 0x2ebc5b949038b86 0x22cc67881c71dde) (w 0x21542a1853b0a9a 0x1c7c35c8abf1672 0x22bc5058903117e 0xcbc00088f91472))) (q (q (w 0x12c445548f9800a 0x1e2c40787068963 0xd3c15084d49207 0x20d451c80048543) (w 0x1544771400591f2 0x1abc4e148f98d32 0x150c33e8832930b 0x3c00883f6935b)) (q (w 0xa208c411081a 0xcd44c249e18462 0x1abc11582ac93c7 0x14040438754855b) (w 0x10843408900810f 0x1d5628087551476 0x1eca518c1f51779 0x6140c48071029e)))))))) (q (q (q (q (q (q (q (w 0x1c0405d8086829f 0x22a4043c3b310e6 0x229c0028001115e 0x150c5d54a3b93c6) (w 0x44f188af1476 0x43aa88ae9477 0x278c45380050176 0x5c412647559476)) (q (w 0x22ec1158c3f058e 0x127c28f890e82e3 0xab43e78595049a 0x21540b881d30ad2) (w 0x22cc20c88a7000a 0x5c64f188a90eaa 0xd2c37c867d1975 0x1405d822b058e))) (q (q (w 0x22bc2a888a71416 0x278c20c88bb0002 0x278c3aa88b31152 0xedc761424d82e2) (w 0x93400189e10c26 0x282c45781710aa2 0xecc43988a70002 0x22ba001c9e31152)) (q (w 0x143998001010e 0x278c45488a70e02 0x1abc5c040038006 0xc31484190b86) (w 0x11ca001c9e31152 0x278c00188a70002 0x21e3e78e788007 0x5c617f83311309)))) (q (q (q (w 0x2212126c0ff1211 0x339a163c8a50c62 0xb1c45984738a86 0x22ec00088af0176) (w 0x150c4d68e94858f 0x203c12688b30eab 0x341c3c4878b15b2 0x22bc07f86af0d86)) (q (w 0x22a416383930002 0xbfc002833102e2 0xc9c4c241718006 0xdd43958a30858f) (w 0xb1e1638002864f 0x445780bb08e5 0x134468488948663 0x32ec6ac821f0cee))) (q (q (w 0x196432b88cf0b62 0x3be427c44738d86 0x11cc32a86570a3e 0xcc445985e30d86) (w 0x1abc05d85c31176 0x282c45783c301fe 0x199a198c32f0002 0x1abc19886290b86)) (q (w 0x5c4163832f0002 0x29fa001c0050006 0xcd428d41718d5e 0xc3607f830c858f) (w 0x358467884cf1975 0x17ec66d85b88663 0x282c45783310806 0x22fc00280bb0002))))) (q (q (q (q (w 0x33c2002c2c70006 0x1429d854d1ac2 0xc45f8001115e 0x132c27c4003858e) (w 0xc4c28834800b 0x20d43578a4c8663 0x132e500883688e7 0x11ce0018473109d)) (q (w 0x11cc41c849b03c9 0x133408044738006 0x1abc23984ca8203 0xc41a884f0d1e) (w 0x126e0ec8e1c88e7 0x8ac41c855303c9 0x132c00183310832 0x1a3c42786af08e6))) (q (q (w 0x20e20f2c003106a 0x2b1459c4331949a 0xcc435c86990e3e 0x794000883f106a) (w 0x1a3c26580030d52 0x79600188350d52 0x38ea198cb7509e9 0xcc438444738216)) (q (w 0x38c673433192c2 0x150c7248c070997 0x79428d84cd9166 0x5360a682c48aa7) (w 0x22b4162c72b1821 0x305a2f1c0e30262 0x178c527868507b6 0x140c1158e490666)))) (q (q (q (w 0x20f22a9c55303ca 0x11cc724811107ce 0x79426681e50aa6 0x154e040809a899b) (w 0x352a2f1c72b1779 0x199e2bb8103120a 0x38c44a8503194d 0x21cc0f181e501a6)) (q (w 0x22fc35481e50cce 0x133c4194885914e 0x16bc125846719e2 0x22964548a590e56) (w 0x7942818543110a 0x150c67384cd0a36 0x4342658894910b 0x150c33388730212))) (q (q (w 0x146c45f88a7114a 0x7942a18503110a 0x22ca265c4cd0d52 0x132e35484cb1386) (w 0x1bd44f885b71141 0x2f842c686d3099e 0x178e04985e30496 0x230473581fb0e56)) (q (w 0x150c34c8bf70652 0xca446548858a06 0x39742f14885910a 0x2fdc4548a590e56) (w 0x221445985430a06 0x1a640f284cd0996 0x241458e5a8997 0x1c9c2a186990456)))))) (q (q (q (q (q (w 0x150c50440098d7a 0x24460428b8e4e 0xa2c0fd83330652 0x133626581e50a36) (w 0x5622f1ce3f0f75 0x1be437d86d50bee 0xafc72d88ca82b3 0x270c199832911c2)) (q (w 0x132c35481e5099a 0x199c00488a6899b 0x79414581e310e6 0x199c0048bf68ccf) (w 0x22fc459828b14b2 0x79435484cb099a 0x1abc52688ae8013 0xa2e0008009123a))) (q (q (w 0x46088d21118d 0x334a265c72b0d5e 0x132c46e44cd8d2e 0x22bc48e89130516) (w 0x296a145c0010012 0x22bc0f2828b098e 0x260008009123a 0xa2e35d83a911f5)) (q (w 0xfa41f5828d17c1 0x101c5cc807e8997 0x13a2333c6990bde 0x1bee34c853b099e) (w 0x29423ddc0d30fd9 0x30445328431033e 0x5420cfc3af0d76 0x171c1728c4b0696)))) (q (q (q (w 0x1e0c4b386ff12fe 0x342c3ac87571482 0x1a3c35480fd0ad6 0x24f442580c1066a) (w 0xc2c1ab824e8863 0x29043c182eb1b56 0xb2409487590eae 0x30419a86a901fe)) (q (w 0x93c0cf88d2849f 0x250c38084311112 0x23a455f886b038e 0x115477a419f9096) (w 0xbac1a58526849f 0x71c09487591482 0xbfc18683290182 0x4a458482ea861b))) (q (q (w 0x185432443578652 0xc344bb85ef1872 0x13da186c2bf157e 0x10c64b388790b8e) (w 0x16ca2e3c3290ef2 0x3040e383570696 0x2fbc1f1435781fe 0x286c5f046499322)) (q (w 0x1a6415f864910f3 0xd2c05d82ea910b 0x40c2e385b30cce 0x57c1bf48a18ad6) (w 0x14ec28e8b010df2 0x35ec3898c250cee 0x38bc6fb88f90d32 0x27b2452c6d118f2))))) (q (q (q (q (w 0x30942fb861500fa 0x327c1da853b04b6 0x21dc7178df7114a 0x1a6444288e31142) (w 0x1f663c86d105b6 0x1c04314887902a1 0x5942c54151857e 0x59638a853b0de6)) (q (w 0xf5c5f0861712ee 0x1a6415f8deb0c92 0x1aec77043b58b1e 0xebc5f082051bee) (w 0x14ec1458db48b17 0x31e434c858b1342 0x1f41da83af1af6 0x14ec6f08ec88517))) (q (q (w 0x18a436f85e7080e 0xa2c460858f0d76 0xeec45245e780fa 0x1f414588c10bce) (w 0x1a4546407d85b6 0x25fc32b82e48517 0x1d5c520896709f2 0x5622f3c1290eb2)) (q (w 0x56634c855103b6 0xcd407e80c10bcd 0x19dc342831a8bcf 0x20c408185c68de7) (w 0x54418682eb108a 0x158421784f10176 0x1c540b2864f0cee 0x2f841d18617040a)))) (q (q (q (w 0xdcc1a5858f0d32 0x7fa0a8c3630576 0xe8c32483e50586 0x1a640a889910bee) (w 0xf0c0cf858f157e 0x115471541518a0a 0x34420a8c58f02a2 0x1614718816586ae)) (q (w 0x1b445f0858b1bee 0x36d20cfc3af1af6 0x245c29d8c3902ca 0x1a645a7819f1342) (w 0x35ec63c8abf0da2 0xdbc2934165875e 0x96c2c28df6833f 0xdbc1b9836319e2))) (q (q (w 0x31e411d83af1af6 0x1e346d3825a8477 0x31b42c387150c42 0x22ec4d9853b0a9a) (w 0xbd211dc3af0476 0xe8433f830d841a 0xdbc15f8a170dee 0x1e0c4b3889086af)) (q (w 0xdcc1d1820488ab 0x17dc133864c840b 0x3bc278458b8916 0x44005800f07f6) (w 0x171e34c85fb0822 0xef636883bd193d 0x3622097c2e7025d 0x1042173c6990aa2))))))) (q (q (q (q (q (w 0x145e28b8c4f0da6 0x13a22fbc53b1a21 0x6bc2f346218cfa 0x162c55141af8aee) (w 0x162e30a86bb1276 0x35ea0d7c6a9035d 0x153467d45e7875e 0x2f822a6c5170a76)) (q (w 0x22a2324c2bf0ea2 0x97a37bc335066e 0x12a42d2425f8a0a 0x29c07747518a02) (w 0x22161118be090f3 0x10442e38b7f13e1 0xfea2e3c5430d32 0x1fec33e845d001e))) (q (q (w 0x10442e389f1151e 0x15fc4ef445d8a86 0x2eec54980c68b8f 0x3262063c6110c26) (w 0x12bc5dd88ab0da6 0x17bc15f848d0ca2 0x17d4455448d8d2e 0x18460fd879c8beb)) (q (w 0x56211dc23b0769 0x5940a8415986ea 0x596314823a82a3 0x40c4be890702e1) (w 0x70466741718736 0x12143f0841a8477 0xc1c56085c90506 0x4144b087090e82)))) (q (q (q (w 0x15a435489090726 0x11543e7823a820b 0x259c4c381048507 0x18a40a841058f06) (w 0x441fe85b882a3 0x1a64208800f0016 0x72c40843078bde 0x141427443b5905e)) (q (w 0x188437c4485880e 0x37c27545c98d32 0x101c28285510c43 0xf0c0a8807c8e13) (w 0x38c76e407d8e52 0x1eee07187ba82a3 0x58a3f0c0d30fc5 0x101c4bc41638e52))) (q (q (w 0x22462f78163139a 0x2286203850512f1 0x12dc37d84ad1c61 0x204c20385051142) (w 0x22962828d82895b 0x265c1e081511a51 0x546034850503c2 0xed41048be11879)) (q (w 0x5660d6872902b2 0x88420d87a70ed5 0x106e203843a8443 0x1dae02b80610fd9) (w 0x2a3203ec07d02c9 0x2f8403481498292 0x59639485270bde 0x192473984b50bed))))) (q (q (q (w 0x61c2f7840702c6 0x175c36f872902ca 0x22ec69088d282cb 0x1bec00741878bae) (w 0x38c25584b50f9a 0x199c4488133080e 0x61c0b28839139a 0x1f20b2c6a90002)) (q (w 0x1f638f8699049e 0x14142338b450989 0x7dc38f88a11dda 0x1f603e858f1bd6) (w 0x1f4127c1e51089 0xca40b8407d82ca 0x233445a88831282 0x43421144678d52))) (q (q (w 0x228421e89970912 0x119c203850500d2 0x101c53c843c821b 0xf9c28280690266) (w 0x1f4127810d08cf 0x544600410d82ca 0x93c03e810d0ad2 0x3484460407d82ca)) (q (w 0x1f6354807d1152 0x146a086cb850f41 0x14ec6784151865e 0x58c32484b50a2e) (w 0x175c36f89930a4e 0xb2c2c70e52 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,9335092931777203462169),(2,12618104422856517148694),(4,9372085527155850346583),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(10,76775866424604137023193254),(11,9445872508949119860913),(13,548888),(17,8117414157133615939717),(18,108313439338637),(22,1139537712271253685),(55,3166850113202627106908418604445470220431294481),(62,626462041893722442197866381336),(63,118761551708308),(66,68009715161141307633746065),(67,1855597951952076832),(68,7785340984),(71,113260906021007),(72,113260906135695),(73,76472860125378542650794137),(82,15717068780757343856017412),(90,96718751334932021088870425),(91,14228807835),(92,1108018014988288207),(94,9335137995812970373268),(99,5192923329041305246853459437068372),(102,140200014872726),(128,12618104422856248451091),(130,1022576859977004441050886373431),(131,864795044384989340),(134,1080990366486675481),(140,100066162573463),(141,9445746381770133438623),(142,38388006850642804872568861),(145,77078356151939224693342367),(149,55314997876959025681563678),(150,127005875273864),(151,148569731631237256790002532360),(153,14295441555),(164,9445818463004812238984),(165,8892312543159427432500),(166,76775644847480476873769104),(167,36558070220434978329843901458767986772),(168,47832447229977),(172,5132046381205229224398521538715672),(174,8302025743848468381855),(177,1139543212715278529),(178,626470505518216469598043824153),(179,981889732597473426),(182,708130115659372115451963482134),(183,633902378470275654318923620511),(184,38387748627752069238284319),(185,8892344059559316725920),(187,837758051981418645),(195,1080963978207608935),(199,8264843959344669401113),(200,99517748977797),(201,9335178524913699397813),(203,15237542063728738361366),(207,1153060609002578101),(210,67102393472023290447044755),(215,38386604776478418539880473),(242,1139537711398584407),(248,7121298999746992775313),(257,972865490711117957),(258,9408979023553701093565),(259,63475505413779753958277267),(260,1085463728202440849),(268,99517413433477),(272,3763487110843433541638),(279,855784546259615879),(281,9076838540037124972679),(285,12986944727638753157151),(293,9445746396616225054880),(294,945889557857517472536567668761),(295,9334863232799689334808),(299,124809201172684),(300,1860034479021023257),(301,12483674284),(303,1139527817807634585),(305,314474552673922235021151223861),(318,17114652807),(320,1153054011261837488),(321,29319845718413225511804959),(324,105015844151468),(325,132504104517785),(336,314471832996512338944708681748),(338,972878135564640391),(342,15238051037011849781335),(344,72845455265533977341075596),(348,64079746868077093224218708),(349,132504104681649),(354,1139534413736370336),(355,5838905369),(357,1022575349041176426090307477557),(364,100067639189659),(366,53199193175658590463164552),(368,11363464596172608667668),(371,9445872513898264404125),(373,1387141674270367764),(374,1107986124788383891),(376,77380624486822979638263982),(377,103366241058964),(382,1107989974220185750),(384,5704785975),(385,1022576860345925811727336153143),(386,160950945523586523114898718742),(387,9335137988668292710604),(390,1098981675319574701),(392,6937217986824758714681650221604949),(396,104465886920854),(400,240186664709671662481907589140),(403,9335151503315935174813),(408,520008286142058536432497507166646136660030),(412,1711436585663029340),(414,139104597328077),(417,631422264568494784638719393844),(419,47834460512281),(427,77380587606848377397354655),(430,9445818456959310536864),(436,9335151509363181977757),(440,140202833617053),(446,77380661434351571055337629),(448,9298023808193998979227),(449,1135012671898681500),(451,1135011022027219100),(452,4612068855185597153309),(454,2150098845719631791801134055735300),(458,1139534415614607388),(462,972894631594729605),(464,106115691282591),(465,140200686117036),(469,140200551743647),(473,572004985794191385),(474,5756068777312087449624),(476,9408699765738161021076),(478,77380661434358719961358495),(479,628947897897755379059177734292),(480,972865490711109768),(482,38388006895679902000398401),(483,140203236188332),(484,26296534901074886576562205),(487,96718751334932020552007711),(490,945889557857643590370040889423),(493,1144046262251151543),(495,9408979022453115682973),(499,15503892613),(502,80273342496835),(503,3911115110478942609412),(504,32040297760945562395926534),(507,108311694327940),(508,109411205955716),(509,116008275722372),(510,124804368744580),(512,140203236188335),(520,119861063303365),(524,98966247579705),(525,117111948624008),(529,126457663250566),(531,720662262310944901),(536,124825391327875843943227414),(537,8301741982433502462088),(540,8117540287063663362181),(546,8255356984),(547,810731503730196545),(549,112709740839044),(551,569515289445811285570845024392),(552,113809252466820),(554,124825169935409667409109023),(555,120406322233476),(556,7969952812676565639318),(557,1153060604975915181),(558,5192923324204827137583255054090392),(560,77078097884006443927199901),(563,15503892633),(566,9002984002601856114836),(568,117110270763141),(569,127005875183763),(570,869294244556415124),(571,138554573168781),(572,139101979517073),(575,123705796796564),(577,1085491219751551172),(578,1098999269653364889),(582,77380587593328783697387604),(589,76472675441731484377055377),(595,277330608654923736974124138512),(598,9335011853789837885456),(600,68010121088617062100770900),(611,8523358261),(613,9445872482559699771552),(614,139104060498084),(618,314471831225602389870454898708),(624,936862535100989575),(627,9003029040797354066069),(629,990910679573102740),(633,9261364524272049627284),(635,1540282755446259734),(638,6752319066331931508788),(639,5839003701),(646,1134991228535906428),(650,9003002018649833898131),(653,5838929973),(656,35062427847049946270531604),(658,14020088509751603454037),(659,1153060609002578108),(665,2150173130585465956269840052797468),(671,7084410015749225414812),(678,77380587593328234008789088),(681,62870046294216368882516103),(683,1148557009375363253),(684,1135030266232471708),(687,9002857884217955819673),(690,100617461899397),(694,14093884496543895789647),(696,93090424349583742872231965),(698,716156463525953590),(708,9408965512753745240223),(709,77380661434357069821485239),(716,132506251894917),(729,1153060609606951100),(734,15839297700),(736,1108016365720461478),(739,1148557008704381135),(740,77380587498748243787415740),(743,130857387475110),(745,12147957907),(746,8377207149920770869201004661497878),(748,1720444885033402462),(750,1711437685778645084),(751,11437553318590417379350),(752,15168086149),(753,1040437629076996246),(754,139104395993264),(755,9445881516149314166943),(756,63475357754257671850197139),(758,4132561606656395673604),(762,76473450488741795987046484),(767,1135039063399170220),(769,8523284533),(770,1085494518957400239),(771,8254849079),(772,1139534413736353952),(773,21104030009139818081447655068085469228),(774,13503521126143398363182),(776,1153054010859069593),(780,1153054009650970799),(783,342311506039324676),(784,8117540287062857719961),(785,9408965508355497320620),(786,1144046262788145326),(787,1144045712428351662),(790,314474553190503132176749076500),(819,1139543211373142164),(822,68010268698602297288294545),(868,135802303979684),(869,14020088509751603191861),(870,68010268423848631332905102),(871,14093884494345342009403),(876,1139544860439191705),(877,74357940935341590908985522),(878,1144052860663316666),(884,1148550409084117152),(886,9408654724793481027741),(888,990910679572979865),(889,116011228913830),(891,105565196328985),(893,1139531116745236676),(894,9372026984760486445209),(895,12618009843414641926169),(900,139102516387993),(901,9224227824150619832467),(906,1153061708313116862),(907,14093884498192089202719),(908,77077913330979720920457388),(922,7969808679346279424133),(923,9298028312893338910750),(924,1769972931565568044),(925,1085491218207924381),(926,11400650838089163833364),(927,262463237744553761983627837444),(928,1720444882952634419),(929,959366236768223379),(930,1032479775975929095683020595220),(931,4612122914324849532953),(932,126455917715508),(933,3547445),(934,1148550409084133536),(935,7121289985950399848601),(936,9445746397716005167311),(937,1013427027099984005),(938,139104395993301),(941,139102516584605),(942,3514649),(943,3547417),(944,3514653),(945,3547421),(946,3547423),(947,32040297616812779986280454),(948,1085486271345229960),(949,131951194349680),(950,14020088513050138124341),(951,8117378109642684366900),(952,14499618272979467206722),(953,7859209275848755658886),(954,12148146312),(955,972869339471618183),(957,29319919505397767626555414),(958,1085498366040080493),(960,1098981675453817005),(961,3383607),(963,314473646016451012195346997273),(965,3547447),(966,140204712665261),(967,1040450274332835975),(970,160950945412874526877777371156),(972,9445881514501254799550),(973,138554572439685),(974,1153054010858799257),(975,77075773323998688860176407),(976,131956831846452),(977,1107989974220161199),(978,37783433354946641343717405),(980,8191250673024489439367),(981,815235655193903188),(982,80273342496875),(983,117110941851801),(984,132506252386440),(985,954843394345042004),(986,1098981675453816980),(988,15385147558010427047996),(989,8855396506223854534768),(990,1098981675453816996),(992,106115557138606),(994,623995531359238162279860240532),(995,8892267480221696008334),(997,93090424349583742737989661),(998,864771401797632064),(1001,103366241001605),(1002,3514721),(1003,1134987379439861884),(1005,15385147560759206117436),(1006,1148524020133838998),(1008,76774648547637018460455038),(1009,1143994578694602878),(1010,7121127828872801714200),(1011,3481969),(1012,9408830389920510238877),(1013,140203907670182),(1014,1080944183911415920),(1015,14093884498192089227295),(1016,80273342496854),(1017,12581242475301330190396),(1018,819735405523927094),(1019,1035908187637710950),(1021,990910679572783237),(1022,684627416702812184),(1023,127006076666023),(1026,9335151509363719110844),(1027,1153054011731583152),(1035,9408924968811891458255),(1039,96768768409735),(1040,657604719426961424),(1044,4612068857384486019092),(1049,123709823819986),(1053,1153060609002537147),(1054,1008886589873487968),(1060,8302034753247350358161),(1065,77379554490089513994674333),(1069,123705796796566),(1070,67),(1075,14094852773211485429791),(1076,1148524020133937302),(1080,16980025480),(1084,6641530511650326749316),(1085,711649014467035166),(1090,1139516821281890471),(1091,9076667379610442629270),(1095,38387453493357690512400415),(1097,12617964804669589348377),(1098,810728206269186100),(1099,14020097521897922011165),(1100,1153027620096696473),(1101,1148550411634450625),(1102,959366238379032733),(1103,3468402264857574031380),(1104,14295892121),(1105,9445881510650816422063),(1106,117108257243284),(1109,981901280825409620),(1110,7084373967159050666048),(1116,1148518522441482390),(1121,64878971199513),(1122,118761551691912),(1128,9408978994413086105752),(1133,35062427820024499074736153),(1139,9335065917328211706009),(1143,14093884489944074223671),(1144,9445881505702342967468),(1146,887309742174822532),(1147,12282405012),(1150,1040455772025577638),(1151,1144046262788145329),(1152,127008761233591),(1153,11474446838078146068542),(1157,4686035992508094652447),(1158,139101174423733),(1170,1085491218543575193),(1175,8389320760),(1176,140203907670214),(1180,139104395632793),(1186,139104395755684),(1187,1711506404651393084),(1188,1148557009375445188),(1189,67103500276667713489936531),(1190,9445746397716004733073),(1194,96716463916146683877253149),(1195,131956831862838),(1196,7919542328),(1197,14093884498194169839678),(1198,14093884498192558907423),(1199,12618104422856248696854),(1201,64381941429492603098791988),(1202,139104396001476),(1203,3383639),(1204,38386530966984125631946777),(1205,14093884498192760234015),(1206,3416445),(1207,309520072655047512638869700640),(1208,309521886338974382107604516944),(1209,309521886338974382107604516896),(1210,130857387319462),(1211,140204713058524),(1213,35666890761360860283920409),(1215,1540282755446104086),(1216,93696104730989123407880214),(1217,9298244486225074552980),(1219,3383679),(1220,314474553190408551085539557407),(1221,7822108621017824526366),(1222,14093884498193632993367),(1223,9002984002601855688837),(1225,1067452076055724084),(1226,8302007698110253547656),(1227,7969862721992052097160),(1228,106115154436246),(1229,1107989974488637606),(1230,8389574712),(1231,977380085454241844),(1233,118761551200403),(1234,9445818439364976574623),(1235,314474553264218049226603929629),(1236,2535603292888877994092713793224736),(1237,2271904730338006202848682145497134),(1239,65287639638491247896166430),(1240,9408979022453115945148),(1241,1148557007965921461),(1242,292183169190877664491052728342),(1243,314473646569911886701293961248),(1244,48665057206258985411313694),(1245,3468379745758919294996),(1246,119307280056404),(1247,11400650854583918886972),(1248,119307280056406),(1249,7919304757),(1250,1148518522240098454),(1251,3416405),(1252,287231409033736142291944996884),(1253,9445746394416597426329),(1255,53802807458658622940364824),(1256,9445818456959444320409),(1257,292183169190877664491053039648),(1258,56830784658967267905776791837248733206),(1259,689132662241525788),(1260,277332120254920113029286051846),(1261,14093884498194169970782),(1262,75565944255605904046964895),(1266,9445881507353825239200),(1267,977386682524106816),(1268,63777513332789),(1269,977367990826434590),(1270,9445881522748867313852),(1271,12987079838376689066064),(1273,9445881516150522241214),(1274,3137857),(1275,1085491219751551112),(1276,702645111263600673),(1277,135802303979668),(1278,12953534641),(1279,7822288786995836600404),(1280,64878971117621),(1281,972894631258988692),(1282,1153054008711544992),(1283,6715317451105015078933),(1284,9445818456959310102681),(1285,139104663273524),(1286,9371635122109512581172),(1287,6641544022998964535348),(1288,1157564208629153856),(1289,1148550412171165868),(1290,1098981675319402643),(1291,1153054008711561404),(1292,9076883578784056729766),(1294,11806488200064943972400),(1295,9445872513898734166197),(1296,117112082473108),(1297,633902376256369077863208878110),(1298,1148522370866495638),(1299,1085491216261521543),(1300,104465886814343),(1301,106115154305159),(1302,1148557009039925461),(1303,5903665252851260743816),(1305,7305734894393693896839),(1306,9445872513898734067869),(1307,139103724642485),(1308,450613),(1310,118761014739080),(1311,105015844151461),(1312,3416373),(1313,9445872508949925167261),(1315,15503753397),(1316,124807321936022),(1317,64878971199541),(1318,7919378485),(1320,104465886994582),(1321,140200551833772),(1322,3514709),(1323,9297843613625530097688),(1324,6641553030194527731764),(1325,7822144650911939199040),(1326,1013398437112758336),(1327,725163659089330240),(1328,725165861937872960),(1329,720660063086346385),(1331,5839167544),(1332,106115355689096),(1333,1148518522441351303),(1334,15503589511),(1335,9445872513899069612189),(1336,1144045712428294318),(1337,77379554463061318557016224),(1338,132502762324104),(1339,106115020202120),(1341,1153054011597389997),(1345,1153054011731747021),(1346,127005875388566),(1347,689133764974657566),(1348,1139511323186667668),(1349,9371635123209427206198),(1350,132504104517768),(1352,309521885637763895933809172505),(1354,139101375750325),(1355,972865490979594373),(1356,15168348324),(1357,549702807101422341259813699608),(1358,711652310518341665),(1359,3449175),(1360,3137879),(1361,9445881522749001547998),(1362,5829855722268025618455),(1363,9298258023415256023236),(1364,15906218120),(1365,1135039063399170184),(1366,139100905971886),(1367,134155922342052),(1368,9002970490152766119957),(1369,131950590165016),(1370,9445818456959444811989),(1371,309521886338924840862301519904),(1372,309521886338924839761984585760),(1373,93091568025198314727579684),(1374,1148518522441425049),(1377,96768030285957),(1379,93696104730989123407880230),(1380,93696104744503220824875046),(1381,11437553318590417379366),(1382,139100905914525),(1383,314473646569853338256736239648),(1384,1148518522441531542),(1385,75566866777478066511241399),(1386,38388006895682650443800607),(1387,1040432129035518084),(1388,3514711),(1389,6715317487940734992405),(1390,120960574496901),(1391,12544222866021097578525),(1392,14020097521899197399100),(1393,100616321048711),(1394,29319919496391666742583325),(1395,12617996332616766767159),(1396,2352920464969264934159934936055828),(1397,12544308438262644121620),(1398,1153054011731607725),(1399,38386973855493775927328800),(1400,140204578291884),(1401,6641512461513259491380),(1402,1153027619291390109),(1403,9445872506201683009693),(1404,604183049531168873905681768468),(1405,940937193163764738970586939412),(1406,309521886338902317915691253780),(1407,9482734445510197125286),(1409,103915996954781),(1410,7084401004151520624668),(1411,14020088509750529646652),(1413,1098977826827509908),(1414,16980025497),(1415,864776896871931929),(1416,100617126355079),(1417,9445881522749001416894),(1418,9408852908469007302810),(1419,102762974748764479068282900),(1420,12986944728738130296861),(1422,1540314091997552710),(1423,2352987320683521464206593913700372),(1424,2352987320683521356116354364768264),(1425,77078245480485829578571935),(1426,7121298999746992791697),(1427,9224227824150620070042),(1428,132502762324121),(1429,12618144956902162473030),(1432,12618104419006816870422),(1434,129359674799147903906914324),(1435,75566940623001156706558099),(1436,9408979022453518598337),(1437,959367336615452819),(1438,1040437078246555702),(1439,1040439828100096132),(1440,720660062952030231),(1442,1153061706366836926),(1443,93696104744499372399837215),(1444,37783433305411991298629661),(1445,954862087519248519),(1446,12544348966810663755796),(1448,292188911588520833979833827348),(1449,7822131103828367581207),(1450,106115557081245),(1451,77380661420849020926410911),(1452,314474553190377023139033096212),(1453,38388006841633956014825492),(1454,38388006850642804537008153),(1456,1144046262788087982),(1457,534850246823776878918754173062),(1458,73752444805181622010978437),(1459,96768634192005),(1460,824246703007891591),(1461,1153027619761160349),(1462,103367511508608379687460946),(1463,9445872500154570481824),(1464,1017934476562047109),(1467,972865490711134341),(1468,117110136275077),(1469,9297978721614351212598),(1470,959366236432547868),(1474,7919280153),(1475,15237542081323004788758),(1476,75564874335441879278280861),(1477,4686035992510107934751),(1478,1148544911525994674),(1479,103366240837765),(1480,626464157218722868461999202452),(1481,8523251546600475107475),(1482,16913170549),(1483,1013397887357468820),(1485,138554573111420),(1486,126458065109075),(1487,103366241058837),(1488,1108012517093875847),(1489,7969952822025031950489),(1490,1008923427472842905),(1491,309521886338974379358221385796),(1492,124807187701924),(1494,124806717800596),(1496,13154820244),(1497,1153054011731746992),(1498,1067447680156934276),(1499,1040432131183132807),(1500,9445818439364506919072),(1501,9335065932723455115348),(1503,114852565098911130903347229),(1504,1098977826827305093),(1505,99517748904069),(1506,1108016912255041711),(1508,1107986125795221654),(1509,1040435979809603759),(1510,1040435979809628310),(1511,9445602261084432236694),(1512,1148524020133961878),(1513,1153045212618522783),(1514,38388006850641155605127190),(1515,9408947495607329104049),(1516,959366238378950809),(1517,12544348967910376710164),(1518,711654512695975969),(1519,134156593676493),(1520,139101174472878),(1521,12544348966810663952413),(1522,9445881518900173586611),(1523,73752444949314401467441285),(1524,9297978754048064987190),(1525,77380661402831873436532908),(1526,9297978755151536250903),(1528,1720444884831944766),(1529,8523776056),(1530,1148518522240204950),(1531,100067638255673),(1532,9445881516151260635312),(1534,7969817682697109176452),(1535,1540282755446382614),(1536,139648580722783),(1537,17047142519),(1539,6752319063033396625460),(1540,9445881516150924755120),(1541,9445881521098123124919),(1542,140203907670199),(1543,9445881489758954578080),(1544,1153060605781270688),(1545,76167972019532010070442038),(1546,1491063),(1547,1040435979809603750),(1548,869299739899117598),(1549,1040435980078080166),(1551,9408965504507206557855),(1552,1076486769275961540),(1553,7969930302377627287687),(1554,981897982156210240),(1555,62870636594536924620849285),(1556,76167787439489182427676696),(1557,716158662683549841),(1558,12987070831176964505632),(1559,954868682038345781),(1562,1139516820879220900),(1563,9445881489759759950000),(1565,849265253923603832262216835094),(1568,864790092421005337),(1569,134702322122836),(1570,1085476375001964680),(1571,108312969494662),(1572,76170185763930494244798588),(1574,5071080302594347594726775134044310),(1576,9408979015306290380975),(1578,119860593524822),(1579,9408947493957323702462),(1580,118761551470739),(1581,9408947495606255362220),(1582,15237582629114894598206),(1584,1153027620096835647),(1586,2393485284176568275008928950255638),(1587,314474553190431072933779046432),(1588,314474553190431071832119705631),(1591,1153061708514320560),(1592,9445818463005886242992),(1593,73752444949314404689027219),(1595,287231409033736142291944603668),(1596,9445881522748665798861),(1598,711616023815725079),(1599,1144046262788169902),(1600,633902378470266619079974944941),(1601,139104396001444),(1603,115465033918161135172050969),(1606,9445746394416597434527),(1607,126458804101254),(1609,972877036053012613),(1611,1085491219751534728),(1613,1148550411634622662),(1614,134156258173124),(1615,77380587633871626241040558),(1616,1153054009718317232),(1617,100617461989524),(1618,130870499888153826834022420),(1621,4686035998005518393373),(1622,37782510954692559136620573),(1623,123709689569415),(1624,1071983718196265132),(1625,2576153251072795848445747727147028),(1626,950343643813716100),(1627,7969714103204348756103),(1628,14093884491596093440062),(1629,120960574963860),(1630,12617996332616766644255),(1631,135255433486471),(1632,972865490711117959),(1634,16577495204),(1636,139104395894965),(1637,9445872513900345000109),(1638,1099010815397634221),(1640,12986944724889504325663),(1642,14093884498192559169598),(1644,120960776315028),(1645,1022438075987951764),(1646,12986944727638283100177),(1647,117108995047510),(1649,1144046262251085998),(1650,9297875169613139968124),(1651,123709823819924),(1652,7969952790685863182469),(1653,9445872506202488479932),(1654,1153054011597529264),(1655,8523849784),(1656,981897982156111924),(1658,64878971117593),(1659,99517614891174),(1662,15503769783),(1663,314474553264276597673174933536),(1664,9224480056519031406770),(1666,711647912471830561),(1667,11437508280944943357974),(1670,84628386334138555909193748),(1672,981897982155882520),(1673,9408979012006815711391),(1674,104465886863495),(1676,5704704025),(1677,9445881516150320775343),(1678,124825059254943575884357657),(1680,7919296565),(1681,8302007727800557535380),(1682,54709649410832983379918876),(1683,1153060609606779068),(1684,117108727029908),(1685,604171565363247490315808981016),(1686,8389058613),(1687,63777513414681),(1688,96717644530285399425548319),(1689,292183169117068167445876023318),(1690,29319845718422571293335581),(1691,95118897062021),(1692,132504104517796),(1693,3691421721),(1694,9408978994412616089624),(1695,12986944727638752878617),(1696,8389066807),(1697,8389058585),(1698,7919525944),(1699,7785160759),(1700,1148557009375207605),(1703,309521886338924840860489351197),(1704,8389140535),(1706,1112488625374019720),(1707,1107991623487602863),(1708,16376455301),(1709,1107989974220185766),(1711,140203236540623),(1713,15839436964),(1715,12617949332),(1716,1153054011731607697),(1717,1107986125593714823),(1718,93091900089111838659616788),(1719,5829855727764107403288),(1721,117110136373401),(1722,1022421581635739802),(1723,12147916947),(1726,72846082459332233862955144),(1730,102763306875732796166021140),(1731,139104396042421),(1733,1098994319703179412),(1734,87971199107220),(1735,869282149525799060),(1737,11812520069),(1738,139103388999853),(1740,14295916708),(1741,17047535735),(1742,8744747577974843482260),(1743,8302007711304795758728),(1744,15503892644),(1745,15503892661),(1746,1135039063399112840),(1747,12953542837),(1748,9371815272693489451036),(1750,123707340349593),(1751,15973802167),(1752,855784545655709849),(1753,12987070831177568526368),(1754,981897982156128310),(1755,1135026966690889852),(1756,1108020211259728038),(1757,1148544911525994677),(1758,14020097521899197530172),(1760,11812519973),(1761,9408924967160811864245),(1762,96718234826099057001693229),(1763,9445602261084499337369),(1764,69826773442585),(1765,1108020211259728022),(1766,129755728085129),(1767,12986944728738130272273),(1768,9445818439364641030303),(1769,54709501715266711761174552),(1770,1157565304919687264),(1771,1148541612991094944),(1772,9445881516150924640365),(1773,869298644213735591),(1774,1153061705292685465),(1775,134156593676461),(1776,16174842029),(1780,8264848494286016135264),(1783,11812577416),(1784,7121289985949527384200),(1785,12953493681),(1788,11141185669),(1791,8892123365033083240584),(1792,123707206115481),(1793,132506252263577),(1794,5756032705080064180249),(1795,7969817689294313283720),(1797,810733705034899477),(1798,100065759207481),(1799,1148541612991094941),(1800,16174596241),(1801,47834460594201),(1802,123705327009940),(1803,16174760113),(1807,12617965749),(1808,105015642783903),(1810,5608377720134768689176),(1811,75566903486297736943493277),(1812,77380661420849021262028934),(1815,9408843892471847182400),(1816,981897982155915292),(1817,9445872513898734067886),(1818,6678405983748827086872),(1820,123705729687702),(1823,106115691372716),(1824,12544348967910376710169),(1825,62870599701049876713406600),(1826,127005875413142),(1827,127006882062515),(1828,1144046262251085974),(1829,7305734892194133737574),(1830,127006345191602),(1831,633898146381262184739895804097),(1832,75564874335436931207626906),(1833,106115355672712),(1834,12953493640),(1835,720663361822556295),(1836,1153027620096696477),(1839,1085473625350406279),(1840,1013410532210974855),(1841,8264965591174996852832),(1842,1040437629278322841),(1843,824253300950163609),(1844,100617059295382),(1846,76473450434699699634307231),(1847,8301926651458902425664),(1848,8301917644259647684672),(1855,106115557105821),(1856,1153027619761135769),(1857,8302007711304795758740),(1859,1135039057425924229),(1860,77075994693949071583117448),(1861,1107991623890297013),(1862,7822243731756700311687),(1863,16980394157),(1864,292183169117068167448157741078),(1865,132502896312455),(1866,1139548160853287132),(1869,9371635120460983730302),(1870,815247201072816281),(1871,118761215557701),(1872,15503491207),(1873,1098981675319541908),(1876,1013431426018943123),(1877,1153045212618481821),(1880,16174915748),(1881,9076883578784056819884),(1883,1035946674705465478),(1885,1933445),(1886,2023557),(1887,1035927981732978822),(1888,9297983259302731743356),(1890,130857387409591),(1895,9445602257236074406041),(1896,1157531219388473479),(1903,69520909356178135445659793),(1906,9371648620261259255829),(1909,15827743311141397766173),(1911,9445881522749001294014),(1913,62870636653088118829883534),(1921,29319661241974634808860701)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2601230 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5943d0815112ad 0x54603e811f0006 0x5964668a391169 0x1f408f800302a2) (w 0x1f6354807d1882 0x52c450415189fe 0x1b7c0a8876f0a76 0x1c6c63c85d70e02)) (q (w 0x145e52688348297 0x61c03e86a90296 0x293445a414b8d52 0x93c233807d0d52) (w 0x22820a5c14b030f 0x22fc2b48105010e 0x1f45fb8151114e 0x1aa428b40878bae))) (q (q (w 0x52c03e8087020b 0x19d47774087830e 0x37842dc8cf10a7e 0x16cc20385510a76) (w 0x31e40a889930ede 0x1b7c38086d10e36 0x18a403e83c30d32 0x61e30387868297)) (q (w 0x52c0a888a7117e 0x52e043807d17ee 0x175c0a58a4d1175 0x21c08f800302ca) (w 0x332403ec6a900fa 0x2f607280bc810f 0x8541b78ba91531 0x5462eb88e90297)))) (q (q (q (w 0x52e0a8814b11c5 0x21c03e81519b46 0xcb43548b8682cb 0xd4110424f81fe) (w 0x341c18584fb071e 0x259c3c186590cae 0x175c42540358112 0x2ac42c94221908a)) (q (w 0xe3e3ab87cf1a1a 0x145e07f832d0862 0x22432c865713a9 0x1aa43ab878312ce) (w 0x1bbc17d45f7865a 0x25440b7c0bb02de 0x22242fb85691a1a 0x175c28b85610ad6))) (q (q (w 0x101c66285bd0d32 0x88407f86810d06 0x145e10a8a99161a 0x93e07f824f071d) (w 0xcb435480350ead 0x34340b78940806b 0x15ac44180350ad2 0x145c12785610ace)) (q (w 0x1a04586822101fe 0x2a642de8cc50d06 0x368410a8699080e 0x368c4ab4035842a) (w 0x1f40438165006a 0x1ca4265828a806b 0x12ac612407d857e 0x228403e825f0df6))))) (q (q (q (q (w 0x2f7203ec4070a0a 0x1ca40b18af70982 0x1a0403e883902b2 0x17bc34c84070b72) (w 0x1304409407d835a 0x21e394816315ee 0x207416084c11dbd 0x744203808710ee)) (q (w 0x17bc03e81c70376 0x20ba03ec035035a 0x2f441c81591ade 0x119c0f240878eb6) (w 0x1f401a8087017b 0x47c6c38002810f 0x12b2001c07d010e 0x7540e681050e12))) (q (q (w 0x3324001803503a6 0x108c36c800e8007 0x228437d843d0912 0x101c34c850500d2) (w 0x52c51c87a080fb 0x2f2043c00312ae 0x21e001808702a2 0x119c05ec07d0441)) (q (w 0xc01a808703a6 0x4146d181e4820b 0xc04381d3017a 0x22142934003806a) (w 0xd63948e3f0636 0xd44548b851071 0x2a542dc86750d06 0x1f42f784071bc2)))) (q (q (q (w 0xd600186a90d32 0x361c2dc8b3f03c9 0x21e2f785b107ce 0xd60018699006a) (w 0xff2082c00b07f5 0x14ec2c58011001e 0x1c6c4bb89ed18f2 0x22fa0a5c5ef0d32)) (q (w 0x13f45244151949a 0x20d41d988731c42 0x52c354815109fe 0x1f475d8de10b72) (w 0xd40018699080e 0x88c12040358bde 0xd9c5568e170297 0xc01a82151c3e))) (q (q (w 0x5467338200806b 0xc34c80870069 0x23a42eb88e2806b 0x101c54a810c810f) (w 0xd400186a9017a 0x29a41cf8c1a8007 0x119c10a81e4806b 0xe00180bd9b42)) (q (w 0x344a086c5050c41 0x1fa20acc71d077a 0xec21b4165899e 0x2834427416f8882) (w 0x2f841eb87a2849f 0x4a212fc6850cee 0x1ff21c7c0ff065e 0x34c74d43bd81da)))))) (q (q (q (q (q (w 0x2a256cb77028a 0x20ca265c4ab096a 0x31c42a644fd9b32 0x17bc50882bf02c6) (w 0x2934459416391c2 0x58c2038945042a 0xc35485d71266 0x145e657844082c7)) (q (w 0x134410b876b0fda 0x101c41984fd0df6 0x150c3aa85d70a02 0x15c28b416382c6) (w 0x1bec26882170fee 0x1404203883309fa 0xc0b1892d0a86 0x58e15e8b248007))) (q (q (w 0x356a12cc39304b1 0xa27ec22b0d7a 0x7544094003817a 0x15dc0b840bd839a) (w 0xaa416e823e82e3 0x7ac03882131d3a 0x2d541f142a980c6 0x145e1a989a885bb)) (q (w 0x1b0a2a6c05f19d1 0x1845b3458b8d12 0x181e3538b848bef 0x145a310ce8b1c3d) (w 0x2e1228bc1b9072e 0xd6c55b46498d4a 0x88c15f82dc8cb3 0x19b62c0866c85bb)))) (q (q (q (w 0x389a344c72d1ba1 0xd7c15d46d98cd6 0x46e5dc89a50236 0x2bc19f817902c1) (w 0x14dc419435f8332 0x109452346fb899e 0x175c30089151962 0x22bc3f383670c72)) (q (w 0x1b0c1e9868f0f2e 0x127c37c8ccb0696 0x162c37a85eb1232 0xcdc25e89190546) (w 0xc41f88dd1046 0x14dc36986a90002 0x18e62eb89148b17 0x78c0f3858b1221))) (q (q (w 0x16942d481ad03d2 0x230c42047098a6e 0x2d5c49547558d1a 0x237c3aa86a30d4a) (w 0x6b40f1858b0edf 0x16940f386fb0e12 0x14dc2d481e90336 0x1a943aa47878da6)) (q (w 0x147446f81591256 0x78c2c586d30f0e 0x1bec38481ad03d2 0x14dc2d285a903ce) (w 0x14740cd876e82b3 0x1bec38481590cde 0x7a40f181e70b16 0x16a40d685a50da6))))) (q (q (q (q (w 0x43aa41598a6e 0x24ac1be89208337 0x349c35386a5182a 0x16a436981fd0336) (w 0x169425f800102b2 0xdfa0cdc3c30a6e 0x332c19f81610ba6 0xdf61e186690df2)) (q (w 0x1a1c1bf85b51759 0x1b4c37c86f51996 0xdfc0bb816105a2 0x1b4c37c8ccb067e) (w 0x1b4c1be86970a32 0x5860f783c30a6e 0x23242eb8ce31241 0x22c449580c909aa))) (q (q (w 0x95419d83671626 0xd2c00089270d1a 0xdf4586837e86fb 0x19dc33786f91996) (w 0x249c15181610a3a 0xf0c0cd81ef10c2 0x40ac85a90da6 0x58629b85a5097a)) (q (w 0x66e29b8a5d0b51 0xf5c5898bf31255 0xdf619a868d0002 0x23221bfc6d31a4d) (w 0x31442f1892b12d2 0x14741af85d71242 0xdcc5f0837d0cee 0x249c50f88b106fe)))) (q (q (q (w 0x1b4c46f887f1082 0x56429b85a9035a 0xca441b437d8002 0xcbc453437f866a) (w 0xdf228cc37f106a 0x12f400081610336 0x12fc41285370b4a 0x58600085370b4a)) (q (w 0x66e46e800311bd 0x7f20bbc33f02ed 0xb1c488437d9c2a 0x287c049883f115e) (w 0xd7c0bc817706fa 0x1bec0ac85a90a3a 0x1be42d28161097e 0x24720bbc6d30a6e))) (q (q (w 0xf5c4578b13035e 0x21f442f81fd143e 0x270a0bcc83f0696 0x7d451a88af0dee) (w 0x5e6354883f02f2 0x231c63f8daf1229 0x14fc1e48b130bae 0x217c48c88af020e)) (q (w 0x7bc52d82a3161a 0x19dc48881790126 0x1b4c37c8ccb02ee 0x21f441185a90b1e) (w 0x12fc37d891902b2 0x58429b85a5097a 0x3a5448c40938d2e 0x79448841078bae))))))) (q (q (q (q (q (q (w 0x14dc51a8107122a 0x56604985010da6 0x24c0b0c5011221 0x70c4a6882282ef) (w 0x22ba0bcc83f035a 0x1aa4001883f170a 0x19dc28e417782ee 0x88c528831b0332)) (q (w 0x1e420ccc2cd1c42 0xe4c1e681af84b2 0x41c48a41fd866e 0x7f448e8c1f020f) (w 0x66446341fd8006 0x2ab41bc834b03fa 0x1b7c62186f90006 0x41a0ccc6d30a6e))) (q (q (w 0xc1d9891d18a2 0x16ac4a6858a820f 0x5e4083887d0332 0xc41f885f155a) (w 0x1be40c9819b02b2 0x14dc36f81771886 0x141c04981610da6 0xcbc46041078126)) (q (w 0x6e440a4159866e 0x6dc40e4161839e 0xc8a0b0c16110ee 0x44584177808e) (w 0xcd44204179915e 0x6663348db88327 0x1eca0cdc57b1815 0x10e20dbc0030002)))) (q (q (q (w 0x27f41f141fd8922 0x18e401681e484b3 0xc395848d1232 0x304412f8832805b) (w 0x96212fc72b0a86 0x1be42fe86d51c7e 0x150c395825f19d6 0xb601689110d32)) (q (w 0x9661eb8a5117c1 0x24ac35281931385 0x448688b111a2 0x3704170425f805a) (w 0xcd409487591482 0x2f8412c822301ea 0x22c412f834b07ba 0x21840d680c3121a))) (q (q (w 0x1cac4208eab1822 0x24aa016c02d0002 0x7ec162425f8d4a 0x462a402d805a) (w 0x195437542c59156 0x14f40b242e18dce 0xd7e032881882cb 0xdf649880470fd5)) (q (w 0xf26208854109d1 0x1046338868508d9 0x5fe0bf833f0709 0x10e64648001118d) (w 0x1e42083c57d020d 0x29c08b446d98ba 0x14fe0f48688891b 0x2b5a010c0211555))))) (q (q (q (q (w 0x8ac1228ae300ba 0xc489458b88e6 0x37c0a845a58002 0x50c10883d9012e) (w 0x28a45718b11054a 0x10f475b8047008a 0x1a420384671142 0x16a63e08ea282a3)) (q (w 0x5e6458800302f1 0x1332344c3530795 0x119429946d58bde 0x1b9e1c988ee8a67) (w 0x1b3a375c68d162d 0xca44c043998732 0x1be62a284ea8d9f 0x17442e582910c49))) (q (q (w 0x20e0418b548df7 0x2a9a384c6a109d1 0x22523aac69f0c52 0xcbc19a87f50c42) (w 0x10f403384c48eb3 0xb1c3fe476f886e 0x392c69087f48f0f 0x31541fc86a90bae)) (q (w 0x1e5e228844b08ae 0x1d520b1c3af02c5 0x31541fb83fd036e 0x2254225845108ae) (w 0x140c37c41b78f2e 0x19c43348d6a8df3 0x9441d683848eab 0x8a411f42518676)))) (q (q (q (w 0x24e38e80928f2f 0x232419988f71161 0x32cc43047a3865a 0x157e17b855f0176) (w 0x157c19d8e171621 0x3884600887f0382 0x28a418f838b1aaa 0x4443aa822900a6)) (q (w 0x24ac488891f059a 0x34407087f08abf 0x21043d3c7a30eab 0x1f9e19988b1066e) (w 0x249c3f4c5d71241 0x1f9c088855f1c8a 0x232419988b10e02 0x1a3419b8841065a))) (q (q (w 0x444535455f9222 0x210407087a28fcf 0x1e8e19988b1066e 0x157c49587e70f4d) (w 0xcb446483371082 0x1fc22afc3331162 0x23da3d3c10b0222 0xccc458855f01ca)) (q (w 0xcdc420832d1192 0x289c0a687968abf 0x7e406887f11452 0x36b43d3885b1c2a) (w 0x374219414d80d2 0x8542b2814c83f3 0x232419988b10786 0x157c19b8841065a)))))) (q (q (q (q (q (w 0x1e9c0688e14829b 0x5343f387a30fe2 0x210446488b10abe 0x53619b832d0666) (w 0x10ce029805d0fe1 0x2bf2028c0510aa5 0x1cf417486630cca 0x3d445242e98d22)) (q (w 0x30045a486611a66 0x157e29786a9111a 0x78439eca4d11d9 0x254a2afc6a90abe) (w 0x1fae00087a38a52 0x262441c1e91919 0x96a247c0a3091e 0x2a9a442c88705a6))) (q (q (w 0x85445f48918a82 0xa5c31248cf866a 0x23463508c72852f 0x23f2256c4ad0281) (w 0x24bc4a948ef8b62 0x233c47cc92b0006 0x29a41698e4c919f 0x2bc0c048fb8456)) (q (w 0x144c0b448fd814e 0x233e467891c82d3 0x254a468c4d111a1 0x151467349059a82) (w 0x169e28085a6920f 0x9247cc8f91239 0x75c4a5402584de 0x60c1c081889213)))) (q (q (q (w 0x84c54588a48703 0xccc19688bf049e 0x233c427891d11f2 0x198c65287d8849f) (w 0x157c5a485930176 0x21bc0d6835b0a5e 0x254c3458459095a 0x36a2331c56b0006)) (q (w 0x2a2c01382030abe 0x254c10585050cc6 0x2e9445f89370006 0x4f401387e08abf) (w 0x7840878db10472 0x157c4468c191456 0x2e9445f832911ae 0x80e01382028abf))) (q (q (w 0x22fa256ca8b0959 0x80c25683290f5e 0x24742af850303f6 0x213c12788ed1256) (w 0x7ec694424f919e 0x254c127892e895b 0x93e48e892b0006 0x157e29781b50b25)) (q (w 0x198e1aa81c907a5 0x1be2276c53d09d9 0x15142d346f981be 0x11042598aaa8b4f) (w 0xfe23d7c40b1d76 0x156a3f0c0270156 0x319a467c44908a6 0x11a467848f98ad2))))) (q (q (q (q (w 0x348a486c50f0916 0x36c09f440d881a 0x34743e78d3e921f 0x24ee14a825a922f) (w 0x16ba4a1c00701dd 0x9d449d41f383e6 0x24ee19d86510c9e 0xafc1f483eb097a)) (q (w 0x31840b6494b8f42 0x25b437186e10696 0x176440788090eca 0x33b45d985eb0c02) (w 0x15dc07e87a1057e 0x7a441a885510e6 0x1b1c4a581fb03ea 0x5b60bc88bd0d16))) (q (q (w 0x5b60b6872d0f41 0x824a5c2bd1585 0x85c2dd85bf08de 0x164429488ae8043) (w 0x1a442648c76929b 0x2d142d649618a52 0x7b46078ece92d3 0x25f625a8ca092f3)) (q (w 0x5e1578be1002d 0xf2634e83c919e1 0x1b9a2f8c5f11939 0x12f43d046e7865a) (w 0x136c26488b09303 0x165c3e889c70d16 0x22cc457849f0a3e 0x1dba4c2c179117a)))) (q (q (q (w 0xffc45f86bb08c2 0x13642b4841310e6 0x13244af84fb12f6 0x261409088b10a12) (w 0x1b0c19786f7114e 0x1f443e789c712ce 0x243428f849f0b2e 0x22cc45e85590d16)) (q (w 0x11a42aa8453115e 0x69a090c83502f2 0xaf41d383e10106 0x1b0c41a832f114e) (w 0x74c45481bb10e6 0x6b441a81d11032 0x11a42aa85130242 0x22f4345890d0ab2))) (q (q (w 0x22c2041c8b302f2 0x20e04181218d52 0xd0c311863d1d75 0x10d467e87a11bc2) (w 0x13120d3c42b085e 0x11cc1e38ad71a6e 0x33f42108c0d0456 0x102c75b442f88d2)) (q (w 0x1e840348343000e 0x69e48681a7085e 0x257c00c80330149 0x259c26d84d909ea) (w 0x16443e887cf138e 0x22c4052c4c90ad2 0x127c0d388bf085f 0x5e445e868b0a3e)))))))) (q (q (q (q (q (q (q (w 0x48408f816b1166 0x147c24f842e834f 0x5ac45988bd0d16 0x15640418121023e) (w 0x3772090c8af02f2 0x351c454842f8e46 0x6dc5aa870a88c3 0x85c1138e650746)) (q (w 0xaf412482470422 0x22a2239c27d00ce 0x1e8423984fb9a8e 0x22fc23088bb098a) (w 0x20c0d388a70242 0x156422985110a26 0x22f434584690aaa 0x2ff2041c8af02f2))) (q (q (w 0x1a442d8bf70f5e 0x1a2c25e8af30d86 0x1aa404185a10b3a 0x22c40bc88bd115e) (w 0x36bc47f83e88243 0xe3c453819b07b6 0x70c72087bf0ebe 0x69e42a88351c16)) (q (w 0x1ebc1e080f308fd 0x144429c81a700d2 0x22a425484bd19e2 0x22f423488b10242) (w 0x16742cf88af02f2 0x12fc40c89810b42 0x12a467840838106 0x48604184690a6a)))) (q (q (q (w 0x101c34e85b1154d 0xcbc6d788a6834f 0x119c2dc88350c7a 0x1186203869d0b62) (w 0x13bc21e80d30ee5 0x133c26b899f00d2 0x69c23086c288e7 0x22f434586a908d2)) (q (w 0x118604188b102f2 0x29222acc6bb18b5 0x17142dc877b01ea 0x15a42ee898d0bd6) (w 0x378471f8559117e 0x1f3c4c387d112da 0x11c21e459d8b2e 0x267c03484730516))) (q (q (w 0x1674453832f106a 0x1b0c34e840709ae 0x22c4459868b0d52 0x10644cf815088e7) (w 0x1b0c23988a917ee 0x1e8426088190396 0x14f442a8461116a 0x1a2c486851f093e)) (q (w 0x5e445e86a909ae 0x20c45881211166 0x12ac0d387a08243 0x11a4041812119e2) (w 0x9941e3408382f2 0x4b445f8121848e 0x149a230c2ad0456 0x5a239c72917c2))))) (q (q (q (q (w 0x641f740178e52 0x167602f8cb487df 0x35a22cfc0d31129 0x3b1445345a18982) (w 0x33bc300838b065e 0x1f3c4c385d912b6 0x16c61345d98d4a 0xafc40f8b5480b7)) (q (w 0x296442d470b80a6 0x1dbe02183c31166 0x3b3c15f85d71175 0x1dee28280f28ee7) (w 0x4f4003800d02d6 0x207e3bb804300a6 0x22fc486cb8b10e5 0x1e8415f87231be2))) (q (q (w 0x275c0bc88bd1162 0x21540f68b55027a 0x8b4021822500a6 0x1e824adc229114e) (w 0x261c43388bf0e46 0x15ac2c987cf12ce 0x5e445e852f1162 0x207c0d681e110e6)) (q (w 0x8b411488a70ede 0x285c3d0481f92b6 0x1e2c1a5830f0716 0x199433087d9156e) (w 0x1a2c2978d330b26 0x5e42b58103117a 0x8b410f81b51162 0x1dbc11488a70d56)))) (q (q (q (w 0x1dec4cb4665903e 0x1c00681e11cae 0x21ca3b7c04300a6 0x19960b5876f0cca) (w 0x207c332877310a9 0x1996112822d116a 0x1dbe45789d71a51 0x19940298a8d0f41)) (q (w 0x22c425280a48ee7 0x14a440c88bf1806 0xaf413e88bb11de 0x29b45468421117a) (w 0x14c332811f02f2 0x7b43b7868d0ee6 0x283c48640a590aa 0x216c3b788bd114e))) (q (q (w 0x22fc45881791cc2 0x7b405288b306e2 0x21ca052c00710aa 0x180445388b3111e) (w 0x22fc264847f1cae 0x22bc07985cf1202 0x22c4233842104fa 0x91c15f87a10b62)) (q (w 0x19940298007001a 0x1e823b9c0a502d6 0x14c12382bf04fa 0x18ac45d477b8cca) (w 0x1b1c15f8973136e 0x22f4123868b0a5e 0x22fc2b786a502f2 0x29640f088730ef6)))))) (q (q (q (q (q (w 0x19940528773035a 0x173a052c3c300a6 0x1c8c31346258c4a 0x32ea315c64b0ca2) (w 0x37e2332c4d101ae 0x199444a877380c2 0x1af465f84608ef7 0x43437b883488c3)) (q (w 0x1e8402b8407151a 0x4363bd88b108c2 0x107e02b841f0835 0x192c6438615117d) (w 0x1e842f585c5057e 0x19844778973116a 0x1bfc2b5897b0826 0x1a2c37b81db10e6))) (q (q (w 0x20d2230c6a9035a 0x33c445884611142 0x147c041854f0a7a 0x259c4c386c3021a) (w 0x22c4354868b0f9e 0x25ec69f84c9115e 0x14a433288ae821b 0x2254458810d0a3e)) (q (w 0x4360bc88bd0ee6 0x2a341ec88fb0f41 0x22cc0868057048e 0x4360ed887303ea) (w 0xf6629484c912f5 0x16e428f85eb12e5 0xf6445784071976 0x15bc44380a71162)))) (q (q (q (w 0x19cc335867d0d8a 0x1c8c1a48d75117e 0x96c16a82dd02aa 0x85c10888951c7e) (w 0x2d541148179117a 0x38fc72841558446 0x2a646f0817b0cf6 0x101c26880d71976)) (q (w 0x22c20bdc2d516aa 0x22540bd88af07b2 0xafc0aa824900c2 0x8a4111822b0f42) (w 0x6b40bc88bd021a 0x7d445981db10e6 0x1bdc36086bf021b 0x55641a832f114e))) (q (q (w 0x28a0bdc0e317cd 0x258a0fbc1f70586 0x150467842dd81d2 0x192e006894288c3) (w 0x36f235fcb5507c1 0x1c6c63c46c18d16 0x327c14a8aa28ef7 0x188a14ac6d10e26)) (q (w 0x14d4230481f9426 0x22640b1872e88c3 0x14bc349865882c7 0x7ac03d46598d8e) (w 0xf4204ec09d0142 0x15720f5c3930656 0x112422988170f62 0xf4625e843f0846))))) (q (q (q (q (w 0xa4124863f0b79 0x112610988f7003a 0x1eca229c9f50799 0xa222aec1110216) (w 0x3852144c33b04ce 0x14231fc0451696 0x1aa412f44b7896e 0x2104060886084bf)) (q (w 0x219e0e68d4e902f 0x3de07b80f90719 0x3e635e84210465 0x1ed2119c4d30db5) (w 0x2cc5e6438d8676 0x2b634f80ad071a 0xd041a28b930f69 0x16c435e80ad0d0e))) (q (q (w 0x217a056c69f059a 0xbd21a0c8dd06aa 0x96c10d85bb04ea 0x1a7c16685b10462) (w 0x29c18f4345815a 0xe3635e8345059a 0x86c2dd827505f5 0x2f1412d421b8d3e)) (q (w 0xd142e6838d0436 0xb342d886bd015a 0x2b5c2d880f8815b 0x2b62d885e1015a) (w 0x1fb210dc69f1999 0x15f43664345836e 0x1f043c0438d82a6 0x2142366c69f1c7e)))) (q (q (q (w 0x4445db46db8372 0x2c2c5fa83be8f03 0x39c1a243bf859a 0x442047b581aa) (w 0x6f444047ed907e 0x324414488f904e 0x390442a43898712 0x20a645e88af106a)) (q (w 0x13bc274853d0c95 0x95436e44ef899e 0xfd416546dd96c2 0x1f7c3b8873907e6) (w 0x18c423282610c1a 0x251c243850b04fe 0x1c141e58ae10eda 0x261c3c9880317e2))) (q (q (w 0x1a943bc8a410e96 0xccc363868b0dbe 0xb4c51f426186a6 0x2a1418c827f848e) (w 0xef2165c58b00d2 0x14142a643bd81b2 0xfe41fb843c8797 0xb2e11582ca87e7)) (q (w 0x7140f5829b0bc9 0x39b452188aa83d7 0x217c1ca837b03ba 0x6bc43e81eb020e) (w 0x1c9c00080030766 0x67a0d7c11f03ca 0x67e08f81e50e4e 0x2eec2bd85f50de9))))))) (q (q (q (q (q (q (w 0x1b4435c85c70e1e 0x67c46e81af123a 0x47c0f280c71886 0x1c9c00180010dbe) (w 0xbdc16881b6818f 0x67e179869f043a 0x276a0d7c69d1a01 0x179a0dbccd5050a)) (q (w 0x150c5dd41eb8e46 0x24e2bd8092843b 0xef216ec0eb05b9 0x141c4e543b381ca) (w 0xcf634b833c877b 0x212186c36b0619 0x1adc080408583ce 0xfd639686108203))) (q (q (w 0x2de2232c69d0909 0x1b5c0cd448581da 0x121e34986ca8337 0x1b321ccc6b10731) (w 0x1a44292450b874a 0x149e39485268a4b 0x61a193c54b064d 0x1abc0b841878656)) (q (w 0x1536144893a82e3 0xd5a1c4c35b0711 0x119c03e43578d36 0x46e396811a80fb) (w 0x53a190c1bb0641 0x14140a8414f83b2 0x7662b5891682a3 0x1eba28bc6930a2d)))) (q (q (q (w 0x6c403745e780c2 0x175635785d480df 0x24ac4648a1d11bd 0x1a4283843e8beb) (w 0x1846248848b0c1b 0x3d471a80571465 0x20c408e8bd511ee 0x13243088419109e)) (q (w 0x12642488581066e 0x183441b44998afe 0x124419683370932 0x183442644998916) (w 0x4248848b0932 0x381c066448b866e 0x7bc42d449980d2 0x4745ea885501ea))) (q (q (w 0x184600088bd0992 0x110224cc2110931 0x15ec67884b3080a 0x1a44398611117e) (w 0xccc2458dad0a0e 0x15941e883448d97 0x141c03485d3015a 0x115a366c7e71c02)) (q (w 0x174c2b2821515c6 0x36b436586cd0b1a 0x15d22c6c0010916 0x141c0f18e391926) (w 0x13d43dc87c28aeb 0x28f4220841307fe 0x235c2bd8db50966 0x14c42ba88751312))))) (q (q (q (q (w 0x229c7008be910ae 0x1a4283858d11aa 0x132434680010d52 0x122c2b08333065a) (w 0x2c0c02b8e9289eb 0x23dc70f858d9c6a 0x20bc07a8e450442 0x2134264811d17aa)) (q (w 0x3ac411046cb8002 0x1b3668880ad042a 0xcdc365884f0af6 0x13d470684190916) (w 0x20c42be86cc8d97 0x106424583370d96 0xfca245c4f51c1a 0x9f613e83f39ab2))) (q (q (w 0x9f411a8a2712ad 0x8541228249050e 0x141c03485d30d3e 0x215c43a811d11ae) (w 0x23544538e010aea 0x4760008333065a 0x174c10a8ae307f1 0x16641a1427d8aca)) (q (w 0x13d603487a1117e 0x9f45718e030689 0x9f62b285d3042a 0x22fc27a84990b15) (w 0x36b413e88730c22 0x4761998507023a 0x23c424cc5f314f5 0x163441744f58e42)))) (q (q (q (w 0x12f427a884f16b2 0x387c05d82210696 0xb3419b88f7015a 0x4744268e0d0832) (w 0x1a3400083370916 0x1cb45d9411d8992 0x1ffc14882210917 0x369c4fe836b0f82)) (q (w 0x13d401c8d2a89eb 0x8544fe82410492 0x47441c8da70d3e 0x2e3c05587588aeb) (w 0x1a7c17982f50d92 0xa4424589568b1b 0xdac3e087ff0446 0x90412480390b1a))) (q (q (w 0x8541978da713fa 0x14c43f98e408523 0xaac0a5436b8d1a 0x21c1a5836b160a) (w 0x56436380ad1c3e 0xa4410a800111d6 0x27f467b436b823a 0x8ac27e839f1c7e)) (q (w 0x1c5c5508bfe8917 0xdac2ba458d8aee 0x19ec6f0862286d7 0x2f0c2f080290892) (w 0x45427e87cd010e 0x160c1dd89c50226 0x123447b4449859a 0xb34512831b0452)))))) (q (q (q (q (q (w 0x99c70f44fd8d76 0x1c842f98cec8aeb 0x15d41208b3d010e 0x112427e8a53041a) (w 0x20e40ac88ed065e 0x235c197884e8893 0xb4434f830c89fb 0x29dc5c782f301e2)) (q (w 0x375c1d183d7041a 0x112428584fd1c1e 0xf5e26b811d06d6 0x85438986c515f1) (w 0x8842d886b90d3e 0x15d644f85611b86 0x359c4fe84f50481 0x15d405d82151b4e))) (q (q (w 0x20dc41781030a62 0xb6c2c78e251ba6 0x13f43928e0f07ae 0xa4408e836b0892) (w 0xf5e08e836b0892 0x188414886bb109d 0x4741b5844907ae 0x125c2028d108523)) (q (w 0x1b1438887130b7a 0x82c17086e50bd6 0xd6c52a82e91002 0xea435d8b4d0a62) (w 0xdfc0cd8e0b105e 0x213c41a872506e2 0x13243468001109a 0x3284678436b8522)))) (q (q (q (w 0x1e844c082bf18de 0xc443ee43d78e4a 0xf5c1d4822b1c9a 0x20a40cd87b712ce) (w 0x229c45f83710e4a 0x1aa41b5832f066a 0xc46148800109ae 0x20bc67685eb0f49)) (q (w 0x1b1c39682bf0e76 0x5b419a884d0442 0xc4414884c90002 0x14c41ad87f286d7) (w 0x213441786c717c6 0x321c43943d7866a 0xd2c4b3898717a6 0x21544148b5d0f6e))) (q (q (w 0x3aac1eb8835117a 0x1324346800109ae 0x39321ebc3110522 0xdc1fc844985aa) (w 0x91c6c98e4907b6 0x18041eb8aff0e5a 0x8ac35e89011b5e 0xc44380836b0b62)) (q (w 0x20e2188c2910a32 0x47414883110dee 0x85c45682ca8523 0xf4447643118b16) (w 0x7bc4dd863f0aee 0x26bc0a181450176 0x102c2148bfd0826 0x39c44f38e6f07fe))))) (q (q (q (q (w 0x230418880870c52 0x135c2c788a90652 0xc4608e82910002 0x21a1b5cea107e5) (w 0xa1c1b58235144e 0x1a42838249048a 0x9f42e9869f042a 0x476148811d0622)) (q (w 0x255c12a84a90c49 0x1141948a690c1a 0xd141b880a50eee 0x39541e08bfd01e6) (w 0x141c23f885b0bce 0x4740fd83f500d2 0x299c00084d70522 0x213406288bc823b))) (q (q (w 0xfe40588c1684ab 0x392411583db01f2 0xe02058c5b119fa 0x393213ec4771b3a) (w 0x7ec4e842879c7e 0xce41f742918e5a 0x17c2188c4d909b6 0x15f44294339880a)) (q (w 0x2db44ed436b8a72 0xf465298bea8703 0x9521ebca531335 0x344212ac0bb11ee) (w 0xf421f7c84f18de 0xadc67643d18d76 0x2c1a243f38be6 0x237408e88de8853)))) (q (q (q (w 0x13d63968a0488ef 0xbca27ec40b0b7d 0x1d425b457581c2 0x145606b8514896f) (w 0x248400080031229 0x179e6ef825a8aef 0x179a2f8ca4914a2 0xe222f3c68305a6)) (q (w 0xb4c2f8460d8666 0xc945744611863a 0x17c48746238592 0x18fe06781848c4b) (w 0x2f02362ca73192d 0x14e428e46cb859a 0x14d4419415382a6 0x27f41204535899e))) (q (q (w 0x20b2366c2151b4e 0x1cdc1f0471783a2 0x3b0239bc1ad0376 0xafc0dd888b1b26) (w 0x95239cc2231332 0x9561a388d5023e 0x21b445e836d1c3d 0x299c475852b066a)) (q (w 0x235412a8e1318ee 0x24d42648569068e 0x188212ac68d023a 0x235447588bd0d76) (w 0x299c1978337066a 0x95612a89530e77 0x2d523acc68d17e5 0x20b416187370e72))))))))) (q (q (q (q (q (q (q (q (w 0x21b40e988eb03a2 0xd1c46a8255038e 0x2daa161c11d126a 0xd1c46a82c30e5e) (w 0x71c475886d0e76 0x24d412a81ad03a6 0xf6c47d4255823a 0x1cde05d8b408587)) (q (w 0xb0c46a832917e5 0x254c3468e55117a 0x95442680691736 0x8ac3b980b08587) (w 0xb0c4758d4711aa 0x1f5a058c68d1736 0x15942e9821515c6 0x95442684ff117a))) (q (q (w 0xb0c6a388d48587 0x28e445e42c38d1a 0x95442680691caa 0x2ec47b473991aa) (w 0x2b940da88bd18ee 0x371c445473b8a56 0xafc740886d0e76 0x2c416188eb0e72)) (q (w 0x954426868d0992 0x47449a89530ad2 0x222c39d8bec8163 0x254c2b4868d0992) (w 0x10ea161c11d126a 0x127c0fb8249004a 0x1f4441689ef00c6 0x1bac63b89c70396)))) (q (q (q (w 0x3d41618d8f0176 0x1324595895f0826 0x254c2b486a90d1a 0x2c4398872f057e) (w 0x21b42958255109a 0x252a0fbc11d126a 0x222c4168ce50426 0x6b40da81cb1b1a)) (q (w 0x1bac58c88bd0176 0x259c4e387cf15be 0x132443681f70f86 0x1cc449a89530ad2) (w 0x954426811d0162 0x235419488bc83ef 0x922161c10f08ea 0x1f5c2868475842e))) (q (q (w 0xa2a295ced10216 0xe6c3a0830f043e 0xb0c445852b11aa 0xafc2b48d8d01ea) (w 0x1cc40fb81ed0e5e 0x1e2c12a884d0162 0x1b0c56c880d0f92 0x24d44a986a90d1a)) (q (w 0xca446a42c3823a 0x1f5c45e82470452 0x36c06780dd0a1a 0x1aa434686c30586) (w 0x2c4398872f057e 0x7dc12a884d023a 0x1c2c6f88bec81b7 0x14343eb82470452))))) (q (q (q (q (w 0x3d42138d8d019e 0x7dc0f680db12be 0x2c4398872f057e 0x47449a89530ad2) (w 0x2c612a884d0d52 0x1dd206dc9e911a9 0x36c45e80d10a1a 0x36e12a884d0d1a)) (q (w 0x22f46a38df311d5 0x1a3446a80db1472 0x38406887d681b7 0x99406641f78fce) (w 0x1f5c6098ae31622 0x4d406642c385fe 0x9245cd8eb7056e 0x1c01380290b16))) (q (q (w 0x222a295c50d0586 0x33c4e2886d1e06 0x22f4295810b05aa 0x24d426480db03ee) (w 0x2c412a884d023a 0x7de18088ea81b7 0x8442c58b291735 0x7dc5268c288a57)) (q (w 0x1c0412a86a911d6 0x11d206dc0db0162 0x2e6c28682c3057e 0x14ac06683c70216) (w 0x30242f983a283ef 0xb0e15f872317f2 0x1a472a8a011179 0x7dc46a86a90d1a)))) (q (q (q (w 0x95442680b101b6 0x1b5c2c287128163 0x1b2c0858c1281b7 0x119c5cd41f791aa) (w 0x9564c180b11236 0x246c12a84ad1749 0x1a145b242558162 0x2c4494417b82f6)) (q (w 0x140c37844ad9236 0x954494452b926a 0x24d4295854504ab 0x3164286452b81ca) (w 0x7da286c0e50286 0x7de28686a101ca 0x24a4141851f19b1 0x2e9447580e5065a))) (q (q (w 0x7dc445852b0b1e 0x75c072825483ef 0x12b42828d7303ee 0x7de3378d8a83af) (w 0x195c329856909f1 0xdce1b98c8084ab 0xd2286c0ad1241 0x354445e40358456)) (q (w 0x54420c452b82f2 0x5e445e868b0d86 0x14ac45388b10d52 0x6da295c58f115e) (w 0x47445846538ad2 0x1bae3908ab48d97 0xf52378c2a30cc5 0x2cc418443d58d5e)))))) (q (q (q (q (q (w 0xc2635b878312ce 0x1102207c40f09d5 0x1ce6205870b80c2 0x2b3a39dcebb08d6) (w 0x1d061cb81c10ade 0x2de05b82d90d0d 0x15a41e285c519fd 0x1a2c69742d98d66)) (q (w 0xd40308894878b 0x21cc59d86b39a2a 0x14a4457852f10aa 0x45a3b8c1e5117a) (w 0x1a0c16a83191742 0x62c726822b006a 0x22a435e838b0ee2 0x47c0f288bd078a))) (q (q (w 0x120401783f08eeb 0xbe07e81950dfe 0xbc43983a70ee1 0x1d9454f87d50b2a) (w 0x1c1c407880b101a 0x170c291852d0eea 0x22a42b486c70d4a 0x47c0f288bd078a)) (q (w 0x17642c9402f916e 0x47c0f288bd005e 0x1124359402f8ad2 0xbc0dd8873074e) (w 0x79445e83c51152 0xd72017c8bf023e 0x179a07ec72d03d2 0x1a742d882871432)))) (q (q (q (w 0x33bc37b8d390422 0x79445e822b0d7a 0x22ec08e88af023e 0x2cdc44a41959166) (w 0x33f429a80f90dba 0x1a742d88daf07ce 0x22bc0ca86290d7a 0x79401788b3023a)) (q (w 0xbe458811f117e 0x301a0cac6710bcd 0xbc41a858b042e 0xbe01788350596) (w 0x904096826b1b99 0x8ac67e83c70422 0x66a017c02f025b 0x2bc456941e98e4a))) (q (q (w 0x5e445e426b84b6 0xd0c15b85f6850f 0x3d445f8069019a 0xf6474882d9106a) (w 0x132445985290382 0x22c40bc811d0162 0x1e8401788b50d4e 0xbc3a442cb805e)) (q (w 0x946158c4686bb 0x2040518249089e 0x77c26087c70582 0xb64458402580d2) (w 0x20640ea81950256 0x36b473488b3004a 0xd7445d8179117a 0x21cc01788b5021e))))) (q (q (q (q (w 0x1a9c34684470596 0x22ba012c02f116a 0x106425e80251142 0xbc45a86a70d86) (w 0x28e0bc88bd0d16 0x28c45980250a55 0x167a012c02f0f42 0x1162051c8a50796)) (q (w 0x22a42828add180e 0x14bc4578855004a 0x5e445e851f0a52 0x301c51788948257) (w 0x1e8415f80a500b6 0x6d440c885506be 0x164c24f81ad037e 0x22a4017812b0b22))) (q (q (w 0x32ea095c56b004a 0xdc16e811709a2 0x2d542f88223151a 0x378471f83e106c2) (w 0x22a415f869d080e 0x22bc3d0818b004a 0x22d428f86a707b2 0x34fc2978855005e)) (q (w 0x5e445e812b106a 0x34fc2978855021a 0x22d4353812b106a 0x1a2c01288a9005e) (w 0x7fa086c179117a 0xd0c45f412b82aa 0x92426482170702 0x1a9c0a88069115e)))) (q (q (q (w 0xafc0bc88bd0b1e 0x94454802f116a 0x1304033841a82ab 0x4ac3a688be83bf) (w 0x104c2e281df131a 0x20d41ec86ff115e 0x261c3d0892f02aa 0x22f408687cf12ce)) (q (w 0x22d4353856b02f2 0x163c01288a9005e 0xc72086c8b10316 0x11d2095c999032a) (w 0x55441a42cb80c2 0x1fe40e38967130e 0x215429786e5156e 0x56c626834b16aa))) (q (q (w 0x19a433985f11bbe 0x44c5248999063a 0x15a4165889505aa 0x22ec36382bf1162) (w 0x1a2c51583a70e92 0x21cc0178179117a 0x55601288a9021a 0x7ac06d897d19e1)) (q (w 0xafc45f86bb0e46 0x21cc1d381550f42 0x94454802f021a 0x22bc280807e821b) (w 0x22c408b811d0166 0x4ac18d88790086 0x654165853f07ea 0xfcc71f83e3070e))))))) (q (q (q (q (q (q (w 0xb43968eab057e 0x22fa0aac0251152 0x55435d88b102da 0x22cc01288a9005e) (w 0x9601787a1021a 0x149437086610621 0x7841018a0e805f 0x2a7c4bf830e821b)) (q (w 0xe6c407880b0f16 0x3d4086887312d6 0xa2c0518249043e 0x1464536899f00d2) (w 0x351c45482bf1a82 0x1a2c01288a70d56 0x15a426b8179117a 0x3ada086c8b31162))) (q (q (w 0x135c4cf80a5080e 0x14645f9415580d2 0x22a4345810d02aa 0x229c0bc88bd1aa2) (w 0x119c28c410d804a 0x229c08687a11a82 0x4360bc88bd004a 0x363c15f82cb141d)) (q (w 0x27bc31980bb1176 0x1edc3e785dd09b6 0x1324294868b0ff2 0x20d44548b8b10e6) (w 0x354408688af068e 0x229c4598179117a 0xc0c5f9415b804a 0x229c264856902b6)))) (q (q (q (w 0x22bc363868b004a 0x5e445e88b3021a 0x119c4a6410d9162 0x1f3c45d87a10942) (w 0x229c4598d410a32 0x157c42a415b804a 0xafc3918a2312f2 0x22a428c815b0c52)) (q (w 0x229c3e78d471a82 0x1a2c08688bf004a 0x22cc2b38179117a 0x25c46ec88b482b7) (w 0x14bc23e84150cc2 0x40c42a84f709f2 0xafc3918a2312f2 0x9445386ab0c52))) (q (q (w 0x22f4345810d117e 0x259c459856702f2 0x6430f416d82b6 0x2b9c26d84d9082e) (w 0x1e8423388af0992 0x1a2c2c887d1138e 0x4042218179117a 0x94453815b12ce)) (q (w 0x22cc45d84a10ace 0x275c0f68d288203 0x14a429788af10aa 0x5e445e816d0202) (w 0x9445384fb1166 0x4060bc88bd0d16 0x4040adc5191a81 0x5e445e8025114e))))) (q (q (q (q (w 0x940ad88a68203 0x1dba0adc179117a 0x229c6a888a903da 0x14a42978855004a) (w 0x5e445e88b302b6 0x946a388a682db 0x7ae0bc88bd0d16 0x7ac45487231445)) (q (w 0x18a40ad810d117e 0x17ac5fc81548407 0x19842648973115e 0x10bc42a8d33036a) (w 0x22fc35582bf0e46 0x5e445e868b021a 0x229c081816d02b6 0x22cc101856b004a))) (q (q (w 0x22a45fb828282ab 0x94453820302aa 0x2baa0aac16d1166 0x28c09e88af0176) (w 0x5b40bc88bd0d16 0x1a40f588a9014a 0x2ec3cd40a382b6 0x1a2c45784c909b6)) (q (w 0x5540b68179117a 0x80c0718d288407 0x22a40f080a3141e 0x4f2051c15b03d6) (w 0x6965078895034a 0x23c39d81350351 0x1e6c3b9894b1556 0x357c0d282171d76)))) (q (q (q (w 0x21cc0f083af0b62 0x43445f85610ad6 0x2940aa88b302f2 0x56c03481eb1152) (w 0xb841a58162814b 0x164425286331032 0x271c52a87d11002 0x22cc0bc88bd0146)) (q (w 0x22a40aa88bb02da 0xba051c15b03d6 0x1f3c2c884a30c66 0x1f0c4b389c712da) (w 0x229c23388af197a 0x5e445e868b004a 0x5b40ad81011166 0x28c43981551176))) (q (q (w 0x22c40aa87a1014a 0x28e13b8bb4805f 0xbc052c6cb115d 0x4360f588a88203) (w 0x55630a8bd70c9d 0x434396808308c2 0x12bc0aa415b805e 0x556017810d0e5a)) (q (w 0x226c2018c211505 0x1404375857b19e2 0x1cb40ad8155097a 0x55608688bf005e) (w 0xe8a0adc833005d 0x18542bf871515da 0x19dc0ad808308c2 0xbc086872d02aa)))))) (q (q (q (q (q (w 0x21ca041c101117e 0x4740b888af01fa 0x229c197810d005e 0x3f64588083004a) (w 0x21cc280888308c1 0x1cb408e8171115e 0x229c197802f021a 0x22c404180fd004a)) (q (w 0x2964396879c804b 0xbc2c7810d0786 0x169a012c025106a 0x10da041c58303ba) (w 0xbc25985010806 0x9414386df034e 0x943d0802f014a 0xf242688894814b))) (q (q (w 0x22bc28083e70a6a 0x107421088b1023a 0x943d080a5005e 0x25742b08290804b) (w 0x46c0b9887f1192 0x8b4366402f83f6 0x3843f885d71242 0x5c47340a581a2)) (q (w 0x1b941a584f4802f 0x1b1c017880912da 0x249c00b81d70a62 0x1a3406e8861014a) (w 0x5e0fd80e51222 0x854017c4330491 0x1432052c2bf0ba6 0x2b3a07ecc150d4e)))) (q (q (q (w 0x27941624101888a 0x3152086cb6f0126 0x16bc125846b0126 0x46e2a18a2d0a02) (w 0x12bc38a82890c99 0x151c62a857f0c2a 0x3a542f785b30a6e 0x1ba401241558da2)) (q (w 0x3241ad82ea82b7 0x5b63e0802482c7 0x393a0bccda70049 0x151c62a41a5897a) (w 0xdbc01241a78a6e 0x15ec2bf8c5483d7 0x1f5c06c8d768407 0x121436682490072))) (q (q (w 0xc10a8da713fa 0x9de06c8c488497 0x1c4a10dc5b10435 0xbca143c6b90dae) (w 0xa463508ba909ce 0xb663378677077d 0x1d5a16ec2d71711 0x920cbc6ab032e)) (q (w 0x150420740ad815a 0x4ec09b817a85d7 0xb345ec41378d42 0x2b7c3308ab88277) (w 0x1f444e3869106b6 0x32da0bdc5290b2e 0x4241a2430f80aa 0x225c4a84109861e))))) (q (q (q (q (w 0x14a426d430f90d6 0xa3614682348623 0x52218ec56912c1 0xafc32882f1086a) (w 0xa14019873e8293 0x32c5678359069a 0x23e467f89b5017e 0xc743578aef0d8e)) (q (w 0x14a426486950ad2 0x32e2be8152817f 0x54e00180011231 0xa16493811d1231) (w 0x249c178c329125d 0x118c2f64343929e 0xd0c0a98926868f 0xd6c29889be8687))) (q (q (w 0x249a0b1c68f02c6 0xcbc677434d823a 0xd7e3b58e5486bb 0x249c0a9892f129d) (w 0x47c5598e54870f 0x24ba1a1c343004a 0x253c1a1884b065e 0x341a1a1c92702a6)) (q (w 0xe6c2b786551206 0x3ec19786ab1b92 0xebe0348e5481f7 0x9470f8ddb0d99) (w 0xf1e1a188d3078b 0x2c21e4c2d50689 0x249c0a9856b12c2 0x21ac0d689330192)))) (q (q (q (w 0x54448c43d983da 0xcd41c343d987b2 0xf1c1ec884b070f 0x21aa1ecc34311a6) (w 0x1c043978cab1d02 0x249c0a9894f1266 0x6d4656891887e3 0x2a5c0a3886b0f76)) (q (w 0xaf402d405f80be 0x6fc2c8882b093e 0x259c4da886b0f9e 0x13244af85291a66) (w 0xd1402f85051232 0x253c07a81110216 0x249c0a9856b0d52 0x109c114834480b7))) (q (q (w 0x15ac2648ae510d6 0xa941a2405f924e 0x17c48c85050796 0x16c43487dd05aa) (w 0xe1c42583f112a2 0xf64499834311a6 0x1f0428583e480b7 0x249c0a9872f179e)) (q (w 0x16c1e3405f97a2 0xa943dd814080b7 0x271418741b58a0a 0xa9608782d5019e) (w 0xd1475e8dcb0041 0x361452a8801054a 0x29246c68a2b0176 0x54c4a78933074e)))))))) (q (q (q (q (q (q (w 0x246402f80250d1e 0x43c0f08927036a 0x943e08e1e8043 0x1a9c4cc88d3170a) (w 0xe9c18c822b127a 0x8442588d31112 0x9202fc8d31112 0x1aa4425835f170a)) (q (w 0x8402f8113124e 0xd0c02d888911a6 0xb44ce894e8043 0x16e49388d30d52) (w 0x6d43a9810b0689 0x3984493811d1232 0x29c4d1405f83f6 0x3641a2415386be))) (q (q (w 0x266418c85a90452 0x1a841868e3f02a6 0xb3408e89190a02 0x18472a4153924e) (w 0x16c19a802502a6 0x234c010805f1096 0xafc16540218686 0x17e08e8b5280b7)) (q (w 0x54e35486a71241 0x21020dac25f0d85 0xa9641f81e1823a 0x2472187c41d0905) (w 0x821a1c92b023a 0x33bc1a1405b80b6 0x217a1afc02d095a 0x22aa1c3c861023a)))) (q (q (q (w 0x27cc1e3cc55023a 0x1cb41af83a90336 0xfdc1fc84368337 0x140425e800f0022) (w 0xe401b831886bf 0xa042038c208797 0x12f439682bf1766 0x14d40cd835f0a02)) (q (w 0x16e02d80210336 0x1cb424584070349 0x1074688419b8a02 0x101c29a84371842) (w 0x66c01283350a02 0xafc5d983f5097a 0x14c4488419b8e5a 0x25b409385dd00be))) (q (q (w 0x1c1440788090ebe 0x2ec1a1838b0d8e 0xbcc61b8a170096 0xafc138827514ee) (w 0xb425685eb0a7e 0x6b43968eab070e 0x17e245815302e6 0x1b3434f83170be1)) (q (w 0x17c71f86211b4e 0x66c1528335004a 0xfd45d98ced0c02 0x84396805b057e) (w 0x17e280840c80b7 0x49e490811d1229 0x12f439682bf1941 0x2a4202dc02100b6))))) (q (q (q (q (w 0xcd45c2865f0cb6 0x66e02b8e5e82e7 0x92e494824b0959 0x285a138c1d71099) (w 0x149a13ac3a90e46 0xe94239431786de 0x169448f435f8042 0xf4260808c86df)) (q (w 0xa643278323033a 0x184c11882810d06 0x8201ec6bd0c0a 0x115c162408d8a4e) (w 0x7fc43c86670226 0x15c2f7897d0292 0xf41458e111b26 0x9641118a690c32))) (q (q (w 0x2f841b182af1822 0xb6c02d808d06ea 0xd7c0108729078a 0x236296860a807b) (w 0xa1a0a4c2330021 0x448f419d8af6 0x217c00088608467 0xa061d28bca84b3)) (q (w 0x20ba143c3a906e5 0x15ac297883103b6 0xd7e0d685950b2e 0x18b21b1c1cb0cb1) (w 0x5a40c043738d22 0x60625e86c482d3 0xae21bac86710ad 0x361215cc85f01ce)))) (q (q (q (w 0xf6600080b10d22 0xbea0f9c54b03e5 0x121f2c2d101b2 0x85414840058ac6) (w 0x8ce11989128523 0xb121f8c61b0f31 0x13b2162c5470a86 0x3fc63e43f3899e)) (q (w 0x12a465781048807 0x9a403d440d8966 0x10a2050c0a10136 0x3aa429c8269801e) (w 0x44134440f8a92 0x237400088de84d3 0x4160078104882b 0x87c3b3827b0029))) (q (q (w 0xb5c0a4427b8b86 0x105e25982688293 0x3812151c2a3079d 0x134420643cf838a) (w 0x101c29a88330882 0x259c4c383808837 0x82431343818d5a 0x6b40e8881d0b42)) (q (w 0xdb61b680248413 0x1b3a214c7a90845 0x2e7c012442f8f16 0x142e289aa8887) (w 0x18043be400589ee 0x3ae0758024888b 0x92223c6930e89 0xb4401240dd81ba)))))) (q (q (q (q (w 0x140c07182ea85a3 0xbae18b802481c7 0x5c41978939107d 0x35241ab891d10fa) (w 0x1adc3948d21004a 0x293401243178002 0x179470b883b06ce 0x1aa40c3836f0e4e)) (q (w 0xd5c18b841486af 0x448a85d71232 0xc5c51b81e4862f 0x1ed45c84357823e) (w 0x8b41138259072a 0x18c418281ad038a 0x31c2e78919043e 0x1b9c1b784130c02))) (q (q (w 0x203c6ca824d1126 0x1e243c585b115b2 0xe4c6e48d070cae 0x21f407f8357082a) (w 0x794000832f02e2 0x2b32063c11f062e 0x22ac52180750562 0x130c3938e6d06d6)) (q (w 0x1d60b5839503ce 0x126c03980510f69 0x31c46383b71c42 0x79c28382a51222) (w 0x12c20b8c16b072a 0x1ed40a7424d8976 0x2141c68268829f 0x5c406388c7022a)))) (q (q (q (w 0x12fc28384b7107e 0x2474488814f0102 0x94505837b07be 0x1d40b5839503ce) (w 0x168c083824c829f 0x247426388dc820f 0x79c2d5871d0e56 0x41c0a7816b072a)) (q (w 0x26f45c2883e820f 0x160c48e89110d5e 0x41e2c7814f020e 0xe54336847904d1) (w 0x15f403a81e702d6 0xe540838849020e 0x309203ac16b03ce 0x41e7188db706aa))) (w 0x1a443df880315f5 0x53c3b18174829f 0xddc012414f8a62 0x2e3))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,16980287575),(2,31240913394379708752566668013682274697774899773462),(4,9372085527155850346583),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(10,76775866424604137023193254),(11,68009198611770998157992022),(13,548888),(16,16107708528),(17,8117414157133615939717),(18,1474612),(22,139103321989303),(23,792723704639537238),(26,127006546518152),(30,1144053406526529648),(40,7674566198024459092103),(45,123708011634800),(47,123709353992340),(55,386578382959305066761281567924922548912145),(58,76472860080309007312625748),(62,16980287641),(63,118761551708308),(65,9408852904619977990301),(66,8301967182756440096913),(67,131956831944768),(68,7785340984),(70,2576175538225075449395465035399212),(71,113260906021007),(72,113260906135695),(73,1148557008301678808),(78,4219246330294658315468693994274948),(80,515044717463179285298995593348),(81,130302598029444),(82,1085473625216327766),(86,15503646772),(88,138546787311701),(90,96718751334932021088870425),(91,619044377583625475190301294747),(92,1108018014988288207),(94,702640713217089569),(95,2576175536713696768907899732140064),(99,9335007334242862948377),(101,9224385467181551575197),(102,140200014872726),(109,9445881518898898518175),(110,86321931657268),(113,1013427027905290373),(117,117108525670452),(123,2150098845719631791801134525636612),(124,127008761110663),(125,572010482681241625),(126,12147679318),(128,314472436869256960631353311264),(130,981900731069595794),(131,76170370343991461681528893),(132,72543518890980954831249540),(134,77380661434348274332631200),(140,100066162573463),(141,77380661434348274130878550),(142,15100207189),(144,9408879909722249273480),(145,77078356151939224693342367),(147,126458938425446),(149,9076883557890919948438),(150,17114652855),(151,148569731631237256790002532360),(153,14295441555),(155,7859128211055597133957),(157,959367338091905177),(164,74357940935334443680751763),(165,100617126535332),(166,5771894841),(167,37782068079683264107937804),(168,123159597998233),(169,1884279),(170,9445881522748665897046),(172,105565330546713),(173,1148550409083945012),(174,8302025743848468381855),(176,864777999537676313),(177,4612235504314862706717),(178,1148538315798208669),(179,981889732597473426),(180,4482878044082744748514611005898892),(182,106115557081140),(183,118761216049287),(184,103915459944500),(185,563003283292266521),(187,74356280566225577106915463),(188,12953542708),(189,37782510914157413711216669),(191,9298154414233064145051),(192,77380144799408471955210376),(195,38387195238940657437827097),(199,8264843959344669401113),(200,99517748977797),(201,83568655540277),(202,132503433535662),(203,1265545583910117398),(204,134702926586022),(205,132504104657031),(206,9445881510652964200638),(207,846776245681176689),(210,77380144821931419035533505),(211,1139534415615606870),(215,9224480049370997866674),(218,17046601784),(219,115457101809206639326847023),(235,138550613057660),(236,240188176125227632593824112665),(239,132505446957201),(240,123705259368472),(242,1139537711398584407),(244,1148541614736023735),(245,139101174472756),(248,7121298999746992775313),(249,77380587521266241588404369),(251,116010624778388),(252,8301850071023783952520),(254,67405731983802640153305221),(257,1148541615004549206),(258,9408979023553701093565),(259,63475505413779753958277267),(260,348491351604537386830348116985414032826393),(268,99517413433477),(269,132506654777517),(270,1139534415615606868),(272,131956831617048),(279,855784546259615879),(281,139103255036000),(285,12986944727638753157151),(293,138551418593404),(294,8302016734450324480084),(295,139649050722388),(296,9408974489714014150812),(298,12618144967897949855766),(299,124809201172684),(300,139102449270812),(301,12483674284),(303,2080887),(304,93394205601230858849075253),(305,314474552673922235021151223861),(308,131956026753228),(309,631423173033954123608812273836),(312,138550612819992),(314,1148550409084174519),(315,9298118379386046562428),(317,42207978933214619937091176740145127430),(318,5111761502976050173715964948095124),(319,7047480493306289627272),(320,1040437629077045423),(321,29319845718413225511804959),(322,131956496564336),(323,77380661434358718149353645),(324,12819341489),(325,132504104517785),(326,1035932929870848134),(328,119311307342005),(330,77380661434359821083853020),(331,1144046262788145295),(336,314471832996512338944708681748),(337,792320012706673068033370742801),(338,123709286449176),(340,815237854485684357),(342,15238051037011849781335),(348,7822234720708013490204),(349,132504104681649),(353,140203907670209),(354,1139534415615705294),(355,5838905369),(357,1441925),(360,12013690932),(364,7785390790851347792020),(366,75564874335441878003196051),(368,1711436585126035516),(371,9445872513898264404125),(372,37782326446705681499455508),(373,139104395730996),(374,1107986124788383891),(376,68725315657781),(377,103366241058964),(382,1107989974220185750),(384,5704785975),(385,1022576860345925811727336153143),(386,160950945523586523114898718742),(387,9335137988668292710604),(388,124824800923965350285336598),(390,1098984424098644141),(391,8892371098751481798852),(392,102763306875732796031778836),(396,104465886920854),(398,38388006895679902000087060),(400,29319661219442341544402964),(403,1139544861244399773),(408,520008286142058536432497507166646136660030),(412,134156593717453),(414,16980394189),(416,7822284264151601283133),(417,139653077958782),(418,131951194325124),(419,504463086280081412),(422,131956495745109),(430,69827377422361),(431,7139886074005424758706061074628632),(433,38388006895683748143276049),(436,9335151509363181977757),(438,106115556941876),(439,16980377696),(440,140202833617053),(441,38388006967742993730805780),(442,3691784822940294446786204498665526),(446,140203907670151),(447,100065759141941),(448,124826276911211769093611602),(449,1135012671898681500),(451,123709286481948),(452,562996686424023069),(455,10330568524683647590420),(460,1720444884026351671),(462,972894631594729605),(464,106115691282591),(465,140200686117036),(469,140200551743647),(471,12953493657),(473,959366236432547864),(474,5756068777312087449624),(476,9408699765738161021076),(478,1153045213557809305),(479,74357940782199410422628500),(480,972865490711109768),(482,12953509940),(483,1013429777154556108),(484,1080964527896445060),(485,104465886683271),(487,702640711069343769),(488,9445881516150320717996),(490,115465033918169381509677135),(491,9408947465916823994534),(492,1531277205459083284),(493,1144046262251151543),(498,9002970478057132163219),(499,15503892613),(502,80273342496835),(503,633898145938445729384700559384),(504,9445881510652964102334),(505,9002997515050206601364),(506,132506252222617),(507,108311694327940),(508,109411205955716),(509,116008275722372),(510,124804368744580),(512,140203236188335),(513,86865109786647),(518,1013429777087471762),(519,1080987620459790493),(520,972894631259168916),(522,139102449565760),(523,1080987620258488526),(524,98966247579705),(525,1013430876934676616),(527,117111948697735),(529,126457663250566),(531,720662262310944901),(532,69521425910060839970529434),(535,15975411826677053300758),(536,124825391327875843943227414),(537,84122438541398),(540,139102449483830),(545,103365099290645),(546,1085481871217647725),(547,126035128795207673676472340),(549,112709740839044),(551,569515289445811285570845024392),(552,113809252466820),(553,14130498728526183071776),(554,124825169935409667409109023),(555,120406322233476),(557,1153060604975915181),(558,5192923324204827137583255054090392),(562,120960574963865),(566,11843381719552337100862),(568,117110270763141),(571,123709286776896),(575,123705796796564),(578,14295670917),(579,1711436585125765173),(582,711652314142908550),(583,7637744768020833730696),(588,140753663295661),(595,277330608654923736974124138512),(598,16913170556),(613,132505782591621),(614,139104060498084),(618,314471831225602389870454898708),(624,936862535100989575),(629,990910679573102740),(631,604180935829842289425464361095),(633,9261364524272049627284),(635,1540282755446259734),(638,134155586535557),(639,5839003701),(645,106115691372725),(650,9003002018649833971859),(651,2576175541549805776640902447751193),(653,5838929973),(656,35062427847049946270531604),(665,2211045119104011747347490360803356),(666,15101288661),(678,1153054009718202557),(681,62870046294216368882516103),(683,1148557009375363253),(684,9408924967160811806892),(686,7822243730107432730708),(690,100617461899397),(694,14093884496543895789647),(696,93090424349583742872231965),(698,846776246755074181),(699,16980426854),(708,9408965512753745240223),(710,38388006850642804671242262),(716,132506251894917),(718,116008745582729),(734,15839297700),(736,1108016365720461478),(739,1148557008704381135),(740,77380587498748243787415740),(743,130857387475110),(745,12147957907),(746,1022608294668062850242652594198),(750,1711437685778645084),(751,11437553318590417379350),(752,15168086149),(753,1040437629076996246),(756,63475357754257671850197139),(760,9003096579946545864854),(762,96723437379950968213831728),(767,1135039063399170220),(769,8523284533),(771,6912647193),(772,1139534413736353952),(774,562996687028002845),(776,9076897095078081126550),(785,287221736446443472858439221268),(786,7969714102104837243013),(789,596758434045349691514223460526),(796,126458065199188),(799,66497856775238581778325651),(804,8523259929),(805,810733705035423879),(809,115457101809206639528173615),(812,38388006895683748143300637),(817,96718677547953526690521105),(818,120960574529683),(819,1139543211373142164),(836,96718677547956825762471984),(863,7121298993149788815517),(864,1711437685778645052),(868,135802303979684),(870,12953493670),(871,11437512784544503603222),(874,139104396042404),(876,9039760383413524357277),(877,5829873724570430832665),(886,9408654724793481027741),(888,96718677764131257143500817),(889,116011228913830),(892,1013427027301343385),(893,76775866424604137023455430),(894,9372026984760486445209),(900,8117540287063797563573),(901,118761216049285),(907,9297807599672186118169),(908,77077913330979720920457388),(922,7969808679346279424133),(923,720660062145798165),(924,14497218693),(926,1144019866925056053),(928,38387896309796549945729055),(929,959366236768223379),(931,4612122914324849532953),(933,3547445),(934,1148550409084133536),(935,7121289985950399848601),(936,9445746397716005167311),(937,1013427027099984005),(938,815235655193903190),(940,8523522104),(941,139102516584605),(942,3514649),(943,3547417),(944,3514653),(947,32040297616812779986280454),(948,1085486271345229960),(950,14020088513050138124341),(957,1148557009375371469),(960,1040432131183157383),(961,3383607),(963,5608467797629437927477),(966,140204712665261),(967,1040450274332835975),(970,160950945412874526877777371156),(971,824255499839012999),(975,77075773323998688860176407),(977,9372080965826292457557),(979,824242854582845526),(981,815235655193903188),(982,80273342496875),(983,9298240000769737687173),(984,132506252386440),(985,954843394345042004),(986,1080963426908545158),(990,1098981675453816996),(994,623995531359238162279860240532),(997,93090424349583742737989661),(998,864771401797632064),(1001,103366241001605),(1002,3514721),(1003,1134987379439861884),(1005,15385147560759206117436),(1006,1148524020133838998),(1008,896314743211597958),(1009,1143994578694602878),(1010,7121127828872801714200),(1011,1148518522441375879),(1012,15435964502),(1013,9371513496330056687701),(1014,139102449238040),(1015,14093884498192089227295),(1016,80273342496854),(1018,819735405523927094),(1019,1035908187637710950),(1021,990910679572783237),(1022,684627416702812184),(1026,9335151509363719110844),(1027,1153054011731583152),(1035,702645110525304853),(1039,77078245457959033134047404),(1040,657604719426961424),(1049,123709823819986),(1054,1008886589873487968),(1070,67),(1076,1148524020133937302),(1080,16980025480),(1084,6641530511650326749316),(1085,711649014467035166),(1090,9076667379610174193814),(1091,9076667379610442629270),(1095,8264852992934283845665),(1096,623995533130283243535077122244),(1099,14020097521897922011165),(1102,959366238379032733),(1104,14295892121),(1105,9445881510650816422063),(1110,7084373967159050666048),(1116,1148518522441482390),(1121,64878971199513),(1122,118761551691912),(1127,1135030266232430748),(1128,972894630655205523),(1133,35062427820024499074736153),(1146,887309742174822532),(1147,12282405012),(1148,314474553190431071833931874336),(1150,6936696433976968110220),(1151,1144046262788145329),(1154,1144052852273381431),(1155,123709353599124),(1156,8191345248066774179987),(1157,4686035992508094652447),(1170,1085491218543575193),(1175,8389320760),(1176,140203907670214),(1186,139104395755684),(1188,1148557009375445188),(1194,96716463916146683877253149),(1195,131956831862838),(1196,7919542328),(1200,37782510954693660795731988),(1202,139104396001476),(1203,3383639),(1204,633902377437149884405962490016),(1206,3416445),(1207,309520072655047512638869700640),(1209,309521886338974382107604516896),(1210,130857387319462),(1211,140204713058524),(1212,9445881489758954430617),(1214,140753663271088),(1219,3383679),(1221,7822108621017824526366),(1222,14093884498193632993367),(1223,9002984002601855688837),(1226,8302007698110253547656),(1230,8389574712),(1233,118761551200403),(1235,314474553264218049226603929629),(1236,2535603292888877994092713793224736),(1239,65287639638491247896166430),(1240,9408979022453115945148),(1241,1148557007965921461),(1242,292183169190877664491052728342),(1243,314473646569911886701293961248),(1244,48665057206258985411313694),(1246,119307280056404),(1248,119307280056406),(1249,7919304757),(1250,1148518522240098454),(1251,3416405),(1252,287231409033736142291944996884),(1255,53802807458658622940364824),(1257,292183169190877664491053039648),(1259,689132662241525788),(1260,277332120254920113029286051846),(1262,75565944255605904046964895),(1269,977367990826434590),(1271,12987079838376689066064),(1273,9445881516150522241214),(1275,1085491219751551112),(1276,702645111263600673),(1277,135802303979668),(1278,12953534641),(1279,7822288786995836600404),(1281,972894631258988692),(1283,6715317451105015078933),(1284,9445818456959310102681),(1290,1098981675319402643),(1291,1153054008711561404),(1292,9076883578784056729766),(1296,117112082473108),(1307,139103724642485),(1308,450613),(1311,105015844151461),(1312,3416373),(1315,15503753397),(1316,124807321936022),(1317,64878971199541),(1318,7919378485),(1320,104465886994582),(1321,140200551833772),(1322,3514709),(1323,9297843613625530097688),(1325,7822144650911939199040),(1327,725163659089330240),(1328,725165861937872960),(1329,720660063086346385),(1335,9445872513899069612189),(1336,1144045712428294318),(1338,132502762324104),(1347,689133764974657566),(1348,1139511323186667668),(1350,132504104517768),(1355,972865490979594373),(1356,15168348324),(1357,549702807101422341259813699608),(1358,711652310518341665),(1362,5829855722268025618455),(1363,9298258023415256023236),(1364,15906218120),(1366,139100905971886),(1367,134155922342052),(1371,309521886338924840862301519904),(1372,309521886338924839761984585760),(1373,93091568025198314727579684),(1374,1148518522441425049),(1379,93696104730989123407880230),(1380,93696104744503220824875046),(1381,11437553318590417379366),(1383,314473646569853338256736239648),(1384,1148518522441531542),(1386,38388006895682650443800607),(1387,1040432129035518084),(1389,6715317487940734992405),(1392,14020097521899197399100),(1400,140204578291884),(1402,1153027619291390109),(1404,604183049531168873905681768468),(1409,103915996954781),(1411,14020088509750529646652),(1413,1098977826827509908),(1415,864776896871931929),(1418,9408852908469007302810),(1422,1540314091997552710),(1423,2352987320683521464206593913700372),(1424,2352987320683521356116354364768264),(1425,77078245480485829578571935),(1427,9224227824150620070042),(1434,129359674799147903906914324),(1435,75566940623001156706558099),(1436,9408979022453518598337),(1437,959367336615452819),(1443,93696104744499372399837215),(1448,292188911588520833979833827348),(1450,106115557081245),(1451,77380661420849020926410911),(1453,38388006841633956014825492),(1457,534850246823776878918754173062),(1458,73752444805181622010978437),(1460,824246703007891591),(1464,1017934476562047109),(1469,9297978721614351212598),(1470,959366236432547868),(1474,7919280153),(1476,75564874335441879278280861),(1478,1148544911525994674),(1479,103366240837765),(1482,16913170549),(1483,1013397887357468820),(1486,126458065109075),(1489,7969952822025031950489),(1491,309521886338974379358221385796),(1492,124807187701924),(1494,124806717800596),(1496,13154820244),(1497,1153054011731746992),(1499,1040432131183132807),(1503,114852565098911130903347229),(1508,1107986125795221654),(1509,1040435979809603759),(1512,1148524020133961878),(1517,12544348967910376710164),(1518,711654512695975969),(1519,134156593676493),(1520,139101174472878),(1522,9445881518900173586611),(1529,8523776056),(1535,1540282755446382614),(1536,139648580722783),(1537,17047142519),(1542,140203907670199),(1546,1491063),(1547,1040435979809603750),(1548,869299739899117598),(1551,9408965504507206557855),(1553,7969930302377627287687),(1558,12987070831176964505632),(1559,954868682038345781),(1562,1139516820879220900),(1565,849265253923603832262216835094),(1570,1085476375001964680),(1571,108312969494662),(1578,119860593524822),(1579,9408947493957323702462),(1581,9408947495606255362220),(1586,2393485284176568275008928950255638),(1588,314474553190431071832119705631),(1591,1153061708514320560),(1601,139104396001444),(1607,126458804101254),(1609,972877036053012613),(1611,1085491219751534728),(1613,1148550411634622662),(1614,134156258173124),(1617,100617461989524),(1623,123709689569415),(1628,14093884491596093440062),(1629,120960574963860),(1632,972865490711117959),(1634,16577495204),(1640,12986944724889504325663),(1642,14093884498192559169598),(1645,1022438075987951764),(1646,12986944727638283100177),(1647,117108995047510),(1649,1144046262251085998),(1651,123709823819924),(1655,8523849784),(1658,64878971117593),(1662,15503769783),(1666,711647912471830561),(1672,981897982155882520),(1674,104465886863495),(1676,5704704025),(1677,9445881516150320775343),(1680,7919296565),(1682,54709649410832983379918876),(1685,604171565363247490315808981016),(1686,8389058613),(1688,96717644530285399425548319),(1690,29319845718422571293335581),(1692,132504104517796),(1693,3691421721),(1694,9408978994412616089624),(1696,8389066807),(1697,8389058585),(1698,7919525944),(1699,7785160759),(1700,1148557009375207605),(1704,8389140535),(1707,1107991623487602863),(1708,16376455301),(1711,140203236540623),(1713,15839436964),(1718,93091900089111838659616788),(1726,72846082459332233862955144),(1730,102763306875732796166021140),(1734,87971199107220),(1738,139103388999853),(1741,17047535735),(1743,8302007711304795758728),(1744,15503892644),(1746,1135039063399112840),(1751,15973802167),(1753,12987070831177568526368),(1755,1135026966690889852),(1757,1148544911525994677),(1762,96718234826099057001693229),(1767,12986944728738130272273),(1770,1157565304919687264),(1771,1148541612991094944),(1776,16174842029),(1780,8264848494286016135264),(1783,11812577416),(1788,11141185669),(1791,8892123365033083240584),(1797,810733705034899477),(1798,100065759207481),(1801,47834460594201),(1803,16174760113),(1807,12617965749),(1808,105015642783903),(1812,77380661420849021262028934),(1815,9408843892471847182400),(1816,981897982155915292),(1817,9445872513898734067886),(1818,6678405983748827086872),(1823,106115691372716),(1825,62870599701049876713406600),(1827,127006882062515),(1833,106115355672712),(1834,12953493640),(1836,1153027620096696477),(1840,1013410532210974855),(1841,8264965591174996852832),(1844,100617059295382),(1855,106115557105821),(1857,8302007711304795758740),(1859,1135039057425924229),(1860,77075994693949071583117448),(1861,1107991623890297013),(1862,7822243731756700311687),(1863,16980394157),(1865,132502896312455),(1870,815247201072816281),(1871,118761215557701),(1880,16174915748),(1881,9076883578784056819884),(1883,1035946674705465478),(1887,1035927981732978822),(1906,9371648620261259255829),(1909,15827743311141397766173),(1913,62870636653088118829883534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2601230 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x920f3c20d0049 0xbe4012420d85ea 0x86610c80248563 0x9217ac2fd0049) (w 0x39401242f785ee 0xbe617d802481cb 0x92179c2f30049 0xb6c07742fb8fa6)) (q (w 0x39e073802481df 0x92079c2db01e5 0x34401240d581aa 0x36606c802481a3) (w 0x92070c0e10049 0x1a6c01240ed81da 0xc5e350802485fb 0x921abc69f0049))) (q (q (w 0xb3401242138426 0xb3e1678024859b 0x921b2c3650049 0xb6c1c14215842a) (w 0xbbe177802486cf 0x921b5c3790049 0x1ef401243779512 0xdee581802486f3)) (q (w 0x921c1cbd10049 0x2af4012438d971e 0xf7e5d18024872b 0x92224c45b0049) (w 0x1f1401244599616 0x1186556802488b7 0x92231cad10049 0x2d9401244679792)))) (q (q (q (w 0x11d65d4802488e7 0x9223ccbad0049 0xe74012447d986a 0x12064d98024873b) (w 0x92241c89d0049 0x29bc012448b96fa 0x128664980248937 0x920c8c1910049)) (q (w 0x1d0c01244a38f56 0x12c647b8024895f 0x92259cca30049 0x1cd401244b78ba6) (w 0x11c623880248987 0x92263cd2b0049 0x1b2401244d99a7a 0x139e2b2802489b7))) (q (q (w 0x92276c8b90049 0x3a2c01244f58e32 0x143672a802489f7 0x382a28ccdbb0049) (w 0x1e7c012452385b6 0x149e71a80248a4b 0x92295ca470049 0x1bb4012452f9762)) (q (w 0x14fe70f80248a73 0x922a3cdd70049 0xee401245498c12 0x157e69280248773) (w 0x922b1c9fb0049 0x3a7401245659a92 0x162e50a80248afb 0x922c8c8710049))))) (q (q (q (q (w 0x28dc01245938eb6 0x16866ca80248b3f 0x922d1c5e10049 0xb6c20c45578aae) (w 0x2616d80088833 0x9222ec2db08b9 0x121401242a98552 0x16967198024890b)) (q (w 0x21e20f2c2db03c9 0x7e401245a785b6 0x16a6384802483f3 0x922d5c7e70049) (w 0x142c01245af91a2 0xefe1df80248a17 0x92277c2db09dd 0x1ed401243b38766))) (q (q (w 0x174e16d864a8b67 0x9f20cfc19f0049 0x1b34012427d85b6 0x75e0eb80248bb3) (w 0x920fbc1f70049 0xb6c05b45758aea 0x4ee09d8024816f 0x9200bc0170049)) (q (w 0x9c401240fd81fa 0xb6e3aa802484e3 0x92052c0a50049 0xb64012424b8496) (w 0xf961f2802485b3 0x9209bc1370049 0xae4012427784ee 0xa4614880248573)))) (q (q (q (w 0x921d7c3af0049 0xc34012421b8436 0xc3660a86c2804b 0xca42a445e1865e) (w 0x17964ac89108a93 0x1b0a27ec5b109f9 0x10e4488868d0a92 0x1fb22a4c02d182a)) (q (w 0x10e42a481fb0bc2 0x1526488868d005a 0x97c58f80f50705 0xe2418685e50cba) (w 0x210406181ad0d1a 0x7d41c3853103f6 0x30e4888549095a 0x7d60a9851904bd))) (q (q (w 0xcbc0c983c51191 0x30e0fd88410186 0x175c49080690069 0xf140c983f5124e) (w 0xd0c00b847e806b 0xcbc19488410a8e 0x5e06180351192 0x244401ac68d0619)) (q (w 0x6d21c1c0170187 0xe241c3868d06e2 0x152425680171222 0x45408987f0836b) (w 0x6d40fa86c28713 0xe0c00b89110d1a 0x6d660a8d20802f 0x153c13441f59192)))))) (q (q (q (q (q (w 0x1a5448845478a7a 0x152605d80df05ca 0x15fc1d4872512d1 0x247c3a980168aff) (w 0x51406984328bcb 0x140c2f287a70282 0xf0c52f891f002e 0x21f4000887e81a7)) (q (w 0x105e25484168bcb 0xbe6167836505f1 0x34541b2c2890481 0x179e10a82290a7e) (w 0x10dc2e9801d07f1 0x106c67384d1081a 0x106e29a8833080e 0x20e2204c4090e15))) (q (q (w 0x23a22f6c32f1c1a 0xb3c4ee45f78042 0xc9c1e080f28c0b 0x296c4de806908fe) (w 0x1a5c6ac859f03ca 0x24441e189150b1e 0x27fc38f83e281e7 0x31c48e878d123a)) (q (w 0x27f441f891103d6 0x14fc0bc83af118e 0xca418541e583d6 0x175c48c430b8592) (w 0x2c600080b0864f 0x11fe33486790561 0x167e348835b177d 0xa1a0b4c1690311)))) (q (q (q (w 0xd4463242878e3e 0x8542de46098592 0x14a400b891e8c17 0xabc1f1461989ae) (w 0x132c22042af8e46 0x186e10582e88997 0x7de07281f71441 0x50e0a180450879)) (q (w 0x16740a182130fe1 0x141420381331442 0x1b0a0a1c0e503ee 0x50c488868d01fa) (w 0x3740a340fd829a 0x12dc4fe802e8287 0x3f446f8179042a 0x4ac16587a6805f))) (q (q (w 0xea435d8a1707ba 0x1d3446f89270e46 0x29207ec92711be 0x237c07e88c9036a) (w 0x178446440a5924e 0x249c2b289290d16 0x305446f89c31082 0x29442088c9065e)) (q (w 0x24a40b9886081fb 0x355a0bccbe116aa 0x13ec0bc861717ca 0xea435d891f04ea) (w 0x237c39180fd00b6 0x2960528841124e 0x235206fc0df1441 0x231207ec85706b6))))) (q (q (q (q (w 0x5e6099859d0a0a 0x10f423584890209 0x1414203869d0b72 0x4cc2ce84cf0d02) (w 0x308c134417982f2 0x101c29a8541195e 0x4cc1a2805508ca 0x1a742828179131e)) (q (w 0x51404b8246836b 0x11a40228047098a 0x1f4450843d119e 0x4cc1a281b500aa) (w 0x119434e8505131e 0x1f6203817901be 0x110421b805507f1 0x4062b48100812f))) (q (q (w 0x7de430879511bd 0x9d651c83331181 0x1e544d741018202 0x93c0fb810110c6) (w 0x91c122829b0416 0x10a41c583ab035a 0x54c05d818b0356 0x40410081448203)) (q (w 0x135c0a88de10516 0x147c03f80df07be 0x144c28784c1097a 0x25c2558469001e) (w 0x1194099869d131e 0x104023804502f2 0x1543c7807d087a 0x10f202ac4070a0a)))) (q (q (q (w 0x1541fc807d80d2 0x4cc2828179131e 0x156a02ac4070d3a 0x5cc4204097860e) (w 0x25ba06fc8611252 0x1a3c0b9835b076a 0x4ce5c2882e8203 0x4040a8cb851099)) (q (w 0xcd409741018266 0x209c421835b0386 0x82c080893510c6 0x2a6434385eb0d46) (w 0x12c02a869d0b72 0x101c26084bd093e 0x5e65c28842825f 0x17ac6b18239063d))) (q (q (w 0x5cc1788101106e 0x4cc02a815100aa 0x16c40a9817901be 0x169c055812f0cea) (w 0x1fc05d801d01de 0x25c267853b0a22 0x11a425e84c10956 0x101c21e8437093e)) (q (w 0x2fca055c51f00aa 0x1ae435e824f06fe 0x144403f87e1035e 0x368419c855b099e) (w 0x135c00188cf0846 0x1a3c05580550d3a 0x169c09541018b1e 0x378415f8e3f0596))))))) (q (q (q (q (q (q (w 0x101c199837f1072 0x54c5c2412b80aa 0x21042f78c9d025f 0x101c34e810101be) (w 0x150c1b7410180aa 0x6bc35c89368267 0x144403f87e119de 0x368419c855b099e)) (q (w 0x210c46783350846 0x2ac02a869d126a 0x21fa0a8c1010266 0xf341c580f70356) (w 0x69207bc8f31246 0x3dc46f81a58e5a 0x4940ba806d00d6 0x268c05480a70386))) (q (q (w 0x102403383f9104a 0x111c3ae87610f26 0xc3c2488495166a 0x21844948c5506b6) (w 0x12f402a8407102e 0xcd43d8804b0a6a 0x1ae20381a48097 0x4cc28f82c70095)) (q (w 0x2ac0a885410202 0x1bc1c58a9a8097 0x198c0e4829d079a 0x1d843c980671022) (w 0x20e420c8b35088e 0x124424a835b00d6 0x20bc05d847b061e 0x4400d884d108e)))) (q (q (q (w 0x12c4d180a9014e 0x14d42a0806107f2 0x101c09981510f62 0x404055851f00aa) (w 0x2f7c3d8855a8097 0x1fc333868100ae 0x1a7402585d309de 0x3ba025c055080e)) (q (w 0x13ac34084d116e2 0x101c34e804b09d2 0x1da4007404b80aa 0xfec5ef806b80ae) (w 0x1fec28a8681099e 0x12c203869d09d2 0xfec255841e80db 0x1fda037c4d1020a))) (q (q (w 0x18f411c85cf0c0e 0x10f421b8a990b72 0x35c1fc87fd07fa 0x15434e806f00fe) (w 0x1b42a7853d00d6 0x132a055c4070096 0x1b429e80ab00c2 0x1142025c4070096)) (q (w 0x1a04082806b0b46 0x3ac501807f07e6 0x101c02585af0d3a 0x16a425e809680db) (w 0x112c22883fb086e 0x101c02585af07f2 0x12d40b7406d80da 0x1a041ce406b80d6))))) (q (q (q (q (w 0x1ac036407f8b46 0x1ae025807f080e 0x11c3058645048d 0x1fc22b816f0076) (w 0x101c025806b0b5e 0xec02b843c8077 0x16bc03f806b08ae 0x270a01dc4070096)) (q (w 0x24c467e837f04be 0x10ac02a84070a56 0x396446f404b8076 0x1c042b48c0110c2) (w 0x2e14046884480d7 0x1b1c3e789870e06 0x20e4104816080db 0x1b42ca81ad07d6))) (q (q (w 0x12ac260849f00d6 0x1904322870102a6 0x1b1c3b685dd090e 0x1b041ac834b112e) (w 0x217402580550bd6 0xd7c1f4406b842a 0x210441b88391c7e 0x1f545c28d21149a)) (q (w 0x1914320806b1002 0x101c6f0849f00aa 0x1ae10a804b02a6 0x221c29680f50009) (w 0x15a44c686530ada 0x211441b883913de 0x34845268841108e 0x259c4c387d5170a)))) (q (q (q (w 0x1b1c0a987f91002 0xe8468a8836800b 0x35c4188a3908ae 0x14f42ca8cdb037e) (w 0x204441c882f0ad2 0x7542ca406d9082 0x2104408806d0ad2 0x221a036c897025e)) (q (w 0x15a44c685c5163a 0x2104422837f1072 0x261c5c289c3149a 0x54c03687cf12ce) (w 0x95c00286830cea 0x1ac2dc86750d06 0x127c31480550d3a 0x378425584b50982))) (q (q (w 0x85442e804b080e 0x12c0974005842e 0x65418d406b842a 0x29c22b80431d26) (w 0x20dc35d8a530c22 0x156441c406d9472 0x143c4e1837f0832 0x1ac688806d1976)) (q (w 0x12ac25a80550d3a 0x54c2038de1086a 0x85c10a803b0096 0x1626b8005049e) (w 0x142de86450491 0x1601d8407086a 0x25a035c7171099 0x2092036c5510a76)))))) (q (q (q (q (q (w 0x1ac001884103a2 0x17bc4e1860a80d7 0x1904305407f880e 0x57c12d82c71a36) (w 0x222c36b83ab0a3a 0x36dc2b4856b12a6 0x158403f8929109a 0x127c2cb85950a3e)) (q (w 0x101c6f084ab096a 0x14035804b02a6 0x1d5a046c0550982 0x143447540978862) (w 0x9da055c335066e 0x222c1c788d50bce 0x270c29780bb0642 0x2ac04687d90ebe))) (q (q (w 0x127c2038929109a 0x1ac0258153086a 0x15401d84c1000a 0x16440c9807e800b) (w 0x10d402a80050006 0x1601d804b02a6 0x12e26884cf0209 0x24d43458089123d)) (q (w 0x12c002806b86de 0xec28084b50956 0xcdc28688e080ff 0x210c21a807f066a) (w 0x12ac025800500aa 0x1601d8501096a 0x247c354805502f1 0x1aa03fc03b0a02)))) (q (q (q (w 0x2382035c03b0a02 0xcdc14888cb09f6 0x854662806b065e 0x1404421840700fe) (w 0x1382035c0550076 0x236228807f80ae 0x2ae15f872312f9 0x3de06d863b1645)) (q (w 0x10ec01c80370645 0x11602281768203 0x4161b7892f1269 0x4962f981e70b79) (w 0x154420835d1251 0x15c1d941338bde 0xcbc2f6852f0a1a 0xbfc02a840706fe))) (q (q (w 0x61c12588ea82a3 0x2134690852b127e 0x17bc099815119de 0x1ac3558055080e) (w 0x1aac690860a8267 0x1b2099c4070266 0x1c6c4bb8647092e 0x101c2f7877b1292)) (q (w 0x315a036c03b0a02 0x350c49441618cea 0x154420892b00da 0x222a0bac133000a) (w 0x336a0bbc6ab133a 0x3641f284af02fe 0x10ec03084511386 0x161c64787230232))))) (q (q (q (q (w 0x15434e81610e22 0x5446f086ab05fe 0x19ec33a81750006 0x101c002807f0b62) (w 0x348414841198c2a 0x1aac01d870d0a9a 0xa4c0454179800a 0x101c03f81df093a)) (q (w 0x1401d842d02f2 0x101c6f083ab0c2a 0x90c3218e288117 0x464146808b0876) (w 0x19d417f800500fe 0x101c2de85b10cf6 0x22e2018aa480ff 0x76405d851f19b5))) (q (q (w 0x213208cc1bb0252 0x5dc08c81799a82 0xe2c1d5808b032e 0x1540bc41198006) (w 0x5e60ba800302a2 0x23aa04bc0970251 0x147c287828318b6 0x24fc04b80bb19b6)) (q (w 0xc0bc81bb1a82 0x46407b808b0b62 0x19d433d8de102a2 0x1fc12b84070b7a) (w 0x5d42b580551d62 0x95c07b817700d6 0xc75885bd00fe 0x5d408c867b0cea)))) (q (q (q (w 0x1540358de102a2 0x28e410a407f880e 0x4cc482807f0117 0x1fe0ba800302a2) (w 0x2a62037c4cf00dd 0x2c9a03fc07f0116 0x144c2ac881f06ce 0x294c36b853d0a1e)) (q (w 0x25e20c80888117 0x15407bc8410d1e 0x1c8c05583ee8233 0x378402a87010116) (w 0x25ca045c2bf080e 0x2ae36389b7088a 0x331411c844f0769 0x17c418c883106c2))) (q (q (w 0x13dc07a818d0c22 0x33544c688450b8a 0x1fe44b38987055a 0x6b41f0834b0dca) (w 0x213c2b486c70156 0x20e415f808b1c7e 0x1aa4001884d0232 0x15434e8841106e)) (q (w 0x147c03f806b000a 0x22e2038de10d1e 0x10ea055c25f1709 0x191c11e82ab14e2) (w 0x97a08cc7310ca2 0x2e1460a8153181a 0x101c297408b8116 0x22e045803b09ca)))))))) (q (q (q (q (q (q (q (w 0x3640b6822507f9 0x14bc14885d91532 0x101c0ac8485042a 0x1fc02a88370076) (w 0x232400188d5125e 0xdfc4e1407f80fe 0x1fe02a8c1500fe 0x345430880a70ff9)) (q (w 0x1aec1dd89c3066a 0x154354869d00fe 0x14740af881e8253 0x582099c6d70b0a) (w 0x10ec0058c8f0c2a 0x746d08eb11532 0x4cc0948007004e 0x138c0458005080e))) (q (q (w 0x4a603f83bb0076 0x54a099c4071bc1 0x3a43f889c306fa 0x4a40c980df1676) (w 0x1b403f806b00aa 0x402036c133000a 0x10421d4045808a 0xaac11180570532)) (q (w 0x114169825b0c2e 0x294c35d8005080e 0x1842020c07f0266 0x4cc52986bb0d3a) (w 0x1b4020848d00fe 0x52456b404180aa 0x1af405c8eb301f2 0x2e65c287fc80db)))) (q (q (q (w 0x4064268659105d 0x4040d6809b0769 0x10b42118495170a 0x40204dc0df0ad2) (w 0xc647108bdd170a 0x26c21d81df0472 0x35c06f80a30ad2 0x97c0028055014e)) (q (w 0x10412785ef0076 0x17cc036806b09ae 0x2a6401384070b72 0x2e434e807f17be) (w 0x9c020825f00aa 0x2a3441c406d9532 0x1a3c02a8841012e 0x1b41148057170a))) (q (q (w 0x1b6020825f00fe 0x18aa04bc0410155 0xafc6ab80d7011a 0xc301812b0232) (w 0x16d412780971082 0x15420384d7004e 0x10403f80050a02 0x16c434186750076)) (q (w 0x8a41fe402780da 0x4ac41c80d71a72 0x19d403f86030832 0x104427802700da) (w 0x4ac4e1402780aa 0x10412f802701d2 0x97c5c2806d0cea 0x85c03740278082))))) (q (q (q (q (w 0x336c65d8a9917be 0x22c203869d004e 0x10603f84b1004f 0x25142dc82ef1009) (w 0x22c203869d0bde 0x852036c041004e 0x153429f406f804e 0xff40228a530e62)) (q (w 0x1b40378cc51532 0xb3402080d901da 0x1fc0138125078a 0xec2808407000a) (w 0x9e5298710800b 0x27ca01dc3a30e21 0x40c30440418e42 0xe5c22940458722))) (q (q (w 0xc4367406d8fde 0x14dc1624031958e 0x4001891c80df 0x400b407f9256) (w 0x175c2bb408b89ae 0xe0c2a186991672 0x2361e182ff014a 0x22c0018d3b03c9)) (q (w 0x43203fc07f011a 0x1cac41f850703f6 0x210452f811a811b 0x163c045808d0006) (w 0x2472046c72b0786 0x213c495800100aa 0x3ca03fc07f011a 0xf0c50485f70bae)))) (q (q (q (w 0x15404581fb0e56 0x32e4217880e811b 0xfd42fb81e50d62 0x17942b0839b0206) (w 0x87425483bd0b5a 0x15448880f3011a 0x141c03f872b0786 0x1fb2045c08b03f6)) (q (w 0x25e420808d8006 0x31c00b408b8116 0x172203fc08b00fe 0x150c39581eb080e) (w 0x117204dc07f0a02 0x3ba051c5010a6a 0x10343a882e703fa 0x339c051867d09a2))) (q (q (w 0x140404d88330a6a 0x22c08f807f0a86 0x8744d8407f8e56 0x6cc022408b8b8e) (w 0x273a022c3250d6e 0x1f44400823b15c2 0x14a46c289c714aa 0x1a34058811d1086)) (q (w 0x383419982cd065a 0x90414483188137 0x26c41f83b30452 0x12c410a834b0176) (w 0x21041998e0d0a7e 0xee418d409b9072 0x912051c2cd0d76 0x1ce201bc229006e)))))) (q (q (q (q (q (w 0x53441f811d0a12 0x742de82490c8a 0xdc3fe83b30052 0x26c2588215014e) (w 0xa641c83331c1a 0xccc01480ad0441 0x2132014c8391c1a 0x213c3528029133a)) (q (w 0x146714037811a 0x2340028220811b 0x2042046c3a9074a 0x6fc5aa827900e6) (w 0x269c567882f0422 0x1b1c15d85f30d4a 0x26e41f85290ade 0x142c04d83db0441))) (q (q (w 0x20c404b884d011a 0x38fc1d4884f074e 0x25e1c583a5073e 0x23404b82a51085) (w 0x25e5bd88c6811b 0x26e48e80011255 0x3372055c1cb02f5 0x19745d340b9894a)) (q (w 0x232206bc68d0cb6 0x37e46588c7023a 0x3a641180011049 0x3b603f802d1191) (w 0x3be368871d0de9 0x3b446f814d17e5 0x1a3439381551256 0x1ae2c7806b1222)))) (q (q (q (w 0xac2076c35705ed 0x15d2079c0d105a2 0xb3c1a441018426 0x19ac33f82f6821b) (w 0x46e28381468233 0x220443181b1104d 0x1284084412597ba 0x4ae16687808253)) (q (w 0xc6c099c22306f5 0x5c45298151859a 0x37416680ed0d76 0x3b638082ff0abe) (w 0x45408981910ff9 0x2a744fc82cd138a 0x3b60e681c101da 0x1ff408e8471107d))) (q (q (w 0x210c08a81131082 0x1aec1dd82f501da 0x1cc47e816882ab 0x4320afc25302e2) (w 0x46412d87fd015e 0x544111815f05f6 0x149c1dc80a305ea 0x1e5a086c82f0d76)) (q (w 0xc6c52982b503ce 0x20440868229009e 0x55441881b3037a 0x13e35d81ad059a) (w 0xad4086c1e70491 0x27ac261411980c6 0x16ac0d681b310f6 0xe5408c84630216))))) (q (q (q (q (w 0x218a0aac04f01da 0x35f20afc2a9070e 0x20f422882c10122 0x57a0b0c063068a) (w 0x42c0aa816108e2 0x46452984630636 0xe5407686bb059a 0x492076c04f0b56)) (q (w 0x3a241898151070e 0x11c402e8575027a 0x6b416680e10426 0x21ea08cc3950d76) (w 0x3632092c821037a 0x464092810b01a2 0x4662d58395035a 0x4960e481b31029))) (q (q (w 0x13c1ca80ed0232 0x21fc08e887c809f 0x23d437c855c81db 0x46608581110026) (w 0x1aec42883bb05e9 0x55602781c50372 0x8a410c80d510f5 0x271418f84630772)) (q (w 0x1aec166815505ea 0xbea0aac04f0372 0x220473183bb02a2 0xde20afc6bb10c6) (w 0x1c840f38b570cd6 0xbec11183450a72 0x1aec16681510636 0x57c08a81130776)))) (q (q (q (w 0x74c0dc81c502aa 0x88c0514161809e 0x47443e80eb0906 0x57c0b082cd10fe) (w 0x74c0dc81c502aa 0x11c41c340a3809e 0x4540b0c1130026 0x5540af80a310a2)) (q (w 0x13c0e981b9038a 0x7140d98830809f 0x28c36d882e8147 0x22040dc88428147) (w 0x7340094155953a 0x63c421415f907a 0x6cc43d416993f2 0x5c607080d10026))) (q (q (w 0x140c1c381b301d9 0x72402c881482eb 0x204a0bbc85110f6 0x6cc0de801300b2) (w 0x33040a3810b02ee 0xe1a0a3c1ad0282 0x3a340a2804d024a 0x5d40a380e502e2)) (q (w 0x474411404d835a 0xd545ad4125904a 0x39820b8c4c9028f 0x47416d4175835a) (w 0x141c74141778946 0x136026817502ee 0x109c08e8b690f65 0x140c0fc81ad0866))))))) (q (q (q (q (q (q (w 0xf0c16c85e91d06 0x5d6026810f01ba 0x388418f866908b1 0x5de16683cb0072) (w 0x6b402680dd172d 0x1e9c08e811882f3 0x4940de80ec8233 0x5e408c8059026e)) (q (w 0x46c0ba804d02d6 0x13602680dd035a 0x3b641e81c110f5 0x3b208ccd05111d) (w 0x43c088810b09ce 0x72443140ed809a 0x119c2be80bd104e 0x4f402c801f08fe))) (q (q (w 0x3b402681ad01c2 0x5dc2f4883c80b3 0x46e06e813d05b2 0x218c0e48a63104d) (w 0x6b407680590236 0x75a09bc04d0786 0x244c119891f02e2 0x218c09b80bb01ca)) (q (w 0x6b444089370236 0x3b402683c3009e 0xe043db411b80b2 0x2184264856907b2) (w 0x2edc43289d70176 0x9640eb80dd059a 0x394068886f02be 0x3b4026804f01ba)))) (q (q (q (w 0x2f2072c1cd00b2 0x3940d6813d00ca 0x2082032c0ed0236 0x298c08c81770bd2) (w 0x39409e82d900ca 0xf0c0d6811b03aa 0x16602c80ed009a 0x46443180dd14c5)) (q (w 0x1640c581b30382 0x1360d6804d01da 0x6e402cc0371081 0x196026804f0786) (w 0x222c2c9875910f9 0xcdc67740e5866e 0x13441880e501db 0x196032804f111a))) (q (q (w 0xedc6238115045d 0x120c59d84f108fe 0x19a4166854501d6 0x7c72140e58cee) (w 0x1ecc411824d00e2 0xf0c01b811d039e 0x454026804f035a 0x534677401f8226)) (q (w 0xdec7108a51003e 0x158c23f8459095a 0x32c33482cd06ee 0x3941a186770ce6) (w 0xae200fc04f00ca 0xde08a8389023a 0x1c615c811d0fe1 0x3c0be84bb0aa5))))) (q (q (q (q (w 0xc5401c80850342 0x20433b86730196 0x1cc25f8050810b 0x49404283191c42) (w 0xdc0388059039e 0x39400f80e701aa 0x13402781ad0786 0x12b200fc06502d6)) (q (w 0x1d6403a803799de 0x73c0328343024a 0x13c0268059066e 0xedc0a840518786) (w 0xc5c075848305ee 0x7c03282cd00a2 0xb340c88e62803f 0x39a41bd853e80a3))) (q (q (w 0x55402c81d300a2 0x13402783c3003e 0x27c51f8378803f 0x38c41c38077062e) (w 0x340b381a30b02 0x2041d88e21022a 0x136c1328ef2801b 0x11340508039063e)) (q (w 0x45400382cd001a 0x27a003c0811c42 0x12fc003826704e6 0x6b40e283cf0102) (w 0x7c0518e2102d2 0x13c1e18059009a 0x7c0518d15009a 0x81c1c24007809a)))) (q (q (q (w 0x11c422c85630026 0x19a433b83870916 0x1b7c166816105ea 0x1340b480a30786) (w 0x3600f81c5000e 0x1464308003070d 0x7c0b4800d10da 0x116a006c1c5009a)) (q (w 0xe1c02883170916 0xf0c16681c5001a 0x1c026801f02d2 0x13402783c300b2) (w 0x23240018438800f 0xfdc1fe8964801b 0x105a00fc7d7068a 0xebc26c404d897a))) (q (q (w 0x1461d787e4809f 0x1b3a02ccbdb0161 0xc7405840658d56 0x961ab802480e3) (w 0xc2a039c3250ae1 0xeb415740758d56 0x20613180b080ef 0x155a042cdb30161)) (q (w 0x2584058409f800a 0x28e35781b68143 0x31a072c6910621 0x1aac01840e78006) (w 0x9e35d80268063 0x2c2075c697155d 0x6f415141158b1a 0x46e36385168233)))))) (q (q (q (q (q (w 0x106a05fc0bf0161 0x132477541378a02 0x2c4363859f1002 0xd5c10a85be82a3) (w 0x57e52687cc82ab 0xcbc3e683c50fe9 0x31120b0c337066a 0x15446e416780ce)) (q (w 0x5c6696801e82d3 0x5d60f68e3f0d7d 0x5c43fa822302be 0x208410880ab0026) (w 0x924123849f107a 0x1a421d892502ce 0xff41fb801f02aa 0x1a9c3d9834507f2))) (q (q (w 0x29343e682bf0157 0x8541a280550d4e 0xff41fc8c9b0fee 0xfdc0aa415f868a) (w 0x18f401d417187fa 0x1f3433585f30c82 0x16fc2de8cc50876 0x1a9c1fb8069149a)) (q (w 0xff41fc8c9b0fee 0xee0b8815f068a 0x57e35d8be50635 0x26e20b8c0050689) (w 0x97c0c486c70e82 0x59c01d80790fc6 0x41c06e82f303ce 0x1f341fb83450696)))) (q (q (q (w 0x112c2aa845107f2 0x7c36f83af08ae 0x23e2083c171107a 0x20843f187f103aa) (w 0xfdc1a281670076 0xfe43e6801f0d16 0xf1c1d7883d020e 0x114422b844b02e2)) (q (w 0x41e1e3883c8077 0x5c43d9803b0a52 0x114422b844b003e 0x21ec5aa874e8077) (w 0x91c0df8211044e 0x59c03488210492 0xd1415f83f907ee 0x1f8c0a880bf0026))) (q (q (w 0xafc05587f71262 0x1fc43548a4d0f9a 0x5c43d987ad07da 0x41c1a283f90076) (w 0x5c4225845708a2 0x183c1fc85ca8027 0xee3f183fd068a 0x2ae3f880130f0d)) (q (w 0xee3f186b90075 0x4c3fe8161125d 0x246a009c7f1003e 0x1a4122401f86ba) (w 0x5861148012820f 0x7a0b3c3531ad9 0x4440094171823a 0x4a0a2c3c1028a))))) (q (q (q (q (w 0x20fa0bbc1450796 0xcc20bcc84d0006 0xc6418f838b0d06 0x1af411585d501ea) (w 0x4a0bec98712ce 0x8fa0bfc14500a6 0x34c4644187841e 0x34e199832911be)) (q (w 0x188a0c4c34f1b89 0x8b42e7418d8722 0x84c09d418f8842 0x44411487dc8277) (w 0x65603489ae8327 0x65e1248ebf0489 0x68618c827f063d 0xcb419483af11c1))) (q (q (w 0x1aa40d2c6c30347 0x6be1b789350d16 0x2384400859f075d 0x1b1c02c814714aa) (w 0x166264836f126a 0x16405d80c90961 0x6bc46580551226 0x8a454688e080b3)) (q (w 0x51e06e8de90666 0x8a408582170025 0xafc546813d0492 0x12c419988e114c2) (w 0x41402c8863028e 0x24cc03481af1196 0x37e441e40598bae 0x24b411581110216)))) (q (q (q (w 0x4ec489410580b2 0xe2c41e8881022a 0xc6c07a810b021e 0x1af4166812b063e) (w 0x44602c892d0456 0x178c08ac2b3048d 0x2384496822b020a 0x1aa402c8111149a)) (q (w 0x4c08582ec820b 0x8ac082805300ba 0x16602c892d0d7a 0x1aa402c81a51195) (w 0x1661b789350d16 0x1b0c19685ab1195 0x1aa407080d10026 0x24d402c89370d16))) (q (q (w 0x14c4174410586de 0x21a2088c35b0192 0x1740c3412b85aa 0xb5413580130566) (w 0x8ac33886830d0a 0xeba09dcb8d0326 0x18742e0413d9472 0x1ae409d8b8d0456)) (q (w 0x24dc09e88cb0277 0x82c088413d80b2 0x244c4bc824910c6 0x24cc6ea8055057e) (w 0x24dc1b789350bae 0x4f449683af00b2 0x42c095405980d2 0x4ae0d18d408223))))))))) (q (q (q (q (q (q (q (q (w 0x1aec1eb413d9196 0x16427f88e0828f 0x854259813c830f 0x2384082836f126a) (w 0x91202cc18700b2 0xd9418d41058342 0x61e1d48a16827b 0x96a0d0c1e70745)) (q (w 0x4361128039021a 0x57e30b822302bd 0x286209cc1390199 0xca402741a3844e) (w 0xb446341a5865e 0x9a2016c8dd00fe 0x4442bf817701c6 0x7a41d4850303f6))) (q (q (w 0xfc40ce826880ff 0x174c2cd841081c7 0x1c4c159811707d2 0xb54169825b0b12) (w 0x228c1b883190cfe 0x1fc35c822b171a 0x90203fc3a901c6 0x2c00940e3821a)) (q (w 0x1932005c011001e 0x2aa007c4b90bf2 0x262008c05300ba 0x91c137848f0122) (w 0x26603182b50492 0xde2008c2d50021 0x3441df40ab83ce 0x11cc0bf40d18216)))) (q (q (q (w 0x3840b0410b859a 0x1aec06883bf09da 0x43619a802881c3 0x2ae17e836b0155) (w 0xa208bc059123d 0x18c1244029866e 0x4c408540638582 0x12c407080d1026a)) (q (w 0x4a068c6bb06ae 0xaac071824900ba 0x3cc06e857d05f2 0x2d5206ec21506ae) (w 0x20bc1d4818702be 0x1b0a070c723106e 0xc9c48a40e3821a 0x4c60a98a4c8217))) (q (q (w 0x5120b0c1ef070d 0x141c0f78069152e 0x85c45680cc828b 0x17ac1a385bd04ba) (w 0xf6417083ff0032 0x14a44e3896d0fb6 0x33404c881c8033 0x21407a81ad037e)) (q (w 0x13243e187d109f2 0xf62042c8770ad6 0x271c00c817785be 0x84433885ba8033) (w 0x3344e28a490be6 0x64042810f0776 0x1a3c36183291182 0x21c2eb84ad01c6))))) (q (q (q (q (w 0x11dc20a88df11c2 0x54c347813111c6 0x385c11b81468033 0x15ec1e3897d1d62) (w 0x126452983d10082 0x30ba020c4bd0e42 0x29d200cc1530032 0x7bc0a1408583ce)) (q (w 0x14fc099813c81c7 0x126a087c2cd042a 0x5646a041338da2 0x2c1c07241439182) (w 0x39629489c712da 0x15dc0a3c5d7124d 0x1aec087417f8002 0x3444618220821f))) (q (q (w 0x5fc2568d5112ae 0x6760a9868d0032 0x6be06e802912b1 0x6ba0d8c0290d85) (w 0xaac12441af82a6 0x67400c81ae836f 0x15ac0d58874835f 0xcfc0508d510ac2)) (q (w 0xac410680bb0676 0x385c02180bd059e 0x9240cb803f0582 0x1a408b802f048a) (w 0x6c41ab8215095a 0x6c205ec1530d1a 0x27c05e868d01a2 0x54c00c819d035e)))) (q (q (q (w 0x20e40878142817b 0xcfc106410f81ba 0xfc70b81ab09ea 0x91412480430756) (w 0x1a40cb8e2f010a 0x346469a883910ee 0x129a01fc4c91182 0x1f44616845f012a)) (q (w 0x3940a78b210ace 0x2ec5a88b0f0a42 0x12c429288390696 0x216401f80d10a7e) (w 0x8541ab8eb1021e 0x21c2eb84c90a52 0x105446f88e111d6 0x2f446c88e511c6))) (q (q (w 0xfe0a9868d0032 0x1042568d5101bd 0x49c2eb8927013e 0xfc2c7811d08ee) (w 0x106085803f8032 0x10e283806901c5 0x141c0f181291329 0x27c5ca8088810b)) (q (w 0xcb402089110032 0x25601f88dd118e 0x11e1228047032d 0x25600c80d10129) (w 0x27c05ecb950d85 0x10404a80290d4e 0x6401f88dd122a 0x642eb80208033)))))) (q (q (q (q (q (w 0x10651c88cc807f 0x47400b403f807e 0x27e15e81f0812b 0x3adc09a82b30199) (w 0x85c2058e870492 0x1a408881930fee 0x3345c28220819b 0x6401085d702fe)) (q (w 0x92201fc153007e 0x2332033c2bd00ce 0x882066c6a70d56 0xfc1d789571a32) (w 0x13ec29f40d18032 0x6401f80d10d76 0xfe00c80210c72 0x92450380fd0c35))) (q (q (w 0x232c04b806912f2 0x2c40008a39106e 0xafc31483c3014a 0x600c803f0e46) (w 0x92412080570469 0x1de15f807701a3 0x60668b850001 0x311c136813900f9)) (q (w 0x66c03481110492 0xafc39183a907d2 0x127c24c8c5a80fb 0x1c8c050817b0ac2) (w 0x1f429180e11086 0xf0c0528423095a 0x66c17f8c6f0c52 0x61c0af8b55040a)))) (q (q (q (w 0xea41f481ad0d76 0x401f82bf0e46 0x6404a812f0032 0x28651c88c68003) (w 0x108c03e40cd8002 0x246c42f8173107e 0x8140af891316aa 0xea40cd805b030e)) (q (w 0x18a400080cd0d76 0xfc39182bf18de 0x68403b40018032 0xf1439182bf07c6) (w 0x13042c281fe80ef 0x201c3278bb30016 0x5b412886171a36 0xebc3918c6f02b6))) (q (q (w 0xafc03b836d03d6 0x600c803f0002 0x230200cc1171085 0x3054526403f9472) (w 0x1a4090810680ef 0x1dc07b807d8456 0x35641fd40cd8002 0xcf4135800b09a6)) (q (w 0x1d1c25686971d1e 0x3e46af86a9123e 0x42d88401149a 0xfa03bc0cd00ee) (w 0x1aa45c2883900fa 0xfe000807711be 0x1de049833d078d 0x2bc2028b15078d))))) (q (q (q (q (w 0x4fc01d85bd0166 0x103c0f78e8704fa 0xb8c1c380bb0416 0x1a3438087cb02ce) (w 0x37c16480690666 0x12b41a9858f00fa 0x141c2d88d5f00ee 0x492049c001007e)) (q (w 0x6341c381bd16c6 0xea057c33312aa 0x141c20789090c4a 0x12fc74f40b383c6) (w 0x14c4092866109be 0x2cc43086f102c6 0x1c04057887f0b06 0xccc08e89270d1a))) (q (q (w 0x163c03e80df00d2 0x357c03b84ad06a6 0x421085070b62 0x3240b0813e80ef) (w 0x141c03480770176 0xe446fc8a8680ef 0x1e4c03b80f500ca 0x1dfc520878314aa)) (q (w 0x174421080930ef2 0x37c034811d0d72 0xfc2d8858f00fa 0x12fc04740658002) (w 0x160c0f1843f0352 0x3d41c5887f00ee 0x1e4c03a8ac9168e 0x1dfc520878314aa)))) (q (q (q (w 0x87c11680930ef2 0x4742d88d5f00ca 0x37c60a850700d2 0x401f858f00fa) (w 0xcf4101829480cb 0x1d638e869700de 0x3e401d81130645 0xe2c43f8c150456)) (q (w 0x1a2410b86710372 0x18d42de85b907a6 0x13743b683ff0bd6 0x1d2c52a87931006) (w 0x1974172877f1482 0xd4c5c2865f0cb6 0x16c46af8075095a 0x47434686b90e02))) (q (q (w 0x210406283330002 0xfc08e892700ca 0x3a032c03f08ee 0x1c3c0138203056e) (w 0x1ae411585cd0cf6 0x292a007c7210c1e 0x4740078c150d1a 0x11dc0008065007e)) (q (w 0x391c5c6400f807e 0x1a0c143826a804f 0x2e3445181990de6 0xfe38f83a90456) (w 0x405884ad03ea 0x6fc4e94065801e 0x174415e84131036 0x26d203ac56b048e))))))) (q (q (q (q (q (q (w 0x12940df89c90e6e 0xe8a03bc56b0992 0x1dc40d809f0132 0x62c03a822716aa) (w 0x7b4264868d0d72 0x2d5416e803a80eb 0x85c2108af104b6 0x9142e882b3054e)) (q (w 0x16c435c8701048e 0xb5c27e803a80ef 0x2bc412d8b890db2 0x2d541f082b3046e) (w 0x21d403b822d044e 0x1c040f680751832 0x206a03ac5b100d2 0x1f4410580b900ce))) (q (q (w 0x3f442b80e505d2 0x234c2948075140e 0x4ec08b8c151192 0x1b7c007868d0002) (w 0x2e1441b406580ca 0x18408a4075982a 0x108430e803b04d6 0x1bcc34182d512ea)) (q (w 0x8ac5c680270332 0x438080750752 0xb0c51c8065001e 0x3c04a800f0002) (w 0xffc06b86c2801f 0xd5c2dd85bf0bd6 0x9e34685b1042a 0xea032c2cf0419)))) (q (q (q (w 0x305a03ac05700c2 0xb3411580ab14a6 0x237c0a6830d00ef 0x1a3400080b1095a) (w 0x1a4554408f801e 0x11bc70685ff0127 0xd5c2dd80270b7e 0x1b7c2d880ad042a)) (q (w 0xbcc02b848c8133 0xeec0f3813d048a 0x1f418f8c1714a6 0x1f635c82cd0456) (w 0x20e204cc5290131 0x11bc0ac85ff0126 0xd5c2dd80270b7e 0x1f404c85b1042a))) (q (q (w 0x404786df0a52 0xa4044408f801e 0x23c4708117123e 0x52401d40298d1a) (w 0x13f40d18d5f04b6 0x86c10a83570672 0xdf435c87010b62 0xa400780010077)) (q (w 0x14467a800c8053 0x305434687010496 0x2aa4168807480a3 0x16fc23785ff004a) (w 0x16c410a83570b76 0x146438080510dbe 0xb0c000800f0052 0x80a012c0010052))))) (q (q (q (q (w 0x69c07782950bf6 0x1ae438e82fd0b8e 0x9408e800f0002 0x14603e80008053) (w 0x350c4204075801e 0x1d406f800f005e 0x163c08e8029095a 0x224488400f804a)) (q (w 0x3c34788dd0666 0x409d80a0804b 0x2442014c025001e 0x401f891b125e) (w 0x284007883f066a 0x96012800f0052 0x2ec09f8e871315 0xa648d806902ce))) (q (q (w 0x334201fc02500a1 0x1e443e78d310c6e 0x26d2028c32d08aa 0x6940dd851f1a8a) (w 0x14446e804f0902 0x231c354856b0206 0x3c000802500ee 0x1bbc302825a809f)) (q (w 0xeac2c280db183e 0x357c2dd85a104d2 0x1ae42d88215067a 0x401282fd0da2) (w 0x244c488804f10fa 0x351a027c00f1232 0xfc463804f172a 0x33d441f4051801e)))) (q (q (q (w 0x14446e83af00eb 0x13c5ca803f118e 0x9400789110d52 0x1e442098308809f) (w 0x255408183910b9e 0xd2c43e861d044e 0x22c09185a5070e 0xbf42e3806f0266)) (q (w 0x94000871d0da2 0xfc463832d009e 0x1aac05e800f1222 0x3c01f88c7065a) (w 0xebc5ca807480a3 0x1aac02888dd005a 0x3c027803f118e 0x4012803b004a))) (q (q (w 0x962d8833c801f 0xee1b685b3033d 0xfe46083af106d 0x23aa027c46d0799) (w 0x2374028c8e10a52 0x24fc294891480df 0x1de52b883e80eb 0xf2203ec7a31239)) (q (w 0xe941538bcb0596 0x8ac2d880f9002a 0x19ac27940158d7a 0x20e02680828113) (w 0x184c11889750501 0x14cc371408b96aa 0x3962047c6c715c2 0x1e2049caf51cfe)))))) (q (q (q (q (q (w 0x41203cc5fb0bfa 0x1af4115831f0022 0x1b60d9806c8023 0x18603080570025) (w 0x24fa04cc0310ecd 0xb448d409f8aee 0x1fe392807e8143 0x2352052c0a51255)) (q (w 0x284489400d801a 0xe4c04c8aca8143 0xf9c33280128133 0x2be67e88c68157) (w 0x2ce2d880f90155 0xf9c07c8b370025 0x1a6436886b90b62 0x19240fa892b001e))) (q (q (w 0x151a05cc9211252 0x142d880b31abe 0x20e0b280828167 0x2e630382c70171) (w 0x3a04dc00f0135 0x34ec464892b0166 0x5cc32488611242 0x3c48e40cd8172)) (q (w 0xcd449780cc81af 0x24aa066c6070172 0x32c00540db801e 0x17c0ae80890096) (w 0x24aa025c5450a02 0x34ec464801700fe 0x294066891f0c52 0x175c052405f91be)))) (q (q (q (w 0xb1c324805f1242 0x12e0ee804a80bf 0x25b42b98579011d 0xe5c3c985db009e) (w 0x1a3c0dc80b50236 0x3040628353066a 0x21fa027c6c70d4a 0x244405d88170096)) (q (w 0xb1c06288f3009e 0x12e05c80cd00be 0x12c430890701ad 0x30406280bb058e) (w 0x12e16380cd123e 0x4dc203869d1121 0x247c05c86df0b62 0x249c3f482c7019a))) (q (q (w 0x13e0b582c7000a 0x13c007860d1239 0x13e324805f0172 0x6e40c680b31191) (w 0xd4c347808310fe 0x1449387e91256 0x247c027886101b6 0x17c163804b0c92)) (q (w 0x237a025c0b9019a 0x2341f0404f802e 0x1fe025884080bf 0x2ac09b40838a36) (w 0x2a9c026854102de 0x16c420385350d3a 0x1fc15280030a02 0x2c40bc404d8096))))) (q (q (q (q (w 0x18a402682208113 0x20c086837f00b6 0x13602588430096 0x1b9442283810ff1) (w 0x20bc02f834b0116 0x5442b486c7035a 0x1dc42780bf0992 0x1a3c002800f107e)) (q (w 0xdfc36f88470036 0x20c08682bf009a 0x6e025807f0112 0x434110812d0029) (w 0x6c025808306fe 0x1e9c0158c968037 0x27040828117124e 0x1af41158069020e))) (q (q (w 0x91a015c9210036 0x6d4034800f11fe 0x36bc67e8493022e 0x18a4490801b0456) (w 0x1ac494402b8056 0x249c4648d41022e 0xe62025c01b01a6 0x87c13d85cd0c02)) (q (w 0x12e015804a809b 0xa7c31883990131 0xa8426a8783130e 0x1cc06483510ef2) (w 0x624026405f8d1e 0x261c3c98acb0062 0x18a43bc8a410f06 0x2dc31f40318726)))) (q (q (q (w 0x2c21086d30026 0x136007801b0df6 0x1ce20e84a9087d 0x1e421286ef03e5) (w 0x60c07584cd09fa 0x2aec2a4820b030a 0x7bc34b82c90d1e 0x13203cc54b0036)) (q (w 0x2dc03c834b0046 0x16c431480310df6 0xd0c02788c91246 0x7bc34b8055001e) (w 0x2c369854b0036 0xa5c0244023804a 0x33c0098421031e 0x87c07a86250282))) (q (q (w 0x6c0348acb0bbe 0x12fc048809c8063 0xa6c07484fd047e 0x2aec2fa81190416) (w 0x5c03488c90d1e 0x1a5c0078343009e 0x17942d88e8f004a 0x61200bc01b00aa)) (q (w 0x8fa024c0cf02ae 0x63c3c788ff0b6e 0x3564009404d845a 0xd2c1b48049009a) (w 0x1e0c5208791002e 0x19dc06580310f0a 0x1cc00586d30046 0x17c43081ef0a96)))))))) (q (q (q (q (q (q (w 0x35044948697004a 0x3c488804f0686 0x34c464805500d2 0x18a40158923022e) (w 0x2484025801b1382 0x5e08481948017 0x1572011c0550035 0x1bf400d80110b32)) (q (w 0x2bc1158daf0926 0x46007801b01be 0x78c1c3804510f9 0x9608e801b03de) (w 0x262c0b380bb0281 0x1c9c256890b04c2 0x166428389f70302 0x3c48e839300d2))) (q (q (w 0x8c08e8011004a 0xae005801b00b2 0x12b448582610051 0x94007891d0726) (w 0xac011811d0022 0x6c00580590a0e 0x2c011800f0012 0x141c3d780168013)) (q (w 0x242c43e806907ea 0x28452d8477002f 0x24740088009005a 0x16408e8023001e) (w 0x49a004c00b0036 0x2c02c800900aa 0x97c39e40098036 0x293446f400b801e)))) (q (q (q (w 0x9652684148023 0x1b92005c0230015 0x1fe43db802982ee 0x9d446e806f02fa) (w 0x1a3c2b4892f149a 0x242c7800f04be 0x8c25686c70b86 0x3c12f80110016)) (q (w 0x3c12f80250046 0x2a3400a400b8046 0x235c11580690023 0x2c51c8023001e) (w 0x25b401440158036 0x96294868f138e 0x8c007822b0021 0x2762008c01b00d2))) (q (q (w 0x28c1ea80330c5e 0x20245ff89ef131a 0x270c01287c30fa2 0x12b43638097004b) (w 0x13242b4800f04be 0x4421c88c70102 0x28e401185c30012 0x232200ac0150016)) (q (w 0x28e400580150022 0x451c88d68017 0x146a008c00b0046 0x2c020401584ea) (w 0xf6416f892e8053 0xe043fc87b70dca 0x25c016c4c90057 0x15a40148a39118e))))) (q (q (q (q (w 0x1b1c36f80230d1e 0x47400b40298022 0xa408b80df03f6 0x44011801b0dbe) (w 0x32008c0150786 0xba2008c0111472 0x3b94437801586b6 0x37bc12481750416)) (q (w 0x23b454682bf0446 0x1a44a8807d149a 0x250405885d7022e 0x54c48e809b0686) (w 0x4400580230002 0x293447140178036 0x2374028802c8053 0x163c36386df0d1e))) (q (q (w 0x54c0148a4d0ad2 0xa600b80230016 0x367c1c3806d10f9 0xd4c0348507028a) (w 0x45c08e84770666 0x6c00880230052 0x13fc20a4029802e 0xa60118029095a)) (q (w 0x1d404085690049 0x54c0048915173a 0x1b1c36f80230016 0x37fc4114009802e) (w 0x19641b1807b035a 0x292442f866917be 0x157471f8175110a 0x2a3411182cb1bde)))) (q (q (q (w 0x8415f802300d2 0x6c00885690bae 0x860148009002e 0x8426485290055) (w 0x5c363868f0ad2 0x175c02d40178012 0x45c00480290022 0xf2004c01b002e)) (q (w 0x12b404f80178bae 0x400880290012 0x4c2004c00b0046 0x32400a40118016) (w 0x88c105817510c2 0xafc54682491bde 0x186403485d7124e 0x34b4464801111be))) (q (q (w 0x248401189110036 0x3200ac00b0012 0x4420a8a39002e 0x244908015095a) (w 0x600580230002 0x3fc61d82551a8d 0x142eb894e8013 0x2c6d0809e8017)) (q (w 0x51a005c001042a 0x8540028cdf0006 0xe000800b0006 0x2e000802f1081) (w 0x3616880d90561 0x4623580470875 0xf2a006c0010019 0x8a412082450512)))))) (q (q (q (q (w 0x2aa400885fe802b 0x101c6b18da100c2 0x3400186df000a 0xe0008357042a) (w 0x4c00180150a7d 0xd5c10a800d090a 0x1740cb40038002 0x19412d40058026)) (q (w 0x914224822508c2 0x3600080530492 0x404122822708c1 0x34009800500ba) (w 0x6aa006c00101e6 0xebc42740118ac2 0x2be200bc00111be 0x2ae42d8834b0886))) (q (q (w 0x20c404983b50442 0x1cbc03b86c715aa 0x3c2c7835704e2 0x1294001883f0d1a) (w 0x212c10a80671022 0x894122401b8002 0x168c030801304b6 0x11d416882cf1d1e)) (q (w 0xd5c00d81eb041a 0x118200dc001042a 0x1423a8053036e 0xd5c07986d51906) (w 0xdd2002c001042a 0x862b48d510d8e 0x2e540108d5111ad 0x3c06e800504e2)))) (w 0x8e000800b0006 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,213),(2,139104395640985),(3,100609676443681),(4,38386973832963681417617433),(5,704536),(6,9445872510597648908441),(7,2089172),(8,7010478905022844354655),(9,9798992004),(10,103916131090567),(11,1143983580356542488),(12,15033171992),(13,72542670304707171227983896),(15,9298113846095242518553),(16,450657327092879399054926864449),(17,8892150382779334926360),(19,8522958762590473748532),(26,12214509624),(27,138552693219384),(29,8855306436429323575348),(31,819690320177823768),(33,123705595469876),(39,123709285908544),(49,132502158254225),(51,12953354385),(53,139104395993174),(56,4685909891720541372436),(66,8855450552718186315828),(67,131956831944768),(68,83571205922840),(74,123709286785109),(75,9298113876332685008950),(77,16980279422),(86,15503646772),(88,8322211925),(94,138552693145656),(97,116560447062072),(99,9335007334242862948377),(104,1035927981665927332),(106,86321663205428),(107,14228111444),(110,132501688492084),(111,116560447143990),(115,1139480530552021017),(118,69827377504281),(121,1098968479300739124),(125,572010482681241625),(142,15100207189),(149,1008890437559910455),(158,9076649365211933098148),(165,100617126535332),(170,15168208948),(180,105563384610880),(182,106115557081140),(184,76170628625387753134546969),(200,97867072053300),(240,123705259368472),(245,139101174472756),(262,1098981675118133300),(266,1351732),(301,12483674284),(312,138546787024920),(322,131956496564336),(326,1035932929870848134),(338,123709286449176),(357,1441925),(358,12282388532),(359,12550823988),(360,12013690932),(373,139104395730996),(377,103365100077108),(384,5704785975),(385,1022576860345925811727336153143),(386,160950945523586523114898718742),(416,7822284264151601283133),(417,139653077958782),(422,131956495745109),(427,2007092),(438,106115556941876),(441,38388006967742993730805780),(451,123709286481948),(454,103363288014900),(464,106115691282591),(471,12953264180),(474,5756068777312087449624),(482,12953509940),(522,139102449565760),(560,139100905914420),(570,124807187562548),(571,123709286776896),(572,124805576818740),(574,1139516820879081524),(593,689132665597231156),(598,16913170556),(600,12282134580),(611,604171564736004140367616573464),(627,100615582687284),(661,15503753268),(671,12617965620),(702,783716505653289012),(709,1098981673708707892),(763,16107044928),(796,126458065199188),(940,8523522104),(1012,15435964502),(1013,9371513496330056687701),(1121,64878971199513),(1133,35062427820024499074736153),(1148,314474553190431071833931874336),(1195,131956831862838),(1196,7919542328),(1236,2535603292888877994092713793224736),(1371,309521886338924840862301519904),(1389,6715317487940734992405),(1404,604183049531168873905681768468),(1415,864776896871931929),(1482,16913170549),(1537,17047142519),(1588,314474553190431071832119705631),(1601,139104396001444),(1655,8523849784),(1696,8389066807),(1704,8389140535),(1741,17047535735),(1746,1135039063399112840),(1767,12986944728738130272273),(1798,100065759207481),(1801,47834460594201),(1833,106115355672712),(1863,16980394157)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2601230 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xc1ab800d0959 0x912006c001042a 0x1a44ab857d044e 0x346a8868b0042) (w 0x2502006c001042a 0x9c419685d7004e 0x247446b89510fd6 0xc007800d0136)) (q (w 0x163c01187330002 0xc00783c30016 0x20dc6a88088801b 0x2072006c00b001a) (w 0xc0c16087cf1b9e 0x1a467788590492 0x15a4264821501ba 0x2c400788ed0d8e))) (q (q (w 0x400183af11ba 0x5546d285ba8043 0x21c2d8821500d2 0xd5c1d784150042) (w 0x23e2010c0010006 0x131c1a5836d076a 0xafc033824900ae 0x14a441c8357042a)) (q (w 0x1a340008003107e 0x20fc007884f0112 0x213c41c801b0006 0x2c001800f0042) (w 0x36000800d007e 0x47c70680030185 0x2448e401b801a 0x231a004c301001e)))) (q (q (q (w 0x47c70680091c26 0x2600680030036 0xcbc00dcd411235 0x8400082ea8043) (w 0xcbc4ac800311ba 0xc0078c03001a 0xe3400940218012 0x8e000836d0b16)) (q (w 0x31a455b801110e9 0x2a405381c70d8e 0xd2c00e80f1051e 0x11d423c80d1051a) (w 0x215c56d8af90b62 0x90412480390046 0x47c1ab8215057e 0xc04b88c7001a))) (q (q (w 0x235c00088d50d8e 0x1a3400488c1001e 0xbac0018021118e 0x400480211182) (w 0x76c16580f08023 0xe8412d82a707c2 0xb44179811f0006 0xd5c10a820d059e)) (q (w 0x7ac23a8e8f0002 0x21f419782150036 0xc007891d01f6 0x2400188dd0002) (w 0x341978959001a 0x6e001800f1806 0x83402b82cf1ca5 0x8541ab836d0076))))) (q (q (q (q (w 0x14ac4ab401d8002 0x7442b88db07fe 0x854033881b094a 0x2304008800d11a6) (w 0x6c463868d0012 0x2f2004c0010006 0x237419686b5000a 0x4001883f075e)) (q (w 0x7240318822801b 0xd042f586c71352 0x16ec1388b9510be 0xd5c10a800501ba) (w 0x35c41f83af11ba 0x24542d880010006 0x35c196800d0726 0x20fc48c83af11ba))) (q (q (w 0xd5a002c0010006 0x4166400d8002 0x6e000816c8023 0x11f200ec00108c1) (w 0x40c840218002 0x9600084e68047 0xf12013c0010159 0x406a40298002)) (q (w 0xb600084a28057 0xeba017c0010429 0x400340318002 0xce00080f2800f) (w 0x12c201cc0010a7d 0x4021403b8002 0x60008084807b 0x1401fc0b10015)))) (q (q (q (w 0x4ac08e800a8083 0x78442140438012 0x10400280090086 0xcbc3ac8936800b) (w 0xc4898005001e 0x31c03540418012 0x10e001800f0686 0xc0078343006e)) (q (w 0xde002832b0082 0xd0c0218171009d 0x1401b8003001e 0xcbc3ac40058082) (w 0x1040028284806f 0xc06f40058006 0x244a002c009000a 0x240018019006e))) (q (q (w 0x20fc0188168806f 0x6cc18240318006 0x21f414d821f0206 0xe1c0008249048a) (w 0xc401e80690726 0xc488802f054a 0x4073801e8003 0x18a43ac80031222)) (q (w 0x2a000c037000a 0x4740184005865e 0x41978005065a 0xd406b4001806e) (w 0x24da002c0010006 0x5a00fc00f023a 0x4007832f065a 0x35c00f80050006)))))) (q (q (q (q (w 0x600080090006 0x37a002c00f109d 0x600180090002 0xc41f80150059) (w 0x401d8039005e 0x4f200bc03f0013 0x320c00e86750446 0x4400189191236)) (q (w 0x760008039005e 0x3c6cd868d1185 0x5c00080270006 0x4a00ec01d002f) (w 0xbc00680250066 0x54002800d8002 0xc08e801900e2 0xec05d8039005e))) (q (q (w 0x1c004800b0002 0x3b406b40058002 0x1e002801d0006 0xc0078d9b1185) (w 0x1a440028001004e 0x1e00e8007000b 0x44011802b0025 0x6a004c0010076)) (q (w 0x2374005c2bf0296 0xe401780031232 0x20e2008c0070002 0x23b2009c0010052) (w 0x4c587800f00e2 0x4401d80bb0006 0x237c00a8009001a 0xbc01c800b11c2)))) (q (q (q (w 0x1c2fb80070002 0xc00584768013 0x1c0008039005e 0x44004834d0012) (w 0x9c0018638800f 0x5c004c001000e 0x1052002c009000a 0xbc00080030042)) (q (w 0xdcc4a0400b800a 0x363f485d7125a 0x32007c003001d 0x401d80bb004e) (w 0xc00584ad000e 0x11da000c00f0012 0x140018001012a 0x12))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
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
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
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
  have good : Claims4 f s2601230 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3878,(R u1 Z6 1),(R u1 Z6 1)⟩,Z827,(R (R Z1735 u36 36) u50 50),Z2806⟩,⟨⟨Z331,Z3972,Z331,Z331⟩,(R u21 Z1140 21),(R u37 Z1962 37),(R u121 Z2942 121)⟩,⟨⟨Z528,Z4093,Z528,Z528⟩,Z1342,(R u100 Z2260 100),Z3211⟩,⟨Z718,Z1548,Z2417,Z3570⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3905,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z959 u20 20),(R u100 Z1801 100),Z2852⟩,⟨⟨Z404,Z4009,Z404,Z404⟩,Z1197,Z2019,(R u121 Z2982 121)⟩,⟨⟨Z568,(R Z4126 u107 107),Z568,Z568⟩,(R Z1392 u92 92),Z2330,Z3298⟩,⟨Z771,Z1582,Z2476,Z3637⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3930 u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R u84 Z1037 84) u92 92) u116 116),(R (R u100 Z1870 100) u116 116),Z2899⟩,⟨⟨Z471,Z4050,Z471,Z471⟩,(R u84 Z1227 84),(R u100 Z2056 100),(R u60 (R u52 Z3067 52) 60)⟩,⟨⟨(R Z614 u92 92),Z4153,(R Z614 u92 92),(R Z614 u92 92)⟩,(R u85 Z1482 85),Z2366,Z3327⟩,⟨Z787,Z1605,(R (R u114 Z2593 114) u116 116),Z3716⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z3951 u107 107),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,(R u21 Z1080 21),(R u37 Z1910 37),(R u57 Z2924 57)⟩,⟨⟨Z499,Z4070,Z499,Z499⟩,Z1309,(R Z2143 u44 44),(R Z3179 u64 64)⟩,⟨(R Z665 u69 69),Z1529,Z2382,Z3456⟩,⟨Z809,(R Z1653 u92 92),(R u37 (R u21 Z2720 21) 37),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R u1 Z849 1) 21),(R u100 Z1753 100),Z2823⟩,⟨⟨Z344,Z3977,Z344,Z344⟩,(R u85 Z1157 85),(R u101 Z1985 101),Z2946⟩,⟨⟨Z539,Z4099,Z539,Z539⟩,Z1364,(R (R Z2272 u107 107) u124 124),(R Z3235 u64 64)⟩,⟨Z723,Z1552,(R Z2429 u107 107),Z3578⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3911,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z970 84),(R u100 Z1848 100),Z2859⟩,⟨⟨(R u65 Z437 65),Z4035,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u84 Z1214 84),(R u100 Z2042 100),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R Z588 u44 44),(R Z4131 u107 107),(R Z588 u44 44),(R Z588 u44 44)⟩,(R u60 Z1398 60),Z2341,Z3305⟩,⟨Z775,Z1586,Z2484,Z3649⟩⟩,⟨⟨⟨Z139,Z3935,Z139,Z139⟩,(R (R (R u84 Z1041 84) u92 92) u116 116),(R u101 Z1889 101),(R Z2907 u116 116)⟩,⟨⟨Z478,(R Z4055 u107 107),Z478,Z478⟩,(R u57 Z1239 57),(R u57 Z2067 57),(R u57 Z3111 57)⟩,⟨⟨Z618,Z4159,Z618,Z618⟩,Z1496,Z2370,Z3337⟩,⟨Z791,Z1627,Z2613,Z3724⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3956,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,(R u85 Z1105 85),(R u101 Z1933 101),(R u121 Z2930 121)⟩,⟨⟨Z503,Z4075,Z503,Z503⟩,Z1313,Z2164,Z3183⟩,⟨(R Z670 u69 69),Z1536,Z2388,Z3501⟩,⟨Z813,(R Z1657 u92 92),(R u101 (R u85 Z2746 85) 101),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3895,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u114 (R u84 Z922 84) 114),(R u114 Z1758 114),Z2838⟩,⟨⟨(R Z352 u69 69),Z3985,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1168 85),(R u101 Z1995 101),(R u57 Z2952 57)⟩,⟨⟨Z546,(R Z4114 u107 107),Z546,Z546⟩,Z1379,(R u101 Z2310 101),Z3259⟩,⟨Z747,Z1559,(R (R Z2456 u44 44) u64 64),Z3614⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3919,(R u1 Z102 1),(R u1 Z102 1)⟩,Z980,(R u100 Z1857 100),(R u52 Z2866 52)⟩,⟨⟨(R u65 Z446 65),(R Z4040 u107 107),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1218,Z2046,(R u57 Z3012 57)⟩,⟨⟨Z592,Z4136,Z592,Z592⟩,Z1406,Z2348,(R Z3313 u124 124)⟩,⟨Z779,Z1591,(R u121 (R u114 Z2516 114) 121),Z3668⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3940,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1060 85),(R u101 Z1894 101),(R Z2911 u116 116)⟩,⟨⟨Z488,Z4060,Z488,Z488⟩,(R u121 Z1271 121),(R u121 Z2100 121),(R u121 Z3132 121)⟩,⟨⟨Z647,Z4164,Z647,Z647⟩,Z1512,Z2374,Z3388⟩,⟨Z795,(R Z1631 u64 64),(R Z2644 u116 116),Z3759⟩⟩,⟨⟨⟨Z284,Z3961,Z284,Z284⟩,(R u85 Z1109 85),(R u101 Z1938 101),(R u121 Z2934 121)⟩,⟨⟨Z507,Z4082,Z507,Z507⟩,Z1334,Z2168,Z3200⟩,⟨Z690,Z1540,Z2394,Z3522⟩,⟨Z817,(R u37 (R u1 Z1672 1) 37),(R u114 Z2791 114),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3901,(R u1 Z44 1),(R u1 Z44 1)⟩,Z926,Z1785,Z2842⟩,⟨⟨Z400,(R Z3997 u107 107),Z400,Z400⟩,Z1180,(R u101 Z1999 101),(R u121 Z2978 121)⟩,⟨⟨(R Z561 u107 107),Z4120,(R Z561 u107 107),(R Z561 u107 107)⟩,(R Z1388 u92 92),(R u101 Z2320 101),Z3263⟩,⟨Z751,Z1566,Z2463,Z3619⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3925,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u84 Z1018 84),(R u100 Z1866 100),(R Z2883 u64 64)⟩,⟨⟨Z455,Z4045,Z455,Z455⟩,Z1222,Z2051,(R u121 Z3036 121)⟩,⟨⟨Z598,Z4148,Z598,Z598⟩,(R u21 Z1449 21),Z2359,Z3319⟩,⟨Z783,Z1597,(R (R u114 Z2588 114) u116 116),Z3708⟩⟩,⟨⟨⟨Z178,Z3946,Z178,Z178⟩,(R u85 Z1073 85),(R u101 Z1901 101),(R u57 Z2918 57)⟩,⟨⟨Z495,Z4065,Z495,Z495⟩,(R Z1282 u81 81),(R Z2138 u44 44),(R u121 Z3144 121)⟩,⟨Z654,Z1518,Z2378,Z3433⟩,⟨Z805,Z1640,(R u52 (R (R (R Z2670 u20 20) u36 36) u50 50) 52),Z3764⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3967,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1128,Z1957,(R u121 Z2938 121)⟩,⟨⟨Z517,Z4086,Z517,Z517⟩,(R Z1338 u92 92),(R Z2193 u44 44),Z3207⟩,⟨Z700,Z1544,Z2402,Z3563⟩,⟨Z821,(R u101 (R u65 Z1698 65) 101),Z2795,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3879,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 (R u1 Z836 1) 21),(R u100 Z1749 100),Z2811⟩,⟨⟨Z334,Z3974,Z334,Z334⟩,(R u21 Z1142 21),(R u37 Z1969 37),(R u121 Z2943 121)⟩,⟨⟨Z531,Z4094,Z531,Z531⟩,Z1347,Z2262,(R Z3232 u64 64)⟩,⟨Z719,Z1549,Z2418,Z3572⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3907,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z967 84),(R Z1817 u107 107),Z2855⟩,⟨⟨Z405,Z4013,Z405,Z405⟩,Z1202,Z2025,Z2999⟩,⟨⟨Z577,(R Z4127 u107 107),Z577,Z577⟩,Z1393,Z2332,Z3299⟩,⟨Z772,Z1583,Z2478,Z3639⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3931,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R u84 Z1038 84) u116 116),(R u37 Z1873 37),Z2900⟩,⟨⟨Z472,Z4051,Z472,Z472⟩,Z1228,Z2057,(R (R (R u60 (R Z3075 u44 44) 60) u64 64) u188 188)⟩,⟨⟨(R Z615 u92 92),Z4154,(R Z615 u92 92),(R Z615 u92 92)⟩,(R u85 Z1487 85),Z2367,Z3328⟩,⟨Z788,Z1606,Z2594,Z3718⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3952,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u21 Z1085 21),(R u37 Z1911 37),(R u57 Z2925 57)⟩,⟨⟨Z500,Z4072,Z500,Z500⟩,Z1310,Z2147,(R Z3180 u64 64)⟩,⟨(R Z666 u69 69),Z1530,Z2383,Z3458⟩,⟨Z810,(R Z1654 u92 92),(R u101 (R u85 Z2736 85) 101),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,Z883,(R u114 (R u100 Z1754 100) 114),Z2824⟩,⟨⟨(R Z347 u69 69),Z3979,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1159 85),(R u101 Z1986 101),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z541,Z4100,Z541,Z541⟩,Z1365,(R u37 Z2278 37),(R Z3236 u64 64)⟩,⟨Z724,Z1553,(R Z2430 u107 107),Z3579⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3914,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z971 84),(R u100 Z1849 100),(R u52 Z2860 52)⟩,⟨⟨(R u65 Z440 65),Z4036,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u84 Z1215 84),(R u100 Z2043 100),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R Z589 u44 44),(R Z4132 u107 107),(R Z589 u44 44),(R Z589 u44 44)⟩,Z1400,Z2342,Z3306⟩,⟨Z776,Z1587,Z2485,Z3661⟩⟩,⟨⟨⟨Z141,Z3936,Z141,Z141⟩,(R u21 Z1045 21),(R u101 Z1890 101),(R Z2908 u116 116)⟩,⟨⟨Z479,Z4056,Z479,Z479⟩,(R u57 Z1242 57),(R u57 Z2076 57),(R u57 Z3112 57)⟩,⟨⟨Z621,Z4160,Z621,Z621⟩,Z1500,Z2371,Z3339⟩,⟨Z792,(R Z1628 u64 64),(R Z2641 u116 116),Z3742⟩⟩,⟨⟨⟨Z258,Z3957,Z258,Z258⟩,(R u85 Z1106 85),(R u101 Z1934 101),(R u121 Z2931 121)⟩,⟨⟨Z504,Z4077,Z504,Z504⟩,Z1314,Z2165,(R Z3184 u64 64)⟩,⟨Z671,Z1537,Z2389,Z3505⟩,⟨Z814,(R Z1658 u92 92),Z2753,Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3896,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u84 Z923 84),Z1765,Z2839⟩,⟨⟨Z363,Z3987,Z363,Z363⟩,(R u85 Z1169 85),(R u101 Z1996 101),(R u57 Z2953 57)⟩,⟨⟨Z550,Z4115,Z550,Z550⟩,Z1384,(R u101 Z2311 101),Z3260⟩,⟨Z748,Z1560,(R (R Z2458 u44 44) u64 64),Z3615⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3920,(R u1 Z103 1),(R u1 Z103 1)⟩,Z982,(R u100 Z1859 100),(R u52 Z2871 52)⟩,⟨⟨(R u65 Z447 65),Z4041,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u84 Z1219 84),(R u100 Z2048 100),(R u57 Z3013 57)⟩,⟨⟨Z593,Z4137,Z593,Z593⟩,(R u60 Z1407 60),Z2351,(R Z3315 u124 124)⟩,⟨Z780,Z1592,(R u114 Z2573 114),Z3670⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3941,(R u84 Z175 84),(R u84 Z175 84)⟩,(R u85 Z1062 85),(R u101 Z1895 101),(R u57 Z2914 57)⟩,⟨⟨Z489,Z4061,Z489,Z489⟩,(R u121 Z1274 121),(R u121 Z2109 121),(R u121 Z3137 121)⟩,⟨⟨Z648,Z4167,Z648,Z648⟩,Z1513,Z2375,Z3412⟩,⟨Z796,(R Z1632 u64 64),(R Z2645 u116 116),Z3760⟩⟩,⟨⟨⟨Z287,Z3964,Z287,Z287⟩,(R u85 Z1110 85),(R u101 Z1939 101),(R u121 Z2935 121)⟩,⟨⟨Z510,(R Z4083 u107 107),Z510,Z510⟩,(R Z1335 u92 92),Z2169,Z3204⟩,⟨Z694,Z1541,Z2398,Z3524⟩,⟨Z818,(R u37 (R u1 Z1677 1) 37),(R u114 Z2792 114),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3902,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u114 Z927 114),(R Z1788 u36 36),Z2849⟩,⟨⟨Z401,Z3999,Z401,Z401⟩,Z1182,(R u101 Z2000 101),(R u121 Z2979 121)⟩,⟨⟨(R Z563 u107 107),Z4122,(R Z563 u107 107),(R Z563 u107 107)⟩,(R Z1389 u92 92),(R u101 Z2322 101),Z3292⟩,⟨Z753,Z1572,Z2468,Z3620⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3926,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u84 Z1021 84),(R (R u100 Z1867 100) u116 116),Z2887⟩,⟨⟨Z459,Z4046,Z459,Z459⟩,Z1223,Z2052,(R u121 Z3038 121)⟩,⟨⟨Z600,Z4149,Z600,Z600⟩,(R u85 Z1475 85),Z2361,Z3321⟩,⟨Z784,Z1598,(R (R u114 Z2589 114) u116 116),Z3710⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3947,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2919 57)⟩,⟨⟨Z496,Z4066,Z496,Z496⟩,Z1288,(R Z2140 u44 44),(R u121 Z3150 121)⟩,⟨Z656,Z1519,Z2379,Z3434⟩,⟨Z806,Z1641,(R u37 (R u21 Z2710 21) 37),Z3793⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3968,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1129,Z1958,(R u121 Z2939 121)⟩,⟨⟨Z518,Z4089,Z518,Z518⟩,Z1339,(R Z2194 u44 44),Z3208⟩,⟨Z701,Z1545,Z2411,Z3564⟩,⟨Z822,(R u101 (R u65 Z1703 65) 101),(R u114 Z2796 114),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3880,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R u1 Z842 1) 21),(R u114 (R u100 Z1750 100) 114),Z2814⟩,⟨⟨Z335,Z3975,Z335,Z335⟩,(R u21 Z1144 21),(R u37 Z1970 37),(R u121 Z2944 121)⟩,⟨⟨Z532,Z4095,Z532,Z532⟩,Z1362,(R u100 Z2264 100),(R Z3233 u64 64)⟩,⟨Z720,Z1550,Z2424,Z3574⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3908 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z968 84),(R u100 Z1845 100),Z2856⟩,⟨⟨(R u1 Z408 1),Z4015,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1205 u20 20),Z2031,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z586,(R Z4128 u107 107),Z586,Z586⟩,Z1395,Z2335,Z3300⟩,⟨Z773,Z1584,Z2482,Z3642⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3933,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R u84 Z1039 84) u92 92) u116 116),(R u37 Z1878 37),Z2901⟩,⟨⟨Z475,Z4052,Z475,Z475⟩,Z1232,Z2061,Z3105⟩,⟨⟨(R Z616 u92 92),Z4155,(R Z616 u92 92),(R Z616 u92 92)⟩,(R u85 Z1488 85),Z2368,Z3331⟩,⟨Z789,Z1609,(R u52 Z2600 52),Z3719⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3954,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1103 85),(R u37 Z1913 37),(R u57 Z2928 57)⟩,⟨⟨Z501,Z4073,Z501,Z501⟩,Z1311,Z2156,(R Z3181 u64 64)⟩,⟨(R Z668 u69 69),Z1532,Z2386,Z3467⟩,⟨Z811,(R Z1655 u92 92),(R u101 (R u85 Z2742 85) 101),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z920 84),(R u114 Z1755 114),Z2829⟩,⟨⟨(R Z348 u69 69),Z3980,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1166 85),(R u101 Z1987 101),(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z543,Z4101,Z543,Z543⟩,Z1366,(R u37 Z2287 37),Z3247⟩,⟨Z730,Z1556,(R Z2434 u107 107),Z3602⟩⟩,⟨⟨⟨Z87,Z3916,Z87,Z87⟩,(R u84 Z972 84),(R u100 Z1853 100),Z2862⟩,⟨⟨(R u65 Z441 65),Z4037,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1216,(R u100 Z2044 100),(R u57 Z3010 57)⟩,⟨⟨(R Z590 u44 44),Z4134,(R Z590 u44 44),(R Z590 u44 44)⟩,(R u60 Z1401 60),Z2343,Z3310⟩,⟨Z777,Z1588,Z2486,Z3663⟩⟩,⟨⟨⟨Z172,Z3938,Z172,Z172⟩,(R u21 Z1053 21),(R u101 Z1891 101),Z2909⟩,⟨⟨Z480,Z4058,Z480,Z480⟩,(R u121 Z1265 121),(R u57 Z2080 57),(R u57 Z3117 57)⟩,⟨⟨Z622,Z4161,Z622,Z622⟩,Z1507,Z2372,Z3341⟩,⟨Z793,(R Z1629 u64 64),(R Z2642 u116 116),Z3756⟩⟩,⟨⟨⟨Z261,Z3959,Z261,Z261⟩,(R u85 Z1107 85),(R u101 Z1936 101),(R u121 Z2932 121)⟩,⟨⟨Z505,Z4078,Z505,Z505⟩,Z1319,Z2166,Z3198⟩,⟨Z681,Z1538,Z2390,Z3519⟩,⟨Z815,Z1659,(R Z2776 u50 50),Z3835⟩⟩⟩,⟨⟨⟨⟨Z35,Z3897,Z35,Z35⟩,(R u114 (R u84 Z924 84) 114),Z1782,Z2840⟩,⟨⟨Z366,Z3990,Z366,Z366⟩,(R u85 Z1170 85),(R u101 Z1997 101),(R u57 Z2956 57)⟩,⟨⟨Z555,Z4117,Z555,Z555⟩,Z1385,(R u101 Z2313 101),Z3261⟩,⟨Z749,Z1561,(R (R Z2460 u44 44) u64 64),Z3616⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3923,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z988 u81 81),(R u100 Z1862 100),(R u52 Z2872 52)⟩,⟨⟨(R u65 Z449 65),Z4043,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u84 Z1220 84),(R u100 Z2049 100),(R u57 Z3014 57)⟩,⟨⟨Z595,Z4139,Z595,Z595⟩,(R u60 Z1410 60),Z2356,Z3317⟩,⟨Z781,Z1595,(R u114 Z2574 114),Z3689⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3944,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1066 85),(R u101 Z1896 101),(R u57 Z2915 57)⟩,⟨⟨Z491,Z4063,Z491,Z491⟩,(R u121 Z1277 121),(R Z2112 u107 107),(R u121 Z3138 121)⟩,⟨Z650,Z1516,Z2376,Z3424⟩,⟨Z797,Z1634,Z2646,Z3762⟩⟩,⟨⟨⟨Z288,Z3965,Z288,Z288⟩,(R u85 Z1111 85),(R u101 Z1940 101),(R u121 Z2936 121)⟩,⟨⟨Z512,(R Z4084 u107 107),Z512,Z512⟩,(R Z1336 u92 92),(R Z2191 u44 44),Z3205⟩,⟨Z697,Z1542,Z2399,Z3525⟩,⟨Z819,(R u37 (R u1 Z1678 1) 37),Z2793,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3903,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u114 Z929 114),(R u100 Z1797 100),Z2850⟩,⟨⟨Z402,Z4003,Z402,Z402⟩,Z1190,Z2009,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R Z564 u107 107),Z4123,(R Z564 u107 107),(R Z564 u107 107)⟩,(R Z1390 u92 92),Z2325,Z3293⟩,⟨Z755,Z1577,Z2472,Z3632⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3927,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u84 Z1027 84),(R (R u100 Z1868 100) u116 116),Z2888⟩,⟨⟨Z466,Z4048,Z466,Z466⟩,(R u84 Z1225 84),(R u100 Z2054 100),(R u121 Z3040 121)⟩,⟨⟨(R Z612 u92 92),Z4150,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u85 Z1478 85),Z2362,Z3322⟩,⟨Z785,Z1599,(R (R u114 Z2590 114) u116 116),Z3713⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3948,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1076,(R u37 Z1907 37),(R u57 Z2921 57)⟩,⟨⟨Z497,Z4068,Z497,Z497⟩,Z1294,(R Z2141 u44 44),Z3155⟩,⟨Z657,Z1524,Z2380,Z3437⟩,⟨Z807,Z1646,(R u37 (R u21 Z2716 21) 37),Z3816⟩⟩,⟨⟨⟨Z305,Z3970,Z305,Z305⟩,(R u21 Z1130 21),(R u37 Z1959 37),(R u121 Z2940 121)⟩,⟨⟨Z519,Z4090,Z519,Z519⟩,(R Z1340 u92 92),(R Z2195 u44 44),Z3209⟩,⟨Z702,Z1546,Z2412,Z3566⟩,⟨Z824,(R u101 (R u65 Z1704 65) 101),(R u114 Z2797 114),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R u1 Z847 1) 21),(R u114 (R u100 Z1752 100) 114),Z2815⟩,⟨⟨Z343,Z3976,Z343,Z343⟩,(R u85 Z1156 85),(R u37 Z1972 37),(R u121 Z2945 121)⟩,⟨⟨Z533,Z4096,Z533,Z533⟩,Z1363,(R u100 Z2267 100),(R Z3234 u64 64)⟩,⟨Z721,Z1551,Z2428,Z3575⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3909,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z969 84),(R u100 Z1846 100),Z2858⟩,⟨⟨(R u65 Z434 65),Z4034,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u84 Z1213 84),(R Z2034 u36 36),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R Z587 u44 44),(R Z4129 u107 107),(R Z587 u44 44),(R Z587 u44 44)⟩,Z1397,Z2340,Z3304⟩,⟨Z774,Z1585,Z2483,Z3645⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3934,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R u84 Z1040 84) u92 92) u116 116),(R u37 (R Z1888 u5 5) 37),(R Z2906 u116 116)⟩,⟨⟨Z477,Z4054,Z477,Z477⟩,Z1235,Z2064,(R u57 Z3106 57)⟩,⟨⟨(R Z617 u92 92),Z4158,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u85 Z1490 85),Z2369,Z3333⟩,⟨Z790,Z1612,(R u52 Z2604 52),Z3722⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3955,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R u85 Z1104 85),(R u101 Z1932 101),(R u57 Z2929 57)⟩,⟨⟨Z502,Z4074,Z502,Z502⟩,Z1312,Z2158,(R Z3182 u64 64)⟩,⟨(R Z669 u69 69),Z1533,Z2387,Z3500⟩,⟨Z812,Z1656,(R u101 (R u85 Z2745 85) 101),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u84 Z921 84),Z1756,Z2837⟩,⟨⟨(R Z349 u69 69),Z3983,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1167 85),(R u101 Z1988 101),(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨Z544,Z4102,Z544,Z544⟩,Z1367,(R u101 Z2304 101),Z3258⟩,⟨Z746,Z1558,Z2435,Z3610⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3918,(R u1 Z101 1),(R u1 Z101 1)⟩,Z979,(R u100 Z1855 100),(R u52 Z2865 52)⟩,⟨⟨(R u65 Z443 65),Z4039,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1217,Z2045,(R u57 Z3011 57)⟩,⟨⟨(R Z591 u44 44),Z4135,(R Z591 u44 44),(R Z591 u44 44)⟩,(R u60 Z1404 60),Z2345,(R Z3311 u124 124)⟩,⟨Z778,Z1589,Z2487,Z3665⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3939,(R u84 Z173 84),(R u84 Z173 84)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1892 101),(R Z2910 u116 116)⟩,⟨⟨Z486,Z4059,Z486,Z486⟩,(R u121 Z1268 121),(R u121 Z2096 121),(R u57 Z3118 57)⟩,⟨⟨Z645,Z4163,Z645,Z645⟩,Z1511,Z2373,Z3385⟩,⟨Z794,(R Z1630 u64 64),(R Z2643 u116 116),Z3758⟩⟩,⟨⟨⟨Z262,Z3960,Z262,Z262⟩,(R u85 Z1108 85),(R u101 Z1937 101),(R u121 Z2933 121)⟩,⟨⟨Z506,Z4081,Z506,Z506⟩,Z1331,Z2167,Z3199⟩,⟨Z687,Z1539,Z2392,Z3521⟩,⟨Z816,(R u37 (R u1 Z1666 1) 37),(R u114 Z2790 114),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3898,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u114 (R u84 Z925 84) 114),Z1783,Z2841⟩,⟨⟨Z399,Z3995,Z399,Z399⟩,(R u85 Z1171 85),(R u101 Z1998 101),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R Z560 u107 107),Z4119,(R Z560 u107 107),(R Z560 u107 107)⟩,Z1387,(R u101 Z2317 101),Z3262⟩,⟨Z750,Z1563,(R (R Z2461 u44 44) u64 64),Z3617⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3924,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u84 Z1016 84),(R (R u100 Z1865 100) u116 116),(R u52 Z2878 52)⟩,⟨⟨(R u65 Z450 65),Z4044,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u84 Z1221 84),(R u100 Z2050 100),(R u57 Z3015 57)⟩,⟨⟨Z596,Z4140,Z596,Z596⟩,(R u60 Z1413 60),Z2358,Z3318⟩,⟨Z782,Z1596,(R u114 Z2586 114),Z3707⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),Z3945,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,(R u85 Z1068 85),(R u101 Z1898 101),(R u57 Z2917 57)⟩,⟨⟨Z492,Z4064,Z492,Z492⟩,(R u121 Z1280 121),Z2117,(R u121 Z3143 121)⟩,⟨Z651,Z1517,Z2377,Z3432⟩,⟨Z804,Z1635,(R u60 (R u52 Z2652 52) 60),Z3763⟩⟩,⟨⟨⟨Z289,Z3966,Z289,Z289⟩,(R u85 Z1112 85),(R u101 Z1941 101),(R u121 Z2937 121)⟩,⟨⟨Z513,Z4085,Z513,Z513⟩,(R Z1337 u92 92),(R Z2192 u44 44),Z3206⟩,⟨Z698,Z1543,Z2401,Z3550⟩,⟨Z820,(R u101 (R u65 Z1692 65) 101),Z2794,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3904,(R u65 Z64 65),(R u65 Z64 65)⟩,Z936,(R u100 Z1798 100),Z2851⟩,⟨⟨Z403,Z4006,Z403,Z403⟩,Z1191,Z2011,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z565,(R Z4124 u107 107),Z565,Z565⟩,(R Z1391 u92 92),Z2329,Z3294⟩,⟨Z757,Z1580,Z2475,Z3635⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3929,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R u84 Z1036 84) u92 92),(R (R u100 Z1869 100) u116 116),Z2889⟩,⟨⟨Z469,Z4049,Z469,Z469⟩,(R u84 Z1226 84),(R u100 Z2055 100),(R u60 (R u52 Z3061 52) 60)⟩,⟨⟨Z613,Z4152,Z613,Z613⟩,(R u85 Z1481 85),Z2365,Z3325⟩,⟨Z786,Z1603,(R (R u114 Z2591 114) u116 116),Z3715⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3950,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1078 21),(R u37 Z1909 37),(R u57 Z2922 57)⟩,⟨⟨Z498,(R Z4069 u107 107),Z498,Z498⟩,Z1300,Z2142,Z3158⟩,⟨Z660,Z1527,Z2381,Z3439⟩,⟨Z808,Z1647,(R u37 (R u21 Z2719 21) 37),Z3820⟩⟩,⟨⟨⟨(R Z323 u5 5),(R Z3971 u107 107),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1133 21),(R u37 Z1961 37),(R u121 Z2941 121)⟩,⟨⟨Z522,Z4092,Z522,Z522⟩,Z1341,Z2196,Z3210⟩,⟨Z707,Z1547,Z2416,Z3569⟩,⟨Z825,Z1712,Z2803,Z3876⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
