import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2512152 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 106115691372719) (lf 3227907) (lf 141838207991812)) (node (lf 12282175639) (lf 12396644407632502292496) (lf 126458870415456) (lf 12282175639)) (node (lf 127005875314855) (lf 14967070935) (lf 127005875314855) (lf 127005875314855)) (node (lf 1499315) (lf 1080995317645164718) (lf 1499315) (lf 1499315))) (node (node (lf 11208302727) (lf 35738154827808) (lf 3162443) (lf 11208302727)) (node (lf 7969822190145161576596) (lf 120960776290500) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1433773) (lf 9445746396616225063072) (lf 1433773) (lf 1433773)) (node (lf 4161200150) (lf 2023635) (lf 4161200150) (lf 4161200150))) (node (node (lf 112161729912964) (lf 127008023044231) (lf 100065222246416) (lf 112161729912964)) (node (lf 6509830169) (lf 9076798001593970114710) (lf 6509830169) (lf 6509830169)) (node (lf 7449600047) (lf 9076870068535266164902) (lf 7449600047) (lf 7449600047)) (node (lf 12953526441) (lf 2056379) (lf 12953526441) (lf 12953526441))) (node (node (lf 10268876947) (lf 7449747535) (lf 139649252048936) (lf 10268876947)) (node (lf 1351717) (lf 15101305037) (lf 1351717) (lf 1351717)) (node (lf 35737416572945) (lf 16175177901) (lf 35737416572945) (lf 35737416572945)) (node (lf 12953559227) (lf 9445881521099734106334) (lf 12953559227) (lf 12953559227)))) (node (node (node (lf 1409359877) (lf 17114341567) (lf 3350935) (lf 1409359877)) (node (lf 118209782161559) (lf 132506252353741) (lf 139654083887216) (lf 118209782161559)) (node (lf 127005338427527) (lf 17114587351) (lf 127005338427527) (lf 127005338427527)) (node (lf 12685041829) (lf 508967238281003088) (lf 12685041829) (lf 12685041829))) (node (node (lf 13355901063) (lf 9445602264933595480224) (lf 3342667) (lf 13355901063)) (node (lf 14698373275) (lf 120960776175764) (lf 14698373275) (lf 14698373275)) (node (lf 7315267629) (lf 129757943185572) (lf 7315267629) (lf 7315267629)) (node (lf 7010591510958326464662) (lf 2056371) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 44532435656713) (lf 1794253) (lf 139647641436176) (lf 44532435656713)) (node (lf 53328528744465) (lf 123159866687640) (lf 53328528744465) (lf 53328528744465)) (node (lf 12819226791) (lf 62129454243881) (lf 12819226791) (lf 12819226791)) (node (lf 864792845495894168) (lf 140754267504860) (lf 864792845495894168) (lf 864792845495894168))) (node (node (lf 1220741) (lf 14966972615) (lf 131953610063926) (lf 1220741)) (node (lf 1384613) (lf 69825498701915) (lf 1384613) (lf 1384613)) (node (lf 91882494582086001678942224) (lf 69826572574823) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12953559213) (lf 9445881518900173848766) (lf 12953559213) (lf 12953559213)))) (node (node (node (lf 13221601413) (lf 12819292335) (lf 3162411) (lf 13221601413)) (node (lf 12282159239) (lf 1794259) (lf 12282159239) (lf 12282159239)) (node (lf 468400752277372964) (lf 53332690051153) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 12684927125) (lf 132507192107217) (lf 12684927125) (lf 12684927125))) (node (node (lf 22541666164741) (lf 1613957) (lf 3309933) (lf 22541666164741)) (node (lf 10805797015) (lf 6308945942) (lf 10805797015) (lf 10805797015)) (node (lf 15906250925) (lf 60480119693382) (lf 15906250925) (lf 15906250925)) (node (lf 9076653869361651826838) (lf 17114783975) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 7674638256168252850312) (lf 7315529805) (lf 139648178307096) (lf 7674638256168252850312)) (node (lf 12953329817) (lf 16846119067) (lf 12953329817) (lf 12953329817)) (node (lf 16040452239) (lf 15638257833) (lf 16040452239) (lf 16040452239)) (node (lf 16845873339) (lf 140753327849660) (lf 16845873339) (lf 16845873339))) (node (node (lf 30238247673863) (lf 14966972559) (lf 126456722931776) (lf 30238247673863)) (node (lf 1368103) (lf 69825364451415) (lf 1368103) (lf 1368103)) (node (lf 132504104607919) (lf 132507192058063) (lf 132504104607919) (lf 132504104607919)) (node (lf 69823350956091) (lf 17249067201) (lf 69823350956091) (lf 69823350956091)))) (node (node (node (lf 4764803079) (lf 1581121) (lf 3178801) (lf 4764803079)) (node (lf 17593863946260) (lf 14161584277) (lf 17593863946260) (lf 17593863946260)) (node (lf 8560118005452542083208) (lf 53332488618016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 103366039732372) (lf 9445818464107210014896) (lf 103366039732372) (lf 103366039732372))) (node (node (lf 92919001325701) (lf 1468229558850871302) (lf 3187075) (lf 92919001325701)) (node (lf 999903581619568790) (lf 8191327264458147414166) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1433647) (lf 131407143297191) (lf 1433647) (lf 1433647)) (node (lf 12416639129) (lf 16577781943) (lf 12416639129) (lf 12416639129))) (node (node (lf 1220629) (lf 15906611405) (lf 117659019165736) (lf 1220629)) (node (lf 15101075617) (lf 6510321741) (lf 15101075617) (lf 15101075617)) (node (lf 62126769446959) (lf 1974509) (lf 62126769446959) (lf 62126769446959)) (node (lf 1548349) (lf 8523595838) (lf 1548349) (lf 1548349))) (node (node (lf 10268893331) (lf 62128917192783) (lf 1835104) (lf 10268893331)) (node (lf 100617059377319) (lf 140202833862871) (lf 100617059377319) (lf 100617059377319)) (node (lf 106114751766673) (lf 132507191861423) (lf 106114751766673) (lf 106114751766673)) (node (lf 11732696719070832541742) (lf 1157564758318907584) (lf 11732696719070832541742) (lf 11732696719070832541742))))) (node (node (node (node (lf 1204359) (lf 12953575607) (lf 3252619) (lf 1204359)) (node (lf 14429659287) (lf 12396716465226540220432) (lf 139653010145376) (lf 14429659287)) (node (lf 127004935774343) (lf 17114587355) (lf 127004935774343) (lf 127004935774343)) (node (lf 1532083) (lf 1144046262788145326) (lf 1532083) (lf 1532083))) (node (node (lf 13355786375) (lf 7121298999747529801888) (lf 3195211) (lf 13355786375)) (node (lf 7969822186296669536392) (lf 120960776290452) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12483674284) (lf 1892579) (lf 12483674284) (lf 12483674284)) (node (lf 3691298838) (lf 2023603) (lf 3691298838) (lf 3691298838))) (node (node (lf 9731956871) (lf 117661570228358) (lf 105562780467216) (lf 9731956871)) (node (lf 6509830161) (lf 15101272279) (lf 6509830161) (lf 6509830161)) (node (lf 11879702695) (lf 9076870067985174806694) (lf 11879702695) (lf 11879702695)) (node (lf 12953526425) (lf 17114816731) (lf 12953526425) (lf 12953526425))) (node (node (lf 1220755) (lf 7449731143) (lf 105565330604086) (lf 1220755)) (node (lf 11611218085) (lf 1810637) (lf 11611218085) (lf 11611218085)) (node (lf 62126769446953) (lf 1941709) (lf 62126769446953) (lf 62126769446953)) (node (lf 1548475) (lf 9445881521099734106302) (lf 1548475) (lf 1548475)))) (node (node (node (lf 9463472261) (lf 12819325111) (lf 3178761) (lf 9463472261)) (node (lf 12282159251) (lf 1080987069898670284) (lf 12282159251) (lf 12282159251)) (node (lf 127005875298439) (lf 17114587343) (lf 127005875298439) (lf 127005875298439)) (node (lf 12013838485) (lf 508967238281003056) (lf 12013838485) (lf 12013838485))) (node (node (lf 13356032135) (lf 9445602264933327044768) (lf 3211601) (lf 13356032135)) (node (lf 270233571573268492) (lf 1761367) (lf 270233571573268492) (lf 270233571573268492)) (node (lf 7315234853) (lf 127558517031076) (lf 7315234853) (lf 7315234853)) (node (lf 9076653869361651925158) (lf 1859763) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 7674566190327676371080) (lf 1794255) (lf 92369177608216) (lf 7674566190327676371080)) (node (lf 53330676293657) (lf 1794139) (lf 53330676293657) (lf 53330676293657)) (node (lf 11745419407) (lf 7047274537) (lf 11745419407) (lf 11745419407)) (node (lf 4228358203) (lf 140754267504828) (lf 4228358203) (lf 4228358203))) (node (node (lf 1237015) (lf 16040714439) (lf 139650191573046) (lf 1237015)) (node (lf 11342749829) (lf 53332690001999) (lf 11342749829) (lf 11342749829)) (node (lf 106114751783081) (lf 62129856897071) (lf 106114751783081) (lf 106114751783081)) (node (lf 1548461) (lf 9408965512754617893054) (lf 1548461) (lf 1548461)))) (node (node (node (lf 11074183301) (lf 140200551833775) (lf 3195179) (lf 11074183301)) (node (lf 14429642887) (lf 1728659) (lf 14429642887) (lf 14429642887)) (node (lf 468400752277356552) (lf 53332622934096) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 103366442500260) (lf 141303419347177) (lf 103366442500260) (lf 103366442500260))) (node (node (lf 22541666230281) (lf 1630279) (lf 3342701) (lf 22541666230281)) (node (lf 10805797007) (lf 5839044630) (lf 10805797007) (lf 10805797007)) (node (lf 12684992677) (lf 60480119693350) (lf 12684992677) (lf 12684992677)) (node (lf 9076653868811560468630) (lf 17114783959) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 10134659219) (lf 7315628109) (lf 100066832859176) (lf 10134659219)) (node (lf 15100813465) (lf 9224371956933029675162) (lf 15100813465) (lf 15100813465)) (node (lf 8781505959783715618958) (lf 16175145129) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16845889723) (lf 2089087) (lf 16845889723) (lf 16845889723))) (node (node (lf 47830433718279) (lf 16040714383) (lf 131954281152576) (lf 47830433718279)) (node (lf 56628003282983) (lf 123710025195735) (lf 56628003282983) (lf 56628003282983)) (node (lf 132503030849681) (lf 132507192058031) (lf 132503030849681) (lf 132503030849681)) (node (lf 35738356211759) (lf 17248952545) (lf 35738356211759) (lf 35738356211759)))) (node (node (node (lf 4764917767) (lf 35738289143856) (lf 3211583) (lf 4764917767)) (node (lf 17593863946248) (lf 14832836757) (lf 17593863946248) (lf 17593863946248)) (node (lf 8560118009301034123400) (lf 9445746397716005191888) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 103366442385556) (lf 9445818464107209818288) (lf 103366442385556) (lf 103366442385556))) (node (node (lf 92919001391241) (lf 127008023109831) (lf 3219847) (lf 92919001391241)) (node (lf 999903581619536014) (lf 9076798002144061571222) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 4228259887) (lf 9076870068535266394278) (lf 4228259887) (lf 4228259887)) (node (lf 106115288719529) (lf 16577650871) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 1677893651) (lf 15906480269) (lf 123156577386536) (lf 1677893651)) (node (lf 106113677861009) (lf 15101305051) (lf 106113677861009) (lf 106113677861009)) (node (lf 35737416605737) (lf 16175177933) (lf 35737416605737) (lf 35737416605737)) (node (lf 4362575931) (lf 69826371108926) (lf 4362575931) (lf 4362575931))) (node (node (lf 100615582834835) (lf 62128917192781) (lf 1884262) (lf 100615582834835)) (node (lf 96218610196615) (lf 15101321431) (lf 96218610196615) (lf 96218610196615)) (node (lf 132504104607917) (lf 140203773452463) (lf 132504104607917) (lf 132504104607917)) (node (lf 106115691405495) (lf 3162371) (lf 106115691405495) (lf 106115691405495))))) (node (node (node (node (lf 9798992004) (lf 12953575599) (lf 3293443) (lf 9798992004)) (node (lf 100615582834823) (lf 132506252353743) (lf 131956831289446) (lf 100615582834823)) (node (lf 100617059360903) (lf 140202699579599) (lf 100617059360903) (lf 100617059360903)) (node (lf 1466515) (lf 1974385) (lf 1466515) (lf 1466515))) (node (node (lf 11208351879) (lf 9445602264933595545776) (lf 3244363) (lf 11208351879)) (node (lf 1269787) (lf 118761350267028) (lf 1269787) (lf 1269787)) (node (lf 1417261) (lf 15906414757) (lf 1417261) (lf 1417261)) (node (lf 34088551759894) (lf 2056419) (lf 34088551759894) (lf 34088551759894))) (node (node (lf 13892722831) (lf 126457663250566) (lf 1179664) (lf 13892722831)) (node (lf 6510092321) (lf 14564384921) (lf 6510092321) (lf 6510092321)) (node (lf 12819243183) (lf 1908841) (lf 12819243183) (lf 12819243183)) (node (lf 12416524441) (lf 17114816699) (lf 12416524441) (lf 12416524441))) (node (node (lf 10268876933) (lf 14027448519) (lf 1490998) (lf 10268876933)) (node (lf 11611218085) (lf 1826911) (lf 11611218085) (lf 11611218085)) (node (lf 62125695639569) (lf 1941677) (lf 62125695639569) (lf 62125695639569)) (node (lf 12953559213) (lf 9445881521099733975230) (lf 12953559213) (lf 12953559213)))) (node (node (node (lf 10000343173) (lf 140200551866551) (lf 3211529) (lf 10000343173)) (node (lf 14429642899) (lf 1080978823360118928) (lf 14429642899) (lf 14429642899)) (node (lf 1035923583082487942) (lf 9371954918371161194702) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12685090965) (lf 508967238012370992) (lf 12685090965) (lf 12685090965))) (node (node (lf 1122313) (lf 9445602263833815416992) (lf 3318163) (lf 1122313)) (node (lf 414364153214615572) (lf 52232641372183) (lf 414364153214615572) (lf 414364153214615572)) (node (lf 7315365933) (lf 129757540286628) (lf 7315365933) (lf 7315365933)) (node (lf 9076653869361651925142) (lf 1728691) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 7674638247921714299016) (lf 14631420108) (lf 1245208) (lf 7674638247921714299016)) (node (lf 53330676293649) (lf 51683221266458) (lf 53330676293649) (lf 53330676293649)) (node (lf 16040452263) (lf 7584161833) (lf 16040452263) (lf 16040452263)) (node (lf 4228341787) (lf 140754267373756) (lf 4228341787) (lf 4228341787))) (node (node (lf 30238247673875) (lf 13893165199) (lf 1572928) (lf 30238247673875)) (node (lf 1417381) (lf 69825498701911) (lf 1417381) (lf 1417381)) (node (lf 132503030849705) (lf 69826572574799) (lf 132503030849705) (lf 132503030849705)) (node (lf 1564735) (lf 17249067249) (lf 1564735) (lf 1564735)))) (node (node (node (lf 13221666949) (lf 17114325175) (lf 3309867) (lf 13221666949)) (node (lf 14429905047) (lf 14698602707) (lf 14429905047) (lf 14429905047)) (node (lf 6789194545579406164104) (lf 53332622934048) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 103366442500244) (lf 141303419347121) (lf 103366442500244) (lf 103366442500244))) (node (node (lf 9740061023700435124228) (lf 56630687883271) (lf 3244399) (lf 9740061023700435124228)) (node (lf 12819112091) (lf 51682885550102) (lf 12819112091) (lf 12819112091)) (node (lf 15906349229) (lf 57181517430822) (lf 15906349229) (lf 15906349229)) (node (lf 12953526455) (lf 17114783927) (lf 12953526455) (lf 12953526455))) (node (node (lf 14161191059) (lf 15906513101) (lf 105564391079976) (lf 14161191059)) (node (lf 12953329809) (lf 1810525) (lf 12953329809) (lf 12953329809)) (node (lf 1450033) (lf 1941613) (lf 1450033) (lf 1450033)) (node (lf 12550824091) (lf 8523726942) (lf 12550824091) (lf 12550824091))) (node (node (lf 47832447000599) (lf 8781650092566125265038) (lf 139650862661696) (lf 47832447000599)) (node (lf 56628540153895) (lf 15101321435) (lf 56628540153895) (lf 56628540153895)) (node (lf 106114751766697) (lf 140203907735759) (lf 106114751766697) (lf 106114751766697)) (node (lf 69823350956087) (lf 17248952513) (lf 69823350956087) (lf 69823350956087)))) (node (node (node (lf 4765048839) (lf 35738289143840) (lf 3227975) (lf 4765048839)) (node (lf 17593863929864) (lf 14564237461) (lf 17593863929864) (lf 17593863929864)) (node (lf 8560118009301034107016) (lf 9445746397716005191840) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1499191) (lf 2056439) (lf 1499191) (lf 1499191))) (node (node (lf 756688309476966532) (lf 118211393151111) (lf 83572547584016) (lf 756688309476966532)) (node (lf 1318945) (lf 9076770979996205891734) (lf 1318945) (lf 1318945)) (node (lf 7449485359) (lf 8781695141208057757862) (lf 7449485359) (lf 7449485359)) (node (lf 106115288719513) (lf 2089211) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 1677893637) (lf 5436465223) (lf 126455112319016) (lf 1677893637)) (node (lf 123708011454609) (lf 1810651) (lf 123708011454609) (lf 123708011454609)) (node (lf 35737416605713) (lf 16175177901) (lf 35737416605713) (lf 35737416605713)) (node (lf 4362575917) (lf 140204578824415) (lf 4362575917) (lf 4362575917))) (node (node (lf 118207768879251) (lf 53331750395921) (lf 1966192) (lf 118207768879251)) (node (lf 127005338443943) (lf 17114603743) (lf 127005338443943) (lf 127005338443943)) (node (lf 132504104607913) (lf 131407143362735) (lf 132504104607913) (lf 132504104607913)) (node (lf 12953575611) (lf 3187075) (lf 12953575611) (lf 12953575611))))) (node (node (node (node (lf 872488965) (lf 140200686117039) (lf 3326211) (lf 872488965)) (node (lf 118207768879239) (lf 132505178595473) (lf 139653412798566) (lf 118207768879239)) (node (lf 127005875364007) (lf 14967038159) (lf 127005875364007) (lf 127005875364007)) (node (lf 12550824083) (lf 62129856716849) (lf 12550824083) (lf 12550824083))) (node (node (lf 13355835527) (lf 9445602264933595545760) (lf 3293515) (lf 13355835527)) (node (lf 12550627475) (lf 120960373522580) (lf 12550627475) (lf 12550627475)) (node (lf 4094042157) (lf 129757943185604) (lf 4094042157) (lf 4094042157)) (node (lf 101717107859607) (lf 2056403) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 13892968591) (lf 181425459019852) (lf 126453501706256) (lf 13892968591)) (node (lf 35736342700049) (lf 15101272217) (lf 35736342700049) (lf 35736342700049)) (node (lf 16040468655) (lf 7584161895) (lf 16040468655) (lf 16040468655)) (node (lf 106115288604825) (lf 16846266589) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 1253525) (lf 14966989007) (lf 123157516910646) (lf 1253525)) (node (lf 11342749829) (lf 53332690034775) (lf 11342749829) (lf 11342749829)) (node (lf 62126769446929) (lf 1957999) (lf 62126769446929) (lf 62126769446929)) (node (lf 1581245) (lf 9445881521099197104318) (lf 1581245) (lf 1581245)))) (node (node (node (lf 11074084997) (lf 17114325179) (lf 3178765) (lf 11074084997)) (node (lf 118209782145171) (lf 1761491) (lf 118209782145171) (lf 118209782145171)) (node (lf 1384489) (lf 1843297) (lf 1384489) (lf 1384489)) (node (lf 12416491669) (lf 508966138500743216) (lf 12416491669) (lf 12416491669))) (node (node (lf 13745036271621) (lf 1679557) (lf 3178861) (lf 13745036271621)) (node (lf 414364153214615564) (lf 6308945990) (lf 414364153214615564) (lf 414364153214615564)) (node (lf 11879686309) (lf 61029808136231) (lf 11879686309) (lf 11879686309)) (node (lf 9076626847213796245654) (lf 1126035161941164210) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 7674638256168252850316) (lf 6241787981) (lf 131951596797976) (lf 7674638256168252850316)) (node (lf 10805780625) (lf 16846135515) (lf 10805780625) (lf 10805780625)) (node (lf 16040583343) (lf 16175145191) (lf 16040583343) (lf 16040583343)) (node (lf 12819341499) (lf 137454792966332) (lf 12819341499) (lf 12819341499))) (node (node (lf 47830433718291) (lf 16040845519) (lf 123158187999296) (lf 47830433718291)) (node (lf 1351813) (lf 69825498701903) (lf 1351813) (lf 1351813)) (node (lf 106114751783057) (lf 13503521126143398363182) (lf 106114751783057) (lf 106114751783057)) (node (lf 35738356244535) (lf 17249067233) (lf 35738356244535) (lf 35738356244535)))) (node (node (node (lf 2617319431) (lf 17114325167) (lf 3326251) (lf 2617319431)) (node (lf 118209782145159) (lf 14430134419) (lf 118209782145159) (lf 118209782145159)) (node (lf 8560118009301034123428) (lf 53332622835744) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 101167016476820) (lf 132507057660081) (lf 101167016476820) (lf 101167016476820))) (node (node (lf 92919001325703) (lf 1468220762757849094) (lf 3252619) (lf 92919001325703)) (node (lf 855771900466610318) (lf 9076798002144061571270) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 15906218125) (lf 128108608413863) (lf 15906218125) (lf 15906218125)) (node (lf 12416639145) (lf 16577781975) (lf 12416639145) (lf 12416639145))) (node (node (lf 7748434236364146507923) (lf 13758931085) (lf 1376296) (lf 7748434236364146507923)) (node (lf 15100813457) (lf 6510321755) (lf 15100813457) (lf 15100813457)) (node (lf 35737416622121) (lf 200118431744044) (lf 35737416622121) (lf 35737416622121)) (node (lf 16845856923) (lf 8523726910) (lf 16845856923) (lf 16845856923))) (node (node (lf 47832446984199) (lf 1712209) (lf 1753174) (lf 47832446984199)) (node (lf 56628540203047) (lf 123710025162959) (lf 56628540203047) (lf 56628540203047)) (node (lf 132503030833321) (lf 140203907735727) (lf 132503030833321) (lf 132503030833321)) (node (lf 69823350956079) (lf 17248821441) (lf 69823350956079) (lf 69823350956079)))) (node (node (node (lf 10134560903) (lf 35738289045536) (lf 3293511) (lf 10134560903)) (node (lf 6789122479188201341064) (lf 14832672917) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 163831125229612) (lf 9445746397716005126304) (lf 163831125229612) (lf 163831125229612)) (node (lf 4161200166) (lf 2023651) (lf 4161200166) (lf 4161200166))) (node (node (lf 9887797121270329483268) (lf 127007486173319) (lf 92368640737296) (lf 9887797121270329483268)) (node (lf 4362346521) (lf 9076798002144061472918) (lf 4362346521) (lf 4362346521)) (node (lf 7449468967) (lf 9076843046387410583718) (lf 7449468967) (lf 7449468967)) (node (lf 101717107875993) (lf 2056411) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 10268876947) (lf 6376005711) (lf 131952670539816) (lf 10268876947)) (node (lf 1008911880453030032) (lf 1843421) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 62126769446957) (lf 16175177933) (lf 62126769446957) (lf 62126769446957)) (node (lf 12953559227) (lf 140204578824383) (lf 12953559227) (lf 12953559227))) (node (node (lf 10268893319) (lf 62128917192721) (lf 2080894) (lf 10268893319)) (node (lf 100616656707719) (lf 140202699612375) (lf 100616656707719) (lf 100616656707719)) (node (lf 8855301943827497320616) (lf 140203773255855) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 140200686117051) (lf 3195139) (lf 140200686117051) (lf 140200686117051))))))
set_option maxRecDepth 65536 in
private def p2512152 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6a60d483a30361 0x48a0d8c1810359 0x6520ffc1ff040e 0x1d404c42078386) (w 0xa6407481988917 0xef41e4448d875a 0x20c1d982ba891f 0x1e403f80048923)) (q (w 0xae41d082be80f3 0x7f4102812280ff 0xef41f883cc83fb 0xae603382a2840b) (w 0x117c2308359091d 0x124e1de83cc857f 0x48a24ac1e70409 0x8540d64497842e))) (q (q (w 0xef41e54499876a 0x12760fa83d88937 0x48a24fc3ef0925 0xe8c0ca44a181c6) (w 0xb541aa83ce8947 0x129e1ac83d0894b 0x109a003c0070155 0x47c1238415085a)) (q (w 0x7a41bb81228157 0x79c1e644a983c2 0x344104822a8957 0x47c2048416895b) (w 0x12be14782a2882f 0x6a2258c3b50359 0x48a259c20301fe 0xc2424844b58782)))) (q (q (q (w 0x4be09781228923 0x6a225bc1f5043d 0x83409144b981f2 0x12ee10181ac841b) (w 0xc6a169c3bf05a5 0x105408f44bd85c2 0x12fe1dd81ae882b 0x1ee042807b0009)) (q (w 0xf82042c1f5033d 0x7ac09144c1877a 0xbb415744c383c6 0x101e2048406898b) (w 0x48a204c18500ad 0x65c0ca820b0266 0x48a099c1810362 0x55411043c5878a))) (q (q (w 0x132613f8316898f 0x2265c2770631 0x262200c4030802 0x6040c9440380d6) (w 0x3f607e8122899b 0x48a212c425048d 0xd9419444cf83be 0xff41fd800089a3)) (q (w 0xff603582b487f7 0xcaa269c3bd07c5 0x8541f544d58462 0x1164176846089af) (w 0x136614782ba88b3 0x7560eb81d5075d 0xe2a0ebc1e5099d 0xda41ea41e586aa))))) (q (q (q (q (w 0x136e1358382899f 0x48a26ec3230675 0x8b40fd820102f6 0x41c0d544df844e) (w 0x138e16184d889c3 0x36006800f0335 0xf2a007c34b08f5 0x51409744e586b2)) (q (w 0x8b40ca819b0306 0xa9603382a4825f 0xa921d5c3ab0325 0x95419042a5851e) (w 0x96e12d804084ab 0x75a203c4070001 0x8040eb44e782e2 0x832115c22d0456))) (q (q (w 0x5240d7420d8426 0x48c0a4c1810362 0xe2a109c39d0782 0x8340d8422d86d2) (w 0x4ce0a481328363 0x111a0d8c3b50361 0x1112274c48502ca 0xa8a275c47d02ca)) (q (w 0xd3423e44ed85be 0x604040849889df 0x8ac27384de8933 0x137e1d2832c8457) (w 0x83c1f244e78792 0x89a1e2c3c50246 0xfa2097c1e7025e 0x12621f3c3e7073a)))) (q (q (q (w 0xb1415243e98372 0x126604884b2854b 0x2202c4050001 0x104408f400187fe) (w 0x47e209811e87ff 0x91a208c421048d 0x109c12344138846 0x91e21482468843)) (q (w 0x10421ffc43907fd 0x10ec00044118872 0x47e21d811e8003 0x1072209c43b0825) (w 0x10b420f441d886e 0x10162168404883f 0x1262210c42d0841 0xee419f41bb8376))) (q (q (w 0x12c2213c1010847 0x1940024429841a 0x39c0cb406180c2 0x10b607f800480cb) (w 0x44a21bc2850635 0x64a0b2c1650066 0x4c425a40138026 0xf92098c3d1079a)) (q (w 0x5bc0914439877a 0x1b4200417982f2 0x126617483d88877 0x91e13c827b048d) (w 0xe3a258c05d0139 0x7e2252c319094a 0x88208fc11f0836 0x23402b41f982c6)))))) (q (q (q (q (q (w 0x10c41ab4057852e 0x25425d441b8842 0x10c61dd8181036a 0x11aa259c2e90629) (w 0xf32101c2030412 0xb5c25944b58782 0x95e12b80408967 0xf3225dc1dd0441)) (q (w 0x16c20244f184b2 0x13d61b683d489e7 0x10ea27bc2090451 0x17401f443b80e2) (w 0x11b201fc0ad015e 0xecc1f540ad83ce 0xdac0798332815f 0x4ec09e83d681e7))) (q (q (w 0x4ec09e83da86d7 0x4f6209842a8277 0x66c0cc81810391 0x4f609e82828393) (w 0x10e2141c3ed0981 0x23c0024215842a 0x79c26644f9812e 0x16c20044fb836a)) (q (w 0x2540d944fd884a 0xea41e644ff8776 0x7c41ec45018332 0xfb41f884728a07) (w 0x11d41fa84888a0b 0xa3c15344898a0a 0xc601884b08a0b 0xbbc18b826107a9)))) (q (q (q (w 0x12c6031800484c3 0xf62283c10b0365 0xfd423e450983da 0x7ac1b0849a8a17) (w 0x124e1f684928a1b 0x1052287c0f10365 0x87a288c15702b6 0x41c19d451383ee)) (q (w 0xfb4286451586e6 0x146610683e48a2f 0x14361de83ed0a1a 0x48a28dc5030155) (w 0xf041e5420b8416 0x130c1b083ca8a3b 0xba4212451f8246 0xc1c12642e985de))) (q (q (w 0x48a291c3010a43 0x6520bdc17b02e2 0x53c1c040138026 0xd7c171848e8a4b) (w 0xddc10b83e286bf 0x138610884e0891f 0x48a14fc29f0331 0x8da0b6c17702da)) (q (w 0x574110401d803a 0x5de07c81aa82bb 0x13c028800b0081 0x1060fa821c8017) (w 0xaa2027c3f30791 0xd641e4405185be 0xaa61f884d2846f 0x89a115c3f50455))))) (q (q (q (q (w 0xd941e7422783fe 0x149e1a3822c89a7 0x14a61ae80ed0651 0x14ae04580910009) (w 0x12c2296c28f0579 0x5541c5452f80d2 0x3540bc82228a63 0x14d616f83d08a67)) (q (w 0xeba29bc0750565 0x5415145398646 0x31418a40158542 0x14f61bb83e68a77) (w 0x14fe1f381510175 0x66215cc2c70571 0xb14248454181de 0xedc15e4491851e))) (q (q (w 0x151619282a68a87 0xdd42a3c30b07cd 0xef40f483ca8a93 0x9a415e454b86ca) (w 0xec04f42698576 0xa415d403b819e 0x8f403f454d856e 0x24c160454f8126)) (q (w 0xf8429283e48aa3 0x149607881a487c3 0x88a11ec23d0581 0x9541e8422383fa) (w 0xce019809c84ab 0xcaa28ec3590a39 0xbcc16945538646 0x15561fb84aa85a7)))) (q (q (q (w 0x1210dc1f50435 0xe9c1e445578a9a 0x156e0b1838c8ab3 0xada2aec3790731) (w 0xb14257455f848a 0xa5415d44af80ce 0xa5418082ba8ac3 0x158e1f984a68603)) (q (w 0xf222b2c3bb0365 0x159e1de835907da 0xa8226bc3b509ad 0x4040d7456985be) (w 0x13661dd84d88ad7 0x65a283c1ed0a0d 0x17c0cb456d8302 0x6dc0ca456f81d2))) (q (q (w 0x6dc074856c8ae3 0x3a40c181928ae7 0x109e19184268aeb 0x15de14980630811) (w 0xa5616d829505a5 0xf2409a81cf0245 0xd4421341cf879a 0x544139838085a7)) (q (w 0x9ce12e823882a3 0x1921c0c2ed0561 0xee4270406580d2 0x138605f8098884f) (w 0x10d226ec10709b9 0xeb40cb4435883a 0x15ee07684d08af3 0xb541aa81d9079d))))))) (q (q (q (q (q (q (w 0x33418c838f0442 0xf9a066c16704fe 0x88a0b3c36705ca 0x77c2ba422381a2) (w 0x99c19041df8382 0xc861dc84dc84cf 0x13b212ac2e104a9 0x152a170c28f0586)) (q (w 0x7142b7438f87e2 0x14361da850c89bb 0xcf619e839f0681 0x13ea1a0c18509b9) (w 0x174279439f81c6 0x14041d3854489bb 0x115a279c3cd07a2 0xfbc26044fb801e))) (q (q (w 0x8561da82148a03 0xf4201bc0370009 0x68a2a2c36103d6 0xc0c126454b80ea) (w 0x5ac11143038616 0x19c0f3819b01c6 0x6540c181230386 0x79c0e1819b01c6)) (q (w 0x99c18e422380ce 0xe34094841a84cf 0x6042b8456f8712 0x31e063815c8ae3) (w 0x8520aec2f107a9 0x93c18a457d87de 0xd4419d424f862e 0x102a080c3230202)))) (q (q (q (w 0x14421fdc03507f6 0x102e10e822103de 0xaea288c0f50345 0xaee14b83bb011e) (w 0x1362154c4a90551 0x6dc26644a98112 0xbac173842489b3 0x15ae1dc856a8aff)) (q (w 0x402032c1b700c9 0x107411c41018772 0x9042a8441d884a 0xcf6119833c884b) (w 0xd0c0d9823307f9 0xa3c00a43fd8772 0x20c04f401585be 0x21607a80848107))) (q (q (w 0x8d611a80770565 0x64a159c0cb043d 0xac12245518746 0x9e01382448b03) (w 0xf5a2c1c06d0131 0x974157458583e2 0x1bc03984068b0f 0x1ce128835680df)) (q (w 0x4a61c681290711 0x5e03a80170345 0x9ec1c6c2d90631 0xeec04a84e2880f) (w 0x7dc0f884148b13 0x162e062824e83e3 0x7c2088c50f0221 0xbf42be450f83ba))))) (q (q (q (q (w 0x69619781a485fb 0xbf623282fd08fd 0xcfa1f4c3e908c9 0x14240d6457d8216) (w 0x80409141ad873a 0x84410541fb83f6 0x82e1b2832c8403 0x11ba25dc15b0975)) (q (w 0x87a237c3f307ea 0xe9419345098a1e 0x24604881a88a1f 0x14622c6c1f30829) (w 0x75c1134519876a 0x344256816b02ea 0xf120bac1c707e2 0x85c29e41c7891e))) (q (q (w 0x654247c4c3044f 0xef428b81c70746 0x12b61a88552838f 0x93228bc08b0009) (w 0xfb40e3453d86c6 0xf9c0a880ba838f 0xf1409183b1041e 0x54410b853e82a3)) (q (w 0xfb4247849282a3 0x12b607484ac891f 0x13620bbc20d02ed 0x6042b544d981d2) (w 0x7cc0ac821e8a7f 0x24607f80908aa7 0x130a2b5c57308c9 0xc7a25cc1ed0972)))) (q (q (q (w 0x11b22c7c3f3050a 0xd64287459187ee 0x282287c23706a6 0x652050c08101a6) (w 0x39426845938986 0xdce1b9833a81cb 0x8da2cac3790735 0x1344091459787e6)) (q (w 0x50c26185750756 0xda08cc119023a 0x3a408c40398072 0x66c0c184a08233) (w 0xe408c411d832a 0x154201cc34106a6 0x7bc2c644a181d2 0x15d61b2849a89a3))) (q (q (w 0x7fa2c6c2890499 0x166e1f28599871e 0xef41f1826f0871 0xce064803287c7) (w 0x85c26185750789 0xd840fe40c98872 0x115a1b0c3cb044a 0xdec19d43c589de)) (q (w 0x7ee1cf81fa8aeb 0x5ea1cfc3f108fd 0x3f42ba459d8a3a 0xe6207ec3b10246) (w 0x125a0a6c14d0286 0xc0c10a4399841e 0x15d611f833e892f 0x192008c01104ad)))))) (q (q (q (q (q (w 0xb1425440658302 0x56161801484af 0x1452254c1b70a7d 0x71401c45158772) (w 0x6b61d481ac8073 0x6ca12fc25f0b0d 0xe2a29fc39d0752 0x10d41b74587825a)) (q (w 0x10d6278849a86df 0x13c626180e30999 0x4720a2c14507cd 0xd2c22f411d8986) (w 0xe741b9434b868e 0x130c25a812286e7 0x167e1d283cc896b 0xd1e23e834708f5))) (q (q (w 0x9ce20f8273055d 0x168616e82e30499 0x5be114816f0261 0x144a0d6c2ed0359) (w 0xfb4241451382ae 0x11405d448387e6 0xd8c117832c8b47 0xfdc16f816e8b4b)) (q (w 0x16a60af81f08b4f 0x3ae19180eb09a9 0x10560ed81dd0829 0x16a610e85a90441) (w 0x14da166c2f10599 0x14941eb8367067a 0x1d415842f180ea 0x8bc126433d85da)))) (q (q (q (w 0x16ae065821c8a4b 0x14262d481630a11 0xfea0f2c14103c9 0x12a1fdc453002e) (w 0xb7410240438086 0xddc1ba81d7049a 0x12c18183e68097 0x932025c35f0412)) (q (w 0x9c4186437785ba 0xe6a05bc0b9016e 0x122a05cc449050e 0x70411242718182) (w 0x344226428782fa 0x68c035807502a2 0x48c0ef845f01ea 0xec41bf8485071e))) (q (q (w 0xc2c1f1846907ce 0xb74171824d092e 0x12e104804b092a 0x77e0e080e30325) (w 0xa7e076829f0659 0xd840fe83a903bd 0x79c0be81c1050e 0xc36025847e83bf)) (q (w 0x147c126820f0a91 0xa8e16482a2841f 0x4be0e18067025d 0x7a60f481ff0551) (w 0x8dc28783bf0a49 0x163c137839a83ff 0x5ec2ca42a9850a 0x11fa0bdc1e103ae))))) (q (q (q (q (w 0x81a0f0c2df0ace 0x1574091420780ce 0xe941e080e502da 0x7fe0ff835306b2) (w 0x1282164c3670a8d 0xd0a1a9c1e70382 0x4261be8109047e 0x12ac07483a90325)) (q (w 0x15a211fc1e70382 0xb7c292853d0ab2 0xdfe2a284b486c3 0x123c11382dd041d) (w 0x83e1af83bd0606 0x89e23a83850619 0x48609081730015 0x87a0b9c4150815))) (q (q (w 0x55e0b981f302ae 0x4fc131836f0471 0xf6c0cf84c5065e 0xbb41c081f500ee) (w 0x2ac0ee80c680ef 0x93c2598261027a 0x31e1768503062e 0x129a09ec20f044d)) (q (w 0x5ce236813f83ce 0xb8c16e817b0499 0xd9c2ce839a82f7 0x5ee1ac817b07aa) (w 0xe941d4829f0245 0x48426184e50a3a 0x9340618443008a 0xc4c05e827702f6)))) (q (q (q (w 0xb5416e82e3062a 0x4f4176835902e6 0x9dc0aa839a8187 0xa9a090c3170442) (w 0x2e209ec4e70322 0xde4110815502c2 0xdfc062813d0a4a 0x159c1ac8385057e)) (q (w 0x76411b83bf074e 0x31409040b9894e 0x7641ac83d506ce 0x2e605c82ed094e) (w 0x14ea090c49b08fd 0xde4261416185da 0x554265839a82e7 0xd6412681730442))) (q (q (w 0x76417182dd05aa 0xd6406281210172 0x30c05c82d502c2 0x2f427b40b988f2) (w 0x36e06d816e8187 0x10f2090c0c10899 0x11020b0c44f0992 0x58404c803300ea)) (q (w 0x3540b7416185da 0x5ce0da816102df 0x7c4139801b0989 0x41c09181250702) (w 0xd9c22e845307fa 0xf54267849d03da 0x167c1d483c107b2 0xc5418b82d5079a)))))))) (q (q (q (q (q (q (q (w 0x5ee0a0838a824b 0x10820c8c41b0156 0x67e12785090966 0x8a20dac0b908f9) (w 0xf9c06a83670a62 0xc5413f82e5087e 0xb241c542278632 0xd2c11380c302aa)) (q (w 0x16841f183b108ba 0x126c102835505aa 0x117c22a84610b32 0x2e402584728187) (w 0x110407a854a8097 0x55411480d509d2 0xd9c103838b089a 0x10e41f383a30762))) (q (q (w 0xb9413f85190412 0xd941aa83150632 0xef41e682d50936 0x2b4061804b069a) (w 0x1e2025c46d0172 0x3240a883a30a82 0x30422680670606 0xd941b1804b017a)) (q (w 0x11fc05680b90936 0x1e606d84448097 0x582061c16f088d 0x8940bc8131084e) (w 0x30c151805902e6 0x133c1ec81ed00f2 0xf341d383a90782 0x6d418a84c905aa)))) (q (q (q (w 0xbb405c82ab08ae 0x4ba025c0ad0096 0x11b40258121017a 0x12cc13084208097) (w 0x8740ad81f1049e 0x115a03cc2ed0442 0x6d40ec804b03f2 0x512061c04b018a)) (q (w 0xfea064c17f028e 0x9c404d805d00b6 0x2c067844b00ea 0x85413b84530192) (w 0x31418580450632 0xd8c16a85a1087e 0x126c1e680cd06ca 0x2e10c8461077a))) (q (q (w 0xb541c581670629 0xef424d83cd06aa 0xb9c13d8190808b 0xb5418a831905d6) (w 0x77403384f30193 0x47a067c1630396 0x1641c582710282 0x3241e884f306aa)) (q (w 0x33c22881cb03ba 0x87c0f6804503f2 0x2e400580c502c6 0xf140da80c30096) (w 0xbb4092400b8172 0x9e40cf4045818a 0x11406282ed062e 0x12c06181b50016))))) (q (q (q (q (w 0x14ac088400b88f2 0x57c26840458402 0xaca025c221043a 0x2e606381f70276) (w 0xe141f6846108b2 0xf3a061c0c50556 0xacc0ec841503ca 0x272063c0c50442)) (q (w 0x1292003c05d000e 0x31c0ec842104f6 0xfa02ec0c50442 0xfd4236403f839a) (w 0xe7a064c30f0016 0x36e23680cf85da 0x3d613d82d90625 0x146a088c3ed08fd))) (q (q (w 0x9840ee85130966 0x1e606282ed00f2 0x172090c2ed0b15 0x107202ec2d505ae) (w 0x6e15782b10036 0x11b41f8847f099e 0xc5c16b847d04f2 0x2c06480db062a)) (q (w 0x101c24440c9861e 0x2c064824f05da 0x142c23640c9861e 0x6a06dc30f0016) (w 0x49607a82d709ea 0xb340f680a5016d 0x9e400d82cb0932 0x1ac18782ab0626)))) (q (q (q (w 0x2f426781250562 0x36c1cf80f507e2 0x33c064830f0016 0x6e236830f0016) (w 0x29617382d70629 0x105c05bc41b02f5 0x9e410f81dd03b6 0xc5c0b181f9048e)) (q (w 0x1e408840c9849e 0x29412780c908fa 0x10840ab83e8819f 0x11fc1f6847d080e) (w 0x115c06782ed05d6 0x6c052830f0016 0x77405b841481b7 0x30e061844a816f))) (q (q (w 0xc3c005847d019e 0x442067c01b01b6 0x2c067847d05da 0x6427e40cf861e) (w 0x1bc270809b056a 0x2ac2d581cd000e 0x31c0ac815f082a 0x29422582470842)) (q (w 0x9e418a82d5080e 0x1e05280c9062e 0x135c20a804b08a5 0x15bc02e836702b2) (w 0x101c21083bd0632 0x2ac01f85aa80bb 0x10840ac815f082a 0xfe2038411081e)))))) (q (q (q (q (q (w 0xfc11080b70565 0x112c210805d0622 0xb941de80cd080e 0x7740ed8190807f) (w 0xfc0b181f9043e 0xfe41de800705d6 0x2940678385080e 0x6c10c830f0016)) (q (w 0x1e00d80c501b6 0xee401fc1b90265 0x19c232823100f6 0x11fc1918077064e) (w 0xe1400d834509f6 0xd64187800b07da 0x17600383c5000e 0x2c02e80c30035))) (q (q (w 0x48403c405d861e 0xfb400d805d08fe 0x1c1e2830f0016 0x6e062846c800f) (w 0x108402585530829 0x29423e827900bb 0xea037c24f062e 0x119422281bf0102)) (q (w 0x1c111846c8077 0x159c03b847e80f3 0xb5403c806f070a 0x88c00d406f862a) (w 0xac200dc00700de 0x19c2b9406f80d6 0x6e003801b08ca 0x1084025c4150095)))) (q (q (q (w 0x1e60ba846c80ef 0x7140e3407b800e 0x101c03b40a580ce 0x19c0e2811d0272) (w 0x101c02e407788fa 0x1c052807680bb 0x6c17382eb05ca 0x11fc03d80c500f6)) (q (w 0xea03bc01b05da 0xfb423e8067019a 0x1e41de8465042a 0x1c00d82e500ee) (w 0x6e00d82ed08fe 0xad412e82d709f9 0xee18b8315049e 0xec2bf827d0719))) (q (q (w 0x1004000840d006a 0x5c000c00900b6 0x1d408780990136 0x6c003844d0182) (w 0x5e1fa81de8013 0x130a00dc01b0899 0x6040db81eb02ee 0x2442584035876a)) (q (w 0x16e00484648077 0x26415a80190001 0xd426c40018136 0x52427881b08033) (w 0x1ac02d83b5036e 0x6c003810f0002 0x118c00b846880ef 0xa1a00bc009000e))))) (q (q (q (q (w 0x11b40f381fb07ea 0x79c26c4079800e 0x1c03c847300f7 0x133c2354017802e) (w 0x1e603b80170012 0x11d204cc07b000d 0x1dc00b8099099e 0x2e4235401780f2)) (q (w 0x6c03b80170012 0x76425c85aa80f3 0x10b408d4099836e 0xb41fc8393072a) (w 0x84c04e83cd079e 0x133402c806301c6 0x6dc03280990ae2 0x1e204dc219061e))) (q (q (w 0x1ac04d846b099e 0x5c18a800105aa 0x24003810f00ee 0xd4c21c40178036) (w 0x118a03bc3f10406 0x12c200cc0770032 0x11d203bc5730376 0xb9400c846b00f6)) (q (w 0x38c20184288033 0xd42b884cd00b2 0x16c03cc1b70302 0x24203dc01b000e) (w 0x18c07180050402 0x264048c571099a 0x11ac0db80650a56 0x5c176801900f6)))) (q (q (q (w 0x2600d8009000e 0x24032807708e1 0x1bc2544017800e 0x200bc007002e) (w 0x43c24284a900d6 0xd601a84928033 0x1ac25480b9090d 0x43c00c80350002)) (q (w 0xf3200cc31505aa 0x12a404c8487035a 0x1e41fc800100d6 0xc5416a8019070a) (w 0x43c18780170432 0x16c0db80090036 0x14ac2544001800e 0x41768079090e))) (q (q (w 0x6c003805b00ca 0x600d80c10012 0xfb41074009868e 0x1c01c844c802f) (w 0x1d41c0847e8033 0x5e23280170032 0x7141a080370231 0xeba00cc345089a)) (q (w 0x3f40f18183091a 0x11fc00dc3bd0762 0x3ac2bd8019067a 0x1c00484ad0646) (w 0x5c2328001068a 0x5b407c8116802f 0x3a426c81e30986 0x41a28007036e))))))) (q (q (q (q (q (q (w 0x12a2000c009002e 0xb4c13582430052 0x1c00b80010202 0x1e23c80018556) (w 0x119c23780850905 0x4240800b08b6 0xfcc05685348013 0xc7a005c00906b2)) (q (w 0x55417282a90b1a 0x87405e821b093a 0xfcc29a81d903ea 0xb7c1ac804f077e) (w 0x2c00481e108ca 0xde40a1839a8013 0x14ac1bf82010a7e 0x8c429282850a8a))) (q (q (w 0x165c1d383bf027a 0xb7c00483590ac6 0x169a004c00707e6 0xf5c27581ed01ba) (w 0x115c23f83690a4e 0x14d41aa849508fa 0x2400382df03ce 0x1c2c8846d08f6)) (q (w 0x149406982668017 0xb1c15c80510522 0x11fa00bc2df00ce 0x14d424f83550a4e) (w 0x113405f822103b2 0x115c23e8163002e 0x2c00382df0012 0x8840248112802f)))) (q (q (q (w 0x10ac096812b0502 0x94412f84130836 0x58c0ae85270ab6 0x115c23e847f06d2) (w 0xf14000801707de 0x11ec00580070012 0x14dc0d283d68003 0x12a004c07503ea)) (q (w 0x8d405f84e109ba 0x764048400b80ea 0x6dc03280bf043a 0x7fc2cb401788d2) (w 0x15e200cc3f305be 0x19c07482b9038a 0xd6000800705be 0x113201bc3f7047d))) (q (q (w 0xdc2364035806a 0xe6000800705be 0x11f40d180f70015 0xbf400380750032) (w 0xec2b9400b800e 0x11a40f68065036e 0x1642704017802e 0xcc415684ce8077)) (q (w 0x5c1b4856b0076 0x1c00c800b0012 0xd1c01a80390002 0x11ec00080070032) (w 0x260fa82f08003 0x7e2005c0bf0899 0x66200bc47d017e 0xcb200cc3cf064a))))) (q (q (q (q (w 0x42425a40358462 0xd8c1b28005049a 0xe741df806300d2 0x79c2aa84f307a2) (w 0x4191846d07ee 0x130a01cc00705be 0x149400c80050212 0xeb414982910462)) (q (w 0xae402883a1074e 0xb7c19182c700ce 0xd640a683728033 0xfcc1918597069e) (w 0xd607780348077 0x764261803b002d 0x58c25b401788ae 0x158c24f847d08fe))) (q (q (w 0x115c16f80bf002e 0x11201dc019089a 0x60407080ed01de 0x87c0358506808b) (w 0x1a405f84e1000a 0x1140e4805900c6 0x158c1e2847d02c6 0x11941dc8181002e)) (q (w 0x6422b844d0076 0xb7c00080390432 0x40c2ba4017800e 0xa4c14880050a4a) (w 0xc8c27680510742 0xb1c033835101d6 0x1134004856a8033 0xb7c01b846d0032)))) (q (q (q (w 0x394003801b08fe 0xc8c00b84ad06a2 0x131c08b40398002 0xee05f81d9031a) (w 0xec26c800908c9 0xe403180050206 0x1134236801b08fe 0x3a425680370032)) (q (w 0x5c1a880eb01ca 0x4191800705be 0xa3c16182b68003 0x16040a98122800f) (w 0x92c2b0807f076e 0xa341cb839108ee 0x2a405880b50166 0x35c00082490496))) (q (q (w 0xf3409a831b063a 0x261df82db0792 0x4004829508ed 0x5e00084768013) (w 0x6e00480198586 0x6a015c02b0365 0x155a00dc3f705ea 0x541b082f70576)) (q (w 0x11dc1dd828f0586 0x6e00083f70036 0x2201bc26b0735 0xdb41ed400985e6) (w 0xef41fc403985de 0xd5a01dc3d1079e 0xf5a022c4170866 0x994122404983ea)))))) (q (q (q (q (q (w 0xccc00e8330809f 0x14617c84e2803b 0x8ec1d782d10499 0xd6c193405b8646) (w 0x1be03e82bc80cb 0x9a03ac08d0009 0x75c2ce402784da 0xeec160407782e2)) (q (w 0xfd403b4079812a 0xecc2cc83e280ef 0xfc41d9859a80f7 0x1ee1f8807a80fb) (w 0xdd418283b30505 0x246120854280ff 0x148a020c0cb0081 0x29c02b4099845e))) (q (q (w 0x26e0fa81a080af 0x1412052c3c307c1 0xfb41af40a78462 0x73c0a784c08153) (w 0x2ae1f683bd07ca 0xe0a056c0930479 0x69c20440b1829e 0x6ca059c181032a)) (q (w 0xee40838321029e 0x9ac0478242816b 0xc211833b0366 0x60414983af03a6) (w 0x2ca001c3b90646 0x7540e8800300c6 0xc8c1dc8293075e 0x18c0cc40038302)))) (q (q (q (w 0x3b419481350167 0x60419181070246 0xd7405840b78006 0x48c0c783df0652) (w 0x2d40d981af075e 0xc0c0805300aa 0x2dc19d842304d6 0x66202ac3b90646)) (q (w 0x2de0768329026a 0x2dc091808b0169 0x604191800300aa 0x1494032824c8007) (w 0x6cc0e983af0522 0x60419c82430052 0xc8c28a85290246 0x1202ac3710772))) (q (q (w 0x12032c10b01de 0x42c032808b89aa 0xc02a833f00cb 0x22a02ac3b90646) (w 0xcea045c00501de 0xee4001832300ca 0x2dc14c832a80cb 0xf7c10683af01da)) (q (w 0xa405a81b309b6 0xc8c045810b0846 0x1941dc80030302 0x22a02ac06500aa) (w 0x15f2001c3230006 0x15400183b90482 0xa428b40038646 0x3bc07682010366))))) (q (q (q (q (w 0x93202ac32d0302 0x29c01a82cf04b2 0x8bc1b1805480cb 0x14047857700b6) (w 0xa3c29783af00ca 0xcdc00b82410476 0xc0c083230772 0x8bc17182a680ab)) (q (w 0xb041688521051e 0xebc02a808f0aee 0xee41918181051e 0x29c1e3803480b7) (w 0x9bc1ee80b080cb 0x42c16083430aca 0x192045c3b9012e 0x18c02d406580d2))) (q (q (w 0xebc0458065000a 0x60419183b9051e 0xe02a8003069e 0x15607681eb0331) (w 0x82a001c003002d 0xecc028405b81da 0x19617d858880a3 0x1ba02bc18700ad)) (q (w 0x31402e406f852e 0x22e001846480bb 0x23e1d982f90a99 0x12fa053c3490459) (w 0x13742c140b18302 0x2fc0188157080a 0x5a401c805c816b 0x137420c809d005e)))) (q (q (q (w 0xdac20a83ff080a 0x1c403684b70932 0x10404d81db03ba 0x1c405a81f50196) (w 0x7cc1ff402f8136 0x10609b825a8073 0x12f202ec24b0149 0x21c048406d87e6)) (q (w 0x17617f805c80e3 0x1e2048c43b05d1 0x7c0d4409b860e 0x34411540218042) (w 0x11da052c1bd08fa 0x30418a82ed0862 0x139205ac479089a 0x11fc1da81e9077a))) (q (q (w 0x4fa05ac3f5016a 0x29405a82d507ea 0x2ca00dc01b08fa 0x6241e740a5830a) (w 0xefc16e82910a72 0xe60f780388167 0x1b205ac5250541 0x99c126406d8512)) (q (w 0xfaa05bc3f704aa 0x2d205cc3b1077a 0x155a05fc2c3051e 0xa3c00a84ed00a6) (w 0xb0c02882f90766 0x14e1d1819680a3 0x2da014c0290055 0x12ac1df81e70032))))))))) (q (q (q (q (q (q (w 0x6606c83f705be 0x25c08282110ac9 0x14b40f384a28057 0x70c04380a30046) (w 0x652051c2c500ce 0x3a422b40b783ce 0x20e06880828187 0x70c02f8185016d)) (q (w 0x36006808280bf 0x12041c0a308ed 0x70c0418061001a 0x402f81e708ee) (w 0x8440338592801b 0x860dc81810042 0x2f40108067013d 0x282010c0810372))) (q (q (w 0x6e40108061058e 0x2e00580c508f2 0x1534002801508f1 0xef421a4015851e) (w 0x17e26f83ce8043 0x172030c3070a9d 0xef403e405d8766 0x2061a480f280fb)) (q (w 0x115a041c0e308ad 0x5f422b409f82d6 0x28e1a884568143 0x115a05bc1c108ad) (w 0x6dc22b40bd81ce 0x31e07c8456818b 0x115a064c0fb08ad 0x71422b40cd81fe)))) (q (q (q (w 0x34608a8456819f 0xf2069c10f0219 0xdec05c403d821e 0x2f426a40b9842e) (w 0xa92051c0a30646 0x8c29640bd8462 0x30c0cb401f803e 0x15b2011c0cf030a)) (q (w 0x99401b40d78186 0xa6c00f80d0806f 0x141e6851f0192 0x64c03483a90306) (w 0x2dc05285510336 0xf2a00fc0a103ce 0xbdc21b40a183ce 0xbe4047855e81b3))) (q (q (w 0x20c266408f8766 0x33404b80b081b7 0x7ac06d4097818a 0x94c02240b1818a) (w 0xfac1b383890252 0xb940f681ef03e6 0x4c06384c2819b 0x10a410684f90356)) (q (w 0xecc0c080c50162 0x174010824c8027 0x860f383f100f6 0x34a02ec0c1080d) (w 0x1cc1c5407b8296 0x2bc1b3842f0ab6 0x87c25d81ed0072 0x9403d403982c6))))) (q (q (q (q (w 0xc5c0668318804b 0x1cc13c801c80e7 0xfac1b3804b083e 0xecc15581ed03e6) (w 0x7623e83bd0196 0xd9c05784d30731 0xb5401d83550712 0xee23e83bd0632)) (q (w 0x8cc01d83870661 0x7640d0806b0582 0x32c00e85ab0566 0xecc23e847b089a) (w 0xd1c2488465051e 0x4c23684790612 0x1fc1bb80aa8027 0x140200ec3b30152))) (q (q (w 0xb0c047800704d6 0x8414783b30026 0x4e01680d0800f 0x15c05280830245) (w 0x28c002402180c6 0x2e421284c30042 0x74003828f0766 0x11340658038800f)) (q (w 0x74277847d0922 0x1c232846d077a 0x72c25d811e803b 0x7e40b182b30102) (w 0xc005847d08f6 0x95c236844d0a1a 0x1c1e9801d033a 0xc24028847900fa)))) (q (q (q (w 0x932003c47f0007 0xfcc036800901b2 0x761db84248013 0x8617982f7017d) (w 0x1e41d680250ac9 0x840044025804e 0x2d2004c2c305be 0xa3c13483010b42)) (q (w 0x25401280ba804f 0x1404382688073 0x12e09385868077 0x11da028c01d0009) (w 0x80427f4057800e 0x1b618385a280d7 0x66236801908f1 0x11ea032c06508c9))) (q (q (w 0xc23f8465010a 0x14c01d407388da 0x19c06180cf0046 0x8e05e828f058a) (w 0x1c411d806f0009 0x34039403b876e 0x12bc2d0803b0046 0x36162828f017a)) (q (w 0x341dd8089007d 0x7a006c01700ce 0xda4024401f87ea 0xee006844c8047) (w 0x31404b852f01ad 0xbc00f846c807f 0xec061800908f2 0x11e200fc00100ae)))))) (q (q (q (q (q (w 0x1260008057005e 0x541db802308f5 0xb7c16180630042 0x124187801585c2) (w 0x8623e800100ae 0x27404f80c90025 0x9c14e805b0246 0x1a406080050126)) (q (w 0x15440cd818300b2 0x2dc05283ab0326 0x84236801903ce 0x4e01d80c3003e) (w 0x5c009803f08c9 0x2b403a82c08027 0x168401a8037060e 0x284253839d074a))) (q (q (w 0x11b41fa807703ce 0xd6423f8479005e 0xe001828f0012 0x26000802f00ad) (w 0x7e2888091099d 0xa3c118809900a1 0xdf413b82748043 0xc6411d8307008e)) (q (w 0x141416a85a10246 0xa2a011c1990306 0x7406a8043060e 0x140208445005a) (w 0x1640348033013a 0x84196805b0046 0x7c23d83230b4a 0x294060805d0062)))) (q (q (q (w 0x15c0f3830f051e 0x1b412640238002 0xc9401080b3011a 0x1d2010c3b7045e) (w 0x76183806d003a 0x63c29c83c10a65 0x742d085050316 0x7c23d83b70042)) (q (w 0x354060805d0062 0x3bc0b281fd088a 0x79c01180e101da 0x2423e805708da) (w 0xc277828f0002 0x11e400a80188013 0xc004800708fa 0x37a001c0130076))) (q (q (w 0x34c0a18011009a 0x94014804f007a 0x8c404c80790072 0x80404a83bb051e) (w 0xcd2003c18100d6 0x14142d0809b0466 0x15403580f1000e 0x1e0078181051e)) (q (w 0xa3c14e80990a99 0x260318069000a 0x142d0829b00c1 0x84a008c06300d2) (w 0x17c1e780ed031e 0xac26180090022 0x1c0318069000a 0xe141ac801b012a))))) (q (q (w 0x11940c083bb08f6 0xc006808b00ca 0x12c02240058026 0x144c0fc80a704f6) (w 0x2c0b185850ab6 0x10c4236400786d2 0x11ec002847d000e 0x22c2328479001e)) (w 0x4001805700ca 0x170026 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2512152 : (runProg 5 (evenMask 217) (s2512152,get4 s2512152 0) p2512152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h14 h15 h28 h36 h44 h58 h60 h64 h79 h100 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u90 := (R (R (R Z4038 u26 26) u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u106 := (R (R (R Z4103 u36 36) u42 42) u100 100)
  have u114 := (R (R (R Z4106 u36 36) u50 50) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u126 := (R (R (R Z4112 u36 36) u62 62) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2512152 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1584,Z3321,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u79 Z544 79),(R Z2033 u36 36),Z4134,(R u79 Z544 79)⟩,⟨Z971,(R u79 Z2421 79),Z971,Z971⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z2855 u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1632 u28 28) u64 64) u160 160),Z3661,(R u65 Z117 65)⟩,⟨Z614,(R (R u106 Z2164 106) u122 122),Z614,Z614⟩,⟨(R u85 Z1060 85),Z2487,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),(R u121 Z2937 121),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1811,Z3902,(R (R Z298 u69 69) u78 78)⟩,⟨(R u14 Z790 14),Z2222,(R u14 Z790 14),(R u14 Z790 14)⟩,⟨(R u21 Z1144 21),Z2645,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u90 Z1431 90),(R u126 (R u121 Z3138 121) 126),(R u90 Z1431 90),(R u90 Z1431 90)⟩⟩,⟨⟨(R u106 Z489 106),(R u37 Z1961 37),Z4033,(R u106 Z489 106)⟩,⟨Z883,(R u126 Z2369 126),Z883,Z883⟩,⟨Z1199,(R u126 Z2794 126),Z1199,Z1199⟩,⟨(R u126 Z1530 126),Z3258,(R u126 Z1530 126),(R u126 Z1530 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u79 Z1589 79),Z3328,(R u1 Z37 1)⟩,⟨Z548,Z2051,Z4164,Z548⟩,⟨Z981,(R u79 Z2427 79),Z981,Z981⟩,⟨(R u90 Z1319 90),(R (R Z2880 u64 64) u184 184),(R u90 Z1319 90),(R u90 Z1319 90)⟩⟩,⟨⟨(R u65 Z129 65),Z1656,Z3670,(R u65 Z129 65)⟩,⟨(R u79 Z660 79),(R (R u106 Z2169 106) u122 122),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u21 Z1080 21),(R (R u114 Z2589 114) u122 122),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1388,(R u121 Z2941 121),Z1388,Z1388⟩⟩,⟨⟨Z371,(R u101 Z1891 101),Z3917,Z371⟩,⟨Z795,(R (R Z2274 u100 100) u124 124),Z795,Z795⟩,⟨(R u85 Z1166 85),Z2654,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R Z1445 u124 124),(R u126 (R Z3205 u122 122) 126),(R Z1445 u124 124),(R Z1445 u124 124)⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R u101 Z1995 101),Z4061,(R u106 (R u90 Z505 90) 106)⟩,⟨(R u114 (R u90 Z924 90) 114),Z2385,(R u114 (R u90 Z924 90) 114),(R u114 (R u90 Z924 90) 114)⟩,⟨Z1205,Z2811,Z1205,Z1205⟩,⟨(R u126 Z1541 126),Z3262,(R u126 Z1541 126),(R u126 Z1541 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u79 Z1596 79),Z3517,(R u65 Z68 65)⟩,⟨(R u79 Z555 79),(R u121 (R u106 Z2096 106) 121),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2437,(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨(R u90 Z1331 90),Z2888,(R u90 Z1331 90),(R u90 Z1331 90)⟩⟩,⟨⟨Z155,(R u114 (R u106 Z1758 106) 114),Z3816,Z155⟩,⟨(R u79 Z751 79),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u85 Z1106 85),(R (R (R Z2615 u49 49) u59 59) u179 179),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1392,(R u121 Z3036 121),Z1392,Z1392⟩⟩,⟨⟨Z404,(R u37 Z1908 37),Z3939,Z404⟩,⟨(R u79 Z809 79),(R u101 Z2322 101),(R u79 Z809 79),(R u79 Z809 79)⟩,⟨(R u85 Z1171 85),(R u114 Z2677 114),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u85 Z1482 85),(R u126 (R Z3210 u122 122) 126),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨Z520,(R u101 Z1999 101),Z4072,Z520⟩,⟨Z936,Z2394,Z936,Z936⟩,⟨Z1217,Z2838,Z1217,Z1217⟩,⟨Z1557,(R u126 Z3294 126),Z1557,Z1557⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1606,Z3545,(R u1 Z92 1)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u106 Z2152 106),(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z1039,(R (R (R Z2461 u44 44) u64 64) u176 176),Z1039,Z1039⟩,⟨(R (R u90 Z1339 90) u122 122),Z2907,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩⟩,⟨⟨Z181,(R (R Z1788 u33 33) u36 36),Z3866,Z181⟩,⟨(R u79 Z773 79),Z2218,(R u79 Z773 79),(R u79 Z773 79)⟩,⟨Z1129,Z2639,Z1129,Z1129⟩,⟨(R u90 Z1423 90),(R u121 Z3040 121),(R u90 Z1423 90),(R u90 Z1423 90)⟩⟩,⟨⟨Z459,(R u101 Z1939 101),Z4024,Z459⟩,⟨(R u79 Z813 79),(R u14 Z2344 14),(R u79 Z813 79),(R u79 Z813 79)⟩,⟨Z1191,(R u126 (R u114 Z2790 114) 126),Z1191,Z1191⟩,⟨Z1500,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z1500,Z1500⟩⟩,⟨⟨(R u79 Z539 79),Z2019,(R (R Z4105 u36 36) u100 100),(R u79 Z539 79)⟩,⟨Z967,Z2414,Z967,Z967⟩,⟨Z1222,Z2842,Z1222,Z1222⟩,⟨(R Z1579 u15 15),(R Z3315 u124 124),(R Z1579 u15 15),(R Z1579 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u79 Z1585 79),Z3322,(R u65 Z25 65)⟩,⟨(R u79 Z545 79),(R Z2034 u36 36),Z4140,(R u79 Z545 79)⟩,⟨Z972,(R u79 Z2424 79),Z972,Z972⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z2856 u117 117),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩⟩,⟨⟨(R u65 Z118 65),Z1653,Z3663,(R u65 Z118 65)⟩,⟨Z615,(R (R u106 Z2166 106) u122 122),Z615,Z615⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 (R u114 Z2516 114) 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),(R u121 Z2938 121),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1813 u97 97) u100 100),Z3903,(R u79 Z331 79)⟩,⟨(R u14 Z792 14),(R u106 Z2250 106),(R u14 Z792 14),(R u14 Z792 14)⟩,⟨(R u85 Z1156 85),Z2646,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u90 Z1432 90),(R u121 Z3143 121),(R u90 Z1432 90),(R u90 Z1432 90)⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R u37 Z1970 37),Z4050,(R u106 (R u90 Z495 90) 106)⟩,⟨(R u90 Z920 90),(R u126 (R u106 Z2372 106) 126),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1200,(R u126 (R u114 Z2796 114) 126),Z1200,Z1200⟩,⟨(R u126 (R u90 Z1533 90) 126),Z3259,(R u126 (R u90 Z1533 90) 126),(R u126 (R u90 Z1533 90) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u79 Z1591 79),Z3351,(R u65 Z62 65)⟩,⟨(R u79 Z550 79),(R Z2058 u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z982,(R u79 Z2428 79),Z982,Z982⟩,⟨(R u90 Z1322 90),(R (R Z2881 u64 64) u184 184),(R u90 Z1322 90),(R u90 Z1322 90)⟩⟩,⟨⟨(R u65 Z130 65),Z1657,Z3690,(R u65 Z130 65)⟩,⟨(R (R u14 Z692 14) u142 142),Z2170,(R (R u14 Z692 14) u142 142),(R (R u14 Z692 14) u142 142)⟩,⟨(R u21 Z1083 21),(R (R u114 Z2591 114) u122 122),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1389,(R u121 Z2943 121),Z1389,Z1389⟩⟩,⟨⟨Z401,(R u101 Z1895 101),Z3922,Z401⟩,⟨Z796,Z2276,Z796,Z796⟩,⟨(R u85 Z1167 85),(R u60 Z2656 60),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u21 Z1449 21),(R u126 (R Z3206 u122 122) 126),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨Z512,(R u101 Z1996 101),Z4064,Z512⟩,⟨(R u114 Z925 114),Z2387,(R u114 Z925 114),(R u114 Z925 114)⟩,⟨Z1213,Z2813,Z1213,Z1213⟩,⟨(R u126 (R u90 Z1544 90) 126),Z3263,(R u126 (R u90 Z1544 90) 126),(R u126 (R u90 Z1544 90) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1597,Z3519,(R u65 Z69 65)⟩,⟨(R u79 Z556 79),(R u121 (R u106 Z2100 106) 121),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨(R (R u90 Z1336 90) u122 122),Z2896,(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩⟩,⟨⟨Z158,Z1765,Z3817,Z158⟩,⟨(R u79 Z752 79),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u85 Z1107 85),(R (R (R Z2616 u49 49) u59 59) u179 179),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1393,(R u121 Z3037 121),Z1393,Z1393⟩⟩,⟨⟨(R u65 Z434 65),(R u37 Z1913 37),Z4018,(R u65 Z434 65)⟩,⟨(R u79 Z810 79),Z2325,(R u79 Z810 79),(R u79 Z810 79)⟩,⟨Z1180,(R u114 Z2686 114),Z1180,Z1180⟩,⟨(R u85 Z1488 85),Z3211,(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨Z521,(R u101 Z2000 101),Z4075,Z521⟩,⟨Z943,Z2409,Z943,Z943⟩,⟨Z1218,Z2839,Z1218,Z1218⟩,⟨Z1558,(R u126 Z3304 126),Z1558,Z1558⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z1628 u28 28) u64 64) u160 160),Z3608,(R u1 Z103 1)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u106 Z2156 106),(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z1040,Z2482,Z1040,Z1040⟩,⟨(R (R u90 Z1340 90) u122 122),Z2909,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩⟩,⟨⟨Z184,Z1808,Z3868,Z184⟩,⟨(R u79 Z775 79),Z2219,(R u79 Z775 79),(R u79 Z775 79)⟩,⟨(R u21 Z1131 21),Z2642,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1425,(R u121 Z3041 121),Z1425,Z1425⟩⟩,⟨⟨(R u14 Z460 14),(R u101 Z1941 101),Z4025,(R u14 Z460 14)⟩,⟨Z820,(R u126 Z2358 126),Z820,Z820⟩,⟨Z1193,(R u114 Z2791 114),Z1193,Z1193⟩,⟨(R u14 Z1503 14),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u14 Z1503 14),(R u14 Z1503 14)⟩⟩,⟨⟨Z541,Z2025,(R (R Z4107 u36 36) u100 100),Z541⟩,⟨Z968,(R u79 Z2415 79),Z968,Z968⟩,⟨Z1223,Z2850,Z1223,Z1223⟩,⟨Z1580,Z3317,Z1580,Z1580⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u79 Z1587 79),Z3325,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z546,Z2045,Z4150,Z546⟩,⟨Z979,Z2425,Z979,Z979⟩,⟨(R u121 (R u90 Z1271 90) 121),Z2859,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩⟩,⟨⟨(R u65 Z126 65),Z1654,Z3665,(R u65 Z126 65)⟩,⟨Z618,(R (R u106 Z2167 106) u122 122),Z618,Z618⟩,⟨Z1076,(R u114 Z2586 114),Z1076,Z1076⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z2939 121),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1814 u97 97) u100 100),(R (R Z3906 u36 36) u100 100),(R u79 Z335 79)⟩,⟨(R u14 Z793 14),(R u106 Z2253 106),(R u14 Z793 14),(R u14 Z793 14)⟩,⟨(R u85 Z1157 85),Z2647,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u90 Z1434 90),(R u121 Z3144 121),(R u90 Z1434 90),(R u90 Z1434 90)⟩⟩,⟨⟨(R u106 Z500 106),(R u101 Z1985 101),(R (R Z4053 u36 36) u100 100),(R u106 Z500 106)⟩,⟨(R u114 Z922 114),Z2382,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨Z1201,(R u126 (R u114 Z2797 114) 126),Z1201,Z1201⟩,⟨(R u90 Z1537 90),Z3260,(R u90 Z1537 90),(R u90 Z1537 90)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1592,Z3352,(R u65 Z63 65)⟩,⟨(R u79 Z551 79),(R Z2060 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z985 u81 81),Z2429,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u90 Z1326 90),(R (R Z2884 u64 64) u184 184),(R u90 Z1326 90),(R u90 Z1326 90)⟩⟩,⟨⟨Z141,Z1658,Z3756,Z141⟩,⟨(R (R u14 Z694 14) u142 142),Z2188,(R (R u14 Z694 14) u142 142),(R (R u14 Z694 14) u142 142)⟩,⟨(R u21 Z1085 21),(R (R u114 Z2592 114) u122 122),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1390,(R u121 Z2944 121),Z1390,Z1390⟩⟩,⟨⟨Z402,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3928 u36 36) u100 100),Z402⟩,⟨Z797,(R (R (R Z2299 u41 41) u61 61) u173 173),Z797,Z797⟩,⟨(R u85 Z1168 85),(R u60 Z2665 60),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u21 Z1461 21),(R u126 (R Z3207 u122 122) 126),(R u21 Z1461 21),(R u21 Z1461 21)⟩⟩,⟨⟨Z515,(R u101 Z1997 101),(R (R Z4067 u36 36) u100 100),Z515⟩,⟨(R u114 (R u90 Z927 90) 114),Z2388,(R u114 (R u90 Z927 90) 114),(R u114 (R u90 Z927 90) 114)⟩,⟨Z1215,Z2814,Z1215,Z1215⟩,⟨Z1553,(R u126 Z3292 126),Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u79 Z1598 79),Z3524,(R u65 Z70 65)⟩,⟨(R u79 Z557 79),(R u121 Z2102 121),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1036,(R (R (R Z2458 u44 44) u64 64) u176 176),Z1036,Z1036⟩,⟨(R (R u90 Z1337 90) u122 122),Z2900,(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩⟩,⟨⟨(R Z164 u36 36),Z1785,Z3821,(R Z164 u36 36)⟩,⟨(R u79 Z753 79),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u85 Z1111 85),(R (R (R Z2618 u49 49) u59 59) u179 179),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u90 Z1421 90),(R u121 Z3038 121),(R u90 Z1421 90),(R u90 Z1421 90)⟩⟩,⟨⟨(R u65 Z441 65),(R u101 Z1934 101),Z4019,(R u65 Z441 65)⟩,⟨(R u79 Z811 79),Z2329,(R u79 Z811 79),(R u79 Z811 79)⟩,⟨Z1182,Z2753,Z1182,Z1182⟩,⟨(R u85 Z1490 85),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨Z522,Z2009,Z4078,Z522⟩,⟨Z945,(R u79 Z2412 79),Z945,Z945⟩,⟨Z1219,Z2840,Z1219,Z1219⟩,⟨Z1560,(R u126 Z3305 126),Z1560,Z1560⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z1629 u28 28) u64 64) u160 160),Z3645,(R u1 Z104 1)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u106 Z2158 106),(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z1041,Z2484,Z1041,Z1041⟩,⟨Z1341,(R u121 Z2935 121),Z1341,Z1341⟩⟩,⟨⟨(R Z191 u100 100),Z1809,Z3895,(R Z191 u100 100)⟩,⟨Z777,Z2220,Z777,Z777⟩,⟨(R u21 Z1133 21),Z2643,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1426,(R u126 (R u121 Z3132 121) 126),Z1426,Z1426⟩⟩,⟨⟨(R u14 Z470 14),(R u37 Z1959 37),Z4027,(R u14 Z470 14)⟩,⟨Z823,(R u126 (R u106 Z2361 106) 126),Z823,Z823⟩,⟨Z1196,(R u114 Z2792 114),Z1196,Z1196⟩,⟨(R u14 Z1514 14),Z3251,(R u14 Z1514 14),(R u14 Z1514 14)⟩⟩,⟨⟨Z542,Z2026,(R (R Z4110 u36 36) u100 100),Z542⟩,⟨Z969,(R u79 Z2418 79),Z969,Z969⟩,⟨Z1226,Z2851,Z1226,Z1226⟩,⟨(R u79 Z1582 79),Z3318,(R u79 Z1582 79),(R u79 Z1582 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1588,Z3327,(R u1 Z36 1)⟩,⟨Z547,Z2047,Z4153,Z547⟩,⟨Z980,(R u79 Z2426 79),Z980,Z980⟩,⟨(R u121 Z1280 121),Z2869,(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z127 65),Z1655,Z3668,(R u65 Z127 65)⟩,⟨(R u79 Z656 79),(R (R u106 Z2168 106) u122 122),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u21 Z1078 21),(R (R u114 Z2588 114) u122 122),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1375,(R u121 Z2940 121),Z1375,Z1375⟩⟩,⟨⟨(R u79 Z346 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3911,(R u79 Z346 79)⟩,⟨Z794,(R u106 Z2262 106),Z794,Z794⟩,⟨(R u85 Z1159 85),(R u60 Z2652 60),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1437,(R u126 Z3192 126),Z1437,Z1437⟩⟩,⟨⟨(R u106 (R u90 Z501 90) 106),(R u101 Z1986 101),Z4056,(R u106 (R u90 Z501 90) 106)⟩,⟨(R u90 Z923 90),Z2383,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1202,Z2806,Z1202,Z1202⟩,⟨(R u126 (R u90 Z1539 90) 126),Z3261,(R u126 (R u90 Z1539 90) 126),(R u126 (R u90 Z1539 90) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u79 Z1595 79),Z3372,(R u65 Z64 65)⟩,⟨Z554,(R u121 (R u106 Z2093 106) 121),Z554,Z554⟩,⟨Z989,Z2435,Z989,Z989⟩,⟨(R u90 Z1328 90),(R (R Z2885 u64 64) u184 184),(R u90 Z1328 90),(R u90 Z1328 90)⟩⟩,⟨⟨Z152,(R u114 (R u106 Z1755 106) 114),Z3810,Z152⟩,⟨(R (R u14 Z695 14) u142 142),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R (R u14 Z695 14) u142 142),(R (R u14 Z695 14) u142 142)⟩,⟨(R u85 Z1103 85),Z2613,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1391,(R (R u121 Z2945 121) u122 122),Z1391,Z1391⟩⟩,⟨⟨Z403,(R u37 Z1907 37),Z3936,Z403⟩,⟨(R u79 Z808 79),(R u101 Z2310 101),(R u79 Z808 79),(R u79 Z808 79)⟩,⟨(R u85 Z1170 85),(R u114 Z2674 114),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u85 Z1475 85),(R u126 (R Z3209 u122 122) 126),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z516,(R u101 Z1998 101),Z4070,Z516⟩,⟨(R u114 (R u90 Z929 90) 114),Z2390,(R u114 (R u90 Z929 90) 114),(R u114 (R u90 Z929 90) 114)⟩,⟨Z1216,(R Z2829 u53 53),Z1216,Z1216⟩,⟨Z1554,(R u126 Z3293 126),Z1554,Z1554⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u79 Z1599 79),Z3525,(R u1 Z91 1)⟩,⟨Z558,(R u121 Z2106 121),Z558,Z558⟩,⟨Z1037,(R (R (R Z2460 u44 44) u64 64) u176 176),Z1037,Z1037⟩,⟨(R (R u90 Z1338 90) u122 122),Z2901,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩⟩,⟨⟨Z175,(R (R Z1787 u33 33) u36 36),Z3854,Z175⟩,⟨(R u79 Z771 79),Z2217,(R u79 Z771 79),(R u79 Z771 79)⟩,⟨(R u85 Z1112 85),Z2630,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u90 Z1422 90),(R u121 Z3039 121),(R u90 Z1422 90),(R u90 Z1422 90)⟩⟩,⟨⟨Z455,(R u101 Z1938 101),(R (R Z4022 u36 36) u100 100),Z455⟩,⟨(R u79 Z812 79),(R u14 Z2333 14),(R u79 Z812 79),(R u79 Z812 79)⟩,⟨Z1187,(R (R (R Z2778 u50 50) u53 53) u62 62),Z1187,Z1187⟩,⟨(R u85 Z1493 85),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨Z532,Z2011,(R (R Z4104 u36 36) u100 100),Z532⟩,⟨Z954,Z2413,Z954,Z954⟩,⟨Z1221,Z2841,Z1221,Z1221⟩,⟨Z1562,(R u126 Z3306 126),Z1562,Z1562⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z1631 u28 28) u64 64) u160 160),Z3649,(R u65 Z116 65)⟩,⟨Z612,(R u106 Z2161 106),Z612,Z612⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2485,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),(R u121 Z2936 121),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z270 u5 5),Z1810,Z3900,(R Z270 u5 5)⟩,⟨(R u14 Z789 14),Z2221,(R u14 Z789 14),(R u14 Z789 14)⟩,⟨(R u21 Z1142 21),Z2644,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1428,(R u126 (R u121 Z3137 121) 126),Z1428,Z1428⟩⟩,⟨⟨(R u90 Z488 90),(R u37 Z1960 37),Z4030,(R u90 Z488 90)⟩,⟨(R Z829 u78 78),(R u126 (R u106 Z2367 106) 126),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1197,(R u126 Z2793 126),Z1197,Z1197⟩,⟨(R u90 Z1527 90),Z3252,(R u90 Z1527 90),(R u90 Z1527 90)⟩⟩,⟨⟨(R u79 Z543 79),Z2031,(R (R Z4113 u36 36) u100 100),(R u79 Z543 79)⟩,⟨Z970,Z2420,Z970,Z970⟩,⟨Z1230,Z2852,Z1230,Z1230⟩,⟨Z1583,Z3319,Z1583,Z1583⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2512152 ok2512152)
