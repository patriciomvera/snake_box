import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2614025 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 117659824472116) (lf 155655) (lf 155655)) (lf 7449485359) (lf 123709085556937) (lf 16980598971)) (node (node (lf 113810124972175) (lf 138551887888456) (lf 113810124972175) (lf 113810124972175)) (lf 12953510069) (lf 1794203) (lf 3473717)) (node (lf 153933104447496) (lf 140200551866527) (lf 15637979301) (lf 3424633)) (node (lf 12148121765) (lf 12101532530700077023240) (lf 62129722466349) (lf 109961766567966))) (node (node (node (lf 4630814725) (lf 126456051843126) (lf 4630814725) (lf 4630814725)) (lf 62126769446953) (lf 14295916691) (lf 210015244632126)) (node (node (lf 14161191059) (lf 136353804124246) (lf 14161191059) (lf 14161191059)) (lf 12685107355) (lf 16980385949) (lf 3342661)) (node (lf 10537312397) (lf 1597507) (lf 127008828350631) (lf 3539327)) (node (lf 127005338427527) (lf 1794253) (lf 69826438291503) (lf 12215148598))) (node (node (node (lf 9597689991) (lf 131954281152576) (lf 9597689991) (lf 9597689991)) (lf 132504104607889) (lf 188022327394326) (lf 3252619)) (node (node (lf 5704687637) (lf 16107044971) (lf 5704687637) (lf 5704687637)) (lf 139100906021045) (lf 69825364451415) (lf 3539285)) (node (lf 253981) (lf 14295867589) (lf 62129453998121) (lf 131951059927056)) (node (lf 97318121808009) (lf 1941709) (lf 1974385) (lf 1335403))) (node (node (node (lf 110510650499207) (lf 16107044931) (lf 110510650499207) (lf 110510650499207)) (lf 12685058227) (lf 123709622509769) (lf 3522841)) (node (lf 5838659591) (lf 35738356211743) (lf 140202699579599) (lf 3359079)) (node (lf 10625756967207314882576) (lf 127007083520135) (lf 16712016041) (lf 123155772080156)) (node (lf 1417261) (lf 8781650092566125265038) (lf 1859795) (lf 116559507521576)))) (node (node (node (node (lf 1335429) (lf 15772057652) (lf 1335429) (lf 1335429)) (lf 16040468655) (lf 123709085556881) (lf 9372081034554964132026)) (node (node (lf 783713206245908614) (lf 126458065109076) (lf 783713206245908614) (lf 783713206245908614)) (lf 16711688375) (lf 16846119067) (lf 3506487)) (node (lf 120407194837147) (lf 140200551768223) (lf 127558517031076) (lf 3539321)) (node (lf 1368103) (lf 119311039013063) (lf 16175177901) (lf 126454441230366))) (node (node (node (lf 13221568645) (lf 136351656640566) (lf 13221568645) (lf 13221568645)) (lf 132503030849705) (lf 8043744303020015894674) (lf 140204578824415)) (node (node (lf 12013756563) (lf 15033262176) (lf 12013756563) (lf 12013756563)) (lf 16845889723) (lf 16980222109) (lf 3457353)) (node (lf 4228112407) (lf 1630403) (lf 1044962122311188646) (lf 10939924496)) (node (lf 1384489) (lf 1794243) (lf 140203907735759) (lf 1597603))) (node (node (node (lf 10134610055) (lf 13422362691) (lf 10134610055) (lf 10134610055)) (lf 8855301943827497320592) (lf 122610110881991) (lf 3350935)) (node (node (lf 117110136283283) (lf 16912449643) (lf 117110136283283) (lf 117110136283283)) (lf 139101174472885) (lf 123710025195735) (lf 3473751)) (node (lf 532511) (lf 1630279) (lf 15638257865) (lf 86871887822876)) (node (lf 8560081976655523119240) (lf 5302181903) (lf 13577312605488242360368) (lf 16643981347))) (node (node (node (lf 110512261111941) (lf 16912449603) (lf 110512261111941) (lf 110512261111941)) (lf 12148056213) (lf 136904298930389) (lf 3195173)) (node (lf 47832446984199) (lf 69823216705591) (lf 9371954918371161194702) (lf 3539303)) (node (lf 1368227) (lf 127008023044231) (lf 136904835670185) (lf 131951865233436)) (node (lf 11879686309) (lf 62127843418185) (lf 1024121) (lf 11275165736)))) (node (node (node (node (lf 1597575) (lf 139650057355316) (lf 1597575) (lf 1597575)) (lf 12819226767) (lf 132505178546321) (lf 16980599021)) (node (node (lf 792713258540826760) (lf 136353669906516) (lf 792713258540826760) (lf 792713258540826760)) (lf 16711590057) (lf 16980336853) (lf 3350935)) (node (lf 981886983818403986) (lf 9371810785588483047582) (lf 61029808136231) (lf 3391869)) (node (lf 56628540153895) (lf 7969930299079227113608) (lf 16980484269) (lf 136350046027806))) (node (node (node (lf 11074183301) (lf 13087801408) (lf 11074183301) (lf 11074183301)) (lf 97318390276241) (lf 117112149942421) (lf 140204511707326)) (node (node (lf 1946329107) (lf 138553498501216) (lf 1946329107) (lf 1946329107)) (lf 1548349) (lf 1826911) (lf 3195211)) (node (lf 122608365592731) (lf 46734412161093) (lf 66528037642343) (lf 105562780467216)) (node (lf 10920940892388331929608) (lf 12249124497688531337228) (lf 140203773452463) (lf 14228414548))) (node (node (node (lf 13355901063) (lf 14362001475) (lf 13355901063) (lf 13355901063)) (lf 12550840499) (lf 999917878962176198) (lf 3547567)) (node (node (lf 810733704834072708) (lf 136355548954736) (lf 810733704834072708) (lf 810733704834072708)) (lf 103915996946589) (lf 140202833862871) (lf 3211615)) (node (lf 237585) (lf 47833655336967) (lf 132506789404841) (lf 98966515908636)) (node (lf 1532077) (lf 16040730831) (lf 1085498367919587504) (lf 17046683683))) (node (node (node (lf 86321394720901) (lf 116561655005256) (lf 86321394720901) (lf 86321394720901)) (lf 170428463505430) (lf 1117012018962530504) (lf 3424553)) (node (lf 100615985488007) (lf 140200686117051) (lf 193520556818512) (lf 3408241)) (node (lf 29140078370853) (lf 1646665) (lf 909419) (lf 10603487262)) (node (lf 12684992677) (lf 62127843385361) (lf 1024053) (lf 138549740404776)))) (node (node (node (node (lf 1089541) (lf 109963377180726) (lf 1089541) (lf 1089541)) (lf 1450033) (lf 8855446076609906933904) (lf 139105000063164)) (node (node (lf 936845489248256136) (lf 126458199326806) (lf 936845489248256136) (lf 936845489248256136)) (lf 136352328237224) (lf 16980386005) (lf 3522881)) (node (lf 4093878293) (lf 1441187619047702576) (lf 13208364209916567142438) (lf 3383707)) (node (lf 127005338443943) (lf 8560262142083443753096) (lf 69826572574823) (lf 11275624488))) (node (node (node (lf 1543577607) (lf 123158187999296) (lf 1543577607) (lf 1543577607)) (lf 132503030833297) (lf 972894631594852500) (lf 3162371)) (node (node (lf 3557007381) (lf 131956831289446) (lf 3557007381) (lf 3557007381)) (lf 106115557187765) (lf 53332690001951) (lf 3490125)) (node (lf 999903581552459926) (lf 13758963909) (lf 66527500754985) (lf 116557896908816)) (node (lf 11879653543) (lf 14027432077) (lf 9372026984762366017710) (lf 15033720928))) (node (node (node (lf 2751602697) (lf 15435874371) (lf 2751602697) (lf 2751602697)) (lf 12550824083) (lf 999917328870719638) (lf 3375385)) (node (node (lf 5838659603) (lf 139654620758136) (lf 5838659603) (lf 5838659603)) (lf 7084401006900703232156) (lf 140202833862815) (lf 3440993)) (node (lf 532497) (lf 127007486189767) (lf 16712081641) (lf 13087506460)) (node (lf 1925295) (lf 13893165199) (lf 1085497268139327664) (lf 105564391079976))) (node (node (node (lf 918828892453707908) (lf 13422649416) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819292327) (lf 190221820583962) (lf 3162411)) (node (lf 819742003734659206) (lf 140200686117039) (lf 1892579) (lf 3506545)) (node (lf 11611218085) (lf 12101532530700077023300) (lf 2056427) (lf 100066161770526)) (node (lf 15906349229) (lf 114912858284177) (lf 16712016089) (lf 12080144436))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123157382692916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449468967) (lf 132505178579145) (lf 17114816731)) (node (node (lf 113811198713999) (lf 139651399532616) (lf 113811198713999) (lf 113811198713999)) (lf 12282405033) (lf 14967070931) (lf 3359031)) (node (lf 10404368998033204142098) (lf 105015642808479) (lf 15906414757) (lf 3449251)) (node (lf 11611185285) (lf 12101532530700077006856) (lf 13429788191944845393964) (lf 116558836432926))) (node (node (node (lf 9463472261) (lf 12214689846) (lf 9463472261) (lf 9463472261)) (lf 62125695639569) (lf 14698602707) (lf 210015244501054)) (node (node (lf 10403111059) (lf 138552827412566) (lf 10403111059) (lf 10403111059)) (lf 16845873339) (lf 16980287693) (lf 3375433)) (node (lf 12684861581) (lf 565315) (lf 131407143297191) (lf 85771570872336)) (node (lf 127005875298439) (lf 1695939) (lf 140203907735783) (lf 12885426211))) (node (node (node (lf 10134560903) (lf 136352327729216) (lf 10134560903) (lf 10134560903)) (lf 7084346957107568115856) (lf 1540282755446259734) (lf 3260675)) (node (node (lf 83418980840616371454885892) (lf 16108052592) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 139100906021021) (lf 69825364418639) (lf 3359063)) (node (lf 4362330141) (lf 13758931077) (lf 66527500509225) (lf 136349106503696)) (node (lf 11342749833) (lf 1679501) (lf 62129722499121) (lf 1925283))) (node (node (node (lf 110512261111943) (lf 16107724912) (lf 110512261111943) (lf 110512261111943)) (lf 12148170917) (lf 136904298930391) (lf 3244315)) (node (lf 5838921751) (lf 69823350956087) (lf 122609976598687) (lf 3424615)) (node (lf 303139) (lf 127008023109831) (lf 15638012073) (lf 126454307012636)) (node (lf 3288703013) (lf 1712209) (lf 1859763) (lf 117659019165736)))) (node (node (node (node (lf 1597573) (lf 131953475846196) (lf 1597573) (lf 1597573)) (lf 12819226791) (lf 132505178579089) (lf 2072701)) (node (node (lf 927837191354310790) (lf 14227955796) (lf 927837191354310790) (lf 927837191354310790)) (lf 16711606441) (lf 15101288661) (lf 3522871)) (node (lf 102814874558611) (lf 7084410014100092207262) (lf 129757540286628) (lf 3187075)) (node (lf 30239724216359) (lf 119310502125705) (lf 139104396091565) (lf 10604077086))) (node (node (node (lf 10000375941) (lf 138550679928886) (lf 10000375941) (lf 10000375941)) (lf 106114751783057) (lf 1744981) (lf 140204578824383)) (node (node (lf 14161240211) (lf 15772418144) (lf 14161240211) (lf 14161240211)) (lf 12550824091) (lf 1008926177527169180) (lf 3490121)) (node (lf 87421577519247) (lf 1728707) (lf 1071984270166769830) (lf 92368640737296)) (node (lf 10920688686960707141640) (lf 1053962173398220994) (lf 140203907735727) (lf 13422362659))) (node (node (node (lf 11208351879) (lf 13423370312) (lf 11208351879) (lf 11208351879)) (lf 8855301943827497287824) (lf 119311441649815) (lf 3449251)) (node (node (lf 99516339626117) (lf 16913358972) (lf 99516339626117) (lf 99516339626117)) (lf 106115557073053) (lf 140202833862875) (lf 3490135)) (node (lf 794655) (lf 47834058006599) (lf 15638257833) (lf 10469269532)) (node (lf 10994736881380318609442) (lf 100949364644900102929432590) (lf 13577312604388730732592) (lf 16644333688))) (node (node (node (lf 110512261177481) (lf 16913031292) (lf 110512261177481) (lf 110512261177481)) (lf 846776247694688404) (lf 136903762026697) (lf 3309861)) (node (lf 100615985488019) (lf 69823216672815) (lf 8265145767599913156766) (lf 3309933)) (node (lf 1466531) (lf 7896134315035445444742) (lf 9150666052579047833768) (lf 136349911810076)) (node (lf 12685025453) (lf 62128917192781) (lf 991317) (lf 15771959336)))) (node (node (node (node (lf 1335443) (lf 105565330604086) (lf 1335443) (lf 1335443)) (lf 16040583343) (lf 132506252353681) (lf 139105067180221)) (node (node (lf 936828446616682632) (lf 138552693194836) (lf 936828446616682632) (lf 936828446616682632)) (lf 16711688361) (lf 14698586269) (lf 3375425)) (node (lf 1286173) (lf 1581121) (lf 1612349146718330950) (lf 3416479)) (node (lf 56628540203047) (lf 8560226109437932765320) (lf 15906480301) (lf 138549069316126))) (node (node (node (lf 13221666949) (lf 109964048269376) (lf 13221666949) (lf 13221666949)) (lf 132503030833321) (lf 14564368581) (lf 140204511576254)) (node (node (lf 3556941843) (lf 139653010145376) (lf 3556941843) (lf 3556941843)) (lf 35738221977629) (lf 69825498701915) (lf 3244363)) (node (lf 105014031999119) (lf 46734143692805) (lf 62129454243913) (lf 9664225296)) (node (lf 10920940892388331913224) (lf 14027432133) (lf 131407143362735) (lf 14362001443))) (node (node (node (lf 13356032135) (lf 14362894422) (lf 13356032135) (lf 13356032135)) (lf 12148170899) (lf 999917878962176150) (lf 3383707)) (node (node (lf 954848892909928580) (lf 138554572243056) (lf 954848892909928580) (lf 954848892909928580)) (lf 139100905971885) (lf 123710025162911) (lf 3318163)) (node (lf 532509) (lf 56629748359175) (lf 136904835915977) (lf 100066027552796)) (node (lf 1925293) (lf 14027448463) (lf 8892402629997261095088) (lf 17046986878))) (node (node (node (lf 95117487743109) (lf 117661166649416) (lf 95117487743109) (lf 95117487743109)) (lf 170427993604118) (lf 1117015867454570696) (lf 3457321)) (node (lf 118208171532423) (lf 106115691372703) (lf 123710025179345) (lf 3441009)) (node (lf 29139809902597) (lf 44535120453701) (lf 1941739) (lf 10940039198)) (node (lf 11611185293) (lf 62128917192721) (lf 696373) (lf 139649252048936)))) (node (node (node (node (lf 1409359877) (lf 116560447045686) (lf 1409359877) (lf 1409359877)) (lf 62125695688745) (lf 8855446076609772716176) (lf 2089087)) (node (node (lf 936845489248239752) (lf 14362173526) (lf 936845489248239752) (lf 936845489248239752)) (lf 136352328220840) (lf 15101239453) (lf 3547567)) (node (lf 10537361557) (lf 12953575601) (lf 131407277777095) (lf 3441023)) (node (lf 127005875314855) (lf 12175328519692063703106) (lf 62129856897071) (lf 12080021539))) (node (node (node (lf 4764803079) (lf 126456722931776) (lf 4764803079) (lf 4764803079)) (lf 106114751733905) (lf 1761367) (lf 3187075)) (node (node (lf 5704491029) (lf 136354877866086) (lf 5704491029) (lf 5704491029)) (lf 106115557187741) (lf 69825498701903) (lf 3359055)) (node (lf 999903581552459918) (lf 14295834821) (lf 57731273269289) (lf 117657408552976)) (node (lf 97318121824393) (lf 1679557) (lf 8855513644349823500462) (lf 15435874339))) (node (node (node (lf 4899086345) (lf 15436636262) (lf 4899086345) (lf 4899086345)) (lf 6863008549520194945170) (lf 123709622509781) (lf 3408153)) (node (node (lf 3691241495) (lf 139654889193596) (lf 3691241495) (lf 3691241495)) (lf 9298023808194401632412) (lf 140202699612375) (lf 3490145)) (node (lf 794641) (lf 113812943986823) (lf 16175145161) (lf 109961632350236)) (node (lf 1532067) (lf 16040845519) (lf 2056419) (lf 11274838056))) (node (node (node (lf 87420906365063) (lf 15772221512) (lf 87420906365063) (lf 87420906365063)) (lf 12819292311) (lf 1827035) (lf 3244331)) (node (lf 963870385950048390) (lf 140200686117023) (lf 15638225061) (lf 3539313)) (node (lf 12148088997) (lf 12101424440460528091144) (lf 1941613) (lf 105563719991326)) (node (lf 15906218125) (lf 132506252353743) (lf 16712007896) (lf 13087703092))))) (node (node (node (node (node (lf 1106053) (lf 126455917625396) (lf 1106053) (lf 1106053)) (lf 11879702695) (lf 114912724066449) (lf 17114816699)) (node (node (lf 96217938911367) (lf 117661971955796) (lf 96217938911367) (lf 96217938911367)) (lf 16711606453) (lf 14967070875) (lf 3424567)) (node (lf 87421711769747) (lf 140200551833775) (lf 129757943185604) (lf 3473785)) (node (lf 12148056197) (lf 114912455614661) (lf 16980517101) (lf 117658348077086))) (node (node (node (lf 10000343173) (lf 15772074038) (lf 10000343173) (lf 10000343173)) (lf 91882494649641645491191824) (lf 14430134419) (lf 1720444884026638398)) (node (node (lf 12013723795) (lf 139652339056726) (lf 12013723795) (lf 12013723795)) (lf 12819325107) (lf 14295867549) (lf 3408201)) (node (lf 846763051944411276) (lf 581699) (lf 1071984270166999238) (lf 86871082516496)) (node (lf 6715398561535624495238) (lf 1794255) (lf 132507192058063) (lf 12886237248))) (node (node (node (lf 11208302727) (lf 138551351017536) (lf 11208302727) (lf 11208302727)) (lf 8855301943827497320616) (lf 119311441748167) (lf 3293443)) (node (node (lf 99516339626131) (lf 16643981419) (lf 99516339626131) (lf 99516339626131)) (lf 106115557138605) (lf 69825364418591) (lf 3408215)) (node (lf 6509813789) (lf 14295801989) (lf 16175145191) (lf 138548129792016)) (node (lf 11879653513) (lf 15906480269) (lf 13577312605488510992464) (lf 16107044899))) (node (node (node (lf 92918464454789) (lf 16643981379) (lf 92918464454789) (lf 92918464454789)) (lf 12685058213) (lf 136903762043081) (lf 3211553)) (node (lf 47832446984211) (lf 69823350956063) (lf 140202699579551) (lf 3457383)) (node (lf 319523) (lf 118211393151111) (lf 136905372803273) (lf 10469859356)) (node (lf 7315267629) (lf 53331750412361) (lf 1728691) (lf 123156577386536)))) (node (node (node (node (lf 1204359) (lf 136351522422836) (lf 1204359) (lf 1204359)) (lf 11745419407) (lf 132506252353737) (lf 8389500989)) (node (node (lf 1187857) (lf 15772319828) (lf 1187857) (lf 1187857)) (lf 12953493673) (lf 16980386011) (lf 3391803)) (node (lf 981871590655615122) (lf 9371810785588751548590) (lf 129757942939812) (lf 3219847)) (node (lf 56628003282983) (lf 119311039013061) (lf 132507057627309) (lf 15771877406))) (node (node (node (lf 11074117765) (lf 139650191573046) (lf 11074117765) (lf 11074117765)) (lf 132504104607919) (lf 186922681532436) (lf 140203773386943)) (node (node (lf 7748434236364146507923) (lf 131956428636256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16845856923) (lf 1135030266031079580) (lf 3539273)) (node (lf 105014032031895) (lf 1859779) (lf 1071983720075411622) (lf 98965710602256)) (node (lf 10920940892388331929636) (lf 5436448837) (lf 132507191861423) (lf 13423108168))) (node (node (node (lf 13355835527) (lf 14227767363) (lf 13355835527) (lf 13355835527)) (lf 8855301943827363070096) (lf 118211661586583) (lf 3482023)) (node (node (lf 117110136348821) (lf 17046683755) (lf 117110136348821) (lf 117110136348821)) (lf 139101174472877) (lf 123710025195679) (lf 3539287)) (node (lf 6509813777) (lf 56630151028807) (lf 136905372803303) (lf 10940022812)) (node (lf 1433773) (lf 14027448519) (lf 132507192107185) (lf 16912449571))) (node (node (node (lf 756683911430455428) (lf 17046683715) (lf 756683911430455428) (lf 756683911430455428)) (lf 1499191) (lf 136904298930377) (lf 3162407)) (node (lf 118208171532435) (lf 69823216672799) (lf 9371954918371161129118) (lf 3285391)) (node (lf 1859747) (lf 8486430125394151096454) (lf 1925227) (lf 138548935098396)) (node (lf 11879686285) (lf 62128917192777) (lf 991285) (lf 131952670539816)))) (node (node (node (node (lf 1597587) (lf 12214362166) (lf 1597587) (lf 1597587)) (lf 16040452239) (lf 8855446076609906966728) (lf 16980598973)) (node (node (lf 7674638247921714299016) (lf 139652204838996) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 105565331554472) (lf 16980336797) (lf 3440961)) (node (lf 1946378261) (lf 4362592317) (lf 1612349146718330918) (lf 3506557)) (node (lf 56628540137479) (lf 8560262138234951729288) (lf 9298240007368015970476) (lf 139648580960286))) (node (node (node (lf 13221798021) (lf 116561118134336) (lf 13221798021) (lf 13221798021)) (lf 106114751766673) (lf 14564368533) (lf 140203706269886)) (node (node (lf 5704425491) (lf 15435915366) (lf 5704425491) (lf 5704425491)) (lf 68723839311901) (lf 53332690034719) (lf 3293515)) (node (lf 855771350710796430) (lf 11953868503918561476612) (lf 62129454243881) (lf 13087408144)) (node (lf 11342766245) (lf 1712333) (lf 140203773255855) (lf 14362632278))) (node (node (node (lf 1122313) (lf 15033172035) (lf 1122313) (lf 1122313)) (lf 12550856883) (lf 972895731106496662) (lf 3277077)) (node (node (lf 1237015) (lf 139654083887216) (lf 1237015) (lf 1237015)) (lf 139100905971869) (lf 140202833862863) (lf 3375457)) (node (lf 794653) (lf 56630687883271) (lf 136904835915945) (lf 105563585773596)) (node (lf 1433763) (lf 14966972615) (lf 1085498367919390896) (lf 98967321215016))) (node (node (node (lf 95118293082253) (lf 123158724870216) (lf 95118293082253) (lf 95118293082253)) (lf 1396149973036613654) (lf 1117015867454554312) (lf 3506473)) (node (lf 118209782210711) (lf 140200686117047) (lf 15101272273) (lf 3457393)) (node (lf 10773096719422698307588) (lf 40136939708425) (lf 1958123) (lf 92369580261406)) (node (lf 15906218149) (lf 123709085573321) (lf 2039929) (lf 100067638165556)))) (node (node (node (node (lf 2483200005) (lf 117659958689846) (lf 2483200005) (lf 2483200005)) (lf 62125695672361) (lf 14430150867) (lf 69826438225983)) (node (node (lf 10134659219) (lf 15772336214) (lf 10134659219) (lf 10134659219)) (lf 1414164371881811994) (lf 16980385997) (lf 3178821)) (node (lf 10537361549) (lf 12953559217) (lf 131407277777063) (lf 3473791)) (node (lf 127004935774343) (lf 1695949) (lf 69826572574799) (lf 12080930868))) (node (node (node (lf 2617434119) (lf 12885778496) (lf 2617434119) (lf 2617434119)) (lf 132504104607913) (lf 188022797295686) (lf 3195139)) (node (node (lf 3556941829) (lf 138553901154406) (lf 3556941829) (lf 3556941829)) (lf 139101174472891) (lf 53332689936415) (lf 3375445)) (node (lf 999903581552427150) (lf 117111478853765) (lf 66528037642313) (lf 123154966773776)) (node (lf 11342766217) (lf 15906480325) (lf 9372026984762365821102) (lf 15436374118))) (node (node (node (lf 40134926016521) (lf 1925187) (lf 40134926016521) (lf 40134926016521)) (lf 1482805) (lf 119311441764553) (lf 3473689)) (node (lf 5838725143) (lf 9298010295745849426076) (lf 122610245099679) (lf 3514795)) (node (lf 794689) (lf 127008023060679) (lf 16175145129) (lf 116558702215196)) (node (lf 1925307) (lf 14966972559) (lf 2056403) (lf 13087604776))) (node (node (node (lf 113809185431687) (lf 131954818023496) (lf 113809185431687) (lf 113809185431687)) (lf 12282290327) (lf 1794259) (lf 3309867)) (node (lf 188437) (lf 105015911309471) (lf 15235326117) (lf 3375481)) (node (lf 11342749829) (lf 99135754491495030974873608) (lf 68727060930637) (lf 10603749406)) (node (lf 8707709976289488437388) (lf 123709085573265) (lf 17114833147) (lf 109963242962996))))) (node (node (node (node (node (lf 1204357) (lf 12080472116) (lf 1204357) (lf 1204357)) (lf 11879702671) (lf 132506252353741) (lf 16846119099)) (node (node (lf 113811198828687) (lf 123159530176596) (lf 113811198828687) (lf 113811198828687)) (lf 12953510057) (lf 14698569883) (lf 3473719)) (node (lf 102815008792731) (lf 140200551833759) (lf 129757943185572) (lf 3506553)) (node (lf 6641602578041397330052) (lf 119310502125765) (lf 16175177933) (lf 123155906297886))) (node (node (node (lf 11074084997) (lf 131953610063926) (lf 11074084997) (lf 11074084997)) (lf 97318524493969) (lf 14698569875) (lf 1720444884026638398)) (node (node (lf 14161207443) (lf 126458870415456) (lf 14161207443) (lf 14161207443)) (lf 12819325083) (lf 16980287645) (lf 3424585)) (node (lf 1302559) (lf 1614019) (lf 1071984270166999206) (lf 9663963152)) (node (lf 8486285992611741450374) (lf 1925327) (lf 132507192058031) (lf 1335363))) (node (node (node (lf 13355786375) (lf 139650862661696) (lf 13355786375) (lf 13355786375)) (lf 8855234388183685070992) (lf 119311441748119) (lf 3326211)) (node (node (lf 117108525670547) (lf 16644923512) (lf 117108525670547) (lf 117108525670547)) (lf 106115557138589) (lf 105785658228184424664121374) (lf 3424599)) (node (lf 253969) (lf 7822338331541218279556) (lf 16712016103) (lf 139647641436176)) (node (lf 15637815465) (lf 6375989319) (lf 13577312605488510992432) (lf 16107462768))) (node (node (node (lf 110510650499205) (lf 16644595832) (lf 110510650499205) (lf 110510650499205)) (lf 12685058197) (lf 123709622493385) (lf 3178789)) (node (lf 47832447049751) (lf 34638576148511) (lf 140202699514015) (lf 3506535)) (node (lf 1351843) (lf 127007486173319) (lf 136905372803241) (lf 15771861020)) (node (lf 4094009381) (lf 62127843434569) (lf 137454121795762) (lf 126455112319016)))) (node (node (node (node (lf 1335431) (lf 138550545711156) (lf 1335431) (lf 1335431)) (lf 16040452263) (lf 123709085524113) (lf 208915598770236)) (node (node (lf 97316510998665) (lf 131955623329876) (lf 97316510998665) (lf 97316510998665)) (lf 16711688373) (lf 15101288605) (lf 3309885)) (node (lf 981886983952629915) (lf 9371810785588751548574) (lf 1892455) (lf 3375485)) (node (lf 30239321546759) (lf 8560262142083443769540) (lf 16980484301) (lf 131951999451166))) (node (node (node (lf 13221601413) (lf 12885450816) (lf 13221601413) (lf 13221601413)) (lf 132503030849681) (lf 14564368595) (lf 140204511707358)) (node (node (lf 1220629) (lf 136354475212896) (lf 1220629) (lf 1220629)) (lf 9224227824150620029082) (lf 1135026967093543068) (lf 3162443)) (node (lf 105014032031887) (lf 1613893) (lf 1908841) (lf 100065222246416)) (node (lf 10920940888539839889416) (lf 7315497029) (lf 140203773452495) (lf 14227767331))) (node (node (node (lf 11208417415) (lf 14228676692) (lf 11208417415) (lf 11208417415)) (lf 12282405043) (lf 122609976533143) (lf 3514795)) (node (node (lf 117110136283269) (lf 17047576702) (lf 117110136283269) (lf 117110136283269)) (lf 139101174472861) (lf 123710025162959) (lf 3440987)) (node (lf 6510092319) (lf 56630687899719) (lf 132506789404873) (lf 92369446043676)) (node (lf 1417379) (lf 14966989007) (lf 1085498367919587536) (lf 16912769148))) (node (node (node (lf 900812293645844612) (lf 17047249022) (lf 900812293645844612) (lf 900812293645844612)) (lf 170428463505446) (lf 1008925627905638600) (lf 3375401)) (node (lf 118209782145171) (lf 106115691405471) (lf 1843297) (lf 3375473)) (node (lf 1351717) (lf 8486466157489704943750) (lf 893035) (lf 139648446742556)) (node (lf 15906250925) (lf 53331750363153) (lf 1024085) (lf 136350717116456)))) (node (node (node (node (lf 873787397950718084) (lf 13087719478) (lf 873787397950718084) (lf 873787397950718084)) (lf 8781505959783715618958) (lf 8855446076609906966672) (lf 16980484285)) (node (node (lf 936845489248256140) (lf 123159664394326) (lf 936845489248256140) (lf 936845489248256140)) (lf 136351657132200) (lf 15101239501) (lf 3473729)) (node (lf 1946329101) (lf 4362592305) (lf 1612345848116068390) (lf 3359103)) (node (lf 88859811120685952352403462) (lf 8560262142083443769480) (lf 1957999) (lf 11274616867))) (node (node (node (lf 7231862348606289805445) (lf 117660629778496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132504104607917) (lf 14295802005) (lf 1148555359906676926)) (node (node (lf 1946329093) (lf 15772467302) (lf 1946329093) (lf 1946329093)) (lf 95509714830349899516968988) (lf 69825498701911) (lf 3342667)) (node (lf 999886538786652302) (lf 117111747322053) (lf 66527500755017) (lf 109960827043856)) (node (lf 92919941079177) (lf 15906513101) (lf 9372026984762366017742) (lf 15033172003))) (node (node (node (lf 4899020805) (lf 15033983072) (lf 4899020805) (lf 4899020805)) (lf 12282388627) (lf 999917878962077846) (lf 3326229)) (node (node (lf 3691175955) (lf 138555109113976) (lf 3691175955) (lf 3691175955)) (lf 139100905906333) (lf 123710025097375) (lf 3408225)) (node (lf 6509797393) (lf 118211393167559) (lf 128108608430249) (lf 10469531676)) (node (lf 1532079) (lf 16040714439) (lf 1085498367650955440) (lf 100066832859176))) (node (node (node (lf 112710479126669) (lf 126457259802696) (lf 112710479126669) (lf 112710479126669)) (lf 12282388647) (lf 1794139) (lf 3522857)) (node (lf 118209782145159) (lf 106115691307167) (lf 123709958062288) (lf 3482023)) (node (lf 10773132750418740527108) (lf 44535120437257) (lf 1925347) (lf 98966650126366)) (node (lf 12684992653) (lf 132505178595529) (lf 25233924200) (lf 105565196386356)))) (node (node (node (node (lf 4630683653) (lf 123157516910646) (lf 4630683653) (lf 4630683653)) (lf 35737416572945) (lf 14698586323) (lf 210015244632158)) (node (node (lf 10403094675) (lf 131955757547606) (lf 10403094675) (lf 10403094675)) (lf 12819341499) (lf 15101173917) (lf 3293509)) (node (lf 12684861595) (lf 106115624304816) (lf 128108608413863) (lf 3506559)) (node (lf 127005875364007) (lf 1679555) (lf 69826572574767) (lf 12214255651))) (node (node (node (lf 4765048839) (lf 15772155968) (lf 4765048839) (lf 4765048839)) (lf 132503030800529) (lf 188022797295638) (lf 3227907)) (node (node (lf 5704425477) (lf 139653412798566) (lf 5704425477) (lf 5704425477)) (lf 103916399665309) (lf 69825498701855) (lf 3391829)) (node (lf 8191210140077751713934) (lf 13490495621) (lf 66528037642281) (lf 15771762704)) (node (lf 11879653541) (lf 13758931085) (lf 9372022478413690945710) (lf 1925155))) (node (node (node (lf 4899282953) (lf 1597547) (lf 4899282953) (lf 4899282953)) (lf 1387141674136010772) (lf 136903762043093) (lf 3490073)) (node (lf 3691175943) (lf 1564735) (lf 140202699612319) (lf 3539297)) (node (lf 6510092305) (lf 118210990497927) (lf 16712016073) (lf 117658213859356)) (node (lf 1053944579064430754) (lf 16040714383) (lf 2056371) (lf 109962437656616))) (node (node (node (lf 96217938927759) (lf 136352864600136) (lf 96217938927759) (lf 96217938927759)) (lf 855784546461073558) (lf 2056411) (lf 3178801)) (node (lf 188425) (lf 140200551866551) (lf 15906709669) (lf 3408249)) (node (lf 99517413499013) (lf 12101532526851584983048) (lf 68727060930605) (lf 13087522846)) (node (lf 4228259887) (lf 132505178595473) (lf 16980599003) (lf 116560312827956))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x188a46ec34f0879 0xbe40ef48df85da 0x12e422142f985e2 0x238e270845091c3) (w 0x1a8c472c7190d85 0x1934372851691cf 0x644221864d8d92 0x1a0a474c34f0a76)) (q (w 0x9c432c88eb8e32 0x23be25f88de91db 0x9ba388c7130e21 0x5d40e582eb0316) (w 0x18ec32086670cf6 0x5d600186390c7e 0x1882333c5e30a4d 0x177431748f18b32))) (q (q (w 0x23d6472865891e7 0x1b1c325871b0c45 0x1c5e38c87168c97 0x23de08280c50249) (w 0x131447cc64b087d 0xd5c22b48fb81ce 0xcf421c48fd899e 0x1c4437848ff819e)) (q (w 0x238606e88e09203 0x240e4058585101d 0x241644785851125 0x241e17782f703bd) (w 0x20343fe846b0ffd 0x20cc23588349213 0x14c42e4490b9086 0x243e17d8632921b)))) (q (q (q (w 0x1bdc364491189ca 0x1c4c35f49138dca 0x245e19d8394922b 0x246619d85850a09) (w 0x246e1ae819b0a51 0x115236dc6dd0db5 0x17f430c491d86ba 0x24861af8456923f)) (q (w 0x2252491c601055d 0x24963d8888d05f2 0x1ad2493c5df0c31 0x72c1cd867d0da6) (w 0x24ae2d581de9253 0x10f2496c0c9002d 0xd7c00b43c98792 0x124c25283aa925f))) (q (q (w 0xe541d983969263 0x1f2c43380169267 0xbfe17f81de90cf 0x1c02497c329125d) (w 0x24d634a87018e06 0x174249bc7190dc1 0x12541d549398b0a 0x19f633e81ca9277)) (q (w 0x24f623d83bb0755 0x24fe32986c3087d 0x1dfe3b9877f002d 0x25061b1835910e5) (w 0xa3c0d281d704b5 0x24b24a1c1690526 0x9c135492d819e 0x128c1da82db0732))))) (q (q (q (q (w 0x10841d58017066e 0x179a4a2c5e5083e 0xeac129894788fe 0x10e419e8337002e) (w 0x10e24a2c92d128a 0xd1421c49498676 0x24f649e84389297 0x3b400b80cf1295)) (q (w 0x14124a6c41d0652 0x25461d9894f876e 0xb8c1374953882a 0xf5424284e892ab) (w 0x1422242c13d026a 0x181c2f344e98676 0x75c498894492af 0xa4414281a5039a))) (q (q (w 0x25162358169051e 0x1a2432786cb0879 0x256617184b704de 0x1b1a4adc16f0a0d) (w 0x257638d86c78e06 0x1c0c353495f887a 0x18ba4b1c6d912c3 0x1c0c34249658bfa)) (q (w 0x188c13786858e36 0x18ec34e833492cf 0x16524b4c39b0d5e 0x25ae282850903ea) (w 0x19c24b6c2d303bd 0x25be37986718e06 0x18da4b6c2c112d9 0x1a0c13949718bbe)))) (q (q (q (w 0x1c4c35249738ca6 0x163c28246bf8d7e 0x25de2c7850692eb 0xb0e16182d703bd) (w 0x141a16bc4a91275 0xa9c186493b82f6 0x191a4bcc13d026e 0x94c05646478c92)) (q (w 0x25ee12a85e68c93 0x25f638f86db09e1 0xa524bfc6dd0d95 0x179a4c0c26304ee) (w 0xbb44b349838bfe 0xb7c1374985897e 0x56c04c8730930f 0x175c0f785ce9313))) (q (q (w 0x18d422485fa9317 0x263e22f85fa931b 0x263c4c8c5f10ffd 0x82c13c81a50522) (w 0x264e0298169131a 0x69414885f11001 0xf5431a820b04f2 0x22142fd846b06d6)) (q (w 0x14c0b483291326 0x6f40ae89889327 0x9e417d81a50372 0xf341ea86350416) (w 0x5a4194836b07b2 0x6f64c9843b00a6 0x1a2432786cb0881 0x38c0c4898984ea)))))) (q (q (q (q (q (w 0x193c3448272932b 0x265e22186cb8d96 0x265416f86350962 0x26560c4881b01c6) (w 0x265414285f11211 0x17ec0de837108d6 0x148c4c983490bea 0x180c27541bd8a3e)) (q (w 0x265631a863107aa 0x179c1ea848309d5 0xc2c15482a50c5e 0x82c13c81a50526) (w 0x264c21d81bd132a 0x147c029816909de 0x179a0dec5210a46 0x175c4474483854a))) (q (q (w 0x6921c4c46b0712 0x6f24c9c2050372 0x18140ef41bd8bde 0x26660ae8836932b) (w 0x266e0b481a50526 0x266e4cd82891331 0x193c33a895b035d 0x15041f683810d56)) (q (w 0x1f8c44f859500be 0x73410281990bae 0x21cc1ce83cd1336 0x221444e846b06d6) (w 0x14c0c483490652 0x17ec30585210a46 0x12143bc495b8a3e 0x238422180d501c6)))) (q (q (q (w 0xe0435186530d86 0xd241f6805f0a82 0x38c4cb46c389de 0x206c235881891c3) (w 0x23844cbc7d70d86 0x1ab24cdc349096e 0x150434583810ca2 0x220c13983ed00be)) (q (w 0x2254416846b01c6 0x266e1a4899b0fe6 0x209c4cec4b711c1 0xdac1e685d711aa) (w 0x82c102899b0712 0xca414481a5041a 0x14c0c481690692 0x209c4ac8840933f))) (q (q (w 0xe241b583cd0bae 0x1f624d0c3490652 0x265a361c90b0d86 0x8144d086c312b2) (w 0x17d40d2820d0416 0x14c0c481690692 0x12143bd46c3896e 0xdac1ec84ef0296)) (q (w 0xca44cbc83508d6 0x9e413e815d0bf6 0x256c4cf80530d86 0x268628f85230bf6) (w 0x69414285f11021 0x268e0b485d7040a 0x19d44d2c6dd0d55 0xfb40d88381134f))))) (q (q (q (q (w 0x23524d4c2210a82 0xf3402f89a91346 0x211c235836b1106 0x267c4d087f3112a) (w 0x14c0c483490652 0x256c28f85fb0a46 0x25642f887f4933f 0x268e47088129343)) (q (w 0x211a4d0c4b71342 0xa4414989a102ba 0xd244ad899f0336 0x57441a495b8312) (w 0x19863288660933f 0x57441a828f1321 0x6f428f895b131e 0x256e05d8750837b))) (q (q (w 0x18fe320863f0005 0x190621686bf06f5 0xc7a4d0c20b0349 0x4e24d5c20b040a) (w 0x17bc0de49ad820e 0x255e2118956935f 0x1a2a33bc6510ced 0x15041c046518ca2)) (q (w 0x26c602f868b87da 0xe6a33dc67b0395 0xae40ef46b38d66 0xb4415f81de8573) (w 0x26d641f87551367 0x26a237ac6f70de9 0x164c28349a980be 0x18140da83ab03be)))) (q (q (q (w 0x9e431781a50c06 0x17ec4c684490416 0x26de02981690652 0x141401a83bb068d) (w 0x26060da89809373 0x250a4dcc42b1371 0x98c4c08187000e 0xeac2ff85e704ee)) (q (w 0x26e42b981f50b1e 0x6d402981690652 0x148428f85fb088a 0x6ba4a1c36306ba) (w 0x150434586ad0cee 0x20cc3ec884100be 0x2ec3ad498182ba 0x26ee2f9880a9373))) (q (q (w 0x26f6329868312a9 0x55441f82d70ea9 0x1bdc35442d782ba 0x256e060895a8d53) (w 0x7f2054c0a904b5 0x17cc3fb49bf80ea 0x270e4bb83aa9383 0xb5a4e2c5f30fe9)) (q (w 0xb5e1b183290526 0x271e0ae81550ea9 0xa401784150135 0x1cc42848977068e) (w 0xca40d8815b0432 0x15042e0842b09de 0x1a2c355864f0cea 0x5741a487d900be))))))) (q (q (q (q (q (q (w 0xd74290851f0312 0x25de16b894306c6 0x26ac09e82cf0e91 0x83410581550296) (w 0x11242258289034a 0x14c0b489770bf6 0x1e024bbc2d70a3e 0x834105814b027a)) (q (w 0x11242258289034a 0x272602981690bf6 0x141a4e1c5ff1385 0x36c13a49cb8b22) (w 0x27240ae8832939b 0xb5c1ae851f12ee 0x179c2bc89c292ef 0x148428f832904ee))) (q (q (w 0x11142fd427786c6 0x210213bc51f04ee 0x5cc0ba49c382ba 0x270c14789ba9393) (w 0x190605d8640939f 0x8142918939139d 0x9dc0298169034a 0x147c4a182d712ee)) (q (w 0x18ec31c800284ef 0x18e62f9880e85af 0x57431dc2891089 0x250e0a587929273) (w 0x27324bbc1050271 0xa3c31c49cf85da 0x274e0ae884493a3 0x9de2f7827713a2)))) (q (q (q (w 0x275607186cb0881 0x6241a489d79056 0x276613b88a3050a 0x1974339c6f70ce5) (w 0x18e64ec863893b7 0x18e24cac5791329 0x38c13946398bde 0x270614289c093b3)) (q (w 0x20b24eec255055d 0xb8413a49df93aa 0x278e2fe863093c3 0x264a4f2c5f31001) (w 0xb7c13a499382d2 0xa4c4d089e293cf 0x9b44ea8837114a 0x278a4d0c18902d2))) (q (q (w 0xa240d2882d0416 0x278a4f4c1690526 0x27a4423881304f2 0x270440949a19342) (w 0xa3c14489c49383 0x6244ce49c19382 0x268a4e2c28f13ca 0x9b44e28837096e)) (q (w 0x18e40ae89a11382 0x14c0c4834904ee 0x1b0c41b42778a46 0x18e641a884708be) (w 0x227a4d0c46b06d5 0x25042eb87e31352 0x25061a483cd06c6 0x1b0c3f989a91105))))) (q (q (q (q (w 0x1b0e21d81890692 0x67c4f1815d0c71 0x9dc291820b0332 0x265a4d4c51f0bf6) (w 0x17ec13b832902ba 0x9e44f1827d0876 0x14c0b489a9034a 0x272a4cbc5230a3e)) (q (w 0xf341b549a983d2 0xca42e085d70712 0x259425b88d49383 0x209c1b583d511c2) (w 0x27041a483290712 0x268a1c4c5fb0876 0x25944ef84b702ba 0xd24194836b07aa))) (q (q (w 0x259444a49a38876 0x206c47089590962 0x268c1b8846b1216 0xd242fa89970336) (w 0x9dc29180530312 0x22124acc51f0bf6 0x267a4cbc35d08d6 0x117c4cc49a384ee)) (q (w 0x147c2fd89591346 0xe244e0889e92b3 0x8744e443898bf6 0x6bc06b80df05d2) (w 0x19d4139826f0362 0x1aac329864f0d06 0x17c2a0868b0d46 0x200443988a50c9f)))) (q (q (q (w 0x1ecc44d87e3103a 0x11ac1c4899b10a2 0x278c2fd834908be 0x223c48285d08713) (w 0x26744cb88710c9e 0x1f8440d87ff112a 0xe243d7884d1116 0x694106820b13c6)) (q (w 0xa4c14782891326 0x5a41a485fb12b2 0x148c28f80530312 0x114a1c4c60b04ee) (w 0x2754452464f883a 0xca41ac89448ca7 0x19d6290851f00a6 0x1f624a2c2850349))) (q (q (w 0x18d4304495982ba 0xf541d283890a46 0x265e029832906d6 0x234a4cdc3450a11) (w 0x266c00b46c38d86 0x265c2f38421133b 0x148428f826104ca 0xca410581d702d2)) (q (w 0x98602981d90cea 0xb6a4cbc2531339 0x9841b18931051e 0x75c0e683890652) (w 0x253407c426183b2 0xeac23f85e704a6 0x24f421c84530776 0x14841b1845f083a)))))) (q (q (q (q (q (w 0xca40b48053125a 0x1b0a498c1d9033e 0x18d431c89411382 0x148c28f8189037a) (w 0xdac1ea838904ee 0x265a0dec0530652 0x174c4c0463984c6 0x5c21084390a06)) (q (w 0x18e4135816f030a 0x147c0c48349037a 0x5a449685210a46 0x67c102820b0522) (w 0x24c41b583cd04c2 0x14c0ec86750652 0x5a41488945051e 0x35422041bd80a6))) (q (q (w 0x7e415182da84c3 0x57414788348c73 0x224c4c88277037a 0x224a0dec2770712) (w 0x17c441542778be2 0x1b0e03a80968ceb 0x2112496c9d51145 0x24f60ae89318be2)) (q (w 0xe624a0c239012d 0x95c2f349458676 0x414056494d8842 0x5743fb4981818e) (w 0x228c0c489d6932f 0xd241b189af1272 0x263c4d043898712 0x1d4249cc3290bf6)))) (q (q (q (w 0xe2449c499d82aa 0x6f6029851f037a 0x1a8a1c4c57b0c1d 0x17cc44949a18e32) (w 0x26be38c866e9347 0x17cc41a46838d06 0x23ee17688fa9383 0x206a4e2c5f31129)) (q (w 0x17cc44249c98be6 0x275e04f813693ab 0xab615682ab0bcd 0xae24efc5ef0ffd) (w 0x238444b42b9858a 0xdac23688e1903e 0x18d425883d50bf6 0x6240d2820b131a))) (q (q (w 0x14c194834902d2 0x27a62f8880293cb 0x27a423485ef1321 0x24b441549918bf6) (w 0xd240c485fd1322 0x264623685fa925b 0x24b431783d506d6 0x147c0de89e50522)) (q (w 0x238402983290a46 0x624496862f0962 0x6f44f282910692 0x20e2470c51f0a46) (w 0x1344496c7870292 0x15e44db49e989ca 0x23841b189e90c5e 0x148428f89e50526))))) (q (q (q (q (w 0x1412470c1bd0a46 0xeac1b583870b26 0x180c4ca83d50bf6 0x263431886350af2) (w 0x5a4470819f04f2 0x148428f80530652 0x118c32943878a46 0x22cc41683490bf6)) (q (w 0x147c0de83870312 0x17ec23489c48a43 0x22cc29082851022 0xe1e0de851f070e) (w 0x141a290c5f111b5 0x23862848653877a 0x6c24c6c5ef11b5 0x4f43c349b792de))) (q (q (w 0x27a620e843893cb 0x27ae26282e50c45 0x27b61b1835908dd 0x15044f7c05f0361) (w 0x27ce05d875293e3 0x262043c0870275 0x166430f49f580fe 0x27e6381871a93ef)) (q (w 0x27ee2a384f90a51 0xe0a4fec5b103bd 0x133c22846bf8d7e 0x108c264845093ff) (w 0x3bc21284549403 0x17c02c87369407 0xb2446582b88e6f 0x281e36e86e6940b)))) (q (q (q (w 0x282615d82cb03bd 0x202a505c4d90c65 0x244c2204a0d8ab2 0x281c35549138a32) (w 0x281e1eb85bc8d57 0x149a507c8e706fd 0x1c0c3794a1189f2 0x1c0c38d86269427)) (q (w 0x1862313c5150dc6 0x27e43714a158af6 0x1b9637b86e493f3 0x13da37bc4d309ed) (w 0x1b8250bc3fb099e 0x140421c49af935e 0x286e1a4852c9433 0xe0c2e58a130d4d))) (q (q (w 0x85a353c05d07e2 0xd242944a1380fe 0x239437e4a1d8312 0x288608382ae943f) (w 0x193a4aec95d087d 0x14e443b464f88b6 0x17ac4494a238a86 0x1862513c5e9144b)) (q (w 0x18644654a298b0a 0x2222515c5790ae6 0x14a2516c88f0b32 0x176c3184a2f808e) (w 0x28ce1f883829463 0x115a323c6470005 0x15142944a3589a2 0x7bc2854a3789f2)))))))) (q (q (q (q (q (q (q (w 0x28ee02e83829473 0x4f251ec34f1311 0x1ec04c4a3f80fe 0x290e2ad85d89483) (w 0xe5a17fc30505fd 0x13442294a4586c2 0x88410f8740948f 0x1d0615185e6843f)) (q (w 0x18ba34cc69b0d31 0x25744f544f389e6 0x2041f0469b898a 0x16641a7891292bb) (w 0x27ae4ca86309227 0x29263a2822311a5 0x292e39c8223111d 0x1b8637089a106fd))) (q (q (w 0x1412371c7030dc5 0x77a381c5870672 0x14924d0c2cd057a 0x88c4204a4d89f2) (w 0x16ac4ca4a4f8e62 0x1d6a528c6350c66 0x142a15ac881056a 0xc043194a538bb6)) (q (w 0x188a52ac99503be 0x5ac12d4a57898a 0x18262bc860884b7 0x16da2dfc5750b7d) (w 0xca41b745b78aea 0x16ee2ba85ba86df 0xdb22dcc5750b71 0xca41b5436d8652)))) (q (q (q (w 0x10a6195842886d7 0x23f21a3c327068d 0x5a40d248fd88c2 0x69e0b481a6834b) (w 0x16522dec5750b79 0x59c0c345958ae6 0x2a615580a8830f 0x281a155c6130c71)) (q (w 0x15bc2c146398aea 0x65e0b281968b07 0x5da19ac3230669 0x1e944da417782c6) (w 0xf2626183c8936b 0x244a353c2230d4d 0x58c0ba49138a66 0x1916322800282eb))) (q (q (w 0xa31ec63d0005 0x19e40e540038c86 0xa76346829c8397 0xe6a321c6af0735) (w 0x1ad41cd46798d62 0xe6e35b839a8d1b 0xf2a1d8c6b90761 0x1b3c23c43cb8d76)) (q (w 0xf2e38c83ca88f3 0x197a14ec7130539 0x1b741d8465f8dba 0x19b6385866c8763) (w 0x190a0e5c70b0395 0x1c3433446438e16 0x18f6386863c8cd3 0xa33cc70d0cf1))))) (q (q (q (q (w 0x1b4c34f40038dda 0x191636986448d3f 0x195a346c6d30d19 0xe8c00b46578d22) (w 0xcae19580168747 0x5a193c327002d 0xc8400b469190be 0xca619480168643)) (q (w 0x5a196c32d002d 0xea400b439f873e 0x1abe3ee80168753 0x5a358c84b002d) (w 0x20c400b46b5909e 0x1ae643580168d6f 0x5a35dc86f002d 0x214c00b46cf90c6))) (q (q (w 0x1b7640b80168da7 0x5a376c85b002d 0x1fec00b470b90ae 0x1c4e39a80168e1b) (w 0xeaa00bc759002d 0x1ea41d54015802a 0x2e00583aa8e33 0x1c62008c0110755)) (q (w 0x5ac05443ab8f86 0x1a463e086908153 0xcb2190c7a70641 0x1e64357432d82da) (w 0x1ac63d686b08d5f 0x1ada35ac7b10d69 0x1f3c35c46b78f4a 0x1aee3e986ba8d73)))) (q (q (q (w 0x1b4a367c7c70d9d 0x1e8436e46d38f6a 0x1bb63de86ec8dbb 0x1c32385c7b90e15) (w 0x1ca4389470d8f3a 0x5e3a680168e27 0x2512353c5410d4d 0x219a38cc40d0ab6)) (q (w 0x231c0058011002a 0x1cd632882708e53 0xd3c40247598e42 0x84c18547a98ffa) (w 0xc2e2fe89650c66 0x1f0e40585991009 0x13e42d1819b0a4d 0x25bc2e5419b8aba))) (q (q (w 0x88c02c83f30366 0x1f7622e843887e7 0x18ca3fdc3ed0705 0x8ac0ef48178bfa) (w 0x35c31f4831846a 0x213e06286b49097 0x1804429c2511441 0x171a42bc31f1062)) (q (w 0x6b242dc56f0ae2 0x2b242fc16502c6 0x414129842501da 0x1844334863818a) (w 0x231c418874290d7 0x1bac2c1486f8f96 0x19cc38245838d1a 0x1bae27288168d1b)))))) (q (q (q (q (q (w 0x205a4a2c16f04d5 0x19524b7c4e505f6 0x64428b40038006 0xbb425f86248cab) (w 0x29661ad8390940f 0x1ca252dc35711c5 0x1ada52ec4e309ba 0x297e0058011002a)) (q (w 0x1aea530c18f04e5 0x298e467800b0022 0x1c603880670135 0x1712520c0611481) (w 0x1d40484a658af6 0x37e06f884a94cf 0x1dea425c0c30201 0x36c1384a6981ea))) (q (q (w 0x2486079892094d7 0xc7a536c7170c45 0x29044334a6f85be 0x3cc4334a4180e2) (w 0x8043104a7181da 0x93c14c41ff83fe 0x72c33f420184d6 0xba413741cb844a)) (q (w 0x19fe1ae8450844b 0x205a509c3031425 0x83c4b64a73860e 0x6ba53ac1690aea) (w 0x30a53bc16502c6 0x139442340038006 0xb1c3b640c38ef6 0x19843844a798592)))) (q (q (q (w 0x236c272879294f7 0x29fe2d185d694fb 0x9aa540c05f035d 0x162c4834a8392da) (w 0x2a1e2b8861e950b 0x149253dca7b0bed 0x17c1c04a8986ba 0x2a3601a83269517)) (q (w 0x6ba1f7c3ef0705 0x117448e401d803a 0x33c35c491d883a 0x19cc38285f6951f) (w 0x276e4ed81b29523 0x2812549c9a50e0d 0x2a32502c2c90f9e 0x24d42fb4a8d82ce))) (q (q (w 0x2a562588456926b 0x2a5252fc83f14bd 0x2a5e06a8a958692 0x236c3c98a7d121d) (w 0x2a6e06d82729533 0x2a763c184a70e91 0xb4c54fc58b123d 0x2041ff80969543)) (q (w 0x1c8c25387449547 0x2a9e00a8328954b 0xbec5288237063d 0xc7c54285d89553) (w 0x169c0cf8526950b 0x2c00886d29557 0xe0a556c89d002a 0x3244a44aaf92c6))))) (q (q (q (q (w 0x2a8417f86329563 0x107422c4ab38bfa 0x8b417c89ea956b 0xbec31a49eb846e) (w 0x2ae60c881ae956f 0x2a1255dc241063d 0x19fa542c2410822 0x187a33fc45d083a)) (q (w 0xd2422b4abd8b2e 0x100c3944abf81aa 0x1a144774ac187ee 0x2b0e300861891df) (w 0x205c4b2821314a9 0x12fc46d4ac59542 0x162c30c4ac78f26 0xdfa564c1df12da))) (q (q (w 0x445464acb865e 0x2b3e32886e8959b 0x1aca568c30914a1 0x298a569c4bb0966) (w 0x77a531c8cf002a 0x233a56ac237045a 0x2b5e2ba85790c5e 0x13c256cc34908b1)) (q (w 0x33c00b4aaf955e 0x3cc3a44adb819a 0x2a9a56ec0cd15b6 0x1b3a553c35706be) (w 0x2b7e46180150022 0x23fa570c0c90651 0x9441354ae3883a 0x2b6e0648ada95cb)))) (q (q (q (w 0xca40b589830755 0x83c0d24ae7865a 0xe3a574c5290a4a 0x10e2575c3970052) (w 0x84c2dd4aed8192 0x2bc640b896515df 0x1822579c3c1123d 0x10941954af588fe)) (q (w 0x2be62d783e095ef 0x179a21bc43704d5 0x1a0c0d74afb88fa 0x2bfe1e885bc95fb) (w 0x9aa1f7c05b07dd 0xb841384b01819a 0xde44244b0381b6 0x25a582c3250646))) (q (q (w 0x1142583c0990046 0x36c4f04b0989b6 0x14941c3852693c3 0xdb2585c61b070f) (w 0x2c3e28d8b0d87ae 0x1441ea844f06d5 0x2c461f684f0889f 0x25c04c802300f1)) (q (w 0x2c4e1fa84f68047 0x75c1884b1589ae 0x48403c430f861e 0x2640f6802b0786) (w 0xf541b741218126 0x27ae2d189ea8623 0xdb2517c045145d 0x115458bc45307aa))))))) (q (q (q (q (q (q (w 0x8241234b19884a 0x1f7c29b87e69637 0x2c7e03a809a963b 0x2c862c481810a0d) (w 0x6f629281bd0a4d 0x1412591c4f90a0d 0x2c9e2a38b2589f2 0x27ea594c32f0af6)) (q (w 0x107422a4b2b8692 0x2cbe4fc8514965b 0x2cc62a384f90379 0x16741a583c90795) (w 0xe7425543c991ca 0x167602d8a328797 0x18d2519c8e50881 0x1a8c1c04b338412))) (q (q (w 0x2cd607b8b2c8703 0x9ba59bc40d09ed 0x38c2204b3982ca 0xdec02d87329677) (w 0xc8c19283e30826 0xdee27c85e680b7 0x1d5a59ec5ef1099 0x17bc4344b3f82a6)) (q (w 0x2d0e2f987f89683 0x2d1625b82e30c95 0x1f6a5a3c55f0bf5 0x15342b388590caa) (w 0x14bc1bc83ed10c2 0x1b943548323064a 0x2d2e5a1884c9693 0x2cea5a6c5971661)))) (q (q (q (w 0x16ac31a4b4f864a 0x18d410a813c96a3 0x287e50f85f696a7 0x10344244b559676) (w 0x2d660c2826a96af 0x18ba5adc3590a49 0x2a4c1bf4b5d8b46 0x2d8626a863496bf)) (q (w 0x2c1904b638b52 0x2d9e1fd8b65802a 0x17ac43484991099 0xf4c09e4b698bd2) (w 0xb1c0884b6b89ee 0x150c1bf42a18542 0x61a5b6c323064a 0xc9432a4b6f83ea))) (q (q (w 0x2d9e2038b668cab 0x150c5b68a930bed 0x161448f4a9380be 0x2dc626c863496db) (w 0x16a45b9c4e70c69 0x17f4166861896eb 0x16c5ab4b778b22 0xb540658b5880b7)) (q (w 0x2d6616a8b4296af 0x11525bcc3fd09ed 0x114a5bdc45307aa 0x15942fd4b7d88be) (w 0x2e062b087da96ff 0x2cfa5c1c5530bf5 0xeec21c4b3f96b2 0x2e164fd885896b3))))) (q (q (q (q (w 0x19525c3c15d105d 0x21745b34b898a76 0x2e2e2348b3c96cf 0x21a25c6c54d0bf5) (w 0x151c2fd4b8b9716 0x29ae1768a6a971f 0x21625c8c2e311e1 0x17c44344b938a8e)) (q (w 0x1442294b958ff2 0xd9422b4b9788a2 0xa445a14b9981e6 0x107422f8b969687) (w 0x2e7623285fa9737 0x115c1e784230021 0x11941cb893308aa 0x11621cbc045009e))) (q (q (w 0x118c2fd493381e6 0x2e862c28506973f 0x61a5d1c3470a11 0x239c59d4ba58b26) (w 0x150402f88e786fe 0xc8c19282910fb6 0x9c4171882e974f 0x19442f987f9051e)) (q (w 0x21340718b4f0d9a 0xa3c5c34ba990a2 0x55425387569757 0x1fe42f88bad90d2) (w 0x2ea423488551756 0x2e1e1498b869753 0x21825d7c5db1615 0x9942834ba7974e)))) (q (q (q (w 0x2ece2ac85fa9763 0x2bbe3178aef0c65 0x1f7619d841d0fb9 0xc7a1b2c36508b1) (w 0x1bf42fb45cd8b9a 0x2ede2ee8b96976b 0x17625dcc4d31241 0x445b34bbb847a)) (q (w 0x2d960088b6496cf 0x2d9a561c5851585 0x2d925b3c3fb10ba 0x7ec2ca4b6590ba) (w 0x2efe2108948977b 0x18d25e0c4f90a11 0xe3a5e1c3cf07a2 0xcec1c74bc586b2))) (q (q (w 0x2f262b085fa978f 0x15344248b8910b1 0x17ec4324bcb8aca 0x136427b4bcd96d2) (w 0x1ba432889e10efa 0x1f6c41781910caa 0x1df24f0c291051e 0x2e5454d85fd1416)) (q (w 0x1ba4328826f05be 0x14bc4f081910caa 0x20545b48865179a 0x21945e6886d1702) (w 0x1584432465596d2 0x21424f0cbcd16d2 0xbb43be80e30dee 0x1f6c0c8826f04e6)))))) (q (q (q (q (q (w 0x144c374865113c2 0x2f3429786550b32 0x2f345c98815064a 0x218232acb6910ca) (w 0x2da443286551766 0x1df60fc85948cab 0x123c42686410ead 0x17c19183250916)) (q (w 0x2e5a320c65507c6 0x19044244b938846 0x6245c24641968e 0x19dc49b81b11712) (w 0x1741be86ad0d46 0x212439985410446 0xfd41fe83cd10c2 0xc8c1928b6516ce))) (q (q (w 0x219432a864107c6 0x1f6a320c81516d2 0x2c12320c64113c2 0x2162373c6e7134a) (w 0x1a8c49b8b89164e 0x1a521bec05d06fa 0xc941be469592c2 0x2f243ed85410646)) (q (w 0xf8c5b48865102a 0x100442483b70766 0x1024399840710c2 0x2e2c1bec6550c82) (w 0x26a21d9cb6910ca 0x2b0c30c81df0bb6 0x173c2ec820912da 0x1e9c02d85850ab2)))) (q (q (q (w 0x1fe41d98ba710ba 0x2cec36486a90be6 0x11b4428884d1092 0x21941be846308d2) (w 0x16e40a832516d2 0x151c42c86e71711 0x21241f6852f102a 0x2e0402d88550abe)) (q (w 0xece4728b4e86fb 0x190602d8b8710a9 0x21342f98bab0ff1 0x16c42a85fb08d6) (w 0xecc351465586fa 0x21241f68541160a 0x205432087db0caa 0x17221d9c05b10aa))) (q (q (w 0x20bc2cb86558442 0x1fe442c828f1662 0x24dc37c85f31712 0x15044d886a3134a) (w 0x21241f68815064a 0x1b9e02d885508ca 0x21343738b430fb5 0xecc428898f0bf6)) (q (w 0xe5c574437d86fa 0x13e42a9835d13f6 0xece1718620872f 0x2182373c0d504e1) (w 0x1194399c37d16fe 0x2dfc2358b3c9353 0x21b24f0c37d10c2 0x2d3c59f8b4516da))))) (q (q (q (q (w 0x21a4399846b109a 0x16c42a881513c2 0x26a4428837d10c2 0x11ac1478b4a9353) (w 0x1cce4d4882f0e66 0x102e20580770135 0x17ec2d18ba910d9 0x1f6c5c488591662)) (q (w 0x1b243728b490c82 0x218440a843b169e 0x2154399884906fa 0xb545a046c980b6) (w 0x14145ab8346905f 0x12a451485db0bbe 0x20bc2f788690b0a 0xdf443085f30ff2))) (q (q (w 0x263c42681550eae 0x16c42a86c910a2 0xb5451446c98e66 0x1b845e547578bfa) (w 0xc9402f86c90a5e 0xdf443088150646 0x1f6a192c7331092 0x175a192c3250c82)) (q (w 0x17a4432437d87ee 0x17ac4268bad064a 0xc94432805b10aa 0xfdc2ad8bc680b7) (w 0x16b42e8432586ae 0x1b261eb862e8c83 0xdb422846e187aa 0x1f6e5e185d48e67)))) (q (q (q (w 0x14123fcc42308a5 0x2dbc28248158bc2 0x18ba417c5e10a12 0x7cc0c3484989a2) (w 0x2156183827e90a3 0x1ad242cc0670721 0x2234008800b002a 0x214e180885290c3)) (q (w 0x8bc0ef89951366 0xda457b486d8472 0x16f24d4c45708a6 0xbac49449e18412) (w 0x11a42fd4af785d2 0x2cf61dd8346960b 0x2d062838b3f806a 0x13e42c28b438a0a))) (q (q (w 0x15342fd846d160a 0x2d2e01a81869693 0x1d525a7c50503e2 0xfe44ae4b5785aa) (w 0x2d9629e85f692bb 0x2d9e21080c90c91 0x4424ebc09d13ad 0x10040084b69854e)) (q (w 0x14f445c4b6f87ea 0xbfc4f14b818a6e 0x2e1e0718270970b 0x129c4474b8991d6) (w 0x2e2e05c80c10ed2 0x2b7e461800b15bd 0x142a584c4231611 0xf7c2dd4b958b26))))))))) (q (q (q (q (q (q (q (q (w 0x12dc21f4ba7842a 0x145c4d7885e9753 0x1eec3e2834f0442 0x59429785470ab2) (w 0x1a244bf843e9757 0x2f0e2f8879a975b 0x23c24d3c9a70705 0x1eaa5e3c6510e42)) (q (w 0x26bc28a4bc98abe 0x5941a78516935f 0x2f362f487c89797 0x2a060b181651501) (w 0x1eac110855b0f89 0x1c2433b8a8110be 0x2b8e22e8ae2979f 0xa043d18bcf0bed))) (q (q (w 0x1f2414187970a5e 0x17a43e64bcf850a 0x1a6e06e869a97a3 0x2a02508c19f1421) (w 0x16145e84a919522 0x1f3448c87ae97a3 0x13e45e785e90bd6 0x150c3d585390f76)) (q (w 0xa0c3cb853f0f8a 0x187a48cc2850f92 0x10442ec4bd3896e 0x2f3c3d182210f8a) (w 0x2a443d5885f0432 0x19dc0d780590e4e 0x58c0b285f70e12 0x1f2414187971232)))) (q (q (q (w 0x1f12393c281050a 0xa043d1822117a2 0x1c2433b885f0e4e 0x246414287c90bee) (w 0x205a393c2830f2e 0x1b9428a491989a2 0x15943e24a918d0e 0x23ac5da4bcf8f56)) (q (w 0x17ac24c87ae97a3 0x2f5414787c897ab 0x12840a9874a97ab 0x9ca5eacbd50f46) (w 0x1b2c21f4bd78ca2 0x2f6e23585fa97b3 0x1e8a4e5c1811395 0x2f763db828f02ba))) (q (q (w 0x2f441394bdf97aa 0x2f8e10c831e97c3 0x2ce43b882df0dd5 0x1d2a375c1651536) (w 0x17ac3d784a702aa 0x2f7c3e48bd50f6e 0x2a6e2d189e28ee3 0x1452544c4f91511)) (q (w 0x16645974b398dc6 0x5743db4bd591e2 0x2f962318b8e97bf 0x3543e883491469) (w 0x24dc13989550a2e 0x2f3a5f3c16511d6 0x217e42f805f0442 0x14bc5f3866f035e))))) (q (q (q (q (w 0x118c5f287bb0bf6 0x1c9c3cf816302ca 0xa3c3d182910f2e 0x1a163428620979f) (w 0xa3c3d18bcf17bd 0x2f9e1de8346979f 0x2fa631b85dd08b1 0x17c2cc89af14ed)) (q (w 0x15842a387970f76 0x1eba4d7c52f02ca 0x1f342f78beb960a 0x217c53b4bed8ee2) (w 0x1a1c3398bed0a5e 0x1e5c3d180e304e6 0x1e7c0b28291051e 0x1c9e5e787b30e4e))) (q (q (w 0x1c820b2c16513b1 0x1c9c5ee485f97ae 0x1a3634681ae8e4f 0x1dc43e687271799) (w 0x1dc62108ab08e4f 0xdaa4ecc7271785 0x2ac62938a7787ae 0x9821bec5a906f9)) (q (w 0x168c58542618692 0x1c9c2f9879a9787 0x2eae5d587aa979b 0x1d2a5e7cbcd17d5) (w 0x40405c8bd7894e 0x17ec23587ab00be 0x59407186890cbe 0xa24149879f0f2e)))) (q (q (q (w 0x2f343d787270f36 0x2f5a5eec9d90f9a 0x10cc59342b38566 0x1e8c5e78bde97af) (w 0x2d145d44bcf97ba 0x2f3a5efc0e317bb 0x157c5d54beb8ac2 0xa243d14bab979e)) (q (w 0x2eae5f587971756 0x2f2c374865102c9 0x151c2af87bb0f56 0x2f3c2978bab0f3e) (w 0x1c9c159879a82cb 0x2eae2d589a08567 0x5943e4c5ed0f91 0x2f0a0b2c7270f36))) (q (q (w 0x15644c74bc38a9a 0x1ecc5e687af1797 0x269c5404bcd82ca 0x1edc5e483ed00be) (w 0x10e43a5832f0936 0x1c9c3cd80af0172 0x117c20e8bcd0f8a 0x1d2e29781650f66)) (q (w 0x19bc3e888eb0dd5 0x157c3d58a81135e 0x263c29785f10f9a 0x2f343e281650f66) (w 0xa243cf87270f36 0x1d2c159825e8dd7 0x5943d98163131e 0x1c9c3cd89d90f9a)))))) (q (q (q (q (q (w 0x2f6a0b1c6eb0f46 0x2a043d5825f8abe 0x58e0b186810ce6 0xd741cb827d13f5) (w 0x14d43d587bb123a 0x1efc0d481630a82 0x2f343e281650f66 0x5944c787b282c7)) (q (w 0x58e0b187970ac2 0x1e6c0b185f30f5d 0x13e448d41638e4e 0x17641e885be82cb) (w 0xd41a342b38ba2 0x1a0628385050952 0x2a408486090bcd 0x58c3e440a9855a))) (q (q (w 0x2ef20b1c7270f36 0x10745be46eb878a 0x1d2e2308bb88e4f 0xc9238cc4670e31) (w 0x152c0b2432588ba 0x1e5e0068b1882cb 0x160a3cdc09d15b9 0x130c1e445838ade)) (q (w 0x92c0e6824c8793 0x106c1ce84188497 0xf261f383c8849b 0x2b3220cc2cf10ad) (w 0x288c58e441b802a 0x1e8e53488128f3f 0x1eae2c582390bb1 0x12e44238ac50ef5)))) (q (q (q (w 0x20fc3d284b1096e 0x1ece0c882728f5f 0x143441d817b0fb2 0x10b41978585164e) (w 0x1b1448a86cd0ca2 0x1ebc40980e3087e 0x1594142846d1072 0xdc44858465106e)) (q (w 0x12843aa46c58bea 0x297c2d281bc8f6f 0x9cc0c884951076 0x141a3ddc4a90bc6) (w 0x1efe2c28a290bb6 0x1a023e2c2d504d2 0x28a42fd85db08ca 0x129c16a88370b0a))) (q (q (w 0x1f361c685ce8f93 0x17ec28286810b5a 0x28a40c085db03be 0x9ac16a85851586) (w 0x10fc36686510f76 0x1f143e487af01c6 0x1f6416a883f0f4a 0x129c14288130522)) (q (w 0x12a452f84a11072 0x271c340c559092a 0x1eee2ac8b051072 0xd3c08088f51675) (w 0x1b2a3e2c0e300be 0x2cdc41c46cb81c6 0x1b2c21f84b10f5e 0x6443e288330d8a))))) (q (q (q (q (w 0x1f6434087550176 0xa1440980e30522 0x11ba365c7bb106a 0x20ec2fd86c51692) (w 0x20d405d843b0d96 0x156434087550f76 0x2e7c0aa88388d8b 0x1a043aa86c5106e)) (q (w 0x38c08046818ab2 0x1b2e2fe85e68d8b 0x131e33c86d1098d 0x2b8233cc34f0881) (w 0x39413946d1819e 0x1eee0f181768f5f 0x1f2625f84b91149 0x1f243c284b70f29))) (q (q (w 0x1f46262843e8f93 0x17a4451485781ce 0x1c940ab874891eb 0x5140a687229237) (w 0x15d44fe414d9236 0xbec505491b8a5a 0x17240f28582934f 0xc2404349af8b8a)) (q (w 0x10c0238456810f 0xcf619e885893b3 0xb5a3e8c0dd0fa1 0x58c31e42d782c6) (w 0x191e0b186468c7b 0x191231fc1630c7d 0x58c33e464582c6 0x19ee0b1867a8cfb)))) (q (q (q (w 0x72a42cc1631251 0x58c00141cb82c6 0x37e0b180de8007 0x2a220b1c16315ed) (w 0x7a42e949298a92 0xfb42e449fd83ea 0x2c008870a9447 0xe6a534c8ab002a)) (q (w 0x24dc28a4a818c8e 0x2a262fb81910dfa 0x1684175868504dd 0x3bc22941938326) (w 0x2eac4f145a1884a 0x51c0a88748958b 0x30405c875c959b 0x26a41b6845695bb))) (q (q (w 0x7e40f7831e95c3 0x6741b4852895ef 0x2c661988a80833b 0x2c762ed85e3055d) (w 0x6b45a4c6710e35 0x166429a81910c42 0x286e0c48a1a96fb 0x2eae2b985790c31)) (q (w 0x14b25dcc5eb118d 0x17a45154bbd8312 0x2f262a285269457 0x14925e6c5e91195) (w 0x15d45e7c52700a6 0xda44994beb8aee 0x2fb62f5888c9267 0x20225f7c5ef1119))))))) (q (q (q (q (q (q (w 0x17cc4464bf18bda 0x9be0c8826e97e7 0x141a4e6c1911399 0x27c40b7887b0abe) (w 0x2fd62bb8573035a 0x1414283828f1695 0x15dc2b981d30ab2 0x2024164861897ef)) (q (w 0x15e42f485ed1196 0x2fdc5fcc8c70ae6 0x2fee060810097ef 0x1cca5fec6610201) (w 0x21625ffcb9b083a 0x12cc1f5857f8afe 0x17242e382e9078e 0x1bec13785190c3e))) (q (q (w 0x19dc47589370e2e 0x6440c98bf50cde 0x15b410c8289104a 0x2fe43f5853510ba) (w 0x64e5fb88c30b32 0x9cc28c8a970c3d 0x19bc47589370e2e 0xa24412819117ea)) (q (w 0xf1e2cc853508c6 0x644139868317e9 0x14d4144882501c6 0x64c45583c7113a) (w 0x230c5fc87eb0432 0x12645f9419397ee 0x232c18e8baa878f 0x18c446741938326)))) (q (q (q (w 0x15d42bc819307d7 0x6440d841938636 0x232c5028baa8adb 0x6fc283485d83b2) (w 0x15dc2b981c7037f 0x179a0c9c193152f 0x93c2bb8579083a 0x2fd6144899297e7)) (q (w 0x2fde0c98547116d 0x2fdc2938beb17e9 0x64c45b85770aea 0x2fd607189728327) (w 0x2fe25fbc033068d 0x2d2c28241938326 0x15cc0e98c018a0e 0xd243454c038aee))) (q (q (w 0x301e072843e980b 0x173a604c04f0349 0x9142b985750826 0x64c0ec81d30486) (w 0x30360a7878c9817 0x2d1625b8b450885 0x64c607c15d107d 0x1514605cc0b1156)) (q (w 0x64c0ec81d3048a 0x15dc2b9893a9823 0x152c60885ed1012 0x11b41b5493b9822) (w 0x6e42934c1388c6 0x15d449d88c70aaa 0x24a0dccc110aee 0x23c4461493b80f2))))) (q (q (q (q (w 0x6e445b873f047e 0x15e44244c118e2e 0x15cc0df48498aea 0x57445541bf8aee) (w 0x6fe0df8c0a982b 0x1c24328819112a9 0x20fc1838c0c92ab 0x15cc2834c0b8326)) (q (w 0x261c4124c0d8aee 0x30360b78c0c930f 0x6a41228559037d 0x305e0ec819303a6) (w 0x302c4128191130d 0x1c2432881b9116e 0x15e431849878bee 0x231c4c38c0b8aea))) (q (q (w 0x261e0df852f182e 0x1faa60bc55b10f5 0x30660df89870ac6 0x2eac2e5860d1195) (w 0x1cfc11f88c307da 0xb7c18c82b102be 0x1c1434c86f51816 0x306443d85f70e12)) (q (w 0x14bc0c9883f0432 0x57e0df89870fd6 0x1fac0af8561118d 0x10f20afc1bf130e) (w 0x15e431784b1143e 0x212444e834f0aea 0x156c43d81b9116e 0x7640e98a97048a)))) (q (q (q (w 0x22ac0df852f0326 0x1564122415f82be 0x57c4638561087b 0x6fc0c981d903a6) (w 0x7640e9843c82bf 0x6fc2b081bf0326 0x9b40e38298887b 0x18360c9843d037e)) (q (w 0x223239fc05f0365 0x17b42f5880917e6 0x10f4463860d104a 0x35433c8c168c1b) (w 0xc641588a2a930f 0x8644c3827f05be 0x71c12281b9116e 0x1c2434c81d903a6))) (q (q (w 0x22742fb86fd11ca 0x231c0df852f0c1a 0x18360c9883f087a 0x9142fb8c110df9) (w 0x74c0ec8249011a 0x231c0c981bf0a5e 0xb8c0af88cf087a 0x57c467860d104a)) (q (w 0x6fa046c193107e 0x17da046c08d0aba 0x209404687eb12aa 0x22dc0df852f0c1a) (w 0x20fc21e88c70372 0x2360af88cf0326 0x2554412824f17e1 0x6fc29787eb0bee)))))) (q (q (q (q (q (w 0x10f446381b9116e 0x57c4678193107e 0x2360df81c7011a 0x57e02281bb034d) (w 0x19dc54b89ef0fd5 0x21ec29b85f70e12 0x6240dc88b70432 0xcec1c841bb811a)) (q (w 0x914121841102be 0x6ec0d3805303a6 0x6e40c9808d03b2 0x2342338c14811b) (w 0x2a5c0dd8193107e 0x10f4463408d97da 0xa2c601408d811a 0x2fac0d2415f850a))) (q (q (w 0xa4c60141938a4e 0x1d9a0ddc85d0373 0x6fe0a988ab0942 0x6ec0e3c83f02ba) (w 0x15d40c941bb9196 0x6e20c9c57703b2 0xb8c1f541b9851e 0x74e2ba857905be)) (q (w 0xa440ecc5f11011 0x136431741bb8376 0x2df2121c5750af2 0x1e3412188cf181a) (w 0x22dc0ae88ab0292 0x6ec3f581930442 0x230c0dc883f03a6 0x15cc2ba808d0ba2)))) (q (q (q (w 0x1892046c15f104a 0x12dc07182e30eb2 0x2d14288896682bf 0x38c171815f096e) (w 0x64e2a3808c82bf 0x6e60c880e31225 0x2f4c38d86c711b9 0x156446141bb896e)) (q (w 0x158404641d3811a 0xfae25b84f08493 0x257c4fb443d87da 0x52c4554573869e) (w 0x233c31882fb0f1a 0x21ea306c5750af2 0x151c2af88b711d2 0x36c3068849113a))) (q (q (w 0xbec3f588250f1a 0x2b5c25882930512 0x15e404688cf0c62 0x183660785758aea) (w 0x22ac12181490f19 0x15d441f88cf0c1a 0xb3c0aa87668487 0x2f1c13745759756)) (q (w 0x96c05287968c1b 0x179c20e8bee8c4b 0x232c0dd889d0c4a 0x15dc0ee85790aea) (w 0x157c43d828f0bf2 0x22dc12181d30b32 0x6ee144808d0a8e 0x77614783c71011))))) (q (q (q (q (w 0xd3c1398acf0a31 0x2ffc5f743c781c6 0x1e341e3889d09a6 0x774465860d05da) (w 0x16640c881bb1156 0x151c2af88b710f6 0xa4c14487eb104a 0x2342fc852f074e)) (q (w 0x71c0ddc1d30486 0x23c45a489f0838f 0x77611082e30322 0x774412828503b1) (w 0x22dc046855f10f6 0x232c12487eb0326 0x20fc12181d3038e 0x1341b6408d8376))) (q (q (w 0x95c07589808327 0x2345dc41bb8842 0x231c0df8bcc838f 0x2345fc41bf811a) (w 0x76602f838283a7 0x6fe0df81d3107d 0x22340aa84a70ecd 0x17a446581bf038e)) (q (w 0x191a046c08d118e 0x19ea06cc0d901c2 0x29b437e40e18b3e 0x17240f285c4837f) (w 0x74e38b89f6838f 0x18fa0dfc1bf0bed 0x24d418c41e586a2 0x92602681368487)))) (q (q (q (w 0x69a1d3c4d914e5 0xc1c09e804b041a 0x128445e43c790aa 0x1d222bac8a70ec6) (w 0x15de3a9876f10aa 0x2b21e3c4d9078d 0x1ec1b74579818a 0x167e1c9809907b2)) (q (w 0x297a306c2c916ad 0x6ba312c48f093e 0x1714460403f807e 0x1e3611081b08ecf) (w 0x1e5e0d787bb0361 0x106431a8b1b063d 0xbec163875716ee 0xb2c52847bb811a))) (q (q (w 0x10341c742cb9552 0x161452147eb8a9e 0x2096110885a9013 0x14a241fc2811055) (w 0x6c00e48498346 0x760b881748037 0x29320b8c5910a15 0xbfa0bac5450b46)) (q (w 0x216e04682f50f4a 0x19ee10e821b0cf5 0x1d6a42dc85b04fd 0x143242ec8750942) (w 0x20e243dc5850ab6 0xb3c18f47b78f6e 0x1e4c2508748911b 0x22ae140882c913b)))))))) (q (q (q (q (q (q (q (w 0x1fdc3d28a831089 0x12c0d348b7811a 0x22a42508764834f 0x259414f892a9187) (w 0x21ec0b381f114a2 0x231e04685fd1452 0x6ba01dc03b007d 0xec220803d0072)) (q (w 0xb601688508073 0x1dea01dc2f5102d 0x2f2201fc81314e6 0x1462428c4f90b46) (w 0xa0440148cb8322 0x237640f88cf9072 0x259234fc69f0cd5 0x151428249138b62))) (q (q (w 0x39607282709257 0x172a49ac591030d 0x13e449549558442 0xbe604682f89257) (w 0x241a0efc08d03bd 0x2341614907811a 0x257e04689b28587 0xae24b3c08d12d5)) (q (w 0x23450442b9811a 0xbfe04682fe92d7 0x25b24c0c08d1341 0x23452a496d811a) (w 0x2e046800a930f 0x20c220cc08d0831 0x2340084831811a 0x5604680148023)))) (q (q (q (w 0x2aca4d0c08d1509 0x23456449b3811a 0x287e0468ad49413 0x2a9a4f5c08d13d5) (w 0x2345c24a2b811a 0xe5e04683969487 0x2dba436c08d10d9 0x23420d4a51811a)) (q (w 0x2360468ac48837 0x1f4c3e388510f79 0x2c3864a5582d2 0x216417384c694db) (w 0x5436e42e782c6 0x169c50944c78016 0x29ce00a86b890b3 0x10041fa8a510016))) (q (q (w 0x5400886ec94a3 0x445364a838016 0x16242864a6d802a 0x1aba542c55d02f2) (w 0x2d4254bc00b002a 0xc240ef4aa78612 0x2ace2c8891e9553 0x29ca562c54b1781)) (q (w 0x200a539c00b0022 0xd442204ac98182 0x2b561848b52959f 0x2b12567c0e9159d) (w 0x1fc0484ac582f6 0x8a411981de95af 0x2d1608381de9637 0xbf618182fd03bd))))) (q (q (q (q (w 0xdba5a4c83f101d 0x125452f46e18dc2 0x137c2738a5e96a3 0x54008801696a7) (w 0xedc1c94b578016 0x2a5e0088a9696df 0x1722263c011098d 0xa0440f459b8b36)) (q (w 0x2e1616f813c96fb 0x26ba5d5c2af03bd 0xccc58c437386e6 0x3ac078870a8667) (w 0x2d405f8646935f 0xbf44d681de8c8f 0x2ee650f831e9633 0x2f0607880eb10cd))) (q (q (w 0x149a558cab10a51 0x2ec3b54bc78c72 0x2f3605d876e9793 0x10fa5f5c0bb0ec1) (w 0x1d225f6c97f01fa 0x2d344024bef8176 0x20325f8c9f70c3e 0x2fce2f5828b0506)) (q (w 0x1ca25fcc5a70a4d 0x10243944c03891e 0x26544294c0b87fa 0x193459d485383be) (w 0x303626b87288c9b 0x1ca2607c5ad0ba9 0xd2c1c04c1189be 0x157428343818792)))) (q (q (q (w 0x54c3b543c98b0a 0x141a60bc843182b 0x149a60cc50917ce 0x8242954c1b8b2e) (w 0x2ff65fe86cc983b 0x1424283803317cd 0x307e2f7882a97cf 0x2622610c5ef1101)) (q (w 0x2cea4c4c355032a 0x15f42bf4c238692 0x30962f788b08aff 0x52613c5ef1089) (w 0x1492614c48f093e 0x1dda615c1990b7a 0x17bc407490f921e 0x25fc38f8bf0985b))) (q (q (w 0x1d4416787f6985f 0x92602882489863 0x2f22619c2d104d5 0xdd459d4c358942) (w 0x128460a43758202 0x17ac45788d7186f 0x30ee2da86369873 0x210c2f7815d1871)) (q (w 0x30e62f5828d0522 0x283e5678351141d 0x191c1cd834b11cd 0xd1c4b34a0f941e) (w 0x30fe4c887fc987b 0x203c620c4a112b5 0x27ec3d44c438bde 0x9d459d81890692)))))) (q (q (q (q (q (w 0x1b0435e865111ca 0x25fc1ba46bd81c6 0x10b413886890cbe 0x20341b886bd1886) (w 0x2fcc3fa85eb01c6 0x1d421bacc391006 0xdd461f46bd82a6 0x30e440685611006)) (q (w 0x17f461643758bd6 0xb8440887771416 0x200c1ba82df05c6 0xa4c3fb8bf30fea) (w 0xdd661c85eb101a 0xdd2360cad1130d 0x203414987f702ba 0x25921bac5eb1872))) (q (q (w 0x127c60147a98b5e 0x161c19c850c9417 0xf2627c83c895a3 0x30425f9c96d1451) (w 0x11ec2554c0389ce 0x12c425c890e9823 0x30b627c8bc2921f 0x30e6246849d14d9)) (q (w 0xe541cc83cd06dd 0xdd62f98374987f 0x9ca621c42906f5 0x8642e44c458312) (w 0x2ca42e24c4787c6 0x15ce25b85729653 0x1e52624cabd1661 0xc044d64c4b8296)))) (q (q (q (w 0x3136181827e935b 0x1762627c8fb0f21 0x11b459b4c518806 0x1541a48392966f) (w 0x123424e872898a7 0x16c418489e298ab 0x316631c8b3098af 0x2d422cfc06b0b3d)) (q (w 0x5cc00e4b518952 0x5ce2378b8e803b 0x16cc1ed83df12f1 0x85424289fa98b7) (w 0x12162de820f0426 0x18cc62ecb7705f1 0x18c41ed881698bf 0x120c3194c618bfa))) (q (q (w 0x297c0ef847b08fa 0x1e9448f8af30b22 0x316c24244838bfa 0x29de53b8ae8890b) (w 0xe345a582370bb1 0x161427c85050a0e 0x26ee4dd83750aa6 0x2d2e0718c2f087d)) (q (w 0x12dc4dd85f30fea 0x154c14782890bf6 0x13bc21d842b02e6 0x30be418831e9377) (w 0x318e071819117b1 0x12dc14788050fea 0x319e14787d498cb 0x26ec2f9828918ca))))) (q (q (q (q (w 0x2ff421f49bb86ea 0xd240c489fa98cb 0x26462a9899098d3 0x19e2635c46d168d) (w 0x123454b467997fa 0x276e4ed810097fb 0x131606e84c518c9 0x200a191c3230665)) (q (w 0x17cc6358333851e 0x31061478c4098db 0x13c0258b8504e9 0xd244fd8ae90312) (w 0x196447588e50882 0x319408087770962 0x17c2a384f9098a 0xa3c3fa87fd01c6))) (q (q (w 0x1f143fe404b9882 0x310414788050fea 0x17cc63683330096 0x26ec14485f318ce) (w 0x2c5461c404b86ea 0xa3c408433388da 0x318423d8a6c898b 0x2bcc5bb82f9102e)) (q (w 0x1f1614788110f3a 0x1f1416782c91339 0x1fd23e2c5f30096 0x5043a849bb8512) (w 0x200c4d384a10eee 0x12c262828f0bfa 0x26ea025c5f30f8a 0x27dc41d44c5851e)))) (q (q (q (w 0x26ee2ac85ba8f8b 0x1c7c3e284b71891 0x1a0442084b717da 0x1f1602585f30fee) (w 0x1f1402580bb0f6d 0x187c5a6883a8f8b 0x10fc4bf871f13ee 0x31144fd471f896e)) (q (w 0x110414283491026 0x196441d88eb11ca 0x20cc02f81010cf2 0x1f1438f883918d6) (w 0x1a0442083750fb2 0x1c7e02585f30fee 0x1f1607182851025 0x12c2f987f70e3e))) (q (q (w 0x16bc4b684828e3f 0x13e45988c570907 0x139c5a84b158f4a 0x1dec63189c7007e) (w 0x2acc4c3403f8296 0x2ace40b830912da 0x20ec55984b1007d 0x1f640a5877b162a)) (q (w 0x17cc3fb87a506ea 0xfe025871f108e 0x13e44b289130905 0x19e4632883b0962) (w 0x2ec635883300be 0xfc41c84a10eaa 0x1fdc3d283750fb2 0x12c38f88470be6))))))) (q (q (q (q (q (q (w 0x12c2f987f70f8a 0x12e2d2852a807f 0x77a241c9ed13c1 0x11b440c471f9442) (w 0x1a043fb47c5903e 0x21604281de8d03 0x247c1e0847b0e51 0x278c63085b11302)) (q (w 0x1f2c5bb82f9102e 0x187426183729227 0xcc4138843f0882 0x130e2f9880c86e7) (w 0x14aa58ac68304e1 0x24d42844b4d840a 0x244c46c49358a0a 0xcfc0c2850896ef))) (q (q (w 0x2fb60278528867f 0x1414620c1851679 0x13e42c28507188b 0xdc4297854111a2) (w 0x319e14687ee9893 0xce420d83f70bb1 0x141c28285ff143e 0x31be5618a1e98db)) (q (w 0x14bc0b3816d1741 0x2b0c2ed8c6c98e3 0x2352636c5851452 0x278a639c7f30a7e) (w 0x31d662e89810b62 0x22e21e4c17b0791 0x231263bc7e70a7e 0x1c844fb4c798bd6)))) (q (q (q (w 0x14d463688d098f7 0x130a63ec52f0f96 0xb242614c7f807e 0x41c30089dc9903) (w 0x2f1e5e3852893bb 0x1d0a641c4b711f1 0x23ec3c8815b0832 0x2f2414088290f96)) (q (w 0x321e25088ae990b 0x321a642cbc9190a 0x2f2464282df1906 0xa044148c8581c6) (w 0x1d0c20c876a9913 0x52c0ad879102aa 0x2040494c8b8f96 0x123424e872900f2))) (q (q (w 0x54402a8743081e 0x32363b580e318ca 0x21aa4d5c9ab1839 0x4f409d80930146) (w 0xfd44d582470102 0x1274394807906b2 0x3234258831f091a 0x12843b581410f22)) (q (w 0x20a40d48c8b115e 0x272c3e58c6d0502 0x152427c833f1912 0x91c4838c4e848f) (w 0x1f2c2a484f91396 0xfc140882910fe 0xfc2f9880d1176 0x319c01f88bb16ee))))) (q (q (q (q (w 0x320401f85f3101a 0x67c38f4247807e 0x38c641471f84fe 0x1fbc14684c290d7) (w 0x30762ad8c6c96ef 0x1664548ca9104e5 0x38c0c88c1d11a2 0x313e01f8c7d0f96)) (q (w 0x313c636c2811051 0x20a2627cc7f007e 0x1e42641c28118c6 0x30d445784b90f76) (w 0x1eee25887cb1792 0xbec31a85971521 0x12c407184b90f22 0x322e0a087909913))) (q (q (w 0x2a442cb863505f6 0x322445784a10ed6 0x38c63e8c830962 0x236414088290322) (w 0x2ddc01f8c7f189e 0xfc43f8247007e 0x20262068808848f 0x91e01f8c81048d)) (q (w 0x2dde29f8c710f8d 0x5400580110d61 0x31c660e8882989f 0x2daa123c5eb048d) (w 0x17ac63f4b6b89ae 0x17c6428c6498fb 0xdcc4684c7f81c6 0x239437a83fb085a)))) (q (q (q (w 0x1974394891511d6 0x404246865b0cb2 0x22bc61a849d09ee 0x31fc25884b70982) (w 0x10ac1b884710c16 0xfc4328c7d0876 0xdce071824700be 0x196e29d8c491175)) (q (w 0x10ac32d837318d9 0x319c01f8c7d048e 0xdce2f5803f18fa 0x22ec33c87bb11d1) (w 0x17c0d480e31226 0xa044148c670986 0x91c01f88d90986 0x297a123c5eb06e6))) (q (q (w 0x28a42e885ff0b4a 0x14140f881e90776 0x161427c85071802 0x14fc29c88411076) (w 0x12a0f8c52f0352 0xce44ba404b86b2 0x169c1fb85ce86e7 0x2b0c2ff81df14be)) (q (w 0x196e2c287a51452 0x173c2e883851699 0xce432d896d0b4e 0x20ec27c89cb0a0a) (w 0x1e942a185391066 0x210a1c2c5850a5e 0xfc123865b8bd6 0x91e17e871e807f)))))) (q (q (q (q (q (w 0x2d6a38fc22f13e9 0x16b42e747bb8b4a 0xe340f485d890cb 0x13e45938c010a0e) (w 0x2c9c2fd8b410ab2 0x1d821c6c55909f2 0x140c3491382a6 0x25d60ae8802922b)) (q (w 0xfc2f987fd18d6 0x30040f4850693eb 0x2d3623785fa9683 0x2d0a554c3011551) (w 0x15642c28a290bb6 0x2d6e17e813c9687 0x278a591c5451645 0x81c1224c358b76))) (q (q (w 0x2ba2103c09b0126 0x57401f4c498692 0x31b60028a7698cf 0x30d263ec49514d1) (w 0xa7c16c4c3598c2 0x31360cf8c4c85b3 0x1463fc3471269 0x320e19789349903)) (q (w 0x200c01f84a10d79 0x2842642c5f318ce 0x121c2144c898b62 0x25ec15780ab8156) (w 0x156c568448784aa 0x12e2a7804a95a3 0x2092043c4e7010d 0x153c3dd48258a7e)))) (q (q (q (w 0x323629c856c8f77 0x214a5ffc45f17fd 0x16bc62d485392be 0x15fe2b7857e98b7) (w 0xb2a4c4c0e91311 0xf9c1c042cb85f6 0x7c61c281f08703 0x22ca1c2c2851909)) (q (w 0x220c4c88c8f82ba 0x2bec56f4c91807e 0x25b40ef8af304a2 0x2f0c2fe850f14aa) (w 0xeac1948ae894ab 0x12a400880150016 0x131a649c4f9092a 0x77c579825115f6))) (q (q (w 0x2bee2fe87a112da 0xdec0b582a503bd 0x12ac23d847d102e 0x2c2c2d885fd15e6) (w 0x25b264ac54709f2 0x10ac64a8c670f72 0x13e458585b11396 0x12346274c958a8e)) (q (w 0x26443d6896d15e6 0x16bc2d88c93192a 0x151c27c8c911616 0x324e16f82709923) (w 0x12c432c881711d6 0x325e0ae87e4992b 0x27c264cc05f0d89 0x29d45a188d50442))))) (q (q (q (q (w 0xd244fd85250312 0x197447286731676 0x151c1b88c990cb2 0xfc215882d09f2) (w 0x31a44f84c9b9922 0x197447286731676 0x2bec1108c990cb2 0x2c2c2d785b114aa)) (q (w 0x326c2a384f91396 0x2ff252acc91007e 0x16c4237896d15e6 0x13e45c78b0b0b5e) (w 0x29543f987990a8e 0x10ac1c28c9106e2 0x1dba52acc850876 0x323c2508afb82a6))) (q (q (w 0x31ac40f4bfd807e 0x229a647c81918ce 0x326e01f8c9182ba 0x2a44258859712c9) (w 0x32760c880e318c6 0x259445685ab17e5 0x318c64e84b10a6a 0x2fce63387b90bfa)) (q (w 0x326a185cab30615 0x54c3ad4bf397e6 0x2fcc2508c6b18c7 0x1f925f9cc8f007e) (w 0x2fcc3ef8c6718d6 0x321452a838517fa 0x326e26c8ab297e7 0x3743bc8c67103e)))) (q (q (q (w 0x20843d0805f0cf2 0x326464a8c6481bb 0x2ff406e805f01c6 0x54c250874e81bb) (w 0x319c5fec7e50cf3 0xe145f980dd007e 0x207a06ecc8514aa 0x2ec45144a5582ba)) (q (w 0xce420d4bb18b0a 0x1eec5938b230bfe 0x13e42a985851762 0x2ba402784849763) (w 0x154c1ac895d13f6 0x26442548c7d09f2 0x1cf42588913009f 0x1e1c5d8815911f2))) (q (q (w 0x186c189843b1322 0x38c5ee814905c6 0x77a242c03f191e 0x25762ec85cf0412) (w 0x10443d582d51586 0x22b439e87610b0a 0x1c84478815902a6 0x1ee40c882750ca2)) (q (w 0x38c5ee82e3114e 0x1214635855f007e 0x2f7442e4485991e 0x12140a9803f01c6) (w 0x2572242c03f191e 0x1eae2ed83f71396 0x1212313c5990c4d 0xe1664280dd070a)))))))))) (q (q (q (q (w 0x2ff2242c1530e9d 0xa143eb80e317ba 0x3746428385007e 0x12840a98752870b) (w 0x29524aec28510bb 0x149252ac03f050a 0x257452a4bb1879a 0x23b464c495d807e)) (q (w 0xfc4ae82e301c6 0x39401c832292bb 0x1bbc328867711ca 0x2b3c19140398df6) (w 0x19bc47588e501ca 0xe44aa83770366 0x1414284857b02de 0xe61108541065e))) (q (q (w 0x3962a0853b1171 0x19e401f895d192d 0x3741c2895d007e 0xe4a06ec375190a) (w 0x1334606437586b6 0xe160ae88ae86ef 0xfa33cc03f01ba 0x37433c8955986e)) (q (w 0xbf451f8b1881bb 0x166429a8a908cf3 0x3114591495d8322 0x28fe2c2854509f2) (w 0x4e252ac1490f21 0xa144fa41098212 0x2f7c2634acf86e2 0x2f7c3b74b1994c6)))) (q (q (q (w 0x1eaa5f9c0bb0ea6 0x1eae51485851586 0xb5425484951632 0x2c662b2803f17e6) (w 0x12a424a87ab14d1 0x159458c8beb05aa 0x1f4c5ef87a08f57 0x1eae01f87ab0f72)) (q (w 0xc4c02781590e79 0xc640f381769633 0x19ac3398693035a 0x9d4322868711d6) (w 0x229c0c885351312 0x97421d8b190cd7 0x22b43f2822100b6 0x23e425888fb0f0e))) (w 0xdc43e280e305c6 0x2fc05a88b3007e 0x2b3c3d58c6717d6 0x1a4e1b880dd13ea))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,207993875794555023565875363844),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,10920940888539839766533),(14,421971238626495623837783361260723659489286),(17,62871669684270893469147278),(22,98967322140813),(28,173623655459477669635760544312114323969910140987433001),(29,1148557008100139191),(31,139094060081216),(37,1085494517682479270),(39,1557204809343132010776290804188571130369869941080197308512),(45,1491011),(56,7674750854955835465861),(66,6862963503626974257287),(67,1148531716178305178),(70,77078356138407532741238946),(84,5152356029419381379832756267360411),(85,117661972979867),(97,8228216236355917185054),(108,1842020080779714564),(110,1139476682261569556),(111,1787965339640979460),(112,119688342123810798424244268),(114,1080990361453142057),(132,8191340761509711290518),(144,936830645841281160),(166,86871888756833),(175,4685936918815998222391),(177,2576128490155799620174094440783916),(178,1040449724912951465),(184,1139534963693428900),(185,9187519003380944634056),(186,140203907670214),(187,1315079681447600132),(195,810742502202318980),(201,1035941177416278159),(203,10847144912193109417990),(205,1148550411634270377),(206,8560329705974398263431),(210,819750800968704134),(211,1035923583082487951),(220,38387564200843729929953321),(221,959367336615452819),(222,9187550532977523703905),(223,572023680109625406),(227,13577312605488242360365),(229,277330607695589446404865884176),(233,1860056472676524126),(236,12101532530700077006889),(238,38387564200836032811687977),(239,102266259734690),(242,119989097659022580941733892),(248,76473450286026479259615273),(255,210015244132399),(256,74960485212607560323203220),(259,594274090083926928477748560008),(271,1080943079768596521),(274,1396185707433091110),(289,4464580475937247166512),(291,41543060570417834259477853543242899606),(292,999908529354784903),(293,1080969475564830864),(294,1080987069898621072),(301,837769598330101906),(303,16711852233),(304,188029844250711),(311,1396172513494884393),(315,138552692867125),(334,1878035133500973082),(336,8043649714781443809426),(341,1130533811484336284),(342,124258908332187),(345,76775681939149551442460846),(346,9298059818841827450941),(348,869298644079460514),(353,1139514621251829917),(357,77077913330981368912666781),(363,1751936540138848260),(364,7084410015749225414812),(371,144295676237479092629783422816950273032236),(380,1148524020670759074),(382,860288145685758111),(383,1148522920622260386),(389,631425892784853727616146251938),(391,1144019871287656606),(392,1035950524204638342),(400,80273342496835),(401,262470492295739760873408970758),(402,1085485721992159433),(403,887298196832829572),(404,896305396087570564),(405,950348591616016516),(406,124804368744580),(409,76473745582594431814721588),(410,1459212463857246212),(414,65289853509024612403519621),(415,1044959371854258309),(419,954875284611965060),(434,8191322758109539254407),(437,963883583378350214),(438,1035941177416278150),(439,1035945575865442438),(441,1139538264241840329),(442,70125372315538792245166215),(443,9150598493085333971064),(445,137454457340082),(446,9408924972659309617328),(448,38387564205347329960124424),(450,136354475212865),(451,9187550532977523703934),(452,208923115102268),(454,75264524664630714010337448),(459,9187518998432269648040),(461,15053020595190753755202),(463,923326993851793540),(465,932334193106534532),(467,1148557008301383839),(468,986377388634980484),(469,119860593524899),(472,15827792847988184350732),(473,1720444884026400823),(483,631418941572030871145016451222),(484,1139543212379513001),(485,1008926177527193756),(501,1585336894333050960),(503,12101532540045925842961),(505,34156139369260885760835601),(517,8892253978219175354504),(524,626455997559776813569933549713),(525,981897982156251301),(532,981902380739747986),(539,7859200287893102149796),(542,12987079847173117632585),(551,122608969900183),(572,230903750811674),(577,5152326322788222396876328179130545),(578,92369446248488),(579,619038331847659695132846284983),(609,136351522422869),(610,136902150111284),(611,981897982156128310),(628,1044959372659728548),(633,9408965508355698925777),(656,139654889193525),(694,89464348038150891925479432),(697,4685981958111478079561),(698,1035896090862026780),(699,440756830163169145189180882972),(700,63475284052849770200481939),(703,309519165997544756919495245870),(705,37480722203628425615786028),(714,1135039063399170220),(717,111225344837137533896097839),(718,12101573076290862874641),(719,38552277361872608571644550916405977233),(720,999917878961954963),(731,1144046262788341966),(732,1144046262788341934),(733,1080995317645164718),(734,1144046262788145326),(735,1144045712428351662),(742,8892407134144026886332),(772,1144052860663316666),(774,1139514621720789020),(786,1013423178742210624),(787,38387564205356127059689510),(796,1144046262788087982),(797,1135044007576961088),(798,1769950938648330244),(799,1787965337157812228),(800,8892393620597305114799),(801,14352044320389790793794),(802,1823994134176776196),(803,1842018981268070406),(804,7748447747163028619411),(805,188574767759422),(806,3837386685926659776550),(807,1013431976379195542),(808,3547447),(809,1044959372122824868),(810,111225344864159681416273961),(811,3350805),(813,136352327442496),(815,3514649),(816,3547417),(819,1071984270166614182),(820,3219749),(821,1410063524619325824131824676870653127616516024974713176068),(822,3186983),(824,3449129),(825,3481897),(826,138550679355445),(827,3547433),(828,549700692145365843257385468049),(829,14610330271413866733609),(830,1819512527466643500),(831,1040453574143418569),(832,9335174030108284944436),(833,2548009),(834,170982581846078),(837,99136086609449551411879944),(838,13909313428480787251208),(840,80273342496875),(841,42208120932362650254123172834101092437),(842,2695489),(844,3547457),(845,69824827367455),(847,2662693),(851,4169450589554852831249),(852,3481929),(853,2941257),(855,756685010740740136),(856,900800198816596040),(857,14610298737421724516418),(858,954843394345042004),(859,864771401797632064),(860,1134987379439861884),(861,1143994578694602878),(862,98966516015156),(863,12581147876616525348872),(864,9408924967159402348703),(865,7674638263315883761806),(866,1261055728110698504),(867,3449175),(868,1148555358832812231),(869,1148557008368713906),(871,1080944183911415920),(872,7859209291242790887558),(873,963850593599782998),(877,3514721),(878,819735405523927094),(880,9408965503956914069638),(881,3449191),(882,3481959),(883,170434436251703),(885,138554573168781),(886,1035908187637710950),(890,3481969),(891,1013428677844271263),(896,3449209),(897,1085495068713394377),(901,1008886589873487968),(902,810728206269186100),(904,3416445),(905,657604719426961424),(907,3383679),(908,1085491219550249096),(911,8892267488468435869832),(915,1121518367436087446),(916,1117012568181407864),(921,569519521424225367597751271558),(922,238048428613654),(923,109960826789897),(927,10920940906132697063460),(928,1017928977191755954),(933,1013428127148531847),(939,1148557009375109277),(940,210560637919254),(947,111230030337156604477898832),(952,972894630990749843),(958,1135039063399170237),(959,711649014467035166),(966,89464680084053315413131272),(971,732948758678933967724783665156),(973,64987621932496274090868764),(975,1035937876733272169),(977,7932964725840985636894),(980,1148557008704356559),(983,1396163716931960851),(985,1396172513025007638),(987,1139516265283977244),(989,1085494518957596873),(991,1139543212446679204),(993,8855473082259450224692),(996,1144031963700273247),(998,72846562344937563495145669),(1000,188025011888159),(1005,77077913403062605470744752),(1006,118211795820692),(1013,72846304040972138493558980),(1020,999919528296767638),(1021,99136086640987943144554504),(1028,1139543211977023664),(1034,129757943062724),(1035,140204712902846),(1042,13577348635934729969705),(1047,8560239617486827618436),(1048,869296994543485073),(1055,1135013221117165622),(1060,8560329705973257527431),(1061,5679758057313514048020738541158404),(1063,64079746868077093224218708),(1064,140203907670182),(1065,77075699505508196780597405),(1066,9408663734191356371094),(1067,1540300897387995167),(1068,596756921153937098066739060881),(1069,77075773310498890396647488),(1070,1139534412997206070),(1071,210560168017942),(1072,981901280825409620),(1073,968373436358566035),(1074,8892393620597372477615),(1075,1116972980930379896),(1077,572010484828979255),(1078,631422264494694302494345109649),(1079,9150454357554480742416),(1085,1139543210366369956),(1094,1139516821348941981),(1102,1013396785898700828),(1109,1144020420371922998),(1115,475422778704764485921533329460),(1121,139095402348572),(1123,9408979020803647021252),(1125,108202919607636518030991401),(1127,1008906928287907892),(1134,1008859097384534068),(1135,1720444882952577055),(1136,127558517104804),(1137,9408812373322977894598),(1138,3383639),(1139,31435281372250444273213448),(1140,31133308234815862091358230),(1141,3383607),(1142,154485544902678),(1143,1400689309610598431),(1144,1720444884228038718),(1145,140203706269907),(1146,138552827387990),(1147,6936791010669057171596),(1148,572008835561537558),(1149,69824827285535),(1150,1013428127551529110),(1151,7969952822025367494789),(1152,3121521),(1153,1067452076055724084),(1154,1067469668241768532),(1155,869299742987010207),(1156,8006697641899207491636),(1157,8006751685094735937600),(1158,111225640025578959729721392),(1159,631424985020523768239476105268),(1160,1148555358362935455),(1161,123155772080193),(1162,810742502202318983),(1163,8560262144832222838920),(1164,1148557008301646014),(1165,631419243840446821342454792354),(1166,1040449725718405270),(1167,140204713017532),(1168,8191327264457543114887),(1169,9334908288592877338778),(1170,7822288786995836600404),(1171,139104060145843),(1172,130857387614409),(1173,132506990731460),(1174,123158188507232),(1175,7933005284632488460420),(1176,138551350526005),(1177,8523395679382683246727),(1178,76473118397796776538341508),(1179,3383655),(1180,9187523500932721074310),(1181,515044717905901143068024832132),(1182,138551350796341),(1183,227055460081686),(1184,8892267487367984693388),(1185,138549069316193),(1186,846776247694557221),(1187,124259512500402),(1188,972894631594893460),(1189,972894631594459269),(1190,1126024165952250003),(1191,1044959372391325892),(1192,127558517137613),(1193,72544109484064626829803720),(1194,9335169517707732901973),(1195,1017933926738911410),(1196,105564391350312),(1197,98966516178965),(1198,4685981958108659130390),(1199,851279847053607069),(1200,3449161),(1201,2892105),(1202,140204713033950),(1203,9298240004618700030148),(1204,262470492258846274375257702404),(1205,869298643609600157),(1206,1139514621721690274),(1207,1148557007630377119),(1208,1148548761762906291),(1209,227052842434582),(1210,123157382438964),(1211,8191210140077953040531),(1212,628940642424331266672783704206),(1213,1126024165750956215),(1214,210562987049040),(1215,3514711),(1216,1139516821281816738),(1217,1139534965237235890),(1218,572010482681298975),(1219,9408839372378203242655),(1221,1085498367650955437),(1222,139654889193557),(1223,136904768676053),(1224,136904701649097),(1225,100067437764742),(1226,1148555905367113890),(1227,105565196656692),(1228,117660629868630),(1229,1044959372659425413),(1230,98966516277300),(1231,116561118240852),(1232,5132046386947922168615372374401169),(1233,138552693194805),(1234,3514697),(1235,1148555359034024095),(1236,69823657410009289765077124),(1237,70126220825229387655159983),(1238,9408839379524156366998),(1239,8264965591174996852832),(1240,12101573072442572193833),(1241,77078356138423475190014114),(1242,7084401004151520624668),(1243,13614165527149926465544),(1244,900805693085909013),(1245,9187555037126839615662),(1246,1860056469454905382),(1247,71333560125763489279221905),(1248,116561117970485),(1249,131954281152609),(1250,139652204838965),(1251,12886179937),(1252,116560446799925),(1253,1139538264241643693),(1254,11437445230550092947487),(1255,1396185707164516383),(1256,1135044008248049749),(1257,138551351017569),(1258,117661971955765),(1259,999886538451083406),(1260,999917878961578119),(1261,31433842382078812067364872),(1262,76471568700152851494854813),(1263,116560313163828),(1264,1144046262788145329),(1265,140204713033918),(1266,67708037108554362927185950),(1267,1396220891536605206),(1268,972895731307806868),(1269,9408924972108614082722),(1270,8523404687681584226503),(1271,10920940906132697063462),(1272,10920981438529343397926),(1273,819740899793092629),(1274,9335173996566134038600),(1275,1720444884228038750),(1276,3137895),(1277,136904701427878),(1278,8892402627796626940069),(1279,8302007728900404797638),(1280,1013430327178879174),(1281,972895730301067411),(1282,869298644079460476),(1283,14093884489946423025695),(1284,76473782548131927001776290),(1285,1117016416471720056),(1286,1121524412400402484),(1287,1182081067942341869590794060400008125409828872),(1288,1071984270166646959),(1289,71937838568131166416920721),(1290,139104999669869),(1291,1085491219751690447),(1292,8597155632980245651604),(1293,1071983720074371111),(1294,1044962122310148135),(1295,1085473625552068770),(1296,75564874335441879278280861),(1297,111225344864159682557190192),(1298,138552693194873),(1299,16913170553),(1300,139105000104124),(1301,65894390187793823386845316),(1302,8855473099851636269140),(1303,1044962122310688903),(1304,140203706310846),(1305,227054990180374),(1306,9408852906269715513494),(1307,132506654916774),(1308,1017921279804940452),(1309,99135754491495030840434705),(1310,31133049917342388060471318),(1311,9335137995815051133109),(1312,5030552625516973389041000359534712),(1313,9408979019151762096290),(1314,70126220906302428157116551),(1315,9408852906269715611798),(1316,9298239956233342033961),(1317,8855391997672062066729),(1318,130857454854342),(1319,8855301925678172479529),(1320,9298172442926567202940),(1321,138004548583588),(1322,136350046027841),(1323,1720444882482872351),(1324,65289669037080275546341511),(1325,9408812373322977894601),(1326,9150589481488032718968),(1327,981897982156210240),(1328,1396146123806261255),(1329,1144034165945630846),(1330,13577871053491706593360),(1331,6494033123002691993736),(1332,1008926177124515936),(1333,170432825581599),(1334,981897982156111924),(1335,106115489988671),(1336,9150553421901131186296),(1337,1135026966690889852),(1338,1139542110049312935),(1339,4848070369274782622717381442863238),(1340,869298644079050780),(1341,18858582120),(1342,9298163434072474353694),(1343,9408924972660920287408),(1344,262470492037476332790507159556),(1345,1035947774888738918),(1346,132504305901737),(1347,210015244607582),(1348,4464607518978239553577),(1349,12101532530700077023273),(1350,108312969494662),(1351,76170185763930494244798588),(1352,4058752127205888016406),(1353,66525352976425),(1354,972895727079120967),(1355,981897982156013608),(1356,76171550976138523995766814),(1357,1148557009375518910),(1358,1139497572780720156),(1359,1148557009375166637),(1360,1148557009375109293),(1361,8892262985418564313228),(1362,959345893788844048),(1363,1148550411030225055),(1364,1148522919883980959),(1365,8892375605650314944687),(1366,981902380337037398),(1367,31435650401713008532815880),(1368,70126220951341722898841734),(1369,9408979010355534774431),(1370,999917329072046230),(1371,1148548761762930847),(1372,89464348038150891455676424),(1373,1085473625820594321),(1374,210022760964190),(1375,999917878961037335),(1376,9150670547930928717944),(1377,139104395690171),(1378,127006747828393),(1379,9372080983420290474079),(1380,1008905279020638229),(1381,12101951378659562012680),(1382,10604478481),(1383,9335174008117448597589),(1384,132504910110884),(1385,119688342092277903713206338),(1386,1148539962515513494),(1387,6494042131301458346120),(1388,999917328870326343),(1389,959366236432547868),(1390,116558701961237),(1391,1080983771162443888),(1392,4503229787095005882048728666259588),(1393,968391031363379333),(1394,846779546430898324),(1395,626461136084909589234153734276),(1396,70126220951332925597876358),(1397,8560262142083443769477),(1398,7969952822025031950483),(1399,9408965509455546138830),(1400,9408979020254428250318),(1401,140204712763580),(1402,139654890217658),(1403,130305081458861),(1404,77077544396108144079061134),(1405,139648446742593),(1406,11474343210751126437896),(1407,1144046262788169902),(1408,7859159751647963676829),(1409,170428664832031),(1410,136904768757973),(1411,936845489248256133),(1412,1148538315999994054),(1413,9408961004756541432034),(1414,1076486768202145926),(1415,1076488417469587590),(1416,1585329197751713865),(1417,1013431976446255305),(1418,163281637924886),(1419,569517707998579934010404946054),(1421,1085469776657326242),(1422,1022421581635739802),(1423,7674638263315883761800),(1424,1085495068713197741),(1425,132506990731428),(1426,129757943226564),(1427,136905037242564),(1428,911199133069215622283706105925),(1429,136904701165639),(1430,972895731307823254),(1431,1724939137402593318),(1432,136905171460193),(1433,1148539963522293935),(1434,7969961830873688367239),(1435,1121528813467713737),(1436,1896075923242672166),(1437,188022327394359),(1438,116561655931012),(1439,116561655931045),(1440,8707908162161353302184),(1441,9335174030109628235964),(1442,6420241645857945133211),(1443,16711876809),(1444,1135013217291386932),(1445,5050765688110972846287810650890292),(1446,9187523506980572004552),(1447,71335183664430754255143077),(1448,1139523968308584512),(1449,9408843892471847182400),(1450,544992735355519031),(1451,981897982155915292),(1452,972894631594926228),(1453,67102135271651103913197710),(1454,1148555360108077278),(1455,13909313446075121041416),(1456,1148548761964372158),(1457,1148550411231813822),(1458,206716307120201),(1459,959366236768223379),(1460,981889732597473426),(1461,8302007724501015715990),(1462,140204713058492),(1463,71637415024765417651994760),(1464,1148548761964232863),(1465,1148548760756273311),(1466,1148550410023714975),(1467,1139500324043431977),(1468,1013431976446255249),(1469,972895731106570390),(1470,1008912431550562358),(1471,136905372664009),(1472,1080990362527146057),(1473,136904701575369),(1474,999886538518151231),(1475,170430141284407),(1476,227054990114871),(1477,1139542654636695573),(1478,136905372786904),(1479,16711999704),(1480,14093884491596093202487),(1481,999919528296767623),(1482,1017926228882333860),(1483,999917878962176135),(1484,8191327264457945768071),(1485,1121518367436087431),(1486,136904768676041),(1487,136904768757975),(1488,1139543212446990500),(1489,70126036420845093461983364),(1490,8744680027829260558468),(1491,131957436235919),(1492,1540300898059345942),(1493,619027450555899340452879679642),(1494,170980367065110),(1495,9408970018003512787175),(1496,8781695141208057848015),(1497,16712081624),(1498,27649843304),(1499,1130525566757953671),(1500,8892199942722309013666),(1501,8892393620597372362921),(1502,1071983720075411495),(1503,972894630990479507),(1504,9150409306713055330424),(1505,1148554810352263394),(1506,70126220906302428560302276),(1507,76775645027646455489609894),(1508,1116978477548609557),(1509,136905372655829),(1510,1144000075715485717),(1511,1071984270166999175),(1512,20871848040),(1513,1720444884026662999),(1514,4685981958661636341798),(1515,1121526065091256533),(1516,423386197419933718),(1517,136904768659657),(1518,4685909891719199383574),(1519,572010484829003831),(1520,544992733207773206),(1521,106115624304689),(1522,136904701649111),(1523,8560307180278673342613),(1524,77077802650529023699435670),(1525,1008892084881104917),(1526,8560329705973257265287),(1527,711654508736004117),(1528,945861452287701426506088300596),(1530,227054990057510),(1531,954875284611965077),(1532,8892375605650314879142),(1533,1261054628464869384),(1535,75264118773201901591314632),(1536,8707908162161353261224),(1537,9408956492908697215096),(1538,99139259521501017833545736),(1539,1540282755446136851),(1540,819750800968704151),(1541,9150598490336890331256),(1543,8892393607403165581487),(1544,1008928926306238620),(1545,9187491977934352736390),(1546,136349911810113),(1547,136352328024184),(1548,8560307180278673342596),(1549,1044962122310926447),(1550,9335137979321101549730),(1551,138550679609398),(1552,138551887568968),(1553,188029843726391),(1554,138553498271829),(1555,138551350698048),(1556,123708883837075),(1557,5152326320672602221551878124413095),(1558,140204444623079),(1559,7121298999747663904913),(1560,9334903780586948034588),(1561,6678523090535292575892),(1562,9408979020254427988142),(1563,1139547060267057217),(1564,1139534414608760884),(1565,9408965499558397722799),(1566,623994323909315716578583052420),(1567,574473699433001609407595872390),(1568,954873085387251877),(1569,75566387103578757971460242),(1571,13577744987886713684072),(1572,70126220951324128565051463),(1573,139648580960353),(1574,8523220018653901873302),(1575,981897982156275784),(1576,8892393620597171101872),(1577,8560226109437797523465),(1578,1139547060267761784),(1579,1148557008703971487),(1580,76775977105068577468563553),(1581,72241841050086835198615702),(1582,1148557006153965730),(1583,9408979025751449280674),(1584,140204712779966),(1585,109961632350273),(1587,139094731186261),(1588,136904700387367),(1589,16711950537),(1590,4848070369274782622717381442863237),(1591,9335137974922719404194),(1592,628950013407263746565107335240),(1593,9372026945722454581353),(1594,9408979015304142626978),(1595,8855473075661977755750),(1596,16643874901),(1597,1945624865596563550),(1599,5132024102214232180264296217116804),(1600,5132024102214232180264296217116807),(1601,76473118397787979639717957),(1602,139100301221973),(1603,1139547055703654496),(1604,1148545463831945391),(1605,136350046027805),(1606,89464975227449398050234376),(1608,126458870415425),(1609,170437120548886),(1612,10330568534580795875348),(1613,9408979012004802216095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614025,get4 s2614025 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614025 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56439e804f0cd5 0x23e411087870962 0x38c5bf88ad11f6 0x207c05f80b505c6) (w 0x319c5f587e51166 0x27d4567825d00b6 0x37421d83710d26 0x2d0a027c03f0626)) (q (w 0x1cd4356466b8856 0xe450783e903b2 0x229c2a384f90073 0x15040dc83810982) (w 0x38c33588ad11f2 0x207c02f82d505c6 0x22a45f587e51166 0xa1402d8c6710ea))) (q (q (w 0x37401f804f190a 0x6e663388ae809f 0x2ec3a6404f809e 0x11bc2d587cc8cd7) (w 0x17ec3358a090a1a 0x15643ab82c104ca 0x17f421585851452 0x139c1848c3a8d27)) (q (w 0x151c2d78b0a8e6b 0x9444a2475789f2 0x12c4339830b035a 0x14d413a8bd90d0e) (w 0xb7c3ab88a70322 0x12542548a6918c2 0x2bc5f580e305aa 0x88440f83130f72)))) (q (q (q (w 0xfc21d8693115a 0x1f9406e8c85050a 0x13e0278c67115e 0x27ca349c0bb0e9d) (w 0x19323d5c4a1050a 0x28f23e2c191069e 0x130401c47cd8322 0x1da42a088f90702)) (q (w 0x1d8c51f84f90a8e 0x31ac4dc805f0f9a 0x10ac05d80e30eca 0xfc171826d00b6) (w 0x1eac2508bcd0d26 0xe6642804f01ba 0x12342f380150851 0x25b40ef8af304a2))) (q (q (w 0x1d5c58589cb0b62 0x1eae2fe84f90a8e 0x1f343d580bb0ae9 0x326c5f782e101ce) (w 0x19ac34989f31372 0x13bc215860b0876 0xa1463584a1007e 0x13c06e8c850072)) (q (w 0xe44aa804e8073 0x3746338ac88073 0xa4406e895b0942 0xfe0dc80398072) (w 0x2552027c5b306d5 0x229a01cc03f0072 0x1fb201fc7e50a72 0x22b206ec5310a72))))) (q (q (q (q (w 0x2a6a0dcc7e50a7e 0x1e62170caa105fe 0x14fc460466b96ee 0x17ac01c46938fd2) (w 0x13e45a78b228073 0x1f4c2d185268f57 0xcb23e6c16902da 0x1fb600880150016)) (q (w 0x17b440585311009 0x21f4298887691f3 0x256e582887492ab 0x1d724c4c87f10e2) (w 0x27ce44389b98942 0x12644fac4a70ec1 0x22444c88886941f 0x223c58288ac947b))) (q (q (w 0x2c143f24a9b91a2 0x21c2550c7ef0fc2 0x2f5c2374ac980be 0x28f2567cb8d0b0a) (w 0xe3251ec54717b6 0x151c2c28acf160a 0x2b2e1a48aca871b 0x54c567c9f513e5)) (q (w 0x54c4f98b050072 0xa6c2a3803902ba 0x2c144ba4b0b8626 0x206c14488349633) (w 0x2dde2a98bda969f 0x20e217ac2f518c1 0x2c1440f8bcd8512 0x129c4e34beb969e)))) (q (q (q (w 0x151c5f58b4f17df 0x129c3a94bf38072 0x2fcc144815517fb 0xe42a38b4f17d6) (w 0x9044464b0b9616 0x2fae253876a911b 0xe44488bf382aa 0x2af45094c0d9616)) (q (w 0x30ee24c88ae957b 0x2c2c60680391122 0x30362f687f49617 0xa6a622c5ed0fed) (w 0x129c35a4c658bea 0x4c004800f0e9a 0x1ce4446875c98cf 0x67c42c488d911e))) (q (q (w 0x1da4120831f1302 0x182c44684a7154a 0x20c242cc2f318ce 0x1d74167831f13ba) (w 0xe3a446c2f30e72 0x1524300897b085e 0xc7c41884f90676 0xb3418e8022885f)) (q (w 0x128c1ac83f9085e 0x10f43ad431d894e 0xbd4040876f063a 0x129c2488aa516ae) (w 0x1c1c36d888d0946 0xbcc42c853f0bee 0x2a7401c8c670c16 0x56c0a58c650072)))))) (q (q (q (q (q (w 0x129c3a742f582aa 0xe417a87e1063b 0x2c2c2fa829702aa 0x10be2f687fe85eb) (w 0x17b440848598072 0x4744188096911b 0x13c409a83e3020e 0x225443084b70102)) (q (w 0x319c25484950e72 0x77a4bdc039094e 0x20409e49dd833e 0x2182552c4d7153b) (w 0x13a2632c48d093a 0x142a63ec4f90a92 0x200a642c58f0682 0x2c2c17a8c8f8bda))) (q (q (w 0xbd658588590932 0x216624884a30e51 0xa2c585c15d1085 0xa2c4574c9585ea) (w 0x204a64ac2f5192a 0x325440f8c9782ba 0x2bfc1e6852c992b 0xa2c24c8890993b)) (q (w 0x15545824c9f8072 0x327c414881b1943 0x325617a8039192a 0x325414382931051) (w 0x128c5ab4c9585ea 0x17b44ba4c9f8922 0x26e24bacc95188a 0x12643ff49b98932)))) (q (q (q (w 0x25d464a80390bda 0x11e6260847892eb 0x303417a828712e9 0x55440142f5992a) (w 0x129c3a8849912eb 0xe42f687ff181b 0x328e1fe8860992b 0x20d2652c1531371)) (q (w 0x24fa650c8431942 0xe46524ca781c6 0x328601c8ca11953 0xe40a9815d159d) (w 0x20e2567cc951942 0x3284567883517de 0x329a567c039192a 0x15542fd4ca1896e))) (q (q (w 0x32b60a8876a9957 0xf3c10b8b450275 0x5544574b4587a2 0x129c3b58499195f) (w 0x325456782931122 0x9b414a4acf8072 0x32ce56782f51963 0xbd4567826d052d)) (q (w 0x32642a38aa0996b 0x2e3a550c4ef0072 0x308c4fd4cb788d2 0x9cc0c488e5196a) (w 0xbd4071865911d6 0x2a842a389889847 0xe464a82f51846 0x32d44c884ef159e))))) (q (q (q (q (w 0xc760aa831c9313 0xe43f08aa18fca 0xdfc0028c829847 0xd241eb836b0a82) (w 0xe344fd8a9b0a4e 0x2a6e1b884f90a8e 0xe344fd8c0511a9 0x2cac2214c0586e2)) (q (w 0x2ea460288170962 0x9cc16f81891536 0x23ac47286a9170e 0x326402f86590cba) (w 0x3254071843b1846 0x32d417a8acf0072 0x2ddc3ef4a9b9312 0x28f443a47df8fc2))) (q (q (w 0x2cae253875a947b 0x120c4fd4c0596ee 0x9cc16f8189063e 0x2cc45d680e3170e) (w 0x154c16785fb1342 0x21c43c187390eba 0x5540a58c050f62 0x38c01c810100b2)) (q (w 0x2ea2241c4b70c36 0x2e1e32c89a191ca 0x2182241c0e30906 0xbec254849518c2) (w 0x301444a87830eba 0x28f424181550296 0xe464a8a9b0fbe 0x32cc65a82f5159e)))) (q (q (q (w 0x32dc3ff42f59312 0x1f7e29e85c48907 0xc9a4c4c5ed115d 0xd041d58011002a) (w 0x13c2944a3d868a 0x17b45f58890809f 0x2a6e17a80b90072 0x1d42567c14b0eed)) (q (w 0x38c5d44bad894e 0x2c14145881e97d7 0xa2c65a45558aaa 0x32d41498555192e) (w 0x1554145881a8aab 0x27d22aaccb50072 0xbd465b8c238172 0x11ac1c64c83996a))) (q (q (w 0x3f44d04c95971a 0x268636a843c81fb 0x21044d08b771065 0x32d417a80fd02ba) (w 0x32d421d8c951906 0xa2440f40fd8aaa 0x2e41448bfc8aab 0x32ce1448826992b)) (q (w 0xbd465a8c9501f9 0x325605c89f281fb 0x3f45a7815d0072 0x3f617a8cb50072) (w 0x1d524d0cca11341 0x2e45a7c293094e 0x6ca65cc0e317ba 0x1944174801d0cf6))))))) (q (q (q (q (q (q (w 0x10fc31f86cd0c96 0x19bc35189b106a2 0x12dc136805b01c6 0x1d94650805f0a82) (w 0x2f405c84a70e9e 0x30145c58cb90166 0xbd405c8cb51906 0x11a44fa401d81fa)) (q (w 0x2d3c1c640b3971a 0x2e3423580b317ba 0x2e465a843b003a 0x7607e80e305ea) (w 0x7401c8c9505e9 0x10ec1b881728167 0x1b0c48340bd89de 0x30244fd41738636))) (q (q (w 0x5cc18f897b1356 0xf8c3c189ed0102 0x1254278814b10c2 0x1b540ad87390952) (w 0x21c42a985fb1942 0x20d414982cf017a 0x2cc27784b717ba 0x9b40718cb50c36)) (q (w 0x743ae87b101fa 0x7617a80b90072 0x762059c49510c1 0x2eb43ff40bd8a82) (w 0x200c07ec1550072 0x32d401c87ff196e 0x20e200ec01d071b 0x17b446845538932)))) (q (q (q (w 0x1d962d78a3c8c97 0x1dba4bdca551085 0x7417a80b9094e 0x2eb60a58748969f) (w 0x30162d784e712c9 0x301425380b9193d 0x129c5d687609813 0x2e465b8b4f1812)) (q (w 0x2ca54dca9b05ea 0x315c60282c315e6 0x52c44340b38f62 0x2cc3c184a1169f) (w 0xe454d88950eba 0x7617a80b9003a 0x52c40140b3871a 0xe36014809285eb))) (q (q (w 0x382260c4c1087d 0xfa42e585c90b02 0xdea070c6b30cf6 0x1ec0494581883e) (w 0x2a6e2f688668cf7 0x200a074c0e914c1 0x20544a449899312 0x20562c2833b0ab6)) (q (w 0x13aa530cc5d18c1 0x18d424886170fb6 0x260417c8a1f0b56 0xb2416682bd0f3a) (w 0xaba3edc43b09de 0x1f6c5144bad821a 0x23a463847db8bfa 0x1fca073c0e70fa6))))) (q (q (q (q (w 0x39e16480e7051a 0x17444e585a703bd 0x13e42a28c6f1586 0x1f4c07388bf0b0a) (w 0x1d52073c8110592 0x23a63bd84a7028a 0x29b40ef84df154d 0xb2416682bd0f3a)) (q (w 0x128c5b682fb16ea 0x128c6308ade96db 0x2db617d8b6d0922 0x301655d815b0e8d) (w 0x60421bc4370a15 0x177c60289071813 0x1f4c2c28a290bb6 0x30165b688110592))) (q (q (w 0x282452f830116e9 0xb3417c808c9413 0xb3620f85e6811b 0x2a7e0468a9f05f1) (w 0xf3c2c581eb0ba9 0x162e14987d4879f 0xc06180830704b5 0x2f5a5edc56517b5)) (q (w 0x32625ebcb8d0b0a 0x1ef25c3c0e3170e 0x303a62bc16d1786 0xaf615e8981143e) (w 0x16a452183cf12c9 0x290e2658b5c879f 0x1e1c39e89071575 0x6043dc814102a2)))) (q (q (q (w 0x28a42ed85df086e 0x161425387610592 0x2dd617d8b74981f 0x31c624884a314d1) (w 0x8f611e86411301 0x1ee462e8c6118e1 0x202a320c8391166 0x6443264c838bda)) (q (w 0x6841b3852c992b 0x2e044aa4cb58b66 0x2e062ac8b0492ab 0x21da65bc3ab0655) (w 0x396072887d0a6a 0x1ea265cc0af0201 0x14ec3e247a989aa 0x24d41ce83469977))) (q (q (w 0x2ba410780050b7a 0x13e42a389fb0a4a 0x32fe026813c997b 0x1e523edcb6d0fb5) (w 0x10ec60287c901ce 0x8bc01140e78b82 0x5543b147c9839a 0x30160aa875296db)) (q (w 0x28223edc5c10fb5 0x23a42488b53154e 0x1f6c3d284a30bfa 0x5543a648e984ba) (w 0x279e4f386349413 0x17b43fb87db1021 0x211c07388aa8fb7 0x39e3ed825d11d2)))))) (q (q (q (q (q (w 0x1f6e04b81f70045 0xb243ce82bd14d9 0x59c21b879c857b 0x187c2cb85d518de) (w 0xaf451485db0bbe 0xaf625184910b0a 0x176c2ef8c0903bd 0x1f244b68a291586)) (q (w 0x514398877b0102 0x1fdc3aa8a5f02ae 0xf8c2f682bd0f4a 0x129c24884a309e2) (w 0x1bf438387170db6 0x39c25b85850bee 0xb243d5880481cf 0x16942e841578b0a))) (q (q (w 0x3074637879f189e 0x124425185ed02ae 0x14e42a181f10cd6 0x161418e80e70a5e) (w 0x303c4c440e782ba 0x1e1a0abc0e70bea 0x8bc0ef41438286 0xaf6253891283e3)) (q (w 0x39c0ab861f9072 0x55e3068c3081cf 0x1dba306c5ed02aa 0x319c530466b82aa) (w 0x129c01c8155193e 0x1dec5a98ab28f3f 0x1e943fb8755028a 0x163c25385ed0f3e)))) (q (q (q (w 0x19aa0a2c60d123e 0x1e7e0a2860d894e 0x1eae0aa84a70ed1 0x2db23e4c21914dd) (w 0x12dc05984a703a6 0xa046508c049157 0x17dc37e88ab094e 0x39c3d5831d0a7e)) (q (w 0x2a4218ecbef0f3e 0x57418e479f8322 0xc741648c8e863b 0x1eac0a988388f57) (w 0x1eae18e89f5063a 0x165c4b284e70285 0x88438286f50b8e 0x6e43f286410bee))) (q (q (w 0x247c2bd80e7115a 0x22cc253876118e2 0x1e7a0a1c31d0f56 0x286c22146418b32) (w 0x22ae27c80e304e6 0x165c455861d1711 0x1c24328857b0b8e 0x1c1437a86fd11ca)) (q (w 0x38c32088a70bee 0xc7c115873c9157 0x6cc48381df00b2 0x180421b816f0302) (w 0x13e445586190bbe 0x215c3c38641114e 0x1c2433b87b901c6 0x23742fb86fd11ca))))) (q (q (q (q (w 0xc7a02cc8391006 0x1c2432880e31926 0x16410c88dd0bee 0x22b40dc87e50bda) (w 0x20e40a187ab01ce 0xc744fa8153063a 0x39e54388cc80b3 0x11020a1c8251181)) (q (w 0x13e42b540d981b2 0x15ec0b7850b0a1a 0x28ec2e581b3065e 0x1761b8822300ba) (w 0x142a0dcc5ed1009 0x13bc02c431d8bc2 0x1eae0b78b228b97 0x1d9a412c0110655))) (q (q (w 0x5122b7c56f0ae2 0xa34446414582ba 0x239421f84b7108e 0x172c07185f70dfa) (w 0x329c37e4145828a 0x5740a247678bee 0x158c19d8392828b 0x22ae143875490af)) (q (w 0x13a246ec06b10ad 0x5145fe48e98ac6 0x129c455414582aa 0x5140aa815d0b96) (w 0x22ae29e8882828b 0x8f4201849114d9 0x240c3fe8c1d1776 0x14c4297860b0f3a)))) (q (q (q (w 0x5142e585ed0a6e 0x6e4059814511f2 0x318211ecc450166 0x12445428a6d05b2) (w 0x1ff4514833b094e 0x172c2fe84a30bda 0x51429b823d0626 0x1fd40af881085b3)) (q (w 0x320c11e82d90bda 0x51405981b90a62 0x8f614688328373 0x210216cc28d1075) (w 0xb642988903851a 0x240c29e823c85b3 0x172c16c817b18fa 0x2db20dcc1b9028a))) (q (q (w 0x1044391423d894e 0x167a16ccbbb094e 0x1dec398823f0822 0x14dc595833b05b2) (w 0x5540a5815b047a 0x14bc2e5843b0b0a 0xf24059423f828a 0x8fe0ae85cb047e)) (q (w 0x6e216cc8ab11a9 0x220a0dcc15d047e 0xcb22cfc8bf0a6e 0x12441e780150022) (w 0xf3e2c2891f0946 0x5142e5828311f1 0x2ca0a2c23f0372 0x172c0dc81450506)))))))) (q (q (q (q (q (q (q (w 0x16624c8058828b 0x6e61cc8047071d 0x9fa11fc4b103a5 0x54c3b445cb81e2) (w 0xfdc201800a9157 0x17b4146880291f3 0x51415e81451072 0x4ea02cc0590932)) (q (w 0xb7c29683df07b6 0x9cc13881110312 0x5162f1825304a2 0x1494293805306d5) (w 0x240e1718b88857b 0x172a4c4c2210e7d 0xd1428545cb8346 0x54c3a649f5830a))) (q (q (w 0x134423084509437 0x14f40b288789477 0x21e20b2c8c10d26 0x66c49487e90a86) (w 0x14a20b2c1650b46 0x15ba0cdc35d0aae 0x23222abc8c107da 0xa2441e456f8be2)) (q (w 0x118c454869382ba 0x222a543c823171e 0xa144034aa78bde 0x2a1e543889a9567) (w 0xb84595c5e91191 0x17dc38286f50286 0x22d43e08281107a 0x59414187e9119a)))) (q (q (q (w 0x59644d88cd116a 0x594170c5ed100d 0x208c45a8a87118a 0x9ec40b856e82cb) (w 0xa1440384d1148e 0x2a1e2f788c88adf 0x208c3498b2b1189 0x138426d800a96a7)) (q (w 0x50c25189b3079e 0x14e42fb87050dea 0xa0436587e9107a 0x201c20e824f0506) (w 0x1f042f585ed1116 0x208c0b28693118a 0x50e44d88cd16a6 0x1274008800b0d21))) (q (q (w 0x59626885a10ff2 0x193c445846318f1 0x5921e7c8a909a2 0x28d4268896507ae) (w 0x193c44583cf150e 0x59641188a909a2 0x11342b785e91189 0x116c22843cf8896)) (q (w 0xf3c553844d883a 0x23221e7c82309a2 0x59413d83cf102e 0x208c0a188a909a2) (w 0x20f20a1c8cd1136 0x17ac462828902a6 0x13bc46184991116 0x169452641659046))))) (q (q (q (q (w 0x15be2a38524879f 0x2cac46285f11565 0x59641181651192 0x168607780f70d21) (w 0x1fa445a83c91181 0x1a462a185370a7a 0x12442d08a2b08a9 0x1f0457184a308ba)) (q (w 0x1eac45a45a1883a 0xd240c48513035e 0x3d402f845904fe 0xa0c2c2878b0fd2) (w 0x155c25884bf05be 0x1c5c37a80e70c42 0x1bf43828677126e 0x21e434885f70e12))) (q (q (w 0x2324445841d0b42 0xa1446285e90bd6 0x93c30d889b0ae2 0x50c0b282e11152) (w 0x1a4c46240e79046 0x208c0b288a901ce 0x50e2f887f081cf 0x22020b2c5411445)) (q (w 0xb8645888930e32 0x114c22a84e306d9 0x149402981a48ae3 0x16441b45a18a4e) (w 0x54c3af4691906a 0xc36109830c8d27 0x1e2e0b5816d0bcd 0x1eae0ac81490e49)))) (q (q (q (w 0x1eac3bd81470e61 0x1ffc01c8800828f 0x16401c86b48f57 0x201e14488908fd3) (w 0x1ec2411c35708a1 0x10bc403488b8932 0x219a403c4990502 0x1184411489b8bd6)) (q (w 0xa042614823899e 0x2772261c8070512 0x22a627c852d02d2 0x22d623084cf1625) (w 0x130e40385eb0985 0x2182403c53f111d 0xdb2460caad0072 0x20a2461c3cd0022))) (q (q (w 0x133c5bc48cd8bd6 0x27762f58c549367 0x3e2526c5ed0e19 0x130c228845509a6) (w 0x2a1e230848d1456 0x42217c5eb085d 0x2a1e2468a871046 0x42553c8b50755)) (q (w 0x2a9c543832b116a 0x17cc3864a87891a 0x2c24e8a86954f 0xd8c2924a87802a) (w 0xd543264ab38b5e 0x2f0413f4355832a 0x17c446b4b13849e 0x15be27c856e9657)))))) (q (q (q (q (q (w 0x2d4e0ba805310a1 0x109412b80ef0159 0x2de62f2845084af 0x2eee194832b08a1) (w 0x1ae437683c90d5d 0x1c3429b85430d9e 0x17b42fb8b650bd2 0x30162f486b88793)) (q (w 0x206a604c5eb0d69 0x1a42607c81d0072 0xfc402e4c318bd6 0xfc62a3850880bb) (w 0x311601c8059110d 0x31c60b4816d0a51 0x29b263cc7b506ba 0xeaa641c4e109b6))) (q (q (w 0x17c43e74c8f891e 0x5a462c89fa993f 0x16145914c5983aa 0x329e20e878a9647) (w 0x1ec2647c49f191d 0x3c5584cc18bde 0x1f3a558c16d02d2 0x1ed43f48cc38bd2)) (q (w 0x4c0078009198b 0x329e2fe8ca6998f 0x1ec2664c4d112c9 0x163c2854ccb8bd6) (w 0x333e21183aa999b 0x5b40b385850a15 0xf641ef8be899a3 0xd4c28c4be9827a)))) (q (q (q (w 0x138c1d54195832a 0x156c2744cd389ba 0x114266ac16d02ce 0x171266bc4f10962) (w 0xf341b64cd98afe 0x33762f787ce99b7 0x1dca660ccc10f9d 0x12c425e881705f6)) (q (w 0x5b40b388e0897b 0x337e283859511c3 0x14b41b18ccf15cd 0x166425b87bd0da6) (w 0x4c2cb89650fa6 0x5b40b4800f0012 0x1f1435747bd8962 0x333e14286dc95cf))) (q (q (w 0x3d4670c14b0efd 0x240b5801304fe 0x219a671c169001e 0x3c0098009198a) (w 0x5743d28ce30512 0x33141798ce0998b 0x2436e815d0f4a 0xdaa662c013001e)) (q (w 0x3c62c89fb0eae 0xa4c3cc4ce382d2 0x14cc1a78c950f33 0x4c2e08ce30dda) (w 0x1e941b8800f0012 0x338e21d8cc502ba 0x5b40b381cf19bd 0x33962f4886699bf))))) (q (q (q (q (w 0x3c009800919c6 0x339c3f487ce99cf 0x240098ce310ce 0xb1c5804ce3801e) (w 0x1ad450485ed0f3a 0x5743d2816702d6 0x17ac00780130012 0x1e94147879c9413)) (q (w 0x2c0650487cb02ba 0x76c0e7861505b9 0x73c1678c9e839f 0x17cc35a841d0f16) (w 0x97400780090026 0xb7c5f189f0839f 0x1bb4357826f0322 0x170466f85470ac2))) (q (q (w 0xb7600780090026 0x9bc3e982df1869 0xd244fd86ed03a6 0x2400985c11362) (w 0x1e640ea8169001e 0x19dc4b081cf05ba 0x1b7c36a86d90ca2 0x5743d283ed09e2)) (q (w 0x2467186d3198a 0x1f2c580800f0026 0x263c1a341cf9412 0x2429788e10a12) (w 0xb761b8816d02ce 0x114407c8b0f156d 0x3c009872708be 0x1b4c6728615883a)))) (q (q (q (w 0xdc400780090026 0x3314136815d0f4a 0x337c3e781cf0962 0x2b9c37646d98b82) (w 0x330c3e585470ac2 0x3c00480130db2 0x170466f852f198a 0x1e2c1d286088db3)) (q (w 0x282620e81db17fe 0x3c004801319ca 0x339255bc7cf06e2 0x12dc3698ab718b2) (w 0x17043e786d90fa6 0x12c400780090026 0x55463346d9839e 0x1b6636c842b156f))) (q (q (w 0x1e62573c2e90c41 0x12f43e9479980be 0x25bc3b944bd8976 0x12d625984b50fa6) (w 0x3c00480131135 0x2c0636c87738f62 0x1e660ae87a50f32 0xc8c32380d70201)) (q (w 0x24dc4b081950706 0x1bec37786f30cc2 0x15ec2c787bd0b8a 0x1e9c0b681670a16) (w 0x1ec466283ed0f82 0x12d416e87990db2 0x338c3698b01097a 0x73c00780130012))))))) (q (q (q (q (q (q (w 0x2cf20cac15d0f4a 0x191e00486d906e2 0xe6c4b083310705 0x1e9c2e281950de6) (w 0x1b643d883ed0f82 0x12f425a82dd0f32 0x5743d28ce30da6 0x142c2c787bd0af6)) (q (w 0x14242a386ed039e 0x2c040b681670c8e 0x337400780090026 0x33820cac6d90f62) (w 0x3c004801319a6 0x1174251835708a2 0x1b4c20e81950f5a 0x3c00980090fd2))) (q (q (w 0x73c24883aa839f 0x4c00488670946 0x244338ccb001e 0x219c661800f0026) (w 0x73e00780130012 0x1b4a16ec55f19bd 0x13a43d88039173a 0x59c00780090026)) (q (w 0xb7616e855f02da 0x73c0ca87ad0b82 0x73e0ae86b6832b 0x18221c1c4d10c9d) (w 0x1e2c0ed8a090992 0x134430a41db883a 0x76a1cdc98f0512 0x1f14369839b1116)))) (q (q (q (w 0x1b7429982930d5e 0x11a45c782890dda 0x1ac40ca87b90856 0x3c00485c105ba) (w 0xa3c55341db8026 0x1ec4009800f0012 0x180c57741db83b6 0xe6e0a4877e85bb)) (q (w 0x6543dc849b1981 0x12f60a98016896b 0x4c0ed86b7096a 0x1ee4250800f0012) (w 0x76c35b84bd032a 0x76e00780090026 0x2814135849901a5 0x59c0b58a1b0f4a))) (q (q (w 0x182c0ca87b903aa 0x33920b5c0130012 0x24009800f03b6 0x226a0b5c16b0f9e) (w 0x4c00787b103b6 0x6543dc849b0012 0x76c4338a4d02d6 0x5ae0098009001e)) (q (w 0x11420cac0f50cf1 0x14b437641d588c6 0x9d42cb85990312 0x35407a86dd0c42) (w 0xcac194832d08b2 0x75444d41db82d6 0xca40a4877f09a6 0x5ac24c86b50656))))) (q (q (q (q (w 0xca40ea8ce4896b 0x12d435c816b0656 0x12d4269839a896b 0x12d644d86b48737) (w 0xea41cd815d14d1 0xe6e0b5839f0746 0x1ae425ec5ef0d69 0x66c0db83948c2b)) (q (w 0x1abc376845d09d2 0x14bc29f8531189e 0xea419685f716ca 0xe7c1d18329064e) (w 0x17cc35a419b82d6 0x66e0cd8c08836f 0x191605a80bf0c89 0x17042a58c2b0a51))) (q (q (w 0x5ac1d18329065a 0x63c3cb46478c36 0x58433286690c7a 0x2ec05a80bf00ba) (w 0x1abc02f81010182 0x116435a80d50c8e 0x170453484d3089a 0xe6c19583290642)) (q (w 0x5ac1cf83a90746 0x1c2433b86610bea 0x1c1437a8707134a 0x586176877f16ca) (w 0x13bc215847519ad 0x1ad42538c04831f 0xea40aa8b57031e 0xcac1cf83a30652)))) (q (q (q (w 0x1c1c1f686db02d6 0x63e43386b10792 0x1c32190c45b0871 0xc8435a80c10502) (w 0x134c3bf463d815e 0x40406a812908b2 0x29a40b086dd0c7a 0xf243848661031e)) (q (w 0x1ac443386af00be 0x14bc2a485470a96 0x297c1958329064e 0xe7c1d483a30736) (w 0x83c2de412982d6 0x10e20b0c5290a4a 0x4a40b0418f88be 0xe8c194832d0b82))) (q (q (w 0x1b72094c61b02d6 0xa3452f46478502 0xea41cf83a30736 0xa3c52f466582d6) (w 0xea41cf83a30736 0x8fc22c466982d6 0x19042fb80d50dfa 0xcac194866910ce)) (q (w 0x1994357853502d6 0x297c32381290dda 0xe7c1d483a30736 0x191e526864182d6) (w 0x8fe094823f0dd9 0x9cc0c882930d5d 0x23ac11f845901aa 0xe6c52f832b0652)))))) (q (q (q (q (q (w 0x191c39481290dda 0x5ac1cf83a90746 0xa4c52f423f8dba 0xe8c32387290736) (w 0x19960b5839f0752 0x6da36cc65118f5 0x9cc06a845508be 0x1e2e02f8bfa836f)) (q (w 0x119422f86b10d6a 0xca422c8bbb01aa 0x12c436c47978656 0x1abc0c881b70f2e) (w 0x1b7411f86590cca 0x4a4376832b0652 0x191c39486410e1a 0x5ac1cf83a90746))) (q (q (w 0x297c32387290512 0xe7c1d483a30736 0xa2452f412982d6 0xea41d1839b036f) (w 0x188a11fc16b073e 0x115406a86418eb2 0x1b74094832b0652 0x58211fc16b047e)) (q (w 0x2a9a323c6ed0a8e 0x199622f86b50cd2 0x19945dd423f847e 0x8fe0b5823f0962) (w 0x219a332c6b919ca 0x12646044669980a 0x1996332823f10ce 0x14940ed852f17a1)))) (q (q (q (w 0x165c2cc877f0dda 0x188c31084b1097e 0x29a40948329065a 0xe7c11f88670cca) (w 0x4a60b583a90746 0x1bb20edcac50d5d 0x1704297853102c2 0x5ac1d18329065a)) (q (w 0x188e11f88670c36 0x17dc37e87170251 0x4a6311823f10ce 0x3e457485f908a9) (w 0x18cc31884e50b76 0xa2412d81d705e2 0x17042f3828f0526 0x297c1958329065a))) (q (q (w 0xe7c1d483a30736 0x8fe09486bb02d6 0x259a178c4e519c1 0x170417884510bf2) (w 0xcac1948327065a 0x8fc2fe816b073e 0x75211fc1290d76 0x8fc534462389a2)) (q (w 0xe8c19583290c46 0x1aec0b5839f0752 0xbc4534423f8252 0xea409486bb09a2) (w 0xbc60b5839f0746 0x3012332c5ef0d71 0x297c0a5877f12de 0xe7c1d483a30736))))) (q (q (q (q (w 0x1aec0b5823f10ce 0xa1c35747598252 0x3e431e810100be 0x2a9a07cc0d5024e) (w 0xae46174287851a 0x15ac02e85b10e26 0x170414386af052e 0x1bd438389a50cee)) (q (w 0x181422d86b50e0a 0x3d417d8635134e 0x1ac429e80f90efe 0x19843ac8a691476) (w 0x8fc43384510e12 0xe8c1cf839b14be 0xbc422c83a9064e 0x1aec0b5832b0652))) (q (q (w 0x25bc4b342878252 0x1ac407c877f050e 0x17043ac8a691476 0xe6c52f8327065a) (w 0x11641cf83a90746 0x5ac195832905e2 0x1c2433081290d76 0x3e611f88670336)) (q (w 0x259a094c54715d1 0x17a4394819b8abe 0x66a11fc32d0b82 0xe7c19685c10c16) (w 0x24d2143c16b064e 0xcb414386b90abe 0x5ac0d4825d064e 0xe8c1d48c4f1536)))) (q (q (q (w 0x105a143c16b073e 0x158c1c7839500d6 0x313c19483270b82 0x5ac1cf83a30752) (w 0x342035c2870d5e 0xc9c21c806b0936 0x1ae0b5825d0656 0x219c3f4856312cd)) (q (w 0xcb42e0806b08d6 0x313c07c8aad064e 0x5ac1cf83a30752 0x2a6a035c2870d5e) (w 0xc9c19685c10336 0x3e403588c1189e 0x5ac1d1839f0752 0x313c193823e80d7))) (q (q (w 0x5ac1cf83a30752 0x554534419b8c16 0x11ac21c849915b6 0x1ae43f488c10e52) (w 0x2ab419583270336 0xe8c1d48c4f01f2 0x1ac386816b073e 0x15040ed86ec80d7)) (q (w 0x1ac0b583270a66 0x76e2b089668337 0x8fe35787c5199d 0x8fc37682850251) (w 0xa440cd8329065a 0xe8c07c8aad00d6 0x4a60b583a9073e 0x7a451c419b954e))))))))) (q (q (q (q (q (q (q (q (w 0x170430581da847f 0x5ac1cf8327065a 0x54c2538b5683b7 0x76c35c82930d6e) (w 0xe7c1d1819b0d6a 0x1ae20edc16b0752 0x1c3424c82878be2 0x66e0cd86b50252)) (q (w 0x170435d85730c8d 0x3e45568329065a 0xe7c1d1819b14d2 0xa5e035816b0752) (w 0x32540ae81b70db9 0x259c2a386ed069e 0xc9c19685c10c16 0x2ab40cd8a690a82))) (q (q (w 0x76c357806b01f2 0x5ac1d483a3073e 0x96c14481ce80d7 0x13ac1808c3503ae) (w 0x24d42f3854715de 0xa5c03586b90bfa 0x4a40ed819b14d2 0xcac193832d0b82)) (q (w 0xea41cf83a301f2 0x1fa4602406b82d6 0x2ab403588670253 0xea41d1839f01f2) (w 0x13245cb406b82d6 0x179c24480148337 0x1df20dbc4f906c6 0xa0410085090a8a)))) (q (q (q (w 0xa0c1a2818513ea 0xaac28541cf89f2 0x216444841db84ca 0x108415642978072) (w 0x17bc46b42ab96ce 0xa5a180c03905e3 0x18040ef88a90b66 0x13fc30c42978f96)) (q (w 0x253443381a30a52 0x6040c284f9052e 0xa5e0bd829904ca 0xe6e3e582fd1625) (w 0x61443381a314aa 0xb3630182cc89d7 0x259a299c1491085 0x18f61c78573929e))) (q (q (w 0x2bea323c0610cf5 0x15342eb467b8936 0x1d6614788468e1b 0xd8c1e7477f82ba) (w 0x7a40fa82b28f2f 0x1dfc4084799839a 0x126c3b7477f91b2 0x22cc33d87588f4b)) (q (w 0x225446c88110efe 0x148624c85208cf7 0x22cc2f8860d11b5 0x2bf413945218a42) (w 0x1dfe19d882e8c1b 0x15643d3c5870a09 0x1dfe3bf89488f7b 0x63a3e0c4dd0ff1))))) (q (q (q (q (w 0x3cc35d47c5883a 0xc40c747e981da 0x19ea0c7c41d006a 0x1aea290c8950a42) (w 0x208c531467b82fa 0x222e20e84970916 0x150c27c819d0fe5 0x2306441852f0b3e)) (q (w 0x150c460867b0fe5 0x5ec446467b9106 0x220c2a187f31183 0x298c1928c72926b) (w 0x204424884a302f6 0x24d42f485ed11b6 0x253e29088950bee 0x17b440880cd0cd5))) (q (q (w 0x1f74290888b1166 0x9a4446488b912a 0x125c46149a78a42 0x28f2502c4f70916) (w 0x26a422a847b07aa 0x1e5c51e4a09883a 0x282405285e708fe 0x1f4c2cf82d90cf6)) (q (w 0x29627e8035083a 0x10e401a87e91895 0xb6644a89a7083a 0x126427ec5e911b5) (w 0x167c16c88b28b3f 0x115a16cc8950a42 0x13c233dc3d707b6 0x2521bcc379152a)))) (q (q (q (w 0x854570807913b2 0x124c23d81cd045e 0x173c33d841b0b7e 0xde41f183ed11aa) (w 0x269436d83ef0e8e 0x2d64441894f0e0e 0x28640528503065e 0xb6450485211116)) (q (w 0x269c20e8439006a 0x22ca01ac7d3112a 0x148444a80350b3e 0x29602f8ab8806b) (w 0x8be01a84331129 0xb66290858509f9 0xde63398705129d 0x9fc3cc82fd1895))) (q (q (w 0x6bc0c48191105a 0x23043f9805f06f2 0x141449585e3117e 0x220c0b787d305b2) (w 0x116c459822f126a 0x2254290888b006a 0xf340b9813c845f 0x124c53184590102)) (q (w 0x12c43b78795094a 0x13c40aa814b0e8e 0x1c1c42386db02b6 0x23545b283ed02ba) (w 0x220c20e87d3045e 0x116c45985211116 0x2a2117c895006a 0x4dc48382f30302)))))) (q (q (q (q (q (w 0x298c2718081027a 0x211c25384a50926 0x5743b787950e8e 0x1f4c0aa814b02b6) (w 0xd422d88b3083a 0x2a644a822f09f6 0x312c3f481851119 0x116c45985210152)) (q (w 0x2ba201ac895006a 0x124c00540a997da 0xd8c4ff422f894a 0xde62108aec85b3) (w 0x10441b080610725 0x106e2a1873e87df 0xd4452805909f9 0xcd201ac521112a))) (q (q (w 0x13243fc43ad875a 0xfc627c83f089f7 0x1df2281c4dd1479 0x30745a145218592) (w 0x16fe2328b7e8b3f 0x22f21c3c4f9070d 0x146c51a474784de 0x1344319862f04f6)) (q (w 0x2c3c13d86348f2b 0x17745db8a470c46 0x134423189910f2a 0x18d42af8b0e8f2b) (w 0x2edc523862304f6 0x1e6626884630bba 0xc1413d867b1375 0x1e543cc86330c5e)))) (q (q (q (w 0xc165cf84d108c6 0x12b22c6c58d18a1 0x2a3cac39d074a 0x12441abca2b06ae) (w 0x29b23ccc4a308a2 0x2743ee47e9876a 0x20b614989968ff3 0x23945fa8a1d0885)) (q (w 0x2ca40ec444381c6 0x131422186a30dde 0x20b43ea815d0fee 0x165c1f6854709f2) (w 0xff453644439662 0xe9416e46ef8812 0x22e10a808a85bb 0x222e0d881911009))) (q (q (w 0x2592446cc0d101d 0x125453684e10b6a 0x5543a884a90586 0x22343d5879d123e) (w 0x53c3bb42c3901e 0x317410987f7130e 0x1644641881712ca 0x22343d5879d0b1e)) (q (w 0xa52161c2c3101e 0x2e7c1828c5d0ac2 0x1e7416188031232 0xb0e407888d0f56) (w 0x2d1a182c3d109ed 0x1c5c478488d88ca 0x10ac44687aa917f 0x2c62460c7fd101e))))) (q (q (q (q (w 0x23043ff87fd0abe 0x22343fe48f18fee 0x64436c8272926b 0x1b645d9880a8db3) (w 0x20441998803096e 0x20142fa89090586 0x1ff446087ff16ee 0x2004071880f0faa)) (q (w 0xcce47884c5126a 0x200419988fb0eed 0x204447884c5126a 0x2c143ff43338586) (w 0x1ff419985691182 0xa4c0af87f68ad3 0xa2c3fa82c31022 0x24d440080b3100a))) (q (q (w 0x15a44018333101e 0x3f607e880e8517 0x26a407980ed1775 0x34600280d08667) (w 0x55c1b884a71685 0x203c0ae899d0226 0x1be453245698516 0x1a2c0e689a51802)) (q (w 0xa2465e83490c72 0x165c27c8547131e 0x202c2a083ed1662 0x5743fb805f0ad2) (w 0x20b43ea83710586 0x203c14580fd1002 0x8642b684c481fb 0x64459c4569863e)))) (q (q (q (w 0xbcc31087f50e36 0x1bec0b242f385be 0xc7c2b482190cee 0x1f0c0a5877705e6) (w 0x20443ce859f1016 0x3f4402853b0586 0x203c02f899d059e 0x129c41687d50516)) (q (w 0x26c207ec99d101e 0x265a145c4570692 0x12643d540fd81fa 0xb0e07e8803101e) (w 0x3f44018c39101d 0x1cb40a8875085e7 0x118c17989b30942 0x203c07e88030586))) (q (q (w 0xb0e24f8a6c81fb 0x1f0a179c3e309ed 0x2e3c4454569971e 0x15b62e486fb0cee) (w 0x66c0ea8b8f06d9 0x26cc27b86ef0846 0xdc42b682230e5a 0x13142b4854100be)) (q (w 0x202c17982930faa 0x13dc1e687e885e7 0x18bc479860303aa 0x2e3c402456989a2) (w 0xbb43bb456d9976 0xbcc25884d30c4e 0xa243fe87f50322 0x14d42e0846318d6))))))) (q (q (q (q (q (q (w 0x188a179c7d5100a 0x167e2ee8bb7161e 0x2bba2e4c4d108c6 0x31ac2fd85c9060a) (w 0x1dda182c4d108c6 0x172616f82fb139a 0x15a45c78bb30609 0xbcc506430588c6)) (q (w 0xbce23182930bf6 0x32ec2b4cc6b0ff9 0x200440287d5098a 0x193a179c29305e6) (w 0x17a4407462381ea 0x1b5438b8bf08c4f 0x146237dc43d0ddf 0x146629d89b10d56))) (q (q (w 0x150465d84431009 0x110c12f87fc8887 0xa4c3ea880d0ffe 0x1cb2221c80d098a) (w 0xc7c11a86ab82b6 0x20142d8896b130e 0x18d412f87fd1976 0x12c425c877705f6)) (q (w 0x1f543ce87ff0886 0x203426288010526 0x12e651881bc8887 0x3f23d5c96b063d) (w 0x203422187e98bde 0x164c2478a6c8887 0x60c24f83468feb 0xbe43fa8507164e)))) (q (q (q (w 0x13e42a3875718d6 0x1fd63ce8b8f08d2 0x2d040f7849f0b29 0x16c44b587f5063e) (w 0x20142a384f9070e 0x1e7463587fd1976 0x200430d80fd0c16 0x203414987d5098a)) (q (w 0x110e2e084431006 0x2cdc26a84cb0585 0x176c279870c8587 0x2f0c2d189eb171a) (w 0xb0c3fe8cbb100a 0x1f5426288010f3a 0x110c405880d0526 0x13ce20886aa8587))) (q (q (w 0x18c412085ab0f55 0x19440ad85c90e5a 0x1e74487843f0d9a 0x30b4402880301c6) (w 0x2004221880b0586 0x203414987d5098a 0x16ac2c689948b93 0x287c1be85d714da)) (q (w 0x17243ce86050c06 0x32ec3fe856509e6 0xb0c4018c2d100a 0x13143ea84431016) (w 0xb0e40688010526 0x2b3c165c4e50595 0xb0c18288030f3a 0x13945674443901a))))) (q (q (q (q (w 0x1cb441886050c66 0xc14401879d02b6 0x13ce18d880d0586 0x2034161830505e9) (w 0x201429a879e85eb 0x25ac56a85b101aa 0x18d418f84c50b2e 0xbd43bb82fb09ca)) (q (w 0xb0c221880b0f3a 0x20342c584f3101a 0xbd63f4880c8587 0xc1440182c31339) (w 0x277c07e4305901a 0x25d2279c80d0887 0x13cc161875108d2 0x15b440044f3901a))) (q (q (w 0x1f5426284f3060a 0x20342b4880d0526 0xb0c3a881551006 0x165c42f8bd28587) (w 0x1cb412084110bae 0x1b64405856502b6 0x1f545c188050322 0xb0c40884b70526)) (q (w 0xc1640684c501c6 0x1314182856d0ff9 0xc1640682930faa 0x1f0c0c885350a29) (w 0x1b8c3fe8397100a 0x2fc4278871b07da 0xa245d9880b0dde 0x204426282930faa)))) (q (q (q (w 0x203418288010586 0x13ce1a488ca872f 0xfc2281c4e30a05 0xccc4ef818f068a) (w 0x1e7425f87770962 0x20441828801072e 0x63e40680fd0586 0x1ffa25fcb2f0c41)) (q (w 0x2a442f780d50e4e 0x202c3e1853501fa 0x63c40281911766 0xc1440083970962) (w 0x204414984c50faa 0x20320c7c80d0586 0x17bc48443058526 0x15a62d38b30872f))) (q (q (w 0x190416f831f12d6 0x55439687510482 0x38c65d880502b6 0x117c40084b7098a) (w 0x63c16188110f3a 0x277c18287d5101a 0x3f41cb880d01fa 0x2d2a182c18f101a)) (q (w 0x1ff42328801096e 0x12dc37d4397901a 0x1fa43ff845f1002 0xb0c40884c5072e) (w 0xc14405818f101a 0x149c0298992831f 0xbd424140538a4a 0x20340c7880305e6)))))) (q (q (q (q (q (w 0x31ba0c7c2c31022 0x24aa116c22d1302 0x2e4c1b642c38b0e 0x230c22b42f39612) (w 0xc1610c85d285eb 0x22a1cbc0f508b1 0x3034217408b87be 0x5d45a9836a8907)) (q (w 0x15b647988e2898b 0x15b2241c4830c4d 0x2bba2b6c3d1079a 0x162e5c785fb0ab2) (w 0x11422c6c18f132d 0x24aa2d5c45f083a 0x13245ff45c98b12 0x1fc3ed4627874a))) (q (q (w 0x83c29446318456 0x16f41ae84f90a92 0x1344578420f8b6e 0x1aae27089648b6f) (w 0x15143cb46cd8b52 0x12ec1f284f08ddf 0x13e42a5819c87cb 0x18c1ad8856833b)) (q (w 0x1bee20e894a8977 0x3422c6c5f50b19 0xb8c5ea40d1801a 0x1cb610985bc8e1b) (w 0xbe01783bf068d 0x306a3a8c5430bed 0x165c5de47778312 0x1e5e11086550362)))) (q (q (q (w 0x29ca3cec3611091 0xf042ca847f0f76 0x31f44a685050302 0x1e7419f86b90676) (w 0x17ac46b479f89f2 0x1e7c44982850f57 0x1cb4293479f8a92 0x1f0e243827905fe)) (q (w 0x30623eac27d0c91 0x1f6e27c81810f3e 0x28443f4c21304fd 0x1c0c3e147f5833e) (w 0xf5c14f801506d6 0x93c27c852904fe 0x17740e88013001a 0x109c05384250842))) (q (q (w 0x16543dd80148f87 0x141c1de83470ffb 0x121c16082650a12 0x17740e8800709f2) (w 0x109e21384250842 0x109c13c87c30a4d 0x1c0c1b5442789f2 0xf5c31c80ef002a)) (q (w 0x34294852704fe 0x179c4ca82a90c0e 0x4c27c824f084e 0x1ff2243c1d103ae) (w 0x2f9c2848507077a 0x121c3ea80c904d2 0x179c15686010c0e 0x93c27c81d1084e))))) (q (q (q (q (w 0x1f6c2f48c16884f 0xa0414280c50192 0x272c28381f904d6 0x13e40cf81df0302) (w 0x109c0098007049e 0x141c2c4872c890f 0x179c0ef82690c56 0x27405087f504fe)) (q (w 0xf5c2138013049e 0x13e424385270a52 0x141c0fc826a813b 0x17fc00a40a18302) (w 0x17bc448470386e6 0x2bd23eac5e90f87 0x29c1b585e70e06 0x77c64487f501de))) (q (q (w 0x149c1eb809d0142 0x4c21384870a52 0x27612784f9001a 0x9ac0ef84290e81) (w 0xdac5f38589074a 0x140c2833f0a0e 0x161459e8504814f 0x1441b387f50b7a)) (q (w 0x1e740d185290a4e 0x1b4a213c4f9049e 0x27421386b50072 0x5ac59187c6884f) (w 0x1c0e3e7848782ce 0x25b40cf804f1421 0x61419f8be704d6 0x93c27c8427000a)))) (q (q (q (w 0x165416081de809f 0x2f9c1a180a104d6 0xcfc05385090a0e 0x5a40d18329030a) (w 0x13e429385251422 0x2eaa053c09d049e 0x16c417f80ab12da 0x272c02786cb0bfa)) (q (w 0x13e053824f09f2 0xcc5f3879d064d 0x13e40c080a10a12 0x10a20b4c09d049e) (w 0x9fc15485e708fa 0x13e40d1852900a2 0x27430a809d049e 0x109e0b481df009e))) (q (q (w 0x16942f3847d0015 0xd0c13585950546 0xcfc284850717ce 0x13e40ef8427030a) (w 0x5a402780a7049e 0xca419f836a809f 0x16cc3fa852900a2 0x93c27c804f033e)) (q (w 0x1f2a027c0a7013a 0x13c38182850bd2 0x1f1c66a8ab0809f 0x1e9c00840a782d6) (w 0xaa42f3841f147a 0x148c1b5805104fe 0x2aac59081df049e 0x169402780a709f2)))))))) (q (q (q (q (q (q (w 0x68c0c28668884f 0x14244cd83268a47 0x161414285228d97 0x109c29481a30d96) (w 0x13c05384f9013a 0x68c3658a8d0a0a 0x27427c84270a52 0x1b2a213c04f014e)) (q (w 0x14940d18329030a 0x29c04e84f90a4e 0x1ac3674523809e 0x1b2c3a0c1850e07) (w 0x28421885088f4f 0x18ac17f85e70302 0x1443fa827f0c72 0x13e43d381a30a52))) (q (q (w 0x13c053809d049e 0xa1467240a18a46 0xcec28285850f3e 0x284213879d067e) (w 0x27427c804f0a46 0x3d43f584ec809f 0x1e9c1d483a302ea 0x31e448e845d0cfe)) (q (w 0x1e7419f835d0676 0x13c21d809d09f2 0x150c34683c88143 0x62402f828510ce) (w 0x1abc19486b1146e 0x1e9c0b7817b030a 0x28427c809d0d96 0x150c5af8750814f)))) (q (q (q (w 0xa0c35743c980be 0xcbc14287cb0792 0x31c43d685090692 0x274053800902ce) (w 0x2122050c0a109f2 0x16942ca40a786d2 0x9ac283800b0582 0xc9c0198a8d0686)) (q (w 0x1614332442789f2 0x61407c86b50d9e 0x255c21385090a0a 0x31c40cf816903be) (w 0x27412785290a4a 0x13e402780a70142 0x2fe43098594884f 0x108c0ef85e7033e))) (q (q (w 0xd0c135800b12ae 0x614284850717ce 0x27412781690652 0xd7427c80a70142) (w 0x276027842706c6 0x240b388e11745 0x284213835d013a 0x13e27c804f014e)) (q (w 0x234a04ec16b0f8d 0xbfc30440a18bd2 0xe8415485930b1e 0x5a61348256814f) (w 0x151c12bc5eb11a1 0x260a213c04f0a8a 0xd0c66644318846 0x109c44744ed8016))))) (q (q (q (q (w 0x13b2213c04f0a8a 0x23dc3b544ed830a 0xc640a987910562 0xdfc35686990292) (w 0x1fbc43f822100be 0xcbc01785eb1086 0x1924254810e8a47 0x142c0c0826905fa)) (q (w 0x163c16f82a90a46 0x54140827f0bce 0x13b407c80ef084a 0x14bc12784f90862) (w 0x2742a585470a92 0x13c28f83490a8a 0x148e213836306d2 0x182417f81811865))) (q (q (w 0x192413f85e70216 0x13e40778425018a 0x13c2a2809d049e 0x18ae2f488448c27) (w 0x6141a183c10a15 0x27427c86130652 0xda4027851f0a8a 0x17ac60b46138742)) (q (w 0x13c2a382810c93 0x142a309c5230c26 0x2540a346658efa 0x2c21189468d1b) (w 0x184c1b1824f09f2 0x6dc0b4850a8d5f 0x1abc07c8347084a 0x13c2a4824f09f2)))) (q (q (q (w 0x5a6309842706d2 0x1922357c0c50c91 0x1abc19486cb8196 0x5a427f877d04d6) (w 0x151c12786130502 0xda40278545013a 0x1a7c1d641698a46 0x2a2c01081e702ee)) (q (w 0x19dc4d283190836 0x17dc38487070d32 0x20d416f82210792 0x974077828104fe) (w 0x17a44494177849e 0x190c23b84ed03cf 0xeb41f483e70d3a 0x17dc38389a51516))) (q (q (w 0x6442684f90792 0x21c444881770652 0x39c21381690fc2 0x9b421d836906c6) (w 0x152c2a385490a5e 0x147c1a48545013a 0x3643504019809e 0x106c5458021075a)) (q (w 0x1c1c33b88e5134a 0xf242fb87090dfa 0xa0441a40d98442 0x2214426834901b2) (w 0x14bc3f088711122 0x13c2a585470a92 0xbc1c640e78032 0x1df410b850b0496)))))) (q (q (q (q (w 0x9ac32482d512be 0x27419481850d96 0xdac1e683d9073a 0xb54332416980a2) (w 0x151c4bd417784ca 0x3ac125c5eb042f 0x93c27c827b02d2 0x146c2a585470a92)) (q (w 0x6402785450a3e 0x9aa0b4c0e70502 0xd1c32480c502ee 0x1c006836b073a) (w 0x7ec0488742871b 0x1e441cd815903de 0x147c2a385331086 0x11c2f58281009e))) (q (q (w 0x19240658329009a 0x640738281071a 0x13e412785490a8e 0x7ee0278545013a) (w 0x1f8c45083c910e5 0x14cc42a8790884f 0x109c01c85eb0c12 0xe8421485e70552)) (q (w 0x7ec285832f068e 0x5a413f83490196 0x39c140838d0c92 0x151c2a5851f0032) (w 0x93c02785490a8a 0x17ac4bd401989f2 0x6413582d105fa 0x151404e85470c92)))) (q (q (q (w 0x5a413f80e70502 0x66127804f0a3e 0x640c082fd0495 0x39c140816904fe) (w 0x151404e851f049e 0x95c4474019809e 0x13c2a385450032 0x14407583288033)) (q (w 0x6140c082fd04fe 0x16405040e7849e 0x15142a388d10032 0x13c2a2889f009e) (w 0x1dd452b87f282d3 0x1a6438b83190442 0x29542fb87090dfa 0x73416f82ff0606))) (q (q (w 0x17dc51986fc83f7 0xd242a3852f12f6 0x147c13f80d50502 0x4ea125c24f009e) (w 0xca41a281770222 0xe941ec824b01d6 0x113c028836b073a 0x13e40eb81fb04fe)) (w 0x151c2a4852f049e 0x27428f80190a96 0xac40b4804f0a8a 0x2ef)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,207993875794555023565875363844),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,1040448075511292085),(13,10920940888539839766533),(14,1139537711398051893),(17,62871669684270893469147278),(22,98967322140813),(23,116561655931021),(26,139649050722388),(28,16979255381),(29,1148557008100139191),(31,8486511172590022500448),(37,1085494517682479270),(39,127558852468917),(41,8781695141208057626801),(44,139102516093015),(45,1491011),(46,500950148459655933251004264184224936173585),(53,80273342496881),(56,7674750854955835465861),(66,6862963503626974257287),(67,1148531716178305178),(69,131402243891334),(70,9408979020801700765858),(78,1966243),(80,138554572218480),(82,89464348038160787999891492),(83,9261332990826642858146),(84,70126220951332925597876375),(85,117661972979867),(89,139103724535895),(94,12101573063096723341353),(97,8228216236355917185054),(104,98966516703367),(108,20106865606049890623745508833042636841),(110,1080956277666685031),(111,1787965339640979460),(112,4416048466056957611287766147088211074752135209),(114,1080990367828746281),(115,60150811849401582230978719),(116,1396163716931985415),(124,968354193227153521),(126,136901278269492),(132,8191340761509711290518),(144,936830645841281160),(148,657599221734514775),(161,138549739823144),(162,421988520862419844761249509009149143736342),(163,12886196368),(166,86871888756833),(171,1139514613868953628),(175,4685936918815998222391),(176,76775645027646455489872070),(177,2576128490155799620174094440783916),(178,111225344864155832655675433),(180,8523359641787759501424),(181,1335409),(184,1139534963693428900),(185,515041394060900506934109675662),(186,140203907670214),(187,4685766516931383230035384880259137),(195,810742502202318980),(199,106114952658996),(201,1035941177416278159),(202,549710363957796167558068674705),(203,10847144912193109417990),(205,8302021240249378291847),(206,127008022798471),(210,819750800968704134),(211,1035923583082487951),(219,571993285661201328016884719763),(220,8560262142083443753095),(221,959367336615452819),(222,9187550532977523703905),(223,572023680109625406),(227,13577312605488242360365),(229,277330607695589446404865884176),(231,5111781308203031810006233843400837),(233,1860056472676524126),(234,9187491980683735875782),(236,12101532530700077006889),(237,75868433991950390196084892),(238,38387564200836032811687977),(239,102266259734690),(242,119989097659022580941733892),(243,138552693170260),(248,8892168410377017901201),(255,210015244132399),(256,74960485212607560323203220),(259,594274090083926928477748560008),(263,9372026984761090752713),(267,1049465719656530040),(271,1080943079768596521),(274,1396185707433091110),(278,1139543209829343394),(279,117111814070405),(286,1139537163856953441),(287,124257968726189),(289,4464580475937247166512),(291,41543060570417834259477853543242899606),(292,999908529354784903),(293,69822808742670717903159383),(294,1080987069898621072),(301,837769598330101906),(303,16711852233),(304,188029844250711),(311,1396172513494884393),(315,138552692867125),(323,1134987379439861813),(325,6653180060665117642640497196998697),(331,42041865976272350850363647040947159127),(334,1878035133500973082),(336,8043649714781443809426),(341,8338887690853832376467),(342,124258908332187),(345,76775681939149551442460846),(346,9298059818841827450941),(348,869298644079460514),(350,71939646596776410226475208),(353,132506654974148),(357,77077913299456171521073309),(358,1148542164492001458),(363,1751936540138848260),(364,8523409190731657134287),(366,1148549861811667163),(368,76171218578922891496816712),(371,144295676237479092629783422816950273032236),(376,138555109081173),(377,631418941461512557183219908808),(378,4665503920111754037175888096329878),(380,1148524020670759074),(382,860288145685758111),(383,1148522920622260386),(384,136347495620693),(386,8892402629997261094961),(389,631425892784853727616146251938),(390,9372022455321329352886),(391,1144019871287656606),(392,1035950524204638342),(398,129756533653668),(400,8302003224201265709204),(401,262470492295739760873408970758),(402,1085485721992159433),(403,887298196832829572),(404,896305396087570564),(405,950348591616016516),(406,124804368744580),(409,69823657410009289765150852),(410,1459212463857246212),(414,65289853509024612403519621),(415,1044959371854258309),(419,954875284611965060),(426,468430991934283783),(427,8043748802220925706402),(434,8191322758109539254407),(437,963883583378350214),(438,1035941177416278150),(439,1035945575865442438),(441,1139538264241840329),(442,70125372315538792245166215),(443,9150598493085333971064),(444,972894630655205523),(445,137454457340082),(446,9408924972659309617328),(448,38387564205347329960124424),(449,1148541614467752086),(450,136354475212865),(451,1121527164670107774),(452,208923115102268),(459,8191322758108935544991),(461,614073574520292050723610329208),(463,923326993851793540),(465,932334193106534532),(467,1148557008301383839),(468,986377388634980484),(469,119860593524899),(470,1459212464192790532),(472,15827792847988184350732),(473,1720444884026400823),(483,631418941572030871145016451222),(484,544975691784421417),(485,1008926177527193756),(487,1085495069048955078),(498,1585336894332985417),(501,1585336894333050960),(503,72846340961473637003698311),(504,136904701411492),(505,34156139369260885760835601),(517,8892253978219175354504),(524,626455997559776813569933549713),(525,10921017467326362361892),(531,74961296923382846742642756),(532,981902380739747986),(535,14228553849),(536,1139534965237276850),(539,71334962244954524896084132),(542,12987079847173117632585),(545,136903426211892),(550,1013431976379195590),(572,1891581668591591450),(577,12080586804),(578,92369446248488),(579,16980435107),(602,1117009265619419268),(604,77078208550965587410927713),(605,7859249837935705792647),(606,954843394345042045),(607,4685968447862754230310),(608,1540300897656692758),(609,139103321989303),(610,9408924972110023606472),(611,981897982156128310),(628,1044959372659728548),(629,5030609565318798854259744730710081),(630,9335070434673412186245),(633,108206203155103788065808425),(637,1013430327178879126),(638,139654889193593),(641,1004420928699408543),(652,279807698139001512914401435686),(656,8855504620655411175605),(681,1139527816598782016),(682,1121519465470361654),(683,13577884560991651110985),(692,1121528813869981793),(694,9408839395470833492175),(695,136905171460294),(696,569517707998579934007720591494),(697,9298240004618700071108),(698,1035896090862026780),(699,440756830163169145189180882972),(700,63475284052849770200481939),(703,309519165997544756919495245870),(704,1126026915134218418),(705,37480722203628425615786028),(709,9408965514402811543758),(710,136901278048308),(714,1135039063399170220),(717,111225344837137533896097839),(718,12101573076290862874641),(719,42374233867021091497122782124558704840),(720,71939646596776408078729384),(725,1121518367436087494),(731,77078356133924276428005582),(732,1144046262788341934),(733,1080995317645164718),(734,1144046262788145326),(735,136905372655817),(740,132506654900397),(741,8523251546600273862791),(742,8892407134144026886332),(772,1144052860663316666),(774,31434100636496944452255752),(778,1135023664128901252),(783,1139533865322807392),(785,8302034750498370150559),(786,1013423178742210624),(787,75264118786714899630956744),(789,138551350992960),(792,515044718680813029445344657553),(796,1144046262788087982),(797,1135044007576961088),(798,623994323909315718777404965060),(799,1787965337157812228),(800,572008833883758614),(802,1824004582758588422),(803,7674750845609181282439),(804,136352328024149),(805,136355548889141),(806,3837386685926659776550),(807,1013431976379195542),(808,3547447),(809,1044959372122824868),(810,111225344864159681416273961),(811,3350805),(813,136352327442496),(815,3514649),(816,3547417),(819,1071984270166614182),(820,1135043455338201220),(821,139648446742625),(822,3186983),(824,3449129),(825,3481897),(826,138550679355445),(827,3547433),(828,549700692145365843257385468049),(829,1076479072627450006),(830,1819512527466643500),(831,1040453574143418569),(832,9335174030108284944436),(833,2548009),(834,170982581846078),(837,99136086609449551411879944),(838,62871226962405426918949000),(840,9335016377178527531072),(841,117658213859393),(842,2695489),(845,69824827367455),(851,4169450589554852831249),(852,3481929),(853,1148557009174061263),(856,900800198816596040),(857,14610298737421724516418),(858,954843394345042004),(859,864771401797632064),(860,1134987379439861884),(861,1143994578694602878),(862,98966516015156),(863,12581147876616525348872),(864,9408924967159402348703),(865,7674638263315883761806),(866,1261055728110698504),(867,3449175),(868,1148555358832812231),(870,1148557009375387855),(871,1080944183911415920),(872,7859209291242790887558),(873,963850593599782998),(876,38387564200847577012576278),(877,3514721),(878,819735405523927094),(880,9408965503956914069638),(881,3449191),(882,3481959),(883,170434436251703),(885,138554573168781),(886,1035908187637710950),(887,132506655056079),(890,3481969),(891,1013428677844271263),(893,972895731307413637),(896,3449209),(897,131951194325124),(901,1008886589873487968),(902,38387564205356125113475110),(904,3416445),(905,657604719426961424),(907,3383679),(908,1085491219550249096),(911,8892267488468435869832),(915,1121518367436087446),(916,1117012568181407864),(918,1144046262788145343),(921,569519521424225367597751271558),(922,1148555357825917087),(923,109960826789897),(927,10920940906132697063460),(928,1080963427445391494),(931,93701049215042998831079465),(933,1013428127148531847),(936,206716306792489),(939,140204444541135),(940,1144051206697500736),(946,9408915964911037358277),(947,544992735825420343),(952,972894630990749843),(953,16644735139),(955,1044962122310475815),(958,1135039063399170237),(959,574469468081893935421320233092),(965,10330559527381406916630),(966,89464680084053315413131272),(970,138553499181212),(971,500944830229261687292675226320011211907080),(972,626464763231352861892646871202),(973,64987621932496274090868764),(977,7932964725840985636894),(978,1144038014705451036),(979,594281344893407867997734977670),(980,1148557008704381135),(981,138555109113941),(983,1396163716931960851),(985,1396172513025007638),(987,1139516265283977244),(989,1085494518957596873),(990,1121528813534683332),(991,1139543212446679204),(992,986407080079646870),(993,136353669947512),(994,1121514519011033236),(996,106115489062961),(998,1085495069048594558),(1000,188025011888159),(1002,16644735101),(1006,118211795820692),(1007,111225640025578960065265737),(1012,8818367923833254756502),(1014,124809201172684),(1020,968391031363133587),(1021,99136086640987943144554504),(1027,8855391985029087920169),(1028,1139543211977023664),(1034,9335137987568781041812),(1035,140204712902846),(1041,1013428127752904905),(1042,65894242622850079749456004),(1047,8560239617486827618436),(1048,869296994543485073),(1055,1135013221117165622),(1061,5679758057313514048020738541158404),(1063,64079746868077093224218708),(1064,140203907670182),(1065,77075699505508196780597405),(1066,9408663734191356371094),(1067,7859249834636969582728),(1068,1139547059462455416),(1069,77075773310498890396647488),(1070,1139534412997206070),(1072,981901280825409620),(1073,968373436358566035),(1074,8892393620597372477615),(1075,1116972980930379896),(1077,572010484828979255),(1078,631422264494694302494345109649),(1079,9150454357554480742416),(1085,1139543210366369956),(1094,16711868617),(1101,1116972980930379861),(1102,1013396785898700828),(1108,8781690619463804051628),(1109,131951865233473),(1114,123709488226505),(1115,475422778704764485921533329460),(1119,1860056472676524094),(1123,9408979020803647021252),(1125,108202919607636518030991401),(1126,136351656353846),(1127,1008906928287907892),(1134,7859249834636969582737),(1135,1720444882952577055),(1136,15570935971),(1137,9408812373322977894598),(1138,3383639),(1139,31435281372250444273213448),(1140,1017930627264356516),(1141,3383607),(1142,154485544902678),(1143,1400689309610598431),(1146,138552827387990),(1148,1085487370991116421),(1149,69824827285535),(1150,1013428127551529110),(1151,7969952822025367494789),(1152,3121521),(1153,1860056470931382327),(1154,1067469668241768532),(1155,869299742987010207),(1157,8006751685094735937600),(1158,111225640025578959729721392),(1160,1148555358362935455),(1161,123155772080193),(1162,810742502202318983),(1163,8560262144832222838920),(1164,1148557008301646014),(1165,631419243840446821342454792354),(1166,1040449725718405270),(1167,140204713017532),(1168,8191327264457543114887),(1169,9334908288592877338778),(1170,7822288786995836600404),(1171,139104060145843),(1172,130857387614409),(1173,132506990731460),(1174,123158188507232),(1175,7933005284632488460420),(1176,138551350526005),(1177,8523395679382683246727),(1179,3383655),(1180,9187523500932721074310),(1181,515044717905901143068024832132),(1182,138551350796341),(1183,227055460081686),(1184,8892267487367984693388),(1185,138549069316193),(1186,846776247694557221),(1188,972894631594893460),(1190,1126024165952250003),(1192,127558517137613),(1193,72544109484064626829803720),(1194,1080990367828877417),(1195,1017933926738911410),(1196,105564391350312),(1197,9187523500932317577288),(1198,4685981958108659130390),(1199,851279847053607069),(1200,3449161),(1201,2892105),(1202,140204713033950),(1203,9298240004618700030148),(1204,262470492258846274375257702404),(1205,869298643609600157),(1206,1139514621721690274),(1207,1148557007630377119),(1208,1148548761762906291),(1209,227052842434582),(1211,8191210140077953040531),(1212,628940642424331266672783704206),(1213,136352328040568),(1214,210562987049040),(1215,3514711),(1216,1139516821281816738),(1218,572010482681298975),(1220,89464680084057715070279716),(1221,1085498367650955437),(1222,139654889193557),(1223,136904768676053),(1226,1148555905367113890),(1228,117660629868630),(1229,1044959372659425413),(1231,116561118240852),(1232,4685981954812271992887),(1233,138552693194805),(1234,3514697),(1237,70126220825229387655159983),(1238,9408839379524156366998),(1239,8264965591174996852832),(1240,12101573072442572193833),(1241,1013428677844263057),(1242,7084401004151520624668),(1243,13614165527149926465544),(1244,139103321096220),(1246,1860056469454905382),(1247,71333560125763489279221905),(1248,116561117970485),(1249,131954281152609),(1250,139652204838965),(1251,12886179937),(1252,116560446799925),(1253,1139538264241643693),(1255,1396185707164516383),(1256,1135044008248049749),(1257,138551351017569),(1258,117661971955765),(1259,999886538451083406),(1260,999917878961578119),(1261,31433842382078812067364872),(1262,1139547060267761749),(1264,1144046262788145329),(1265,140204713033918),(1266,67708037108554362927185950),(1267,93701159931590113707212822),(1268,972895731307806868),(1269,9408924972108614082722),(1270,8523404687681584226503),(1271,10920940906132697063462),(1272,10920981438529343397926),(1273,1139527260400418844),(1274,1062973771169046661),(1275,1720444884228038750),(1276,3137895),(1277,136904701427878),(1278,8892402627796626940069),(1280,1013430327178879174),(1281,972895730301067411),(1282,69521536662592225671708871),(1283,14093884489946423025695),(1285,1117016416471720056),(1287,139102515888156),(1289,71937838568131166416920721),(1290,139104999669869),(1291,1085491219751690447),(1292,8597155632980245651604),(1296,75564874335441879278280861),(1297,111225344864159682557190192),(1298,138552693194873),(1299,16913170553),(1300,139105000104124),(1302,8855473099851636269140),(1303,1044962122310688903),(1304,140203706310846),(1307,132506654916774),(1310,119861063303365),(1311,9335137995815051133109),(1312,5030552625516973389041000359534712),(1313,9408965510005369086171),(1314,70126220906302428157116551),(1315,9408852906269715611798),(1316,9298239956233342033961),(1317,8855391997672062066729),(1319,8855301925678172479529),(1320,9298172442926567202940),(1321,138004548583588),(1322,136350046027841),(1324,65289669037080275546341511),(1325,9408812373322977894601),(1326,9150589481488032718968),(1327,981897982156210240),(1328,1148557007093506210),(1329,1144034165945630846),(1331,6494033123002691993736),(1332,1008926177124515936),(1333,170432825581599),(1335,106115489988671),(1336,9150553421901131186296),(1337,1135026966690889852),(1338,1139542110049312935),(1339,4848070369274782622717381442863238),(1340,869298644079050780),(1341,18858582120),(1342,9298163434072474353694),(1343,9408924972660920287408),(1344,262470492037476332790507159556),(1345,1035947774888738918),(1346,132504305901737),(1347,626465669999504545310672756929),(1348,4464607518978239553577),(1349,12101532530700077023273),(1350,108312969494662),(1351,76170185763930494244798588),(1352,4058752127205888016406),(1353,66525352976425),(1355,981897982156013608),(1356,76171550976138523995766814),(1358,8191286718314182787217),(1359,9408979020801700782242),(1360,1139533865322610728),(1361,8892262985418564313228),(1362,8301967182756440096913),(1364,1148522919883980959),(1365,8892375605650314944687),(1366,981902380337037398),(1367,31435650401713008532815880),(1368,1044962121505898659),(1369,9408884439714182652111),(1370,999917329072046230),(1371,139099160453204),(1373,1085473625820594321),(1374,7748333607848509722282904150597726),(1375,999917878961037335),(1376,9150670547930928717944),(1377,139104395690171),(1378,127006747828393),(1379,9372080983420290474079),(1380,954873077802803209),(1381,12101960436988187844616),(1382,10604478481),(1384,132504910110884),(1385,119688342092277903713206338),(1386,1148539962515513494),(1387,6494042131301458346120),(1388,999917328870326343),(1389,959366236432547868),(1390,116558701961237),(1391,1080983771162443888),(1393,968391031363379333),(1394,846779546430898324),(1395,1720444884026351671),(1396,70126220951332925597876358),(1397,8560262142083443769477),(1399,9408965509455546138830),(1400,9408979020254428250318),(1401,140204712763580),(1402,139654890217658),(1403,130305081458861),(1404,77077544396108144079061134),(1405,139648446742593),(1407,1144046262788169902),(1409,170428664832031),(1410,136904768757973),(1411,936845489248256133),(1413,136352327729249),(1414,1076486768202145926),(1416,1585329197751713865),(1418,163281637924886),(1419,569517707998579934010404946054),(1421,1085469776657326242),(1422,1022421581635739802),(1423,7674638263315883761800),(1424,1085495068713197741),(1425,139104396042404),(1426,129757943226564),(1427,136905037242564),(1428,911199133069215622283706105925),(1429,138555109081141),(1430,972895731307823254),(1432,136905171460193),(1433,1148539963522293935),(1434,7969961830873688367239),(1437,188022327394359),(1439,116561655931045),(1441,9335174030109628235964),(1442,34730280319139297086324912641537187982),(1443,16711876809),(1444,1135013217291386932),(1446,9187523506980572004552),(1447,123159530078239),(1448,1139523968308584512),(1450,544992735355519031),(1451,981897982155915292),(1452,972894631594926228),(1453,67102135271651103913197710),(1454,1148555360108077278),(1456,1148548761964372158),(1457,1148550411231813822),(1458,206716307120201),(1459,959366236768223379),(1460,981889732597473426),(1461,8302007724501015715990),(1462,126454307012705),(1463,71637415024765417651994760),(1464,1148548761964232863),(1465,1148548760756273311),(1466,1148550410023739551),(1468,999917878962077875),(1469,972895731106570390),(1470,1008912431550562358),(1471,136905372664009),(1472,136905372737749),(1474,999886538518151231),(1475,38386973832968079396904980),(1476,227054990114871),(1477,1139542654636695573),(1479,16711999704),(1480,14093884491596093202487),(1482,1017926228882333860),(1483,999917878962176135),(1484,8191327264457945768071),(1485,1121518367436087431),(1487,136904768757975),(1488,1139543212446990500),(1490,8744680027829260558468),(1491,131957436235919),(1492,1540300898059345942),(1494,5071142200200959281524266887250066),(1495,9408970018003512787175),(1496,8781695141208057848015),(1497,16712081624),(1498,27649843304),(1499,1130525566757953671),(1500,8892199942722309013666),(1501,67103352950414751847989380),(1503,972894630990479507),(1504,9150409306713055330424),(1505,1148554810352263394),(1506,70126220906302428560302276),(1507,76775645027646455489609894),(1508,1116978477548609557),(1509,136905372655829),(1510,1121519464799273024),(1511,1071984270166999175),(1514,4685981958661636341798),(1515,1139547611097522389),(1516,423386197419933718),(1517,136905372639433),(1518,4685909891719199383574),(1519,572010484829003831),(1520,544992733207773206),(1522,136904701649111),(1523,8560307180278673342613),(1524,77077212323189069018554518),(1525,1540300898059345975),(1527,139102516674657),(1529,1139547059461750881),(1530,227054990057510),(1531,954875284611965077),(1532,8892375605650314879142),(1534,1139527815927349276),(1535,75264118773201901591314632),(1536,8707908162161353261224),(1537,9408956492908697215096),(1538,1134987379439861881),(1539,1540282755446136851),(1540,954843394345042041),(1541,9150598490336890331256),(1543,1139528367697477686),(1544,1008928926306238620),(1545,9187491977934352736390),(1546,136349911810113),(1547,136352328024184),(1550,9335137979321101549730),(1551,138550679609398),(1552,138551887568968),(1553,9335061424717995352085),(1554,138553498271829),(1555,138551350698048),(1556,123708883837075),(1558,140204444623079),(1559,7121298999747663904913),(1560,1139528366354800704),(1563,1139547060267057217),(1565,1139547059461750880),(1566,623994323909315716578583052420),(1567,574473699433001609407595872390),(1568,954873085387251877),(1569,75566387103578757971460242),(1570,1139533859148005463),(1571,13577744987886713684072),(1572,70126220951324128565051463),(1574,8523220018653901873302),(1575,981897982156275784),(1577,8560226109437797523465),(1578,1139547060267761784),(1579,1148554810351706214),(1581,72241841050086835198615702),(1582,1148557006153965730),(1583,9408979025751449280674),(1584,140204712779966),(1585,109961632350273),(1586,1139534415011627092),(1588,136904700387367),(1589,16711950537),(1590,4848070369274782622717381442863237),(1594,9408979015304142626978),(1595,8855473075661977755750),(1598,127007888842916),(1599,5132024102214232180264296217116804),(1600,5132024102214232180264296217116807),(1602,1139534964834541732),(1603,1139547055703654496),(1605,136350046027805),(1606,89464975227449398050234376),(1607,123708883886237),(1608,126458870415425),(1609,170437120548886),(1610,3837386685926659776553),(1611,105565330874422),(1612,10330568534580795875348),(1613,9408979012004802216095),(1614,628946084029563747881694118054),(1616,1860056471602651191),(1617,68010121088617062100770900),(1618,139103321096257),(1619,1148557007630540963),(1620,139103321120833),(1621,136904701575337),(1622,136349911810065),(1623,136354475212829),(1624,105565197238327),(1625,1121528261563514934),(1626,1040455772629491847),(1627,65894242622850078675615876),(1628,153941627289608),(1629,463918595274367017),(1631,8191250689517163823239),(1633,16912769145),(1635,14362632313),(1636,1148557009174143191),(1640,139104395755683),(1642,132505446981795),(1644,500916415587240220985275169935878724730926),(1645,1035942826683719814),(1650,1116972980930379901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614025 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73c19480eb0495 0x99c028836b073a 0x151c2a4824f04fe 0x5dc4b6851f0032) (w 0x7ee0278545013a 0x17c18c869506fd 0x92e12187ef10fe 0xcbc12582210909)) (q (w 0x77c0c081f90a16 0x257c0fd82df053e 0x14bc27c82b102ee 0xd242a585470a92) (w 0x5a40278545013a 0x7ee2f487f082ef 0x8843f7824b80b2 0x64027854b0a8e))) (q (q (w 0x1e4103425782d2 0x1bf44728260840f 0x986027852f0bee 0x36615a8a9301b1) (w 0x9ac0b780ff0365 0x90c22080d9019a 0x92c130827f05be 0x1c2437e867711ca)) (q (w 0x14bc12780590bee 0x147c1a4854b0a92 0x5a400c842b009e 0x85a06cc25702ee) (w 0x27428f828101ce 0x305207fc04f0a8a 0x36407f826b019a 0x642a3824f02ee)))) (q (q (q (w 0x54c42540d9809e 0x80c0cb8001007a 0x15ec33686570b8e 0xeb4285869d0d42) (w 0x1cfc545816f0042 0x19dc4d286f513e2 0x1c2438387050cc2 0x88402f832f0bee)) (q (w 0x1f8c4508873084e 0x13e4287826d01b2 0x151c2a4852f04ba 0x6421583490a96) (w 0x18aa000c169009e 0xa0400088430d22 0x64215804f0a8e 0x11fc1e0800a8003))) (q (q (w 0x39c087403d93ea 0xd04053850b094a 0xaac13f81b70912 0xf419480ef16ce) (w 0xda41b1841d0bce 0x13e428f80190002 0x13c2a2809d049e 0x1824272810e8003)) (q (w 0x6624484a3094a 0x138c30484a7021d 0x122400c801509c2 0x3bc5b382ab08b2) (w 0x93c20e85e70002 0x3e4367401989f2 0x18441e0877c807b 0x29e0c289f504d6))))) (q (q (q (q (w 0x9fc1ed86290e59 0x3dc0d184590a5a 0x29e06780a681b3 0x36405380190079) (w 0x93c27c841d0bce 0x66000804f0a8a 0xf60c082d304d5 0x77c454819f0fd1)) (q (w 0x13c2a2809d049e 0x54c39140a78002 0x16bc5b940d982b2 0x142c0878a3d060e) (w 0x9ac30481f905a2 0x12240538181007a 0x3241278b670556 0x2bd2073c4f9129a))) (q (q (w 0x321400a40f98546 0x246c2d980f90bfe 0x9f4296809d03be 0x13c2a280e70002) (w 0x99427c894d0546 0x7ac0fb809081f3 0x22c003806f01f2 0x427c827d0a5a)) (q (w 0x3ac1408147001a 0x13c2a4854b01ce 0x126c27a82068117 0x60450c8473092e) (w 0x93c0a3808b04d6 0x108400c85470a8a 0x152c073806f01d6 0x1c0278549001a)))) (q (q (q (w 0x246a045c0c90502 0x3c442a40e78c0a 0x504035877b0346 0x9ac0fc89b513ea) (w 0x93c27c81cd0302 0x13c2a288410116 0x18241d285bc81f3 0x3fc301876481ff)) (q (w 0x27d419381a30a5a 0x9ac16881f903b6 0x13e40e681d10302 0x13c2a2809d049e) (w 0x1e0207fc08b0002 0x2bd42f3410f8292 0x51a0b4c4f9049e 0x11cc24d80f10046))) (q (q (w 0xf7c0c28a190746 0x2bfc135827f073a 0xa8c15482450b7a 0x14b4073816903ae) (w 0x2742a585470a92 0x64000804f0a8a 0x13e412785e70116 0xa8c3a0826a81cf)) (q (w 0x39c28e81a31152 0x4027854501fe 0x13e412785e70116 0x16cc2518aac81cf) (w 0xf402c88a903be 0x27407385ff0c02 0x64000804f0a8a 0x39e27c824f0bce)))))) (q (q (q (q (q (w 0x77c64285b30e51 0x180401e82971152 0x27412784f90bfe 0x6445080010a8a) (w 0xe6a0b4c04f0a8e 0x5241d08791039e 0x77c28e85b10c12 0x1514000809d1152)) (q (w 0xe6a0bbc04f0a8e 0x61410b88670346 0x3fc0bb82a304d6 0x151c073884302d2) (w 0x93c2f3808b009e 0x12943be40e789f2 0x321441240ff85b6 0x99428580ff09da))) (q (q (w 0x3fe20f8a3d013a 0x5a62f4869b1145 0x23940b487d1106d 0x1e020b4c5f70dfa) (w 0x1dd43bd878f1312 0x17dc384867702d2 0x3c400882170946 0x5bc0c280350656)) (q (w 0x16c42d980ff04d6 0x13e445480a703be 0x152c2a4852f049e 0x40278545013a) (w 0x107c04580190856 0x17a43c940ff81ce 0x65e3c2805902ef 0x5240dbcc310c55)))) (q (q (q (w 0x13c10b8019032e 0x9ac15f8c1483b7 0x13c2a3824f09d6 0x22c02785471086) (w 0x54c3b641eb81fe 0x9ac15f85e903ef 0x1e3444f41f980b2 0x62431581f90fc6)) (q (w 0x107c1ce84ed04fe 0x6141e2803700aa 0x1c2433b80190a96 0x172c19589f50bee) (w 0x274073808b049e 0x14bc1a084f90a8a 0x4641c44203809e 0x1d54195810113ea))) (q (q (w 0x216c42985cb01aa 0x75c0ed85bd05fa 0x151404e824f03a2 0x14b4073839d0116) (w 0x20cc02f800109f2 0x13c2a587d90a92 0x3e42de42078502 0x1c4410380ff039a)) (q (w 0x2d9438486ff0cc2 0x30c44198841108a 0x6402785450a92 0x13e42968281073a) (w 0x6045ca40f98002 0xbfc2e581da840f 0x93c0d1852d0b7a 0x40278545013a))))) (q (q (q (q (w 0x81c07f81d7073a 0x90e14084f90682 0x1a4a125c2210b8d 0x80c13e80f903f2) (w 0x9ac0f582fd057e 0x90c195818503b6 0x93c14080e701fe 0x640278545013a)) (q (w 0x13e41a082070116 0x172c1338bac81cf 0x75c2de860505fe 0x1a3207cc09d049e) (w 0x9a428583b7078a 0x3c402180490502 0x3e448d80a713c2 0x3341cf81a30a5a))) (q (q (w 0x151404e80e7019e 0xe740458001009e 0x13e41a082070742 0x3e60db884281cf) (w 0x6de00882cd0e59 0xfb40a987a51165 0x1fcc46a88830caa 0x76e2fb87050dea)) (q (w 0x17dc37e87170c42 0x22bc24d876a83d7 0x7ac0fcc15d02a6 0xa0407c81b70b5e) (w 0x152c297824f05be 0x14b42cb80e70a8a 0x6400084f90346 0x3e602785490a8e)))) (q (q (q (w 0x76c0f582e5032d 0x1d220cbc59714aa 0x65a0dbc1530292 0x14b42a585450a5e) (w 0x151c00c800109f2 0x3e42e5804f0a92 0x211a0cbc24f0346 0x210c618877b02d2)) (q (w 0x151c00c852f032e 0x3e414085cb009e 0xb340084019849e 0x14b400c80f98b5e) (w 0x93c07380010346 0xb0407f401989f2 0x73c140826b0b22 0x1c0c067818513ea))) (q (q (w 0x93c27c80e70032 0x22c02785470a8a 0x22e2f5888e8033 0x39e02785450032) (w 0x3fe15f82d1014d 0x22020b4c019144d 0x17ac3f041978bd2 0x1e0407a8872839f)) (q (w 0x354080814900be 0x76e2fb87090cc2 0x31606280cb0e05 0x2b40c085dd048d) (w 0x93c07f810504d6 0x2b60278545013a 0x85a0f5c6491121 0x5a400c81eb015a))))))) (q (q (q (q (q (q (w 0x2b602782810a8e 0x1c0c0d1839b12f5 0x151c2a281850302 0x305a0f5c281009e) (w 0x2b40f5826b01fe 0x13c2a38169049e 0x282c45740ad8502 0x305c4af85b302ba)) (q (w 0x13e4135827d0a5a 0x1514000809d049e 0x151c0b482811086 0x295207fc0ad009e) (w 0x2b407f81851782 0x151c0b482811086 0xbc28540ad809e 0x1242e380930af6))) (q (q (w 0x14b406285970086 0x6241f1816f0ed6 0x1e5c39f81530e86 0x1aa437a805d13de) (w 0x354080865d0ce6 0x17c468822109f2 0x126057887f0fde 0xe7404b8347047d)) (q (w 0xe6c2de8aff00ea 0x68c03d852d10aa 0x1dac62680cb018a 0x5240a987430f22) (w 0x210c056804902b2 0x14bc12784f902d2 0x152c2a385450a92 0xa0400c8001009e)))) (q (q (q (w 0x1dac0ae8c868093 0x124140884302a6 0x77a056c04f0a8e 0x43428585911246) (w 0x9ac062803304f6 0x9f429685b312da 0x3d4381818509da 0x93c27c843101ee)) (q (w 0x40278545013a 0xe456440338092 0x198406a81db0202 0x251207fc5f70e12) (w 0x1d7c110841b05aa 0xe405d889f10e6 0x5744f940bb815e 0x3fc05d816982a6))) (q (q (w 0x17dc3848677049e 0x1f8401c87e28177 0x2ee61880bb01ff 0x15142a4852f0066) (w 0xa0400c804f0a96 0x2ea019c0ad0092 0x1524297803301de 0x64027854b0a8a)) (q (w 0xce05680490502 0x2ee61885eb02d1 0x29c00a83bb040d 0x116423a8601099e) (w 0x10c42128a030bce 0xa0405680330176 0x15242a380010032 0x13e41278049009e))))) (q (q (q (q (w 0x14b4396827e82d3 0x10c427687030346 0xa0405680330176 0x13c2a280010032) (w 0x5a427c824f0092 0x5c60c0817083b7 0x1884423824b11a9 0xb7c30c857b039e)) (q (w 0x14742d9827f12da 0x177404e824f0b2e 0x1bd437e871708b2 0x76c26785f70e0a) (w 0xa0402480330176 0x14bc00085450032 0x7ae056804f0a96 0x6c4101c21f149d))) (q (q (w 0xff404a42078e6e 0x56439542178102 0x43410b82070fb2 0x3140158025055e) (w 0x9ac13c80a7048a 0x1c0c30c81850b22 0x6240cf81a312da 0x1c2433b81eb0a5a)) (q (w 0x133c22c85dd0bee 0xcc05d8431013a 0x400c8281015a 0x14bc2a485450a96) (w 0x13e41278049009e 0x9aa015c1db02d2 0x1c0c2558185018a 0x14b40cf81a312da)))) (q (q (q (w 0xe7401584750cf6 0x2ec218809d03b6 0x6414080ad0066 0x15242a285470002) (w 0x13e41278049009e 0x18b413f402b82d2 0x13b438181a30a5a 0xcc05d843109c2)) (q (w 0x400c8281015a 0x93c024804f0a8a 0x29e015816909f2 0xbfc27680d30079) (w 0x11d448c87a90942 0x5a401580a708ae 0x2b401980bb0862 0x400c82810092))) (q (q (w 0x15242a28547013a 0x627c824f009e 0x228a00cca3d0a09 0x17c4440402b8be2) (w 0x1262f888d28067 0x2282027c5ef11a5 0x2282053c8910602 0x2242056c8910072)) (q (w 0x124c06840bb8be6 0xfc2062c41f0872 0x13e451e8019174a 0xefc59341698a8e) (w 0x75c304419f878a 0x93c14d41a38c72 0xcec2e441db84fe 0x1ec460e8a3e83d7)))))) (q (q (q (q (q (w 0x16401c80b30592 0x85c6548834842f 0x2c8a10bc0590072 0x87e2c2892b167e) (w 0x1f1a11fc547070d 0x330a121c16b19aa 0x186c4928cc7194e 0x141a122c5eb05f2)) (q (w 0x5b40b385850ab6 0x1ca20b5c16b0f8e 0x4ea0b6c48b092e 0x315c04e4247820e) (w 0x95e3e6809c8497 0xc02130ccd10139 0x37463b42658bd6 0x99e24c8c6481bb))) (q (q (w 0xf3a13cc4d30c45 0x108c0cd42978a8a 0xa6e2a783ee8337 0x15b214fc41d0641) (w 0x139c5f442a389c2 0x29629d80a48553 0x382155c3d31689 0xe940a240e18a82)) (q (w 0x1760d4805c828b 0xad644085371179 0xb363f8853f11a5 0x203a169c5311179) (w 0xb4c46942db8182 0xb0e19c82c285a7 0x149a172c6031485 0x8162ed8995040a)))) (q (q (q (w 0xbfe440853d11a5 0x1fc2180c00b0e05 0x1f82181c8810a86 0x2b92190c8890a72) (w 0xa8624581110542 0xda62c28a531451 0x1ef40088367052d 0xe4610429789f2)) (q (w 0xe262688b96870f 0x1bda1c6c559173d 0x164444439b876a 0xdb40ea43ad8072) (w 0x1643f041d5976e 0x15945cf43b78fe2 0x22f40c889f0877f 0xe345c788d31492))) (q (q (w 0xa8c27b43c588c6 0x122c1e9ca73079f 0xfbe2688463092e 0x2e3c2c585dd03a9) (w 0x75663584d108c6 0xf4a213cc6b1101 0xf4e2688463091e 0xf4e1e983ef095d)) (q (w 0x7561e983a503a9 0x7541e9c3b509ed 0x7da0eac46309a2 0xa4c42283ef8936) (w 0xa4440789a30fe2 0x127c3b644418fe2 0x133426b815314e6 0x2c9a227c1490f26))))) (q (q (q (q (w 0x32ec45e83bb0782 0x1462444778882 0x259c197834711ce 0x1ec0d08978890b) (w 0x1d1457480a913f6 0x25fc59d81590692 0x151c27c831304da 0x122434482708913)) (q (w 0x1e4c07182e30c36 0x6a465d88bd0292 0x2652227c44f0882 0x150424244898b62) (w 0x151c26288d308ee 0x17c45e875709f2 0x10ec22081a91976 0x113c46d837104da))) (q (q (w 0x644386444f8856 0x2a462d44778a6a 0x113c1c688a2890b 0xfbc4498c6b1102) (w 0x61414a44cd91a6 0x2f52199c33307e2 0xcbc19988bd0322 0x134c22b834906fe)) (q (w 0x1f3c06a80db0f26 0x17c189826d0352 0x13342a082e308c6 0x75446d89a50882) (w 0x31ac440844f1146 0x9d2275c3ef1126 0x27ea276c9f10d06 0x64445e83331596)))) (q (q (q (w 0x1e4c26984ed0312 0x8842a084eb0292 0x6a43e789a5099a 0x118c02f831304da) (w 0x228c0ea88db05c6 0x224c6358881089e 0x228a199c44107de 0x31ac440844f17ca)) (q (w 0x1a243a383ef1126 0x75446d82e30666 0x31ac440844f1146 0x75622083ef1126) (w 0x134c37b839b05e9 0x35406d84fb0f26 0xcce24b8a7285eb 0xf1444989b30c4e))) (q (q (w 0x1a24339865f0f16 0x203c17a82730d0e 0x32ec4518463051e 0x143c0ea884506e2) (w 0xbd621384410322 0xbd617a8b8f1179 0x224c2f9828f01f9 0x75442282f508d2)) (q (w 0x3f614280fc83ab 0x75441583ef0c75 0x224c2f980fc85eb 0x3f60ea882b05ea) (w 0xa620eac345053d 0x9ac285855b0a42 0x17942f084e911d2 0x1ae436888ff030a)))))))) (q (q (q (q (q (q (q (w 0xa7e19d83790f9e 0xb4c2b18c950fe1 0x119c28787190732 0x224c2458a510676) (w 0xbd607e88d70bd6 0xa7c1e2c5ed101d 0xbd4023836f073a 0x224c233826d0a1e)) (q (w 0x228c07e88d70bd6 0x6445f0429f8692 0xe3c29785630fe2 0xa7c19d848b14a2) (w 0x235c2f5889308ce 0xa7e45180e301fa 0x1eaa17ac15b0e89 0x574458442781fa))) (q (q (w 0x27444224427884e 0x30f2213c265084e 0x584574839d000a 0x12dc36c444189f2) (w 0xa24415444f81c6 0x12e62d184b8899b 0x13ae30184df0c65 0x4921e1c3c3012d)) (q (w 0x42e04788310216 0x124c0c4804b14e5 0x12dc0aa876d17b2 0x22c40ba80e311b6) (w 0x119c1c5882b1146 0x3245df80010fba 0x31f403386b9030e 0xcec14d82c303d6)))) (q (q (q (w 0x14e445e82cd0606 0x94c1bd429b8fe2 0x13e419f86b908fe 0x5543b6447f883e) (w 0xe4c1ac8a730926 0xcec161829b05c2 0x22f42a1852f0856 0xb3418184110a72)) (q (w 0x22c214dca250fe2 0xa6c3a2840d02b6 0x1602170c2cd0606 0x77c53982550c0e) (w 0x13e43e78aab0f76 0xbd20f5c2c303d6 0x2f1453942558536 0x954458848b08ce))) (q (q (w 0x224c19d82c305c2 0xc0c166852f084e 0x9563f88539117a 0x13e448e81eb0151) (w 0x14bc14dca2506ba 0x14e445e82551146 0x95618182cd0fe2 0x170407381eb085d)) (q (w 0xe4c02a860c81cf 0x12e02583f70312 0x122c4588ca11769 0x5bc071804b14e6) (w 0x224c63e833b0586 0x20ac14d88a3084e 0x1fc40ba88db01ce 0x11fc1e2404b84aa))))) (q (q (q (q (w 0x109c44982c314e6 0xd741ac83611146 0xf044b3404b8096 0x224c19d80e78a0a) (w 0x13e41ae88a3084e 0x2dbc28241eb8096 0x184574429b8672 0x119c45883f30e8a)) (q (w 0x259c31e857b0536 0x31f419d816f0a0a 0xf1400085eb1126 0x13e402588d303d6) (w 0x237a025c2550fe2 0x7ae46d8793158e 0x6240c888511179 0xb0e5798c108537))) (q (q (w 0x12fa166c5ef084d 0x1af43fb42e18322 0x63e24d85f5031e 0x5bc4fd8acb07e1) (w 0x19c40d8873f0312 0x110a181c05f12c2 0x8e40f8418f831e 0x63c2c6880283e3)) (q (w 0x20bc01384e8831f 0xc0c37940278bc2 0x2cc42cb865506c3 0xf062a0822107da) (w 0x25021e2c5431515 0xbc0fe43f380ea 0x110e20888dc83fb 0x63e0c784831019)))) (q (q (q (w 0x64a23fcbf50df9 0x181c157419387b2 0x120e2f5888487b3 0x202228dc5ef1109) (w 0x317440b451d845a 0xae615c818e8a3f 0x63a290c28d031d 0x17c40c745238592)) (q (w 0x14ce17182e08a5b 0x12a29bc0c9151d 0x554458404b8a92 0xbd617a88b08a9f) (w 0x22f42b2c19117e9 0x22043ee804b1146 0x15b637e87f100be 0xd543d7801b0005))) (q (q (w 0x6e33b86510322 0x236c155808115f1 0x12c40c488310302 0x2884135843d14e6) (w 0x11f42528c070f5e 0x10e400185dd0bca 0xd241a8832f003e 0x220423989b10ff6)) (q (w 0x1b1400d88bd0096 0x1f3c434842b0876 0x234c17a8a790bea 0x239438486610ca2) (w 0x1c1c36d89a50dfa 0x9742b6814b0f26 0x22c43f882550bee 0xe41f876d019a)))))) (q (q (q (q (q (w 0x30ba00dc3d112e1 0x29cc2588081048e 0xfb4252849309e2 0xc45187dd1102) (w 0x29e43e7814b0f26 0x234c17a876d019a 0x9542fb87070db6 0x8940e540039162)) (q (w 0xbd455d8002803f 0x241c0f5400394f2 0x2c82025c7cf05f2 0x228a0e5c4f90a8a) (w 0xf8c1e683eb156a 0x4b40978a7302e6 0x49424984a50262 0x236c0ad874500ea))) (q (q (w 0x12c0a5879305f6 0x1bf438387170db6 0x1f3c45880030bee 0x33453c8255107e) (w 0xe3b6849b0eda 0x32ec440829f0a9d 0x5043c9404b9146 0x10c49d412f8006)) (q (w 0xa8407d8181030a 0xe74552813b0146 0x28e04083fd09ae 0x6040e586eb0a15) (w 0x28c18d8907012e 0x13dc21a843309f2 0x1f3c26b83fd0102 0x22f4097811304da)))) (q (q (q (w 0x1d143f8883f0096 0xc7a025c00302a2 0x18ca051c2c5046a 0x122c19940fb8c06) (w 0xba414e404b8096 0xc025854e8263 0x5ce269864e8097 0x3cc35c853703a9)) (q (w 0x12c2a7817301da 0x235a001c003025e 0x4ea001c003051e 0x91a025caa909ce) (w 0x4be4188235120e 0xb320b9c001031d 0x109c44941d58072 0xa3c0c741eb9146))) (q (q (w 0xa7626d82dc844b 0x11ac14fc5f3111d 0xa86112887d168e 0x247a155c5f103d5) (w 0x2a7c04689e30b9a 0x1d7416782aa85eb 0x56c39c433382aa 0x38c32082df1576)) (q (w 0xcce4428333096e 0xccc44a82f50555 0xa242f987b11036 0x16fc11282a117b6) (w 0x162415942f58542 0xace18d890705ee 0x313a199c5f10449 0x128c2e885d907a2))))) (q (q (q (q (w 0x156411685850922 0xd563d6838710e2 0x263c1c3c5f310e1 0x2b4a1f5c35510e6) (w 0x15641f540df81be 0x89417a83331102 0x17cc11242f58542 0x11f62f9888687d7)) (q (w 0x30922a7c46d16fd 0x11ac44b88870072 0xbd42a78bb308ca 0xd54019454f8542) (w 0xd5611282a10a9e 0xa841aa838d10e5 0xa8617a854f10ea 0x1f8217ac8ef14d5))) (q (q (w 0x17bc44343558be6 0x15b62f781ea8a9f 0x123445a849d15bd 0x16401c888e8b03) (w 0x1636150864a8b17 0x23442c5c58b0141 0x160405045c98542 0x234443e85c9113e)) (q (w 0x162c44f40a18542 0xd6e1ad838e8b03 0x1606150858111a1 0x17a456f84a311a5) (w 0x1c0c490847b09c6 0x22c0c78ae30ee2 0x234443e858d0b02 0x1174045458b8542)))) (q (q (q (w 0xa84468887d0b16 0x52c3c7408b8b02 0x22e05088ad0116 0x63a050c281031d) (w 0xa0614085818bda 0xf7609c83dd0269 0x3be07b80ef0e05 0x1d7207bc5e903d5)) (q (w 0x17a4539458b8bd6 0x17262f588888b1b 0x22c22e5c5eb110d 0x941d145cd8bd2) (w 0xeb61d688988bff 0x63a303cc45112d 0xd042ca46098cea 0x151c27c83f10a0e))) (q (q (w 0x184e148852c8c1b 0x288a311c1870c19 0xf043eb436186c2 0x2cc5eb88270522) (w 0x189e5c7845f103a 0x2cc313828f1025 0x189e5c7845f103a 0x131c0eb825b0861)) (q (w 0x1457489ed0c72 0x303c27c8c7f000e 0x16f40e68c008c53 0x13e4314839d0b1e) (w 0x131c24a8c108c53 0x317463a881715e6 0x18a2263c7a10eae 0xa4c14784c7043e))))))) (q (q (q (q (q (q (w 0x151c27c81bd09de 0x131e5c788190c4e 0x206c314c5f3031d 0x209a31dc8190c4e) (w 0x1f5c10f88130782 0x189c263863b0522 0x119460744c79032 0x118c607462788d6)) (q (w 0x189c263881f08d2 0x206c60f84c7971e 0x189e5c7881f08d2 0x300231dc0530bad) (w 0x16541a38507030a 0x6841b5839d12ce 0x16842938525039a 0x14409e41a189f2))) (q (q (w 0x131e263860880a3 0x131c1478c970c4d 0x150459487fa898f 0x13e40de859707da) (w 0x429641bd8a8e 0x10561e884148c13 0x18a2313c0b313a9 0x2112314c8350002)) (q (w 0x14b600080b30a5a 0x25840dec6f50379 0x6f2320c71b0e3a 0x137c08441bd8d52) (w 0x57431484c68213 0x131c2968837131e 0x21c226fc15d0a8e 0x1f8444787390d4e)))) (q (q (q (w 0x137c14484c68a5b 0x18a60a4878689bf 0x11f2321c3430015 0x2e3c324c46308be) (w 0x131c26f8001031e 0x19562f788348c97 0x182432bc0fd1161 0x199626580fa8c13)) (q (w 0x182626384df0c11 0x19b644b846913a9 0x19b2338c039112d 0x192c5c786090166) (w 0x131c26f8001031e 0x137e2f88656898f 0x1d7a1dcc3b90829 0x116220ac75d0072))) (q (q (w 0x2a304c36309c6 0x2182325c49f091e 0x213a336c4950952 0x229233ac75d0196) (w 0xe74640467b83aa 0x13e431c85bd15d2 0x1a365f2867a8d07 0x1a4e45983c111a9)) (q (w 0x169c4af8b431319 0x220c21587d30d26 0x1a342f9818f047e 0x8fe2f9818f0eb2) (w 0x17cc349c291031d 0x22cc335823f0fe6 0x8fe33d888d0d1a 0x19ae12980c904d5))))) (q (q (q (q (w 0x8fc44a8433171d 0xd611f803507e2 0x297a11fcbaf0c6d 0x124c3ab867b894a) (w 0x10ec23789c7006a 0x754485468d89de 0x32ac2fa868d06e2 0x16bc273823e8d1b)) (q (w 0xa4c0ae868c847f 0x1a5638b83b28d1b 0x136c21882a5102d 0x180412c837a854b) (w 0x9b427a863a84b3 0x2e3c2a384f9098e 0x13d633888868863 0x195a338c5af16c1))) (q (q (w 0x221c01c86998bde 0x16bc5a8469b912e 0xe840b4469f92ca 0xa3c05940f981f2) (w 0x1a8606a8b7a82d3 0x9b43ab85b30d05 0xa52341c547098e 0x194c1f846af84ba)) (q (w 0x1af65178a448ca7 0xc2603f83090275 0xc24092807510a5 0x1b2e2f787828d8b) (w 0x27842de8215012d 0x1b660058cb68d9f 0x105a386c9131071 0xe3c1ca83b500c2)))) (q (q (q (w 0x169451e8296882f 0x1d7c0a988368e23 0x24c0f680788e3b 0x4418040798132) (w 0xc0625885aa83db 0x127c614848f03d9 0x1cde00a81ec8e57 0x13e40d08c6d1879)) (q (w 0x61432183f08e83 0x1d1e0ae88748c87 0x67c36747559066 0x67e27c895303da) (w 0x1b1c13a8c691675 0xecc390871b0ca2 0x7b626380e305c6 0x195213ac51b0c4a))) (q (q (w 0x169413a871d03da 0x11bc5e180350b2e 0x195c21884f9171e 0x9d65c7846f043e) (w 0x10c62a384f90ca5 0xdec24481a30881 0x10a4218818104c6 0x3455887410742)) (q (w 0x151c27c829114ee 0x310a0d1c4c704da 0x2c9c131848d0c22 0x68c24e834707e2) (w 0x9b453b800d000a 0xa442a384f9098e 0x2ac09d81468347 0x1284308807906f6)))))) (q (q (q (q (q (w 0x20d401c88368157 0x94c0558b26828f 0x1274381806f068e 0x1684293820d0416) (w 0x2f3c60983d5079a 0x68c0d0856f09f2 0x151c1488b8f08de 0x2ae0c784c704da)) (q (w 0x227c43986a70e75 0xa404a852d0072 0xfc42bd832f005e 0xf3405581850a0e) (w 0x14c07f8c13041a 0x15bc5e785a10a4e 0x9b414881a30342 0x151c27c818f098e))) (q (q (w 0x14e13a8b8f08de 0x2e3c23682cd110d 0x14c236889709ea 0x118c2a74053971e) (w 0x141a04ac657171e 0x13e40c78b271882 0x8344f240ab8a8e 0x112c22481490416)) (q (w 0x165c2b785270b42 0x1bcc055857b0b8e 0x22b42a082210606 0x20e43f28095043e) (w 0x118c232829110ea 0x9b427c854700a6 0x14e5c7818f098e 0x24e204ac5af0d55)))) (q (q (q (w 0x18ec5e7852507fe 0x1cf42a6826d09f2 0x11a4263883902b2 0x7b2055cb8f00a6) (w 0x30b401a80ab0b2e 0x11a422f88971072 0x11a44568b8f00a6 0x187a055cb8f00a6)) (q (w 0x3fe5c7805308d2 0x1cfc0d0c3151629 0x8842a084c701c6 0x7b62528a688347) (w 0x14a429383d70926 0x178c0d089f10312 0xac40d1816f04d6 0x1d8406682210bf2))) (q (q (w 0x20e414887e502a6 0x38c055846b10ea 0x11a4263845f112e 0x6860c78053171e) (w 0x124c1eb843114d1 0x68e2f186670a52 0x68c13582d10c19 0x1cfc4f8816f0312)) (q (w 0x88443a85410b82 0x68e06682910fca 0xd4249823f03d9 0x1a5c18c82df05c6) (w 0x1d840d081a30ce6 0x1f94496822102a6 0x2ac07f82910bf2 0x14c234846b1072))))) (q (q (q (q (w 0xa3c5c7818f098e 0x124c33d4053831e 0x268401a40ab847e 0x10ec23784c70156) (w 0x1dec1b884ef171e 0x894029815d0296 0x8940ae88410a8e 0x124c38840ab80a6)) (q (w 0x153427c8b3114ee 0x11bc263826d0156 0x2e3c1b884ef0876 0xf62055c69300a6) (w 0x77c20f8251055a 0x29dc2d3871112be 0x1ed427c81cb1662 0x63c263826d08be))) (q (q (w 0x3fe2a68053171e 0x1bbc00883bb052d 0x72c0ef825112ae 0x11bc59885a7031e) (w 0xdc402984ef171e 0xdc405580ff09f2 0xca415685788343 0x68457484450896)) (q (w 0x77c12889570c86 0x13e42a684c704da 0x11bc377818f0396 0x13bc5c780ab01fe) (w 0x14c59885a706e2 0x23841a383f08343 0x15340d0800902ce 0x3fe1b880ab01fe)))) (q (q (q (w 0xd820b3c15d00a5 0x14c59885970a82 0x67c4f684848343 0x12540d082230e62) (w 0x165c503877b10c6 0x13e42a38b310c82 0x59c3ec884100be 0x2e3c0c784a708de)) (q (w 0x131c136837109de 0x67e02982250c36 0x211441b845f0ca9 0x57411281a1971e) (w 0x2ac07f819f00a6 0x12545798a9681ff 0x17bc3f8809505aa 0x63c3f1845f0fc2))) (q (q (w 0x125456f419f971e 0x117c447804f15e6 0x16c44af83c1113e 0x63c0cf8b310eae) (w 0x92c0558053171e 0x67e28780ff006a 0x2d4411280ab0342 0xd4112819f0eae)) (q (w 0x153425c40ab81fe 0x14c07f80350156 0x2cc402940ab8d26 0x124c252873681ff) (w 0x68607f85af033f 0x59c41a869f184d 0x2ac112862d0342 0x2a409b416781fe))))))))) (q (q (q (q (q (q (q (q (w 0x18e415383df07b6 0x59c187830d0e5a 0x2ac07f821309f2 0x131c13682250d26) (w 0x3fe61680a98a8e 0x255c52f83bb0f79 0x2cc4377830d04a2 0x574435883709f2)) (q (w 0x9b416f8053031e 0x2a407f8035098e 0x1b62054c2250156 0x2a44e340ab8022) (w 0x271a054c053044a 0x119444040ff844a 0x574485416783d6 0x2e3c2fa85ef0343))) (q (q (w 0x63c14780530152 0x63c14788328347 0x11ac22f887283db 0x21c423288848417) (w 0x8943aa420b8416 0x1194054805309de 0xa3c4cc420d971e 0x59c01c818f041a)) (q (w 0x14c05481a30856 0x11ac440420d971e 0x242a111c8930427 0x82c111815d02d2) (w 0x14c5c785f5041a 0x59a029c1a30152 0x17cc10540a98426 0x59e029825d003a)))) (q (q (q (w 0x189a003c00704b5 0x6920b4c05304ba 0x16cc4fd81b5122a 0xfc4556859107ae) (w 0x10cc24884a3164e 0x225c59884c704da 0x97400e816908d2 0x12a439b416980a6)) (q (w 0x5744e041a3892a 0x117c0298293036b 0x32c4263420b82d2 0xdea106c05304ba) (w 0x163c3088c7f000e 0x5840e684451802 0x974263826d0b7a 0x117c0b3837100a6))) (q (q (w 0x1e2a384f902d2 0x17f462f8c750585 0x68c105820d000e 0x121c0b4845f08c6) (w 0xdc410f40079662 0x82e0b4845f02ce 0x117c105800708f9 0x1e029816908c6)) (q (w 0x163c2de82a50e6d 0x131c1368c010b42 0x151c27c805304ba 0x11f2106c1d703a2) (w 0x14c15285bd1662 0x75c27c845f08c6 0x75e0b4820b000e 0x5f4193842504b1))))) (q (q (q (q (w 0x1cdc2c78431164e 0x1c106819d03ae 0x1e105848702d2 0x1a0c14981b508f9) (w 0x13e423189ed0a4a 0x82c0b383710a8e 0x1c029825d08be 0x197c080400782d2)) (q (w 0x128c39b41678d12 0x26cc13341698922 0x1c843288a6a82fb 0x1e0038b8e833b) (w 0x1cda0ebc5f300a5 0x17c4054420b8802 0x1c0298371171e 0x83615088328153))) (q (q (w 0x2e3a109c5f100a5 0x75c449421f88be 0x14c2f88007043e 0x75e02980070056) (w 0x27ec5e383d701f1 0x188c0e8825b039a 0x14c12e8007000a 0x2a42a38a77001a)) (q (w 0x9b427c81d70876 0x6f434340f9898e 0x17c07c818904e6 0x170426380e30352) (w 0x10ec0f580a91102 0x84c32b8b3103ae 0xa4c42240f9800e 0x3e43f8868d17ba)))) (q (q (q (w 0x195c0eb84c701c6 0x250a07cc0070426 0x12e4346829505f6 0x14c12e826d0c36) (w 0x153432b81d7098e 0x6f600380f911a6 0x129403a8aa314e5 0x25ac55d8493120e)) (q (w 0x56c3a282410ad2 0x2e1c05c876d1286 0x2f7442282930fe2 0x7ac46981bd006a) (w 0x14c32b87cf1102 0x38c21d80a9000e 0x17c407c84c703ae 0x1b24577400780a6))) (q (q (w 0x18cc2cf8634806b 0x16da029c4d108c6 0x12ba054c4d1079e 0x3e616e8aef073a) (w 0x114a0dec5ef1111 0x1ada0e6c42501da 0x2c1a0ebc0ed01e6 0xb1c0c7421383e2)) (q (w 0x88e2f787f0843f 0x63c1aa84990285 0x28142d54143851e 0xdba11fc463000e) (w 0xccc3f842498492 0x1c26582dc8497 0x96e26883ce84b3 0x2a82131c97d13ed)))))) (q (q (q (q (q (w 0xfac3f0824b0286 0x9441778a208287 0x674503424b858e 0x238c1eb8964833b) (w 0x17a43f7427589c2 0x17ac3f7428f8286 0x139407689768523 0x17ac1db429585f6)) (q (w 0xa962738a9c852f 0x1fc2153c5dd0871 0x1f92158c28f0932 0x1d3c15882c382aa) (w 0xa3e14787f1094e 0xac604c8b0700dd 0x1b0c048804719b5 0x1bf2163c19300ea))) (q (q (w 0x12640fd42cd8d2a 0x336066818e83f7 0x256216ec4e50d81 0xa140c743038286) (w 0xe9426d82f2850b 0x94e129818e85e7 0x13dc18f8c47111d 0xb7c30e8607042e)) (q (w 0x10fc1388ba90962 0xdc42fa847101c6 0x1c2432885eb0876 0x1c1437a86fd11ca) (w 0x16421782c90bee 0x19b41338c10861b 0x247c63088170b1e 0xb24186889518ba)))) (q (q (q (w 0x17ac02c87b1085e 0xc3e1468580861b 0x1641868001181d 0xb2421740018876) (w 0x3074438431580b2 0xc6400080b28633 0xc542f580590f62 0x64423f85f68003)) (q (w 0x181c3d8851c862b 0x10ec2fb86fd1942 0xa3421743198072 0xc64447895d052e) (w 0xe444480e30c16 0xecc288847e852f 0x1bf438b8297028e 0x222421d85f716aa))) (q (q (w 0xb042c042978072 0x181c4048b1b1586 0x51a18cc43b02be 0xc844478319061e) (w 0x10ec44482970a62 0x1f8214bc0390f62 0xb241468c1d100e 0xa5c05980390f62)) (q (w 0x2fac6528606851b 0xb8c138868912fe 0x38c21d828d028e 0x240c37e428d8072) (w 0x180450a430f8bee 0x26ac2cb81df0b8e 0x218410c83590a4a 0xb7c303848d063e))))) (q (q (q (q (w 0x2e2465083731396 0x1bf43d8854909f2 0xb242fb87050dea 0xa3401c830f1862) (w 0x2ce14b80b30876 0x30c40598001111d 0x10ec14b828d061e 0x127c43040018072)) (q (w 0xa362048ca28167 0x63a14bc1131371 0x5fc0c742c985a2 0xb16162818e82ff) (w 0x63a135c26b031d 0x3240c740cb8196 0x33e067818e8193 0x63a134c269031d))) (q (q (w 0x93c0c742838506 0x946128818e849f 0x63a15fc2bf031d 0x5ec0c742c18582) (w 0x6060c0818e82f7 0x61a0c2c185031d 0xb540c7418784ba 0xb564af818e85a3)) (q (w 0x63a187c96d031d 0x10640c7431990c6 0x806100818e8643 0x63a199c8ff031d) (w 0x29d40c7435594f2 0xd8656d818e86b3 0x20ba1b7c79b031d 0x2b8c0c7437384ba)))) (q (q (q (w 0xe86436818e86f7 0x63a1d9c6d1031d 0x2b140c743b796fa 0xf3e429818e8783) (w 0x63a1eccc9b031d 0xcfc0c7430b8616 0x7612e801c867f 0x63a1efc437031d)) (q (w 0x27d40c74145828a 0xde61bc818e87d7 0xb6a016c25d0059 0x1e9c0c742db84ba) (w 0xf601e818e87e3 0x342062c25d0189 0x5c40c740d184ba 0x9e12e802682e3))) (q (q (w 0x63a051c0a3031d 0x14dc0c744018cd6 0x10a633a818e8833 0x63a12ec25d0efd) (w 0x72c0c740038006 0x10be362818e8397 0x22220c7c24b031d 0x42a125c891000e)) (q (w 0x90404e822b12d6 0x7cc129826a8217 0xc6c4838b69012e 0x7ce5528081026e) (w 0x94e07880eb0da5 0x221424c8155112d 0x10c6112875f0be6 0x17cc21884a71109))))))) (q (q (q (q (q (q (w 0x10c6112802b044a 0x22620b3c16704e5 0x2a2219c24b0072 0xcf443340a988c2) (w 0x9442f3433d80c2 0xfd410544378c0a 0x94415f826a8417 0xfc42f08948857f)) (q (w 0xe3c1cc80470766 0x1bac18e404786f2 0x33c01b8439063b 0xde1bc8867030a) (w 0xb521fac6310571 0x2cb2184c42f0612 0x5543b5442f8086 0x107422e8a5a8883))) (q (q (w 0x543fc88fc888b 0x17fa224c4970916 0xcec4a4839113b2 0x22c4204465883a) (w 0xd5c26784648117 0x118404e87370416 0xd5e22484970916 0x16340b64449864a)) (q (w 0x125c1ab83bf0892 0x21c21abc4990916 0x1ea413343bf8002 0x112400088948893) (w 0x92a186c30d10e2 0x148210bc889042e 0x223c29f87e1003a 0xc34444824b042e)))) (q (q (q (w 0x221410bc24b1112 0x2ce24780b2861b 0x112629187b11839 0x9aa232c38d169d) (w 0xda41dd85df17ee 0xda62918a29183a 0x109a001c5ed0005 0x122c52f43bb8072)) (q (w 0x107422d82d9092e 0x20d4003865a884f 0x11be107892888db 0x7443a1886f14cd) (w 0x161c2ad850483a3 0x5ec28643398672 0x23e41cc447f8ac6 0x10c441b43998ab6))) (q (q (w 0x121e21888a0890b 0x2caa247c15b0e75 0xed425644b98bda 0x132e10d859a898f) (w 0x53227ac3f914b1 0x161400c42498492 0x2caa00cc4ad0fda 0x6424885ed17b6)) (q (w 0xe3c1da840d07ee 0x62288c55b0676 0x156c251851b8922 0x9c4a44325864a) (w 0x9e19d8069004a 0x2caa034c1c1030d 0xd5c192855b131e 0x1a42e941c18bda))))) (q (q (q (q (w 0xc41eb8c3f13fa 0x161442c801d1582 0xcec25c8491102a 0x17b445085110ab6) (w 0x21ec595401d8382 0x2f6c2f6833b003a 0xce438c84ac803b 0x205412e85e100c6)) (q (w 0x1406880c51292 0x762ad833b003a 0xdcc19583f70975 0xcec12184210156) (w 0xfdc1ad40318ab6 0x70c03640698022 0xe541c784e90822 0x25240638329065a))) (q (q (w 0x124c03482430062 0xcec2ad801d094a 0xc401383988063 0x156c19d801d0926) (w 0x1a419f83a2803b 0x252424985e10156 0x156c12180cd094a 0x9e19d801d06f2)) (q (w 0xe8c1c7840d0031 0x156c1218329073e 0x9c19d801d06f2 0x1a420181b88033) (w 0xcfc2f083328063 0xcec018801880d3 0x662ad801d00d2 0x1cf2018c5e91055)))) (q (q (q (w 0x1b6124876102a2 0x1b2055ccaf0ed5 0x120424583a5004e 0x2e5c27c81b90822) (w 0x90c2ad80690752 0xcec00e847b06f2 0x1cf2036c019083e 0x4dc062cacd029a)) (q (w 0x1b41ca80430082 0x120423d848b004e 0x641d481b90822 0x741bc824300d2) (w 0x13a2013c33b0ab6 0x107c4a4802704d2 0x662ad801d0032 0x56c00ec5e90e89))) (q (q (w 0x16424740278822 0x104400c845d004e 0x1a6253851a804f 0x1732036c5ed08fd) (w 0x9c068c45d0c0e 0x342013c01908ce 0xdd2068c01908ce 0x604286414d80c6)) (q (w 0x9543b341b98b12 0x34425b85850bd2 0x11742c288f48383 0x70447a41c38032) (w 0x7062c2801908ba 0x22f40af85211089 0x70c2f485ed0782 0x34419d85850382)))))) (q (q (q (q (q (w 0x1b619d806d0383 0x24dc0d78c530a2d 0x17dc38486fd0cee 0x1f8c44c85390322) (w 0x92629c83148387 0x92612485e91179 0xa3c3f3815f0fb1 0x1b40e180590492)) (q (w 0x704495850d02de 0x6422e855b0676 0x274a036c0d1004e 0x16406885e90006) (w 0x173c1ed80688007 0xcec2c284a3118e 0x23d400c84670ab6 0x117403688a5004e))) (q (q (w 0xe00180698032 0xe4a0afc5a91461 0x1174188837d038a 0x156c013814d0032) (w 0x2220e0c33b0006 0x53422183e10422 0xe2c0e0833b0ab6 0x2aa42d480270032)) (q (w 0xcec0018a850486 0x22437083928113 0x6422e814d02be 0x13e42ed8003004e) (w 0x5da044c55b0676 0x53602c8aa90296 0x13ac0bb814b01a1 0x16456880890fda)))) (q (q (q (w 0xc5428069029a 0x226121833b01a2 0x2240a6c5ed02f5 0x16403684fd0006) (w 0x534274406980d2 0xe03480030ab6 0x117440e80590061 0x274a001c0190006)) (q (w 0x165c18240318bd2 0x76c0c48515035a 0x24dc3c2825305fa 0x1c2437e814f0cee) (w 0x6143f185390bee 0x16434883ad02de 0xa0c018858510f6 0x10ac00181730502))) (q (q (w 0x9c235845d0486 0x17b40dc801901a2 0x1e42001c33b0ab6 0x28442140278296) (w 0xdc405081a08063 0x11ac23388af0856 0x682034c0190006 0xb7c43588d905f2)) (q (w 0xc233838480db 0x1d0a044c01908d6 0x1dac10f815b1576 0x1b4044884302aa) (w 0x156c0dc80691052 0x22bc22e88a10676 0x64235800308ce 0x1a61b8842b0486))))) (q (q (q (q (w 0x22ba036c865061d 0x11ac001846717e6 0x11ac0018b2b0032 0x210a001c0690032) (w 0x126c457401983f2 0x2524016831c80d3 0xdc09080930476 0xcec0028067160e)) (q (w 0x82c23380191876 0x5b404080030916 0x1e440a88743115e 0x16034876b0282) (w 0x18438189d7177d 0xddc040800500f2 0x1e443a1849702da 0x1a43b5814102a2))) (q (q (w 0x22bc233848b0416 0x31c5df40058006 0x22603084f4806f 0x4bc1ea833d0721) (w 0x67c1fc80811482 0xc19d8243006e 0x1e440ad87430032 0x140aa876b0296)) (q (w 0x1fbc22788ba806f 0xcec1c988570a92 0x2284002800311a2 0x20a20a6c03708ba) (w 0xb4047814d0142 0xf54285812511b2 0xaec0838b1d1806 0x8ec09789070b2a)))) (q (q (q (w 0x20452082351062 0x10d425284a707f2 0xc19d8243033e 0x1e440ad87430032) (w 0x140aa876b0296 0xf540a6402d806e 0x264025812f11b2 0x41400c824303a2)) (q (w 0x2041fc81bb1052 0x5543b5802d033e 0x1e440ad87430006 0xc7a01bc0050296) (w 0x25c3618123120e 0xfe404080370216 0x1dac01680c7033e 0x52c0aa87430f22))) (q (q (w 0x90c00c800502b6 0x1fc1e140058006 0x6615c83f50456 0x1f741bd80c90e05) (w 0x54c3ec402d8006 0x2040128120806f 0x12e0bf826a804b 0x1fc2047c18104d5)) (q (w 0xb0a063c5e9094e 0x31e063874f03f6 0x1d3a085c27502d1 0x1f9424d8037806e) (w 0x31c3f781430606 0xde0a18036818f 0x73a090c3030fdd 0x1f7a090c121018e)))))))) (q (q (q (q (q (q (w 0x66c1b6412387da 0x1f920a1c4631402 0xe940a141218242 0xdc1484143800e) (w 0x9aa01bc0c70fc2 0x1284111414d830a 0x48406387e1006e 0x31e2308b46806f)) (q (w 0x2bc2090c601031d 0x57e003829d0796 0x16440c08a530c31 0xc7c2918261120e) (w 0x1cda0bbc523045a 0x3324054849d0b5e 0x5fe3e9851c8153 0x123445a849d14c5))) (q (q (w 0x440058bba8337 0x1b3424e80150756 0x1184246817f09a2 0x5fc054819a82ff) (w 0x126444a40a9891a 0x5fe05488a50072 0x66e63584990159 0x68621580390905)) (q (w 0x279a0d6c4990905 0x2a4438485970ca2 0xdc06e81910bee 0x13542f684490a42) (w 0x85c28780e304ce 0x66c0d681a100b2 0x2a1a054c0a902fe 0x109441140dd891a)))) (q (q (q (w 0x22d424e80dc82ff 0x2a4000848281bb 0x31ac05640a981ba 0x2a624c80dd0152) (w 0x21c206ec1510e85 0xe401b819b9976 0x2a405684310526 0x3545b541b98932)) (q (w 0x9bc139878305be 0x27c433788eb14d6 0x6444478a4b112a 0xe1c23189b30be6) (w 0xa4c04e803714c2 0x6ee24c80a9071a 0x6ec0e0c4990175 0x17cc12541b98372))) (q (q (w 0x6e62f684990372 0x6ee39480071505 0x121c0dc803904cd 0xe340dc8c548387) (w 0x1cda0e1c5ed0386 0x70c0dc848d093a 0x71611280ac8373 0x32ec0e7c521006d)) (q (w 0x21c40dc8885061a 0x150c0e741d18152 0x5044dc41db90e2 0x7ee4b781f98f06) (w 0x4ec15684f90b71 0xc6c12088310456 0x112c22382b107c2 0xa3404081f301e6))))) (q (q (q (q (w 0x26e40a8873902fa 0x123424e88610942 0x2bc0fd81f909a6 0x1ec401b805f0202) (w 0x29ec290852310e2 0x744112889103b6 0xd1a0bec0a90372 0x5de1b48177030a)) (q (w 0x5da0fcc1db0bed 0x36c3c1849d0f62 0x5de05481b902fa 0x7ee447805d0e71) (w 0x275c09b82ef0221 0xa340408aa503e6 0x1bd40bb81fb052e 0x1c1c3828677134a))) (q (q (w 0xdc43081f90e12 0x134c2468521093a 0x5f406a80db0f06 0x744112889103b6) (w 0x148c05488710f62 0xf445d841778372 0x7460dc852082fb 0x27720bbc49902ed)) (q (w 0x5dc0dc8225142e 0x17ac06e876a83b7 0x12840bb81b9044a 0x12340ed87371366) (w 0x128465640dd893a 0x76e0dc82250e86 0xe74011808303bd 0x6040fe81708107)))) (q (q (q (w 0x176c30088310106 0x402041c5230c32 0x241c3c880db11da 0x4320fcc7cb05be) (w 0xe9404f80d3004a 0x1e4453881f2804b 0x9413581850282 0xc7c4188251055e)) (q (w 0x20c308859103f2 0xff4250876b1792 0x10ac29183a5099e 0x21fc02f87cb02ee) (w 0x8940e881db006e 0x89462a80a90372 0x20e0bb85eb0372 0x10ac0dc81a10389))) (q (q (w 0x1052041c08302ee 0x1a4402c8153052e 0xda04fc0830072 0x17bc12540a98506) (w 0x225401c88a481a7 0x4362f5881a8073 0x20720bbc17b006d 0x26620bdc0830986)) (q (w 0x12843af41a18862 0x225c218883702a6 0x6b445041a18342 0x17ac45741ad8342) (w 0x7162918af28373 0x1c7c1d08b1f079d 0x14bc59288ba83a3 0x6ae0d581b30322)))))) (q (q (q (q (q (w 0xda0d9c5e90ed5 0x1c5430741db8d26 0x7e6149803683e7 0x14d44fb89f91195) (w 0x158401b41fb8b32 0x27ac1e685d683fb 0x15140ba85a3098a 0x138c26e8a6882eb)) (q (w 0x117401689210423 0x17b42f588870946 0x1c44c42178c0e 0x284c2da822e8447) (w 0x8be273822e8457 0xa0c03fc07f034d 0x15dc26c8307027a 0x93c13680d90e92))) (q (q (w 0x69e0a981490c36 0x8d624d85eb0f05 0x69c1e382850f22 0x69e1418149049e) (w 0x29a42f584a5110d 0x42414282a5115e 0x1d8439e8787060e 0x5240ae8159034e)) (q (w 0x2ccc115410982a6 0xb5402541a7860e 0x8bc0d3804b879e 0xa1445785eb110e) (w 0x32c3dc824f04fa 0x1d8439e8787135e 0x17ac1428a40834f 0x74405983a100de)))) (q (q (q (w 0x2d8c2098c8f0936 0xa0c18387130e06 0x192c2da804a8167 0x12e065800916e2) (w 0x32e3a185eb0e71 0x3ac059824f0095 0x54c08481a701e2 0xc1c0ac815d0292)) (q (w 0x227424d86ca8097 0x54c08481a70096 0x12e0ac815d0292 0xe9c3b682850365) (w 0x4240d3804b0e92 0x5640ae814902a6 0x2ce0ae86288097 0x12a075c15d1225))) (q (q (w 0x57439e404b82e6 0x2d9445f86fc81e3 0x104c20787690eb6 0x1d7c02c858a8213) (w 0x6ce0b98762834f 0x74614285e91829 0x3d413f807f0279 0x204012813680ff)) (q (w 0xf424e848d16ae 0x1fc17e827901ea 0x1d34127828309a6 0x143c03f82df0212) (w 0x134c06c8283049e 0x3ac0e8876d034e 0x305402581530ede 0x960a981b3050a))))) (w 0x1b64229403d8942 0x23f4230849f0f82 0x3fc4d30e96 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,76472380415405900360769591),(1,16174981321),(2,136353737678968),(3,2040039),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,515041393987113530639204360244),(13,9408839391622005768371),(14,138548129767440),(15,421971238748289118476224925636693598715920),(17,62871669684270893469147278),(18,824246153452724276),(19,136350046027873),(21,138552827101237),(22,968391031362994228),(23,116561655931021),(24,1116993320955412532),(25,138551887462453),(26,9408965509455546138823),(27,1376296),(28,1144053407936053374),(29,1148557008100139191),(30,9335065911829176262708),(31,8486511172590022500448),(35,4868352774344482827219505771724852),(36,138554572144693),(37,140200013996084),(39,138554572144725),(40,8191250689517163757703),(41,77078208528443739909718206),(44,139102516093015),(45,1491011),(46,61151141169391593414181528538412556305),(52,1117009816113315936),(53,80273342496881),(54,5132046388157991753927013124292660),(56,7674750854955835465861),(60,62871669594184056575164548),(63,68010010358585532997615762),(65,139103321989175),(66,6862963503626974257287),(67,1148531716178305178),(68,7969925795479465107591),(69,131948912115776),(70,9408979020801700765858),(71,846774598091571252),(74,1148557008704299215),(78,1966243),(79,9335065928869056536631),(80,12953509940),(81,869299193298165812),(82,10920936402533539455012),(83,136353804877944),(84,12281348136),(85,136354475507832),(86,1139547059529613432),(89,15033679937),(93,136353669906485),(94,12101573063096723341353),(97,8228216236355917185054),(98,123155906789520),(99,136904298913993),(100,117107988783156),(101,136353670103056),(102,117108525670452),(103,117107988668468),(104,1085484621674520672),(105,116556622135398),(110,9335065929974877265975),(111,2576128492272046993798201084141572),(112,539068416266718458408634578121970246172713),(114,1080990367828746281),(115,1135039063063806148),(116,1396163716931985415),(117,15033663553),(119,1080982120351064196),(120,123154966519824),(123,138552828133497),(124,631425591586632689060641669276),(125,140202632503486),(126,138555177050236),(127,136899667435572),(133,77078356133916579175506130),(134,116560447348790),(135,109961766568001),(144,9334921798840124416052),(145,111225640025578960065405001),(148,657599221734514775),(151,549703714644382320567417708686),(152,15385156547615750807578),(161,1121520016971981000),(162,51512270585850958307759349847665573910),(163,1139528367697559616),(166,846774596413726772),(171,1139514613868953628),(175,5172640921855542077620071496843420),(176,76775645027646455489872070),(177,2576128490155799620174094440783916),(178,111225344864155832655675433),(179,247718871702863880),(180,139104328786126),(181,16980189347),(182,1117016416941883512),(184,1139534963693428788),(185,15503646772),(186,77077913371525312981508258),(187,11073388584),(189,1139534415145738326),(190,1044962122311278799),(191,1013428127551529107),(192,11611185204),(194,11074052148),(195,774711505958502453),(199,9224241334397867106356),(201,126457260597391),(202,549710363957796167558068674705),(203,138551887863880),(205,64080447601123426092638249),(206,572017632325591071),(207,131955691208861),(208,139104932773974),(209,139104328728733),(210,819750800968704134),(213,49186466465990533247032908791467507720),(214,139103322161238),(218,116561118240821),(219,10604478529),(220,136354475016277),(221,981897982155620454),(222,126458065297510),(223,572023680109625406),(224,1139547060267057205),(225,9335137992515239993397),(226,1148557006959288372),(227,13577312605488242360365),(229,132506654711860),(230,999917878961758355),(231,12952436776),(233,1860056472676524126),(234,712789),(235,7932964730244871258176),(236,12101532530700077006889),(237,16710533160),(238,38387564200836032811687977),(239,102266259734690),(242,119989097659022580941733892),(243,138552693170260),(245,138552828133500),(246,1121506263210393652),(248,1085469776657268881),(249,235303877836860),(251,138548935098433),(252,16711688232),(253,38387564200847578019323945),(254,16712015912),(255,210015244132399),(256,74960485212600413229056052),(257,1080969473349263401),(258,631425288912419899384035377314),(259,732933046185684400274856550438),(261,1080987620258488521),(262,1121506265894813760),(263,9372026984761090752713),(264,8265145765949974241376),(265,72845455315074671814230149),(267,9335061418125154000992),(271,106115556941876),(273,136903559790678),(274,16711688244),(278,1139543209829343394),(282,1013396788114038814),(286,1139537163856953441),(287,9187491980683735900360),(289,14295834787),(290,1148524020670759033),(291,8191210155471250104462),(293,116556286443604),(294,1080987069898621072),(295,12282388532),(296,12550823988),(299,127558852305022),(300,1148554810285105371),(301,1148541614534877391),(303,16711852233),(304,16980148387),(305,4685981958111478136912),(306,16643711061),(308,11074183220),(309,846774597487591476),(315,138552692867125),(316,1013428127954034847),(321,12282306612),(322,16711606324),(323,1134987379439861813),(325,6653180060665117642640497196998697),(330,9408807857625299656851),(333,77078319244881443110068263),(334,1148549861811642583),(335,131955623329845),(336,136902150586440),(337,1148536666665394383),(339,1130522268021588116),(340,9408807865323961442454),(341,138552828133429),(342,124258908332187),(345,628946386297930145287749517471),(346,9298194951023394496617),(350,71939646596776410226475208),(351,842263300809064500),(352,139100906020916),(354,106115557072948),(355,69520614221783755847344273),(356,103915459944500),(357,77077913299456171521073309),(358,1697926885889548343),(360,139100905775156),(361,9298240003512342618217),(362,851275997957562420),(363,1751936540138848260),(364,8523409190731657134287),(365,1134975281522974741),(366,9408924963311111651487),(368,38387453524891682654838825),(370,1148550411634614491),(371,144295676237479092629783422816950273032236),(376,138555109081173),(377,9408875425917187055816),(378,69825498374175),(382,860288145685758111),(383,9298239987019668201577),(384,1121514519011049567),(388,5172564143275981133106339327909940),(389,631425892784853727616146096180),(396,968361341596360756),(400,626455997559691243527611752500),(401,262470492295739760873408970758),(403,887298196832829572),(404,896305396087570564),(406,124804368744580),(409,7969952822025367101492),(410,1459212463857246212),(419,954875284611965060),(426,869298640253255708),(427,123709488275657),(428,1139542110049198132),(432,959348643239198748),(434,8191322758109539254407),(436,76473450376138058185850932),(437,963883583378350214),(439,64987621797387179248566300),(443,9150598493085333971064),(444,972894630654926900),(445,968391031362986036),(448,38387564205347329960124424),(449,1148541614467752086),(450,136354475212865),(451,116561654906933),(452,9408852906269715611783),(454,136905372737751),(459,8191322758108935544991),(461,1013428677844246687),(465,932334193106534532),(469,119860593524899),(470,1139537163924217958),(472,15827792847988184350732),(473,7859209280796557885492),(475,1008912425845964852),(476,8855513638850856026253),(477,8322211925),(479,626461737632859972556747767863),(482,12101609091893742321705),(484,544975691784421417),(487,77075441242078467832651828),(489,123709958062285),(492,9408979012003527122996),(494,932349587141902486),(495,71334962244954524694642740),(498,1585336894332985417),(501,1062973771168653364),(503,1135030815450693697),(504,594281344893407857551300673588),(505,8892267487368790024334),(506,4219246335433220278669468278857780),(512,959370085729984564),(517,8892253978219175354504),(522,1139528367697264668),(523,4868352776762445137906007258202247),(524,9298118361792853803060),(525,10921017467326362361892),(531,8523409190181766955072),(532,7822090597270244720668),(535,7969961830873687990407),(537,9335088446873300566118),(539,1148542163887808564),(542,12987079847173117632585),(544,136349911810145),(546,1148536116775346377),(550,1013431976379195590),(551,38387564200849228427616297),(562,9187564034429280747551),(566,127007821660224),(567,9372026980363044241609),(571,4685981958109330333737),(572,1891581668591591450),(574,123159530176565),(577,117661972242518),(578,136903559659584),(580,9408970012505484394658),(602,1117009265619419268),(606,954843394345042045),(607,4685968447862754230310),(608,1540300897656692758),(609,139103321989303),(611,1135030266031120540),(613,111225344837137533896089641),(614,1135044008248049718),(623,138555175993397),(629,140202430939295),(630,279796514062347898620161081366),(633,108206203155103788065808425),(637,1013430327178879126),(641,1004420928699408543),(652,279807698139001512914401435686),(655,1148557008100139170),(657,139101174472756),(665,38387453524891682856165417),(679,123159530414176),(681,1139527816598782016),(682,1121519465470361654),(683,13577884560991651110985),(690,1860043276791767081),(694,138552828133461),(696,569517707998579934007720591494),(697,9298240004618700071108),(698,1035896090862026780),(703,309519165997544756919495245870),(705,37480722203628425615786028),(714,1135039063399170220),(718,12101573076290862874641),(725,1121518367436087494),(733,1080995317645164718),(734,1144046262788145326),(735,136905372655817),(740,126458065264742),(741,123159530381408),(742,138553498476640),(771,1139533865389334624),(772,8523364151436311257238),(777,16711491709),(778,1135023664128901252),(788,123155906297921),(789,138551350992960),(798,623994323909315718777404965060),(799,1787965337157812228),(802,1824004582758588422),(803,7674750845609181282439),(804,1121515618656059445),(805,123708883837061),(806,3837386685926659776550),(807,1013431976379195542),(808,3547447),(810,116561118470208),(811,138555176222816),(816,3547417),(818,140202833830078),(820,1135043455338201220),(822,1139527267782991956),(824,1148544913673674942),(825,3481897),(827,3547433),(828,549700692145365843257385468049),(830,1819512527466643500),(831,1040453574143418569),(832,9335174030108284944436),(834,170982581846078),(837,99136086609449551411879944),(841,16711491636),(844,138555175993429),(845,1121519466880598112),(848,972895731106570263),(852,3481929),(855,105565331456053),(856,900800198816596040),(857,14610298737421724516418),(858,954843394345042004),(859,864771401797632064),(860,1134987379439861884),(861,1143994578694602878),(862,70126220951342822947627143),(863,12581147876616525348872),(865,7674638263315883761806),(867,3449175),(870,1148557009375387855),(873,963850593599782998),(877,3514721),(878,819735405523927094),(881,3449191),(882,3481959),(883,170434436251703),(885,138554573168781),(886,1035908187637710950),(887,132506655056079),(890,3481969),(891,1013428677844271263),(893,972895731307413637),(896,3449209),(897,131951194325124),(901,1008886589873487968),(902,123158188490848),(907,3383679),(915,1121518367436087446),(917,131956496515229),(918,1144046262788145343),(921,569519521424225367597751271558),(922,1148555357825917087),(923,131956026753228),(927,10920940906132697063460),(931,123158724673601),(936,206716306792489),(953,16644735139),(955,1044962122310475815),(958,1135039063399170237),(970,138553499181212),(972,626464763231352861892646871202),(977,7932964725840985636894),(985,1396172513025007638),(987,1139516265283977244),(991,1139543212446679204),(993,136353669947512),(994,1121514519011033236),(996,106115489062961),(1002,16644735101),(1006,118211795820692),(1021,99136086640987943144554504),(1035,140204712902846),(1048,869296994543485073),(1064,140203907670182),(1070,1139534412997206070),(1075,1116972980930379896),(1077,572010484828979255),(1079,9150454357554480742416),(1094,16711868617),(1101,1116972980930379861),(1109,131951865233473),(1115,475422778704764485921533329460),(1126,136351656353846),(1127,1008906928287907892),(1136,15570935971),(1138,3383639),(1141,3383607),(1149,69824827285535),(1152,3121521),(1154,1067469668241768532),(1155,869299742987010207),(1157,8006751685094735937600),(1158,111225640025578959729721392),(1160,1148555358362935455),(1163,8560262144832222838920),(1167,140204713017532),(1171,139104060145843),(1172,130857387614409),(1173,132506990731460),(1175,7933005284632488460420),(1176,138551350526005),(1177,8523395679382683246727),(1182,138551350796341),(1183,227055460081686),(1185,138549069316193),(1188,972894631594893460),(1192,127558517137613),(1194,1080990367828877417),(1195,1017933926738911410),(1197,9187523500932317577288),(1198,4685981958108659130390),(1200,3449161),(1201,2892105),(1202,140204713033950),(1203,9298240004618700030148),(1204,262470492258846274375257702404),(1207,1148557007630377119),(1209,227052842434582),(1216,1139516821281816738),(1218,572010482681298975),(1221,1085498367650955437),(1223,136904768676053),(1229,1044959372659425413),(1231,116561118240852),(1233,138552693194805),(1234,3514697),(1238,9408839379524156366998),(1240,12101573072442572193833),(1243,13614165527149926465544),(1244,139103321096220),(1246,1860056469454905382),(1247,71333560125763489279221905),(1248,116561117970485),(1249,131954281152609),(1250,139652204838965),(1251,12886179937),(1252,116560446799925),(1255,1396185707164516383),(1261,31433842382078812067364872),(1268,972895731307806868),(1271,10920940906132697063462),(1285,1117016416471720056),(1287,139102515888156),(1291,1085491219751690447),(1299,16913170553),(1300,139105000104124),(1302,8855473099851636269140),(1307,132506654916774),(1310,119861063303365),(1315,9408852906269715611798),(1321,138004548583588),(1322,136350046027841),(1326,9150589481488032718968),(1328,1148557007093506210),(1332,1008926177124515936),(1335,106115489988671),(1336,9150553421901131186296),(1342,9298163434072474353694),(1343,9408924972660920287408),(1344,262470492037476332790507159556),(1348,4464607518978239553577),(1349,12101532530700077023273),(1350,108312969494662),(1352,4058752127205888016406),(1356,76171550976138523995766814),(1358,8191286718314182787217),(1361,8892262985418564313228),(1362,8301967182756440096913),(1364,1148522919883980959),(1367,31435650401713008532815880),(1369,9408884439714182652111),(1370,999917329072046230),(1371,139099160453204),(1373,1085473625820594321),(1374,7748333607848509722282904150597726),(1375,999917878961037335),(1377,139104395690171),(1386,1148539962515513494),(1387,6494042131301458346120),(1388,999917328870326343),(1390,116558701961237),(1395,1720444884026351671),(1397,8560262142083443769477),(1399,9408965509455546138830),(1403,130305081458861),(1405,139648446742593),(1409,170428664832031),(1410,136904768757973),(1411,936845489248256133),(1413,136352327729249),(1414,1076486768202145926),(1416,1585329197751713865),(1419,569517707998579934010404946054),(1425,139104396042404),(1429,138555109081141),(1430,972895731307823254),(1434,7969961830873688367239),(1441,9335174030109628235964),(1444,1135013217291386932),(1446,9187523506980572004552),(1452,972894631594926228),(1453,67102135271651103913197710),(1454,1148555360108077278),(1458,206716307120201),(1462,126454307012705),(1466,1148550410023739551),(1468,999917878962077875),(1469,972895731106570390),(1472,136905372737749),(1474,999886538518151231),(1477,1139542654636695573),(1480,14093884491596093202487),(1483,999917878962176135),(1484,8191327264457945768071),(1485,1121518367436087431),(1487,136904768757975),(1488,1139543212446990500),(1491,131957436235919),(1497,16712081624),(1499,1130525566757953671),(1500,8892199942722309013666),(1504,9150409306713055330424),(1507,76775645027646455489609894),(1509,136905372655829),(1510,1121519464799273024),(1514,4685981958661636341798),(1517,136905372639433),(1519,572010484829003831),(1523,8560307180278673342613),(1527,139102516674657),(1532,8892375605650314879142),(1534,1139527815927349276),(1535,75264118773201901591314632),(1537,9408956492908697215096),(1538,1134987379439861881),(1540,954843394345042041),(1541,9150598490336890331256),(1543,1139528367697477686),(1544,1008928926306238620),(1546,136349911810113),(1547,136352328024184),(1551,138550679609398),(1553,9335061424717995352085),(1554,138553498271829),(1563,1139547060267057217),(1582,1148557006153965730),(1584,140204712779966),(1585,109961632350273),(1589,16711950537),(1605,136350046027805),(1606,89464975227449398050234376),(1608,126458870415425),(1609,170437120548886),(1610,3837386685926659776553),(1612,10330568534580795875348),(1614,628946084029563747881694118054),(1616,1860056471602651191),(1618,139103321096257),(1625,1121528261563514934),(1626,1040455772629491847),(1628,153941627289608),(1629,463918595274367017),(1631,8191250689517163823239),(1633,16912769145),(1644,500916415587240220985275169935878724730926),(1650,1116972980930379901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2614025 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a8c03d864b00dd 0x104c11c83f30136 0x1fc269819500ea 0x1dcc06580f50632) (w 0x9414182850936 0x2a8c505407f82b2 0x32e17e80750472 0x2045e082470425)) (q (w 0x127c5058377154a 0x32e3a180cb0826 0x36609d827b026d 0x32c01e849b01ed) (w 0x1fc142802502b2 0x1fc66187ca80ff 0x9203fc03d050a 0x7a410040cb8936))) (q (q (w 0x46c2388097032a 0x36427b811f023a 0x1cac26b808107fa 0x1fc04e80250506) (w 0x32e06582850626 0x24c32380670745 0x20406c8105023a 0x32c395840f09ae)) (q (w 0x19e03f809d004a 0xf4033801d0e85 0x229a00ec159050a 0xf6456859902e6) (w 0x17a443a82171161 0x2045c2406796ca 0x12a40d186210422 0x1734457860701ea)))) (q (q (q (w 0x5640788025007a 0x22b403386fd0e2e 0xa14457804b1166 0x2af201ec15d003a) (w 0x9ac15f82d503e2 0x106c4f7816f0312 0x1c2437e86770e2e 0x33406888750ea2)) (q (w 0x1ee41418037049e 0x942e58285115e 0x12c459815901e2 0x574142801d115e) (w 0xc5c0df4067807a 0x22bc02588b300ce 0x12e0ae8285003a 0x8e455184a914d1))) (q (q (w 0x181c24a819500ea 0x17343dc8285115e 0x3c4012804b0962 0xa1400e88af02b2) (w 0xfa012c03d02ba 0x74457802502e6 0x76142828302ba 0x6dc52a81490469)) (q (w 0x76142801d0166 0x9640e8059181d 0xf626d84e10e6d 0xeaa01fc4a70cd9) (w 0x19a2025c4c9099e 0xc9c381816b071a 0x1c0c1c68ce480cf 0xcb43818ba10d72))))) (q (q (q (q (w 0xd242264075951a 0xcbc1a0804b0792 0xc9c03a855d006e 0x1ac4381838d10ce) (w 0x20c36e404b80ce 0x12c60440678986 0x12e381838d10ce 0x4a43e58b810e05)) (q (w 0x12e193804b0da6 0x15644708c6b068d 0x1ad42f587cb0e06 0x3012025c3270096) (w 0x1c0c1968a8d1742 0x184c01b40758a5e 0x1f2c00386ed0a76 0xc9c12186b100ea))) (q (q (w 0x2a342978ba10d72 0x185203ac703065a 0x1c0c1968a8d1742 0xa1a03ac52f00ea) (w 0xcb454685591742 0x64401b407f8e06 0xa1434986dd0c9a 0x263c369834f00ea)) (q (w 0x1c37687030ab2 0x1fc19382430d62 0x15645d086b9097a 0x1d6546832d0e06) (w 0x2adc385407f896a 0x1f3c03f842b0096 0x1d443385e9064e 0x1d635c82610097)))) (q (q (q (w 0x5a03fc4a70d71 0x19c385807f02aa 0x57438540178d72 0x1ae400b86b70932) (w 0x19e206820a802f 0x10a203ac01300e9 0x138c5cc407f86c2 0x32e1d684328127)) (q (w 0x2ffa068c15901e1 0x1c57740d9800e 0x602c800081e3 0x132a07bc357047d) (w 0x2741f841098a6a 0x6610f80188237 0xc2a08ec21f07e9 0x14e4299411f850a))) (q (q (w 0x1b630b806c8253 0xda09bc567006d 0x8cc01b413b8462 0x5ae2ae803682b3) (w 0xda0d1c54b006d 0x8a401b41a78aa2 0x6fe11380368367 0xda032c065006d)) (q (w 0x66401b406380c6 0x5e60bc80368333 0x69201bc1c9006d 0x6a40c341a58352) (w 0x7260d48298830f 0x1ba0e8c1a90ad5 0x6a4357406f8352 0x1762e0805c8353)))))) (q (q (q (q (q (w 0x161428285591135 0x1ad4381804b065a 0x17a400bc6b9002e 0x1c0c2ac8ce483d3) (w 0x5dc28441f1802e 0x82e2f880168403 0x80200bc5ef002d 0x7c4025832d0416)) (q (w 0x1ad413487c48423 0x7d41088187002e 0x7a443385050a12 0x1b4c0f8804b065a) (w 0x61e0b582008097 0x168c12b83290a49 0x69c35d832d0e06 0x2f6c35841f18e06))) (q (q (w 0x1bb438182111976 0x7d600b86b5000e 0x219c0fa82850db9 0x7a4025c04b0416) (w 0x4c423c80e083d3 0x46408a80b10c7e 0x386136805b016e 0x7d621d809f0c0d)) (q (w 0x5660ac81b303bd 0x6ce44284d30f05 0x10604d8041012d 0x26e31a84890c65) (w 0x20ea108c48b0e6d 0x2bac0f44213884e 0x13e410783d10d7a 0x83e1ae89290a92)))) (q (q (q (w 0x42a10bc2251071 0x2c5c596410b883a 0x8a61af842e844f 0x12c422a834903f5) (w 0x7ee20e8b9b01e6 0xbb406d868504e1 0x8be1a483008457 0x64e22b81930279)) (q (w 0x12a113c41d044d 0x4f40828107010a 0x2984534404b8272 0x1d2042c7b9038a) (w 0x4fa03ac009001e 0x181455a8111009a 0xbec16584eb01e6 0x1d43c98a9914fa))) (q (q (w 0x49c4a1400d801a 0x177c162826a809b 0x49c16e8a990302 0x17b420c894300ea) (w 0xa8c2eb40759126 0xc15a41278b52 0x69c0cc8bf88273 0x25604a8168827f)) (q (w 0x2c008801503d1 0x4624e848d0017 0x20d404184c31035 0x13441c48732802b) (w 0x29fc4c582048463 0xd0c52942058b46 0x20aa0c1c5930306 0x842119c8bd1976))))) (q (q (q (q (w 0x1cda108c3b316b2 0x2a11ac6710cca 0x285c005423b892e 0x8fe22d839b0916) (w 0x285c121c48b0475 0xee4048424788b6 0x2e9c48682190132 0x5e428342498b2e)) (q (w 0x155c43c41798b22 0x2a62f680a8849f 0x1142129c06503ad 0x18d42ee8bb7161a) (w 0x1f439b42558c66 0x1de020809900ee 0x7a203ec0810015 0x95e0098009001e))) (q (q (w 0x976458896f0f0d 0x95617d84e504a9 0x4c004800f002d 0x3e0ae88868013) (w 0x73a009c1530eb9 0x243d840178bda 0x2acc203800a8013 0x13445ae85db040a)) (q (w 0x17ac007420585ca 0x99e21b81de84c3 0x21641c829d0109 0x23a134c14b0185) (w 0x96c005408f8592 0x91404d426f87a6 0x91612889568137 0xb440c08591137d)))) (q (q (q (w 0x21c423a828a84e7 0x3ec2554275910e 0x1e0c17d83211822 0x98441a81c50296) (w 0x24449815b0e72 0x17a42f585ed110e 0x5425080128013 0x17a42f580091126)) (q (w 0x4e07983648013 0xf44554813b0d85 0x2bbc319862f0102 0x1b9c55a40fb813a) (w 0x3ec2fe85cc838b 0x1e1c27280eb01a2 0x19440ae881f1606 0x3464aa85f70e12))) (q (q (w 0x2e9c12482530279 0x21041f6883b0c6a 0x71207dc8391066 0xb7c554813b058e) (w 0x9a4398877b01f6 0x1bd40ad89c70296 0x17dc38487050ca2 0x255406888391026)) (q (w 0x34604e80090c36 0x1074251803d0f31 0xe4201ec45d013a 0x131c497870300c6) (w 0x2741bd8379033e 0x17b439b833708ba 0x344222803d053a 0x2a01ec0a90012))))))) (q (q (q (q (q (q (w 0x128c36680638922 0x7a2054c009013b 0x2a42e640d181da 0x2112054c03d02ba) (w 0x259424d85e903ee 0x116c118844d07ae 0x5c004841d007a 0x2e5c2f6802c807b)) (q (w 0x2420e803d08ba 0x3ee0b48008807b 0x3ec315815d0b99 0x1cc09d809081f7) (w 0xf840f8824d00ca 0x4c0998aa901da 0xd8c22c85af0c36 0x18d4059801384ae))) (q (q (w 0xf433f80fb0b5e 0x20e2032c009083a 0x4c032877b0296 0x107407d85af0c6a) (w 0x5c004803d0cfe 0x113416c82108027 0x95c20e845b0712 0x2401e85ed0026)) (q (w 0x27405488448027 0x73c2f480090026 0x66413340178bda 0x95c42884f90396) (w 0x4c20e80170bda 0x5ac09340178012 0x16a4317860502b2 0x116c1ab841d0462)))) (q (q (q (w 0x69c102403d84ae 0x4c00b803d04ae 0x1e8c22c40138012 0x26c41a4815d0296) (w 0xe5a00bc707134a 0x724009403d858e 0x17d40e440658bea 0x5c00e884080e7)) (q (w 0x24136841d0ea2 0x7442240178026 0x5e0048017013a 0x19400b801d1065) (w 0x6c58340178bda 0x4ac0c2883104d6 0xc24035819f020e 0xd541b780f301da))) (q (q (w 0x1d140aa84590eda 0x234c345805d0692 0x150c004841d0bea 0x2694384867700be) (w 0x1d4438286f50e0e 0x4c28f879305f6 0x3403a401b84ae 0x24215804d0036)) (q (w 0x5c30d851f1102 0xb2006c2570bda 0x1074006845d172e 0x362f485ed0012) (w 0x1cc18980950109 0x17b40098009013a 0x5e00685cd001a 0x173401d801d1071))))) (q (q (q (q (w 0x3600685ed002e 0xecc4f4832f0791 0x10741c480130bda 0x34226834908b6) (w 0xd5c0cb82570012 0x36004800d0932 0x138426d84a30015 0x22c2009c009001a)) (q (w 0x139426880131286 0x2a006c5e9001a 0x1f404c4013894a 0x138c5ad40178816) (w 0x3d41ff808107e6 0x41c1ee401b84ae 0x12542548bb90016 0x2a01dc257059e))) (q (q (w 0x4dc2fd404d92a2 0x1ae2f889a280cb 0x6a40b483d51669 0x7f42fd407588be) (w 0x137401e819480fb 0x2a01ec2570846 0x2b5a042c3fd0812 0x5543ae4091837e)) (q (w 0x26617b831e812b 0x29c40f48cbf1569 0x27627282fb052a 0x2a604184c31051) (w 0x2cac05584a70175 0x1294249800a8167 0x3ee12b81de8177 0x2602083c257120d)))) (q (q (q (w 0x95c190412784ae 0x4ce12b88308257 0xf3a09dc2570745 0x95c1ec415984ae) (w 0x47e12b811e832b 0x31720cbc2570cf1 0x95c046419f84ae 0x69e12b8aa8811b)) (q (w 0xaca0dfc2570459 0x95c09741c584ae 0x77e12b82dc825f 0x11a0f8c25706d1) (w 0x95c00c404784ae 0x1b612b806c8033 0x5d208ec2570239 0x95c025417584ae))) (q (q (w 0x7de12b82ca8097 0x2ca04dc2570135 0x592059cb2b0382 0x15042cc8191136e) (w 0x10745bd816882cb 0x117c0fc89c08383 0x2cc0ae864883fb 0x1aa0fec0b303fa)) (q (w 0x1f24170406b88be 0xb3c144881b02ca 0x1c444815d106a 0x1c51680e500be) (w 0x26da102c88f10e2 0x426084821b031a 0x81604a820504ed 0x171419884b30b05)))))) (q (q (q (q (q (w 0x7641f284f1038e 0xfb435286d70de2 0x8462f98204838f 0x6360c681ff0361) (w 0x10b20d8c45f0421 0x6c423e41ff8d7e 0x7f44e2846308be 0x267a0d8c0b308be)) (q (w 0x244441a41fd83f2 0x8460a5815d0f06 0x842116c591034d 0x117c108c5fd0be6) (w 0x9262f789428463 0x2b5431a82a90b75 0x35412484e505f6 0x926060819102ce))) (q (q (w 0x6c423e823100d5 0x1ae059845f08c6 0x7f20d8c1f90165 0x17cc0d880b317de) (w 0x2cc0fc893c83fb 0x8bc27841fd83fa 0x198435486df1362 0x4ea117c3ed0cba)) (q (w 0x140c0e6813b8126 0x10e4253874902d2 0x35408080af0df6 0x52c0aa822f0382) (w 0x2222118c41d00be 0x16644e2424d8be6 0x35422b83490a32 0x272402f819102ce)))) (q (q (q (w 0x1b540e989c484a7 0x93412984b109e2 0xa244e0425387da 0x94e003815d04a6) (w 0x94a102c2051129 0x8c611882050182 0x846118810b0421 0x6440b380d50381)) (q (w 0x209c14489c28463 0x1c45c805f0462 0x846108829f1716 0x12c44d8896309e1) (w 0xfb459687270692 0x1e243d987788463 0x19445cd820b01da 0x76455786ad0962))) (q (q (w 0x1bec21c80ef065e 0x8c406a8101015e 0x17c003822f0296 0x59a077c41d07da) (w 0x39407740db81b6 0x17cc10240ef800e 0x1e241248778840b 0x6d402f814b0f06)) (q (w 0x8140da828904aa 0x1240778211000e 0x1ac05981fd0422 0x1b9427985aa8093) (w 0x1ecc0b4868709c6 0x6743c081c101aa 0x16640fe80e500d6 0x21f4059800710ee))))) (q (q (q (q (w 0x3d40e040ef8092 0xa24419814f0f02 0x12403580ef1032 0x3be02483870166) (w 0x3bc441810b070d 0x124019804900d6 0x3be04284f68093 0x1f6059806b00f9)) (q (w 0x5a20a7c4df0165 0x207c0c881670d42 0x1c453841d0512 0x3d431441699846) (w 0x1c9c03a8226833b 0x20e423b881f033a 0x229c45688b302d2 0x8ea03ac499000e))) (q (q (w 0x1d426f4169899e 0x17c059804900d6 0x1c126407580fa 0xc4c2f98014833b) (w 0x27042f98ca4836b 0x12403a847d036a 0x1d6059804909be 0xa2440c80dd0065)) (q (w 0x206413c810e8067 0x21d4019883308ee 0x1c43b887d1106 0x1240358075070e) (w 0x11f2019c0b300fa 0x1ac019814f0216 0x134413740498092 0xcc024800705e6)))) (q (q (q (w 0x2cc44680b300d6 0x1260fc88348067 0x6a2035c4cd1089 0x117c4e040758626) (w 0xcc0fc806500fb 0x11943c140658166 0x2cc2ac803281bb 0xed4608813c8217)) (q (w 0x17642e88127042a 0x7140df8b430076 0x1c06e89051126 0x13bc2f9898f0b82) (w 0xa8402f816701aa 0x263c0ce81910b82 0xb3c5a1403b8be2 0xec0608add04ee))) (q (q (w 0xa244e4403b931e 0x194085898f0076 0x11f201dc0b30066 0x15644c780c1871a) (w 0xee01980b30076 0x3760198bcb0165 0x2d0a01dc03b1382 0x1342ec408d811a)) (q (w 0x8dc2c485db0c06 0x15640ef8b751222 0x1e4c14d80da809b 0x17c4449806b05b6) (w 0xa8402f808d009a 0xec03280dd0b82 0x2eca01dc0b30066 0xcc059803b00fa)))))))) (q (q (q (q (q (q (q (w 0x2f2c0ae80c08077 0xf411c8196809b 0x134059403d89ba 0xcc2df803b0066) (w 0x1441b540338166 0x58439685bd042a 0x13b201dc17d057a 0x86c07182eb0316)) (q (w 0x129c05480aa809b 0x19624b823480a3 0x2aba035c19f18c1 0x12a03ec439065e) (w 0xa243a9404b820e 0x1d8c4e381f91976 0x2cc0d0800702aa 0x5543ad408d8066))) (q (q (w 0x20e2046c08d0153 0x229c65d815303f2 0x54c5e640ab800e 0x21d43b080ab103e) (w 0x2cc01981a1011a 0x5542f8876c811b 0x23426f40ab811a 0xaa046c0ab0166)) (q (w 0xae05980330342 0x5542f9825f0eb9 0x7e2055c08d0166 0x229c32c88eb0f66) (w 0x3060718839000e 0x32541a4855f122d 0x221c0fc846b0a6a 0x20e400388a70776)))) (q (q (q (w 0x30408080550be2 0x20e42aa80b901c6 0x22b444b876101d6 0x2cc019808d0156) (w 0x195c24c801480ab 0xac2f884ef0776 0x2360a980550166 0x13bc32b83bb1371)) (q (w 0x15405980330ebe 0x228a02ac5f1011a 0x129c422408d8342 0x2cc02a81f90157) (w 0x1244044800a8173 0xeec05c80488113 0x2e601980b3011a 0x129c44082890465))) (q (q (w 0x2e4019808d00aa 0x15405580b3000e 0x2ac12f80b28157 0x113c1448c0e8157) (w 0xfa060c0070196 0x20d4060803900d6 0x2e40558893110e 0x2cc04683bb00aa)) (q (w 0x32ec659403f8066 0x22e4045884103f2 0x2cc0468007007e 0x1ae0ae803f8066) (w 0x195a055c4a700a9 0xfc05980ab02ba 0x2ae1fc800a807f 0x221a05cc4a70cad))))) (q (q (q (q (w 0x2341dd803f00d6 0x3f201fc0330166 0x2cc02a803f0942 0x2fbc422403f8be2) (w 0x2cc02481b11072 0x15600188348093 0x12407e8b050029 0x17c4059803f026e)) (q (w 0x2e43b040498be6 0x2cc024815302ba 0x4dc0198371169a 0x1d1a035c0b3007e) (w 0x2cc024803f17b6 0x17c4024806b001e 0x137c6528048801f 0x3e00784ef0166))) (q (q (w 0x3e00781d50055 0x303a024c23d0195 0x5540248cbb17fa 0x1ae2f882328093) (w 0x2cc00380330092 0x152024c02b001e 0x12415088330be6 0x12601f85c10166)) (q (w 0x229c41d81c31041 0x15601f80b3000e 0x32ec40f8499181d 0x3c015803300aa) (w 0x1c015800f00d6 0x6a2015c0490166 0x1704059802b0542 0x3c03a800f007e)))) (q (q (q (w 0xae0598289001f 0xac498404997de 0x2e0441c40498092 0x2cc01f80490056) (w 0x129c58287608057 0x54c01f80b30ab2 0x2cc26f802b02ba 0x256a015c02b02ba)) (q (w 0x51a01fc0030ab2 0x3c05982ab0512 0x574007c0330056 0x221c652800e8093) (w 0xcc155802b0092 0x20aa007c5f30056 0x3a015c79311f6 0x843fd400f8bda))) (q (q (w 0xeb445e402180ae 0x1db402c875e8067 0xd2c1f383c48093 0x15e0bd883680ab) (w 0x228a00ac0151125 0x7941bf405780ae 0x7a2035c9690d66 0x3445140759266)) (q (w 0xd2451b40b391b6 0xcbc0d783c90312 0x1614591892b02de 0x1c2433b805f0a86) (w 0x3445940b98ea2 0x5ac3df40c1912e 0x96012882a81b7 0x4e00d803d0025)))))) (q (q (q (q (q (w 0x225a00dc4a300c5 0x54443403d80ae 0x18e2718a9c80af 0xb4a055c4050155) (w 0x18403b40dd8272 0x1d7a030c07103d2 0x2252038c76f001a 0x2ac03040778012)) (q (w 0x11bc0bf820e80c3 0x75441b40ab88c2 0x13ec0b440fd906a 0x43e2cc8a888217) (w 0x49e07d800f0489 0x1bbc09f8187147a 0x4de00784f90396 0x3c07a81730025))) (q (q (w 0x3742a181368027 0x22c206ec88105fe 0x17da07ac15d07de 0x12209bc599059a) (w 0x7401241398936 0x4fe00781ce804b 0x3c07a81cf1089 0x23240ad801e828f)) (q (w 0x1c5c0c681910ca2 0x323405281e30dfa 0x1d44384867700be 0x7c11f88b0803f) (w 0x17040c889cf0f26 0x7e3a887090ca2 0x53e0aa80bb0ed9 0x1bbc0a782471161)))) (q (q (q (w 0x220406e801f117a 0x2cc45180f50006 0x14fc087401f828e 0x3343ca40dd91a6) (w 0x3c1ab87dd08de 0x2c1c0d28c9c82c3 0x24cc09781e90132 0xd5427180810632)) (q (w 0x5540a787930eda 0x9b4006841d05ea 0xb64121412f801e 0x1d1409788b108b6) (w 0x13e40b0888100ba 0x269437a80dd117a 0x1c2438387050cee 0x7c469853f0bee))) (q (q (w 0x2cc07a88450bea 0x51c451800d083a 0x3c07a88451692 0x104c00c8aba801b) (w 0x126c02481510e8a 0xac65081071162 0x72c0ba86fd11b6 0xc44082330ea2)) (q (w 0x10ec050882b039e 0x3c00680f5108a 0x2842b2882a8033 0x73c29f85f70dfa) (w 0x39a00fc00f108a 0x7c01984f90a92 0x10ec00c88d30676 0x12200fc00d01ea))))) (q (q (q (q (w 0x10f4458849b01c2 0x1b6c38086ff1192 0x194407487050dea 0x326438389a500aa) (w 0x14fc2fb87090cc2 0x10ec050882b039e 0x23c0ac402b801e 0xa9c05d85e50e6a)) (q (w 0x11cc19780490872 0x13bc4a187fb02aa 0x198402f8c99015e 0x269401588db1056) (w 0x17dc38485f50e0e 0x220400c88d30a7e 0x10ec0e780a1003e 0x3c00680f5108a))) (q (q (w 0xbec051809a8067 0x4e40a0879309b2 0xac46d80331162 0x2204119805d0e8a) (w 0x19dc4d286f5003e 0x17dc38487070e0a 0x28400c88d30a7e 0x17d4006843b039e)) (q (w 0x3600780f5108a 0x1b8c1388abf0a25 0x66390871b0ca2 0x340a9815d141d) (w 0x3c0e78bee803f 0x3c0e788388057 0x7c006802b0932 0x57424c881e803f)))) (q (q (q (w 0xce18981c88057 0x1c92024c26d0bea 0x6c044809302b6 0x128c19d802d08ba) (w 0x74a02ac14b001e 0x9b402d895d01be 0xd1428180748137 0x129c0544075883a)) (q (w 0x24cc068405580aa 0x312051c4e300c6 0x33400d80890126 0x128c19d802d08ba) (w 0x22600783570fba 0x154044849910e9 0x3c00e4055801a 0x137415681108113))) (q (q (w 0x9b403940a9826a 0x5bc0528b6c80e7 0x28a449385db07be 0x19dc0398523094e) (w 0x16142a185f70e12 0x4c4e340b3801e 0x56c398814b0ef6 0x2e405983711026)) (q (w 0x17541ff872e8027 0x60407d85ad0142 0x176c00d815b07be 0x148c5618a29124e) (w 0x3160078585037e 0x2cc062815d0025 0x3402a801f0172 0x48c1d7809a8027))))))) (q (q (q (q (q (q (w 0x1da42cc87fb0042 0x1bf402f80a5094e 0x1c2438389a50cee 0x1c1437a824f02aa) (w 0x861b885430bee 0x9aa04dc4a70ec5 0x18c0c280d5028a 0x3c20e801b0146)) (q (w 0x28e03d80a880c7 0x3241b7807f08b2 0xcbc0b8810700c6 0x1c8c4d887fb0692) (w 0x56c25387690e92 0x55c010809b09f2 0xbd40aa815d00e6 0x194402f841d0856))) (q (q (w 0x17dc38389a50e12 0x1d4a010c00f0a86 0x129c0aa800f0142 0x1c2010c02117de) (w 0x4c01084a702aa 0x7c02a800d00b2 0x249c2ed83de8027 0x12441c85231452)) (q (w 0x1c2433b80a502de 0x3c2c285430bee 0x207c04488ce8043 0x91c05c88a70042) (w 0x3400f80550026 0x150c0874021801e 0xf240768ad880e3 0x1074197850300ea)))) (q (q (q (w 0x354051893280eb 0x324067810103d2 0x1fe007841d015e 0x1fc03183630035) (w 0x13e403a8171020e 0x1cf43c38071114e 0x22b43b0805d0282 0x129c2a980830a46)) (q (w 0x17c00685f50092 0x1c2433b86610ca2 0x1c1437a8707134a 0x7c02a85430bee) (w 0x6e00780210026 0x154c007801d0055 0x126400783b68043 0x34009801b0042))) (q (q (w 0x6c24c80c08037 0x4e00680590026 0x4c25381550ebd 0x1ca00dc00d00b2) (w 0x16400d889702f6 0x9400f8013001a 0x164009801b007a 0x76a006c00f001a)) (q (w 0x3d44224013801e 0x157c11483948037 0x117c19d802d06be 0x89446b401f801e) (w 0x6e00d800f001a 0x247a010c0cf0df5 0x1c32012c817045a 0x6c2538bef0932))))) (q (q (q (q (w 0xb600780a08057 0x3400d80510055 0x36007802b044a 0x6e00782c11585) (w 0x32015c00f0449 0x6144cd403d8bd2 0x3c0104049801e 0x14601e83848043)) (q (w 0xf402881cf1085 0x4fc60b4051801e 0x14601e80510936 0x1e442698a710325) (w 0x2ea02ac2df05da 0x42c32740598dde 0x9b4019406388b6 0x29c4025407180a2))) (q (q (w 0x2041ff83f3160e 0x90425280bb14ba 0x26143c8815b0e86 0x6443b5849b115e) (w 0x23640fb80268097 0x1dac24d88af0096 0x9c02c88ba804f 0x1dac02880711086)) (q (w 0x29bc25f4027807a 0x17c0b285990432 0x3c0c8821f0a82 0x266c2f1826a8097) (w 0x52c3c8809d030a 0x143c0e8804b11b2 0x22bc066887f00a2 0x9c46880050936)))) (q (q (q (w 0x1dac0388843043e 0x2bda025c00f007a 0x1bac2ca8125025a 0x12943048a7107d6) (w 0x182c0a587910176 0x9c00680cd083a 0x210c10f849b115e 0x22ec27c876b00e2)) (q (w 0x9e007803d0096 0x12e01e88a102aa 0x1541238bd511a1 0x14ec0c8850f08b6) (w 0x29c4645405590fe 0x14402a88d90706 0x116c0108027000a 0xf4450804b115e))) (q (q (w 0x22ec16c816c804f 0x12c457845b004e 0x9e01e88a1083a 0x1bc02283670a55) (w 0x9041ff8016808b 0x210c3c8815b0e86 0x72200bcbdf11f6 0x5c025c8d902ea)) (q (w 0x15142d28049008a 0x32ec45d84f904da 0x124c005887f00a2 0x14013843b094a) (w 0x63c4374017807a 0xb7c10f85dd063e 0x21ac421815b00fa 0x33402f8bdf096e)))))) (q (q (q (q (q (w 0x150421d84ef08e6 0x21fc1f6814b0f22 0x9c00b88d1000a 0x116007803d00a2) (w 0x32d404381050235 0x23c13581590a02 0xbec31b85df054e 0x300c0ae8843043e)) (q (w 0x1e4402288d90b5e 0x124c00580170296 0x10ec2778473094a 0x9c65d88bb09f2) (w 0xf4002887f00a2 0xf4034800f019a 0x104c08e8aba802f 0x55445781510e86))) (q (q (w 0x72c47d8791020e 0x5c3b581531086 0x21fc0138cbb1176 0x3c01e8051000a) (w 0x1dac0aa88af092e 0x9b4025803d002e 0x9c65d88bb0876 0xf4002887f00a2)) (q (w 0x16c1738270808b 0xec40f9404b84da 0x2a0202ac57d07d2 0x23ac47280e90982) (w 0x76202cc26d00b6 0x1a8c307873f0b86 0x15402c870f0cde 0x2c405b81170232)))) (q (q (q (w 0x150402f838101c6 0x7641f4804a80ab 0x239449f86a90982 0x196432e821d11d6) (w 0x38c02a8c9913b6 0x150402f8381009a 0x219c01d80408097 0x1df42ca840103de)) (q (w 0x12c0b785070dd6 0x259c19781510e86 0x10ec462860b0092 0x186c65d88bb09f2) (w 0x5043c8849706ee 0x23440068155115e 0x9c00b876b008a 0xf4028800510fe))) (q (q (w 0x784011403b801e 0x9c4099807b02c6 0x9ac200825110ce 0x9b402d83450a02) (w 0x23ac01d8381118a 0xfa432c88e50982 0x5043c883e3023a 0x38c0a9884300be)) (q (w 0x150437a805d0e86 0x125c32e86730d52 0x1144688155115e 0x21fc01380170ed6) (w 0x3c01e8051000a 0x8e10c80228083 0x1be407480e10201 0x26944b086510cc2))))) (q (q (q (q (w 0xe0407186ad0d4a 0x1712024c54100be 0xcd42be860f1202 0x2dc08c82d70d3a) (w 0x2b9c66c404b8162 0x239438b86f50982 0x12c64c86590cba 0x2c04083e10b2e)) (q (w 0xd241a8848b1816 0x16c21580bd1516 0xe0402680e304da 0x1d0c1bb854100be) (w 0x1b1c23c404b82a2 0x2dc08a806b0982 0x8c0d540558162 0x3c0b7818109fe))) (q (q (w 0x16540f780968047 0x204011850b0dd6 0x104339848b0016 0xfa402a8c990cba) (w 0x1d0c024804b07c6 0x10ac24b803b02a2 0x2314136805b0c16 0xe0465d88bb09f2)) (q (w 0x55445787910a82 0x114468805f0282 0x5c3b58051001a 0x14013887f01c6) (w 0x187421f400b807a 0x9c4174857f0b8a 0xe04026826d00b6 0x38c260854100be)))) (q (q (q (w 0x10c649813c8047 0xddc01183e300f2 0x1743a1807b092e 0x239433986a90dea) (w 0x219c32c865d11d6 0x2bc06480cf1932 0x1e440aa88af0016 0x11446885410282)) (q (w 0x5c3b58051001a 0x14013887f01c6 0x192005c00f007a 0x504457879105f6) (w 0x210c00588d902aa 0x5c3b5804502a6 0x21fc0138cbb1176 0x16028803d000a))) (q (q (w 0xf4002801d1051 0xf44148031001e 0x15c2002c00f000a 0x2ea005c1fb01a2) (w 0x5e00783190276 0x54c0a487610f0e 0x1422f802102ba 0x7a40e681b6803b)) (q (w 0x50c24d81691736 0x117c010801f003a 0x4c002401d800a 0x54c24d875e8047) (w 0x7600e815d112e 0x20da013cbcb0009 0x140138031844a 0x7b2013c00f003a))))))))) (q (q (q (q (q (q (q (w 0x8943bd403b801e 0x5e007845f002e 0x1da201ec1550e91 0x5c01e800b02aa) (w 0x84003841d130a 0x644002801f08be 0xbb40058786807b 0xf44568599097e)) (q (w 0x117c010841d0322 0x14003801f01ca 0x52c00b8b6c8017 0x84003800b114e) (w 0x12fa005c00508be 0x6442cc877b05da 0x18c109884103ae 0x117c010800b044a))) (q (q (w 0x14003801f01ca 0x52c00b400b801e 0x52c11280c2802f 0x13bc00b879501b2) (w 0x7c22f80210c16 0x3c005800d000a 0x5e00782168017 0x7c0a1816901ed)) (q (w 0x89441d401f800a 0x7c00580168043 0x1400e8023004e 0x7e11288128017) (w 0x3c00e80050016 0x3c002801d0062 0x11c24580668017 0x3c002833b0abe)))) (q (q (q (w 0x54c24d8762803b 0x57401f4027914e 0x1400580231976 0x140038b811922) (w 0x1e541a484168063 0xccc64a80cd03d2 0x22b42f085351292 0x11c00e83790ae6)) (q (w 0x34305833b0abe 0x318a01ec00f000a 0x57401e88750936 0x8c0058cbb0062) (w 0x11a423587468063 0x8c0028cbb0062 0x57401340318016 0x9e00280070062))) (q (q (w 0x1d4a018c0cd1291 0x57440f81530936 0x32ec0104027804e 0x17040018023041a) (w 0x9c001c005000e 0x271a01ec00f0016 0x18f411285e10062 0x182c235833b0abe)) (q (w 0x7b40078005001a 0x22c29a8c950692 0x2c01380051976 0x840078023007a) (w 0x3c0138005000e 0xe0078002801b 0x20cc485801d1071 0x89400285f50856))))) (q (q (q (q (w 0x2c00180051976 0x3c013800d0046 0x9c00280070042 0x14013801f001e) (w 0x3c0028285001e 0x289a002c7d50007 0xc3e1400b8006 0x60404c80fa801b)) (q (w 0x148c0f881bf0036 0x2444a82f50f06 0x20d40f3800f0006 0x4340ae85eb0006) (w 0x3c090401b8006 0x32e40a681e8803b 0x9d45bc80d501e6 0x2c4434584b10692))) (q (q (w 0x18423a887100be 0x223c27784950632 0xefa011c00f0006 0x9e0048895087a) (w 0x148c00e81330045 0x9c4428095001e 0x1b6c005815b0e72 0x1c243838661134a)) (q (w 0x1e0c09f853f0bee 0x2254447883505ea 0x6c0ae80030012 0x26001810d0bd6) (w 0x41c095401b9616 0x56c3a1886f04e6 0x3c0a58791003a 0x2400d844111ae)))) (q (q (q (w 0x2112004c009001a 0x3c112815d0d02 0xac32a401b8012 0x6c0ae80030012) (w 0x57411288408037 0x6e00d8009001e 0x13940498bb701e1 0x3c0ed8008803b)) (q (w 0x9e1dd808c8047 0x20d2018c8890bde 0xf60078003044a 0x9a01fc02b1075) (w 0xf42f7803d111a 0xc8c06b8a908083 0x40c098404383fe 0x1a3c33e8663056e))) (q (q (w 0x2fc05a86450c7e 0x71c13184b30086 0x5941a68353043a 0x17c28c814b0212) (w 0x64441e883307da 0x44c112800f0b32 0x1704020800701ca 0xf42f7800f007a)) (q (w 0x3c07f8007007e 0x21140ab8024807f 0x1dec2f7800f108e 0x32ec41b814b0186) (w 0xfc020803d1066 0x271a012c02b0226 0x8c01080250056 0x6c004800700b6)))))) (q (q (q (q (q (w 0x57400f800f02ba 0x9aa004c00f0012 0x3c128401b801e 0x8600782d0803f) (w 0xd62011c00f0509 0x3c45b4025801e 0xfe0078194807b 0x1b2020c00f023d)) (q (w 0x3c1004043801e 0x3e0078176808b 0x11e45380070371 0x12600480030b95) (w 0x16fc5a1802101d5 0x309401588390006 0x22bc0018009110e 0x8600488ad0092))) (q (q (w 0x9c00180090a9d 0x221c02488af0042 0x10a010c0090006 0x3c06d801107f6) (w 0x2c46b401182d6 0x2e010838d0022 0x2c010838d0009 0xc4c1c681c8800b)) (q (w 0x6b2002c021000a 0x2e0018a27013e 0x1052008c0050042 0xc0f584a102a6) (w 0xc00987c28087 0x66c442404b8086 0x34c001804d8bde 0x31ac006804280a3)))) (q (q (q (w 0x44021804b00a2 0x160108003000a 0x363c980830ef5 0xc008c5eb00ad) (w 0x17a4025c0090087 0x20c1784051800a 0x14444880051086 0x146010838d0006)) (q (w 0x29a02ac00301f9 0x29a02bc0030026 0xc00583710542 0x228465d887e80b3) (w 0x15402b80590056 0x8400280510016 0x15e236883a80ab 0x92c02b80830ad9))) (q (q (w 0x144005800300aa 0x13a002c021000a 0x223c01088ab0942 0x2342005c003000a) (w 0x21040158083144e 0xc00280210016 0x2e12d872a800b 0xc40d838d1199)) (q (w 0x24002881f104e 0x846078c1e8043 0x1600280031036 0x22ba010c477008d) (w 0x11e00480490026 0xc44380210009 0x22ba010c009008e 0x8441c80490056))))) (q (q (q (q (w 0x6cc00c40218012 0x14c411585eb1722 0x1724171843b0b32 0x14010801108c2) (w 0x662f480090006 0x235c0418c371085 0x6444885ef008f 0x6601080130006)) (q (w 0x255402581370009 0x17a400c80050b82 0x11c00cc0030b92 0x22442f780210026) (w 0x6600980030032 0x6e07d801f0035 0x11e00185eb10e1 0x1261158777139d))) (q (q (w 0x165c29381891379 0xf2025c6fd059a 0x5e404880fb003e 0x12c00688450e62) (w 0x19444d2859d0092 0x14f45b287090e0e 0xcbc09f8be7008e 0xef41a38029005e)) (q (w 0x2ac001800f0a0e 0x142e080210c36 0x6427c81a3008a 0x66409381ba801b) (w 0x143c292852706c6 0x940cc801a803f 0x2f1c10480368037 0x235c0bc801f0036)))) (q (q (q (w 0xa45f38013001a 0x3c28383bd068e 0x8430d80ab0006 0x68c02280050b82) (w 0x4c3ea801909f2 0x28b4094400d8006 0x170400185eb1112 0xc008800d000a)) (q (w 0x54c2ba400f8012 0x34002800908ee 0x6632b88d68023 0x19dc10380850ded) (w 0x123423185150dd2 0x1eda00dc0830322 0x14d400d877b0282 0x210c41d80c70b32))) (q (q (w 0x3c00880190106 0x3400285c10012 0xcc006400f8042 0x10c008c00f000e) (w 0x20c421401b8012 0x1c008801b0032 0x3e0108009001e 0x11dc06980118bd2)) (q (w 0x14007800d0006 0x20d40158890801b 0x6c2f7800e8037 0x36001800d0022) (w 0x2214438800103cd 0x600685eb0006 0x3e00180131121 0x17bc0f580270159))))))) (q (q (q (q (q (w 0x3c001800d0023 0xac41a400f8002 0xc448824b08ee 0x7e11188a08037) (w 0x400d80030021 0x6002800d001e 0x3e001800d0905 0xc00781f5144d)) (q (w 0x3400180a70012 0x1212008c013001f 0x6e2fa801f03ba 0xeec00a84770195) (w 0x3c00d800703d6 0x8400680010022 0x6f200ac003000a 0x1c00d80151976))) (q (q (w 0x140018011001e 0x2242000c001001a 0x304457400d80ee 0x462f7800c801f) (w 0x400185eb0019 0x640018010802b 0x54000800f0942 0x17bc00c40118012)) (q (w 0x4460a88430106 0x34004800f002a 0x3413280030002 0x4c006c0010006) (w 0x240a48016801f 0x22340064011801a 0x26b40208c248027 0x443c384e501aa)))) (q (q (q (w 0x221c00680011166 0x19bc4b980090006 0x644009887513de 0x3400388a70a6a) (w 0x1400488390442 0x57c6124013801e 0x3400285c10026 0x1e1c2728003110e)) (q (w 0x2400088b30022 0x4c2f7825c8027 0xc44388b30022 0x7a2008c0010012) (w 0x69c07c84af0306 0x4e01f801d039a 0x225400484a10d31 0x44000800d0006))) (q (q (w 0xac000884715f6 0x118c0054015801a 0x540db800b8b82 0x4c002800d0022) (w 0x118c00380030016 0x134400285c104b2 0x446358b9f00a6 0x80a005c015001a)) (q (w 0x4e2e084ed01de 0x291c22b85dd0069 0x20cc0c8801301aa 0x14c16f800b1076) (w 0x9645cf84d118d6 0x44231802b002a 0x1c00780050b82 0xc34d4005801a))))) (q (q (q (w 0x2e002800d0012 0xc01c86991129 0x1400680010012 0x1e1465d87808003) (w 0x5243c440118292 0x13432b40118022 0x146358011007e 0x4001800f000e)) (q (w 0x6f400680090016 0xc008803f0cae 0x463580050012 0x34003800f0016) (w 0xec65d84848003 0x1c63580030062 0x34002800b0002 0xc0864001801e))) (q (q (w 0x217441540058002 0x20a401588130bde 0x207c001881b000a 0x224000c0090002) (w 0xc0168834800b 0x210a001c0050002 0x1400085eb005a 0x80230006)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h44 h58 h59 h64 h92 h110 h114 h123 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2614025 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4040,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1133 21),Z2048,(R u121 Z3138 121)⟩,⟨⟨Z335,Z4112,Z335,Z335⟩,(R u92 Z1421 92),(R u110 (R u101 Z2311 101) 110),Z3568⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1595,(R u114 Z2583 114),Z3860⟩,⟨(R u114 Z927 114),(R Z1843 u44 44),Z2769,Z3969⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4058,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1200,(R u121 Z2100 121),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4130,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1481 85),(R u110 Z2371 110),Z3641⟩,⟨(R u110 Z715 110),Z1659,Z2636,Z3886⟩,⟨Z981,(R u101 Z1891 101),Z2824,Z3986⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4075,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1228,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3322⟩,⟨⟨(R u12 Z475 12),Z4154,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1533,Z2394,Z3715⟩,⟨(R u16 (R u12 Z778 12) 16),(R u114 Z1755 114),Z2666,Z3914⟩,⟨Z1027,(R u110 (R u101 Z1939 101) 110),Z2859,Z4007⟩⟩,⟨⟨⟨Z174,Z4095,Z174,Z174⟩,(R u92 Z1315 92),Z2254,Z3439⟩,⟨(R u12 Z521 12),Z1559,Z2425,Z3784⟩,⟨(R u16 Z801 16),Z1801,(R u114 Z2688 114),Z3952⟩,⟨Z1076,Z2009,(R u121 Z2942 121),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4045,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1159 85),Z2052,Z3155⟩,⟨⟨(R Z347 u69 69),Z4117,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u92 Z1427 92),(R u101 Z2322 101),Z3578⟩,⟨Z648,Z1599,(R (R u114 Z2591 114) u122 122),Z3864⟩,⟨Z936,Z1849,(R u114 Z2792 114),Z3974⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4062,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1215,Z2112,Z3251⟩,⟨⟨(R u65 Z449 65),Z4135,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1488 85),(R u110 Z2375 110),Z3656⟩,⟨(R u16 Z730 16),(R u101 (R u65 Z1698 65) 101),(R Z2644 u123 123),Z3899⟩,⟨Z989,(R u101 Z1898 101),Z2840,Z3992⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4079,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1232,Z2201,Z3328⟩,⟨⟨Z495,Z4158,Z495,Z495⟩,Z1539,Z2409,Z3721⟩,⟨(R u16 (R u12 Z783 12) 16),Z1765,(R u114 Z2676 114),Z3940⟩,⟨Z1038,(R u37 Z1971 37),(R Z2884 u64 64),Z4011⟩⟩,⟨⟨⟨Z183,Z4099,Z183,Z183⟩,(R u92 Z1328 92),Z2261,Z3489⟩,⟨Z532,Z1566,Z2429,Z3792⟩,⟨(R u85 (R u65 Z868 65) 85),Z1811,Z2693,Z3957⟩,⟨(R u85 Z1103 85),Z2023,(R u58 (R u57 Z2947 57) 58),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4049,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1169 85),Z2056,(R u110 Z3192 110)⟩,⟨⟨(R Z400 u80 80),Z4121,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u92 Z1435 92),(R u110 Z2361 110),Z3613⟩,⟨(R Z669 u69 69),Z1604,Z2613,Z3874⟩,⟨Z945,Z1866,(R u114 Z2797 114),Z3978⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4066,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1220,Z2152,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u12 Z460 12),Z4139,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1500,Z2382,Z3663⟩,⟨Z766,Z1723,Z2652,Z3903⟩,⟨(R Z1014 u28 28),(R Z1931 u46 46),Z2850,Z3996⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4083,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u121 Z1268 121),(R Z2217 u123 123),Z3339⟩,⟨⟨(R Z506 u76 76),Z4162,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1543,Z2414,Z3752⟩,⟨(R u16 (R u12 Z788 12) 16),Z1774,Z2680,Z3944⟩,⟨(R u85 Z1062 85),(R u101 Z1987 101),(R Z2907 u128 128),Z4015⟩⟩,⟨⟨⟨Z284,Z4103,Z284,Z284⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z2273 u76 76),Z3510⟩,⟨Z555,Z1583,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3827⟩,⟨Z894,Z1818,(R u37 (R u21 Z2716 21) 37),Z3961⟩,⟨(R u85 Z1107 85),Z2030,(R u58 (R u57 Z2953 57) 58),Z4032⟩⟩⟩,⟨⟨⟨⟨Z35,Z4053,Z35,Z35⟩,Z1182,Z2062,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R Z404 u80 80),Z4126,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u92 (R Z1445 u76 76) 92),(R u110 Z2367 110),Z3619⟩,⟨(R u16 Z683 16),(R (R Z1628 u28 28) u64 64),(R Z2619 u59 59),Z3881⟩,⟨Z969,Z1870,Z2811,Z3982⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4070,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1224,(R Z2167 u122 122),Z3317⟩,⟨⟨(R u12 Z471 12),Z4150,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1527,Z2389,Z3677⟩,⟨(R Z773 u80 80),(R u114 Z1750 114),Z2656,Z3907⟩,⟨(R u92 Z1020 92),(R u101 Z1935 101),Z2854,Z4000⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4089,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u121 Z1280 121),(R Z2222 u123 123),Z3432⟩,⟨⟨(R u12 Z516 12),Z4166,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1547,Z2418,Z3760⟩,⟨(R u16 (R u12 Z794 12) 16),Z1797,(R u114 Z2684 114),Z3948⟩,⟨(R u85 Z1068 85),(R u101 Z1997 101),(R Z2911 u128 128),Z4019⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4108,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u92 Z1372 92),(R (R (R Z2299 u41 41) u46 46) u61 61),Z3517⟩,⟨(R Z559 u76 76),Z1588,(R u121 (R u114 Z2516 114) 121),Z3831⟩,⟨(R u114 Z922 114),(R Z1839 u44 44),(R u101 (R u85 Z2746 85) 101),Z3965⟩,⟨(R u85 Z1111 85),Z2044,(R u92 Z3098 92),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4041,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1142 21),Z2049,(R u121 Z3143 121)⟩,⟨⟨Z336,Z4113,Z336,Z336⟩,(R u92 Z1422 92),(R u101 Z2313 101),Z3572⟩,⟨(R Z640 u5 5),Z1596,(R u114 Z2586 114),Z3861⟩,⟨(R u114 Z928 114),(R Z1844 u44 44),(R Z2778 u50 50),Z3970⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4059,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1201,(R u121 Z2102 121),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4131,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1482 85),(R u110 Z2372 110),Z3652⟩,⟨(R u110 Z717 110),(R u37 (R u1 Z1666 1) 37),Z2639,Z3896⟩,⟨Z982,(R u101 Z1894 101),Z2837,Z3987⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4076,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1229,(R (R Z2195 u44 44) u59 59),Z3323⟩,⟨⟨Z484,Z4155,Z484,Z484⟩,Z1536,Z2399,Z3716⟩,⟨(R u16 Z780 16),(R u114 Z1757 114),Z2667,Z3915⟩,⟨(R u92 Z1029 92),(R u110 (R u101 Z1940 101) 110),Z2875,Z4008⟩⟩,⟨⟨⟨Z177,Z4096,Z177,Z177⟩,(R u92 Z1316 92),Z2255,Z3445⟩,⟨(R u12 Z522 12),Z1560,Z2426,Z3787⟩,⟨(R u21 (R u1 Z836 1) 21),Z1808,(R u114 Z2689 114),Z3954⟩,⟨(R u21 Z1077 21),Z2011,(R u121 Z2943 121),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4046,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1166 85),Z2053,Z3158⟩,⟨⟨(R Z352 u69 69),Z4118,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u92 Z1429 92),(R u110 Z2356 110),Z3579⟩,⟨Z650,Z1600,(R (R u114 Z2592 114) u122 122),Z3866⟩,⟨Z941,Z1853,Z2794,Z3975⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4063,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1216,Z2117,Z3252⟩,⟨⟨(R u65 Z450 65),Z4136,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1490 85),(R u110 Z2377 110),Z3658⟩,⟨Z761,(R u101 (R u65 Z1703 65) 101),(R Z2645 u123 123),Z3900⟩,⟨(R Z1010 u28 28),(R u101 (R Z1904 u69 69) 101),Z2841,Z3993⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4080,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1233,Z2205,Z3333⟩,⟨⟨Z502,Z4159,Z502,Z502⟩,Z1540,Z2411,Z3722⟩,⟨(R u16 (R u12 Z784 12) 16),Z1770,(R u114 Z2677 114),Z3941⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1983,(R Z2885 u64 64),Z4012⟩⟩,⟨⟨⟨Z186,Z4100,Z186,Z186⟩,(R Z1339 u122 122),Z2263,Z3495⟩,⟨Z550,Z1571,Z2430,Z3816⟩,⟨(R u85 (R u65 Z873 65) 85),Z1813,Z2698,Z3958⟩,⟨(R u85 Z1104 85),Z2025,(R u58 (R u57 Z2949 57) 58),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4050,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1170 85),Z2057,Z3193⟩,⟨⟨(R Z401 u80 80),Z4122,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u92 Z1438 92),(R u110 Z2362 110),Z3614⟩,⟨Z671,Z1606,(R (R Z2615 u49 49) u59 59),Z3875⟩,⟨Z954,Z1867,(R u114 Z2798 114),Z3979⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4067,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1221,(R u110 Z2154 110),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u12 Z462 12),Z4140,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1512,Z2385,Z3665⟩,⟨Z767,Z1727,Z2653,Z3904⟩,⟨(R Z1015 u28 28),(R u101 Z1932 101),Z2851,Z3997⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4084,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1271 121),(R Z2219 u123 123),Z3341⟩,⟨⟨(R Z507 u76 76),Z4163,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1544,Z2415,Z3756⟩,⟨(R u16 (R u12 Z789 12) 16),Z1775,Z2681,Z3945⟩,⟨(R u85 Z1064 85),(R u101 Z1988 101),Z2908,Z4016⟩⟩,⟨⟨⟨Z285,Z4104,Z285,Z285⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z2274 u76 76),Z3512⟩,⟨Z556,Z1585,Z2466,Z3828⟩,⟨Z897,Z1819,(R u101 (R u85 Z2736 85) 101),Z3962⟩,⟨(R u85 Z1108 85),Z2031,(R u58 (R u57 Z2956 57) 58),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4054,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1189,Z2063,Z3211⟩,⟨⟨(R Z405 u80 80),Z4127,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u92 (R Z1446 u76 76) 92),(R u110 Z2368 110),Z3620⟩,⟨(R u110 Z704 110),(R u92 Z1637 92),Z2626,Z3883⟩,⟨Z971,(R u37 (R Z1888 u5 5) 37),Z2813,Z3983⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4072,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1225,Z2170,Z3318⟩,⟨⟨(R u12 Z472 12),Z4151,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1529,Z2390,Z3680⟩,⟨(R Z774 u80 80),(R u114 Z1752 114),Z2657,Z3908⟩,⟨Z1021,(R u110 (R u101 Z1936 101) 110),Z2855,Z4003⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4090,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1282,Z2250,Z3433⟩,⟨⟨(R u12 Z518 12),Z4167,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1550,Z2420,Z3762⟩,⟨(R u16 (R u12 Z795 12) 16),Z1798,(R u114 Z2685 114),Z3949⟩,⟨(R u85 Z1069 85),(R u101 Z1998 101),(R u121 Z2939 121),Z4020⟩⟩,⟨⟨⟨Z331,Z4109,Z331,Z331⟩,(R u92 Z1373 92),(R u110 (R u101 Z2304 101) 110),Z3521⟩,⟨(R Z562 u76 76),Z1589,(R u114 Z2571 114),Z3832⟩,⟨(R u114 Z924 114),(R Z1840 u44 44),Z2753,Z3966⟩,⟨(R u85 Z1112 85),Z2045,(R (R (R Z3099 u122 122) u123 123) u128 128),Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4043,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1156 85),Z2050,(R u121 Z3144 121)⟩,⟨⟨Z343,Z4114,Z343,Z343⟩,(R u92 Z1424 92),(R u101 Z2317 101),Z3575⟩,⟨Z645,Z1597,(R (R u114 Z2588 114) u122 122),Z3862⟩,⟨(R u114 Z929 114),Z1845,(R u114 Z2790 114),Z3971⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4060,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1206,(R u121 Z2106 121),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4132,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1484 85),(R u110 Z2373 110),Z3653⟩,⟨(R Z718 u80 80),(R u37 (R u1 Z1672 1) 37),(R Z2641 u123 123),Z3897⟩,⟨Z983,(R u101 Z1895 101),Z2838,Z3988⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4077,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1230,Z2198,Z3325⟩,⟨⟨Z491,Z4156,Z491,Z491⟩,Z1537,Z2401,Z3718⟩,⟨(R u16 Z781 16),(R u114 Z1758 114),(R u114 Z2674 114),Z3916⟩,⟨(R u92 Z1032 92),(R u101 Z1941 101),(R Z2880 u64 64),Z4009⟩⟩,⟨⟨⟨Z179,Z4097,Z179,Z179⟩,(R u92 Z1325 92),Z2257,Z3470⟩,⟨Z528,Z1563,Z2427,Z3789⟩,⟨(R u21 (R u1 Z842 1) 21),Z1809,Z2690,Z3955⟩,⟨(R u21 Z1080 21),Z2016,(R u121 Z2944 121),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4047,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1167 85),Z2054,(R u58 Z3176 58)⟩,⟨⟨Z353,Z4119,Z353,Z353⟩,(R u92 Z1431 92),(R u110 Z2358 110),Z3591⟩,⟨(R Z666 u69 69),Z1601,(R (R u114 Z2593 114) u122 122),Z3868⟩,⟨Z943,Z1855,Z2795,Z3976⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4064,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1217,(R (R (R Z2139 u41 41) u44 44) u46 46),Z3257⟩,⟨⟨Z455,Z4137,Z455,Z455⟩,(R u85 Z1493 85),(R u110 Z2379 110),Z3660⟩,⟨Z762,(R u101 (R u65 Z1704 65) 101),(R Z2646 u123 123),Z3901⟩,⟨(R Z1011 u28 28),(R u37 Z1906 37),Z2842,Z3994⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4081,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1234,Z2211,Z3335⟩,⟨⟨Z504,Z4160,Z504,Z504⟩,Z1541,Z2412,Z3724⟩,⟨(R u16 Z786 16),Z1771,Z2678,Z3942⟩,⟨(R u85 Z1060 85),(R u101 Z1985 101),Z2889,Z4013⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4101,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1341,Z2266,Z3498⟩,⟨Z551,Z1572,Z2432,Z3823⟩,⟨(R u85 (R u65 Z875 65) 85),Z1814,Z2700,Z3959⟩,⟨(R u85 Z1105 85),Z2028,(R u58 (R u57 Z2950 57) 58),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4051,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1171 85),Z2058,(R u110 Z3194 110)⟩,⟨⟨Z402,Z4123,Z402,Z402⟩,(R u92 (R Z1441 u76 76) 92),(R u110 Z2365 110),Z3616⟩,⟨(R u16 Z672 16),(R u16 Z1609 16),(R (R Z2616 u49 49) u59 59),Z3878⟩,⟨Z956,Z1868,Z2803,Z3980⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4068,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1222,(R u110 Z2156 110),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u12 Z463 12),Z4148,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1516,Z2386,Z3668⟩,⟨(R Z771 u80 80),(R Z1737 u50 50),Z2654,Z3905⟩,⟨(R u92 Z1017 92),(R u110 (R u101 Z1933 101) 110),Z2852,Z3998⟩⟩,⟨⟨⟨Z141,Z4085,Z141,Z141⟩,(R u121 Z1274 121),(R Z2220 u123 123),Z3417⟩,⟨⟨Z512,Z4164,Z512,Z512⟩,Z1545,Z2416,Z3758⟩,⟨(R u16 (R u12 Z790 12) 16),Z1785,Z2682,Z3946⟩,⟨(R u85 Z1065 85),(R u101 Z1995 101),(R Z2909 u128 128),Z4017⟩⟩,⟨⟨⟨Z287,Z4105,Z287,Z287⟩,(R (R Z1366 u28 28) u59 59),(R Z2275 u76 76),Z3514⟩,⟨Z557,Z1586,(R u110 Z2472 110),Z3829⟩,⟨(R Z906 u50 50),Z1822,(R u101 (R u85 Z2742 85) 101),Z3963⟩,⟨(R u85 Z1109 85),Z2042,Z3052,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4055,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1195,(R u121 Z2093 121),Z3231⟩,⟨⟨(R u65 Z434 65),Z4128,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1470 u25 25) u61 61),(R u110 Z2369 110),Z3632⟩,⟨(R u110 Z706 110),(R u92 Z1643 92),Z2627,Z3884⟩,⟨Z972,(R u101 Z1889 101),Z2814,Z3984⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4073,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1226,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3319⟩,⟨⟨(R u12 Z473 12),Z4152,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1530,Z2391,Z3707⟩,⟨(R Z775 u80 80),Z1753,Z2664,Z3909⟩,⟨(R u92 Z1023 92),(R u101 Z1937 101),Z2856,Z4004⟩⟩,⟨⟨⟨Z160,Z4092,Z160,Z160⟩,Z1288,Z2251,Z3436⟩,⟨(R u12 Z519 12),Z1551,Z2421,Z3763⟩,⟨(R u16 (R u12 Z796 12) 16),Z1799,(R u114 Z2686 114),Z3950⟩,⟨(R u85 Z1073 85),(R u101 Z1999 101),(R u121 Z2940 121),Z4021⟩⟩,⟨⟨⟨Z333,Z4110,Z333,Z333⟩,(R u92 Z1375 92),(R u110 (R u101 Z2307 101) 110),Z3524⟩,⟨(R u16 (R u12 Z566 12) 16),Z1591,(R u114 Z2577 114),Z3858⟩,⟨(R u114 Z925 114),Z1841,Z2767,Z3967⟩,⟨Z1128,Z2046,(R u121 Z3132 121),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4044,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1158 85),Z2051,(R u121 Z3150 121)⟩,⟨⟨Z346,Z4115,Z346,Z346⟩,(R u92 Z1425 92),(R u101 Z2320 101),Z3577⟩,⟨Z647,Z1598,(R (R u114 Z2589 114) u122 122),Z3863⟩,⟨Z930,Z1846,(R u114 Z2791 114),Z3972⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4061,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1214,(R u121 Z2109 121),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u65 Z447 65),Z4134,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1487 85),(R u110 Z2374 110),Z3654⟩,⟨Z724,(R u101 (R u65 Z1692 65) 101),(R Z2642 u123 123),Z3898⟩,⟨Z985,(R u101 Z1896 101),Z2839,Z3991⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4078,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1231,Z2200,Z3327⟩,⟨⟨Z492,Z4157,Z492,Z492⟩,Z1538,Z2406,Z3719⟩,⟨(R u16 (R u12 Z782 12) 16),Z1760,(R u114 Z2675 114),Z3917⟩,⟨(R u92 Z1033 92),(R u37 Z1969 37),(R Z2881 u64 64),Z4010⟩⟩,⟨⟨⟨Z180,Z4098,Z180,Z180⟩,(R u92 Z1326 92),Z2260,Z3488⟩,⟨Z531,Z1565,Z2428,Z3791⟩,⟨(R u85 (R u65 Z862 65) 85),Z1810,Z2691,Z3956⟩,⟨(R u21 Z1081 21),Z2017,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4048,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1168 85),Z2055,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z391,Z4120,Z391,Z391⟩,(R u92 Z1433 92),(R u110 Z2359 110),Z3603⟩,⟨(R Z668 u69 69),Z1602,Z2594,Z3873⟩,⟨Z944,Z1865,(R u114 Z2796 114),Z3977⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4065,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1218,(R u110 Z2144 110),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z459,Z4138,Z459,Z459⟩,Z1496,(R u110 Z2380 110),Z3661⟩,⟨Z764,Z1712,Z2647,Z3902⟩,⟨(R Z1013 u28 28),(R u37 Z1911 37),Z2849,Z3995⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4082,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 Z1265 121),Z2214,Z3337⟩,⟨⟨Z505,Z4161,Z505,Z505⟩,Z1542,Z2413,Z3737⟩,⟨(R u16 Z787 16),Z1773,Z2679,Z3943⟩,⟨(R u85 Z1061 85),(R u101 Z1986 101),(R Z2906 u128 128),Z4014⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4102,(R Z191 u76 76),(R Z191 u76 76)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2271 u76 76),Z3508⟩,⟨Z554,Z1582,Z2435,Z3826⟩,⟨Z883,Z1817,(R u37 (R u21 Z2710 21) 37),Z3960⟩,⟨(R u85 Z1106 85),Z2029,(R u58 (R u57 Z2952 57) 58),Z4031⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4052,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1180,Z2061,(R u110 Z3204 110)⟩,⟨⟨(R Z403 u80 80),Z4124,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u92 (R Z1444 u76 76) 92),(R u110 Z2366 110),Z3617⟩,⟨(R u16 Z682 16),(R u16 Z1614 16),(R (R Z2618 u49 49) u59 59),Z3880⟩,⟨Z962,Z1869,Z2806,Z3981⟩⟩,⟨⟨⟨Z87,Z4069,Z87,Z87⟩,Z1223,(R u110 Z2161 110),(R Z3263 u123 123)⟩,⟨⟨(R u12 Z470 12),Z4149,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1526,Z2388,Z3670⟩,⟨(R Z772 u80 80),Z1749,Z2655,Z3906⟩,⟨Z1018,(R u101 Z1934 101),Z2853,Z3999⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4086,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u121 Z1277 121),(R Z2221 u123 123),Z3420⟩,⟨⟨(R u12 Z515 12),Z4165,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1546,Z2417,Z3759⟩,⟨(R u16 Z792 16),Z1796,Z2683,Z3947⟩,⟨(R u85 Z1066 85),(R u101 Z1996 101),(R Z2910 u128 128),Z4018⟩⟩,⟨⟨⟨Z288,Z4107,Z288,Z288⟩,(R u92 Z1369 92),Z2276,Z3515⟩,⟨Z558,Z1587,(R (R Z2486 u80 80) u128 128),Z3830⟩,⟨(R Z908 u50 50),Z1831,(R u101 (R u85 Z2745 85) 101),Z3964⟩,⟨(R u85 Z1110 85),Z2043,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4056,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1199,(R u121 Z2096 121),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4129,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1475 85),(R u110 Z2370 110),Z3639⟩,⟨(R u110 Z707 110),(R (R Z1656 u80 80) u128 128),Z2630,Z3885⟩,⟨Z980,(R u101 Z1890 101),Z2815,Z3985⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4074,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1227,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3321⟩,⟨⟨(R u12 Z474 12),Z4153,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1532,Z2392,Z3708⟩,⟨Z776,(R u114 Z1754 114),Z2665,Z3913⟩,⟨(R u92 Z1026 92),(R u101 Z1938 101),Z2858,Z4006⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4093,(R u12 Z161 12),(R u12 Z161 12)⟩,(R (R Z1309 u25 25) u28 28),Z2252,Z3437⟩,⟨(R u12 Z520 12),Z1553,Z2424,Z3764⟩,⟨(R u16 Z797 16),Z1800,(R u114 Z2687 114),Z3951⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2000 101),(R u121 Z2941 121),Z4022⟩⟩,⟨⟨⟨Z334,Z4111,Z334,Z334⟩,(R Z1393 u123 123),(R u110 (R u101 Z2310 101) 110),Z3545⟩,⟨(R u16 (R u12 Z570 12) 16),Z1592,(R u114 Z2580 114),Z3859⟩,⟨Z926,(R Z1842 u44 44),Z2768,Z3968⟩,⟨(R u21 Z1131 21),Z2047,(R u121 Z3137 121),Z4039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
