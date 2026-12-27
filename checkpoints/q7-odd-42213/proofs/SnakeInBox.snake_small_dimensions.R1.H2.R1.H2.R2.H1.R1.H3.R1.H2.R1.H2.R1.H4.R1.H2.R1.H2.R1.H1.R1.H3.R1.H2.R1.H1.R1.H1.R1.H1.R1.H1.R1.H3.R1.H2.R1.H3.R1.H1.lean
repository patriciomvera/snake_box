import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s1267724 : Store4 := (node (node (node (node (node (lf 57349) (lf 7315267629) (lf 7449731143) (lf 3178773)) (node (lf 26939175854089) (lf 3959857203) (lf 6375989279) (lf 3277149)) (node (lf 102815008792731) (lf 33538661785629) (lf 62129453998121) (lf 100066161770526)) (node (lf 10805813401) (lf 5167980613) (lf 9445818464106941382832) (lf 10805813401))) (node (node (lf 11074117765) (lf 4228259887) (lf 12396716465226540220488) (lf 3211559)) (node (lf 10335977619) (lf 3691405351) (lf 1153043565163184288) (lf 3285391)) (node (lf 51129237020685) (lf 69823350956079) (lf 136905372803273) (lf 100067638165556)) (node (lf 125905692598437) (lf 6912794631) (lf 2089087) (lf 125905692598437))) (node (node (lf 22541666230281) (lf 16040452263) (lf 6174572564) (lf 3195197)) (node (lf 86321931657349) (lf 136901614297257) (lf 1892455) (lf 105562780467216)) (node (lf 4228112411) (lf 140200686117023) (lf 69826572574767) (lf 125357211287616)) (node (lf 100616656707719) (lf 8560262142083443769540) (lf 2105473) (lf 100616656707719))) (node (node (lf 7379454313395251101828) (lf 62125695639569) (lf 549490837760466970) (lf 3211591)) (node (lf 1677893641) (lf 4228341811) (lf 1908841) (lf 131951596797976)) (node (lf 35736342700049) (lf 70922862567457) (lf 1974385) (lf 1966192)) (node (lf 101716168335497) (lf 6241787981) (lf 3195139) (lf 101716168335497)))) (node (node (node (lf 1204359) (lf 4094009357) (lf 4058707078566841466894) (lf 3293463)) (node (lf 44532435656713) (lf 1482805) (lf 14967070879) (lf 3318163)) (node (lf 120407194820755) (lf 106115557187741) (lf 128108608659625) (lf 126454441230366)) (node (lf 12953329817) (lf 5167947781) (lf 811059) (lf 12953329817))) (node (node (lf 4764803079) (lf 3154436111) (lf 16174948559) (lf 3162411)) (node (lf 3556941843) (lf 104465954168998) (lf 194620404039779) (lf 3187075)) (node (lf 3394471143134332141580) (lf 69823216672815) (lf 9150666052578913616040) (lf 126455917625396)) (node (lf 1026915284316102788) (lf 113263121064070) (lf 69826438225983) (lf 1026915284316102788))) (node (node (lf 79791760533807327459983364) (lf 8781505959783715618958) (lf 770118) (lf 3326269)) (node (lf 204819) (lf 101716973658265) (lf 61029808136231) (lf 131951059927056)) (node (lf 855771900802187406) (lf 105015642808479) (lf 13503521126143398363182) (lf 139650862661696)) (node (lf 1035923583082487942) (lf 8560262142083443769480) (lf 70926621089857) (lf 1035923583082487942))) (node (node (lf 86321394720901) (lf 106114751783057) (lf 122060556427418) (lf 3162443)) (node (lf 972865490711117960) (lf 8254873627) (lf 57731273498665) (lf 92369446043676)) (node (lf 10625612834976808763408) (lf 576496490592567328) (lf 70926083956785) (lf 10625612834976808763408)) (node (lf 8560081976655523119240) (lf 5167947789) (lf 3293443) (lf 8560081976655523119240)))) (node (node (node (lf 4630585349) (lf 11879686285) (lf 14966972615) (lf 3178785)) (node (lf 2951695242168969035784) (lf 33538661720085) (lf 1144036915530023070) (lf 3309923)) (node (lf 18143888236565) (lf 864795044787683500) (lf 136904835915977) (lf 98967321215016)) (node (lf 29139809902597) (lf 125907571875973) (lf 1876149) (lf 29139809902597))) (node (node (lf 9597689991) (lf 7449468943) (lf 16174948557) (lf 3309867)) (node (lf 1677893637) (lf 12752183462) (lf 55531981545509) (lf 3309947)) (node (lf 8117414157133615939724) (lf 106115691405495) (lf 1639371844329504812) (lf 105565330604086)) (node (lf 56628540153895) (lf 40136939708425) (lf 576530578674532414) (lf 56628540153895))) (node (node (lf 110511187370119) (lf 62125695688745) (lf 136903761928345) (lf 3326271)) (node (lf 253971) (lf 136901614182553) (lf 495453140528185382) (lf 86871619387416)) (node (lf 1318945) (lf 9371810785588751548590) (lf 132507192058063) (lf 1638472)) (node (lf 22542605918217) (lf 745551) (lf 141304358904001) (lf 22542605918217))) (node (node (lf 9961593105863934074886) (lf 132503030833321) (lf 1567303803656044572) (lf 3293515)) (node (lf 7969822190145161560200) (lf 104466222637210) (lf 66528037642341) (lf 109961632350236)) (node (lf 10805829789) (lf 106115288670369) (lf 4722875450107657584688) (lf 10805829789)) (node (lf 483375) (lf 14832738501) (lf 3178761) (lf 483375)))) (node (node (node (lf 4630814725) (lf 15906349229) (lf 1712209) (lf 3178789)) (node (lf 1204243) (lf 32988905898004) (lf 17248755921) (lf 3244397)) (node (lf 51131384569883) (lf 69823350956091) (lf 132506789388457) (lf 125355600674856)) (node (lf 55528894275589) (lf 5302198343) (lf 8523833435) (lf 55528894275589))) (node (node (lf 891803995215036551) (lf 11879702671) (lf 16174948497) (lf 3195187)) (node (lf 3556941829) (lf 106115288719529) (lf 486445941139456036) (lf 85771570872336)) (node (lf 2214846479) (lf 106115691372703) (lf 1957999) (lf 131953610063926)) (node (lf 10847144907794660253702) (lf 468414498119122952) (lf 140754603065534) (lf 10847144907794660253702))) (node (node (lf 110511187435657) (lf 62125695672361) (lf 8255152219) (lf 3260741)) (node (lf 450567) (lf 4228358203) (lf 130857454854310) (lf 105563317338136)) (node (lf 35736342749201) (lf 35738356260897) (lf 140203773452463) (lf 1867876)) (node (lf 468396903785332744) (lf 1794255) (lf 17249018049) (lf 468396903785332744))) (node (node (lf 96217938911367) (lf 132504104607913) (lf 1826911) (lf 3293521)) (node (lf 10404368998033204142098) (lf 33539064504349) (lf 66527500738601) (lf 1277980)) (node (lf 106113677910161) (lf 9445602264933595480224) (lf 9445818464107210014928) (lf 106113677910161)) (node (lf 1417261) (lf 1695823) (lf 3244301) (lf 1417261))))) (node (node (node (node (lf 155653) (lf 4094009381) (lf 5302181903) (lf 3227925)) (node (lf 44531361898505) (lf 3557187603) (lf 8523603999) (lf 3293533)) (node (lf 120407194837147) (lf 11658630518499585654812) (lf 66527500509225) (lf 105563719991326)) (node (lf 10805813393) (lf 6778593349) (lf 9445818463007429755056) (lf 10805813393))) (node (node (lf 13221601413) (lf 3288719375) (lf 12396576851988690042896) (lf 3227943)) (node (lf 1220629) (lf 4228309031) (lf 1153043564894748832) (lf 3309935)) (node (lf 51131384569877) (lf 69823350956063) (lf 136905372803241) (lf 105565196386356)) (node (lf 99517145063557) (lf 12027736546106405347334) (lf 70927023824991) (lf 99517145063557))) (node (node (lf 40134926016521) (lf 12819226767) (lf 753684) (lf 3244349)) (node (lf 99516339658901) (lf 136901614297241) (lf 61029942616135) (lf 109960827043856)) (node (lf 4228112399) (lf 105015911309471) (lf 69826438291535) (lf 126456722931776)) (node (lf 127005875314855) (lf 7969930299079227113608) (lf 70927023808625) (lf 127005875314855))) (node (node (lf 24740957921293) (lf 62126769446929) (lf 14967087323) (lf 3227975)) (node (lf 17593863929864) (lf 4228341787) (lf 62129454243941) (lf 1245208)) (node (lf 10625473221738958618640) (lf 70922862469153) (lf 62129856946257) (lf 139654083887216)) (node (lf 128105521160359) (lf 7315529805) (lf 3227907) (lf 128105521160359)))) (node (node (node (lf 9798992004) (lf 7315365933) (lf 14966989007) (lf 3326231)) (node (lf 2951623176328392572936) (lf 33538661834789) (lf 17114587343) (lf 3342687)) (node (lf 120409073901723) (lf 106115557138605) (lf 136905372803303) (lf 131951999451166)) (node (lf 1351717) (lf 6778560517) (lf 8188084274) (lf 1351717))) (node (node (lf 319495) (lf 7449468967) (lf 14027448465) (lf 3195179)) (node (lf 29139004497941) (lf 104465954168998) (lf 1876069) (lf 3219847)) (node (lf 6936696433977169445004) (lf 69823216607263) (lf 62129722662989) (lf 131953475846196)) (node (lf 1368103) (lf 126457663250566) (lf 576530579479969886) (lf 1368103))) (node (node (lf 79791760605864921497911300) (lf 1450033) (lf 16711885001) (lf 3162431)) (node (lf 253977) (lf 136901614280857) (lf 495453140528414790) (lf 1179664)) (node (lf 999887088878043278) (lf 140200551833775) (lf 13503584177088541343790) (lf 125357748158536)) (node (lf 1035927981531652230) (lf 8560262142083443753096) (lf 1729453183866896448) (lf 1035927981531652230))) (node (node (lf 95118293082253) (lf 132504104607919) (lf 1810525) (lf 3195211)) (node (lf 972878685320454292) (lf 4501284810151336230938) (lf 66528037642343) (lf 98966515908636)) (node (lf 10625612834976674545680) (lf 4722659250934311682080) (lf 4722875450107926216784) (lf 10625612834976674545680)) (node (lf 8560118009301034107016) (lf 7315628109) (lf 3318163) (lf 8560118009301034107016)))) (node (node (node (lf 4630618117) (lf 15906250925) (lf 16040714439) (lf 3211553)) (node (lf 114908697059465) (lf 32988906012708) (lf 17248805073) (lf 3342691)) (node (lf 15944730714125) (lf 1564735) (lf 128108608430249) (lf 100066832859176)) (node (lf 55528894308389) (lf 112163609419908) (lf 2039929) (lf 55528894308389))) (node (node (lf 11208302727) (lf 4058562945784431820814) (lf 14027432081) (lf 3326251)) (node (lf 3556974613) (lf 106115288719541) (lf 57731139018789) (lf 3342715)) (node (lf 8117414157133615890572) (lf 106115691405471) (lf 1639370194458083372) (lf 109963377180726)) (node (lf 56627600613383) (lf 44535120453641) (lf 572024230268092478) (lf 56627600613383))) (node (node (lf 92919001325701) (lf 35737416622097) (lf 136354006106264) (lf 3350935)) (node (lf 450579) (lf 9150449853405433594024) (lf 131407277777063) (lf 92369177608216)) (node (lf 18144022470673) (lf 9371810785588751483038) (lf 132507192058031) (lf 139651399532616)) (node (lf 26940786663433) (lf 181425459019852) (lf 17249067201) (lf 26940786663433))) (node (node (lf 9961593105864873598982) (lf 106114751766673) (lf 14832853149) (lf 3342667)) (node (lf 32437673631771) (lf 1548349) (lf 62129454227529) (lf 125354795368476)) (node (lf 88521357598865) (lf 7121298999747529801888) (lf 4722875449008145956912) (lf 88521357598865)) (node (lf 163831125229612) (lf 13758931085) (lf 3211529) (lf 163831125229612)))) (node (node (node (lf 10000343173) (lf 15906218125) (lf 62127843434569) (lf 3309861)) (node (lf 172051) (lf 846777897163456660) (lf 17248690337) (lf 3309933)) (node (lf 33537319477269) (lf 35738356211759) (lf 136904835899593) (lf 126455112319016)) (node (lf 10773348923201055662084) (lf 6912811079) (lf 8523833403) (lf 10773348923201055662084))) (node (node (lf 1122313) (lf 16040468655) (lf 8855378520966094717072) (lf 3227955)) (node (lf 83417800140907063963435012) (lf 106115288719513) (lf 468429893160960036) (lf 86871082516496)) (node (lf 4228128799) (lf 140200686117047) (lf 69826572574823) (lf 1490998)) (node (lf 10847144912192706764806) (lf 468418346611163144) (lf 140754602934462) (lf 10847144912192706764806))) (node (node (lf 110512261177481) (lf 35737416605713) (lf 6241869851) (lf 3293509)) (node (lf 10256632915856673882118) (lf 4094124083) (lf 1071984270166769830) (lf 109961363914776)) (node (lf 18143888220177) (lf 35738356162593) (lf 1080995317645164718) (lf 139653278580836)) (node (lf 468400752277372936) (lf 14631420108) (lf 17248952513) (lf 468400752277372936))) (node (node (lf 927837190414786694) (lf 132503030800529) (lf 8523604059) (lf 3342673)) (node (lf 10404369013426366930962) (lf 35738221977645) (lf 57731139051561) (lf 139648446742556)) (node (lf 10805829777) (lf 9445602264933327044768) (lf 9445818464107210014896) (lf 10805829777)) (node (lf 3288703013) (lf 5436465223) (lf 3211535) (lf 3288703013))))) (node (node (node (node (lf 141838207991812) (lf 3020201997) (lf 7449862223) (lf 3211543)) (node (lf 18143082815497) (lf 3959873587) (lf 12913288357382577569822) (lf 3342685)) (node (lf 102814874558611) (lf 11658617006051033448476) (lf 132506789404901) (lf 109961766567966)) (node (lf 12953329821) (lf 4899512325) (lf 1007715) (lf 12953329821))) (node (node (lf 1105927) (lf 7449485359) (lf 12396716465226540220432) (lf 3309863)) (node (lf 1677893651) (lf 34088551858214) (lf 1153042465383121056) (lf 3342703)) (node (lf 51131384569869) (lf 69823216705591) (lf 132506789159081) (lf 109963242962996)) (node (lf 125906229469349) (lf 127007486189767) (lf 70927023824959) (lf 125906229469349))) (node (node (lf 40134926082057) (lf 16040583343) (lf 557076) (lf 3277117)) (node (lf 99516071190661) (lf 106115288703145) (lf 61029808365639) (lf 125353990062096)) (node (lf 6375858207) (lf 140200551866551) (lf 69826438291503) (lf 131954281152576)) (node (lf 127005875364007) (lf 8560226109437932765320) (lf 70927023808577) (lf 127005875364007))) (node (node (lf 9887797121270329483268) (lf 91882494649641645491191824) (lf 14832853147) (lf 3293511)) (node (lf 119309428007049) (lf 8254906427) (lf 66527500755045) (lf 139648178307096)) (node (lf 10625612834976808796184) (lf 292768064666468384) (lf 70926084186161) (lf 2031736)) (node (lf 101716705222821) (lf 6241755205) (lf 3252619) (lf 101716705222821)))) (node (node (node (lf 1089541) (lf 3984766962290204639244) (lf 16040730831) (lf 3244315)) (node (lf 2951695233922430500872) (lf 33538661834773) (lf 14966972575) (lf 3162467)) (node (lf 120409073868947) (lf 106115557138589) (lf 132506789404873) (lf 1294366)) (node (lf 29140078370853) (lf 11953940561512800755716) (lf 2040037) (lf 29140078370853))) (node (node (lf 581639) (lf 4228243471) (lf 14027432137) (lf 3244331)) (node (lf 1946361877) (lf 12752191671) (lf 59930162520133) (lf 3244411)) (node (lf 8117288054694580748428) (lf 96111964126363120197550110) (lf 62129722662957) (lf 1474612)) (node (lf 30239724216359) (lf 1646665) (lf 576530579479969854) (lf 30239724216359))) (node (node (lf 79791760605869319544422404) (lf 35737416622121) (lf 14564270233) (lf 3211583)) (node (lf 204807) (lf 106115288604825) (lf 495453140528414758) (lf 139647641436176)) (node (lf 999903581619609754) (lf 140200551833759) (lf 13503584176538181550126) (lf 126457259802696)) (node (lf 1384489) (lf 647245) (lf 17249067257) (lf 1384489))) (node (node (lf 918828891648401540) (lf 106114751766697) (lf 6241869853) (lf 3244363)) (node (lf 972878684850651272) (lf 12819341499) (lf 66527500755017) (lf 100066027552796)) (node (lf 88521357631641) (lf 576496490592469024) (lf 4722875450107926216752) (lf 88521357631641)) (node (lf 385069) (lf 6241755149) (lf 3326211) (lf 385069)))) (node (node (node (lf 2483200005) (lf 11611185293) (lf 13893165199) (lf 3244321)) (node (lf 7674638256168252850312) (lf 32988906012692) (lf 17248788697) (lf 3178861)) (node (lf 33537051025429) (lf 35738356244535) (lf 136905372803301) (lf 105564391079976)) (node (lf 55528088969221) (lf 125358017388676) (lf 17249018041) (lf 55528088969221))) (node (node (lf 11208351879) (lf 11879702695) (lf 16174948553) (lf 3178801)) (node (lf 1946329093) (lf 101717107974313) (lf 59930162274341) (lf 3342721)) (node (lf 1302559) (lf 140200686117051) (lf 132507057823949) (lf 125356540198966)) (node (lf 56628540203047) (lf 44535120437257) (lf 140203773386943) (lf 56628540203047))) (node (node (lf 110511187370117) (lf 35737416605737) (lf 1794139) (lf 3178821)) (node (lf 253959) (lf 9150418326558640242840) (lf 131407143297191) (lf 98966247473176)) (node (lf 35736342749213) (lf 1581121) (lf 140203907735759) (lf 126459138850916)) (node (lf 26940786647049) (lf 1695949) (lf 17249018097) (lf 26940786647049))) (node (node (lf 87420906365063) (lf 132504104607917) (lf 14832738461) (lf 3178833)) (node (lf 50029859676187) (lf 35738222026805) (lf 62129454227497) (lf 126454307012636)) (node (lf 106113677910169) (lf 9445602264933595545776) (lf 132507192074449) (lf 106113677910169)) (node (lf 1532077) (lf 14832738445) (lf 3326217) (lf 1532077)))) (node (node (node (lf 11074084997) (lf 1433647) (lf 62127843418185) (lf 3326245)) (node (lf 417811) (lf 1499191) (lf 999920078052524192) (lf 3342701)) (node (lf 51129505521685) (lf 69823350956087) (lf 136904835899561) (lf 131952670539816)) (node (lf 10773348927599370608644) (lf 4899528711) (lf 8255135803) (lf 10773348927599370608644))) (node (node (lf 40134925950983) (lf 12819226791) (lf 6241689621) (lf 3309875)) (node (lf 86321931657363) (lf 136902151184567) (lf 486445941139210276) (lf 98965710602256)) (node (lf 52231030448159) (lf 106115691307167) (lf 62129856897071) (lf 139650191573046)) (node (lf 10847144912193109417990) (lf 468418346611146760) (lf 1153061708313116862) (lf 10847144912193109417990))) (node (node (lf 110512261243017) (lf 35737416572945) (lf 8255168603) (lf 3342661)) (node (lf 1253401) (lf 4094124059) (lf 127558852591782) (lf 125354526933016)) (node (lf 35736342732825) (lf 35738221944865) (lf 1144046262788145326) (lf 1884262)) (node (lf 468400752277356552) (lf 1679437) (lf 3162371) (lf 468400752277356552))) (node (node (lf 927837191354318991) (lf 132504104607889) (lf 6376087583) (lf 3178845)) (node (lf 10404369013426501148690) (lf 35738221977629) (lf 66528037642313) (lf 92369580261406)) (node (lf 12953329823) (lf 9445602263833815416992) (lf 8892402629997261095088) (lf 12953329823)) (node (lf 4094042157) (lf 6376005711) (lf 3244303) (lf 4094042157))))) (node (node (node (node (lf 1106053) (lf 7315234853) (lf 6375989263) (lf 3277079)) (node (lf 26940249612297) (lf 11289668611578937106450) (lf 17114587355) (lf 3211615)) (node (lf 120407060603027) (lf 106115557187765) (lf 128108608659657) (lf 125354929586206)) (node (lf 10805780625) (lf 6778626117) (lf 1007667) (lf 10805780625))) (node (node (lf 73735) (lf 4228243495) (lf 14027448521) (lf 3326247)) (node (lf 1946329107) (lf 105015777091751) (lf 6913040483) (lf 3252619)) (node (lf 2213753419977885646860) (lf 69823216705567) (lf 136904835670185) (lf 125356405981236)) (node (lf 810742502202318980) (lf 127007083520135) (lf 69827243663455) (lf 810742502202318980))) (node (node (lf 79790579942186610048679940) (lf 16040452239) (lf 778311) (lf 3309885)) (node (lf 810733704834072708) (lf 106115288703129) (lf 56631493189671) (lf 126453501706256)) (node (lf 3468267126628559306766) (lf 140200551866527) (lf 13503584177088541540430) (lf 1572928)) (node (lf 127005875298439) (lf 8560262138234951729288) (lf 70927023743041) (lf 127005875298439))) (node (node (lf 9887797121271134789636) (lf 106114751783081) (lf 14967070875) (lf 3342663)) (node (lf 828750302635262088) (lf 3959840795) (lf 57731273498697) (lf 86871887822876)) (node (lf 10625612834976808796176) (lf 576496490592567344) (lf 62129722499121) (lf 2080894)) (node (lf 97318121808009) (lf 7315497029) (lf 3260675) (lf 97318121808009)))) (node (node (node (lf 1409359877) (lf 12685025453) (lf 14027448463) (lf 3277083)) (node (lf 2951695242168969052172) (lf 29140480991253) (lf 17114587295) (lf 3228003)) (node (lf 1286173) (lf 106115557073053) (lf 132506789404841) (lf 139648580960286)) (node (lf 55528357437477) (lf 125907840344261) (lf 2039989) (lf 55528357437477))) (node (node (lf 4765048839) (lf 7449600047) (lf 132505178579145) (lf 3260715)) (node (lf 29138736029701) (lf 12349530278) (lf 59930162520101) (lf 3277179)) (node (lf 8117414157133615939732) (lf 96114251527134608856891438) (lf 1639371844329701452) (lf 139650057355316)) (node (lf 56628003282983) (lf 44535120453701) (lf 576530579479838782) (lf 56628003282983))) (node (node (lf 92919001325703) (lf 26941189333009) (lf 16711884953) (lf 3244351)) (node (lf 450585) (lf 136902151184537) (lf 468430992672604198) (lf 85772107743256)) (node (lf 999903581619609742) (lf 140200551768223) (lf 140203907735783) (lf 131954818023496)) (node (lf 26940786663461) (lf 745549) (lf 17249067249) (lf 26940786663461))) (node (node (lf 25840603766799) (lf 97318390276241) (lf 6241755165) (lf 3260747)) (node (lf 972878685320454280) (lf 12685107355) (lf 66527500754985) (lf 105563585773596)) (node (lf 106113677910173) (lf 576496490458251296) (lf 4169459615997977296944) (lf 106113677910173)) (node (lf 483373) (lf 14832771277) (lf 3350935) (lf 483373)))) (node (node (node (lf 4630683653) (lf 12684992653) (lf 16040714383) (lf 3326241)) (node (lf 7674638256168252833928) (lf 29140413874196) (lf 17248788689) (lf 3195245)) (node (lf 51129237069845) (lf 35738356244511) (lf 132506789388489) (lf 109962437656616)) (node (lf 55528894341157) (lf 1630279) (lf 1153058409375531192) (lf 55528894341157))) (node (node (lf 13356032135) (lf 12819243183) (lf 14027399313) (lf 3244337)) (node (lf 3557007381) (lf 101717107974297) (lf 486445941139456068) (lf 83572547584016)) (node (lf 2214846491) (lf 106115691372719) (lf 132507057823917) (lf 126456051843126)) (node (lf 10846928735012546469894) (lf 468418346611163204) (lf 140754603065566) (lf 10846928735012546469894))) (node (node (lf 92919001391241) (lf 26941055115281) (lf 6376104027) (lf 3227973)) (node (lf 450591) (lf 9150449853405299277976) (lf 130857454854342) (lf 100065759117336)) (node (lf 35736342749209) (lf 35738356260913) (lf 140203773452495) (lf 131956697071716)) (node (lf 468400752277372964) (lf 1794253) (lf 141303956250817) (lf 468400752277372964))) (node (node (lf 96217938927759) (lf 106114751733905) (lf 121510666272924) (lf 3211601)) (node (lf 50031738740763) (lf 35738222026781) (lf 66527500738633) (lf 131951865233436)) (node (lf 10805829785) (lf 9445602264933595545760) (lf 132507057660081) (lf 10805829785)) (node (lf 12483674284) (lf 8707854109071898083468) (lf 3178765) (lf 12483674284)))) (node (node (node (lf 13221568645) (lf 3288719399) (lf 62127843385361) (lf 3162407)) (node (lf 10403094675) (lf 4228309043) (lf 1153043565163249824) (lf 3260783)) (node (lf 51131384602653) (lf 35738356146207) (lf 128108474212521) (lf 1376296)) (node (lf 99517413531813) (lf 6912860231) (lf 1702429936633724986) (lf 99517413531813))) (node (node (lf 22541666164741) (lf 11745419407) (lf 753732) (lf 3178813)) (node (lf 99516071190675) (lf 101717107875993) (lf 1062977070777794724) (lf 100065222246416)) (node (lf 2080595983) (lf 140200686117039) (lf 69826572574799) (lf 109964048269376)) (node (lf 100617059377319) (lf 128107132035209) (lf 140203706269886) (lf 100617059377319))) (node (node (lf 6198790635083801870468) (lf 62126769446953) (lf 8255135771) (lf 3162439)) (node (lf 2214797333) (lf 8254890043) (lf 1071984270166769830) (lf 126454038577176)) (node (lf 35736342732817) (lf 70922862567473) (lf 1144045712428351662) (lf 139653412798566)) (node (lf 97318121824421) (lf 5436448837) (lf 3187075) (lf 97318121824421))) (node (node (lf 9346855575561) (lf 3691421747) (lf 8523604047) (lf 3244381)) (node (lf 87421711769747) (lf 35738221912093) (lf 66528037642281) (lf 98966650126366)) (node (lf 106113677893785) (lf 1613893) (lf 9445818464107209818288) (lf 106113677893785)) (node (lf 3288702989) (lf 6375989319) (lf 3293455) (lf 3288702989))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7da3b4c39b0891 0xa5219ac335067e 0x6b4152433f8166 0x18b40cd81f30652) (w 0x178c2ef85e50c32 0xf6a3b5c0050bba 0x1dbe246876d8912 0x72e11e82a70395)) (q (w 0x1d1a153c58f0ec9 0x5f438647718bb2 0x5dc07747738e8e 0xb2416387148eeb) (w 0xccc19e81f68eef 0xcf60ba80ee8667 0x16ba3bcc4a70995 0xd3c0fb477b8b8a))) (q (q (w 0x6240bb87028efb 0x149c2cb477f81de 0x1e0e1a682ac8f03 0x1c5439f851f0e81) (w 0x1c5415f87308a3f 0xaec16687128f0b 0xae436c47858f0a 0x1e1e3c286d70da6)) (q (w 0x3f23c4c1c309b9 0x1cc23c5c45f05d2 0x1b623c6c7490f06 0x1b4e3bb86d3058a) (w 0x1d4a3c7c44d0e7d 0x11343824791889a 0x1e5618e85ae8f27 0x7da3cbc5210b2d)))) (q (q (q (w 0x8a4152479984da 0x5b40a5479b845a 0x1e7e21a84a48f3b 0xa5a3d0c44d0de1) (w 0x163c39647a384fe 0x17ae2f586088f4b 0x1ddc39182cd0e21 0x18c434486708c13)) (q (w 0x11223bbc1f307a6 0xd041bd47a78806 0x17bc31947a982ea 0x704154463383e6) (w 0x53a3d6c3390f57 0x162425d47af8682 0x1ece0b686fc8f63 0x1c4638882bf0e41))) (q (q (w 0x1c4416482b70e25 0x1ba415f86ec8e23 0x182e2f7860a8e27 0x7da0dfc1bf0551) (w 0x6243914345868a 0x18c631881f28f6b 0x1ede0bb848f0945 0xaba232c465093d)) (q (w 0xfc41ed47b98386 0x128c252841108c6 0x41e083846887e3 0x1ebe0be848f0f5d) (w 0xa923ddc05901d1 0x30407847bd863a 0x1f06191836c8f7f 0x18b43e1c6a70bc5))))) (q (q (q (q (w 0x1f0c33647c5800a 0x19b23e1c3d3000a 0x9fc15247c78d4e 0x1f2e0c984ba8f93) (w 0x75a2f6c5ef0bd9 0x1f3627a85ef8326 0x110a3e7c31d0f91 0xcc41bb47d1816e)) (q (w 0x160410985788fa7 0xdec18783328427 0x10fa3eac16f06fa 0x2b437547d78706) (w 0x17942f180048fb3 0x1c941c187268bc7 0x1cd41c187328bcb 0x1f163e281f28e4f))) (q (q (w 0xa92316c62d03e5 0x19b41e947db8b12 0x1f7618381f68cdb 0x1f323efc10308d1) (w 0x2cc14b47e184be 0x1f6605987d88fc7 0x123f2c5870b5d 0x1d622eec5df0bba)) (q (w 0x177e2c687a50326 0x1c023f3c10307b5 0x2bc07147e98196 0x1fae07f812e815f) (w 0x1ae035826f012d 0xd4a04bc3470b7d 0x3aa082c0ff020a 0x27c0a5426f8146)))) (q (q (q (w 0xbbe1778310813f 0x3c21a9c23f00f5 0xc2c3ee47ed80ba 0x1fbe067873a8fbb) (w 0x10543f347f18dc6 0x10563b7814f029a 0x1dbe24183230b5d 0x1f9e14b85890971)) (q (w 0x1f723f9c04503b5 0x1fd61bd837704d2 0x11123fbc53b0b55 0x134c2c147f98706) (w 0xc3c0fb44d38afe 0x123c2dd47fb8612 0x32c3c687028ffb 0x1576209855c8f1b))) (q (q (w 0x15162a185450eed 0x1fea3ffc03301dd 0x20061bd837d066e 0x9ac0fb87fb0fa5) (w 0x15c23e9c80104ea 0x1543df48018766 0x1d9c241870c8f7f 0x3bc00d80ea9007)) (q (w 0x175428585968037 0xccc11a837a8a17 0xcca402c30b0fba 0x9ce1bb837d04e6) (w 0xccc13480770491 0x9cc18587dd100a 0x92619d82aa80ef 0x1d32134c53909ad)))))) (q (q (q (q (q (w 0xef2402c50309de 0x8ec2dc4807883e 0x12404c33506f6 0x10c1de45ed8bda) (w 0x20360e382ae9017 0x203e39c80d70e15 0xd1204ac0750129 0x129c26643458696)) (q (w 0x6ac18982a88697 0x1b22409c5b11023 0x53a40ac25f04ba 0x205e1a482a9047e) (w 0xab211ac2350551 0x129c2674819868a 0xab240ec39b1037 0x9843b0481f8676))) (q (q (w 0xccc1bd48218d96 0xe5c134482382fa 0xcdc11a837a84d3 0x1e5e2258796846b) (w 0xe341e987c70cad 0x17142e487628f8f 0x209e2e48760904b 0x25e04b877d0b75)) (q (w 0x35c39d477d8a9e 0xdf2415c70d1053 0x16ea416c30b04ea 0x1d9a417c1f7068e) (w 0xe0c3ac48318b86 0x8540d448338ea2 0xd41a941a98042 0x20d6159881e86a7)))) (q (q (q (w 0x1e5a41bc2b70f05 0x139c40e47978baa 0x1e36067878c903b 0x9ca20ac1710829) (w 0x11fc3d3427382f2 0x1de0bc80768f4f 0x122f4c5e90009 0x179c00245e18bc2)) (q (w 0x179e31481f2800b 0x7ca314c62b03e5 0x18ec14341f38c5e 0x18be31c82868c57) (w 0xf4a143c63d050d 0x19ac1e946398cd2 0x18f633783d28c77 0xf4a334c67107a5))) (q (q (w 0x1a3c25443d38ce6 0x19be34984a88cd7 0x12a2338c6910951 0x1abc2cf44a98d1a) (w 0x1a36359859e8ce7 0x167a347c6b10b3d 0x1aa4325459f8d5a 0x187e354861e8c97)) (q (w 0x179a32fc6a90cbd 0x1aa431c45e78d52 0x12a635484a88c73 0x1a5a320c6ab0c81) (w 0x1aac2f046918d56 0x18a635586288bc3 0x18ea317c6ab0c5d 0x1a9c301463b8d56))))) (q (q (q (q (w 0x188e35386228c07 0x198a32bc6a70cad 0x1a9c31546638d4e 0x19ae353866a8c57) (w 0x1962349c6a10d3d 0x1a8400246598d42 0x7ce35081f2800b 0x17fa31ec6a10c79)) (q (w 0x1a2432d45ff8d12 0x199634486648cb7 0x1a0a33cc6890cf1 0x1a242f446838d12) (w 0x19a634486688bd3 0x1872328c6530ca1 0x194c313461d8ca6 0x17d632985f48c4f))) (q (q (w 0x185a324c6530c91 0xae43d646178ca6 0x1a260c987e68ca7 0xa4a34bc1930979) (w 0x1be234fc1930f62 0x13e43a546a185fa 0xa043e246a78a06 0xe441e546a98506)) (q (w 0x7721c8c517086a 0x1aae2ef87510086 0x1ab629d88130695 0xda2357c27f0529) (w 0xdba358c5c50646 0x2dc22246b385fa 0x10d429283c88f5b 0x1f9e17e86b08f63)))) (q (q (q (w 0x204e392839b0e51 0x20e62e4826306d9 0x1d8241dc5c50ecd 0x1d42278c75909e2) (w 0x15ca41ec75909ee 0x4ca41fc4fd083e 0x1f120d4c29b0352 0xd2a420c1af0366)) (q (w 0xa8c0ed48438362 0x19a434d8532908b 0x212619c82ac908f 0x212e25881bd03ad) (w 0x213639e83410e01 0x213419c833b0e1d 0x19442cd832c909b 0x129c29d84ca8ca3))) (q (q (w 0x214615982ac909f 0x16c2193c3270b5d 0x14c2429c221044a 0x80442ac6390d2a) (w 0x2166100853090af 0x16da42dc34d0b75 0x1624267485d8a9e 0x218601684ce90bf)) (q (w 0x218e112821f0695 0x219601f80b101c5 0x132a433c4a70971 0x1be2434c3ff080a) (w 0xdd61ba886b861a 0x2162430c02b10c1 0x153c2c043e387c6 0xf941f584bc90db))))))) (q (q (q (q (q (q (w 0x215e1f5885690df 0x21c618c859b0ef5 0x1d843a385d10ecd 0x21ce1f584b68ba3) (w 0xeea43ac4a710c1 0x129c2c54877808a 0x21ee1ef843e90f3 0xdb243ec0650251)) (q (w 0x166c2d6487f863e 0x220e0d582b09103 0x18c2442c6a50a91 0x1362443c24d04aa) (w 0x16ea2a9c553038a 0x14e42d84889868a 0x1fd412287dc9117 0x1de0bc827300ee))) (q (q (w 0x5e613a826b03ed 0x1fd61e4801f0781 0x156a1cac3950781 0x94c43f488d848a) (w 0xc6c0da82a490ff 0xe2c0588440911f 0x104620883a88883 0x2246002860701b5)) (q (w 0x128a2ebc5d70b2d 0x1ea449c48d084e 0x22560a6814b0486 0x3c244bc3d90912) (w 0x160a078c055018a 0xcc07648998a6a 0x13540e4489b855e 0x1fea120c0370482)))) (q (q (q (w 0x16c226ac30f1012 0x13b438d48098a76 0x19541c6471b8e2e 0x10041d1489d8bba) (w 0x228603d814e913f 0x17b20e2c1c50491 0xf4c451c0c9019a 0xe643d38408914b)) (q (w 0x8ec3fd44098a7e 0x5bc1a083770b7a 0x10d42c1416f8faa 0x14fe13185708477) (w 0x1e9e25384e30971 0x110a453c4350945 0x91c0a748a988ae 0xd043fe48ab8b7a))) (q (q (w 0x22be21c84a0915b 0x53a458c3a509ad 0x2dc14a48b3881e 0x694162829a916b) (w 0xe563fa8394916f 0x1eea3fac18906ed 0x15c07348b982e6 0x9741b6417382e6)) (q (w 0x22f60c0849e9177 0x162a45fc33306e5 0x119c23248c184fe 0x3a416380c688cb) (w 0x123c250446781de 0xe4602a83909187 0x1272462c0a301d1 0xc741b348c7891a))))) (q (q (q (q (w 0x103c04988949193 0xc60a580e90062 0x3a2207c25f0ae1 0xafc157489580a2) (w 0x10d424e48cb8386 0x233e21a83ca919b 0x2172468c05101dd 0x5543f348d38b9e)) (q (w 0x136420983a88fcf 0x235612e83648827 0x113446bc05d01dd 0x69e10a81a691b3) (w 0x85621286790c49 0x1f1233cc34d0561 0xa9444783150136 0x1e66133879891b7))) (q (q (w 0x23761f5845707a5 0x6da26fc54f09bd 0x133e26584cf0456 0x237e05480b90bd9) (w 0xf6a470c1930a65 0x7da471c427085a 0xaec15448e585da 0x1aa414a48e786a6)) (q (w 0xa0c00c88908d53 0x10f414a829904fe 0x23ae284878891d3 0x23b631880d90bd1) (w 0x91e12384170ab5 0xcec2e984d506ed 0xfec1d144d58576 0x6fe19b81be8ab7)))) (q (q (q (w 0xdda477c3130559 0x191c18248f182ea 0x23d6164817291e7 0x38a45fc175117d) (w 0x13c07348f782b6 0x104e209878891f3 0x1e7a3c4c44f0b2d 0x11343f6479f889a)) (q (w 0x23c616688f08fdb 0x129247dc05d01d1 0x16642c5440b8816 0x23fe15d87d291fb) (w 0xf8a480c03b0779 0x139440d43e38ace 0x206e27288748acf 0x23e21c8c44d0721))) (q (q (w 0x138c4274875857e 0x219e2728866909f 0x135243fc15910fd 0x80c47044d582fe) (w 0x102623f840891c3 0x21ea421c4e91085 0x106c204487b87c2 0x106e0c987a28813)) (q (w 0x1c6a3e5c4a70f95 0x122c2db471b900a 0x21843e245578aae 0xa4c11082d90136) (w 0x9fc3e481d7052e 0x7f414947c58362 0x6c413f87c503ae 0x1f1400782968f8b)))))) (q (q (q (q (q (w 0x6c427481d904fe 0x19bc2c547c5894e 0x6660cc8296900b 0x114a457c5cf115d) (w 0x240e24f84a1086a 0x16ac2f485410c61 0xa5c2c382830502 0xa92482c52d096a)) (q (w 0x1332483c2d905b6 0x1f6e11282210fb6 0x1d82484c39b0995 0xac26848319062) (w 0x17b4338839d0a76 0x102620483d30cd2 0x1cec3b388370e19 0xa5a41bc72d0dc6))) (q (q (w 0x50c175490b8b12 0x31a07bc59d01ee 0x1f0a063c009000e 0x243622480c9073e) (w 0x243e31d86870909 0x244629d85c30ad9 0x2ea489c22b0a99 0xeea300c5dd0c02)) (q (w 0x24561cc844907fa 0x16fa48bc1fb0339 0x102c24f49198ab2 0x34c06c86008817) (w 0x11d4250491b819e 0xae4154491d8862 0x8ac2b8491f8672 0x2cc3444921843e)))) (q (q (q (w 0x15c410088469247 0x85c47249258ad6 0x1e74096812f0486 0x11ec2d54217829a) (w 0x199c1d148e58b32 0x24a62358442924f 0x1b1a19fc281067d 0x1cea363c6df00ae)) (q (w 0x51a495c6e3057e 0x142426c492d80e2 0x16c35b45098386 0x12e41f38530925f) (w 0x24c60c984a70f96 0x129c29d84e30999 0x24d62ee85f09267 0x24de0cd85e90c35))) (q (q (w 0x16c249cc58d0eb1 0xc54443493b88fe 0x110a49ec36906de 0x35c368493f8146) (w 0x250619d83410dae 0x86e10d82190265 0xa4c14a8015126d 0x3c616380f09287)) (q (w 0x251623f83990891 0xe6c1ce88df0cdd 0x180604d8600928f 0x22d24a4c2250a91) (w 0x17243a3494b85fa 0x253e1c087c2929b 0xe8a4a8c50509b1 0x1f22331c66d0cc6))))) (q (q (q (q (w 0x3643e149538362 0x255e059844292ab 0x249a4acc1b103b5 0x171446449278bda) (w 0x256e3f282a49193 0x257602e844d0ee9 0x159a4afc3130561 0x82c25c4961888e)) (q (w 0xa0c42049638406 0x217c3de49658502 0x173c2bc47bd8362 0x24d649a804890bf) (w 0x110a3fec34d0ff9 0x21040eb48c5918a 0x1ef4223895a92cf 0x1a923dec1b1063a))) (q (q (w 0x64c14949698c66 0x25b605987f892d7 0x25be0c7825503b9 0x206c22380cf099d) (w 0xe2c25d44cf894e 0xe842b34971832a 0x11fc1e941b38366 0x12ee00a84ba8743)) (q (w 0x14ae295887b0ae5 0x12724b9c3fb0891 0x97c1b34975886e 0x25e60e182b092ef) (w 0xdea4bdc37f0889 0xf842b9497d8572 0x26062e985bc92ff 0xc6619083190c61)))) (q (q (q (w 0xab24bec33912f9 0xe142224983856e 0x2f43f549858172 0x7740c683188fd7) (w 0x261e12e804306ce 0xa4a4c4c40107a5 0xe0c34f498b83f6 0x263e2c284cc931b)) (q (w 0x21224c8c53b0fee 0x10c1dd49938576 0x265e06c85e2932b 0x75a4ccc387087d) (w 0x10042b8499b9106 0x19842ad83a3133b 0x112406480cd0bc2 0x268633e8470933f))) (q (q (w 0xbc0ed49a38c72 0x18ea014c3a30052 0xa4367866108da 0x2672017c449133e) (w 0xbe224802f07f6 0x269620283fd0ae1 0xc624d3c8a9114a 0xdb24d4c36f05fe)) (q (w 0x6ac158831301be 0x26ae12f80e103b6 0x26b6224802d0c01 0x26ae38f89ab0dc5) (w 0x11141f289a7133d 0x1504425499f8886 0x2742cc88e50b16 0x199c2f0863b0c4e)))))))) (q (q (q (q (q (q (q (w 0x212e01680290cc2 0x112442589731339 0xe2c4cf86e29097 0xeb438f825f088a) (w 0xfc00c81dc92e7 0x1c6436e825f133e 0xeb44d5844512e6 0x46c1b346dd8982)) (q (w 0xf44238411b86da 0x1a14014c02912e7 0x1b743b0499d8cce 0x1b8a36ec8270e76) (w 0x80c31849a7819e 0x7742f4822705b2 0x3341b6836f03b6 0x10fa4d5c0df01c2))) (q (q (w 0x115c21f49af913a 0x26c632e83d3071a 0x53c01a823f0391 0xd60b88679069a) (w 0xa1c17082db06cd 0x29405889aa847f 0xb644b188f29367 0x206c1b6836f0bd2)) (q (w 0x118240dc4a701be 0x162c21e82e785ce 0x2434298859d096e 0x2c4451869d094e) (w 0xe1c439843e91e7 0x76c479884090e7 0x29405880e112de 0x20ec01a870c91e7)))) (q (q (q (w 0xd940ab86f90e76 0xd614382e105b6 0xb9416f80df06c9 0x162a0abc45d0b3e) (w 0x23cc23c8157006a 0x17a425388730512 0x1d740d980b10bc6 0xd605280ad0b8a)) (q (w 0xd2c2b384010a95 0x1a9442c8867039e 0x21c20abc8630d3a 0x150c31883d308f6) (w 0x216443381cf0696 0x228c2f4869d02ae 0x150e0d9824d04aa 0x129c43980a50162))) (q (q (w 0x1c34247883a8acf 0x5442e084350942 0xa1c17082db06ca 0x1a1423884590b16) (w 0x11ac14488a30bd2 0xf9406580c9094e 0x167e222838b0886 0x11c442cc4590b15)) (q (w 0x228c2f48685047e 0xa242cf80c911e7 0x11141c5844307ca 0x24322cfc1b3094e) (w 0x21a645183d310d2 0x129c0d9859f08da 0x11141c5844307ca 0xf9406485428b3f))))) (q (q (q (q (w 0x26d6222838b0886 0x21a4236882711e5 0x6cc2cf80c90512 0xe2c22183e5094e) (w 0x1d722cfc75d088a 0x167e2cf825f136a 0x228c454868508e1 0x11141f2844910d3)) (q (w 0x10d41e248f38886 0x173c18c8766936b 0x1b3642e86cc936f 0x1b340bd885d0e1d) (w 0x164c2e085c51206 0x1b3618c86cc8e1f 0x240c366817b0e19 0xdb41b782ff136e))) (q (q (w 0x38c02085930e1e 0x33423c815d0bd2 0xe5c22488f30192 0x11ac06580dd136a) (w 0x1434222837f0886 0x1a1401488f28d9b 0x38c451815d0cce 0x11141f286cd0076)) (q (w 0xe2c1c184c10886 0x1ff43854029888a 0x17042e488250e72 0x1b344cf87608d9b) (w 0xe2c1c180cb0052 0x1c3a014c4c1088a 0x26d41cb844908f2 0x3741b180e30076)))) (q (q (q (w 0xf441d1470f8a1a 0x574333868508e2 0xec07180cd1146 0x49a412c397136a) (w 0x18c417b836905c6 0x17a42ee85f700ca 0x23cc06480cd02ba 0x11ac065870f104a)) (q (w 0xe0c22183e506fe 0x97426084450716 0x1b74286824d04aa 0x12ac06e859f0052) (w 0x111425588328053 0x22ba014c71f0052 0xd401442e3891e 0xa44d984c10ac2))) (q (q (w 0xd601485610ace 0x209c4d9825f0a85 0x2c42538873006a 0xd9201ac029014a) (w 0x6f40f88227060a 0x37c070896f03b6 0x178c2f086430c42 0x33405880a5015a)) (q (w 0x173c2de40e18512 0x1d9c2a7848f069a 0x1d742a1c73b0e1a 0x32c31688710acf) (w 0x11fc4a488808b3f 0x1b7631685c50632 0x167c36e80cb0acd 0x17b42f185e90d4a)))))) (q (q (q (q (q (w 0x9542b080a50162 0x38607080cd049a 0x2c44d5825f0ec1 0xd40708827014a) (w 0x1f0a014c71f0052 0x33c014403581a6 0x161c17382868053 0x1bb441a86ee81c3)) (q (w 0xb8414342e78df6 0x159e19c885085c3 0x534250810311c5 0x167e0be848f0ba6) (w 0x1cec3a385670e19 0xa606580290acf 0x7640ee821f0379 0x20962e983768e1f))) (q (q (w 0x110c22283e510d1 0xa6067802890a3 0x162c0ce81ef050d 0x188430d84590e1e) (w 0x19bc0228399114a 0x228c44e85e10bd2 0x112406680c9019e 0x6ac26e486987ca)) (q (w 0x23ce2e189249103 0x1cec38686790ecd 0x76c0f681bc924b 0x267e3878917033a) (w 0x324434839b1139 0x21a61f28449019a 0x162a4d5c6270e1d 0x186c4cf49b38d1e)))) (q (q (q (w 0x26de2f085e90c42 0xeb44dcc5911065 0x256448b81d89377 0x17a4493861b0362) (w 0x26fe346858a937b 0xacc0c2833b1049 0x1bcc39a875b061a 0x76448b81da8567)) (q (w 0x1cd62c887588de7 0xec444e40298052 0x4407148258022 0xa044b183029383) (w 0x270e39181930532 0xa1c47284c90bdd 0x271643885c5110e 0x64c14c82fb1261))) (q (q (w 0x1bfc3c1872e938f 0xbec42087e09393 0x64c14c8281138e 0x271c4e48720938f) (w 0x129c2c589c3138a 0x11c41e88459124e 0xe0c4e1c5e90c8e 0xf9406580cd019e)) (q (w 0x1a743428443088a 0x43c06484491146 0x271e11581da938b 0x6ac4e4c2af0e75) (w 0xa043a388870fe6 0x1a1423884590b16 0x17a4338810f1146 0x334064889d0736))))) (q (q (q (q (w 0x21a406783e50892 0x1fce4e284450886 0x221c1b6c9a906d9 0xa624d4c8710b8a) (w 0x1cb44e2c19305fa 0x32c06789c30e8e 0x1a14066844307ca 0x32422488a30d3a)) (q (w 0x22924e1c4450706 0x11241cc89cb88da 0x1fcc4e1889d0df2 0x11141f280cd0192) (w 0x7cc32247f38886 0xa040f9c1fd0606 0x191639187e30532 0x1cb24e1c4c90b61))) (q (q (w 0xa624e6c35d0532 0x1c8c32289cf823e 0x77410f8443139a 0x4400c886503b2) (w 0x1cb2322c4450fe6 0xb5c32287f38166 0x19162c980dd0052 0xbc0d585c31249)) (q (w 0x11b4128890d0bde 0x14c41818631021e 0x1f8c14c820b0502 0xe0c39689230326) (w 0xd5406580cf01ba 0x17a432388a30d3a 0x11141f280cd0192 0x8a4046402f8886)))) (q (q (q (w 0xa04318824f03b6 0x19c0b384590b16 0x1c3c0c689cb08e2 0xe6c1d783990ce2) (w 0x21a4412889d01c6 0xd5406580cf005e 0x184c45186850bd2 0x17742fb85e10c42)) (q (w 0xf9406684490192 0xbe3f98443088a 0xa64140811f03e5 0x7ce1aa872d0fc6) (w 0x1dda309c4c90e1d 0x87c0f94869873e 0x111400c81d903ba 0x2c401f88650886))) (q (q (w 0xbe0148645005e 0x38c20c81510939 0xeb4022887708a6 0x3740648447113a) (w 0xf9423580cd08f2 0x2492022c443088a 0x11fc12887cd0356 0x1a741e980cb0a62)) (q (w 0x258c45185e90c62 0x1f8c14c82830502 0x1cb44918193095a 0x11141f288a9019a) (w 0x164c02280cf0886 0xa1a022c02f0052 0xa43f941f38bd2 0xa43964045808a))))))) (q (q (q (q (q (q (w 0x1884265870e8053 0x87c3bb8629080a 0xa040fe81d903ba 0xa43f182990b12) (w 0xf9400c844703ba 0x110c22288a9019e 0x11400080b1007e 0x189c3094029805e)) (q (w 0xbe0ec83d311e6 0x228c44e839907a5 0xa6201fc0cd0192 0x2622022c2fb032e) (w 0xc643bd85b108b2 0x228c229c5e90b8a 0xf94059838b008a 0x1c7a309c0cd0192))) (q (q (w 0x174c2dd46458052 0x221c425854890cb 0x129c1d186650d46 0xc84448809d0b16) (w 0x1dec47287950ede 0x112401688710b8a 0x191422c874707a2 0x1a8e1c1838b07ca)) (q (w 0x1241b3896f0631 0x221c4d4815f023e 0x21c41e986690bea 0x1e7c3a2484b8b8a) (w 0x268243bc5c10b86 0x75a425c6391096 0x260c39d48f3831e 0x100449d8313063a)))) (q (q (q (w 0x19143a385c51096 0xe2c224802d07ca 0x1a8c371872d0706 0x1a8e22284430c8a) (w 0x544425c79f0ea1 0x55c16d83651247 0x17a42f682e1050e 0x2496253858b013a)) (q (w 0x249c3ae80d10a85 0x17042e48827124a 0x112401683e508d6 0x97c0ab49258dc6) (w 0x2742f485ed047e 0xd9a11fc4a70b16 0x7c40f68227060a 0x12412e81d7037a))) (q (q (w 0x189c2fa84b10e1e 0x1984333858b0c82 0x8fc49383a3013a 0xf942248925005a) (w 0x17044918826847f 0x63c182836706ca 0xa7c142888703ae 0x191c25381b10b16)) (q (w 0x8fc06985e9124e 0x1124016846b0e8e 0xf4422c846d0dc6 0x8fe1c1838b0c8a) (w 0x1b8a182c5cf1205 0x34441b46418c8a 0x17b4330c0d30c8f 0xb422183e507a6))))) (q (q (q (q (w 0xf02491c4450716 0x1134492c50d086a 0x1c9c39c87371307 0x46444383649313) (w 0x11c40aa814701e6 0x17a42ee83130cfa 0x20dc15b80d1055a 0xf9432287470e76)) (q (w 0x8fc1c58449005a 0xf0428687089343 0x11343cf843502ee 0x170420787609397) (w 0x123c24e849f086a 0x1d9c415844d02ee 0x268414e87471066 0x10041fd84ab08d6))) (q (q (w 0x8fc32089230806 0x19143518443088a 0x1d8a11fc72d0892 0x173c4e546a3924a) (w 0x2fc028800a9247 0x113407880eb01de 0x3c616381891066 0x1914371872d0956)) (q (w 0x167e1a0859e9343 0x20d436b80d70da2 0x1b6c36a86cf0dca 0x30c18681a88db7) (w 0x123c37341a9858e 0x1e842e980d7093e 0x6240d486fb05ce 0x268411f42e786aa)))) (q (q (q (w 0x13142c5423f888a 0x116447283a31397 0x57c02449cd87a2 0x11c41cf89a9133e) (w 0x17d433f89cd0f8e 0x195c30f865f0c3a 0x27432a865d0cb6 0xb41f2889d071a)) (q (w 0x267a2fac5c50892 0x18e433686190c46 0x17b4069899e8cbf 0xe6c1e9861d0c4e) (w 0x1bca4e8c3990762 0x267a4e9c58b0542 0x12a433786190c4e 0xec41cd858b0953))) (q (q (w 0x1e5444885f5013a 0x1714224802d0ede 0x227406985f493ab 0x2744224802d07ca) (w 0xb41f289d508b2 0xaba2fac7470892 0x27560d589d1856e 0x141c43b888b09b5)) (q (w 0x6c4381874302ee 0x275439880d70546 0xe5c39187410e7e 0x21a226dc1ab0892) (w 0x18b431581bd139a 0x16c2283c6290c42 0x141c18e87bd113e 0x171412a88870cca)))))) (q (q (q (q (q (w 0x76410f84db10e2 0xe14008801903ba 0xf9423585f50006 0x227226dc449005a) (w 0x141e1f2802d0cc2 0x12a42c584590cbd 0x274a254c9b7013a 0x17d6337861b08b2)) (q (w 0x34c2f685e907a6 0xe641d8839b0952 0x141e01683e50a0e 0x19ba315c9d10e75) (w 0x197e0ec84c71356 0x19860ec81ab0c55 0xe8c2c586650ce1 0x1a8a434c3d108b2))) (q (q (w 0x1a8e3af87530f22 0x1a8c3a889230ec1 0x198406b81b104be 0x7740ec87470e5a) (w 0x141c1c280110032 0x11241cb837f08d6 0x6740eb44db89b6 0x227400c81d88a0f)) (q (w 0x1986412839b0362 0x1a8e1c283990f85 0x11123a9c44d1171 0x8fc371844309b6) (w 0x131c37944db8c8a 0x116432e858b0c3a 0x22743e3838d013a 0xdd23afc02d07ca)))) (q (q (q (w 0x1e7c3954375858e 0xc4c1ba87250f6a 0x23942d985c10b86 0xd54235845908da) (w 0x1f7411a873a86eb 0x176c3b0423586fa 0x8d61638189046a 0xbc3dac2610845)) (q (w 0x8d4396402f83ba 0x18e433a802f046b 0x76412584c906ea 0xf943af801903ba) (w 0x11241cf839b005a 0x7bc0f6832c805f 0x16cc12581d7033a 0x187426384c506ea))) (q (q (w 0x195432e858b0c96 0xe3404e80d108b2 0xbc00888250f8e 0xb41f2839b073e) (w 0x267a017c3550892 0x195432e861f0c3a 0x14cc2b5409d871a 0x100411a85c304b2)) (q (w 0x1a4433283a30ab6 0x1c3c12586210c4a 0x27604e801903ba 0x2741c283990951) (w 0x159a04ec02d07ca 0xaec19e423586aa 0x1c9439086ff089a 0xec441280d1046a))))) (q (q (q (q (w 0xf94017809d0076 0x20c2017c449005a 0x17043a887730f3e 0x21a433184011276) (w 0x640ec82a30542 0x16841aa846b113a 0xb40698661104a 0x17a42fa409d87ca)) (q (w 0x20941c286a30bda 0xf9401680d30cc2 0xbc06b809d046b 0xb1c4e4402f8892) (w 0x1c8415d8248813b 0x177204ec09d0e5e 0x6448b86190c8e 0xcf601681db03b2))) (q (q (w 0x6ac19e86471049 0xcf601683e5013a 0x1d9c38685d30f51 0x12a63968375858e) (w 0x227400c81dd0496 0x35c0698235104a 0xb41f2802f067a 0x1644159402f8892)) (q (w 0xace15d881e846b 0x8d611a872f0e42 0x1c92173c59105cd 0x1cbc37586ff0b3e) (w 0xbc26d42e785ce 0x110c22286450dc6 0x17b4229402f847e 0xe7c0d78776847f)))) (q (q (q (w 0xcf6479862c835f 0xa942c281cf0971 0xd6c1ae828505d6 0xb7c2c54453910e) (w 0x12c4318836709b7 0x7740d682a30542 0x25bc298845303b6 0x6a60bf81a888a7)) (q (w 0x2044404459f8df2 0x167c37145f59322 0x1372323c7470b3f 0xcdc0fb41c7838e) (w 0x1956156864b8662 0x2d4236846f0f85 0x3c00a81dc8ceb 0x9544b489488d23))) (q (q (w 0x19d44d6869104be 0x16c44ad84010456 0xb404d87bd063a 0x1cea375c8710892) (w 0x270a3afc6e3056e 0x188c06d870f0646 0x954443862d0bd6 0x5434881d9049a)) (q (w 0x1dde016809b001e 0x224408e81230d61 0x171437587770c02 0x26c322874710e2) (w 0x1ac6224802d005e 0x16d41a2821b0afd 0x60c45785cf0562 0x1b3c35b86e10872))))))))) (q (q (q (q (q (q (q (q (w 0x6ac31586e50dae 0x764125825d04be 0x26b400780150d22 0x1222bfc46b0146) (w 0x6f444381db011e 0xe7c0a3831f062e 0x19d41fd84030732 0x17842f485f30c42)) (q (w 0x47409081171122 0xb404d857f016a 0x5dc171457f8892 0x1b440c182e28b6b) (w 0x1b9436786b70dc2 0x1b2c2da87608307 0x60c171c7670e1a 0x26b4348825d04be))) (q (q (w 0x1ade2bf80d708d6 0x1aee0bb81870d75 0x18b40c7839f0cdd 0x1a3c0eb858b0cea) (w 0xc5418d829f0546 0x11b4091811d06ca 0x2d42f485e30bda 0x1b8a408c02d0136)) (q (w 0x204412e825f05c6 0x1d1c2bf80d70d6e 0x11ac01786450d62 0x16440d442e38892) (w 0x1914371846b0df2 0x15aa358c28905c6 0x1d4240fc3fb0802 0x3ac1cc8877889a)))) (q (q (q (w 0x1b8c0c482c70cea 0x26c224802d0d62 0xbc051864505c6 0x5544d446b18512) (w 0xec43c788c49117 0x227e224843f0076 0x16bc2d985c30a91 0x46a479c3d10b32)) (q (w 0x21c42e2831d110e 0x24ee1c083d29247 0x17a4448888b0e8d 0x1d1a4a4c449005a) (w 0x17a430089491246 0x26c358843f002e 0xb43228289005e 0x93c31649238892))) (q (q (w 0x1c3c1cd8750849f 0x3ac22689b89293 0x1b8c21f82c70312 0x6b415188f292d3) (w 0xe041cd86f30d46 0x186c2f686a50706 0x267e224802d0bd2 0x28c32289691245)) (q (w 0x1ac63588289005e 0x248e0c682fb0531 0xa640ee83570fc9 0x25a60088019052e) (w 0xbec0eb822b0c59 0xc8c1b385b10522 0x178c2f48891110e 0x8fa4d4c0b90152))))) (q (q (q (q (w 0x111449183e512d2 0xbec46449698b8a 0x178c2f4862d110e 0x22442f4888a9193) (w 0x26c01687770c02 0x267a3bbc5c510e2 0x5c07389270076 0x16c421f81770802)) (q (w 0x1ef437582d30dfe 0x1ddc14e80d7063a 0x1c8c051809b0b8a 0x1ac43228593005e) (w 0xa62375c449005a 0xc9a3bbc18d03fa 0x214c31643278b36 0x16641e947bd8eee))) (q (q (w 0x16c42d784011117 0x16244b18824933f 0x63414b829903ba 0x1ef44cf832b0c5a) (w 0x18cc4cf47bd864e 0x268a4d5c24d06ae 0x1dec2d885990802 0x6f40ed477b8b8a)) (q (w 0x188c1c683b10736 0xc8418c862d0cb6 0x26ae4a589ab0ef6 0x1a8c0f8832511e5) (w 0x1a9444e86610ed6 0x1e8c2f68193031a 0x1124016827f01a6 0x1986221844507ca)))) (q (q (q (w 0x12f434f820b0605 0x1a8c4a388fc91e7 0x270e05483830702 0x64c25e83e303b9) (w 0x11c422c858b128e 0x270c21f83bd07c2 0x3ac073878f0076 0x2dc05186ef0302)) (q (w 0x272646f869d0d0a 0x21c43e781ad1191 0xa7413f82d31392 0x112401686b10b26) (w 0xb4e37580a90172 0x1bae00b8383136d 0x16cc0d884010a91 0xc94142859b054a))) (q (q (w 0x145c1e048c983e2 0x14c21e0c44d086a 0x1a2414c89b78416 0x64433049c98326) (w 0x8944e346618f46 0xa04316832b0b66 0x19bc22c818d0b16 0x20941cd86a30e1e)) (q (w 0x1ef42e189c9113a 0x178c221844507ca 0x178431085ed0d3a 0xb44488449005a) (w 0x113439342258892 0x62407380e90576 0xec41cd870e8657 0x1ef604789348e4f)))))) (q (q (q (q (q (w 0x7f410489c783ba 0xc942cd85b28413 0x100420182090606 0x178c321855b124e) (w 0x634104829293a7 0xca4192862d00e6 0xf341ef892712a6 0x237c32e89c3071a)) (q (w 0x2a405c85e30bfa 0x170c2d7465d84fe 0x2326192859b1192 0x64c13f818d0ed5) (w 0x1ac6358872c93ab 0x26aa4ebc5c50e8d 0x1124016874710e2 0x275c221844507ca))) (q (q (w 0x6341128283052a 0x1d1a4d5c1910326 0x26ac14b828312d2 0x25a62218449005a) (w 0xec1d8887701dd 0xaa412581ab03b6 0x1dcc15d833906e6 0xd54371873b0e1a)) (q (w 0x34414a82f31357 0x25a422284490506 0x276e236830293b3 0x188c31f870f035e) (w 0x87c3bb862d0bce 0xa640ec81dd0502 0xb40c88011052e 0x110c22283e50892)))) (q (q (q (w 0x27744ec822493bb 0x1d1a112c96906aa 0x22444eb83271352 0xc9e01680b90152) (w 0x162c1f085990cd9 0x270c4a3843f077a 0x113401d87510732 0x62415d80eb01ce)) (q (w 0x178c05186e30e76 0x64c14780b90152 0x11241128327005a 0x113401d894892d3) (w 0x62415d80eb01ce 0x25a44a4c6e30e76 0x2a42f08621064e 0xb411280a30172))) (q (q (w 0xb4c37142258892 0x191435882250cc2 0x2c03a803885a7 0x4bc09980ff00d2) (w 0x10c21f86cb08d6 0x6ac0d889d30762 0x7f40ee81d70076 0x6241aa81650606)) (q (w 0x1b8c38686f905a6 0x23244ea829305e6 0x199c35286150c86 0x2dc05c88df0bc6) (w 0x9fc06986610146 0xb4358822501ae 0x1a63228449072e 0x18b40d786230e1d))))) (q (q (q (q (w 0xb642d7407583b2 0x8ac2b741af8b36 0x135a112c25103b6 0xc9e28282d38a9e) (w 0x209c3b387590eba 0x18c411285cb09af 0x11642c585330502 0xe6c35183af0ce2)) (q (w 0x64c0c68825113a 0x1a742f4839707ca 0x51a330c5ed0d6a 0x8a4113811f0232) (w 0x15943e686310606 0x1a244e489630b92 0x1c9c2c48281113a 0x188433082970532))) (q (q (w 0x17842f4869d0c86 0xf9444885ed0bc6 0x11240168443088a 0x1cec3fe870c8233) (w 0x19862e080d10ece 0x179c03a863f13b5 0xa043bb821f06be 0xa5c14c81d903ba)) (q (w 0xf9408c81910022 0x11142248661005a 0xc7c1b341198886 0xa04145862d110e) (w 0x1a8c33884590b16 0x178c2f4889d0736 0xf940c881931122 0x24d40ee428b805a)))) (q (q (q (w 0x1884443887f0e4e 0x178c2f085e90c5a 0x36a330c02d1122 0x17ac1e8845b125a) (w 0xd5c1ae80750bfe 0x77410f888704ba 0xa04330801103b2 0x248c14582970532)) (q (w 0x1d1a03ac02d07ca 0x1d9c39d86e30566 0x1124221844500ea 0x150c3b040758232) (w 0xebc3ae81db1242 0x15b2145c39b0762 0xf0434d876111c2 0xe343a884c50cb6))) (q (q (w 0x1b8c3ac828b10d2 0xf941bf84590b16 0xa2e1268193072e 0x18e432c83990719) (w 0xf94238867d0d02 0x195c1cd838c86af 0xa2c2c5862d0cd6 0x252c17a835708b2)) (q (w 0xa2e0c6819307ca 0xe641cd86690ce1 0x124210808e871b 0x1d1a024c1db0ada) (w 0x26ca2a1c2f31356 0x17fe1cc838d0cd2 0xa5c14a828b0a85 0x1d4001828301a2))))))) (q (q (q (q (q (q (w 0x11240168443088a 0x1a4322802f0232 0x24d40ac83648007 0x221c31681db063e) (w 0xbaa03ac5e90bc6 0x19c42638075062e 0x116422d858b128e 0x64c05c80a90bd2)) (q (w 0x466148828f031a 0xa2e1cb839b09ad 0x129203ac84100e9 0x1d3c3708437089a) (w 0x212c37144d78d92 0xd940a8815909ae 0x135a2a1c4cd039e 0x97440a86e1030e))) (q (q (w 0x1d440c0879e8caf 0xd9432b86e30df2 0x150c2c282eb026e 0x1d40f883170a96) (w 0x11c41e6828b124e 0x63414782910232 0x224405b85c10326 0x1a9434280a90172)) (q (w 0x1724235802d11be 0x1d7428284de8517 0x1d9c3ac88270a87 0xa0444381d70356) (w 0xbd422c868c8caf 0x195c32cc2930b16 0x237c1cb839b128e 0x195e05480b90bd2)))) (q (q (q (w 0xd94189899b0e75 0x221c0ee893502b2 0x196e2f48281051a 0x210449383cd1339) (w 0xd7c17d82f503ae 0x2dc32b865b0526 0x195e46f80a90172 0x21bc25e89b70d3d)) (q (w 0x2e4448828b0cae 0xb446f869d0152 0x15ba145c5c9087a 0x7c41de854d03aa) (w 0x11c434683eb07c2 0x251c2c584590b96 0x1a1405b83990736 0xa3c21e86b50d4a))) (q (q (w 0x62415d80ea8caf 0x1b943a4873d0f22 0x19ae22680ea8cb7 0x1d440c486b18576) (w 0x1d3e39d86e3129a 0x28c32b87778b96 0x18b23e6c8df0d6a 0x14ca3fec25904a2)) (q (w 0x7b42b7881587d6 0x1ff40eb81bd1226 0x136c149484b8b96 0x1c3c1d9884b0502) (w 0x178c1cc839b128e 0x237c35a86a50d3a 0x2a405c85e10c42 0x93e12b824e9097))))) (q (q (q (q (w 0x237c12bc6b50eed 0x1f3605187cd1096 0x64c2e589491299 0x1ad4051828b0f9a) (w 0xb42f0862111be 0x1372145c0a90172 0x1d64413875d0a0a 0x167444381db0356)) (q (w 0x251c1c0866d0b16 0xe5c1cc839b0762 0xf043a847cd851e 0x1f343718759104e) (w 0x2a42f485e3072e 0x10fc1bf802d0172 0x83403a47cd8516 0x17a4140828d110e))) (q (q (w 0xbec17a89669097 0x249c425829306be 0x22741e683e707d2 0x188444887cd0e4e) (w 0x2a405c802d0bc2 0x11823e6c28b087e 0xd941e988698282 0x24d40de8159073e)) (q (w 0x14c40ee81d703da 0xa0414684b9110e 0x17a444885870b12 0xb42f086210d3a) (w 0x8a404744b98326 0x19c31689350ab6 0xbd40ee81d71262 0xa4c1af836105f6)))) (q (q (q (w 0x64c1c183870972 0x199c05b85c90f9a 0x178c2fc88df0d3a 0x10fc05c80a9005a) (w 0x18b21b0c4490516 0x16742e58533044a 0x251c1c0866d0b16 0x6341cc83b1075e)) (q (w 0x14f42b74225851e 0x1dda25cc7fd0c5a 0x2a42f180a3044a 0x237c35a869d0172) (w 0x1124145843f005a 0x5ac49647cd86c2 0x1f3439387769193 0x188446f86b50146))) (q (q (w 0x2a405c802d0bc2 0xd84224828b087e 0xcec44f82d68f9b 0x23862c982b1055e) (w 0xcae36b832b0e61 0x1b64377c1810ddd 0x19144cd833b11c2 0x75c0d581dd0512)) (q (w 0x227e44f86d891c3 0x93c10f893503b1 0x172a10fc5e30c5a 0xb446f89318d6a) (w 0x1a4001844906c2 0x21e40de494d8c8a 0xcaa43cc1f105be 0x258e0ee803b11c2)))))) (q (q (q (q (q (w 0x196c0c984ab016e 0xc051843f0706 0x1c3a4b4c64500d2 0x9843d3899b926a) (w 0xe0c4a689690aca 0x10fc1b087cd0326 0xb42f086210516 0x191405c80a90892)) (q (w 0x1cb2145c00300d2 0x50409442e385c6 0xbfc102814186ca 0xd860aa819d122e) (w 0xd9417f82f71081 0x75c49a808f0286 0x4a22b2c15503ba 0x15941af888701e6))) (q (q (w 0xf341ef83e9124e 0x186c1b08727113a 0x17842f481550c42 0x10fc00b86011122) (w 0xd54145864505c6 0x112401680030136 0xc5c18f862c86c3 0x8a449a81da862f)) (q (w 0x454316814700de 0xc5c0aa836505ee 0x3cc43e45658bc6 0x15941af888704ba) (w 0xb8c21f87d7070e 0x178c2f481550bf2 0x540c786011122 0x26c1aa828b0c8a)))) (q (q (q (w 0xd84224802d0006 0xd5414582e28f4f 0xbfc03181408f9b 0x26c0ee8565126a) (w 0x55c4cd406382aa 0x1784310806304ba 0xe1c30088910bda 0x1f3421f87d7002e)) (q (w 0x112401683610f4e 0x1a432285c90136 0x51a031c28b0006 0x47408b86750806) (w 0x5062f68930822f 0xd861cd83b10dd5 0x249c34689cb0add 0x22741e683cf07be))) (q (q (w 0x45c21f814106c2 0x7b41038287065e 0x186c0ce891703de 0x17b42f185e90c9e) (w 0x26c00a86011122 0x24c20a0c449005a 0xef438785690c4e 0x27437145698736)) (q (w 0x8d436d46eb8e8e 0x26b400786910ad2 0x11ac0a08449005a 0x252211ac747087a) (w 0x2d42b4c5e10c42 0x26c0518747046a 0x5060a08449005a 0x1c8c39889d10db1))))) (q (q (q (q (w 0x1ad40518776846b 0x10fc1b080170bda 0x26c224802d0282 0x172c1cc874e8283) (w 0x18042f686750d6a 0x1124016809b0146 0x7640d586ea8e63 0x1cc4375c00f002a)) (q (w 0x1d0c3c789248e63 0x1d3e36c87450e7e 0x1cac2f289830e51 0x20d44c4472986fe) (w 0x1b5a3bbc37f0e52 0x1d3c3bb86d5106a 0x17b412b477786fe 0x1cc421f87d7002e))) (q (q (w 0x26c224802d0282 0xc05180690c8a 0xef2031c0630516 0x11c41b383e103aa) (w 0x6341488119062e 0x10f446f8685016e 0xd9c18f81bc8283 0xa04146888703ae)) (q (w 0x237c0a08659037b 0xbaa0a0c9470736 0x249c12bc54b131e 0x73c1268887026e) (w 0x11c41b38369079a 0xa3c1488119062e 0x2e42f485e3031a 0x237c34286a50136)))) (q (q (q (w 0x25ca08cc0b7005a 0xa341b7428b879a 0x24d426381590b16 0xbaa18fc1dd03ae) (w 0x221c18b82f50502 0x116422d831f04aa 0x259a32cc5e90bc6 0xa4c17d82f5110e)) (q (w 0x11c41f683eb1096 0xa2c49385e90cb2 0x46418b89768cb3 0x50432c818d0522) (w 0x17a42f18891016e 0x178431088df0d0a 0x46604d802d0172 0x18b41d989210fc1))) (q (q (w 0xbec17a86590a62 0x1f2c34f886f0e1e 0x10f408c81930d2e 0x1a142f18891016e) (w 0x178431088df0d3a 0x46604d802d0172 0xc5c2ce888706cd 0xa3c148858b0d46)) (q (w 0x251c1c08727031a 0x178431085e90bc6 0x4dc12b41418172 0xda40f881cf04be) (w 0xa4418b807506ce 0x26c2f1818d051e 0xbec17a866080eb 0x1d4425829304af)))))))) (q (q (q (q (q (q (q (w 0xf341f383e9124e 0x2e44488141113a 0xb446f86a50136 0x6f4443831e80eb) (w 0x95c14985870502 0x10fc03a81930fae 0x18842f488910232 0x26c01680b90bc2)) (q (w 0xef402188c880eb 0x11c40f882e507c2 0x1a1422c868d05d2 0x89c11481468233) (w 0x88c11081468283 0x24b20dec14103ae 0x3ea0dec1bd065e 0x10c0b581bd08b6))) (q (q (w 0x162c140828f0e1e 0xe641cd89470232 0x17f432788df0892 0x18842f186150c1a) (w 0x10f405b80b90bc2 0x12409d82328233 0x17cc0ed893500de 0x5ac0a342298bc2)) (q (w 0x88e12782230442 0x19c30a862d0452 0x992114c5e30bf2 0xc7e21082578116) (w 0xc7e18f87b50ad5 0xbac09d804903aa 0x131411481f101ee 0x116422d858b098e)))) (q (q (q (w 0x17e4238853300ce 0x17842f985e30c6e 0x3de016828b124e 0x1bc119813b011d) (w 0x131411181db126a 0x210431680fb0b16 0x178c30a860d0d1a 0x1ef40ed406f805a)) (q (w 0x131c09f81370453 0xece016858b05d6 0x4e60b581390119 0x4e40a3809100e1) (w 0x161417484cd03a2 0x178c30a85fd0766 0x1c60f8802d124e 0x162c49a84c703b5))) (q (q (w 0x4ec0a182e5011e 0x249c2b9854b00e2 0x2322038c1f1005a 0xba4172854b04c2) (w 0x2460f8858b099a 0x4de09d813705d5 0x22c0a1813f05d5 0x13142b58265026e)) (q (w 0x73c0ea80910b0a 0x1be03781f100e2 0xf3c1f683eb07c2 0x634147829101ee) (w 0x17f4352869d0cf6 0x249c2f186370c2a 0x26c01686850516 0x210410f81d680e3))))) (q (q (q (q (w 0x15c4297820c8123 0x216044808501ef 0x51c03f808301ed 0x75c49a84c9010a) (w 0x5ac0de407f83ba 0xcbc03f8083849e 0xa04146809103da 0x178c30a85fd0c9e)) (q (w 0xb640a3407f924e 0x75c0438081049e 0x162c32f84c7126a 0x116422d807f0526) (w 0xa2c49385e308e2 0x244041820c80ff 0x193c140828d01f6 0x178c30a860d0bfa))) (q (q (w 0x162c26381d68107 0x216181868d03fa 0x21e0438081028d 0x197c263893503ae) (w 0xb7c16c82dd0b16 0x20c14980850113 0x1fc1e783ed07d6 0x2244145892700e2)) (q (w 0x178c321869d0d0a 0x502038c02d0136 0x464038407f8272 0x26c05c889111be) (w 0x2dc2248075005a 0x88c03f81da80e3 0x162c22f859d0c5a 0x1a8c0c6828f00ce)))) (q (q (q (w 0xebc4a383810e4e 0x17e444880b70762 0x178431085e30c2a 0x1fe04d802d0172) (w 0x634147829100dd 0x18dc30a85fd0d4a 0x26c01689270bc6 0x178c321808480df)) (q (w 0x1bc04182930112 0xf7c1f383e9124e 0x1fc44e83cd079e 0x224446f8071087e) (w 0x1d404d802d0172 0x2322037c0b70892 0x10c22d81f105b2 0x1c3c437847111e6))) (q (q (w 0xe6c1c187d7131a 0x190c30a85fd0732 0xa2c49340438326 0x2e405b843d0f96) (w 0x2382038c8df0d0a 0xec49a832b049e 0x196c0c984ab0e1e 0x10c038843f0146)) (q (w 0x1a142f0862100ea 0x2e444885e311be 0xb4034806f016e 0x1914001809b0892) (w 0x8044b1407f80c6 0x64c25588670122 0x1c421f80a30cb6 0x178431080750086)))))) (q (q (q (q (q (w 0x22442f188df0d0a 0x1a403780b70172 0xc04d8449005a 0x1fe03f80630c8a) (w 0x17bc0ec80871269 0xa4c43c82d905ba 0x64c021807f0502 0x1a14310807500de)) (q (w 0x237c44885e30bc2 0x1a432280b70172 0x112401680030136 0xf8410a404380c6) (w 0xef4387825d04be 0x26b400780150d22 0xe6c1b0843f0cea 0xbdc1b4406f8732))) (q (q (w 0x178c2b28317110e 0xdba03ac1550bd2 0x55403a825505fe 0xb404d89ad1122) (w 0x61c3dd40758892 0x1b5439286bd089a 0x1a4421f825d0afe 0x19140378075002e)) (q (w 0xc04d80a300d2 0x10c0318449005a 0x1d633a843e80df 0x99203fc39906c2) (w 0x12bc041c08b0ad6 0x984298408583aa 0x21438784bd126a 0x7bc172858b0ce2)))) (q (q (q (w 0x6ac1148221065e 0x100c1cf82e1013a 0x45c37183fb0802 0x484237811d0cea) (w 0x17a4448843d0e8e 0x18dc32785ed0d3a 0x1fc2f086210bc6 0x26c224802d135a)) (q (w 0x23c09f8128810b 0x131c0ed893502a6 0xa1c493868d0b16 0x8141e683cf07be) (w 0x67444e81ef0406 0x17a430d85ed1122 0x54c0a34087805a 0xd2c49a822f0462))) (q (q (w 0x3d4493884103b6 0x2262f1862d07a2 0xfec1cf85730eed 0x16742c54091872e) (w 0xf4c0708089013b 0x12c41c384b50122 0x224404384ab031e 0x21e01685e90bda)) (q (w 0x6ac11a802d0ad1 0x21e32d808703ae 0x218c070809d0c59 0x178c2f6892707a6) (w 0x15ac3bb40898bd2 0x2241fd8401073e 0x12ac2588387096a 0x186c1cb81fb122e))))) (q (q (q (q (w 0x197c2c540918bd2 0xa1c12789350d1a 0x3862f485e30bda 0x99437984c90ad5) (w 0x186c2f18637126a 0x20432f40f58bd2 0xb6c16f81470b16 0x3d40a9812905b2)) (q (w 0x3840f781f101e6 0xf7c1f383e9124e 0x20644e83cd079e 0x17b43fe81570eed) (w 0x3861c384ab0bc6 0x1ddc38782611269 0x222079c5e10c42 0x7bc079839f094e))) (q (q (w 0x204255838701c2 0x21421f80870122 0x26b4448807f0cb6 0xb41cb809b0146) (w 0x1a432286eb0892 0x1bc02180630006 0x1a8c33888588007 0x110c222819307ca)) (q (w 0x10e1cd827f0f46 0x18e3e481d10779 0x1a34238831507c2 0x64c4a3858b08b2) (w 0x1be21e868504fe 0x1fe0eb81ad0c59 0xa4c1af82fb05ea 0x1e6c119408184fe)))) (q (q (q (w 0x23b4443831b035a 0x162c1c086a30b3a 0x10c0378947087e 0x17a41cc839b0a8e) (w 0x9fc4a585ed0d4a 0x2272042c18d0326 0x21e221844507ca 0x26ba044c1b111b5)) (q (w 0x249c048c3cd0516 0x214043808901c3 0x252c0408193031a 0x1a142f1827f0b92) (w 0x64c32b40818bda 0x3d616f868c81e7 0x220448340f788b2 0x12ac47985290eba))) (q (q (w 0xa4c07b858b128e 0x10f42e5856101e6 0x1ad413f83970b26 0x2dc1cd83ad0c86) (w 0x7f416f862c81e7 0x774149858b035a 0xec4112867103b2 0x10c079843f0fae)) (q (w 0x17a42f1827f0736 0x2042f686b50d3a 0x1e8c0c9808681e7 0x1284247879281f7) (w 0x45e371818901d2 0x1b943c8818901d1 0x45e20c81168233 0x45c2b741378972))))))) (q (q (w 0x4dc172858b098a 0x9fc4ac803b0232 0x3a208bc953031a 0x1b4209bc18910ee) (w 0x4e636782d50faa 0x39424f848f0e19 0x1d9c0c4813706f6 0x205408b824b0272)) (q (w 0x249c4a983130e8e 0x164c23585cb0516 0x178c2e08289053a 0x17b435a869d0d0a) (w 0x3ec05b80a30102 0x6340c9864501e6 0x22f 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6198651001502234492969),(2,220453289377796),(13,972878685320454277),(20,756671264831381529),(23,50779349004306304832184340),(24,549710667148427718203127570580),(26,3320765255823787081732),(31,30226466246611606060605444),(33,8194274240581473195515922274729990),(34,454899300049461268),(36,1132426369749536626873434123211178495705852994308893991139165819944964),(49,2109568691251464629348921954869285),(52,6198678032446518968361),(53,62870525954606529082695816),(55,37269696840458450238804988631527151543032373018645),(56,17282012698852485757972476700810952710),(58,2877998336217679282182),(59,9445602261634590695569),(63,980479945325401194999694303268),(64,1438569587724836328267404373255435418450575364),(65,227491500087067029819193580965300981034626958839873544),(66,11510574377281573480533912905029339795958425239556),(67,3689673084911405285380),(68,2089249138005804045391750877986820),(72,861636493403024875272808742916),(74,62870636594538024132477063),(75,9445881514501053186207),(78,53882177151026),(79,8191075032088595030158),(87,238708374114467845),(99,98966516703367),(112,7058531112064597666393034326065156),(120,1026926830060511301),(121,15347205761562205477471911721440098084849100832772),(122,1837537925454839869),(123,1837537925454864445),(125,178279990342653991130885046276),(130,76773873955536453938405523),(131,999920078253432979),(139,1029933544232694474931040657523591716205143867547482898436),(140,76773910655348924578594840),(141,4722659250933506220053),(155,869278850655256648),(156,348490353709866037065783779531443038027800),(183,77380661294719091550183581),(185,6789163014883583885457),(188,132504104681649),(193,544739561115796603091879657488),(204,454892702778163205),(211,810740302977540228),(212,68916889154720540321357977),(215,576530577600520251),(217,544992186538991623),(223,869295895434617001),(226,9408879915221015519407),(227,1044962120432017543),(229,1035932930072174726),(249,17531416866987303042596868),(260,9500652770470268142757704431429170540243304103940),(265,9445818464106941382829),(267,549711874266461908909627220116),(269,8744747577974843482260),(271,141569428867573553478963633728785825710084),(276,9500652770468108066127486679072313332726499426308),(285,9445818463007429697712),(287,172883548876049768854746374333885168271364),(288,131404995559591),(291,131957436235919),(292,1148524020201087142),(295,1783457341564592145),(299,413801968990553399821884927436806659604488),(308,127558851878983),(311,972878685320454165),(313,9445602263833815277713),(325,191321265004572),(339,1482872),(345,140200686051481),(361,1148550411701772486),(369,475419754434590331868847439913),(371,4462608008439061345048625762517020),(375,864795044384964763),(386,77078171670982740577353880),(395,1783461190794838047),(396,1819524072808636460),(399,1132442824795109838933855672903004069535441184784900057463470495465480),(403,1148550411634647238),(409,106115691282591),(410,140200686117036),(414,980479946911834696137732071462),(415,32989308690457),(418,140200551833772),(421,495453140528439334),(425,113260906021007),(427,30226576990126443101126660),(438,122106230719553306315980829),(442,7121258460751732916254),(454,3689794720588144123975),(456,1085493417767805061),(458,70126110225837986101665990),(464,1837538473331605580),(480,8892362078356879474841),(489,224306412503116),(497,200118431785009),(504,9445705857621368021152),(516,21103786602892507090815998377026797572),(517,1153042465383112864),(519,38689795687281930933903401),(520,122608969900166),(521,70126220834231088076603526),(522,918843738142531741),(525,454893802491289620),(544,55531511422981),(553,302341941268272041354338052359177073315026773561524232),(562,1153041915626913947),(563,534848433545741433865466085508),(596,7121235930107399798814),(604,8032114010139774500102303992086569),(605,3837377684774584492037),(615,727945316943233637798138675225),(617,77380144848956314797605031),(618,1148524020133765273),(619,633897843780579608448899153936),(621,53880163885106),(623,9408924972660920205478),(632,131956697145449),(643,5922721126019523290836145675747332),(644,1071983720276615337),(645,1121528813870317752),(655,8597047484457519939624),(661,4722875446808921350192),(671,38689795687281930933903377),(673,9408924971009437909094),(674,38387490413869084560539692),(681,1085495069048758447),(683,140754603008207),(685,12027736547755672788998),(686,1144046262788087982),(691,99510097723422),(719,68916889154720540320301080),(730,9408924966059018231953),(744,141295700803648),(747,9187564043775398912184),(750,213856219611140),(751,16710443045),(752,216055242866692),(753,218254266122244),(754,1026930678283411508),(755,213858904293420),(756,222652312633348),(757,3318039),(758,224851335888900),(759,3837377660034230853670),(762,455617247536205812599328923742),(767,311991116366162441980286025778),(768,1918587497650908610564),(769,3252501),(772,833250047998459944),(773,3350807),(777,21103948854739882458291185235618340889),(779,3350817),(782,3350821),(783,3186983),(785,3252519),(787,3350823),(788,216057927548972),(789,99516943638582),(790,217707194990636),(791,14499402080404399087634),(792,222105241501740),(793,224854020571180),(796,213861052039244),(797,216060075294796),(798,220458121805900),(800,92369178271848),(802,92367097757721),(803,68916889100670190986952728),(804,3350845),(805,106115691372716),(808,1012673340068401136490722476062),(809,869295344739147911),(810,106115221610668),(814,11601829021189110572105536806824076565846899728390),(817,30830929165428868883472390),(818,3318087),(820,222657145061452),(821,905324690909896852),(822,217709342736460),(823,224307217989731),(824,222108194734179),(825,1801509128435875898),(826,3431445694425239535622),(828,140200014823583),(833,3318109),(836,3984965149811403989012),(838,1837537925454839866),(839,1819523526945357882),(840,468400752277233669),(841,3285359),(843,3984965149812410720297),(847,3837377668281373466665),(848,85766269542453),(849,27203635175230170374225926),(851,1026930674324283433),(852,18135842856281024290144260),(853,9187379325810657009681),(854,3732416491816598016813702543351902),(855,32989040254996),(856,7416460412975374868628),(857,4722659245985703919645),(859,246385371101296419589564443303427814129685),(861,88520953937936),(867,8486263457566811160592),(870,8855018186257331568670),(873,833265441161150488),(877,544751953564741418359955095576),(878,4505289598187145613911249217521060135039254572),(887,864779649409351708),(889,722988418703555085364703068164),(903,727940178934492589958258294790),(904,833250047327371304),(905,6825997952930667626524),(909,1035937876733272169),(916,564560506383721308356071694388),(922,1482852),(935,490283500006225889232272490520),(937,905310946544746641),(943,101716972716056),(948,6912983113),(949,21103522817663573781386730943262277636),(950,122609372594335),(951,576530579479601183),(952,17249017920),(953,10805051422),(954,972878685253345416),(956,495453140528439366),(957,2576165629566457403521930789109788),(958,77380661380308377741394079),(959,7969822186295729324062),(960,9445854480807251869865),(961,140200082071711),(962,833250047998476328),(963,833201119059836952),(964,1153058409375269017),(965,1270082716897075218),(966,864792291981131801),(967,977386682523910208),(968,1144033612632408136),(969,977367990826237982),(970,4722938507098839326775),(971,136905372541112),(972,106115355779241),(973,30239925592079),(974,8191070527389791625358),(975,9445818454209255964825),(976,977366891314610204),(977,30240126828564),(978,2039860),(980,77380661164109754017243289),(981,855785096552456327),(982,4563836957),(983,140200685854862),(984,8892303531561723437192),(985,6198831174628346757150),(987,9445881502405485650073),(988,127005942538409),(991,65289410679057909577621637),(992,4722938475759670657055),(993,3320765255821304053764),(994,3800484172986658922532),(995,30226466255621554296102916),(996,34088551882790),(999,571992890495377446),(1000,6174449693),(1001,77380144655275690619568285),(1002,9445602261634255151261),(1003,6778749001),(1004,98966515687445),(1005,3837386668333064380454),(1006,106115557138606),(1007,999920078253449373),(1008,4169419059958408093734),(1009,29140413874201),(1010,576530577600528435),(1011,4686017966014822866973),(1012,100066161770521),(1013,66497856775239681491280019),(1014,7416419872882147139732),(1015,1490969),(1016,1491096),(1017,12079800341),(1018,9445602264933595545753),(1019,4722938507100114706526),(1020,6778593300),(1021,106115557081245),(1022,1783487578738401321),(1023,7969822193993922060423),(1024,316946806270213574362648674313),(1025,17046945887),(1026,1837535725022380082),(1027,4169432575156343152648),(1028,4722938502151641219134),(1029,3837283095438514528273),(1030,127005942538375),(1031,131953610440816),(1032,20937450534489512910662396465415168021),(1033,1035937877538168884),(1034,1639370194458222636),(1035,8191183131675536392351),(1036,140200082071724),(1037,11693362435306314946569991057045713380834782887940),(1038,56631627423782),(1039,4722875449008145948743),(1040,131951059410985),(1041,9445602261634255257759),(1042,30225949715258441121996806),(1043,131950053367873),(1044,1490975),(1045,1491102),(1046,77380144655275690485457056),(1047,9445881505701738938527),(1048,139654083911801),(1049,15302459461),(1051,567483243352539160),(1052,4464621008333893271569),(1053,139646634762305),(1054,125357748330601),(1055,38690090848700107722194961),(1057,495452590638030889),(1058,3837206524347902402568),(1059,4021840617514677665836),(1060,106115221610655),(1062,869299739899117598),(1063,572019281996062790),(1064,427857359440871428),(1065,576530577600421935),(1066,4132561614353581309996),(1067,4132561616003654074417),(1069,1153061707239055519),(1070,1153061708514517214),(1071,9408924975959790911696),(1072,57181517660167),(1074,140202632290494),(1076,4501428942933745721375),(1077,106115557138460),(1078,77380661380308928101482672),(1079,468429892825489444),(1080,572023679438299195),(1081,57181383442509),(1082,6752269527285920596103),(1083,14563876936),(1085,663629),(1087,576496489585696785),(1089,12752183335),(1090,15053047628335000698926),(1091,1819489987478298665),(1092,1153061707239055532),(1093,1837538475210555468),(1094,1080995317645164735),(1095,463906499438460975),(1096,1992383481144800231428),(1097,9445705857071746121887),(1098,7969898751338826858631),(1099,8080394567646673240198),(1100,77380144830940816776732848),(1101,7969822202789545279623),(1102,30225949719762040749342724),(1103,58034342722994734245281801),(1104,549707644132965457774102315142),(1105,27447730180),(1106,405366852517306372),(1107,9445818455309774561440),(1108,6376087572),(1109,77380661294717441678770335),(1110,140754602696863),(1111,9408924967162623557777),(1112,1071984270166843593),(1113,8191295734861366821023),(1114,32988906012701),(1115,8449478083853298245780),(1116,7969898750789071044753),(1117,4722659250933036482577),(1118,9445732885817342533785),(1119,58337607600936672474423449),(1120,67076786413621),(1121,9445881504604508913823),(1122,972865490711019612),(1123,8117540284314816872607),(1125,127005875314841),(1126,8892330563606056345760),(1127,8892375597402300121224),(1128,7969898764533436194951),(1129,140203907670238),(1130,2398355985747239239697),(1131,7969898764534040232089),(1132,905324691513933977),(1134,1837528577726980174),(1135,224853684822022),(1137,14631444681),(1138,70377267904603),(1139,62266801009150399167463567),(1140,28110071226967416943869958),(1141,1040457421293019305),(1142,2140070035821533741060),(1143,12349530175),(1144,77378373754336013704224921),(1145,52506615454187398789449212973820444700),(1146,6678482550441326575761),(1147,130618134431408136),(1148,6789163015433339699335),(1149,7969898756287098986644),(1150,69825565777970),(1151,77380144655275139320225945),(1152,617050328923709508),(1153,77380403125886397871030424),(1154,174245675650135765502778361680871425097732),(1155,33539064520742),(1156,495453140528414793),(1157,54429382639636),(1158,31133308248328308227358724),(1159,4649007398022665568286),(1160,38387859393796452509343792),(1161,13503584176538181550119),(1162,57179906842632),(1163,10773348927599706152964),(1164,1148544913472209071),(1165,247726568686919684),(1166,9445818455309036028061),(1167,869295344739205279),(1169,292763115857453076),(1171,30830486416546749686530052),(1172,1810452),(1173,101716167409688),(1175,7416352309540343185424),(1177,572019281996062758),(1178,21761550277852453192908804),(1179,30224768984008543076139012),(1180,2039908),(1181,1837518131225501765),(1182,122106230440327381109776416),(1183,1220700),(1184,1148524020670595096),(1185,247606143699950350403966746630),(1186,8523472969),(1187,3689794711241959579669),(1189,35737685082141),(1191,27203708962205362278154244),(1192,1085498367584018598),(1193,463904850171043881),(1194,3320765255823787180036),(1195,6174449689),(1196,3837386668332997222408),(1197,4722938491703528972326),(1198,905324691513925785),(1199,12282282047),(1200,544992186539434022),(1202,31131795439656287464644612),(1205,454896551270432809),(1206,55530236583961),(1207,3837377666631099293704),(1208,468429893160738821),(1210,8191345279405808418961),(1212,127006345191593),(1213,1613844),(1214,77378373722804219242872991),(1215,38689795678274732551675952),(1216,1148548761762930878),(1218,4899381253),(1219,67128610250035723738770493701521481745),(1221,270245118056210477),(1222,3837377671030152536105),(1224,38690312209626795227201574),(1225,106115154305177),(1226,3837283095438648746001),(1227,218256749248516),(1228,6778749005),(1231,123315156539183880288657470),(1232,58336869447407360383950900),(1233,418884248603820060),(1234,4722875446808518713392),(1235,1245239),(1238,3468222088432792543236),(1240,123314123377391768384897028),(1242,8892375589155761586312),(1244,13423255621),(1245,12147302469),(1246,1159774876231794246943745608293071878906494980),(1247,15053110671582152835122),(1248,310765968152494085),(1249,314458835494442992788274585606),(1250,3726535066004918345748),(1251,9500652770468108066122534918915171811626902929412),(1252,901254202360083722422404325396),(1254,6612382481827327892586517643018246),(1255,3431333108283651366932),(1256,100617462005913),(1258,2576009637333004807194080471728132),(1259,105561774350457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1267724,get4 s1267724 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1267724 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ac3a888b91041 0x62409b837b01ca 0x8a412587470272 0x158425c81f100e6) (w 0x1ad42e085930b96 0x18540b285fd0bda 0x6c44a983130bc6 0xf7c1f383e9124e)) (q (w 0x45c21f889d079a 0x35c14e8193031a 0x2dc05180810512 0x34c06c80f301f6) (w 0x1ff40eb40e58c8a 0x6c40704117920e 0x1a142f185cb022e 0x1d9a070c5ed0d6a))) (q (q (w 0x6241bc870d0682 0x12b42b7824b0272 0x1d1c18182df0b16 0x45e17985c10b96) (w 0x156c20084030412 0x1c43e2843f124e 0x594072829301c2 0x20407980fb016e)) (q (w 0x199c35a86150c86 0x19142c985ed0bc6 0x36406b80d3053a 0x1e8a040c27f0512) (w 0x21a070c0b90322 0x3842f4841b0086 0xd9c1d8884481cb 0xa44037825f087e)))) (q (q (q (w 0x2dc07085ed010a 0x1be06980d901ca 0xbec17a888700fd 0x1bc03fc27f0526) (w 0x36407085e90bc6 0x7443e4406f81a6 0xf841728062810b 0x10f422c84710d1a)) (q (w 0x76a031c0b70d0a 0x23b40d687c90442 0xec41c083d30b3a 0xe640c68063087e) (w 0x7f41d881dc80c7 0xb7c07b8303087e 0x2dc13f80630526 0x3ce49d843e80c7))) (q (q (w 0x9fc4a380630b15 0x20040ee40638c86 0x74c1f183bc81f7 0x7c4483854d01f6) (w 0x21bc10588f30a62 0xe0c3eb898d0d2e 0xe6c03780630326 0x17b4352869d0732)) (q (w 0x2dc07085e30c86 0x18e06980d901ca 0x1be2f686850121 0x8a2024c0670091) (w 0x124048c3ed07c2 0x17b433d879b045e 0x17842f985e30bf2 0x162c262804881f7))))) (q (q (q (q (w 0x23b403982e50122 0x17e42f6867b01f6 0x17842f985e30bfa 0xc7a024c9270362) (w 0xf84041409180ce 0x162c262809107da 0x754476807305ca 0x19ec40a80490fb6)) (q (w 0x17f42fc85ed0d3a 0x59449381b10c6e 0x1ca024c5e30c2a 0x13142b54083845a) (w 0x22c17282650b16 0x8a43ed81d511da 0x22741ef83e707d2 0x2240b28049087e))) (q (q (w 0x18dc30a827f031a 0x249c4a980830362 0x178c2fe80b700de 0x7f4483821e8093) (w 0x1240eb829301f7 0x9fc03789270362 0x74c12b4049816e 0x162c256856b138e)) (q (w 0xc0c0f8890705be 0x1004201820900ce 0x249c2ad8165070e 0x1f14149807f087e) (w 0x9fc024819300e2 0x17e42f686670bd2 0x178c32186370c2a 0x2040728063016e)))) (q (q (q (w 0x35c069864501c2 0x123c3be404981b2 0x1d6c3ab87550e0e 0x1d841cb854280c7) (w 0x6ac2e080630ece 0xec41d781db0ade 0x81c2a68675087e 0x67448b81f903da)) (q (w 0x186c2f686a501ae 0x36406985e90732 0xec403a40638736 0x1e2c2c5407183ba) (w 0x76403282a10252 0xb8c21f83b10702 0xd541af825d06c6 0x178c30685f901ae))) (q (q (w 0x1c41cd85e90ce2 0xbc4d6839900c6 0x36422480690092 0x1d6322800301a6) (w 0xe042c5859d07a5 0x19d4316843f050a 0x178c03a85cb04a2 0x17a433885ed0d6a)) (q (w 0xe6403180710736 0x1a4024802f135a 0xc06980d90892 0x9642e540758c8a) (w 0x18c038807504aa 0x1a4024802f135a 0x191406c85ed0d6a 0xc224839901a6)))))) (q (q (q (q (q (w 0x1d633a87d680c7 0x364069839900c6 0x1240178645135a 0x18e00180690892) (w 0x10fc2b788110b95 0xf34200889d0a66 0x75c0d889270ab6 0x1ad434e8667033a)) (q (w 0x34c2f4861b0bda 0x57c094408181b2 0xf3c4de80fd126a 0x204421f889d079a) (w 0x34c2f1860d01ae 0x113440940e581b2 0x1b8c07388c5058e 0xf7c1148151113e))) (q (q (w 0x6c401d843f113a 0x26f403986750982 0x28c22480d7124e 0x34c2f185fd135a) (w 0x10042b7413781b2 0x3942e5813707f6 0x1ad41018207040a 0x7bc06980d90bda)) (q (w 0x11244d6808103da 0x19c41e889be8273 0x75c0d882a1124e 0x112404081ef0272) (w 0x34c2f485ed135a 0x9842e5408181b2 0xd54171413984ba 0xc22480490277)))) (q (q (q (w 0x22b437f413f80d2 0x1d1c37183750e5e 0xf3444e843f027e 0x92c09c8935137a) (w 0x12401780d70102 0x17b435a80690892 0xc06c864501a6 0xd92040c0630b82)) (q (w 0x161c14f8461022a 0x27208ac08902be 0x27629e862d050a 0x19d41e981150b96) (w 0x75c4398935031e 0x6c442184a712b2 0x17b435a85e3124e 0xa84119862c827f))) (q (q (w 0x1b2a0a0c285053e 0x20ac3a886e30ea6 0xb7c1b2815f0287 0x17b414e868d05ca) (w 0x51e1e880d301b2 0x57c31682f706c9 0x75c49a81ad0546 0x51c2c584b103ba)) (q (w 0x10042f180a30282 0x18c040813f0806 0x204421f80d301b2 0x1124024802f135a) (w 0x506001864500d2 0x24d4151815f06c9 0x63c17f896f03ae 0x26b406c80d30282))))) (q (q (q (q (w 0x1124024802f0c8a 0x204031800300d2 0x51e05181428283 0x54e090811d011d) (w 0x1b8c07382c70e59 0xbc0518645113e 0xc03484490092 0x26843a341578076)) (q (w 0x1a400184490092 0x7743b9815682d7 0x51c0a9843f096a 0x100c0a085cb0ade) (w 0xa7409f83fb0802 0x12401789ad01ae 0x17b435a80690892 0xc069864501b2))) (q (q (w 0x210a040c08100c6 0x17b435289270a96 0x28c14e8142827f 0x18c2248049005e) (w 0x17b435a80810272 0xc069864501b2 0xb1c073406380d2 0x4a2040c1890e52)) (q (w 0xd9c2c581690f16 0x1bcc04682a30542 0x19d421f83b1075e 0x80c10281ed00e6) (w 0x18342fe8071033a 0x17a430d85e30c2a 0x221c2ce86a280e3 0xe0437982a10b16)))) (q (q (q (w 0xd54171843f0762 0xe6c33880710c36 0x26b403183990bd2 0x11240348049005e) (w 0xc06980d701b2 0x5a409441398c8a 0x18b412781fd03fe 0xa842c5878b0b3a)) (q (w 0xe0435186f3035a 0x4e433a843f0762 0xe641cd867100e2 0x12401789ad01ae) (w 0x185430680690892 0x34c2f4861b0bc6 0x18c00180d90c8a 0xfa410180e480e3))) (q (q (w 0xc5444e81d70c5a 0x46c21f82a30636 0x36406985e31022 0x6c40f6850681cb) (w 0xf341f48927026e 0x17a430d8449113a 0x1a32094c0d901a6 0xa840ce858b03de)) (q (w 0xe7c11489c70ce2 0x47433a83fb0806 0x4a421f812108da 0x17b44d6844901ca) (w 0x36406985e90c36 0x10fc1e6889c81cb 0x97449a82e3137a 0x39406c80d306aa))))))) (q (q (q (q (q (q (w 0x124017806300e2 0x191403480030892 0x1d1c25486e28243 0x39412581210253) (w 0xbc32280d700e2 0xc03484490092 0xe6403a407180c6 0x161c089846080eb)) (q (w 0x8bc11882a50452 0x17b433d813f0842 0x27449388430362 0x63c08a815702a2) (w 0x256401a81d7126a 0x249c0d88843094e 0x3644d680750bc6 0xbc21e864501a6))) (q (q (w 0x1a400184490092 0xcf201ac071070e 0x46c151831b062a 0x1f741358760813b) (w 0x1e443c9829b0f52 0xb1c0ee80eb0316 0x2040c487290076 0x2742e8874f0dc6)) (q (w 0xfec200839f0ae2 0xe5c06b837f006a 0x12ac03185e30146 0xbc4d6807100ea) (w 0x36422480690092 0xd6322800301a6 0xfec2018153028d 0xa7401a843f0cea)))) (q (q (q (w 0xbc4d6807100ea 0x36422480690092 0xd6322800301a6 0xbdc1b4811108a5) (w 0x97c4438935062a 0x17b434e85e904ba 0x1d4031838702d6 0x12401789ad00e2)) (q (w 0x34c06c844900d2 0x1c601a86450006 0x48c08e893d0251 0xd41258071087e) (w 0x26b403185e901ae 0x11240348049005e 0x191400180d301b2 0x5c09d843e806b))) (q (q (w 0x1124024802f006a 0x230a031c00300d2 0xdd439786ff0ba6 0x1b8c03187470312) (w 0x1a4412580d70c8a 0xd400b843f08d6 0x1a42248049005e 0x5c1de84190006)) (q (w 0x1240178035001e 0x18e00180690892 0x1cbc37f85b50e55 0x97c35b86bd0306) (w 0x1b6a038c46b04ba 0x18c038874705ce 0x1a4405a80d70c8a 0xd400b843f08d6))))) (q (q (q (q (w 0x1a42248049005e 0x136c14a40038006 0xe3435182830bfe 0x1d8c0bf88fe805f) (w 0xd637286fb0e7a 0x12616387dd0535 0x1b2c3a884191329 0x173c457879f0942)) (q (w 0x1b2c0a288d480c7 0x61c0bb870d0d42 0x1d8403181510302 0x11ac23c84470dc6) (w 0x1c6140888680d3 0xbe3a8839d005d 0x1a63b380690885 0x1d61c0839d0d45))) (q (q (w 0x2061e980d511bd 0x113445340e58702 0x120423e80e48223 0x1b2c20c880a8227) (w 0x10fc23588af0942 0x1d4442d870d0226 0x11e42e781810222 0x1d8408ac0b70df2)) (q (w 0xc03486e30e76 0xa2a034c7670c8a 0x215417e869b0d06 0x248c14c886f0a62) (w 0x64c22186891152 0x4860bb86e68237 0x206240847d0101 0x4a6015802703b1)))) (q (q (q (w 0xbf44a5807106cd 0x18f418c868108e2 0x248c1f280718cd2 0x109209bc443088a) (w 0x4a41dd8291130e 0x237c33b8075007a 0xf4c334863b0f8e 0x58a09cc0a90172)) (q (w 0xc641b3836904ba 0x48209dc18d0522 0x41405041218302 0x105402883490016) (w 0x11341e0839101d2 0x4e41ee83810ea2 0x28c2d0835506fe 0x2dc37c87610eb2))) (q (q (w 0x95436e40a182ee 0x4ec0d581d7049a 0x1844352850509ba 0x17b42f185e90eba) (w 0xf41cb839b0bba 0x171424183bd076e 0x113446641058ec2 0x268c1f081050ea2)) (q (w 0x5dc050843f08d6 0x1b8c3ac873b0ec2 0x2dc05c80a91006 0x168423c8645026e) (w 0x1714001847f08f6 0x21bc4cc40a180d2 0x2a42f6810587a6 0x64c08d81290172)))))) (q (q (q (q (q (w 0x1a423d847f0142 0xbc03140698006 0x1d1c37181890222 0xf943b085d10ece) (w 0x110c22288a908d6 0x45439d402f88f2 0x135437b40a18dc6 0x1b843b187450e72)) (q (w 0xd601a8748822b 0x2dc01a80a10229 0xbe01780358ba2 0x10e421488e7029d) (w 0x1c342ed84a10672 0x1b8c39d87610ee6 0x286221846b0e8e 0x1dcc37c85db11fd))) (q (q (w 0x1d1c371873b0ec2 0xbc24180a1016e 0x178c34c402f88f2 0x21bc1c582831392) (w 0x64c2218445052e 0x64c09480350143 0x19140018069005e 0x11ec23f8104806b)) (q (w 0x4a405088df006a 0x1914034802f0326 0x4f41b3402f8006 0x1c417e86b3090a) (w 0xf9431d86871346 0x110c22288a91246 0xd62e4825f134a 0x1f1c1ef83e70ae5)))) (q (q (q (w 0x11f405c89a50226 0x268c1f5897e80d3 0x11f4034843f00e3 0x69a034c0b7134a) (w 0xac44840218042 0x1c2050c3b503b6 0x1d42038c9a508ae 0x106424e844d0142)) (q (w 0x97c2df8539081e 0x1b8c386873b069a 0xec44181da8143 0x16ec050849501d2) (w 0x1be4386834d0302 0x10fc3b386e30e76 0x97c23c806900e2 0x2a405c80b70146))) (q (q (w 0x211c17d83668143 0x103c2b985a907ce 0x4a2082c25f134a 0x19a430b88df0276) (w 0x11ec08283df07a6 0x1a403880a1087e 0x17244d28035016e 0xbc001864504be)) (q (w 0xd606a85ec805f 0xa6414a81910506 0xaec3fa406987a6 0x1d1c371873b0676) (w 0x120403482f30ece 0x22b4386406987ca 0x1a603487670e8e 0x1a43b385d30e8d))))) (q (q (q (q (w 0x1a622184451152 0x1b8c39d84d50df1 0x2dc050c7670e8e 0xbc001864500d2) (w 0x1cec4c9880280d3 0x1a42d087470dc6 0xbe0018645005e 0xe2c46e82830bd9)) (q (w 0x110c2228689052e 0x120444840698326 0xa5c034838b0506 0x2242034c193088a) (w 0x2a405c83870102 0x2060c9812900d2 0x416437845708e1 0x237c3428081087e))) (q (q (w 0x64c0948069016e 0xbe0018645005e 0x11c433e80d30bb9 0x1344338406987ca) (w 0xf4c0d6858b080a 0x275447686730086 0x142f480870bda 0x36407082f901a6)) (q (w 0xf9413f82951152 0x1e8c0c68443088a 0x20606985e28087 0x1114454804300d1) (w 0x10e06c80e10886 0x1bc18a80850775 0x121434683ff07fa 0x4ea034c45d0d16)))) (q (q (q (w 0x19bc2c580690b8a 0x35c03f818d0112 0x178c2f488df016e 0x10c05485dd0c22) (w 0x1a6070827f01b2 0x19bc2c582e50d19 0x21613f87c909a2 0x19bc14980f50b15)) (q (w 0xeec04281b103a2 0xffc1fe840500de 0x1be345827f090a 0x14e43b389810e8d) (w 0x6c44a984d10626 0x26c42c589470ce2 0x1bc1e883cf08ba 0x17a446f80b708f2))) (q (q (w 0x22613f80d70152 0x1dac192859b05d5 0x3d613f818d0522 0x6c44a985a909a1) (w 0x7b40398208822b 0x19bc2c582df0606 0x3d41498115822a 0x3e41e9838107be)) (q (w 0x22432e847b08fe 0x2dc13f80d702ca 0x177431f861111be 0x17842fd80050c1e) (w 0x35c03740898152 0x1be05488df016e 0xa4c22383b70229 0x120c0b280f901ea)))))))) (q (q (q (q (q (q (q (w 0x11c414583e100de 0x1a4044843f08ae 0x184446f8685016e 0x1430785dd0c7e) (w 0x10c05485e10bf6 0x9fc06c80e10006 0x242002c645005e 0x82403389c703a6)) (q (w 0x18d42fb85cb0842 0x45c2b540438bba 0x18440b2863f0412 0xd0438640698bba) (w 0xec2e081190b76 0x108c13081dd0ada 0x244c039804300d2 0x1f1414e8289035a))) (q (q (w 0x17842fd827f0326 0x5941c18747070e 0x17ba021c5dd0c22 0x10a037c19301f6) (w 0xf4c22e858b095a 0x1ad4352867b08f2 0x9fc1c1806f070e 0x12b403482648087)) (q (w 0xb7c0e9858b0116 0x8240338303138e 0x10c1fe8407080a 0x35c0b2806f035a) (w 0xa741448383070e 0x2dc051819304fe 0x18442fb88df0d6a 0x2a42ee863f0c6a)))) (q (q (q (w 0x10c23d83a08087 0x64c082843f070e 0x1fc46f8685016e 0xa4c05485e90bc6) (w 0x36400281930f46 0x164c017827f01c2 0x2542002c0030c8a 0xcec2dd402f8a9e)) (q (w 0xe7401e83b88087 0x19e48186e0807b 0x171412e815f06d9 0x1be39a872c80d3) (w 0x10c3914073800a 0x19aa021c72f0e42 0x29c33a407f82ee 0x246413840e8113))) (q (q (w 0x1ebc1bb82390fb9 0x174c1ba82c70682 0x18c3b080910e8e 0x243c1ff83fd080a) (w 0x1c340bb84790ece 0x24600783bc80c7 0x386091811d06d1 0x242039c1cd00e5)) (q (w 0xa1426d40f587c2 0x3ee04d889081f3 0x16f41bb85590fb9 0x1cb2082c5d30682) (w 0x5f436841158b22 0x174c0b741178312 0x46e06a85e28233 0x544b884a70e1d))))) (q (q (q (q (w 0x2ee05d8001001e 0x2ea08ec30d06ed 0x110a05dc6030c46 0x7143ae41238136) (w 0x10c3af80490e76 0x1d1c37187670ba6 0x178c09481b30316 0x20dc240847d0cda)) (q (w 0x1ac42f2404388f2 0x45c2b386d50e42 0x48c02184830e8e 0x14001838b070e) (w 0x1cc25581cd0052 0x12621f84430146 0x1d72091c1b112c1 0xb1c3868767020a))) (q (q (w 0x1d1c39686e3022e 0x19b2082c4790246 0xe1c082848108fa 0x10fc1c580d3132e) (w 0xc002804900e6 0x2552082c1cd0052 0x34c082847b08fe 0x12421f838b070e)) (q (w 0x12603981cd0006 0x10a082c0f10dc5 0x111405180a7016a 0x1d1c323810508de) (w 0x12ac024846b0e5a 0xa4001800500e6 0x159c3964043839a 0xc00280430906)))) (q (q (q (w 0x2242224043839a 0x11bc06b8062820b 0x115c255859f0247 0x1b8c03980430006) (w 0x734024846b0052 0x1d1c0e680050e5a 0x111406c80888253 0x1b8c0d486f901e2)) (q (w 0x10c024846b0956 0xc094847f00e6 0x1439681cd0052 0x2a021c747039a) (w 0x1be404c81810f7e 0x1134396875f0176 0x29c01a40498dc6 0x19b41e9889b0092))) (q (q (w 0x1d44240847d089a 0x1b8c41b873b0ebe 0xa400280030e5a 0xe2c22180a30fae) (w 0x1cc0e6843f070e 0x200c03f8750806b 0x12639686e30ebe 0x110c05180350b42)) (q (w 0xc00280730fae 0x3aa01ac1cd0052 0x22203fc44d0302 0x1d4403f86f901aa) (w 0x28c0e680030902 0x1d84413852a80ff 0x202c0ea86cb115e 0x21bc43d8181077a)))))) (q (q (q (q (q (w 0xf404489a30df2 0x1cc23c843d00fe 0x120422b846b0086 0x178a03fc1cd0006) (w 0xe1c06a866d01a2 0x120403f84450716 0x1cc41b87670ebe 0xc01a86e308ae)) (q (w 0x1cb40e68029000a 0x39a03fc1cd000a 0x30c02480bb9202 0x268c37c838710f6) (w 0x5dc396875f08ae 0x1dd2078c6e31006 0x412094c44d00b2 0x4a43a88833007a))) (q (q (w 0x11bc33480690d96 0x1b8c3af880301e2 0x12ac01480050e5a 0x168401a845700e6) (w 0x1fc0e6800308fe 0x35c48740358086 0x17040888826807b 0x178c12e8177013a)) (q (w 0x36448d81431056 0x28c3a8838b01a6 0x1422187d7087e 0x10c039800308f2) (w 0xa43718035053a 0x246c2224069839a 0x268c4378387032a 0x115c01a8073000a)))) (q (q (q (w 0x18a03fc1cd0006 0x1fa031c3cd0902 0x11ac22b80630246 0xc39686e300d2) (w 0xd40e68029000a 0xe2c1c389548053 0xc23f847b00e6 0xd40e6802901a6)) (q (w 0x246c00a886e80c7 0x10fc22280e11346 0x11fc2e2831d00c6 0x10c01a802908f6) (w 0x1cc0e680050006 0x10fc1c388a48007 0xd0408e40058882 0xa60b882c50ba6))) (q (q (w 0x1e6201ac27912f9 0x174c1bd8377060e 0x1b9436881170682 0x1be2021c6d30db2) (w 0x2b43a3870d0052 0xc02187670886 0x143c26f40298c82 0x32c37140438386)) (q (w 0x110a014c02900c7 0xa601486e30fe6 0x1c7a034c33b10c9 0x36446f40738006) (w 0x9e4416882280ff 0xc2c19a409d8bb6 0xdda070c37b06fa 0x99c13687dd066a))))) (q (q (q (q (w 0x1f5c3a840e181c2 0x62422180a30fda 0x1cc166802900e6 0x149446740298052) (w 0x17407640f180ba 0xa43a340ed889a 0x22dc056886a8053 0xa405187590dc6)) (q (w 0x1b8a08ec4430c82 0x9b419a41238fe6 0x48a094c37706fa 0x1be208ec443023a) (w 0xb3423c870d0232 0x1d44072843e8233 0x464240847d0fda 0x62439680b7059a))) (q (q (w 0x1cc05180290e6a 0x14dc25f4029823a 0x1d9a072c5190342 0x7aa014c4430052) (w 0x121208cc39300a6 0x1d1a08ec3cd079e 0x1e641b940298052 0x1e641bd41378666)) (q (w 0x2cc36b4139866a 0x2cc37f413b8e42 0x1e0c386413d8da2 0xadc15a8640827f) (w 0x50e02b86c28283 0x1fb401d89150ea1 0x1204386817701ce 0x20ca0a2c0030e3e)))) (q (q (q (w 0x51e164859101da 0x110c21f80a3134e 0x54e001871f0e76 0xd9a0abc44d11f5) (w 0x5a6149894303f6 0x18b42c581b50ce1 0x5a417a82fb0d1e 0x20cc25580850546)) (q (w 0xf41ff840502ae 0x17a42f180030e3e 0x1a2c13f80d7023a 0x58c41f854a810b) (w 0x81c151836f09a2 0xa4c4a1816903f6 0xbec318416384fe 0x223c0b1816b85ea))) (q (q (w 0x20cc3a884ab0ce2 0x11742c5844702ae 0x60430a808507a2 0x1a942f185e901ae) (w 0x36413f86e30df2 0x2cc05b80a900fe 0xc38f873b0e5a 0x110c21f80170146)) (q (w 0xc42042c02902a6 0x40c097814d068e 0xf41fc83db08e6 0x35c386835508f2) (w 0xd3c1a381f6807b 0xf6c2aa809682c7 0x20cc072803d08aa 0x1c3408e891d0222))))))) (q (q (q (q (q (q (w 0x1be434580d70302 0x2cc05b807f0dc6 0x209c38f873b0e5a 0xdfc04285c11076) (w 0x54c221843f0146 0xa601484790006 0x120423e80cb121d 0x10fc1c387830e1a)) (q (w 0xf601481410ece 0x1c7c419893f01d9 0x1d72042c1410006 0x25e1cb839b0086) (w 0x446226805d0f61 0xf43718085087d 0xf639a80290956 0x1fb438681130ea1))) (q (q (w 0x24ac37c81810f06 0x28c05980b70dc6 0xf43968443087e 0xa414e871f0ece) (w 0x5dc3f640298006 0x3c201ec6e70de2 0xd3c4554085889a 0x1b3c05b86d481e3)) (q (w 0xd3c48c41138fb2 0x24541318046823b 0x54e2e48003134a 0x1ae20b7c3450555) (w 0x5440c081871072 0x5fe3d986e882fb 0x60e3f880dd106d 0x1c7c3a882c90fd9)))) (q (q (q (w 0x246c00783bd031b 0xf841f284450146 0xa422b8003121e 0x63e3f881210306) (w 0x12840f58577097d 0x5120c8c5cf0a32 0x30c0a2c71f0592 0x1fc40c786f90006)) (q (w 0x6560bb870c831f 0x1c7c3a385d301c1 0x512070c0030c12 0x6443b041458006) (w 0x6942f085f302a6 0x11343a88833070a 0x1c34005804f0eea 0xb2406980d901ba))) (q (q (w 0x2fc00184790e3e 0x28c222837f018a 0x243c0ca80e1028a 0x11ac0c1818f08de) (w 0x3863f8802908ae 0x51620c85cf0941 0x2742070c82901c1 0x32c09f41538382)) (q (w 0x63e0a081838dc6 0x1d74076881d0ea1 0x5044e881ab0386 0x54c005419180de) (w 0x1cc0c880bf018a 0x1d72070c0e1031e 0x54e0d581c3103a 0x4a4184830f0271))))) (q (q (q (q (w 0x38439641298ba6 0x4e60e1824681c3 0x2220c7c2b90251 0x64622283b7073a) (w 0xa5c22280190101 0x20606c827f00fe 0x37438f892b027d 0x1d1c329800a827f)) (q (w 0x1c20cac71f0e1a 0x237c222407184c6 0x243c24283e50d16 0x20433f419d88ae) (w 0x3640ce828b0d0a 0x614381408181ae 0x7f418141a582e2 0x185c0b38281011a))) (q (q (w 0x38c14b82990c92 0x4400c80130d0a 0x11141fe84070516 0x2cc4288001033a) (w 0x8ca009c0e10052 0xbec30f85e70376 0xa04265835d06b2 0xffc20384050cfa)) (q (w 0x38c14b890b0532 0x6400089a308e2 0x4c42883e50022 0xc37180b3088a) (w 0x6070802908ae 0x1b5c36c8185031d 0x18c00040138d9e 0x1ebc09c85bc8003)))) (q (q (q (w 0x1d1c1a685d3123e 0x1dcc182873b0e1a 0x16f42a7875c811b 0xd942e086cd0626) (w 0x1aa403282530d66 0x183407e8127040a 0x6426585e30bf2 0x57419f82990b12)) (q (w 0x32404682fd1296 0x243c1ff8405019a 0x11e42c986e3088a 0x2dc320845708d6) (w 0xa4000846f01c2 0x624377400180c6 0x28606e80a080cb 0x60437c41398002))) (q (q (w 0x63e226897482cf 0x25c41380710ec1 0xef42f085f3008e 0x1fb43a880d5076e) (w 0x2e4054871f057e 0xf841f284450146 0x1cec09f84811346 0x59c06e84570006)) (q (w 0xa407080010272 0x4fe0c487468273 0x11e439d80690e8d 0x132c3dc870880d3) (w 0x67648783ff080a 0x674240811b0cd9 0x1cc39d82bf0f06 0xa642c482830032)))))) (q (q (q (q (q (w 0x1a417e87ad1296 0x409c80b708de 0x6070802908ae 0xa2034c2cd0251) (w 0x20607080010102 0x18642c584b10335 0x34c2f685dd0d1a 0x111400c82f90602)) (q (w 0x20405b87a3052a 0x38400080d904fe 0x601484570006 0xa61a4834303ed) (w 0xe4213824300f9 0x43b340398786 0x1e3442682ac8003 0xe2c486874280fb))) (q (q (w 0x20639f851f0a26 0x162a070c0b901f5 0x6642f684b101ee 0x3de2228297052a) (w 0x1cea08dc0ff042d 0x50439d41298306 0x269c094872d0273 0x60e247811a8253)) (q (w 0x1c120ccc80f0016 0xb4a0c1c00b0306 0x128424787090a1e 0x60c1cd83bd0832) (w 0x3b41cb81990b9e 0x39c02780530076 0xef424781448307 0x60c01e86e70dee)))) (q (q (q (w 0x1d820a2c0e70076 0x51c38f41838b9e 0xc221843f0146 0x2a0a3c72d0252) (w 0x54c3a841998382 0x3b439d806f0c56 0xc094871100e6 0x1cec0cc862a80df)) (q (w 0x1cc03780bf018a 0x2240a2406f8252 0x111401d8399100e 0x26e4073818d0d96) (w 0x1c7c16480ed11ea 0x20ac0bb800308d6 0x54e43b8774828b 0xf94236804f0d46))) (q (q (w 0x31422286f90016 0x51405180c3017e 0xc38f82c91056 0x35c06980d90892) (w 0x4094806f053a 0x1d4082406f828e 0x1cb2082c46d0732 0x64043406f80de)) (q (w 0x110c14b80f70253 0x65c1494145888a 0x66620f853e828f 0x4e05980b70025) (w 0x1cec37180cb00f9 0x1c0c15c870080fb 0x1e1c065808d091e 0x164c221846b00fa))))) (q (q (q (q (w 0x1bc32080130006 0x4043cc83788027 0x414221407d8ff6 0x1f43678113028a) (w 0x1124247814d01e2 0x34c36881171282 0x36436c85d301ae 0x400980cf04fe)) (q (w 0x4e320806f0512 0x1bc03ec0b30dc5 0x78c0f083c4811b 0x1d4447187830cf2) (w 0x1d720a2c44506fe 0x69e419819d91d6 0x40c0a283ad0736 0x5c4247834d029a))) (q (q (w 0x11141cb86f90e1a 0x1cec06584490c82 0x516000808d0dc6 0x78c0e189b50e99) (w 0x1b3418982ad0562 0x12c12986b306ca 0x243402285f30c62 0xec41285e10bd2)) (q (w 0xa0414c80e30032 0xbf4236810502ba 0x32439d81451296 0xf941bf86e30196) (w 0xc0468443088a 0x112401683970c82 0x269c000806f0026 0x12e23a83da8027)))) (q (q (q (w 0xde40fb82110266 0x105c3fd81010206 0x1ebc078814d0b7a 0x1ba42e9848f0682) (w 0x1d1a046c7150dfa 0x23437c806500d2 0x2dc03280a101ae 0x4c03780030146)) (q (w 0xcec136837a80d3 0x1cec40c87470ba6 0xc3c2871f027e 0x80c07b8936811b) (w 0xa5422184450032 0x9fc06c80d30f46 0x1bc0018069011a 0x96c18b40698026))) (q (q (w 0x2360ac836f06d2 0x2860c081870d71 0x5f437a80430ded 0x7e437883170736) (w 0x1c4c376881901da 0x232021c3970302 0x209c046c87f02d6 0x15c3a886cb012e)) (q (w 0x55c39d82bf01ce 0xc07d871f0086 0x178c2f480b70146 0x374054802d0172) (w 0x25e08e81f68087 0x1534489831b0f91 0x4040358096823b 0x3a424c8495042e))))))))) (q (q (q (q (q (q (q (q (w 0x60c0cc86cb00ae 0x15e24781570ea2 0x143c2a782710af5 0x10ac21983da80d7) (w 0x1ac3b081990d96 0x128410b821b0206 0x3c441781570ea2 0x155c1ed406b891e)) (q (w 0x15c035847308ea 0x170442e882680af 0xe643ae811d00ae 0x20ac3a8848f0736) (w 0x237c3528157053a 0x28c001871f005a 0x112402180d70242 0x1bc05b800100d2))) (q (q (w 0x1bc05b86f90026 0x1b2404286c28087 0xda41b285c904a6 0x21c0228631062e) (w 0x1d400c85e90bc6 0xa0c140829911d2 0x59c4a582fd08da 0xc0a881870e3e)) (q (w 0xdfc221802d01ba 0x23643a84057888a 0x1cea035c0dd1256 0xeb41cd8097834e) (w 0x11141cb806b01e3 0x4224805700e6 0x1bc03480430026 0x6417d89368027)))) (q (q (q (w 0x34c3d1829501ee 0x110c222801304fe 0x1a4224802d0086 0x1d9c000800300de) (w 0x1b8c06585668003 0x10e08081368027 0x9dc0364057825e 0x15c095837307ea)) (q (w 0x1cea021c0430666 0x15e14d819f0caa 0x15c3ee81bf0e75 0x1cb44d3801280d3) (w 0x107c0c8843e8027 0x1d8413b86f90d96 0x20cc04e88bf0086 0x68c3f687511006))) (q (q (w 0x168414d88b7033e 0x10e000818908fe 0x1be04485ed01e5 0x63405a80a701b2) (w 0x28c034804310d6 0x62423f847b0006 0x26e422240438002 0x1a602181890fda)) (q (w 0x17b2079c1950e75 0xf4c222838501a6 0x110c226846f0ea2 0x2c012804f0efe) (w 0x120c23f847b0df2 0x2fc06180430002 0x3140798069018a 0x18240398069017e))))) (q (q (q (q (w 0x424180030026 0x2d4053806e8087 0x10e021874680d3 0x23c41be826d0665) (w 0x10e021872c80df 0xdca053c1890025 0x39c199829b03ce 0xa7414d819f1056)) (q (w 0x26e4403405780ae 0x23d401d87610d96 0x1fb441580e7013a 0x15c3ee818d037e) (w 0x4c0018609014e 0x34c04b405780e6 0x11343a880750736 0x2c236804f08ce))) (q (q (w 0x111422483970df2 0x30c05f80c50886 0x1cc05380570146 0x1cb43a380430026) (w 0x10e11581b88027 0x225202bc44d11a1 0x3c1dc4097889a 0x253a04ec385088a)) (q (w 0x107404840a7870a 0xe241d18549088a 0x18ec2f086650d4a 0x6e431086250c4e) (w 0x166420084c90456 0x1e5406985b112b6 0x11240168003063a 0x17b2048c0010b8a)))) (q (q (q (w 0x1d72052c0a50162 0x5744e040f38f72 0xf941e989a31146 0xda416d862e81ef) (w 0x18842d485a70b16 0x1d742678779094e 0x171400180df0eb2 0x111206fc0c9088e)) (q (w 0x1b8c06f844301ee 0x1cec0a085910f72 0x11fc23d80730026 0x1cca06fc9a70002) (w 0x46c00540f78fda 0x63416480ba8237 0xc09089a307c2 0xe7401383b88177))) (q (q (w 0x2ec0448049023b 0x11ec24185a1087a 0x374039800108fe 0x26ec21f412b81be) (w 0x42d080490256 0x122095c0df01ba 0x168409584451376 0x12606f80dd0002)) (q (w 0x1112095c5910e0d 0x1aa09bc0a31376 0xbfc299413f82ee 0xe5c1b58911109e) (w 0x1ee401c82630e12 0x61c35d870b0626 0x2143d581c102a2 0x1e4c005805d11a2)))))) (q (q (q (q (q (w 0xb242e2813f0e0a 0x1c044ae87328073 0x268c09b8039028b 0xdfc1f286690d36) (w 0x2fc0628443088a 0x120c00980490146 0xb24000847f08f6 0x46a024c0df00e6)) (q (w 0x39c01e8705009e 0x10fc090846b0fda 0x341648017016a 0x1114034891a801b) (w 0x36406980a7013a 0x1644076874a82fb 0x22421f83870307 0x342f6891b07a6))) (q (q (w 0x60a006c0d90592 0xf941e985ed0716 0x11e40068443088a 0x34c03982c90906) (w 0x124223817d01b2 0x423d847f01be 0x1bc43d088d6801b 0x13c0a940898242)) (q (w 0x1aea0a9c2c90016 0x3bc38581511072 0x1c143c9808500ba 0x314222837f02a6) (w 0x5f400680a3017e 0xb24024831d088e 0x120c23d847f01be 0x3603980010026)))) (q (q (q (w 0x19c42a485630979 0x23942c5899f045e 0x18bc34983cf08b2 0x17ac21f80bb077a) (w 0x5430286070c16 0x36c1c280b5001e 0xb443880731122 0x251404d84490736)) (q (w 0x3406e80010b8a 0x3d43bd400f8026 0x29c034843f0c02 0x3c3b783230b32) (w 0x251404d8449005a 0x3406e80010b8a 0x14c005400f8026 0x5dc16480e711f2))) (q (q (w 0x37444880990256 0x344082877a802b 0xe0c01680150646 0x110c22283e5070a) (w 0x4c0068449001e 0x3e09b80730002 0x224405a81210319 0x374224802d0006)) (q (w 0xb240c140158136 0x17b400b84ba8093 0x1004024887307a6 0xc8c2c285990b62) (w 0xb403980150ede 0x3404d800f0892 0x5600080130b8a 0x267a034c13f0e19))))) (q (q (q (q (w 0x1a419180d10bda 0xb42e280490716 0x110c22283e50892 0x4009800d002a) (w 0x18e200ac00f00e6 0x4fc34a8709073e 0xe616487b90072 0x512024c8d90e65)) (q (w 0x4044846d0072 0x44436440398592 0xe5c03581870d86 0x151417f836b04b6) (w 0x10040aa86631012 0xc8c2cc85b10ef6 0xb443880390ede 0xdfc00085c50892))) (q (q (w 0x314221844507ca 0x5405180c3017e 0x4c0068073001e 0x4e4079873a801f) (w 0x23f200ac4490736 0x5403940398cde 0x215c25b4015801a 0x206c35684a7139a)) (q (w 0x7cc3ac8667073e 0x2c405680a50eba 0x21c42c886e30f72 0x26c21f8449005a) (w 0x1cec0a085c5088a 0x400a800f00e6 0x12044c013001a 0x1d641cf84a711fa)))) (q (q (q (w 0x3ec39d859101e6 0x5c21e8139005a 0x7cc000844900c6 0x21c4039809b002e) (w 0x40098449005a 0x160068089001e 0x273200bc38b0eb1 0x228c0f9890d0cce)) (q (w 0x164437180f3002e 0x1124016887100e6 0xf940068015001e 0x4c2e280050886) (w 0x1639d80890002 0xe7c3fb85991345 0x1609c8004802b 0x3c00280c90dc5))) (q (q (w 0x1cb4009800d0122 0x23ac2ae8508800b 0x4740708444801b 0x1f4222400f800a) (w 0x5c40334013800a 0xa240598113027a 0x4c06e800e802f 0x3ca007c0010906)) (q (w 0x14c08d40638736 0x1fb401e870501ce 0x2dc0908875057e 0x11e400284450146) (w 0x4007846b0906 0x2dc09080e6807b 0xf421f40678146 0x1c43c2403d8026))))))) (q (q (q (q (q (q (w 0x111405180b701ee 0x1afc21a85c10e72 0x11ac0c7849d093e 0x10fc399844d08f2) (w 0x4ec222407182ee 0x3c01e870100e2 0x120c00282890006 0x3e001871f0002)) (q (w 0x109201ec5db0fa5 0x57c2d483bb0ada 0x8140938367004e 0x1d407e820703f6) (w 0xa0c140819b014e 0x171417e894b0532 0x10f424180050006 0x18f4307863b0cee))) (q (q (w 0x11ec1f283d30c3a 0xe0c1c2800108fe 0x1c62ed8746804f 0x39c06380291141) (w 0x10a421c83bb0076 0x39403884a10832 0x1d8415f8177102e 0x1f615f80630eb2)) (q (w 0x2261cb839b0339 0xac0db82270b59 0x14ec48484d10b0a 0x1684044800d0eba) (w 0x3940fb402b8ac2 0x1f623c807c8113 0x20cc03e85c30055 0xe0c4d1810f004e)))) (q (q (q (w 0xdfc00282890006 0xf9431d862108d6 0x3c000847f08f6 0x11e40bb881711b2) (w 0x120c386813f057e 0xa40a640278002 0x20cc00580e501fe 0x21d415f88d906fe)) (q (w 0x14c37c876102ee 0x1b1400686c68057 0x1584204841f10c2 0x1d401d83bb0056) (w 0x2dc03388df02e6 0x168422180a30152 0x205c06e80050002 0xe041c282bf02ee))) (q (q (w 0xa4156402b8706 0xe0401583d280eb 0x3c013848308f2 0x4fc000847b08fe) (w 0x9e00084830e1a 0xae2ed82790fa9 0x2ba013c0270e75 0x228c0088019139e)) (q (w 0xf941e9843d000a 0x1b8c000847f08f6 0x11fc23d83e51346 0x3e013800f0002) (w 0x3c03ec9570dc5 0x268a007c027000a 0x3c38f402787ca 0xab4024400f8006))))) (q (q (q (q (w 0xef40a140498312 0x11c05083e101ce 0x374191808d133e 0x70c3ae408d81da) (w 0xe6c024873e8133 0xafc18982a90132 0xf841de806a8093 0x39c01d8049133e)) (q (w 0x17b42f9808d00ca 0x3ec2f085e90bc6 0x2dc05c802d01da 0x111422480a30152) (w 0x3c00280010006 0x1be2024c2bf01ba 0x18a046c831007a 0x4443a24063857e))) (q (q (w 0x18c03581890e7e 0x17142e18449072e 0x3c000804900c7 0x2012009c0130e76) (w 0x224417d82830c66 0xc8c190859911d2 0xb41f2877b06ae 0xe6c1c1838510e2)) (q (w 0x1f9c17e88e88093 0x36c14189cc8137 0xe7c2f586650cd2 0x236417d874d0632) (w 0xaa409088e90386 0x1dec02483130646 0xafc06e83e50136 0x3c2050c449005a)))) (q (q (q (w 0x1ab428f40af872e 0x1ee41e387450e86 0x1cfc3c7805d0222 0x284057806b0312) (w 0x40018449072e 0x4c1bf800f000a 0x3c0008063057e 0x228c44288e480c7)) (q (w 0x1dec02483570642 0xe6c1c1838507ca 0x11b401f809a8143 0xe0c1c2802d07ca) (w 0xa641038572807f 0x38c11f835906b6 0x1dec02480a10192 0xebc4a283b1007e))) (q (q (w 0xf9421e8001070a 0x140078449005a 0x641ac8298807f 0x324412808701c6) (w 0xb41f2843d0c26 0xf943bd86e30093 0x26c02487e4810f 0xfc043802d1296)) (q (w 0x3c22480050002 0x1260578448807f 0x32c0d280710fa5 0xae437186f90ec2) (w 0x207c49340878e8e 0x23ac3a0838b120a 0x436c80c90e86 0x11240168397000a)))))) (q (q (q (q (q (w 0x166c0fc86328137 0x16bc4cf81f70a82 0xc4c19883370b62 0x26404d82b90552) (w 0x10f40008087002a 0x1b0200ac44907ca 0xec02d80e302b6 0x1d1439f8081136a)) (q (w 0x11241cb837f0db2 0x1dcc038803480b7 0x32c01ac7610e1a 0xb402d86e300e3) (w 0x89c328405b8892 0xe7c4c887f707a6 0x1b6404d80cb1012 0x4c1f2843d0002))) (q (q (w 0x1b7a040c00f0892 0x19340e1832d0196 0x166c18986290552 0x16ac2d888530402) (w 0xfec200881f0ae2 0x20415c85f50cc6 0x12400a846d00b6 0xc224802d007e)) (q (w 0xf9421e800f0002 0x1b8a009c0630026 0x170c3a3807100c6 0x1cec00080130b8a) (w 0x267c2c388688027 0xe044a289c3014e 0xb446f80a9087e 0x1aa00ac4430892)))) (q (q (q (w 0x38400a86f10302 0x40768449005a 0x28c15f8957001e 0x140098443016e) (w 0x19404689d6801f 0x110c05b800f0b8a 0x1400980010b42 0x4c03e400f857e)) (q (w 0x1c7c39d800f000a 0xf841db400f8006 0x34c2f680a707a6 0x3c06c8447013a) (w 0x4e000847f08f6 0x5609081570ea1 0x1f0a01fc0a3016e 0x111414b83e50032))) (q (q (w 0x11fc00980d3007e 0x35c06c827f08f6 0x4e00780050002 0x19bc29681970979) (w 0xc942c585490c5a 0x267c2cc88e50652 0x126352827f1346 0x16e3e480430b61)) (q (w 0x18b404781fd1315 0x16c19483250106 0xf841f683bd008e 0x17c431081650092) (w 0x17742f085fd0c2a 0x111405c807f0bc6 0x24406b827f0006 0x414000839b128a))))) (q (q (q (q (w 0x1406980d90892 0x17b401c4047801e 0xe61c28383014e 0x44a2839b008e) (w 0x34c22480d904fe 0x1112023c00f000a 0xca44cf403f807e 0x80c2f685e30c5a)) (q (w 0x23a414b81af0032 0x11c01f843d07ca 0x374009844901a6 0x406b80d904fe) (w 0x3c4d3800f000a 0x5600a86e28027 0x35c23d847f014e 0x28c21f89570002))) (q (q (w 0x110c05480d9016e 0xfe002800f0026 0x270c00ac0a30029 0x110c05b803f0892) (w 0x9fc0098957087e 0x1400080d701b2 0xf4a009c073001e 0x2741db85ed07c2)) (q (w 0x12c444e403f814e 0x111414b83e50032 0x5fc3cf871c808f 0x2dc00b80150e2e) (w 0x164c235803f008e 0x170406b80d90006 0x11fc23d84790b86 0x33c06985a30b16)))) (q (q (q (w 0x9fc0098001088e 0x1c7a00bc005001e 0x29c01fc0b7002a 0x33c00b843f0886) (w 0xc23d847f01a6 0x3c00280d701b2 0x10c2d940178002 0xbcc0a340438f92)) (q (w 0xca419283770c5a 0x162c021866f0626 0xef41f089a30b32 0x275c16680670076) (w 0x10f42f185e10c42 0x9fc00180b900fe 0x4841cd89450b82 0x34c06c8449020a))) (q (q (w 0x406b8013002e 0x1b8c38f800f000a 0x25141cd8039088a 0x406c827f0006) (w 0x5c0698449019e 0x52021c00f000a 0xb344974015816e 0x9e4292837d03d2)) (q (w 0x45c045875109ae 0x6ac3a7811f024a 0x1e6c2ad8471009a 0x1a142f887c9036a) (w 0x16642d2862d0cce 0x3e42f685e30bba 0x6417982030b16 0x11c1bf83e50316)))))))) (q (q (w 0x542228297052a 0x11ac1cb85c104fe 0x1c5c0ba879e802b 0x190437e87150e3a) (w 0xc2358043002a 0x17142e080d701b2 0x33c00080130b86 0x1400b80d30892)) (q (w 0x270c01f4013801e 0x1124009843f0886 0x36406b8017019e 0x4002800f04fe) (w 0x18006 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,991336),(6,76775645023141753464930473),(13,972878685320454277),(16,98967322140813),(19,418884248603762716),(20,105015642783903),(21,8892199939422498840733),(23,1148550411634647206),(24,549710667148427718203127570580),(26,7121267464099944988702),(28,314467600464907639076327407622),(30,8892199939423438373021),(34,454899300049461268),(37,121510666289309),(43,905324690909896839),(52,761192454497419294),(53,761196308224081974),(55,633883637721715633571730022553),(58,101167352086687),(59,9445602261634590695569),(63,224853819301909),(66,1085478024269602969),(68,8892362075607294918825),(74,62870636594538024132477063),(75,905311496300560519),(79,8191075032088595030158),(82,224851805773830),(99,98966516703367),(112,1992487067235167412230),(114,1085493417432424617),(118,905324691513876628),(131,999920078253432979),(136,1085478024403820697),(138,1876020),(140,4706024168036775800163521241841817),(144,88520953937948),(145,12080840725),(148,30225802132281060139089926),(171,905316444572688532),(177,140200551743647),(179,10805780508),(180,21269676334469964804654777294580236294),(181,1819489987679658030),(183,1148519072331563174),(188,132504104681649),(227,1044962120432017543),(229,1035932930072174726),(265,9445818464106941382829),(285,9445818463007429697712),(288,131404995559591),(292,1148524020201087142),(308,127558851878983),(311,972878685320454165),(313,9445602263833815277713),(339,1482872),(345,140200686051481),(375,864795044384964763),(396,1819524072808636460),(403,1148550411634647238),(418,140200551833772),(421,495453140528439334),(425,113260906021007),(456,1085493417767805061),(458,70126110225837986101665990),(480,8892362078356879474841),(489,224306412503116),(504,9445705857621368021152),(517,1153042465383112864),(520,122608969900166),(521,70126220834231088076603526),(562,1153041915626913947),(617,77380144848956314797605031),(632,131956697145449),(644,1071983720276615337),(645,1121528813870317752),(681,1085495069048758447),(747,9187564043775398912184),(751,16710443045),(752,216055242866692),(756,222652312633348),(759,3837377660034230853670),(805,106115691372716),(823,224307217989731),(828,140200014823583),(847,3837377668281373466665),(848,85766269542453),(851,1026930674324283433),(853,9187379325810657009681),(855,32989040254996),(909,1035937876733272169),(948,6912983113),(950,122609372594335),(952,17249017920),(953,10805051422),(954,972878685253345416),(960,9445854480807251869865),(964,1153058409375269017),(971,136905372541112),(974,8191070527389791625358),(978,2039860),(982,4563836957),(987,9445881502405485650073),(988,127005942538409),(992,4722938475759670657055),(996,34088551882790),(999,571992890495377446),(1000,6174449693),(1003,6778749001),(1007,999920078253449373),(1008,4169419059958408093734),(1009,29140413874201),(1010,576530577600528435),(1011,4686017966014822866973),(1012,100066161770521),(1013,66497856775239681491280019),(1015,1490969),(1016,1491096),(1019,4722938507100114706526),(1020,6778593300),(1023,7969822193993922060423),(1025,17046945887),(1030,127005942538375),(1035,8191183131675536392351),(1040,131951059410985),(1041,9445602261634255257759),(1044,1490975),(1045,1491102),(1049,15302459461),(1053,139646634762305),(1054,125357748330601),(1060,106115221610655),(1070,1153061708514517214),(1071,9408924975959790911696),(1078,77380661380308928101482672),(1092,1153061707239055532),(1093,1837538475210555468),(1094,1080995317645164735),(1097,9445705857071746121887),(1099,8080394567646673240198),(1100,77380144830940816776732848),(1101,7969822202789545279623),(1102,30225949719762040749342724),(1105,27447730180),(1112,1071984270166843593),(1113,8191295734861366821023),(1114,32988906012701),(1117,4722659250933036482577),(1118,9445732885817342533785),(1120,67076786413621),(1123,8117540284314816872607),(1125,127005875314841),(1129,140203907670238),(1132,905324691513933977),(1137,14631444681),(1138,70377267904603),(1143,12349530175),(1147,130618134431408136),(1148,6789163015433339699335),(1172,1810452),(1173,101716167409688),(1177,572019281996062758),(1180,2039908),(1186,8523472969),(1189,35737685082141),(1193,463904850171043881),(1198,905324691513925785),(1199,12282282047),(1202,31131795439656287464644612),(1205,454896551270432809),(1206,55530236583961),(1212,127006345191593),(1213,1613844),(1218,4899381253),(1235,1245239),(1250,3726535066004918345748),(1259,105561774350457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1267724 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1cb2001c17701d5 0x1e02002c001054e 0x113c075400f8896 0x10e425240138302) (w 0x5e0848896802b 0x6629185d50b2d 0xfe029804f0015 0x12a021c38b0889)) (q (w 0x11fc224404788e6 0x113c00c4049873e 0x14d41c784be8033 0x13600087648097) (w 0x28c05b80130df1 0x1a424187f680a7 0x14c465875d0ff2 0xa5202dc7670e76))) (q (q (w 0x1c3400180638146 0x113c02d827f01ae 0x161c029829480b7 0xfa02dc00500b6) (w 0x113c0778013017a 0x1402d86a10302 0x16e065870c807f 0xd2a032c8330889)) (q (w 0x1d74157853b0356 0x17543b087670f72 0x1b8c3f7804d0b9a 0x17543b085c1007e) (w 0x1fc201fc04d0b9a 0x13401f82c105a2 0xb44371403f8eb2 0xfc2c6804c80cf)))) (q (q (q (w 0x43b88764807f 0x9c42be403f807e 0x4441f8808480d3 0xd241584071886a) (w 0x62039c1c3001a 0xb043dc401985a2 0x1634007806480fb 0x1112040c7ef0582)) (q (w 0x1474007883300a6 0x1b8c168844f0b2e 0x14e026803f000a 0x1402980b30101) (w 0x1be2002c04d007e 0x110a01fc8330f5a 0xac2013c445004e 0x4a414c404d8052))) (q (q (w 0x113c2514053888a 0x114428d85968103 0x21e23587d08107 0x22c2045c0b70d5d) (w 0xc744a9408d8aa2 0x24616180ee811f 0x266020816101c5 0xd4204dc0b301c1)) (q (w 0x77204ec06d03ea 0xad43dc403b8076 0x12e28b804a8143 0x232053c2bf12b9) (w 0x61401e408d8a1a 0x260048016807b 0xd200bc44d00e1 0x5d4037403586aa))))) (q (q (q (q (w 0x1c627485ee80df 0x1e22037c2cd00dd 0x40c0a640af85a2 0x2d613485b08163) (w 0x1c6205dc6a70e2d 0x2ee35380bb09ee 0x112205fc427118d 0x2d61918483016a)) (q (w 0x5a2061c4c30891 0x171418e827f01b2 0x13dc272874c818b 0x1d2c276875481a3) (w 0x91400640d181a2 0x36e0c080c6801b 0x37e1d580ed11b2 0x104a070c23703ed))) (q (q (w 0x257c1b440e78386 0x1422076c2fd02ba 0x41c1ed400d801a 0x3ce06787e881e3) (w 0x3d619481ad0f91 0x3ba07bc2cd11f1 0x62400b40f98076 0x16ac1178548802f)) (q (w 0x30e06188e481f7 0x175a07ec2bd1091 0x17543b040ff857a 0x1234459849c820b) (w 0x14e1418052820f 0x173c19384110b79 0xc9c01b802e8213 0xde15d803c805f)))) (q (q (q (w 0x1ffa01ec44f0a15 0x8f40e4889b01b6 0x113c00c82ad055e 0xe941ca40198586) (w 0xbbc09940db8a22 0x14542cb410f825a 0x1a841b341138baa 0x168409a8802822f)) (q (w 0x11c3e886f88237 0x4277875d011a 0x1c340bb849d08d6 0x113438f84790236) (w 0x26c4bd411b886a 0x11241cb802d0782 0xa7400084f90eb2 0x26e28b80b4805b))) (q (q (w 0x26c3ae84ef0001 0xb638f811b005a 0xb43ac84f90001 0x56445d402d8e3e) (w 0x46e2e7886c8137 0x4a08ec0c101d1 0x9140fb4013817a 0xbb42c185810432)) (q (w 0x4962178898823f 0x49e193802f0751 0xe4a07dc0fb0b5d 0x1c7a011c02307e6) (w 0x83c070406780ce 0xd4c0a440e185da 0x1db2094c1010562 0xe9c0e340bf817e)))))) (q (q (q (q (q (w 0x8601083f68257 0x3da055c0ab11ed 0x176c00b40f782ea 0x49628b8124802f) (w 0x36a070c0e1023d 0xbc08440db87aa 0x1d44276875c805f 0x1d7427287588213)) (q (w 0x68408c80e4823f 0x1ccc27687368233 0x17416680ee825b 0x1d8209bc189089a) (w 0x4dc09cc71f09fe 0x4e400041378002 0x1d84275875c8277 0x4de09b87f0827b))) (q (q (w 0x360e1800d0555 0x3209fc13d0001 0x4fc15c81c30492 0x4e400084f1026e) (w 0x55c09d400d8002 0xf1c1d3813c826f 0x304222800b06fe 0x138409b80a3017a)) (q (w 0x4ec02e844d0002 0x1abc465873a80bb 0x1d1c37c86a1016e 0x4ec00680c1822a) (w 0x4278813f00ba 0x13c4060813c80bb 0x34000805d0302 0x19e4039400d8276)))) (q (q (q (w 0x32c3f8870d0386 0x437184f1027a 0x20aa006c13b001a 0x1114051815702ee) (w 0x176006808506fe 0x232c37140738dc6 0x121c469407380e6 0x306465805c810b)) (q (w 0x1c3208ac7ef00e5 0xdfc06580e5009a 0x48c09bc1c3088a 0x164403980dd022a) (w 0x3b40134073801a 0x1d1c01686e30246 0x14dc11d41158e5a 0x45402685db04ea))) (q (q (w 0x1124472847f1006 0x16442d08073001a 0x136429c84dd072e 0x1be208ac00109c2) (w 0x1cb409180b7006e 0x14d4010804a806f 0x4e632582b08043 0x4e209dc23b04ea)) (q (w 0x275c270813b0a6e 0x3400081150b82 0x32c094870c822b 0x1b8c02080ab0df2) (w 0x1b2c15682bb06e2 0x12fc00e805e8083 0x11141bf83c1078a 0x134c01b824104fa))))) (q (q (q (q (w 0x10d42e089d70af2 0x3400084e10256 0x762c88073022a 0x9f40bc864b0081) (w 0x10d42ed84d304ea 0x1a82020c72d001a 0xf6c14c84890fbe 0x11ac25f80210316)) (q (w 0x1c34222844306fe 0x1d1c01680b50246 0x4270801d0082 0x454006808d086a) (w 0x164439680730e3e 0x32c03a870c803b 0x1d1c01686e305ae 0x1cb4006859313ae))) (q (q (w 0x122406a870c805b 0xbcc14a805308d2 0x110c23584ab05e2 0x32c1c886e28083) (w 0x42c086870d0016 0xb401b864b0082 0x1cb4039812b075a 0x23429a83db0b22)) (q (w 0x154c00e853703ee 0x7600084e1001a 0x11ac016c0bf0939 0x2dc2268121087e) (w 0x3421a84450246 0xdfc1c7870d0e5a 0x84016403781ae 0xf0437c83a5008e)))) (q (q (q (w 0x48c05b844d0242 0x106386872d086a 0x1b8c22681770059 0x110c2358021019e) (w 0x35c38680370082 0x1cc00684350e76 0x217a00ec591003a 0xf6c29a87670a9e)) (q (w 0x10d400084e1011a 0x1d9a010c01d001a 0x740068021010a 0x1c7c277875c803b) (w 0x4371805d0043 0x1644091402d803a 0xb63f7802c806f 0x14dc11d82710041))) (q (q (w 0x173c24385bb068a 0x164406f81108043 0x1b8c277871f1256 0x34000829d0eba) (w 0x10601683d9003a 0x15843a380cb0069 0xf94008889c806b 0x111407180c9019a)) (q (w 0x46056815d0886 0xa42af853700d1 0x5c4081814d0692 0x1c3424480110df2) (w 0x13bc38f80350196 0xeb400084e10eba 0x74255800d086a 0x84020802d07b2))))))) (q (q (q (q (q (q (w 0x3400084e1005a 0x3944444021803a 0x16dc2aa83db071e 0x7940ef816e8053) (w 0xe3c025812501ca 0x173c014848b07b6 0x1f9c0b3806a8053 0x5c396870d0e8e)) (q (w 0xa741d68591014e 0x10623d80c2802f 0x10401b8049004d 0x1b8c01a883b0022) (w 0xeb40148767002e 0x1c7c01084ab001a 0x400e875d09de 0x5e1ea84768023))) (q (q (w 0x2008c0110059 0x30400ec011023e 0x13e438f40218dc6 0x401080278eb2) (w 0x20ec3a440218022 0x9e408d87668053 0x3421a800109c2 0xd14079402d803a)) (q (w 0x84c020c48f0b72 0xb4014854f11a6 0x10d400084e1004e 0x8400e8011001a) (w 0xd43f740298b82 0x401485c5004e 0xa60108011001a 0x37400680350fe1)))) (q (q (q (w 0x401383550042 0x9c000402d8022 0x29402140278022 0x1cb201ac0cd1146) (w 0x10e0e180ed0142 0x1f8c18c84570fc9 0x1a1439681f908e2 0xd4050804d0bd2)) (q (w 0x12cc1c380c9019a 0x1c3422284430716 0x1cec02181c30196 0x48a01ac001019e) (w 0x33c39d80350142 0x8406e801d0e8e 0x1d64013802d0052 0x10442e40118022))) (q (q (w 0x84006854f0b9e 0x860088767003a 0x84a008c0110ecd 0x84008854f0b9e) (w 0x13840068435003a 0x10c41ed400d8002 0x153c04282130852 0x16ea008c5cf09c2)) (q (w 0x121c0f481eb0396 0xe4c00383db003e 0x6842c184290862 0x344138853701ca) (w 0x173c27080110e36 0x25e401780ba8023 0x13b43a8401d8a9e 0xd1400e8108803f))))) (q (q (q (q (w 0x76000800d0022 0x1d74006801f0001 0x7c093883c803f 0x7e000800d0916) (w 0x2cc09981810dc5 0x35c38640218146 0x234c00e812d004f 0x340088163003e)) (q (w 0x7c2e785bb0002 0x1d4427e87608023 0x340008011003b 0x7600e80008023) (w 0xafc4958037026d 0x7e00e873b0f72 0x1fc06980390889 0x252014c94504fe))) (q (q (w 0x43c036827b0872 0x5dc07b804f0df2 0x28c09180b708d6 0xe4c222843f01ca) (w 0x16641e983dd0702 0x2514014866f1182 0x12ac0128007003a 0x35c386800d0ea2)) (q (w 0x3400f85910982 0x164439680110ece 0x1d44281871e800f 0x40068007003f) (w 0x1e0068001107a 0x1a941e9847b01f5 0x3441e8000804b 0x964458024805b)))) (q (q (q (w 0x4bc01181010111 0x6e4179821d0042 0x12ac3a387cf018a 0x28c06b870d02ee) (w 0x2dc37c843f08d6 0x2a405c85e10c42 0xa40128381088a 0x39c39d80d90a06)) (q (w 0x13043b38945000e 0x164439687510ac2 0x4400e802d003e 0x8600084e1001a) (w 0x1be401082cd0055 0x941c08445016e 0x15842c8872d0052 0x35c38684c1003a))) (q (q (w 0x3640088767128a 0xb400f80e70e76 0x1d44003800109c2 0x7c07387f1001a) (w 0x1c00084e1001a 0x38421881188043 0x1bc166837b1046 0x1c343b980cf0dc6)) (q (w 0x20ec4eb827901ae 0x39c39d80210b82 0x1c0168767003e 0x4400e800109c2) (w 0x40068109001a 0x1e2ea80148003 0x62006c4731179 0x2c2008c2c3007a)))))) (q (q (q (q (q (w 0x252c3a3401582da 0x1a840314019859e 0xf6c232800d0062 0x127c1f785b7081a) (w 0x113c13f848f0f6e 0x9fc4a5401d82ee 0x6c43f0401f8df2 0x14443ac871f0eba)) (q (w 0x1c32010c51b0a4e 0x1384002402381fa 0x1be435088b4804b 0x9fc0c481810e8e) (w 0x6ac49981048053 0xae16082af0b2e 0x138c3a88105001d 0x12007c00509ce))) (q (q (w 0x16343ac810509e6 0x19c16087ee800b 0x143a8402d8e3e 0x1f4015875c800b) (w 0x1d9c002895d1056 0x9422780af0b9a 0x1d72002c58d0eb2 0x33c39d807d001e)) (q (w 0x1d6401680050dc6 0xa9a002c71f0b1a 0x5ac34f400f8b26 0x111405485e901ea) (w 0x261449c84fb0706 0x14007872d01b2 0x35c00e870c801f 0x3c3b385cd0f4a)))) (q (q (q (w 0x238c3a8401d934e 0x1e9400f801d001a 0x7622787b7091e 0x1be43a380b71389) (w 0xfa012c1810312 0x22341ed8511001a 0x127c206857507de 0x16342cb87a50102)) (q (w 0x9422785bb0b6e 0x1e94002858d0eb2 0x163401287588057 0x1d82016c7a5000a) (w 0x3e439d825f0022 0x113c144800501ae 0x1d1c15988288023 0x142ef87a50022))) (q (q (w 0x113c016859709c2 0x4416188288023 0x1cec00e87468023 0x123c01582c3059e) (w 0x1be2008c0110e1a 0xf6c25284750032 0x1cb413f844f11c6 0x66161873b0596)) (q (w 0x64244800d003d 0xb3c3a382c30e76 0x113c44982cb0e5a 0x3c3a3401982ee) (w 0x7616182cf0e76 0x208436585010d55 0x1421884330ec2 0x1f5c49c401f8ea2))))) (q (q (q (q (w 0x7c1ed840b08d6 0x5dc22788e30ea2 0x44c3eb8758803f 0x22a015c7510876) (w 0x1dc139872d05e6 0x7400787470056 0xf6400887670ea2 0x11ac00686f907ae)) (q (w 0x113c00f8489093e 0xefc3ba402b82ee 0x113c01580190b2e 0xae049807a8033) (w 0x24440b814b018e 0x1cec161858f0006 0x122400684650032 0x5dc227801f07b2))) (q (q (w 0x11d404386f88007 0x204244848d07b6 0x113c0bb8003094a 0x16407740038f4a) (w 0x3ba006c44f030e 0x171c3e04019889e 0x640a881890e8e 0x1d9c3b080030e1a)) (q (w 0x1e5c00688210022 0x5c248400d800a 0x113c04084a508c6 0x2c3d28013004a) (w 0x3402a83bf00a2 0x4400280830eb2 0x3622785970006 0x36006858d00c9)))) (q (q (q (w 0x343ac802504dd 0x113c00287a50b1a 0x1cec0018026801b 0x2a001c00d0586) (w 0x4c00d875d101a 0x1d4400e882b0ed2 0x126c2e68767089e 0x6c005400d8006)) (q (w 0xb0c02b80f10023 0x3421680d70e76 0x126c2498497089e 0x17343b38483026a) (w 0x26c365400d8006 0x170408b800d0856 0xc3b8810504be 0x15c008400d800a))) (q (q (w 0x272008c44f0586 0xbcc3ce813100f2 0x31c3578103002a 0xa2400580970146) (w 0x6a009c73b0012 0x2400880130b2a 0x113c471842d086e 0x124c24b85d90b9a)) (q (w 0x27a004c0030936 0x4600580610126 0x44009c033055d 0x3bc075801b0e76) (w 0x243a8801d001e 0x17343b3844f039a 0x126c24980050ee2 0x26006870d0006)))))))) (q (q (q (q (w 0x53c08387ff0055 0xb0c04888170552 0xc74191873b0e1a 0x1d9c3b8844f0626) (w 0x126c24984970b9a 0x243d2400d8006 0x15408e4009801a 0x2f41d3800a801b)) (q (w 0x4600680e90792 0x11c06b87eb0e19 0x3400880510016 0x36c4b582f30d42) (w 0x24002844f0eb2 0x1d44010802904fe 0x1dc42e68767001e 0x262c68003020a))) (q (q (w 0x14004808f0eb9 0xc2e687670ee2 0xb0c00980ee8013 0x2c05e8116801b) (w 0x97c075801b001a 0x60408b400b8586 0x1cec16188ef0016 0x97c2e0844f0012)) (q (w 0x140018771020a 0x264d380038f4a 0x1b8c3a8896d0f49 0x2e2c687590006) (w 0x3fc3a380990009 0x112c290858f0246 0x2c004873b0ec2 0x1a006c0030dc6)))) (q (q (q (w 0x34365817b1252 0x1d84001858f0246 0x1b8c02d800b0896 0xec1e540078006) (w 0x13d40c9844506fe 0x2594038400d84be 0x1d74222838b008a 0x1b2c21b800d0a22)) (q (w 0x97c005844b0132 0x1400186e3000e 0x64c00186e30fc6 0x32c0114005800a) (w 0xc37180050e8e 0x1e9449c80090e76 0x140018122800b 0x1d92001c593054e))) (w 0x30002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h28 h33 h42 h43 h44 h58 h59 h62 h112 h122 h126 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u81 := (R (R Z4014 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1267724 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1080 21),(R u37 Z1970 37),Z3412⟩,⟨Z359,(R u57 Z1242 57),(R u43 Z2400 43),Z3746⟩,⟨Z647,Z1517,Z2666,Z3965⟩,⟨(R u112 Z816 112),(R u42 Z1723 42),Z2910,(R u112 Z816 112)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1131 21),(R Z2032 u48 48),Z3500⟩,⟨(R (R (R Z455 u75 75) u89 89) u105 105),(R u11 Z1355 11),(R u112 Z2485 112),Z3823⟩,⟨Z689,Z1562,Z2690,Z4034⟩,⟨Z922,(R u43 Z1785 43),Z3211,Z922⟩⟩,⟨⟨Z158,(R u85 Z1168 85),(R (R (R u42 (R Z2139 u41 41) 42) u44 44) u170 170),Z3599⟩,⟨Z496,Z1429,Z2594,Z3903⟩,⟨(R u11 Z736 11),Z1589,Z2815,Z4071⟩,⟨Z970,Z1865,Z3264,Z970⟩⟩,⟨⟨Z190,Z1201,(R (R Z2299 u41 41) u173 173),Z3644⟩,⟨(R u11 Z567 11),(R u21 Z1458 21),Z2647,Z3936⟩,⟨Z794,Z1622,Z2859,(R (R Z4163 u62 62) u126 126)⟩,⟨Z1023,(R u37 Z1907 37),Z3319,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1084 21),(R Z1983 u167 167),Z3428⟩,⟨Z371,Z1288,(R u112 Z2412 112),Z3756⟩,⟨Z657,Z1529,Z2677,Z3974⟩,⟨(R u112 Z822 112),(R u42 Z1730 42),(R u57 Z2927 57),(R u112 Z822 112)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1141 21),(R u112 Z2045 112),Z3517⟩,⟨(R u42 Z469 42),(R (R Z1388 u75 75) u89 89),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3866⟩,⟨(R Z695 u142 142),Z1571,Z2699,Z4043⟩,⟨(R Z932 u81 81),(R (R Z1813 u97 97) u107 107),Z3231,(R Z932 u81 81)⟩⟩,⟨⟨Z163,Z1180,(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59) u171 171),Z3604⟩,⟨(R u43 (R u11 Z516 11) 43),Z1434,Z2613,Z3914⟩,⟨(R Z771 u75 75),Z1596,(R Z2829 u53 53),Z4078⟩,⟨(R Z985 u81 81),Z1869,Z3282,(R Z985 u81 81)⟩⟩,⟨⟨Z284,Z1216,(R (R Z2325 u105 105) u125 125),Z3661⟩,⟨(R Z613 u75 75),(R u21 Z1467 21),Z2651,Z3943⟩,⟨(R Z802 u48 48),(R (R Z1629 u28 28) u160 160),Z2879,(R Z802 u48 48)⟩,⟨Z1038,(R u37 Z1912 37),Z3325,Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1105 85),(R u101 Z1995 101),Z3469⟩,⟨(R Z379 u136 136),Z1305,(R Z2434 u107 107),Z3773⟩,⟨Z672,(R Z1548 u126 126),Z2681,Z4017⟩,⟨Z897,Z1754,(R u122 (R u121 Z2981 121) 122),Z897⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1145 21),(R u112 Z2051 112),Z3524⟩,⟨(R u42 Z474 42),(R (R (R Z1393 u75 75) u89 89) u123 123),Z2551,Z3871⟩,⟨Z721,Z1580,(R (R Z2777 u53 53) u62 62),Z4050⟩,⟨Z945,Z1822,(R (R Z3236 u59 59) u191 191),Z945⟩⟩,⟨⟨Z176,Z1189,Z2269,Z3612⟩,⟨(R u43 (R u11 Z525 11) 43),Z1440,(R (R Z2619 u59 59) u179 179),Z3919⟩,⟨Z777,Z1601,Z2838,(R (R Z4112 u62 62) u126 126)⟩,⟨Z992,(R u37 Z1879 37),Z3299,Z992⟩⟩,⟨⟨(R Z323 u5 5),Z1221,(R (R Z2353 u48 48) u62 62),Z3668⟩,⟨Z617,(R (R Z1496 u89 89) u125 125),Z2658,Z3949⟩,⟨(R u112 Z807 112),Z1649,(R Z2884 u184 184),(R u112 Z807 112)⟩,⟨(R u21 Z1050 21),(R u101 Z1936 101),Z3351,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1111 85),Z2011,Z3488⟩,⟨Z406,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u112 Z2478 112),Z3813⟩,⟨Z681,Z1557,Z2686,Z4026⟩,⟨Z903,(R u43 Z1770 43),(R u57 Z3117 57),Z903⟩⟩,⟨⟨(R Z139 u75 75),(R u85 Z1158 85),(R u112 Z2057 112),Z3555⟩,⟨(R u42 Z479 42),Z1425,(R (R Z2563 u58 58) u178 178),Z3896⟩,⟨(R u11 Z729 11),Z1585,Z2806,Z4061⟩,⟨(R Z959 u17 17),(R (R Z1842 u44 44) u164 164),(R (R Z3259 u123 123) u125 125),(R Z959 u17 17)⟩⟩,⟨⟨Z185,Z1195,(R u37 Z2284 37),Z3637⟩,⟨(R u43 (R u11 Z532 11) 43),(R u21 Z1449 21),(R (R Z2642 u113 113) u123 123),Z3925⟩,⟨Z785,Z1609,Z2850,(R (R Z4146 u62 62) u126 126)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1895 101),(R u112 Z3309 112),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z343,Z1226,Z2382,Z3694⟩,⟨(R Z640 u5 5),Z1506,Z2662,(R (R Z3959 u62 62) u126 126)⟩,⟨Z811,Z1656,Z2906,Z811⟩,⟨Z1076,Z1958,Z3375,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1081 21),(R u37 Z1971 37),Z3415⟩,⟨Z360,(R u57 Z1245 57),(R u43 Z2401 43),Z3747⟩,⟨Z648,(R Z1524 u62 62),Z2667,Z3966⟩,⟨(R u112 Z818 112),(R u42 Z1726 42),Z2911,(R u112 Z818 112)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1132 21),(R Z2033 u48 48),Z3501⟩,⟨Z459,(R u11 Z1358 11),(R u112 Z2486 112),Z3824⟩,⟨Z690,Z1563,Z2691,Z4035⟩,⟨Z923,(R Z1788 u33 33),Z3214,Z923⟩⟩,⟨⟨Z160,(R u85 Z1169 85),(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58) u170 170),Z3601⟩,⟨Z497,Z1430,Z2600,Z3906⟩,⟨(R u11 Z741 11),Z1591,Z2823,Z4072⟩,⟨Z971,Z1866,Z3269,Z971⟩⟩,⟨⟨Z261,Z1202,(R u101 Z2304 101),Z3645⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u21 Z1461 21),Z2648,(R (R Z3938 u62 62) u126 126)⟩,⟨(R Z799 u48 48),Z1626,Z2862,Z4164⟩,⟨Z1024,(R u37 Z1908 37),Z3321,Z1024⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1085 21),(R u101 Z1986 101),Z3430⟩,⟨(R Z375 u136 136),Z1293,(R u112 Z2416 112),Z3757⟩,⟨Z660,Z1537,Z2678,Z3977⟩,⟨Z883,(R u42 Z1732 42),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),Z883⟩⟩,⟨⟨(R u11 (R u1 Z102 1) 11),(R u21 Z1142 21),(R u112 Z2046 112),Z3519⟩,⟨Z471,(R (R Z1389 u89 89) u123 123),Z2541,Z3868⟩,⟨Z718,Z1573,Z2765,Z4046⟩,⟨Z936,(R (R Z1817 u97 97) u107 107),(R (R Z3232 u59 59) u191 191),Z936⟩⟩,⟨⟨Z164,Z1182,(R u112 Z2266 112),Z3606⟩,⟨(R u43 (R u11 Z519 11) 43),Z1436,(R (R Z2615 u59 59) u179 179),(R (R Z3916 u62 62) u126 126)⟩,⟨(R Z772 u75 75),Z1597,(R Z2830 u53 53),Z4106⟩,⟨(R Z988 u81 81),Z1870,(R (R Z3288 u48 48) u62 62),(R Z988 u81 81)⟩⟩,⟨⟨Z287,Z1217,Z2329,Z3663⟩,⟨(R Z614 u75 75),(R Z1470 u157 157),Z2652,Z3944⟩,⟨(R Z803 u48 48),(R Z1630 u160 160),(R Z2880 u184 184),(R Z803 u48 48)⟩,⟨Z1041,(R u37 Z1913 37),Z3326,Z1041⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u85 Z1106 85),(R u101 Z1996 101),Z3470⟩,⟨Z386,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u112 Z2469 112),Z3774⟩,⟨Z676,Z1553,Z2683,Z4018⟩,⟨Z898,(R (R Z1760 u97 97) u106 106),Z3052,Z898⟩⟩,⟨⟨(R u65 Z117 65),(R Z1154 u151 151),(R u112 Z2052 112),Z3525⟩,⟨(R u42 Z475 42),Z1421,Z2557,Z3872⟩,⟨Z723,Z1582,(R (R Z2778 u53 53) u62 62),Z4053⟩,⟨Z946,Z1825,(R (R Z3237 u59 59) u191 191),Z946⟩⟩,⟨⟨Z181,Z1190,(R (R Z2273 u106 106) u107 107),Z3613⟩,⟨(R u43 (R u11 Z528 11) 43),Z1442,Z2627,Z3922⟩,⟨Z779,Z1603,Z2839,Z4113⟩,⟨Z995,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u112 Z3300 112),Z995⟩⟩,⟨⟨(R Z326 u5 5),Z1222,(R u112 Z2359 112),Z3670⟩,⟨Z621,Z1500,Z2659,Z3953⟩,⟨Z808,Z1653,(R Z2885 u184 184),Z808⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1938 101),Z3352,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1112 85),Z2017,Z3495⟩,⟨(R u11 (R u1 Z408 1) 11),(R Z1335 u89 89),(R u112 Z2481 112),Z3816⟩,⟨Z683,Z1558,Z2687,Z4027⟩,⟨(R Z906 u17 17),(R u43 Z1773 43),(R u57 Z3118 57),(R Z906 u17 17)⟩⟩,⟨⟨Z141,(R u85 Z1159 85),Z2060,Z3557⟩,⟨Z480,Z1426,(R (R Z2565 u58 58) u178 178),Z3897⟩,⟨(R u11 Z730 11),Z1586,Z2811,(R (R Z4063 u62 62) u126 126)⟩,⟨(R Z960 u17 17),(R (R Z1843 u44 44) u164 164),(R (R Z3260 u123 123) u125 125),(R Z960 u17 17)⟩⟩,⟨⟨Z186,Z1196,(R u37 Z2285 37),Z3639⟩,⟨(R u11 Z533 11),(R u21 Z1452 21),(R Z2643 u113 113),Z3928⟩,⟨Z788,Z1614,(R Z2855 u117 117),Z4147⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u112 Z3310 112),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R Z349 u69 69),Z1227,(R u43 Z2394 43),Z3696⟩,⟨(R Z643 u5 5),Z1511,Z2663,Z3960⟩,⟨(R u112 Z812 112),Z1657,Z2907,(R u112 Z812 112)⟩,⟨(R u21 Z1077 21),(R u37 Z1959 37),Z3384,(R u21 Z1077 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1082 21),(R u37 Z1972 37),Z3424⟩,⟨Z364,(R u57 Z1248 57),(R Z2406 u48 48),Z3749⟩,⟨Z650,(R Z1525 u62 62),Z2674,Z3969⟩,⟨(R u112 Z819 112),(R u42 Z1727 42),(R u57 Z2923 57),(R u112 Z819 112)⟩⟩,⟨⟨Z88,(R u21 Z1133 21),(R Z2035 u48 48),Z3505⟩,⟨(R u42 Z463 42),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u112 Z2487 112),Z3825⟩,⟨Z691,Z1566,Z2692,Z4038⟩,⟨Z924,Z1797,Z3215,Z924⟩⟩,⟨⟨Z161,(R u85 Z1170 85),(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170),Z3602⟩,⟨Z499,Z1431,Z2606,Z3910⟩,⟨(R u11 Z743 11),Z1592,Z2824,Z4075⟩,⟨Z980,Z1867,Z3271,Z980⟩⟩,⟨⟨(R Z270 u5 5),Z1206,(R u101 Z2311 101),Z3649⟩,⟨Z611,(R u21 Z1462 21),Z2649,Z3939⟩,⟨(R Z800 u48 48),(R (R Z1627 u28 28) u160 160),Z2874,(R (R Z4165 u62 62) u126 126)⟩,⟨Z1026,(R u37 Z1910 37),Z3322,Z1026⟩⟩⟩,⟨⟨⟨Z35,(R Z1102 u150 150),(R u101 Z1987 101),Z3445⟩,⟨(R Z376 u136 136),Z1294,(R u112 Z2417 112),Z3765⟩,⟨Z663,Z1538,Z2679,(R (R Z3979 u62 62) u126 126)⟩,⟨Z894,(R Z1735 u33 33),(R u122 (R u121 Z2974 121) 122),Z894⟩⟩,⟨⟨(R u11 (R u1 Z103 1) 11),(R u21 Z1143 21),(R u112 Z2048 112),Z3521⟩,⟨(R u42 Z472 42),(R (R (R Z1390 u75 75) u89 89) u123 123),Z2547,Z3869⟩,⟨Z719,Z1574,Z2766,(R (R Z4048 u62 62) u126 126)⟩,⟨Z941,Z1818,(R (R Z3233 u59 59) u191 191),Z941⟩⟩,⟨⟨Z165,Z1187,(R u112 Z2267 112),Z3608⟩,⟨(R u43 (R u11 Z521 11) 43),Z1437,(R (R Z2616 u59 59) u179 179),Z3917⟩,⟨(R Z773 u75 75),Z1598,(R Z2832 u53 53),Z4107⟩,⟨Z989,(R u37 Z1873 37),(R u112 Z3296 112),Z989⟩⟩,⟨⟨(R Z296 u69 69),Z1219,(R u42 Z2336 42),Z3665⟩,⟨(R Z615 u75 75),(R u85 Z1475 85),Z2655,Z3945⟩,⟨Z804,(R (R Z1631 u28 28) u160 160),(R Z2881 u184 184),Z804⟩,⟨(R u21 Z1044 21),(R u37 Z1914 37),Z3327,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1108 85),(R u101 Z1997 101),Z3471⟩,⟨Z404,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u112 Z2473 112),Z3810⟩,⟨Z677,Z1554,Z2684,Z4019⟩,⟨Z899,(R (R Z1763 u97 97) u106 106),(R u122 Z3091 122),Z899⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1156 85),(R u112 Z2054 112),Z3545⟩,⟨(R u42 Z477 42),Z1422,Z2560,Z3892⟩,⟨Z724,Z1583,Z2791,Z4057⟩,⟨Z954,Z1831,Z3257,Z954⟩⟩,⟨⟨Z182,Z1193,Z2276,Z3632⟩,⟨(R u43 (R u11 Z530 11) 43),Z1444,Z2639,Z3923⟩,⟨Z780,Z1606,Z2840,Z4141⟩,⟨Z1001,(R u101 Z1889 101),(R u112 Z3307 112),Z1001⟩⟩,⟨⟨Z331,Z1223,(R u112 Z2370 112),Z3689⟩,⟨Z622,Z1501,Z2660,Z3954⟩,⟨Z809,Z1654,Z2891,Z809⟩,⟨(R u85 Z1062 85),(R u101 Z1940 101),Z3359,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1129,Z2023,Z3496⟩,⟨(R u11 (R u1 Z420 1) 11),Z1341,(R u112 Z2483 112),Z3817⟩,⟨Z684,Z1560,Z2688,Z4030⟩,⟨(R Z908 u17 17),(R u43 Z1774 43),(R u57 Z3124 57),(R Z908 u17 17)⟩⟩,⟨⟨Z151,(R u85 Z1166 85),(R u42 Z2135 42),Z3560⟩,⟨Z486,Z1427,(R (R Z2567 u58 58) u178 178),Z3901⟩,⟨Z734,Z1587,Z2813,Z4064⟩,⟨(R Z962 u17 17),(R (R Z1844 u44 44) u164 164),(R Z3261 u125 125),(R Z962 u17 17)⟩⟩,⟨⟨Z187,Z1199,(R u37 Z2290 37),Z3641⟩,⟨Z565,(R u21 Z1455 21),(R (R Z2644 u113 113) u123 123),Z3932⟩,⟨Z789,Z1620,(R Z2856 u117 117),(R (R Z4152 u62 62) u126 126)⟩,⟨(R (R Z1015 u28 28) u148 148),Z1905,Z3317,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R Z350 u69 69),Z1228,(R u43 Z2395 43),Z3742⟩,⟨(R Z644 u5 5),Z1512,Z2664,Z3963⟩,⟨(R u112 Z813 112),Z1658,Z2908,(R u112 Z813 112)⟩,⟨(R u21 Z1078 21),(R u37 Z1960 37),Z3385,(R u21 Z1078 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1083 21),(R u37 Z1973 37),Z3427⟩,⟨Z370,(R Z1256 u17 17),(R u112 Z2411 112),Z3752⟩,⟨Z651,Z1527,Z2676,Z3973⟩,⟨(R u112 Z821 112),(R u42 Z1729 42),(R u57 Z2925 57),(R u112 Z821 112)⟩⟩,⟨⟨(R u11 (R u1 Z90 1) 11),(R u21 Z1140 21),(R u112 Z2042 112),Z3506⟩,⟨(R u42 Z466 42),Z1372,(R u57 Z2490 57),Z3854⟩,⟨(R Z692 u142 142),Z1569,Z2693,Z4042⟩,⟨(R Z930 u81 81),Z1801,Z3225,(R Z930 u81 81)⟩⟩,⟨⟨Z162,(R u85 Z1171 85),(R u43 (R u11 Z2188 11) 43),Z3603⟩,⟨(R Z510 u106 106),Z1432,Z2610,Z3911⟩,⟨(R Z748 u143 143),Z1595,(R Z2827 u53 53),(R (R Z4077 u62 62) u126 126)⟩,⟨Z982,Z1868,Z3273,Z982⟩⟩,⟨⟨(R Z272 u5 5),Z1213,(R u101 Z2317 101),Z3651⟩,⟨(R Z612 u75 75),(R u21 Z1464 21),Z2650,Z3940⟩,⟨(R Z801 u48 48),(R (R Z1628 u28 28) u160 160),Z2875,(R (R Z4167 u62 62) u126 126)⟩,⟨Z1027,(R u37 Z1911 37),Z3323,Z1027⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1104 85),(R u101 Z1988 101),Z3446⟩,⟨(R Z377 u136 136),Z1296,(R u112 Z2418 112),Z3769⟩,⟨Z671,Z1540,Z2680,Z3980⟩,⟨Z896,Z1750,(R u122 (R u121 Z2976 121) 122),Z896⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1144 21),Z2049,Z3522⟩,⟨Z473,(R (R (R Z1391 u75 75) u89 89) u123 123),Z2548,Z3870⟩,⟨Z720,Z1575,(R (R Z2774 u53 53) u62 62),Z4049⟩,⟨Z943,Z1819,(R (R Z3234 u59 59) u191 191),Z943⟩⟩,⟨⟨Z175,Z1188,(R u112 Z2268 112),Z3609⟩,⟨(R u43 (R u11 Z522 11) 43),Z1439,(R (R Z2618 u59 59) u179 179),Z3918⟩,⟨(R Z775 u75 75),Z1599,Z2837,Z4110⟩,⟨Z990,(R u37 Z1875 37),(R u112 Z3298 112),Z990⟩⟩,⟨⟨Z308,Z1220,(R u42 Z2347 42),Z3666⟩,⟨(R Z616 u75 75),(R u85 Z1481 85),Z2656,Z3946⟩,⟨Z806,(R (R Z1632 u28 28) u160 160),(R Z2882 u184 184),Z806⟩,⟨(R u21 Z1046 21),(R u101 Z1933 101),Z3328,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1110 85),(R u101 Z2000 101),Z3475⟩,⟨Z405,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u112 Z2475 112),Z3811⟩,⟨Z678,Z1556,Z2685,Z4022⟩,⟨Z901,Z1765,(R Z3103 u123 123),Z901⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1157 85),(R u112 Z2055 112),Z3547⟩,⟨(R u42 Z478 42),Z1423,(R (R Z2562 u58 58) u178 178),Z3895⟩,⟨(R u11 Z725 11),Z1584,Z2792,Z4058⟩,⟨(R Z957 u17 17),(R (R Z1839 u44 44) u164 164),(R (R Z3258 u123 123) u125 125),(R Z957 u17 17)⟩⟩,⟨⟨Z184,Z1194,(R u37 Z2278 37),Z3635⟩,⟨(R u43 (R u11 Z531 11) 43),Z1446,(R (R Z2641 u113 113) u123 123),Z3924⟩,⟨Z783,Z1608,Z2849,Z4144⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1891 101),Z3308,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z334,Z1225,(R (R Z2380 u106 106) u126 126),Z3690⟩,⟨Z634,Z1503,Z2661,Z3957⟩,⟨(R u112 Z810 112),Z1655,Z2901,(R u112 Z810 112)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1957,Z3372,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u21 Z1130 21),Z2030,Z3498⟩,⟨(R u65 Z437 65),(R u11 Z1353 11),(R u112 Z2484 112),Z3822⟩,⟨Z687,Z1561,Z2689,(R (R Z4032 u62 62) u126 126)⟩,⟨Z920,(R u43 Z1782 43),(R (R Z3129 u53 53) u62 62),Z920⟩⟩,⟨⟨Z155,(R u85 Z1167 85),(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58) u170 170),Z3598⟩,⟨Z488,Z1428,(R Z2590 u113 113),Z3902⟩,⟨(R u11 Z735 11),Z1588,Z2814,Z4067⟩,⟨Z967,Z1863,(R (R Z3263 u123 123) u125 125),Z967⟩⟩,⟨⟨Z188,Z1200,(R u37 Z2296 37),Z3642⟩,⟨(R u11 Z566 11),(R u21 Z1456 21),(R Z2645 u123 123),Z3933⟩,⟨Z791,Z1621,(R Z2858 u117 117),Z4153⟩,⟨Z1016,(R u37 Z1906 37),Z3318,Z1016⟩⟩,⟨⟨Z354,(R u57 Z1239 57),(R u43 Z2399 43),Z3745⟩,⟨Z645,Z1514,Z2665,Z3964⟩,⟨Z815,Z1712,Z2909,Z815⟩,⟨(R u21 Z1079 21),(R u37 Z1969 37),Z3388,(R u21 Z1079 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
